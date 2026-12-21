//! The core against a server process that answers each question as soon as it reads it, as the
//! Rocq server does.

use std::sync::mpsc;
use std::time::Duration;
use xlint::protocol::{Answer, Ask, Edit, Question, Range};
use xlint::prover::{Prover, Server};

/// Answers every question at once with a failure and a long message, like a Rocq error.
const ECHO: &str = r#"
message=$(printf '%4000s' '' | tr ' ' x)
while IFS= read -r line; do
  key=${line#*\"key\":\"}
  key=${key%%\"*}
  printf '{"response":"answer","answer":{"key":"%s","verdict":"fails","message":"%s"}}\n' "$key" "$message"
done
"#;

/// 200 questions of 1 KB each, asked of `sh -c script` with a time limit.
fn ask(script: &str) -> Result<Vec<Answer>, String> {
    let questions: Vec<Question> = (0..200)
        .map(|n| Question {
            key: format!("T:{n}"),
            decl: "T".to_string(),
            ask: Ask::Run {
                edits: vec![Edit {
                    range: Range { start: 0, stop: 1 },
                    text: "y".repeat(1000),
                }],
            },
            timeout_ms: 1000,
            runs: 1,
            serial: false,
        })
        .collect();
    let mut server =
        Server::start(&["sh".to_string(), "-c".to_string(), script.to_string()]).unwrap();
    let (done, answered) = mpsc::channel();
    std::thread::spawn(move || done.send(server.ask(&questions)));
    answered
        .recv_timeout(Duration::from_secs(20))
        .expect("the server and the core are stuck")
}

#[test]
fn a_batch_larger_than_the_pipes_is_answered() {
    // sent all before any answer is read, the questions fill both 64 KiB pipes
    let answers = ask(ECHO).unwrap();
    let keys: std::collections::HashSet<&str> = answers.iter().map(|a| a.key.as_str()).collect();
    assert_eq!((answers.len(), keys.len()), (200, 200));
    assert!(answers.iter().all(|answer| answer.verdict == "fails"));
}

#[test]
fn a_server_that_stops_reading_fails_the_batch() {
    assert!(ask("exec 0<&- sleep 30").is_err());
}

#[test]
fn only_selected_native_lints_run_and_their_fixes_use_byte_offsets() {
    use xlint::lint::Options;
    use xlint::session::Session;

    let script = r#"
read -r hello
echo '{"response":"hello","hello":{"prover":"test","version":"1","native_lints":["definitions","simp_scope"]}}'
read -r load
echo '{"response":"loaded","decls":[]}'
read -r lint
case "$lint" in
  *'"request":"lint","name":"definitions"'*'"runs":7,'*) ;;
  *) exit 1 ;;
esac
echo '{"response":"findings","findings":[{"lint":"definitions","decl":"d","line":2,"message":"cheaper","edits":[{"range":{"start":3,"stop":6},"text":"primrec"}]}]}'
"#;
    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("native.thy");
    std::fs::write(&file, "α\nfun f").unwrap();
    let options = Options {
        runs: 7,
        ..Options::default()
    };
    let session = Session {
        lints: Some(&["definitions".into()]),
        options: &options,
        log: None,
        fix: true,
        jobs: 1,
    };
    let start = || {
        let mut server = Server::start(&["sh".into(), "-c".into(), script.into()])?;
        server.hello()?;
        Ok(Box::new(server) as Box<dyn Prover>)
    };
    let mut report = Vec::new();
    let counts = session
        .lint_files(&[file.display().to_string()], start, &mut report)
        .unwrap();
    assert_eq!(counts, (1, 0));
    assert_eq!(std::fs::read_to_string(file).unwrap(), "α\nprimrec f");
    assert!(
        String::from_utf8(report)
            .unwrap()
            .contains("[definitions] cheaper")
    );
}
