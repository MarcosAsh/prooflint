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
echo '{"response":"hello","hello":{"prover":"test","version":"1","native_lints":["unused_imports"]}}'
read -r load
echo '{"response":"loaded","decls":[]}'
read -r lint
case "$lint" in
  *'"request":"lint","name":"unused_imports","timeout_ms":7}'*) ;;
  *) exit 1 ;;
esac
echo '{"response":"findings","findings":[{"lint":"unused_imports","decl":"d","line":2,"message":"cheaper","edits":[{"range":{"start":3,"stop":6},"text":"primrec"}]}]}'
"#;
    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("native.thy");
    std::fs::write(&file, "α\nfun f").unwrap();
    let options = Options {
        timeout_ms: 7,
        ..Options::default()
    };
    let session = Session {
        lints: Some(&["unused_imports".into()]),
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
            .contains("[unused_imports] cheaper")
    );
}

/// `lint_session` with a server that has the files A.v, B.v and C.v, of which B.v fails to load.
fn lint_session(
    files: &str,
    lints: Option<&[String]>,
    fix: bool,
) -> Result<(usize, usize), String> {
    use xlint::lint::Options;
    use xlint::session::Session;

    let script = r#"
read -r hello
echo '{"response":"hello","hello":{"prover":"test","version":"1","native_lints":["unused_imports"]}}'
read -r load
case "$load" in *'"request":"load_session","session":"S"'*) ;; *) exit 1 ;; esac
echo '{"response":"session","files":[FILES]}'
while read -r request; do
  case "$request" in
    *'"request":"lint"'*) echo '{"response":"findings","findings":[{"lint":"unused_imports","decl":"","line":1,"message":"m","edits":[]}]}' ;;
    *B.v*) echo '{"response":"error","message":"changed"}' ;;
    *) echo '{"response":"loaded","decls":[],"diagnostics":[{"name":"value","text":"value","category":"noise","range":{"start":0,"stop":1},"line":1,"ms":5},{"name":"value","text":"value","category":"noise","range":{"start":0,"stop":1},"line":2,"ms":5}]}' ;;
  esac
done
"#
    .replace("FILES", files);
    let options = Options::default();
    let session = Session {
        lints,
        options: &options,
        log: None,
        fix,
        jobs: 1,
    };
    let mut server = Server::start(&["sh".into(), "-c".into(), script])?;
    server.hello()?;
    session.lint_session(&mut server, "S", &mut Vec::new())
}

#[test]
fn a_file_that_fails_does_not_stop_the_rest_of_the_session() {
    let counts = lint_session(r#""A.v","B.v","C.v""#, None, false);
    assert_eq!(counts, Ok((4, 1)));
}

#[test]
fn a_session_without_theories_is_an_error() {
    assert!(lint_session("", None, false).is_err());
}

#[test]
fn unused_imports_runs_on_a_session_only_by_name_and_fixes_alone() {
    let imports = "unused_imports".to_string();
    let both = [imports.clone(), "diagnostic_commands".to_string()];
    let one_file = r#""A.v""#;
    assert_eq!(lint_session(one_file, None, false), Ok((2, 0)));
    assert_eq!(lint_session(one_file, Some(&both), false), Ok((3, 0)));
    assert!(lint_session(one_file, Some(&both), true).is_err());
    assert_eq!(lint_session(one_file, Some(&[imports]), true), Ok((1, 0)));
}

#[test]
fn edits_that_touch_do_not_join_words() {
    let edit = |text: &str, of: &str, new: &str| {
        let start = text.find(of).unwrap();
        let stop = start + of.len();
        let range = Range { start, stop };
        let text = new.to_string();
        Edit { range, text }
    };
    let check = |text: &str, changes: &[(&str, &str)], fixed: &str| {
        let edits: Vec<Edit> = changes
            .iter()
            .map(|(of, new)| edit(text, of, new))
            .collect();
        assert_eq!(xlint::fix::apply(text, &edits).unwrap(), fixed);
    };
    check(
        "by(slow) thm xend",
        &[("(slow)", " simp"), (" thm x", "")],
        "by simp end",
    );
    check(
        "by simp thm x thm yend",
        &[(" thm x", ""), (" thm y", "")],
        "by simp end",
    );
    check("by simp thm x\n", &[(" thm x", "")], "by simp\n");
    check(
        "Show.\nslow. Qed",
        &[("Show.\n", ""), ("slow.", "fast.")],
        "fast. Qed",
    );
    check(
        "thm x\nfun f",
        &[("thm x\n", ""), ("fun", "primrec")],
        "primrec f",
    );
    check("(f) x1", &[("(f)", "g"), (" ", ""), ("x", "y")], "g y1");

    let insert = |text: &str| Edit {
        range: Range { start: 0, stop: 0 },
        text: text.to_string(),
    };
    let inserted = xlint::fix::apply("", &[insert("by"), insert("simp")]);
    assert_eq!(inserted.unwrap(), "by simp");
    let backwards = Edit::delete(Range { start: 2, stop: 1 });
    assert!(xlint::fix::apply("abc", &[backwards]).is_err());
}

#[test]
fn imports_stay_while_other_fixes_go_in() {
    use xlint::lint::Options;
    use xlint::session::Session;

    let script = r#"
read -r hello
echo '{"response":"hello","hello":{"prover":"test","version":"1","native_lints":["unused_imports"]}}'
read -r load
echo '{"response":"loaded","decls":[],"diagnostics":[{"name":"nitpick","text":"nitpick","category":"exploration","range":{"start":10,"stop":17},"line":2,"ms":5}]}'
read -r lint
echo '{"response":"findings","findings":[{"lint":"unused_imports","decl":"d","line":1,"message":"m","edits":[{"range":{"start":0,"stop":9},"text":""}]}]}'
"#;
    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("held_back.txt");
    std::fs::write(&file, "imports A\nnitpick\n").unwrap();
    let lints = ["unused_imports", "diagnostic_commands"].map(String::from);
    let options = Options::default();
    let session = Session {
        lints: Some(&lints),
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
    session
        .lint_files(&[file.display().to_string()], start, &mut report)
        .unwrap();
    let fixed = std::fs::read_to_string(file).unwrap();
    assert!(
        fixed.starts_with("imports A") && !fixed.contains("nitpick"),
        "{fixed:?}"
    );
    assert!(
        String::from_utf8(report)
            .unwrap()
            .contains("run this lint again alone")
    );
}

#[test]
fn a_file_changed_while_it_is_linted_is_not_fixed() {
    use xlint::lint::Options;
    use xlint::session::Session;

    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("changed.thy");
    std::fs::write(&file, "fun f").unwrap();
    let script = r#"
read -r hello
echo '{"response":"hello","hello":{"prover":"test","version":"1","native_lints":["unused_imports"]}}'
read -r load
echo '{"response":"loaded","decls":[]}'
read -r lint
printf 'new fun f' >"$0"
echo '{"response":"findings","findings":[{"lint":"unused_imports","decl":"d","line":1,"message":"cheaper","edits":[{"range":{"start":0,"stop":3},"text":"primrec"}]}]}'
"#;
    let options = Options::default();
    let lints = ["unused_imports".to_string()];
    let session = Session {
        lints: Some(&lints),
        options: &options,
        log: None,
        fix: true,
        jobs: 1,
    };
    let name = file.to_str().unwrap();
    let command: Vec<String> = ["sh", "-c", script, name].map(str::to_string).to_vec();
    let start = || {
        let mut server = Server::start(&command)?;
        server.hello()?;
        Ok(Box::new(server) as Box<dyn Prover>)
    };
    let (_, failed) = session
        .lint_files(&[name.to_string()], start, &mut Vec::new())
        .unwrap();
    assert_eq!(failed, 1);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "new fun f");
}
