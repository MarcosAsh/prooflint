//! `unused` and `faster_step` against the real Isabelle server, `isabelle xlint_server`. Skipped
//! where there is no `isabelle` (or `$ISABELLE`), or where this checkout is not the registered
//! isabelle_linter component.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Once;
use xlint::lint::{Finding, Lint, Options};
use xlint::lints::unused::Unused;
use xlint::protocol::{Ask, Edit, File, Question, Range};
use xlint::prover::{Prover, Server};
use xlint::{fix, rounds};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .canonicalize()
        .unwrap()
}

fn isabelle() -> String {
    std::env::var("ISABELLE").unwrap_or("isabelle".to_string())
}

/// A server on the session directory `dir`, with `file` loaded.
fn server(dir: &str, file: &str) -> Option<(Server, File, String)> {
    // no isabelle skips, but one that fails does not
    let home = Command::new(isabelle())
        .args(["getenv", "-b", "ISABELLE_LINTER_HOME"])
        .output()
        .ok()?;
    assert!(
        home.status.success(),
        "{}",
        String::from_utf8_lossy(&home.stderr)
    );
    let home = String::from_utf8_lossy(&home.stdout).trim().to_string();
    if Path::new(&home).canonicalize().ok()? != repo() {
        eprintln!("skipped: the registered isabelle_linter is {home:?}");
        return None;
    }
    static BUILD: Once = Once::new();
    BUILD.call_once(|| {
        let built = Command::new(isabelle())
            .arg("scala_build")
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stdout)
        );
    });
    let dir = repo().join(dir).display().to_string();
    let command = [isabelle(), "xlint_server".into(), "-d".into(), dir.clone()];
    let mut server = Server::start(&command).unwrap();
    assert_eq!(server.hello().unwrap().prover, "isabelle");
    let file = Path::new(&dir).join(file).display().to_string();
    let loaded = server.load(&file).unwrap();
    Some((server, loaded, file))
}

fn findings(
    prover: &mut Server,
    lint: &dyn Lint,
    loaded: &File,
    options: &Options,
) -> Vec<Finding> {
    let answers = rounds::run(prover, lint, &loaded.decls, options, None).unwrap();
    lint.report(&loaded.decls, &answers, options)
}

fn names(loaded: &File, findings: &[Finding]) -> Vec<String> {
    let name = |key: &str| {
        loaded
            .decls
            .iter()
            .find(|d| d.key == key)
            .unwrap()
            .name
            .clone()
    };
    findings.iter().map(|f| name(&f.decl)).collect()
}

/// The Scala linter's linter_factor, so that both give the same budget.
fn options() -> Options {
    let mut options = Options::default();
    options.factor = 5.0;
    options
}

#[test]
fn isabelle_finds_what_the_comments_of_the_unused_example_say() {
    let Some((mut prover, loaded, _)) = server("test", "Unused.thy") else {
        return;
    };
    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(names(&loaded, &found), ["u1", "u2", "u3", "u4", "u5"]);
    assert!(
        found[1].message.contains("assumption `\"y = y\"`"),
        "{}",
        found[1].message
    );
    assert!(found[2].message.contains("have h1"), "{}", found[2].message);
}

#[test]
fn isabelle_offsets_are_bytes_of_a_file_with_raw_and_escaped_symbols() {
    let Some((mut prover, loaded, file)) = server("provers/isabelle/test", "Symbols.thy") else {
        return;
    };
    let text = std::fs::read_to_string(&file).unwrap();
    for decl in &loaded.decls {
        assert!(decl.ok, "{}", decl.name);
        let source = &text[decl.range.start..decl.range.stop];
        assert!(
            source.starts_with("lemma ") && source.ends_with(')'),
            "{source}"
        );
        for step in &decl.steps {
            assert_eq!(text[step.range.start..step.range.stop], step.text);
        }
        for piece in &decl.pieces {
            assert!(text[piece.range.start..piece.range.stop].contains(&piece.text));
        }
    }

    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(names(&loaded, &found), ["raw", "escaped", "assumed"]);
    assert!(
        found[2].message.contains("`\"α = α\"`"),
        "{}",
        found[2].message
    );
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&text, &edits).unwrap();
    let lemmas = |text: &str| {
        text.split("\n\n")
            .filter(|p| p.contains("lemma "))
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    let after = lemmas(&fixed);
    assert!(
        after[0].ends_with("lemma raw: \"∀x::nat. x + ε = x\"\n  by (simp add: ε_def)"),
        "{}",
        after[0]
    );
    assert!(
        after[1]
            .ends_with("lemma escaped: \"\\<forall>x::nat. x + ε = x\"\n  by (simp add: ε_def)"),
        "{}",
        after[1]
    );
    assert_eq!(
        after[2],
        lemmas(&text)[2],
        "assumptions are reported, not removed"
    );
}

/// Checks the suggestion, not its timing, which a loaded machine upsets.
#[test]
fn isabelle_suggests_simp_only_with_the_rules_a_slow_simp_used() {
    let Some((mut prover, loaded, _)) = server("provers/isabelle/test", "Symbols.thy") else {
        return;
    };
    let decl = loaded.decls.iter().find(|d| d.name == "slow").unwrap();
    let question = |key: &str, ask: Ask| Question {
        key: key.to_string(),
        decl: decl.key.clone(),
        ask,
        timeout_ms: 60_000,
        runs: 1,
        serial: false,
    };
    let suggested = prover
        .ask(&[question("suggest", Ask::Suggest { step: 0 })])
        .unwrap();
    let text = suggested[0].suggestions[0].clone();
    assert!(
        text.starts_with("(simp only: ") && text.contains("ε_def"),
        "{text}"
    );
    let edits = vec![Edit {
        range: decl.steps[0].range,
        text: text.clone(),
    }];
    let step = Ask::Step { step: 0, text };
    let answers = prover
        .ask(&[question("step", step), question("run", Ask::Run { edits })])
        .unwrap();
    assert!(answers.iter().all(|a| a.closes()), "{answers:?}");
}

#[test]
fn isabelle_reads_and_fixes_a_file_with_windows_line_endings() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("windows_lines");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("ROOT"),
        "session Xlint_Windows = HOL + theories Symbols\n",
    )
    .unwrap();
    let unix = std::fs::read_to_string(repo().join("provers/isabelle/test/Symbols.thy")).unwrap();
    let text = unix.replace('\n', "\r\n");
    std::fs::write(dir.join("Symbols.thy"), &text).unwrap();

    let Some((mut prover, loaded, _)) = server(dir.to_str().unwrap(), "Symbols.thy") else {
        return;
    };
    let line = |byte: usize| text[..byte].matches('\n').count() + 1;
    assert!(!loaded.decls.is_empty());
    for decl in &loaded.decls {
        assert_eq!(decl.line, line(decl.range.start), "{}", decl.name);
        for step in &decl.steps {
            assert_eq!(step.line, line(step.range.start), "{}", decl.name);
        }
    }

    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(names(&loaded, &found), ["raw", "escaped", "assumed"]);
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&text, &edits).unwrap();
    assert!(!fixed.replace("\r\n", "").contains(['\r', '\n']));
    assert!(!fixed.contains("\r\n  using refl"));
}

#[test]
fn isabelle_answers_edits_that_cut_a_symbol() {
    let Some((mut prover, loaded, file)) = server("provers/isabelle/test", "Symbols.thy") else {
        return;
    };
    let text = std::fs::read_to_string(&file).unwrap();
    let decl = loaded.decls.iter().find(|d| d.name == "escaped").unwrap();
    let symbol = decl.range.start + text[decl.range.start..].find("\\<forall>").unwrap();
    let raw = decl.range.start + text[decl.range.start..].find('ε').unwrap();
    let edit = |key: &str, start: usize, stop: usize, text: &str| Question {
        key: key.to_string(),
        decl: decl.key.clone(),
        ask: Ask::Run {
            edits: vec![Edit {
                range: Range { start, stop },
                text: text.to_string(),
            }],
        },
        timeout_ms: 60_000,
        runs: 1,
        serial: false,
    };
    let answers = prover
        .ask(&[
            edit("whole name", symbol + 2, symbol + 8, "exists"),
            edit("wrong name", symbol + 2, symbol + 8, "nonsense"),
            edit("inside a character", raw + 1, raw + 2, "x"),
        ])
        .unwrap();
    assert!(answers[0].closes(), "{answers:?}");
    assert!(!answers[1].closes(), "{answers:?}");
    assert!(
        answers[2].message.contains("inside a character"),
        "{answers:?}"
    );
}
