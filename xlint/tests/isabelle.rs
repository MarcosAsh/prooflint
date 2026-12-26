//! The lints against the real Isabelle server, `isabelle xlint_server`. `$ISABELLE` names another
//! executable than `isabelle`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Once;
use xlint::lint::{Finding, Lint, Options};
use xlint::lints::unused::Unused;
use xlint::protocol::{Ask, Decl, Edit, File, Question, Range};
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
fn server(dir: &str, file: &str) -> (Server, File, String) {
    server_with(dir, file, &[])
}

fn server_with(dir: &str, file: &str, options: &[&str]) -> (Server, File, String) {
    let home = Command::new(isabelle())
        .args(["getenv", "-b", "ISABELLE_LINTER_HOME"])
        .output()
        .expect("cannot run isabelle");
    assert!(
        home.status.success(),
        "{}",
        String::from_utf8_lossy(&home.stderr)
    );
    let home = String::from_utf8_lossy(&home.stdout).trim().to_string();
    assert_eq!(
        Path::new(&home).canonicalize().ok(),
        Some(repo()),
        "another checkout is the registered component"
    );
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
    let mut command = vec![isabelle(), "xlint_server".into(), "-d".into(), dir.clone()];
    for option in options {
        command.extend(["-o".to_string(), option.to_string()]);
    }
    let mut server = Server::start(&command).unwrap();
    assert_eq!(server.hello().unwrap().prover, "isabelle");
    let file = Path::new(&dir).join(file).display().to_string();
    let loaded = server.load(&file).unwrap();
    (server, loaded, file)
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

/// A budget wide enough for a busy machine.
fn options() -> Options {
    Options {
        factor: 5.0,
        ..Options::default()
    }
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_finds_what_the_comments_of_the_unused_example_say() {
    let (mut prover, loaded, _) = server("test", "Unused.thy");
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
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_removes_empty_lists_without_rewriting_the_rest_of_the_lemma() {
    let (mut prover, loaded, file) = server("provers/isabelle/test", "Unused_Lists.thy");
    let found = findings(&mut prover, &Unused, &loaded, &options());
    drop(prover);
    assert_eq!(found.len(), 8);
    let source = std::fs::read_to_string(file).unwrap();
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&source, &edits).unwrap();
    let expected = source
        .replace("using append_Nil ", "")
        .replace("unfolding append_Nil rev_append ", "")
        .replace(" simp add: append_Nil elim!: conjE", "")
        .replace(" simp only: append_Nil", "")
        .replace("rev_rev_ident append_Nil", "rev_rev_ident")
        .replace(" simp: rev_append", "")
        .replace("using rev_append ", "")
        .replace("; simp add: append_Nil", "; simp");
    assert_eq!(fixed, expected);
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_offsets_are_bytes_of_a_file_with_raw_and_escaped_symbols() {
    let (mut prover, loaded, file) = server("provers/isabelle/test", "Symbols.thy");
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

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_rejects_edits_that_add_an_oracle() {
    let (mut prover, loaded, _) = server("test", "Oracles.thy");
    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(names(&loaded, &found), ["o2", "o3"]);

    let decl = |name: &str| loaded.decls.iter().find(|d| d.name == name).unwrap();
    let by_simp = |name: &str| Question {
        key: name.to_string(),
        decl: decl(name).key.clone(),
        ask: Ask::Run {
            edits: vec![Edit {
                range: decl(name).steps[0].range,
                text: "simp".to_string(),
            }],
        },
        timeout_ms: 60_000,
        runs: 2,
        serial: false,
    };
    let answers = prover.ask(&[by_simp("o4"), by_simp("o5")]).unwrap();
    assert!(!answers[0].closes());
    assert!(
        answers[0].message.contains("holds_by_evaluation"),
        "{answers:?}"
    );
    assert!(answers[1].closes(), "{answers:?}");
}

/// Checks the suggestion, not its timing, which a loaded machine upsets.
#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_suggests_simp_only_with_the_rules_a_slow_simp_used() {
    let (mut prover, loaded, _) = server("provers/isabelle/test", "Symbols.thy");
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
    let step = Ask::Step {
        step: 0,
        text,
        goal: String::new(),
    };
    let answers = prover
        .ask(&[question("step", step), question("run", Ask::Run { edits })])
        .unwrap();
    assert!(answers.iter().all(|a| a.closes()), "{answers:?}");
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_diagnostics_keep_tests_and_remove_exploration() {
    use xlint::lints::diagnostic_commands::DiagnosticCommands;
    let (mut prover, loaded, file) = server("test", "Diagnostic.thy");
    let source = std::fs::read_to_string(file).unwrap();
    for cmd in &loaded.commands {
        assert_eq!(source[cmd.range.start..cmd.range.stop], cmd.text);
    }
    let found = DiagnosticCommands.read(&loaded);
    assert_eq!(found.len(), 7);
    let (edits, count) = fix::disjoint(&found);
    assert_eq!(count, 3);
    let fixed = fix::apply(&source, &edits).unwrap();
    assert!(fixed.contains("quickcheck [expect = counterexample]"));
    assert!(fixed.contains("export_code fib checking SML"));
    assert!(!fixed.contains("find_theorems"));
    assert!(!fixed.contains("lemma \"fib n \\<ge> n\""));
    assert!(!fixed.contains("\n  quickcheck\n"));
    assert!(prover.native_lint("unused", &options()).unwrap().is_none());
    assert_eq!(
        prover.native_lint("unused_imports", &options()).unwrap(),
        Some(vec![])
    );
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_definitions_keep_induction_rules_used_in_other_theories() {
    use xlint::lints::definitions::Definitions;
    let (mut prover, loaded, file) = server("test", "Def_Lints.thy");
    let found = findings(&mut prover, &Definitions, &loaded, &options());
    let source = std::fs::read_to_string(file).unwrap();
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&source, &edits).unwrap();
    for kept in ["fun mirror ", "fun sum_upto ", "fun fib ", "fun is_zero "] {
        assert!(fixed.contains(&format!("\n{kept}")), "{kept}: {fixed}");
    }
    for changed in [
        "primrec len ",
        "datatype (plugins del: code extraction lifting \"quickcheck\" size transfer) colour ",
        "datatype (plugins del: code extraction lifting \"quickcheck\" transfer) suit ",
    ] {
        assert!(
            fixed.contains(&format!("\n{changed}")),
            "{changed}: {fixed}"
        );
    }
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_removes_a_redundant_import_after_building_a_copy() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("redundant");
    std::fs::create_dir_all(&dir).unwrap();
    let source = "theory Top (* α *) imports Base Child begin\nlemma \"x = x\" by simp\nend\n";
    for (name, text) in [
        ("ROOT", "session Xlint_Redundant = HOL + theories Top\n"),
        ("Base.thy", "theory Base imports Main begin end\n"),
        ("Child.thy", "theory Child imports Base begin end\n"),
        ("Top.thy", source),
    ] {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let (mut prover, _, file) = server(dir.to_str().unwrap(), "Top.thy");
    let found = prover
        .native_lint("unused_imports", &options())
        .unwrap()
        .unwrap();
    assert_eq!(found.len(), 1);
    let (edits, _) = fix::disjoint(&found);
    assert_eq!(
        fix::apply(source, &edits).unwrap(),
        source.replace(" Base", "")
    );
    assert_eq!(std::fs::read_to_string(file).unwrap(), source);
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_replaces_apply_and_qed_steps() {
    use xlint::lints::faster_step::FasterStep;
    let (mut prover, loaded, file) = server_with(
        "test",
        "open_steps/Open_Steps.thy",
        &["faster_step_open=true"],
    );
    assert!(loaded.decls.iter().all(|decl| decl.ok));
    let found = findings(&mut prover, &FasterStep, &loaded, &options());
    assert_eq!(
        names(&loaded, &found),
        [
            "closes_one_goal",
            "leaves_a_changed_goal",
            "ends_with_a_method",
            "ends_inside_a_proof",
            "tagged",
            "touches_the_end"
        ]
    );
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&std::fs::read_to_string(file).unwrap(), &edits).unwrap();
    assert!(!fixed.contains("sleep 1.5, simp"), "{fixed}");
    assert!(fixed.contains("apply %invisible "), "{fixed}");
    let last = fixed.lines().last().unwrap();
    assert!(last.ends_with(" end") || last.ends_with(")end"), "{last}");

    let decl = |d: &&Decl| d.name == "two_methods";
    let candidates = &loaded.decls.iter().find(decl).unwrap().steps[0].candidates;
    assert!(
        candidates.contains(&" simp (rule assms)".to_string()),
        "{candidates:?}"
    );
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_compares_the_order_of_the_goals_an_apply_leaves() {
    let (mut prover, loaded, _) = server_with(
        "test",
        "open_steps/Open_Steps.thy",
        &["faster_step_open=true"],
    );
    let two_goals = |d: &&Decl| d.name == "leaves_two_goals";
    let decl = loaded.decls.iter().find(two_goals).unwrap();
    let mut apply = |text: &str, goal: &str| {
        let ask = Ask::Step {
            step: 0,
            text: text.to_string(),
            goal: goal.to_string(),
        };
        let question = Question {
            key: text.to_string(),
            decl: decl.key.clone(),
            ask,
            timeout_ms: 60_000,
            runs: 2,
            serial: false,
        };
        prover.ask(&[question]).unwrap().remove(0)
    };
    let goal = apply("(rule conjI)", "").goal;
    assert!(!goal.is_empty());
    assert!(apply("(rule conjI)", &goal).closes());
    let rotated = apply("(rule conjI[rotated])", &goal);
    assert_eq!(rotated.message, "leaves other subgoals", "{rotated:?}");
    assert!(!apply("(rule conjI) simp", "").closes());
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_loads_the_theories_of_a_session_one_after_another() {
    let (alone, unused, file) = server("test", "Unused.thy");
    drop(alone);
    let dir = repo().join("test").display().to_string();
    let mut command = vec![isabelle(), "xlint_server".into(), "-d".into(), dir];
    // drop old document versions at once, as in a long run
    command.extend(["-o".into(), "headless_prune_delay=1".into()]);
    let mut prover = Server::start(&command).unwrap();
    let files = prover.load_session("Linter_Example").unwrap();
    assert_eq!(files.len(), 10, "{files:?}");
    assert!(files.contains(&file), "{files:?}");

    assert!(prover.load("/no/such/Theory.thy").is_err());
    let oracles = files.iter().find(|f| f.ends_with("/Oracles.thy")).unwrap();
    let loaded = prover.load(oracles).unwrap();
    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(names(&loaded, &found), ["o2", "o3"]);
    assert!(prover.load(&files[0]).unwrap().decls.iter().all(|d| d.ok));

    let loaded = prover.load(&file).unwrap();
    assert_eq!(loaded.decls, unused.decls);
    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(names(&loaded, &found), ["u1", "u2", "u3", "u4", "u5"]);
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_reads_and_fixes_a_file_with_windows_line_endings() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("windows_lines");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("ROOT"),
        "session Xlint_Windows = HOL + theories Unused_Lists\n",
    )
    .unwrap();
    let unix =
        std::fs::read_to_string(repo().join("provers/isabelle/test/Unused_Lists.thy")).unwrap();
    let text = unix.replace('\n', "\r\n");
    std::fs::write(dir.join("Unused_Lists.thy"), &text).unwrap();

    let (mut prover, loaded, _) = server(dir.to_str().unwrap(), "Unused_Lists.thy");
    let line = |byte: usize| text[..byte].matches('\n').count() + 1;
    assert!(!loaded.decls.is_empty());
    for decl in &loaded.decls {
        assert_eq!(decl.line, line(decl.range.start), "{}", decl.name);
        for step in &decl.steps {
            assert_eq!(step.line, line(step.range.start), "{}", decl.name);
        }
    }

    let found = findings(&mut prover, &Unused, &loaded, &options());
    assert_eq!(found.len(), 8);
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&text, &edits).unwrap();
    assert!(!fixed.replace("\r\n", "").contains(['\r', '\n']));
    assert!(!fixed.contains("using append_Nil "));
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_answers_edits_that_cut_a_symbol() {
    let (mut prover, loaded, file) = server("provers/isabelle/test", "Symbols.thy");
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

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_moves_simp_rules_to_the_steps_that_need_them() {
    use xlint::lints::simp_scope::SimpScope;
    let (mut prover, loaded, file) = server("test", "Simp_Scope.thy");
    let options = Options {
        simp_scope_slow_ms: 100,
        ..options()
    };
    let found = findings(&mut prover, &SimpScope, &loaded, &options);
    assert_eq!(names(&loaded, &found), ["ss1", "ss2", "ss5"], "{found:?}");
    let (edits, _) = fix::disjoint(&found);
    let fixed = fix::apply(&std::fs::read_to_string(file).unwrap(), &edits).unwrap();
    for text in [
        "  note defs = big_def small_def\n  have a: \"P (big x) \\<longrightarrow> P (big x)\" by simp\n",
        "  have b: \"small 0 = 1\" by (simp add: small_def)\n",
        "  note big_def small_def\n",
        "    show \"small 0 = 1\" by (simp add: small_def)\n  qed simp\n",
        "lemma ss5: \"small (big x) = big x + 1\"\n  by (simp add: small_def)\n",
    ] {
        assert!(fixed.contains(text), "{text}: {fixed}");
    }
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_does_not_fix_an_import_that_needs_a_change_to_root() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("needs_root");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in [
        (
            "ROOT",
            "session Xlint_Needs_Root = HOL +\n  theories\n    Top\n",
        ),
        ("Side.thy", "theory Side imports Main begin end\n"),
        (
            "Top.thy",
            "theory Top imports Main Side begin\nlemma \"x = x\" by simp\nend\n",
        ),
    ] {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let command = [
        isabelle(),
        "xlint_server".into(),
        "-d".into(),
        dir.display().to_string(),
    ];
    let mut prover = Server::start(&command).unwrap();
    prover.hello().unwrap();
    let mut reported = Vec::new();
    for file in prover.load_session("Xlint_Needs_Root").unwrap() {
        prover.load(&file).unwrap();
        reported.extend(
            prover
                .native_lint("unused_imports", &options())
                .unwrap()
                .unwrap(),
        );
    }
    assert_eq!(reported.len(), 1, "{reported:?}");
    assert!(reported[0].message.contains("ROOT"), "{reported:?}");
    assert!(reported[0].edits.is_empty(), "{reported:?}");
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_definitions_stay_when_documents_or_other_sessions_use_them() {
    use xlint::lints::definitions::Definitions;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("definitions_used");
    std::fs::create_dir_all(dir.join("client")).unwrap();
    let fun = |name: &str| {
        format!(
            "fun {name} :: \"'a list \\<Rightarrow> nat\" where\n  \"{name} [] = 0\"\n| \"{name} (x # xs) = Suc ({name} xs)\"\n\n"
        )
    };
    let base = format!(
        "theory Base\n  imports Main\nbegin\n\n{}{}{}{}{}text \\<open>See @{{thm cited.induct}}.\\<close>\n\nend\n",
        fun("cited"),
        fun("elsewhere"),
        fun("greek\\<alpha>"),
        fun("raw\\<beta>"),
        fun("free")
    );
    for (name, text) in [
        (
            "ROOT",
            "session Xlint_Base = HOL +\n  theories\n    Base\n\nsession Xlint_Client in client = HOL +\n  sessions\n    Xlint_Base\n  theories\n    Client\n",
        ),
        ("Base.thy", base.as_str()),
        (
            "client/More.thy",
            "theory More\n  imports Xlint_Base.Base\nbegin\n\ntext \\<open>@{thm rawβ.induct}\\<close>\n\nend\n",
        ),
        (
            "client/Client.thy",
            "theory Client\n  imports Xlint_Base.Base More\nbegin\n\nthm elsewhere.induct greek\\<alpha>.induct\n\nend\n",
        ),
    ] {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let (mut prover, loaded, _) = server(dir.to_str().unwrap(), "Base.thy");
    let options = Options {
        definition_saving: -100.0,
        ..options()
    };
    let found = findings(&mut prover, &Definitions, &loaded, &options);
    assert_eq!(names(&loaded, &found), ["free"], "{found:?}");
}

#[test]
#[ignore = "needs Isabelle with this checkout as a component"]
fn isabelle_narrows_a_simp_call_that_names_a_rule_twice() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("simp_twice");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, text) in [
        (
            "ROOT",
            "session Xlint_Twice = HOL +\n  theories\n    Twice\n",
        ),
        (
            "Twice.thy",
            "theory Twice\n  imports Main\nbegin\n\ndefinition small :: \"nat \\<Rightarrow> nat\" where \"small n = n + 1\"\n\nlemma \"small 0 = 1\"\n  by (simp add: small_def small_def)\n\nend\n",
        ),
    ] {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let (mut prover, loaded, _) = server(dir.to_str().unwrap(), "Twice.thy");
    let decl = loaded.decls.iter().find(|d| !d.simps.is_empty()).unwrap();
    let question = Question::new(decl, "narrow", Ask::Narrow { call: 0 }, 30_000);
    let start = std::time::Instant::now();
    let answers = prover.ask(&[question]).unwrap();
    assert!(answers[0].closes(), "{answers:?}");
    // a lost answer would wait for the server's watchdog, two minutes
    assert!(start.elapsed().as_secs() < 100);
}
