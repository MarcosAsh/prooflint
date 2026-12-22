//! The lints, `census` and `retime` against the real Lean server.

use std::path::Path;
use std::process::Command;
use std::sync::Once;
use xlint::lint::{Lint, Options};
use xlint::lints::probes::{Constant, Vacuous};
use xlint::lints::unused::Unused;
use xlint::prover::{Prover, Server};
use xlint::{census, fix, retime, rounds};

fn server() -> Server {
    let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("../provers/lean");
    // the tests run at once, and two builds would replace the binary under each other
    static BUILD: Once = Once::new();
    BUILD.call_once(|| {
        let built = Command::new("lake")
            .arg("build")
            .current_dir(&project)
            .output()
            .expect("cannot run lake");
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stdout)
        );
    });
    let binary = project.join(".lake/build/bin/xlint-lean");
    let project = project.display().to_string();
    let command = ["env", "-C", &project, "lake", "env"].map(str::to_string);
    Server::start(&[&command[..], &[binary.display().to_string()]].concat()).unwrap()
}

#[test]
#[ignore = "needs lake"]
fn lean_times_the_commands_and_steps_of_the_example() {
    let mut prover = server();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../provers/lean/test/Example.lean");
    let file = file.display().to_string();
    let (rows, lost) = census::file_rows(&mut prover, &file, 30_000).unwrap();
    assert_eq!(lost, 0);
    let commands: Vec<&str> = rows
        .iter()
        .filter(|row| !row.is_step())
        .map(|row| row.command.as_str())
        .collect();
    assert_eq!(
        commands,
        [
            "theorem", "theorem", "theorem", "theorem", "check", "eval", "theorem"
        ]
    );
    let steps: Vec<&str> = rows
        .iter()
        .filter(|row| row.is_step())
        .map(|row| row.text.as_str())
        .collect();
    assert_eq!(steps.len(), 6);
    assert_eq!(steps[5], "simp_all");

    let slowest = retime::slowest(&rows, 2);
    let retimed = retime::file_steps(&mut server(), &file, &slowest, 3, 30_000).unwrap();
    assert!(
        retimed
            .iter()
            .all(|step| step.verdict == "closes" && step.runs_ms.len() == 3)
    );
}

#[test]
#[ignore = "needs lake"]
fn lean_checks_a_lemma_like_a_theorem() {
    let mut prover = server();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../provers/lean/test/Lemma.lean");
    let loaded = prover.load(&file.display().to_string()).unwrap();
    let lemma = loaded.decls.iter().find(|decl| decl.name == "as_lemma");
    let lemma = lemma.expect("the lemma is a declaration");
    assert!(lemma.ok && lemma.kind == "theorem");
    assert_eq!(lemma.pieces.len(), 1);
}

#[test]
#[ignore = "needs lake"]
fn lean_drops_the_brackets_of_an_emptied_simp_list() {
    let mut prover = server();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../provers/lean/test/Lemma.lean");
    let loaded = prover.load(&file.display().to_string()).unwrap();
    let options = Options::default();
    let answers = rounds::run(&mut prover, &Unused, &loaded.decls, &options, None).unwrap();
    let findings = Unused.report(&loaded.decls, &answers, &options);
    let (edits, _) = fix::disjoint(&findings);
    let fixed = fix::apply(&std::fs::read_to_string(&file).unwrap(), &edits).unwrap();
    assert!(fixed.ends_with("n + 0 = n := by\n  simp\n"), "{fixed}");
}

#[test]
#[ignore = "needs lake"]
fn lean_probes_find_contradictory_hypotheses_and_constant_predicates() {
    let mut prover = server();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../provers/lean/test/Probe.lean");
    let loaded = prover.load(&file.display().to_string()).unwrap();
    let options = Options::default();
    let mut found = Vec::new();
    for lint in [&Vacuous as &dyn Lint, &Constant] {
        let answers = rounds::run(&mut prover, lint, &loaded.decls, &options, None).unwrap();
        for finding in lint.report(&loaded.decls, &answers, &options) {
            let decl = loaded.decls.iter().find(|d| d.key == finding.decl).unwrap();
            found.push(format!("{} {}", finding.lint, decl.name));
        }
    }
    assert_eq!(
        found,
        [
            "vacuous vac",
            "vacuous vac'",
            "constant AlwaysTrue",
            "constant NeverTrue"
        ]
    );
}

#[test]
#[ignore = "needs lake"]
fn lean_leaves_a_list_without_brackets_alone() {
    let mut prover = server();
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../provers/lean/test/Lemma.lean");
    let loaded = prover.load(&file.display().to_string()).unwrap();
    let decl = loaded.decls.iter().find(|decl| decl.name == "bracketless");
    let decl = decl.expect("the theorem is a declaration");
    assert!(decl.ok);
    // the `[` of the macro above is not its bracket
    assert!(decl.pieces.is_empty(), "{:?}", decl.pieces);
}
