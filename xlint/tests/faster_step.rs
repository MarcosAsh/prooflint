//! `faster_step` against a prover that knows how long each text takes on a step.

use std::collections::HashMap;
use xlint::lint::{Lint, Options};
use xlint::lints::faster_step::FasterStep;
use xlint::protocol::{Answer, Ask, Decl, File, Hello, Question, Range, Step};
use xlint::prover::{Prover, Result};
use xlint::{fix, rounds};

const SOURCE: &str = "theorem t : goal := by slow";

/// Texts that close the step, with their ms. A whole-declaration check fails for `broken`.
struct Fake {
    ms: HashMap<&'static str, u64>,
    suggestions: Vec<String>,
    suggest_ms: u64,
    /// The goal each text leaves, for `apply` steps.
    goals: HashMap<&'static str, &'static str>,
    broken: &'static str,
}

impl Prover for Fake {
    fn hello(&mut self) -> Result<Hello> {
        Ok(Hello::default())
    }

    fn load(&mut self, _file: &str) -> Result<File> {
        let start = SOURCE.find("slow").unwrap();
        let step = Step {
            text: "slow".to_string(),
            range: Range {
                start,
                stop: SOURCE.len(),
            },
            line: 1,
            candidates: vec![
                "quick".to_string(),
                "quicker".to_string(),
                "wrong".to_string(),
                "slower".to_string(),
            ],
            ..Step::default()
        };
        let range = Range {
            start: 0,
            stop: SOURCE.len(),
        };
        let decl = Decl {
            key: "T:0".into(),
            name: "t".into(),
            range,
            line: 1,
            ok: true,
            steps: vec![step],
            ..Decl::default()
        };
        Ok(File {
            decls: vec![decl],
            ..File::default()
        })
    }

    fn ask(&mut self, questions: &[Question]) -> Result<Vec<Answer>> {
        Ok(questions.iter().map(|q| self.answer(q)).collect())
    }
}

impl Fake {
    fn answer(&self, question: &Question) -> Answer {
        let mut answer = Answer::unanswered(&question.key);
        match &question.ask {
            Ask::Suggest { .. } => {
                answer.verdict = "closes".to_string();
                answer.suggestions = self.suggestions.clone();
                answer.ms = vec![self.suggest_ms];
            }
            Ask::Step { text, goal, .. } => match self.ms.get(text.as_str()) {
                Some(_) if !goal.is_empty() && self.goals[text.as_str()] != goal => {
                    answer.verdict = "fails".to_string()
                }
                Some(&ms) if ms <= question.timeout_ms => {
                    answer.verdict = "closes".to_string();
                    answer.ms = vec![ms; question.runs as usize];
                    let goal = self.goals.get(text.as_str());
                    answer.goal = goal.unwrap_or(&"").to_string();
                }
                Some(_) => answer.verdict = "timeout".to_string(),
                None => answer.verdict = "fails".to_string(),
            },
            Ask::Replace { .. } | Ask::Stats | Ask::Narrow { .. } | Ask::Probe { .. } => {}
            Ask::Run { edits } => {
                let closes = edits.iter().all(|e| e.text != self.broken);
                answer.verdict = if closes { "closes" } else { "fails" }.to_string();
            }
        }
        answer
    }
}

fn lint(prover: &mut Fake) -> Vec<xlint::lint::Finding> {
    let decls = prover.load("T").unwrap().decls;
    let options = Options::default();
    let answers = rounds::run(prover, &FasterStep, &decls, &options, None).unwrap();
    FasterStep.report(&decls, &answers, &options)
}

fn fake(ms: &[(&'static str, u64)]) -> Fake {
    Fake {
        ms: ms.iter().copied().collect(),
        suggestions: Vec::new(),
        suggest_ms: 0,
        goals: HashMap::new(),
        broken: "",
    }
}

#[test]
fn the_fastest_candidate_replaces_a_slow_step() {
    let findings = lint(&mut fake(&[
        ("slow", 4000),
        ("quick", 900),
        ("quicker", 300),
        ("slower", 9000),
    ]));
    assert_eq!(findings.len(), 1);
    assert_eq!(
        findings[0].message,
        "`quicker` takes 300 ms instead of 4000 ms for `slow`"
    );
    assert_eq!(
        fix::apply(SOURCE, &findings[0].edits).unwrap(),
        "theorem t : goal := by quicker"
    );
}

#[test]
fn a_fast_step_is_left_alone() {
    assert!(lint(&mut fake(&[("slow", 500), ("quick", 1)])).is_empty());
}

#[test]
fn a_candidate_under_twice_as_fast_is_not_enough() {
    assert!(lint(&mut fake(&[("slow", 4000), ("quick", 2500)])).is_empty());
}

#[test]
fn the_prover_can_suggest_candidates() {
    let mut prover = fake(&[("slow", 4000), ("simp only [a]", 100)]);
    prover.suggestions = vec!["simp only [a]".to_string()];
    assert_eq!(lint(&mut prover)[0].edits[0].text, "simp only [a]");
}

#[test]
fn a_replacement_that_breaks_the_declaration_is_dropped() {
    let mut prover = fake(&[("slow", 4000), ("quick", 100)]);
    prover.broken = "quick";
    assert!(lint(&mut prover).is_empty());
}

/// Two steps of 4 s, where only the one with the higher score has a faster replacement.
fn budgeted(budget_ms: u64) -> (usize, usize) {
    let mut prover = fake(&[("slow", 4000), ("quick", 100)]);
    let mut decl = prover.load("T").unwrap().decls.remove(0);
    let mut hopeless = decl.steps[0].clone();
    hopeless.range.start -= 1;
    hopeless.candidates = vec!["wrong".to_string()];
    hopeless.score = Some(0.0);
    decl.steps[0].score = Some(3.0);
    decl.steps.insert(0, hopeless);
    let options = Options {
        faster_step_budget_ms: budget_ms,
        ..Options::default()
    };
    let decls = [decl];
    let answers = rounds::run(&mut prover, &FasterStep, &decls, &options, None).unwrap();
    let searched = answers.keys().filter(|k| k.ends_with(":suggest")).count();
    (
        searched,
        FasterStep.report(&decls, &answers, &options).len(),
    )
}

#[test]
fn a_budget_starts_the_most_promising_search_first() {
    assert_eq!(budgeted(1), (1, 1));
    assert_eq!(budgeted(1_000_000), (2, 1));
}

#[test]
fn the_time_of_suggestions_counts_towards_the_budget() {
    let searched = |suggest_ms| {
        let mut prover = fake(&[("slow", 4000)]);
        prover.suggest_ms = suggest_ms;
        let mut decl = prover.load("T").unwrap().decls.remove(0);
        let mut other = decl.steps[0].clone();
        other.range.start -= 1;
        decl.steps.push(other);
        let options = Options {
            faster_step_budget_ms: 3000,
            ..Options::default()
        };
        let answers = rounds::run(&mut prover, &FasterStep, &[decl], &options, None).unwrap();
        answers.keys().filter(|k| k.ends_with(":suggest")).count()
    };
    assert_eq!((searched(0), searched(5000)), (2, 1));
}

#[test]
fn an_apply_has_to_leave_the_same_goal() {
    let mut prover = fake(&[("slow", 4000), ("quick", 900), ("quicker", 300)]);
    prover.goals = HashMap::from([("slow", "left"), ("quick", "left"), ("quicker", "closed")]);
    let mut decls = prover.load("T").unwrap().decls;
    decls[0].steps[0].kind = "apply".to_string();
    let options = Options::default();
    let answers = rounds::run(&mut prover, &FasterStep, &decls, &options, None).unwrap();
    let findings = FasterStep.report(&decls, &answers, &options);
    assert_eq!(
        findings[0].message,
        "`apply quick` takes 900 ms instead of 4000 ms for `apply slow`"
    );
}

/// The replacement found for a step of 8 s, whose candidates get 4 s each, six at a time.
fn limited(prover: &mut Fake, candidates: &[&str], limit_ms: u64) -> Option<String> {
    let mut decls = prover.load("T").unwrap().decls;
    decls[0].steps[0].candidates = candidates.iter().map(|c| c.to_string()).collect();
    let options = Options {
        faster_step_limit_ms: limit_ms,
        ..Options::default()
    };
    let answers = rounds::run(prover, &FasterStep, &decls, &options, None).unwrap();
    let findings = FasterStep.report(&decls, &answers, &options);
    findings.first().map(|f| f.edits[0].text.clone())
}

#[test]
fn the_fastest_so_far_is_reported_when_the_time_runs_out() {
    let candidates = ["quick", "a", "b", "c", "d", "e", "quicker"];
    let found = |limit_ms| {
        let mut prover = fake(&[("slow", 8000), ("quick", 3000), ("quicker", 300)]);
        limited(&mut prover, &candidates, limit_ms).unwrap()
    };
    assert_eq!(found(3000), "quick");
    assert_eq!(found(3300), "quicker");
    assert_eq!(found(0), "quicker");
}

#[test]
fn a_try_gets_no_more_than_the_time_left() {
    let candidates = ["stuck", "a", "b", "c", "d", "e", "late"];
    let found = |late| {
        let mut prover = fake(&[("slow", 8000), ("stuck", 60_000), ("late", late)]);
        limited(&mut prover, &candidates, 5000)
    };
    assert_eq!(found(900).as_deref(), Some("late"));
    assert_eq!(found(1100), None);
}

#[test]
fn slow_suggestions_do_not_keep_the_candidates_from_being_tried() {
    let mut prover = fake(&[("slow", 8000), ("quick", 100)]);
    prover.suggest_ms = 60_000;
    assert_eq!(
        limited(&mut prover, &["quick"], 10_000).as_deref(),
        Some("quick")
    );
}
