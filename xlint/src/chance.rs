//! The chance that a slow Isabelle step has a faster replacement. The weights come from
//! predict/export.py and the inputs match predict/features.py.

use crate::protocol::Decl;
use regex::Regex;
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

static WEIGHTS: LazyLock<HashMap<&str, f64>> = LazyLock::new(|| {
    include_str!("../../etc/faster_step_weights.tsv")
        .lines()
        .map(|line| {
            let (name, weight) = line.split_once('\t').expect("name and weight");
            (name, weight.parse().expect("a number"))
        })
        .collect()
});

fn regex(pattern: &str) -> Regex {
    Regex::new(pattern).expect("a valid pattern")
}

static GOAL: LazyLock<Regex> = LazyLock::new(|| {
    regex(r"\b(?:lemma|theorem|corollary|proposition|have|hence|show|thus|obtain)\b")
});
static USED: LazyLock<Regex> =
    LazyLock::new(|| regex(r#"\b(?:using|from|with|unfolding)\b([^"]*)"#));
static WORD: LazyLock<Regex> = LazyLock::new(|| regex(r"[A-Za-z][\w'.]*"));
static TWO_METHODS: LazyLock<Regex> =
    LazyLock::new(|| regex(r"^by\s*(?:\((?s:.*)\)\s*\(|\s\w+\s+\w+)"));

pub fn add_scores(text: &str, decls: &mut [Decl]) {
    for decl in decls {
        for step in decl.steps.iter_mut().filter(|step| step.kind == "by") {
            let before = text.get(decl.range.start..step.range.start);
            step.score = before.map(|before| {
                let before = before.trim_end().trim_end_matches("by");
                score(&step.text, before)
            });
        }
    }
}

/// The part of the score known before the step is timed.
pub fn score(methods: &str, before: &str) -> f64 {
    let step = format!("by {methods}");
    let goal = GOAL
        .find_iter(before)
        .last()
        .map_or(before, |found| &before[found.end()..]);
    let names: Vec<&str> = WORD.find_iter(methods).map(|name| name.as_str()).collect();
    let used: usize = USED
        .captures_iter(goal)
        .map(|found| found[1].split_whitespace().count())
        .sum();
    let weight = |name: &str| WEIGHTS.get(name).copied().unwrap_or(0.0);

    let counts = [
        ("step_len", step.chars().count()),
        ("goal_len", goal.chars().count()),
        ("names", names.len()),
        ("using", used),
    ];
    let mut score = weight("intercept");
    for (name, n) in counts {
        score += weight(name) * (n as f64).ln_1p();
    }
    for name in names.iter().collect::<HashSet<_>>() {
        score += weight(&format!("m_{name}"));
    }
    if TWO_METHODS.is_match(&step) {
        score += weight("two_methods");
    }
    if step.contains(" only") {
        score += weight("has_only");
    }
    score
}

pub fn chance(score: f64, ms: u64) -> f64 {
    let score = score + WEIGHTS["initial_ms"] * (ms as f64).ln_1p();
    1.0 / (1.0 + (-score).exp())
}
