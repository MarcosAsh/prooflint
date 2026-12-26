//! A step that another tactic or method closes several times faster.

use crate::chance::chance;
use crate::lint::{Answers, Finding, Lint, Options, Search, answered};
use crate::protocol::{Answer, Ask, Decl, Edit, Question, Step};
use std::collections::BTreeMap;

pub struct FasterStep;

/// Candidates tried at once under a time limit.
const WIDTH: usize = 6;

/// A server need not send the time of a question that ran out of it.
fn elapsed(answer: &Answer, limit: u64) -> u64 {
    if answer.ms.is_empty() && matches!(answer.verdict.as_str(), "timeout" | "unanswered") {
        limit
    } else {
        answer.ms.iter().sum::<u64>().min(limit)
    }
}

/// The replacement, with the median ms of the step as written and of it.
struct Faster {
    text: String,
    before: u64,
    after: u64,
}

struct SlowStep<'a> {
    decl: &'a Decl,
    index: usize,
    step: &'a Step,
    answers: &'a Answers,
    options: &'a Options,
}

impl SlowStep<'_> {
    fn key(&self, what: &str) -> String {
        format!("{}:{}", self.decl.key, self.local(what))
    }

    /// An answer about an `apply` must not be taken for one about a `by` in the same place.
    fn local(&self, what: &str) -> String {
        let start = self.step.range.start;
        match self.step.kind.as_str() {
            "" | "by" => format!("{start}:{what}"),
            kind => format!("{start}:{kind}:{what}"),
        }
    }

    fn question(&self, what: &str, ask: Ask, timeout_ms: u64) -> Question {
        Question::new(self.decl, &self.local(what), ask, timeout_ms)
    }

    fn try_step(&self, what: &str, text: &str, goal: &str, timeout_ms: u64) -> Question {
        let ask = Ask::Step {
            step: self.index,
            text: text.to_string(),
            goal: goal.to_string(),
        };
        self.question(&format!("{what}{text}"), ask, timeout_ms)
    }

    fn answered(&self, questions: Vec<Question>) -> Search<Vec<&Answer>> {
        answered(self.answers, questions)
    }

    /// Time the step as written, then search if it is slow enough.
    fn check(&self) -> Search<Option<Faster>> {
        let original = self.try_step("", &self.step.text, "", self.options.timeout_ms);
        let original = self.answered(vec![original])?[0];
        if !original.closes() || original.median_ms() < self.options.faster_step_slow_ms {
            return Ok(None);
        }
        if self.step.kind == "apply" && original.goal.is_empty() {
            return Ok(None);
        }
        self.search(original)
    }

    /// Each candidate gets the original's time over the speed-up. The fastest is timed again,
    /// since the first times are noisy, and its declaration is checked whole with it.
    fn search(&self, original: &Answer) -> Search<Option<Faster>> {
        match self.fastest(original)? {
            None => Ok(None),
            Some(text) => self.confirm(text, original),
        }
    }

    /// The fastest candidate found before the step's time runs out. The prover's own suggestions
    /// are tried last, as finding them can take longer than the step itself.
    fn fastest(&self, original: &Answer) -> Search<Option<&str>> {
        let (mut left, width) = match self.options.faster_step_limit_ms {
            0 => (u64::MAX, usize::MAX),
            limit => (limit, WIDTH),
        };
        let limit =
            ((original.median_ms() as f64 / self.options.faster_step_speedup) as u64).max(1);
        let mut texts: Vec<&String> = Vec::new();
        self.add_new(&mut texts, &self.step.candidates);
        let mut next = 0;
        let mut suggested = false;
        let mut best: Option<(&String, u64)> = None;
        while left > 0 && (next < texts.len() || !suggested) {
            let wave: Vec<&String> = texts[next..].iter().take(width).copied().collect();
            let mut questions: Vec<Question> = wave
                .iter()
                .map(|text| self.try_step("", text, &original.goal, limit.min(left)))
                .collect();
            if !suggested {
                let ask = Ask::Suggest { step: self.index };
                questions.push(self.question("suggest", ask, self.options.timeout_ms.min(left)));
            }
            let limits: Vec<u64> = questions.iter().map(|q| q.timeout_ms).collect();
            let answers = self.answered(questions)?;

            for (text, answer) in wave.iter().zip(&answers) {
                let ms = answer.median_ms();
                if answer.closes() && best.is_none_or(|(_, fastest)| ms < fastest) {
                    best = Some((text, ms));
                }
            }
            if !suggested {
                self.add_new(&mut texts, &answers[wave.len()].suggestions);
                suggested = true;
            }
            let elapsed = answers
                .iter()
                .zip(limits)
                .map(|(a, limit)| elapsed(a, limit));
            left = left.saturating_sub(elapsed.max().unwrap_or(0));
            next += wave.len();
        }
        Ok(best.map(|(text, _)| text.as_str()))
    }

    fn add_new<'b>(&self, texts: &mut Vec<&'b String>, more: &'b [String]) {
        for text in more {
            if *text != self.step.text && !texts.contains(&text) {
                texts.push(text);
            }
        }
    }

    /// Each run gets twice the original's time.
    fn confirm(&self, text: &str, original: &Answer) -> Search<Option<Faster>> {
        let limit = (original.median_ms() * 2).max(1000);
        let timing = |what, text| {
            self.try_step(what, text, &original.goal, limit)
                .timed(self.options.runs)
        };
        let whole = Ask::Run {
            edits: vec![self.edit(text)],
        };
        let answers = self.answered(vec![
            timing("time:before:", &self.step.text),
            timing("time:after:", text),
            self.question(&format!("check:{text}"), whole, self.options.timeout_ms),
        ])?;
        let (before, after) = (answers[0].median_ms(), answers[1].median_ms());
        let faster = answers.iter().all(|answer| answer.closes())
            && (after as f64) * self.options.faster_step_speedup < before as f64;
        Ok(faster.then(|| Faster {
            text: text.to_string(),
            before,
            after,
        }))
    }

    fn edit(&self, text: &str) -> Edit {
        Edit {
            range: self.step.range,
            text: text.to_string(),
        }
    }
}

fn searches<'a>(
    decls: &'a [Decl],
    answers: &'a Answers,
    options: &'a Options,
) -> impl Iterator<Item = SlowStep<'a>> {
    decls.iter().filter(|d| d.ok).flat_map(move |decl| {
        decl.steps
            .iter()
            .enumerate()
            .map(move |(index, step)| SlowStep {
                decl,
                index,
                step,
                answers,
                options,
            })
    })
}

/// Finish the searches that have started, then start others, most promising first, while the
/// time spent and the limits of open questions fit the budget.
fn within_budget(decls: &[Decl], answers: &Answers, options: &Options) -> Vec<Question> {
    let sorted: BTreeMap<&str, &Answer> = answers.iter().map(|(k, a)| (k.as_str(), a)).collect();
    let mut untimed = Vec::new();
    let mut started = Vec::new();
    let mut waiting = Vec::new();
    let mut spent = 0;
    for search in searches(decls, answers, options) {
        let original = search.key(&search.step.text);
        let prefix = search.key("");
        let tried: Vec<u64> = sorted
            .range(prefix.as_str()..)
            .take_while(|(key, _)| key.starts_with(&prefix))
            .filter(|(key, _)| **key != original)
            .map(|(_, answer)| answer.ms.iter().sum())
            .collect();
        spent += tried.iter().sum::<u64>();
        let Err(questions) = search.check() else {
            continue;
        };
        match answers.get(&original) {
            None => untimed.extend(questions),
            Some(_) if !tried.is_empty() => started.extend(questions),
            Some(answer) => {
                let ms = answer.median_ms();
                // without a score, the cheapest search first
                let rank = search.step.score.map_or(-(ms as f64), |s| chance(s, ms));
                waiting.push((rank, questions));
            }
        }
    }
    if !untimed.is_empty() {
        return untimed;
    }

    let limits = |questions: &[Question]| -> u64 {
        questions
            .iter()
            .map(|q| q.timeout_ms * u64::from(q.runs))
            .sum()
    };
    waiting.sort_by(|(a, _), (b, _)| b.total_cmp(a));
    let mut committed = spent + limits(&started);
    let mut chosen = started;
    for (_, questions) in waiting {
        if committed >= options.faster_step_budget_ms {
            break;
        }
        committed += limits(&questions);
        chosen.extend(questions);
    }
    chosen
}

impl Lint for FasterStep {
    fn name(&self) -> &'static str {
        "faster_step"
    }

    fn ask(&self, decls: &[Decl], answers: &Answers, options: &Options) -> Vec<Question> {
        if options.faster_step_budget_ms > 0 {
            return within_budget(decls, answers, options);
        }
        searches(decls, answers, options)
            .flat_map(|s| s.check().err().unwrap_or_default())
            .collect()
    }

    fn report(&self, decls: &[Decl], answers: &Answers, options: &Options) -> Vec<Finding> {
        searches(decls, answers, options)
            .filter_map(|s| {
                let faster = s.check().ok().flatten()?;
                let step = |text: &str| {
                    format!("{} {}", s.step.kind, text.trim())
                        .trim_start()
                        .to_string()
                };
                let message = format!(
                    "`{}` takes {} ms instead of {} ms for `{}`",
                    step(&faster.text),
                    faster.after,
                    faster.before,
                    step(&s.step.text)
                );
                Some(Finding {
                    lint: "faster_step".to_string(),
                    decl: s.decl.key.clone(),
                    line: s.step.line,
                    message,
                    edits: vec![s.edit(&faster.text)],
                })
            })
            .collect()
    }
}
