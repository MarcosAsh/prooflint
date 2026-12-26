//! Write fixes into a file. Each fix was checked alone, so a run writes one fix per
//! declaration, and overlapping edits are refused.

use crate::lint::Finding;
use crate::protocol::Edit;

/// The edits of the findings whose fixes go with every earlier one, and how many those are.
pub fn disjoint(findings: &[Finding]) -> (Vec<Edit>, usize) {
    let mut edits: Vec<Edit> = Vec::new();
    let mut fixed: Vec<&Finding> = Vec::new();
    for finding in findings.iter().filter(|f| !f.edits.is_empty()) {
        let clash = |e: &Edit| {
            edits
                .iter()
                .any(|d| e.range.start < d.range.stop && d.range.start < e.range.stop)
        };
        let same_decl = |f: &&Finding| !f.decl.is_empty() && f.decl == finding.decl;
        if !finding.edits.iter().any(clash) && !fixed.iter().any(same_decl) {
            edits.extend(finding.edits.iter().cloned());
            fixed.push(finding);
        }
    }
    (edits, fixed.len())
}

pub fn apply(text: &str, edits: &[Edit]) -> Result<String, String> {
    let mut edits: Vec<&Edit> = edits.iter().collect();
    edits.sort_by_key(|e| (e.range.start, e.range.stop));
    edits.dedup();
    if edits
        .windows(2)
        .any(|pair| pair[0].range.stop > pair[1].range.start)
    {
        return Err("overlapping edits".to_string());
    }
    let mut fixed = String::new();
    let mut done = 0;
    let mut spaced = false;
    for (i, edit) in edits.iter().enumerate() {
        if edit.range.start > edit.range.stop
            || !text.is_char_boundary(edit.range.start)
            || !text.is_char_boundary(edit.range.stop)
        {
            return Err(format!(
                "edit {}-{} does not fit the file",
                edit.range.start, edit.range.stop
            ));
        }
        let touching = i > 0 && edit.range.start == done;
        if !touching {
            join(&mut fixed, &text[done..edit.range.start], spaced);
        }
        join(&mut fixed, &edit.text, touching);
        spaced = touching && edit.text.is_empty();
        done = edit.range.stop;
    }
    join(&mut fixed, &text[done..], spaced);
    Ok(fixed)
}

/// Edits that touch may each rely on the space that the other deletes.
fn join(fixed: &mut String, next: &str, spaced: bool) {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    if spaced && fixed.ends_with(word) && next.starts_with(word) {
        fixed.push(' ');
    }
    fixed.push_str(next);
}
