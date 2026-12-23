//! The expected values come from predict/export.py.

use xlint::chance::{add_scores, chance, score};
use xlint::protocol::{Decl, Range, Step};

#[test]
fn chances_match_the_fitted_model() {
    let cases = [
        ("eval", r#"lemma "fst m2 = {}" "#, 4352, 0.0646),
        (
            "(metis up_cl_proc.elims)",
            "thus ?thesis using assms unfolding self_financing_def
      ",
            3450,
            0.3671,
        ),
        ("blast", "show ?thesis ", 5224, 0.7196),
        ("(cases x4) auto", "show ?thesis ", 7579, 0.2771),
        (
            "(simp only: rev_rev_ident)",
            r#"have "rev (rev xs) = xs" "#,
            3000,
            0.2863,
        ),
        (
            "(simp add: pos_zcount_in_zmset)",
            r#"have "t \<in>#\<^sub>z image_zmset f M"
    "#,
            5403,
            0.2701,
        ),
    ];
    for (methods, before, ms, expected) in cases {
        let found = chance(score(methods, before), ms);
        assert!(
            (found - expected).abs() < 0.001,
            "{found} {expected} {methods}"
        );
    }
}

#[test]
fn a_step_is_scored_after_the_text_of_its_lemma() {
    let text = "lemma \"P\"\n  by blast";
    let mut decls = [Decl {
        range: Range {
            start: 0,
            stop: text.len(),
        },
        steps: vec![Step {
            kind: "by".to_string(),
            text: "blast".to_string(),
            range: Range {
                start: text.find("blast").unwrap(),
                stop: text.len(),
            },
            ..Step::default()
        }],
        ..Decl::default()
    }];
    add_scores(text, &mut decls);
    let expected = score("blast", "lemma \"P\"\n  ");
    assert_eq!(decls[0].steps[0].score, Some(expected));
}
