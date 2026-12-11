# Samples

`unused` on random files of each library (`random.Random(1).sample` of the sorted file names), run
with `xlint run` on a laptop, several files at once, so the times were taken under load. The
Isabelle row is the 93 finished entries of the AFP sample.

| corpus | files | lemmas | steps | per lemma | lemmas with a finding | pieces per 100 steps | timed fixes |
|---|---|---|---|---|---|---|---|
| Isabelle AFP | 93 entries | 24,208 | 96,718 | 4.0 | 22.1% | 15.0 | 2,156 -> 2,194 s |
| Lean Mathlib v4.36.0 | 197 of 200 | 2,133 | 3,598 | 1.7 | 8.2% | 7.9 | 55.9 -> 51.3 s |
| Rocq 9.2 standard library | 149 of 150 | 2,825 | 6,093 | 2.2 | 12.2% | 9.7 | 16.2 -> 16.2 s |
| Mizar MML 5.106.1517 | 68 of 100 | 3,178 | 42,256 | 13.3 | | 6.3 | |

- Mathlib: 278 lemmas of `simp` lists and 8 `have`s go. Three files do not pass `lean FILE` as
  written, so their fixes are unchecked and left out. All other fixed files pass.
- Rocq: 552 tactic sentences, 22 `using` lemmas and `rewrite` rules, 16 `assert`s and 2 hint
  databases go. Every fixed file compiles, and one file ran over 300 s.
- Mizar: 2,502 irrelevant inferences (relinfer), 157 references that can move (reliters), 6
  justifications that can be straightforward and 3 inaccessible items. relprem reports nothing.
  32 articles ran over 300 s, which leaves out the longest ones.

What is counted differs between the provers, so the rows cannot be compared directly:

- A lemma is an Isabelle lemma the linter checked, a Lean `theorem` or `lemma` with a `by` proof, a
  Rocq proof that ends in `Qed`, and a Mizar `theorem`.
- A step is an Isabelle `by` or `apply`, a Lean tactic that closes its goal, a Rocq tactic sentence
  that leaves fewer goals, and a Mizar `by`.
- A piece is a fact, `have` or `apply` in Isabelle; a `simp` list lemma or a `have` in Lean, where
  `rw` lists and term proofs are not searched; a tactic sentence, `using` lemma, `rewrite` rule or
  hint database in Rocq; and one hit of a Mizar tool.
- Isabelle, Lean and Rocq pieces were removed together and the result checked again. Mizar's hits
  are its tools' reports, with nothing removed, and several can fall in one theorem, so the row has
  no share of lemmas.
