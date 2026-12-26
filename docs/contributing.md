# Contributing

## Where things are

| path | what it holds |
|---|---|
| `xlint/src/lints/` | the lints, one file each, shared by every prover |
| `xlint/src/protocol.rs` | the JSON messages between the core and a prover's server |
| `xlint/src/rounds.rs` | asks a lint's questions until it has no more, and logs them |
| `provers/` | one server per prover, and the wrapper around Mizar's tools |
| `src/`, `ml/` | the rest of Isabelle's server: Scala, and the ML that runs inside the prover |
| `predict/` | the experiment behind the search order of `faster_step` |
| `test/` | Isabelle example theories and the findings expected from them |

A lint goes in `xlint/`. `unused_imports` is the exception on Isabelle, where the server builds a copy
of the session.

## Adding a lint

A lint implements the `Lint` trait in `xlint/src/lint.rs`. The core calls `ask` with the answers it
has so far and sends the questions that come back to the prover. When `ask` returns nothing new, it
calls `report` for the findings.

1. Write `xlint/src/lints/NAME.rs`. `simp_hygiene.rs` is a short one to copy.
2. Add it to the list in `xlint/src/lints/mod.rs`.
3. Test it in `xlint/tests/NAME.rs` against a fake prover. The other tests there show how.
4. Add a row to the table in the README.

`answered` in `lint.rs` returns the answers to a list of questions, or the questions that have none
yet. With `?` after it, a search reads from top to bottom even though it runs over several rounds.

If the lint needs a new kind of question, add it to `Ask` in `protocol.rs` and to the server of each
prover that can answer it. The key of a question has to stay the same from round to round, because
answers are looked up by it.

A fix must only be reported once the prover has accepted the edited proof.

## Tests

```bash
cd xlint
cargo test                               # no prover needed
cargo test --test lean -- --ignored      # also rocq, mizar and isabelle
cargo fmt --check && cargo clippy --all-targets -- -D warnings
```

Tests that need a prover are ignored by default, and fail if you ask for them without it. The
Isabelle ones also need this checkout to be the registered component.

The examples in `test/` and the session tool:

```bash
test/check.py             # findings on the example session, against test/expected.txt
test/open_steps.py        # faster_step on `apply` and `qed`
test/parent_history.py    # linter_parent with a commit history
```
