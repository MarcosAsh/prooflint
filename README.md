# prooflint

[![test](https://github.com/MarcosAsh/prooflint/actions/workflows/test.yml/badge.svg)](https://github.com/MarcosAsh/prooflint/actions/workflows/test.yml)

A linter for proofs in Isabelle, Lean, Rocq and Mizar. Every suggestion is checked by the prover
before you see it.

```
Unused.thy:18: [unused] not needed:
  `have h1 : "length (xs @ ys) = length xs + length ys"` and its proof (line 20)
  fact `using h1` (line 22)

Example.thy:9: [faster_step] `by (simp add: distrib_left)` takes 1 ms instead of 53 ms for `by (smt (verit) distrib_left)`
```

## Lints

| lint | finds | Isabelle | Lean | Rocq | Mizar |
|---|---|:-:|:-:|:-:|:-:|
| `unused` | facts, `have`s, tactics and assumptions a lemma doesn't need | yes | yes | yes | yes |
| `unused_imports` | imports that can go | yes | yes | yes | yes |
| `faster_step` | closing steps another method proves faster | yes | yes | yes | |
| `diagnostic_commands` | `nitpick`, `#eval` and friends that run on every build but prove nothing | yes | yes | yes | |
| `simp_scope` | `[simp]` rules set wider than the steps need | yes | yes | | |
| `simp_hygiene` | simp rules tried often for nothing | yes | yes | | |
| `definitions` | definitions that could use a cheaper command, such as `fun` to `primrec` | yes | yes | | |
| `vacuous`, `constant` | hypotheses that prove `False`, predicates that hold always or never | | yes | | |

Mizar's column is what its own tools report.

## Quick start

Isabelle2026 (for Isabelle2025-2, use the `isabelle2025-2` branch):

```bash
isabelle components -u ~/dev/prooflint
isabelle scala_build
(cd xlint && cargo build)
xlint -s "isabelle xlint_server -d DIR" -S SESSION       # report
xlint -s "isabelle xlint_server -d DIR" -S SESSION -F    # also apply the fixes
```

Lean 4, from inside the project to lint:

```bash
(cd provers/lean && lake build) && (cd xlint && cargo build)
lake env xlint -s xlint-lean FILE.lean
```

Rocq 9.2:

```bash
(cd provers/rocq && opam exec --switch rocq -- dune build)
opam exec --switch rocq -- xlint -s provers/rocq/_build/default/main.exe FILE.v
```

More in [docs/](docs): [Isabelle](docs/isabelle.md), [Lean](docs/lean.md), [Rocq](docs/rocq.md),
[Mizar](docs/mizar.md).
To change the code, start with [docs/contributing.md](docs/contributing.md).

## What it finds

`unused` on random samples of each library:

| corpus | lemmas | with a finding | unneeded pieces per 100 steps |
|---|--:|--:|--:|
| Isabelle AFP, 93 entries | 24,208 | 22.1% | 15.0 |
| Lean Mathlib v4.36.0, 197 files | 2,133 | 8.2% | 7.9 |
| Rocq 9.2 standard library, 149 files | 2,825 | 12.2% | 9.7 |
| Mizar MML 5.106.1517, 68 articles | 3,178 | | 6.3 |

The rows count different things, so they do not compare directly. See [docs/samples.md](docs/samples.md).

## How it works

Each suggestion is a question to the prover: "does this lemma still check without `h1`?" It is
reported only when the answer is yes. The lints are in `xlint/`, a Rust core that talks to one
server per prover (`provers/`). Isabelle's server is in Scala and ML (`src/`, `ml/`), as Isabelle
only opens sessions through its Scala library.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
