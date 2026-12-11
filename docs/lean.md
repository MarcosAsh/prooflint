# Lean

`provers/lean` is the server for Lean 4.

```bash
(cd provers/lean && lake build) && (cd xlint && cargo build)
cd MATHLIB    # the server runs in the target project's environment
lake env xlint -s xlint-lean FILE.lean                          # lint
lake env xlint census -s xlint-lean -O census.tsv FILE.lean     # where the time goes
lake env xlint retime -s xlint-lean -I census.tsv -n 100        # the slowest steps again, alone
```

`-j N` lints N files at once, each with its own server (default: the cores but two). Reports and
the question log keep the order of the files. With more than one file at a time the times are
taken under load, and the first row of the log says so; `census` and `retime` run one file at a
time.

```bash
xlint run -d OUT -p PROJECT -s SERVER -b CHECK -t 600 -f FILES    # a corpus, on a copy of PROJECT
```

`xlint run` lints the listed files with `-F` on a copy of the project, runs `CHECK FILE` on each
fixed file and puts back a file that fails. `OUT/summary.tsv` has a row per file and their total,
with the columns `scripts/unused_summary.py` prints for Isabelle. A file with a row is skipped on
the next run. `-x TOOL` takes another linter that prints findings the same way, such as
`xlint-mizar`.

The census TSV has the columns of `isabelle linter_census -O`. A `step` row is a tactic that closes
its goal, timed once more on that goal, so its time is also inside the row of its theorem.

Two lints only report. `vacuous` asks `grind`, `omega` and `simp_all` to prove `False` from a
theorem's hypotheses, and `constant` whether a `Prop` or `Bool` definition holds for every input
or for none. The server builds these goals from the elaborated constants (`-o probe_ms=10000`).
The server takes `lean`'s `-Dname=value` options, such as a project's `maxHeartbeats`, and builds
on Lean 4.33.1 too.

Every lint runs on Lean 4.36.0. On six Mathlib v4.36.0 files (510 commands, 252 closing steps) the
census takes 44 s on a laptop. Steps hold 14% of the commands' time, the ten slowest steps 40% of
step time, and `simp` and `simpa` two thirds of it. The 30 slowest steps take 2.8 s in the census
and 3.1 s re-timed alone (three runs, medians).
