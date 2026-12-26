# Isabelle

## Setup

You need Isabelle2026. For Isabelle2025-2, use the `isabelle2025-2` branch.

```bash
isabelle components -u ~/dev/prooflint
isabelle scala_build
(cd xlint && cargo build)
```

## Running it

The commands below run from the repository root, with `xlint` for `xlint/target/debug/xlint`.

```bash
xlint -s "isabelle xlint_server -d DIR" -S SESSION              # report
xlint -s "isabelle xlint_server -d DIR" -S SESSION -F           # also apply the fixes
xlint -s "isabelle xlint_server -d DIR" -S SESSION -l unused    # one lint
xlint -s "isabelle xlint_server -d test" test/Unused.thy        # one theory
xlint -s "isabelle xlint_server -d test" -S Linter_Example -o faster_step_slow_ms=0    # the examples
```

With `-S`, Isabelle checks the session once, and xlint then goes through its theories one by one.
For several files without `-S`, use `-j 1` to time proofs one file at a time.

`-F` never removes assumptions, since that changes the statement. `faster_step` and `simp_scope`
skip anything under a second. Lower that with `-o faster_step_slow_ms=100` or
`-o simp_scope_slow_ms=100`. `faster_step` looks at `by` steps, and at `apply` and `qed` steps too if
the server gets `-o faster_step_open=true`.

`definitions` tries `primrec` for `fun`, and `datatype` without the plugins that later text does not
need. It searches the rest of the theory, the theories that import it, and the sessions built on it.
ML files are not searched, nor are sessions that Isabelle does not know, so build those yourself
after a fix.

`unused_imports` needs a session. It builds a copy of the session without the imports it proposes to
remove, so with `-S` it only runs if `-l` names it, and with `-F` it runs alone. If a removal would
take a theory out of the session, xlint reports what `ROOT` would need and leaves that import alone.
Of the other sessions that import the changed theories, it builds only those in the same `ROOT`.

`simp_hygiene` counts the simp rules tried in each theory. It has no totals for a session yet, and no
reports on simprocs or classical rules. It needs a patched copy of Isabelle:

```bash
cp -a Isabelle2026 Isabelle2026-simpstats && cd Isabelle2026-simpstats
patch -p1 < ~/dev/prooflint/etc/simpstats.patch
echo -n Isabelle2026-simpstats > etc/ISABELLE_IDENTIFIER
```

## Other tools

- `isabelle linter_census` shows where a build's checking time went, from its stored timings.
- `isabelle linter_retime` times the slowest steps again, one at a time.
- `isabelle linter_collect` records which methods close each step, and how fast.

## Parent sessions

A theory that is not in one of a session's parent heaps is checked again by every session that
imports it through `sessions`. `isabelle linter_parent` reads which theories each session checked,
and for how long, from the build logs, and suggests the parent that would hold the most of that
time in its heap. The new parent keeps every current ancestor and does not import the session, so
the edit is one line of ROOT.

```bash
isabelle build -d test -o build_timing_threshold=0 Linter_Parent_Lib Linter_Parent_Client
isabelle linter_parent -d test -m 0 Linter_Parent_Client
```

```
Linter_Parent_Client: parent Linter_Parent_Lib instead of HOL saves 0.2 s of 0.2 s re-checked (0.3 s stored)
  test/ROOT:15: session Linter_Parent_Client in "parent/client" = Linter_Parent_Lib +
  now ancestors, may leave `sessions`: Linter_Parent_Lib
  Linter_Parent_Lib will store a heap
```

With that edit the client checks nothing of the library again. On the AFP build logs of
2026-10-01 it finds 33.8k s of the 260k s of AFP command time, about 13%:

```bash
isabelle linter_parent -d AFP -L LOGDIR -m 100
```

The heap content of a session is what it and its ancestors checked, so a parent needs a log
database too. `-L DIR` reads the databases from a directory instead of the heap store, `-O FILE`
writes every suggestion as TSV, and `-m SECONDS` hides the small ones (default 1 s). Each
suggestion assumes the other sessions keep their parents.

Those suggestions suit a build that already keeps the new parent's heap. A heap you build yourself
is rebuilt whenever one of its theories changes, and `-H` counts that cost from the commits of a git
or Mercurial repository:

```bash
isabelle linter_parent -d AFP -L LOGDIR -H AFP -m 100
```

It assumes that you rebuild the session after each commit that affects it, and estimates how long you
wait for the first build and one year. The estimate shortens the logged build time by the share of
command time that the new parent saves, and adds 10 s for each heap to store. It suggests nothing if
the current parent's wait is shorter. `-Y YEARS` sets how much of the history it reads (default 2).
