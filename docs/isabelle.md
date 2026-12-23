# Isabelle

## Setup

You need Isabelle2026. For Isabelle2025-2, use the `isabelle2025-2` branch.

```bash
isabelle components -u ~/dev/prooflint
isabelle scala_build
```

## Running it

```bash
isabelle linter -d DIR SESSION              # report
isabelle linter -F -d DIR SESSION           # also apply the fixes
isabelle linter -l unused -d DIR SESSION    # one lint
isabelle linter -d test -o faster_step_slow=0 Linter_Example    # the examples
```

`-F` never removes assumptions, since that changes the statement. faster_step and simp_scope
skip anything under a second; lower that with `-o faster_step_slow=0.1` or `-o simp_scope_slow=0.1`.

For simp_hygiene, patch a copy of Isabelle:

```bash
cp -a Isabelle2026 Isabelle2026-simpstats && cd Isabelle2026-simpstats
patch -p1 < ~/dev/prooflint/etc/simpstats.patch
echo -n Isabelle2026-simpstats > etc/ISABELLE_IDENTIFIER
```

## Checking a theory or session with xlint

From the repository root, with the Isabelle component registered as above, run

```bash
(cd xlint && cargo build)
xlint/target/debug/xlint -s "isabelle xlint_server -d test" -l unused test/Unused.thy
```

To lint a whole session, name it with `-S`. Isabelle checks the session once, and xlint then goes
through its theories one by one:

```bash
xlint/target/debug/xlint -s "isabelle xlint_server -d test" -S Linter_Example -l unused
```

With `-S`, `unused_imports` only runs if `-l` names it, since it checks the session again for each
theory. To apply its fixes with `-F`, run it alone.

Use the Isabelle2026 executable registered to this checkout. Add `-F` to apply fixes.
For several theories, use `-j 1` to time proofs one file at a time.

The Rust lints handle `unused`, `faster_step`, `diagnostic_commands` and, with the patch above,
`simp_hygiene` rule counts. Isabelle checks `simp_scope` and `definitions` (both `datatype_plugins`
and `fun_to_primrec`) and sends xlint the findings and edits. The server needs a session for
`unused_imports`. It builds a copy with the proposed removals for that theory. If the fix also
needs a change to `ROOT`, xlint reports it and leaves both files alone. Run
`isabelle linter -F -l unused_imports -d DIR SESSION` to apply those changes together.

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
