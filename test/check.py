#!/usr/bin/env python3
"""Compare the linter's findings on the test session with test/expected.txt.

Usage: test/check.py            run the linter and compare (ISABELLE names the executable,
                                default `isabelle`; its linter component must be this checkout;
                                XLINT the core, default xlint/target/debug/xlint)
       test/check.py OUTPUT     compare a saved output
       test/check.py -u [OUTPUT]  write expected.txt instead

Times are dropped. unused and diagnostic_commands findings must match exactly. The other lints
report only above a time or a saving, so a finding that comes or goes there is a warning, and one
reported both times with different text is a difference. A faster_step finding is kept as its place
only, since the winner on a step of a few ms changes from run to run.
"""

import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = HERE / "expected.txt"
# thresholds well under the examples' times, so a faster machine reports the same findings
ISABELLE = os.environ.get("ISABELLE", "isabelle")
XLINT = os.environ.get("XLINT", str(HERE.parent / "xlint/target/debug/xlint"))
COMMAND = [XLINT, "-s", f"{ISABELLE} xlint_server -d {HERE}", "-S", "Linter_Example", "-o", "factor=5",
           "-o", "faster_step_slow_ms=0", "-o", "simp_scope_slow_ms=100"]
HEADER = re.compile(r"^(.+\.thy):(\d+): \[(\w+)\] ?(.*)$")
TIMED = {"definitions", "simp_scope"}
TOTAL = re.compile(r"^(\d+) findings?$", re.M)


# o4's faster step adds an oracle
FORBIDDEN = "Oracles.thy:30: [faster_step]"


def place(path):
    path = path.replace("\\", "/")
    return path.rsplit("/test/", 1)[-1] if "/test/" in path else path.rsplit("/", 1)[-1]


# a finding is its header and the lines up to the next blank line
def findings(text):
    out = []
    for block in re.split(r"\n\s*\n", text):
        lines = block.strip("\n").split("\n")
        while lines and not HEADER.match(lines[0]):
            lines.pop(0)
        if not lines:
            continue
        path, line, lint, rest = HEADER.match(lines[0]).groups()
        head = f"{place(path)}:{line}: [{lint}]"
        if lint == "faster_step":
            out.append(head)
        else:
            body = "\n".join([f"{head} {rest}".rstrip()] + [l.rstrip() for l in lines[1:]])
            out.append(re.sub(r"\d+ ms", "N ms", body))
    return sorted(out)


def run():
    # -d only picks the theories; the linter comes from the registered component
    home = subprocess.run([ISABELLE, "getenv", "-b", "ISABELLE_LINTER_HOME"], capture_output=True, text=True).stdout.strip()
    if not home or Path(home).resolve() != HERE.parent:
        sys.exit(f"`{ISABELLE}` runs the linter in {home or 'no component'}, not {HERE.parent}; set ISABELLE")
    result = subprocess.run(COMMAND, capture_output=True, text=True)
    if result.returncode != 0:
        sys.exit(f"xlint failed (exit {result.returncode}):\n{result.stderr[-2000:]}")
    return result.stdout


def main():
    args = sys.argv[1:]
    update = args[:1] == ["-u"]
    args = args[1:] if update else args
    text = Path(args[0]).read_text() if args else run()
    got = findings(text)
    totals = TOTAL.findall(text)
    if not totals or int(totals[-1]) != len(got):
        sys.exit(f"read {len(got)} findings, the linter's last line says {totals[-1] if totals else 'nothing'}")
    if not any(f.startswith("Simp_Only.thy:") and f.endswith("[faster_step]") for f in got):
        sys.exit("no faster_step finding in Simp_Only.thy, whose steps are slow on purpose")
    if FORBIDDEN in got:
        sys.exit(f"reported, but the edit adds an oracle: {FORBIDDEN}")
    if update:
        EXPECTED.write_text("\n\n".join(got) + "\n")
        return 0
    want = Counter(EXPECTED.read_text().strip("\n").split("\n\n"))
    have = Counter(got)
    # these lints report only above a time or a saving, so one may come and go between runs;
    # reported on both sides with different text is still a real difference
    def soft(f):
        head = f.split("]")[0] + "]"
        if head.endswith("[faster_step]"):
            return True
        both = any(g.startswith(head) for g in want) and any(g.startswith(head) for g in have)
        return head.split("[")[-1].rstrip("]") in TIMED and not both
    differences = warnings = 0
    for label, items in (("missing", want - have), ("unexpected", have - want)):
        for f in sorted(items.elements()):
            print(("warning, " if soft(f) else "") + label + ": " + f)
            warnings += soft(f)
            differences += not soft(f)
    print(f"{len(got)} findings, {differences} differences, {warnings} warnings")
    return 1 if differences else 0


if __name__ == "__main__":
    sys.exit(main())
