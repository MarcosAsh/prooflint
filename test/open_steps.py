#!/usr/bin/env python3
"""Check faster_step on `apply` and `qed` steps. ISABELLE and XLINT name the executables, as in check.py."""
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "open_steps" / "Open_Steps.thy"
FASTER = {"closes_one_goal": "apply", "leaves_a_changed_goal": "apply",
          "ends_with_a_method": "qed", "ends_inside_a_proof": "qed",
          "tagged": "apply", "touches_the_end": "qed"}


def main():
    isabelle = os.environ.get("ISABELLE", "isabelle")
    xlint = os.environ.get("XLINT", str(HERE.parent / "xlint/target/debug/xlint"))
    command = [xlint, "-s", f"{isabelle} xlint_server -d {HERE} -o faster_step_open=true",
               "-S", "Linter_Open_Steps", "-l", "faster_step"]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        sys.exit(result.stdout[-2000:] + result.stderr[-2000:])
    lines = SOURCE.read_text().split("\n")
    found = {}
    for line, message in re.findall(r"Open_Steps\.thy:(\d+): \[faster_step\] (.*)", result.stdout):
        lemma = next(m[1] for text in reversed(lines[:int(line)]) if (m := re.match(r"lemma (\w+)", text)))
        found[lemma] = message
        print(f"{lemma}: {message}")
    kinds = {lemma: message.lstrip("`").split()[0] for lemma, message in found.items()}
    if kinds != FASTER:
        sys.exit(f"expected {FASTER}\nfound {kinds}")


if __name__ == "__main__":
    main()
