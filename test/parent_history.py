#!/usr/bin/env python3
"""Check linter_parent -H on made-up histories of the two sessions in test/parent.

Usage: test/parent_history.py   (ISABELLE names the executable, default `isabelle`; HG adds Mercurial)

The library's theory gets slow. Edits to the client alone repay the library's heap. Edits to the
library do not, as each one builds the heap again.
"""

import atexit
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ISABELLE = os.environ.get("ISABELLE", "isabelle")
SLOW = r"""ML \<open>val _ = Isabelle_System.bash "sleep 2"\<close>

end"""
CLIENT, LIB = "parent/client/Parent_Client.thy", "parent/lib/Parent_Lib.thy"


def run(*command, cwd=None):
    done = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    if done.returncode:
        sys.exit(f"{' '.join(command)}\n{done.stdout}{done.stderr}")
    return done.stdout


def commits(repo, file, tool):
    if tool == "git":
        run("git", "init", "-q", cwd=repo)
        save = ["git", "-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qam", "edit"]
        run("git", "add", ".", cwd=repo)
        run(*save, cwd=repo)
    else:
        run(tool, "init", cwd=repo)
        save = [tool, "commit", "-A", "-q", "-u", "test", "-m", "edit"]
        run(*save, cwd=repo)
    for _ in range(40):
        with (repo / file).open("a") as f:
            f.write("\n")
        run(*save, cwd=repo)


def suggested(test, *history):
    out = test.parent / "out.tsv"
    run(ISABELLE, "linter_parent", "-d", str(test), "-O", str(out), *history, "Linter_Parent_Client")
    header, row = [line.split("\t") for line in out.read_text().splitlines()]
    return dict(zip(header, row))["new_parent"]


def main():
    if "HG" in os.environ:   # linter_parent looks for hg on the path
        os.environ["PATH"] = f"{Path(os.environ['HG']).parent}:{os.environ['PATH']}"
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp).resolve() / "test"
        test.mkdir()
        shutil.copy(HERE / "ROOT", test)
        for name in ("parent", "simp_hygiene", "imports", "imports_ex"):
            shutil.copytree(HERE / name, test / name)
        for thy in HERE.glob("*.thy"):
            shutil.copy(thy, test)
        lib = (test / LIB).read_text()
        (test / LIB).write_text(lib[:lib.rindex("end")] + SLOW + "\n")
        run(ISABELLE, "build", "-c", "-d", str(test), "-o", "build_timing_threshold=0",
            "Linter_Parent_Lib", "Linter_Parent_Client")

        # the builds went to the user's heap store
        atexit.register(subprocess.run, [ISABELLE, "build", "-c", "-n", "-d", str(HERE),
                                         "Linter_Parent_Lib", "Linter_Parent_Client"], capture_output=True)
        wrong = []
        def expect(name, want, *history):
            got = suggested(test, *history)
            print(f"{name}: {got or 'keeps its parent'}")
            if got != want:
                wrong.append(name)

        expect("no history", "Linter_Parent_Lib")
        for tool in ["git"] + ([os.environ["HG"]] if "HG" in os.environ else []):
            for file, want in ((CLIENT, "Linter_Parent_Lib"), (LIB, "")):
                sources = {f: (test / f).read_bytes() for f in (CLIENT, LIB)}
                commits(test, file, tool)
                expect(f"{Path(tool).name}, edits to {Path(file).name}", want, "-H", str(test))
                shutil.rmtree(test / (".git" if tool == "git" else ".hg"))
                for f, data in sources.items():
                    (test / f).write_bytes(data)
        sys.exit(f"wrong: {', '.join(wrong)}" if wrong else 0)


if __name__ == "__main__":
    main()
