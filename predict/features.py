# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["pandas==2.3.*", "pyarrow"]
# ///
"""Write steps.parquet: one row per searched step, with its features and what the search found.

    uv run predict/features.py TABLES AFP_THYS predict/steps.parquet
"""
import argparse
import re
from pathlib import Path

import pandas as pd

SYMBOL = re.compile(r"\\<\^?[A-Za-z0-9_']+>|\r\n|.", re.S)
COMMAND = re.compile(
    r"^\s*(lemma|theorem|corollary|proposition|have|hence|show|thus|obtain|next|qed|proof|apply|done|by|end|"
    r"definition|fun|function|text|section|subsection|also|finally|moreover|ultimately|then|with|from|using|"
    r"unfolding|fix|assume|case|let|note|lemmas|declare|context|instance|"
    r"subgoal|defer|prefer|back|supply|include|including|sorry|oops|interpret|interpretation|consider|define)\b")
GOAL = re.compile(r"\b(?:lemma|theorem|corollary|proposition|have|hence|show|thus|obtain)\b")
METHODS = ("auto simp simp_all force fastforce blast metis smt meson fast linarith arith presburger algebra eval "
           "code_simp normalization transfer induct cases rule intro clarsimp vcg sos argo satx").split()


def searches(tables):
    search, positions, results = (pd.read_parquet(tables / f"{name}.parquet")
                                  for name in ("search", "goal_positions", "search_results"))
    joined = (search[["id", "entry", "initial_ms"]]
              .merge(positions[["goal", "file", "symbol"]], left_on="id", right_on="goal")
              .merge(results[["goal", "paired", "search_ms", "kind", "gain_ms"]], on="goal"))
    return joined.fillna({"gain_ms": 0}).sort_values("id")


def source(afp, entry, file):
    direct = afp / entry / file
    return direct if direct.is_file() else next((afp / entry).rglob(Path(file).name))


def step_text(text):
    first, *rest = text.split("\n")
    lines = [first]
    for line in rest:
        if COMMAND.match(line) or not line.strip():
            break
        lines.append(line)
    return " ".join(lines)


def features(step, before):
    goal = GOAL.split(before)[-1]
    used = " ".join(re.findall(r"\b(?:using|from|with|unfolding)\b([^\"]*)", goal))
    names = re.findall(r"[A-Za-z][\w'.]*", step[2:])
    return {
        "step_len": len(step), "names": len(names), "goal_len": len(goal), "using": len(used.split()),
        "commas": step.count(","), "semis": step.count(";"), "plus": step.count("+"), "brackets": step.count("["),
        "two_methods": bool(re.match(r"by\s*\(.*\)\s*\(|by\s+\w+\s+\w+", step)),
        "has_only": " only" in step, "adds": "add:" in step, "dels": "del:" in step,
        "intros": "intro" in step, "elims": "elim" in step or "dest" in step, "splits": "split" in step,
        "defs": len(re.findall(r"_def\b", step + used)),
        "terminal_show": bool(re.search(r"\b(show|thus)\b", before[-len(goal) - 8:])),
        "toplevel": bool(re.search(r"\b(lemma|theorem|corollary|proposition)\b", before[-len(goal) - 14:])),
        "quant": len(re.findall(r"\\<(?:forall|exists|And)>", goal)), "arrows": goal.count("rightarrow>"),
        "lets": goal.count("let "), "ifs": goal.count("if "), "numerals": len(re.findall(r"\b\d+\b", goal)),
        "first": next((name for name in names if name in METHODS), "other"),
        **{"m_" + method: method in names for method in METHODS},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("tables", type=Path, help="folder with the search tables")
    parser.add_argument("afp", type=Path, help="thys folder of afp-2026-10-01")
    parser.add_argument("output")
    args = parser.parse_args()

    symbols, rows = {}, []
    for row in searches(args.tables).itertuples():
        path = source(args.afp, row.entry, row.file)
        if path not in symbols:
            symbols[path] = SYMBOL.findall(path.read_bytes().decode("utf-8", "replace"))
        # logged positions count Isabelle symbols from 1
        start = row.symbol - 1
        text = "".join(symbols[path][start:start + 1500])
        if not re.match(r"by\b", text):
            raise SystemExit(f"no `by` at symbol {row.symbol} of {path}")
        rows.append({
            "id": row.id, "entry": row.entry, "paired": row.paired, "initial_ms": row.initial_ms,
            "search_ms": row.search_ms, "hit": pd.notna(row.kind), "gain_ms": row.gain_ms, "kind": row.kind,
            **features(step_text(text), "".join(symbols[path][max(0, start - 3000):start]))})
    steps = pd.DataFrame(rows)
    steps.to_parquet(args.output)
    print(len(steps), "steps,", int(steps.hit.sum()), "with a faster replacement")


if __name__ == "__main__":
    main()
