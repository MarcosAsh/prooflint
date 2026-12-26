# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["numpy==2.3.*", "pandas==2.3.*", "pyarrow", "scikit-learn==1.8.*"]
# ///
"""Rank slow steps by their chance of a faster replacement, on AFP entries the model has not seen.

    uv run predict/predict.py [--cap SECONDS] [--all]
"""
import argparse
from pathlib import Path

import numpy as np
import pandas as pd
from sklearn.ensemble import HistGradientBoostingClassifier, HistGradientBoostingRegressor
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import GroupKFold

SHARES = (.1, .2, .3, .5)
SEEDS = 5
TREES = dict(max_iter=120, learning_rate=0.05, max_leaf_nodes=12, min_samples_leaf=25, l2_regularization=1.0)
# known only after the search, or not a number
NOT_FEATURES = ["id", "entry", "paired", "search_ms", "hit", "gain_ms", "kind", "first"]


def predictions(steps):
    """Each step's hit chance, search cost and method hit rate, from models that never saw its entry."""
    x = steps.drop(columns=NOT_FEATURES).astype(float)
    x["log_ms"] = np.log(x.initial_ms.clip(lower=1))
    hit = steps.hit.astype(int)
    entries = steps.entry.unique()
    chance, cost, rate = np.zeros((3, len(steps)))
    aucs = []
    for seed in range(SEEDS):
        shuffled = dict(zip(entries, np.random.default_rng(seed).permutation(len(entries))))
        fold_chance = np.zeros(len(steps))
        for train, test in GroupKFold(5).split(x, hit, steps.entry.map(shuffled)):
            known, new = x.iloc[train], x.iloc[test]
            hits = HistGradientBoostingClassifier(**TREES, random_state=seed).fit(known, hit[train])
            costs = HistGradientBoostingRegressor(**TREES, random_state=seed).fit(known, np.log(steps.search_ms[train]))
            fold_chance[test] = hits.predict_proba(new)[:, 1]
            cost[test] += np.exp(costs.predict(new)) / SEEDS
            # shrink rare methods towards the overall rate
            overall = hit[train].mean()
            seen = steps.iloc[train].groupby("first").hit.agg(["sum", "size"])
            rates = (seen["sum"] + 10 * overall) / (seen["size"] + 10)
            rate[test] += steps["first"].iloc[test].map(rates).fillna(overall) / SEEDS
        aucs.append(roc_auc_score(hit, fold_chance))
        chance += fold_chance / SEEDS
    return chance, cost, rate, np.mean(aucs)


def curve(steps, score, rows):
    """Share of the saving found after each share of the search, the search needed for 90%, and the area."""
    order = rows[np.argsort(-np.asarray(score)[rows], kind="stable")]
    search = np.r_[0, np.cumsum(steps.search_ms.values[order])]
    saved = np.r_[0, np.cumsum(steps.gain_ms.values[order])]
    search, saved = search / search[-1], saved / saved[-1]
    return np.array([*np.interp(SHARES, search, saved), np.interp(.9, saved[1:], search[1:]),
                     np.trapezoid(saved, search)])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--cap", type=float, help="limit each step's search cost, as if no replacement were lost")
    parser.add_argument("--all", action="store_true", help="include the 674 steps searched with other time limits")
    args = parser.parse_args()

    steps = pd.read_parquet(Path(__file__).with_name("steps.parquet"))
    steps = steps[(steps.search_ms > 0) & (steps.paired | args.all)].reset_index(drop=True)
    if args.cap:
        steps["search_ms"] = steps.search_ms.clip(upper=args.cap * 1000)
        late = steps[steps.hit & (steps.search_ms == args.cap * 1000)]
        print(f"the cap could lose {len(late)} replacements and {late.gain_ms.sum() / steps.gain_ms.sum():.0%} of the saving")
    chance, cost, rate, auc = predictions(steps)
    time = steps.initial_ms
    orders = {
        "slowest first": time,
        "fastest first": -time,
        "cheapest predicted search first": -cost,
        "method hit rate": rate + time / 1e12,
        "method hit rate x time / cost": rate * time / cost,
        "model: chance": chance,
        "model: chance x time": chance * time,
        "model: chance x time / cost": chance * time / cost,
        "bound (known savings)": steps.gain_ms / steps.search_ms,
    }
    print(f"{len(steps)} steps in {steps.entry.nunique()} entries, {steps.hit.sum()} with a faster replacement; "
          f"AUC {auc:.3f}\n")
    print(f"{'% of the saving found after':34}" + "".join(f"{share:>7.0%}" for share in SHARES) + "   90% needs   area")
    rng = np.random.default_rng(1)
    everything = np.arange(len(steps))
    random = np.mean([curve(steps, rng.random(len(steps)), everything) for _ in range(50)], axis=0)
    for name, row in [("random", random), *((n, curve(steps, s, everything)) for n, s in orders.items())]:
        print(f"{name:34}" + "".join(f"{100 * value:7.1f}" for value in row[:4]) + f"{100 * row[4]:12.1f}{row[5]:7.3f}")

    print("\nmodel: chance, minus another order, 95% interval over entries")
    by_entry = [np.where(steps.entry == entry)[0] for entry in steps.entry.unique()]
    for other in ("fastest first", "cheapest predicted search first", "method hit rate"):
        gaps = []
        for _ in range(400):
            rows = np.concatenate([by_entry[i] for i in rng.integers(0, len(by_entry), len(by_entry))])
            gaps.append(curve(steps, chance, rows) - curve(steps, orders[other], rows))
        low, high = np.percentile(gaps, [2.5, 97.5], axis=0)
        print(f"{other:34}{100 * low[1]:5.1f} to {100 * high[1]:.1f} points after 20% of the search")


if __name__ == "__main__":
    main()
