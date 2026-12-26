# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["numpy==2.3.*", "pandas==2.3.*", "pyarrow", "scikit-learn==1.8.*"]
# ///
"""Fit the formula that faster_step uses to order its search, and write its weights.

    uv run predict/export.py etc/faster_step_weights.tsv
"""
import sys
from pathlib import Path

import numpy as np
import pandas as pd
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import roc_auc_score
from sklearn.model_selection import GroupKFold
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler

COUNTS = ["step_len", "goal_len", "names", "using", "initial_ms"]
FLAGS = ["two_methods", "has_only"]


def inputs(steps):
    counts = np.log1p(steps[COUNTS].astype(float))
    methods = [name for name in steps if name.startswith("m_")]
    return pd.concat([counts, steps[methods + FLAGS].astype(float)], axis=1)


def formula():
    return make_pipeline(StandardScaler(), LogisticRegression(C=.02, max_iter=500))


def main():
    steps = pd.read_parquet(Path(__file__).with_name("steps.parquet"))
    steps = steps[(steps.search_ms > 0) & steps.paired].reset_index(drop=True)
    x, hit = inputs(steps), steps.hit.astype(int)
    chance = np.zeros(len(steps))
    for train, test in GroupKFold(5, shuffle=True, random_state=0).split(x, hit, steps.entry):
        chance[test] = formula().fit(x.iloc[train], hit[train]).predict_proba(x.iloc[test])[:, 1]
    print(f"AUC on unseen entries {roc_auc_score(hit, chance):.3f}")

    scale, model = (step for _, step in formula().fit(x, hit).steps)
    weights = model.coef_[0] / scale.scale_
    intercept = model.intercept_[0] - (weights * scale.mean_).sum()
    with open(sys.argv[1], "w") as out:
        for name, weight in [("intercept", intercept), *zip(x.columns, weights)]:
            print(name, f"{weight:.5f}", sep="\t", file=out)


if __name__ == "__main__":
    main()
