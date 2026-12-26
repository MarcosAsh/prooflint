# Which slow steps have a faster replacement?

`faster_step` spends most of its time on steps where it finds nothing. This model ranks slow `by` steps by their chance of a faster replacement. The linter does not use it yet.

```
uv run predict/predict.py
uv run predict/predict.py --cap 60
```

On AFP entries it was not trained on, the ranking finds 76% of the saving in 20% of the search time. Fastest first finds 55%. With each step's search cost cut to 60 s, that is 67% against 23%, assuming the cap loses no replacement. It could lose up to 16 of the 413, worth 11% of the saving.

A few entries carry much of that result. On a random 30% of the entries, with the model trained on the rest, it finds 41% in 20% of the search time and fastest first finds 19%.

`steps.parquet` has the 3,039 steps of 3 s or more that the linter searched in the AFP of 1 October 2026. The results above use 2,365 of them, and `--all` adds the 674 searched with other time limits. `features.py` builds it from the search tables, which are not in this repository, and the AFP sources.

Ranking by chance was the best of three uses of the model tried on this data, and it has not been tested on new searches. Search time is summed over queries, some of which ran in parallel.
