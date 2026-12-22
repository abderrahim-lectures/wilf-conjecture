# Top-heavy boundary v11: new exact checkers

The directories `m1`, `m3` and `m5` hold the verifier sources and certificate data for v11:

- `m3/` — type-I depth-four exclusion through `n <= 15`: `verify_n15.py`, `src/verify_n15.cpp`, the positive-control scripts, the corrected-screen data `data/survivors_n15_merged_3762rows.txt`, and `run.sh`.
- `m1/` — the six-cell exclusion `(5,32)..(5,35),(6,36),(6,37)`: `scripts/search_v7.cpp`, `scripts/verify_sharp_ours.py` and `run_all.sh`.
- `m5/` — the `K = 8` open signatures: `work/search_k.cpp`, `work/verify_k8_open.py`, `work/verify_pruning.py`, `work/verify_set_formulas.py`, `work/verify_d3.py`, `work/verify_k8_trans.py`, `work/brute_crosscheck.py`, the inputs `work/allowed_k8.txt` and `work/cases_k8.txt`, the summaries `outputs/k8_open_summary.json` and `outputs/k9_partial_summary.txt`, and `run_all.sh`.

Only sources and small certificate or summary files are kept; binaries, logs and Python caches are excluded.
