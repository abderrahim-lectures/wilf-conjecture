# Counterexample obstructions v6 checkers

- `m7/` — sparse layers tau=18..26 at q>=41: `verify.py`, `branches.py`, `check_transient.py`, `classify_eventual.cpp`.
- `m2/` — q=9, p_q=1 layers Delta=37,38: `verify_q9_layer.py`, `pairbound.py`, `sat_realise.py`, `sat_exist.py`, `filter_bound2.py`.
- `m5/` and `m8/` — n=5 local inequality, ballot bounds, the Boolean-cube BI/KB counterexample and rank-3 enumeration: Python and C++ sources.
- `m3/` — Lean files `Conj4.lean` and `PQ1PairCount.lean` with `run_all.sh`.
Only sources are kept; logs, binaries, oleans and caches are excluded.


Version 11 (`v11/README.md`) closes sparse layer $t=36$ and the $q=9$ layers $\Delta=43$ and $\Delta=44$; run `python3 research/counterexample-construction-7/scripts/verify_t36_dispatch.py` from `v11/`.
