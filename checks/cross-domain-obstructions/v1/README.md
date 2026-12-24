# Paper 28 — cross-domain obstructions (v1)

Exact checkers for the finite assertions of "Cross-domain obstructions to Wilf's conjecture: matching, Hilbert functions, sumsets and tree leaves" (Paper 28 v1).

Run the packages from this directory with the OMM relative layout:

```sh
bash research/cross-domain-connections/m1-divsets-graph/run.sh
bash research/cross-domain-connections/good-semigroups/run.sh
bash research/cross-domain-connections/m3-semimodules/run.sh
bash research/cross-domain-connections/hilbert-functions-m4/run.sh
bash research/cross-domain-connections/m5-kunz-polytope/run.sh
bash research/cross-domain-connections/sumset-levels-m6/run.sh
bash research/cross-domain-connections/tree-transforms-m7/run.sh
bash research/cross-domain-connections/audit-m8/run_all.sh
```

Dependencies: Python 3 and its standard library (exact `int` and `fractions.Fraction` arithmetic), `g++` for the C++ Kunz enumerator in `m1`, `scipy` for `m1`, and `pysat` for the SAT enumeration in `good-semigroups/verify_enum.py`. The `m1` and `sumset-levels-m6` scripts also write their own `.out` logs and `SHA256SUMS`; the reports `report.md` are not part of this public directory. All finite assertions use exact integer or rational arithmetic.
