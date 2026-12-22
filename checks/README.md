# Exact checkers

Standalone Python 3 checkers (standard library only, exact integer and rational arithmetic) for the finite computations recorded in the papers.

- `band-calculus/`: paper "The band-polytope bound in Wilf's conjecture: exact calculus, non-attainment and a general-profile strengthening". Run `python3 verify_m1.py` and `python3 verify_m7.py` from this directory; each prints PASS and writes its certificate next to the script.
- `mechanical-tables/`: paper "Mechanical Apéry tables: realisable saturated band profiles and strong-form near-misses in Wilf's conjecture". Run `python3 verify.py` from this directory; it prints `ALL CHECKS PASSED`, writes `certificate.json` and takes about 6 seconds.
- `counterexample-obstructions/`: paper "Obstructions to counterexamples in Wilf's conjecture" (Paper 21 v4), Remark refuting $\delta\le(e-2)q$ and $u\le2t$. Run `python3 verify_witnesses.py` from this directory; it prints PASS.
- `codimension-stratified/`: papers "Codimension-stratified bounds for Wilf's conjecture" v2 (Paper 26 v2). The accepted member verifiers live in `m2/`, `m6/`, `m7/` and `m8/`; each directory holds `verify.py`, `run.sh`, `report.md` and `certificate.json`. Run `bash run.sh` from a member directory; it prints all exact checks passed. The coordinator report is `REPORT.md`.
- `topheavy-boundary/`: paper "Top-heavy exclusion at depths five and six in Wilf's conjecture" v8 (Paper 15 v8). Run `python3 verify_wneg_constant3.py` from this directory; it prints `ALL EXACT CHECKS PASSED` and checks the family, the 87-case audit and the explicit instances. `exhaustive_wneg_scan.cpp` is the exact integer exhaustive scan and `exhaustive_scan_out.txt` is its saved output.
