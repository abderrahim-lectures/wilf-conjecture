# Exact checkers

Standalone Python 3 checkers (standard library only, exact integer and rational arithmetic) for the finite computations recorded in the papers.

- `band-calculus/`: paper "The band-polytope bound in Wilf's conjecture: exact calculus, non-attainment and a general-profile strengthening". Run `python3 verify_m1.py` and `python3 verify_m7.py` from this directory; each prints PASS and writes its certificate next to the script.
- `mechanical-tables/`: paper "Mechanical Apéry tables: realisable saturated band profiles and strong-form near-misses in Wilf's conjecture". Run `python3 verify.py` from this directory; it prints `ALL CHECKS PASSED`, writes `certificate.json` and takes about 6 seconds.
- `counterexample-obstructions/`: paper "Obstructions to counterexamples in Wilf's conjecture" (Paper 21 v4), Remark refuting $\delta\le(e-2)q$ and $u\le2t$. Run `python3 verify_witnesses.py` from this directory; it prints PASS.
