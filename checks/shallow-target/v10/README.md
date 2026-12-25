# Paper 27 v10 exact checkers

Exact integer and rational verifiers for the new claims of Paper 27 v10.
Run each command from this directory (`checks/shallow-target/v10`).

- `easy-axiom-6/m3/verify_r1.py` (run `python3 easy-axiom-6/m3/verify_r1.py`):
  checks the algebra grid for the principal $S4$ bound, 2,348 semigroups and
  48,839 principal ideals, and the deficit-counting criterion on 9,537 ideals.
  Writes `easy-axiom-6/m3/certificate_r1.json` and prints `ALL CHECKS PASSED`.
- `easy-axiom-6/m6/verify.py` (run `python3 easy-axiom-6/m6/verify.py`):
  checks the depth-two semigroup $S_5$, its ideal with $H_{\rm margin}=2$,
  the ten canonical equality rows over $S_5$, and the exact scans recorded in
  `easy-axiom-6/m6/scans/`. Writes `easy-axiom-6/m6/certificate.json` and prints
  `ALL CHECKS PASSED`.
- `easy-axiom-6/m7/run_all.sh` (run `bash easy-axiom-6/m7/run_all.sh`): checks
  the $S_5$ counterexample and the finite residual of the Type I equality
  classification. Writes the two certificates in that directory.
- `shallow-target-6/m4/run_all.sh` (run `bash shallow-target-6/m4/run_all.sh`):
  checks the planar shapes, the $q\le142$ and $m\le2966$ bounds, and the
  elimination of $(2,2,4)$ and $(3,3,3)$ for the shape $(1,1,2)$ of $E_0$.
  Prints `ALL CHECKS PASSED`.
- `shallow-target-6/m5/run_all.sh` (run `bash shallow-target-6/m5/run_all.sh`):
  checks the exact enumeration for the shape $(1,2,2)$ of $E_0$: 15,566
  skeletons, 522,823 pairs, 28 core passes, 370 strip candidates and 0 full
  passes, with an independent C++ cross-check. Prints `ALL EXACT CHECKS PASSED`.
