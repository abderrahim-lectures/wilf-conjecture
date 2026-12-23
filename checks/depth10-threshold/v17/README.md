# Depth-ten threshold v17 checkers

Exact checkers for the new finite results of Paper 12 v17. Commands run from
this directory (`checks/depth10-threshold/v17/`) unless stated.

The exact certificates are under `research/corrected-depth-6/`. The two
shared inputs copied here from the v14 and v16 packages are
`research/corrected-depth-4/audit_m6_chain_margin/out/cap_table_ext_17_200.jsonl`
(the cap table), `research/corrected-depth-4/audit_m3_boolean/certificate.json`
(the Boolean table through $q=200$), `research/corrected-q1112/verify_certs.py`
and `research/corrected-general-q10/q11_q12/models_Q.py` (the Farey cell list).

## Depth 27 complete (Lemma `lem:q27certs`, Theorem `thm:q27all`)

```sh
cd research/corrected-depth-6/depth27_full
python3 verify_depth27_par.py
```

It recomputes $J_{\min}(27,n)$ and the residual universe of 4,048 profiles
from the diagonal-chain bound, verifies the 4,630 exact rational dual records
on 2,092 profiles, the margin coverage of 1,956 profiles, the 204 boundary
records for 51 profiles and the coarse containment in 424 fine cells. It
prints `DEPTH 27 PARALLEL EXACT VERIFICATION PASSED`. The residual file has
SHA-256 `b0c03a23...f023a7d`, the boundary file `b55b72fc...23ef43`.

## Depth 28 boundary (Lemma `lem:coarsecell`, Theorem `thm:boundarycoarse`)

```sh
cd research/corrected-depth-6/depth28_boundary
bash run_all.sh
```

It verifies the 212 coarse-cell records for 53 boundary profiles and checks
coarse containment in all 460 fine Farey cells of order 28. It prints
`FAST BOUNDARY EXACT VERIFICATION PASSED q=28`. The file has SHA-256
`d38ab1d8...dc776`.

## Depth-3 minima and cell-wise $n=4$ bounds (Theorems `thm:supportq3`, `thm:cellwisen4`)

```sh
cd research/corrected-depth-6/support_m8_q3
bash run_all.sh
```

It checks the 15 depth-3 witnesses and finite tables and the 460 cell-wise
dual records (416 for $n=4$, 20 at $q=3$, $n=5$, 24 at $q=3$, $n=6$). It
prints `ALL SUPPORT-Q3 N4/N5/N6 AND CELLWISE N4 VERIFICATIONS PASSED`. The
certificates have SHA-256 `a47957b4...84ee4`, `fa236e4b...b0453` and
`b5afb959...8ba63a`.

## $q=4$, $n=4$, profile $(3,1,0)$ window (Lemma `lem:supportq4win`, Theorem `thm:supportn4q4`)

```sh
cd research/corrected-depth-6/support_m5_q4/q4_prof31_window
bash verify.sh
```

It compiles the two exact C++ programs, reruns the $m\le50$ enumeration
(6,566,867 semigroups, minimum 4) and the arithmetic box $m=51,\dots,80$,
$\rho\le7$ (30,036,680 tuples), and runs the exact Python verifier. It prints
`VERIFY.SH: ALL CHECKS PASSED`.

## $q=9$, profile $(1,2,0^6)$ (Theorem `thm:supportmin9p2`)

```sh
cd research/corrected-depth-6/support_m6_q9
bash run_all.sh
```

It checks 10 SHA-256 inputs, the witness `<19,45,46> union [166,infty)` with
$W_0=-1$, the 276 bad strata and 1,752 dual entries, the $\alpha=0$ scan and
the exact global minimum on $\alpha\le1/3$. It prints
`Q9 PROFILE 2 EXACT VERIFICATION PASSED`.

## Farey exception profiles (Theorem `thm:fareyprogress`)

```sh
cd research/corrected-depth-6/farey_m7
python3 verify_m7_extra.py
```

It verifies 41 profiles (30 moment/shadow, 9 downward-closure, 2
branch-and-bound) by 758 exact dual and Farkas checks and writes the 72-profile
remaining list with SHA-256 `c9112c41...4944a21`. It prints
`M7 EXTRA EXACT VERIFICATION PASSED`.

## Complete Boolean classification (Theorems `lem:boolT`, `lem:boolS`, `thm:boolclass`, Corollaries `cor:boolsporadic`, `cor:boolstrip`)

```sh
cd research/corrected-depth-6/boolean
python3 verify_boolean_classification.py
```

It checks the reduction identities on 1,073 cells, the literal condition on
2,747 cells with $q\le70$ and 25,450 cells with $201\le q\le300$, the 20,882
table cells, the 22,648 thresholds and the strip lists. It prints
`BOOLEAN SPORADIC CLASSIFICATION VERIFICATION PASSED`; the certificate has
SHA-256 `b50cbc01...99c9ee5`.

## All published checks at once

```sh
cd research/corrected-depth-6
bash verify.sh
```
