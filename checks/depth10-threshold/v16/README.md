# Depth-ten threshold v16 checkers

Exact checkers for the new finite results of Paper 12 v16. Commands run from this directory (`checks/depth10-threshold/v16/`) unless stated.

## Coarse four-cell boundary theorem (Theorem `thm:boundarycoarse`, Lemma `lem:coarsecell`)

```sh
cd research/corrected-depth-5/audit_m2_boundary_fast
bash run_all.sh
```

Checks 3,980 fine Farey cells for $q=5,\dots,27$ and all 1,156 rational dual records on 289 boundary profiles for $q\in\{8,\dots,16,26,27\}$. It prints `ALL M2 SMXZ9SN7U COARSE BOUNDARY CERTIFICATES VERIFIED EXACTLY`. The shared model files `research/corrected-q1112/verify_certs.py` and `research/corrected-general-q10/q11_q12/models_Q.py` are included here.

## Support minima at $q=9$ and $q=4,n=4$ (Theorems `thm:supportmin89`, `thm:supportn4q4`)

q=9 profiles (needs sympy):

```sh
cd research/corrected-depth-5/audit_m5_support_q9
uv run --offline --with sympy bash run_all.sh
```

The fast verifier rechecks all saved inputs by SHA, the LP dual, the exact CAD query certificate, the finite $m\le182$ log, the 28 bad-strata exclusions and both witnesses. It prints `ALL Q=9 PROFILE (3,0^6) CHECKS PASSED` and `PLUS q=9 PROFILE (2,1,0^6) ...`.

$q=4, n=4$:

```sh
cd research/corrected-depth-5/audit_m8_support_n4
bash verify.sh
```

It re-runs the $q=4$, $M=50$ enumeration and checks the duals and witnesses. It prints `ALL VERIFICATIONS PASSED`.

## Boolean all-$q$ failure for $n=3,4$ (Theorem `thm:boolsmalln`)

```sh
cd research/corrected-depth-5/coordinator_boolean_n34
python3 verify.py
```

It checks the finite ranges $q\le35$ ($n=3$) and $q\le180$ ($n=4$) and the polynomial tails. It prints `ALL CHECKS PASSED: (BT) fails for n=3,4 and all q>=4`.

## Boundary family and Kunz scans (Theorems `thm:boundaryfamily`, `thm:kunzscans`)

```sh
cd research/corrected-depth-5/audit_m4_kunz_boundary
bash reproduce.sh
```

It checks the family $S_q$ for $q=4,\dots,200$ and the exact Kunz scans at depths 26--29. It prints `D6 REPRODUCTION PASSED`.

## CAD-query erratum (Remark `rem:cadquery`)

```sh
cd research/corrected-depth-5/coordinator_cad_erratum
uv run --offline --with sympy python verify_q9_refutation.py
```

It checks two exact interior points with $C=-15$ below the reported threshold and prints `ALL VERIFICATIONS PASSED`.

## Trust-base audit and erratum (Remark `rem:m1erratum`)

```sh
cd research/corrected-depth-5/audit_m1_trust_audit
bash reproduce.sh
```

The five scripts check 175 cap duals, 19,228 cap-table records, 20,882 Boolean cells and the 148/113 Farey package, and record the $J_{\min}(q,3)$ formula erratum. `audit_boolean.py` takes several minutes. The scripts read the published depths 14 and 15 trees under `checks/depth10-threshold/` for the earlier inputs.

The top-level `SHA256SUMS` covers every published file in this directory.
