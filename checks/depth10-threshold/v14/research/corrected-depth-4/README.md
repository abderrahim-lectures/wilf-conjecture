# research/corrected-depth-4

Coordinator package for `results/corrected-depth-4.md` (swarm `smxyigmus`).

Single reproduction command (about 25--35 minutes; exact arithmetic only in assertions):

```sh
bash research/corrected-depth-4/verify.sh
```

Accepted member packages (copied read-only sources; originals remain in `.ultramath/smxyigmus/`):

* `audit_m5_boolean/` — analytic Boolean truncation-defect proofs and q=17..200 table.
* `audit_m3_boolean/` — independent analytic Boolean proofs, exact boundary formulas, fixed-n asymptotics, q=17..200 table.
* `audit_m7_lean_boolean/` — Lean 4 kernel-checked archive for the Boolean truncation defect.
* `audit_m6_chain_margin/` — diagonal-chain cap reduction, cap table q=17..200, margin propagation (run.sh path to the pre-existing cap_table adjusted for this location).
* `audit_m1_completion/` — 73 completion layers q=5..18 (65 CNF/8 scan-only), see `COORDINATOR_ERRATUM.md` for the 33-new-layer count and why the q=4 branch-and-bound outputs are exploratory only.
* `audit_m2_depth23_25/` — exact dual certificates closing depths 23, 24, 25 (q26 partial slices omitted from this copy; retained in `.ultramath/smxyigmus/m2/`).
* `audit_m8_support_farey/` — 148-profile reproduction, q=8/q=9 support minima, 780 cell-wise duals, 23 full-CAD records, 35/148 Farey resolutions; see `COORDINATOR_ERRATUM.md` on gcd(m,b0,b1)=1 not being required.
* `verify_erratum_m8.py`, `add_axiom_nodes.py`, `logs/`.

No edits to `paper/` or `ledger/` were made.
