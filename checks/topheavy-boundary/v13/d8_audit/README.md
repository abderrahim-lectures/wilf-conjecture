# D8 — independent soundness audit and shared verification tooling

Run all audits (exact integer/Fraction arithmetic; ~7-8 min on the shared VM):

```sh
bash research/topheavy-beyond-6/d8_audit/run_all.sh
```

Scripts:
* `scripts/lp_core.py` — independent exact Fraction verifier for the coarse,
  sharpened-window and width Hilbert–Macaulay LP certificates (models
  re-derived from `results/topheavy-beyond.md` Theorem 2.1 and Proposition 3.1;
  no import of m2/m3 generator or verifier code).
* `scripts/audit_q4_L30.py` — (q=4,|L|=30) 704,049-row independent
  re-enumeration, row predicate, all 15,301 LP/sharp/width certificates,
  exact partitions to 341 rows, LP model positive controls on actual
  semigroups, and tamper negative controls.
* `scripts/audit_d1_result.py` — independent audit of the D1 exclusion package
  (`research/topheavy-beyond-6/d1_q4_L30`): fresh compilation/rerun of
  `search_q4.cpp`, canonical SHA-256 `8780a95e...`, shards, positive controls.
* `scripts/audit_k9.py` — independent validation of all 2,655,082 K=9
  auxiliary solutions, SIG summaries, forced-bound-A-D3 reduction (299
  signatures / 4,163 cases), independent brute force of exact D3 tables
  m<=4,L<=60, byte-for-byte reproduction of D5's canonical data, K=9
  format/bounds check of `search_k`, and a K=3,4 brute cross-check.
* `scripts/audit_prunings.py` — source/binary SHA-256 inventory, package
  manifests, fresh compilation, m1/m8 pruning differential tests on positive
  controls (with all-prunings-disabled reference binaries), m8 baseline node
  count, and m7/m8/enum_m7 cross-enumerations.
* `scripts/audit_m2_all_certs.py` — all 44,601+3,761+465 certificates of the
  accepted m2 L=13..29 package re-verified with `lp_core.py`.
* `scripts/audit_D4_result.py` — independent cross-audit of the D4
  (q=7,|L|=40) exclusion package (`research/topheavy-beyond-6/D4`): fresh
  enumeration of 4,646,097 rows with both enumerators, verify_rows, 93-shard
  aggregation, fresh rerun of shard s000 (27,638,931 nodes), live 200-row
  control.

All logs of the last run are in `logs/`; `SHA256SUMS` lists artifacts.
See `REPORT.md` for claims, findings, exact counts and proved/checked/open
status.
