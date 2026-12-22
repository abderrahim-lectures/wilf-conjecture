# Depth-ten threshold v14 checkers

The directory `research/corrected-depth-4/` holds the exact verifier sources, small certificate files, synthetic tables and canonical outputs for the v14 results:

- `audit_m2_depth23_25/` — depths 23, 24 and 25: exact rational dual certificates for 2,247, 2,687 and 3,655 profiles (12,413, 14,349 and 16,579 records) and the canonical verifier output. The 25 missing boundary profiles at depth 26 are outside the claim.
- `audit_m6_chain_margin/` — the diagonal-chain cap bound, the exact cap table for 17 <= q <= 200 (19,228 records), the margin-propagation reduction and the canonical outputs.
- `audit_m8_support_farey/` — the support-{1,2} q = 8 minima, the partial q = 9 computation and 35 resolved Farey exception profiles (780 cell-wise duals), with the coordinator erratum on the gcd convention.
- `audit_m5_boolean/` and `audit_m3_boolean/` — analytic Boolean proofs and the exact table through q = 200.
- `audit_m7_lean_boolean/` — `BoolTruncationArchive.lean`, checks its axioms and records the finite table through q = 60.
- `audit_m1_completion/` — the 73 completion layers; the paper proof is in Paper 20 v11.

Single reproduction command from this directory (about 25-35 minutes):

```sh
bash research/corrected-depth-4/verify.sh
```

Only sources, certificates, tables and logs are stored. Report files, caches and compiled binaries are excluded. All assertions use exact integers or `fractions.Fraction`, except Lean terms where noted.
