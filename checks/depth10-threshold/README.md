# Certificates and verifiers for Paper 12 (wilf-depth10-threshold)

Exact rational dual certificates, cap certificates and search programs for the corrected general-profile bounds at depths 10 to 17 (base packages at depth 10: 1,360,408 profile-cell cases; the 720,216-case package for 3 <= n <= 9; depths 11 and 12: 378,224 cases and the residual profiles; depth 13: 6,952,440 cases; depths 16 and 17; the cap table for q = 17..26), the top-layer checks and the strong-failure threshold witness.

All commands run from this directory (`checks/depth10-threshold/`).

- Depth-10 base package: `bash research/corrected-general-q10/verify.sh` (manifest `research/corrected-general-q10/SHA256SUMS`); individual steps in `research/corrected-general-q10/verify.sh`.
- Depths 11 and 12: `bash research/corrected-q1112/verify.sh`; audits in `research/corrected-q1112-2/verify.sh` and `research/corrected-q1112-3/`.
- Depth-10 certificate package from the top-heavy-exclusion swarm: `cd .ultramath/smxwhtr8z/m2 && python3 audit_q10.py q10_B10_certs_n3_8.jsonl.gz q10_B10_certs_n9.jsonl.gz`.
- Depth-17 cap and profile dual records: `research/corrected-q1112-3/` and `.ultramath/smxxp7k8a/m6/` (`certs/cap_certs.jsonl`, `certs/new_q17.jsonl.gz`, `certs/new_q17_extra.jsonl.gz`); verifier `python3 .ultramath/smxxp7k8a/m6/scripts/verify_new.py`.
- Member verifiers for the auxiliary packages are under `.ultramath/smxx1gps0/`, `.ultramath/smxx1hage/`, `.ultramath/smxwy35aq/` and `.ultramath/smxy1oera/` (scripts in each member directory).

`SHA256SUMS` lists the checksum of every file in this directory. Compiled binaries, CNF scratch files, transcripts and logs are not included; the scripts regenerate them.


Version 17 (`v17/README.md`) holds the exact checkers for depth 27, the depth-28 boundary, the three $q=9$ support minima and the $q=4$, $n=4$ window, the depth-3 minima and cell-wise $n=4$ duals, the 41-profile Farey package and the complete Boolean truncation-defect classification. Run `bash verify.sh` from `v17/research/corrected-depth-6/`.


Version 18 (`v18/README.md`) holds the depth-28 residual package, the six-profile Farey package and the Lean certificate sources. Run `python3 verify_depth28_v2.py` from `v18/research/corrected-depth-6/depth28/` and `sh run_verify.sh` from `v18/research/corrected-depth-6/farey_m1/`.

Version 19 (`v19/README.md`) holds the complete depth-28 package, the exact reduction audit, the symmetry census and the Lean 4 certificate layer. Run `bash materialize.sh` from `v19/`, then `bash verify.sh` in `v19/research/corrected-depth-7/depth28_closure/` and the other commands in `v19/README.md`.

Version 20 (`v20/README.md`) holds the 12 further Farey exception profiles, the six exact support-$\{1,2\}$ $n=3$ minima at $q=8$ and $q=10$, and the independent depth-28 certificate packages m3 and m4. Run `bash materialize.sh` from `v20/`, then the commands in `v20/README.md`.
