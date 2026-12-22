# Exact checkers: shallow target paper

Verifiers and certificates for the paper "The shallow target $W_0(S)\ge -p_q(S)$ in Wilf's conjecture: structural reductions, logical relations and the gap to Wilf" (v2).

The directory keeps the relative layout of the research workspace so the commands run from this directory (exact Python integers only). No reports, logs, binaries or Python caches are included.

- `python3 .ultramath/smxy8m0vs/m2/verify.py` checks the profile identities, the tree-edge target-slack formula on 93,142 semigroups of genus at most 20, the one-step and multi-step truncation formulas, the 1,710 ordinary boundary cases, the shifted-family examples and the gluing samples. It compares the recomputed result with `certificate.json` and prints `ALL EXACT CHECKS PASSED`.
- `python3 .ultramath/smxy8m0vs/m8/verify.py` checks the slack identities and implication criteria on 25,104 valid Kunz vectors in the box 2 <= m <= 8, 1 <= k_i <= 5, the two witnesses S_1 = <4,10,11,17> and S_2 = <6,14,15,16,17,25> (including the 723 proper S_1-ideals) and two near-miss semigroups. It compares the recomputed result with `certificate.json` and prints `ALL EXACT CHECKS PASSED`.
- The Easy-axiom I directories (`smxy8m0vs/m1`, `m3`, `m5`, `m7`) hold the v2 small-deficit, equality-layer, structured-class and partial-(C1)-(C3) verifiers with their certificates: `m1/verify.cpp` (86,291,966 Kunz rows, 13 equality rows), `m3/verify.py` with `semigroup_utils.py` and `box_scan.cpp`, `m5` (boxes, random families, depth-four and (C3) scans), and `m7/verify_pair_bound.py` (partition bound and strict-parent identities).
- The Easy-axiom II directories (`smxy9deys/m1`, `m3`, `m5`, `m6`, `m7`, `m8`) hold the v2 follow-up checks: the Bacher conductor route (`m5/verify_q45_L18_bacher.py`), the implication verifiers (`m7/verify_implications.py`, `m8/verify_implications.py` with `certificate.json`), the 24-box scanner (`m8/box_scan.cpp` and `run_all.sh`), the two-p_2 count (`m1/verify_m6.py`), the sequence checks (`m3/verify_m3.py`), and the depth-four and (C3) sources (`m6/`).

SHA256 sums of all files are in `SHA256SUMS`.

## Version 7 exact checkers

The directories under `v7/` hold the accepted packages of 2026-12-22.

- `easy-axiom-5/m4/run_all.sh` builds and runs the deterministic C++ scan of 23,126,149 Kunz vectors (3 <= m <= 12, k_r <= 6) and the Python verifier `verify_m4.py` (66,487-row box, sharpness witnesses, the equality family T_{m,q} and 2,463 interval ideals with r=m). It checks the conductor inequality C(S) >= 0 and the slack formula at r=m.
- `easy-axiom-5/m3/run_all.sh` builds and runs the C++ scan of 5,016,876 Kunz vectors (2 <= m <= 12, q <= 5) and `verify.py` (68,563 ideal pairs in m <= 6, q <= 4, alpha <= 3). It checks the tail-deficit bound, u <= e - 1, G_margin >= 4 at E_0 = 1 and r >= e, and the conditional G lower bounds.
- `shallow-target-4/m6/verify.py` checks 61,525 Kunz vectors, the dominant-part arithmetic (62,992 pairs) and the partition consequence (8,084 partitions) behind the diagonal target theorem.
- `shallow-target-4/m4/verify.py` checks 149,078 Kunz vectors, 278,046 witness pairs, the weighted witness-degree inequality, the boundary D = q - 3 and the slice T = 0, rho = 0.
- `shallow-target-4/m5/verify.py` rebuilds 135 semigroups of the Delgado family, 12 of the B_3 family, 40 T_{m,k} and the depth-four target illustrations; it checks the all-profile threshold values Phi_q(3), Phi_q(4).
- `shallow-target-4/m2/verify.py` is the independent audit: 33,281 semigroups of genus at most 18, 153,835 witness-pair checks, 21,778 partitions, the profile table for xi = 4..9, and all 31 finite equality layers through 80,353,381 assignments.

## Version 8 exact checkers

The directories under `v8/` hold the accepted packages of the final reports of 2026-12-22.

- `easy-axiom-5/m1/run_all.sh` runs `verify.py` (6,310 weight-multiset rows, 211,866 Kunz rows, 597 residual-box rows) for the refined witness-pair bound, the clean node-1 ranges and the equality restriction.
- `easy-axiom-5/followup-m3/run_all.sh` builds and checks `scan_eta1.cpp` (ET1 output SHA-256) and runs `verify.py` (1,359,288 inequality rows, 9,501 restricted-H checks, 72 principal ideals) for the strict S4 theorem and the q=2 and r=1 formulas.
- `shallow-target-4/m7/verify.py` checks 733 assertions on the half-deficit families and the exact box with 102,756,465 profile rows for the h <= 3 target theorem.
- `shallow-target-4/m8/verify.py` builds and runs `layer_search.cpp` to check all 19 finite equality layers, the 64 shapes and 2 exceptional u=8 profiles, and the analytic u=8 exclusions.

## Version 9 exact checkers

The directories under `v9/` hold the accepted packages of the Shallow target V report of 2026-12-22:

- `m4/` — the `h=4` slice and the boundary `D=q-2` (`verify.py`, `pattern_scan.cpp`, `boundary_scan.cpp`).
- `m6/` — the whole `T=0` slice, the carry count, LB2 and the finite Kunz boxes (`verify.py`, `box_check.cpp`).
- `m2/` — the refined lower bound, the diagonal complement and the genus-22 census.
- `m3/` — the planar equality lemma and the shape `(1,2,2)` block budget.
- `m5/` — the independent `T=0` and pair-accounting verifiers and boxes.
- `m7/` — the all-Kunz and fixed-`h` boxes and the infinite `h=5` family.
- `m8/` — the `q=4`, `n=3` structural bound, the finite equality layers and `layer_search.cpp`.
- `coordinator/` — the independent `D=q-2` boxes and structural checks.

