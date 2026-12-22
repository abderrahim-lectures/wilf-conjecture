# Exact checkers: shallow target paper

Verifiers and certificates for the paper "The shallow target $W_0(S)\ge -p_q(S)$ in Wilf's conjecture: structural reductions, logical relations and the gap to Wilf" (v2).

The directory keeps the relative layout of the research workspace so the commands run from this directory (exact Python integers only). No reports, logs, binaries or Python caches are included.

- `python3 .ultramath/smxy8m0vs/m2/verify.py` checks the profile identities, the tree-edge target-slack formula on 93,142 semigroups of genus at most 20, the one-step and multi-step truncation formulas, the 1,710 ordinary boundary cases, the shifted-family examples and the gluing samples. It compares the recomputed result with `certificate.json` and prints `ALL EXACT CHECKS PASSED`.
- `python3 .ultramath/smxy8m0vs/m8/verify.py` checks the slack identities and implication criteria on 25,104 valid Kunz vectors in the box 2 <= m <= 8, 1 <= k_i <= 5, the two witnesses S_1 = <4,10,11,17> and S_2 = <6,14,15,16,17,25> (including the 723 proper S_1-ideals) and two near-miss semigroups. It compares the recomputed result with `certificate.json` and prints `ALL EXACT CHECKS PASSED`.
- The Easy-axiom I directories (`smxy8m0vs/m1`, `m3`, `m5`, `m7`) hold the v2 small-deficit, equality-layer, structured-class and partial-(C1)-(C3) verifiers with their certificates: `m1/verify.cpp` (86,291,966 Kunz rows, 13 equality rows), `m3/verify.py` with `semigroup_utils.py` and `box_scan.cpp`, `m5` (boxes, random families, depth-four and (C3) scans), and `m7/verify_pair_bound.py` (partition bound and strict-parent identities).
- The Easy-axiom II directories (`smxy9deys/m1`, `m3`, `m5`, `m6`, `m7`, `m8`) hold the v2 follow-up checks: the Bacher conductor route (`m5/verify_q45_L18_bacher.py`), the implication verifiers (`m7/verify_implications.py`, `m8/verify_implications.py` with `certificate.json`), the 24-box scanner (`m8/box_scan.cpp` and `run_all.sh`), the two-p_2 count (`m1/verify_m6.py`), the sequence checks (`m3/verify_m3.py`), and the depth-four and (C3) sources (`m6/`).

SHA256 sums of all files are in `SHA256SUMS`.
