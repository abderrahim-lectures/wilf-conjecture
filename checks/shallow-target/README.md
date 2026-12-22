# Exact checkers: shallow target paper

Verifiers and certificates for the paper "The shallow target $W_0(S)\ge -p_q(S)$ in Wilf's conjecture: structural reductions, logical relations and the gap to Wilf".

The directory keeps the relative layout of the research workspace so both commands run from this directory (exact Python integers only):

- `python3 .ultramath/smxy8m0vs/m2/verify.py` checks the profile identities, the tree-edge target-slack formula on 93,142 semigroups of genus at most 20, the one-step and multi-step truncation formulas, the 1,710 ordinary boundary cases, the shifted-family examples and the gluing samples. It compares the recomputed result with `certificate.json` and prints `ALL EXACT CHECKS PASSED`.
- `python3 .ultramath/smxy8m0vs/m8/verify.py` checks the slack identities and implication criteria on 25,104 valid Kunz vectors in the box 2 <= m <= 8, 1 <= k_i <= 5, the two witnesses S_1 = <4,10,11,17> and S_2 = <6,14,15,16,17,25> (including the 723 proper S_1-ideals) and two near-miss semigroups. It compares the recomputed result with `certificate.json` and prints `ALL EXACT CHECKS PASSED`.

Each directory contains only the verifier and its certificate data. SHA256 sums of all files are in `SHA256SUMS`.
