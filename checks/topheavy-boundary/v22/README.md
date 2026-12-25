# Top-heavy boundary v22 checkers

Exact checkers for the new results of Paper 15 v22 (Section "Beyond twelve: the cell (6,42), direct Kunz m=39, and updated walls" and the updated Propositions on the K=7 and K=12 walls).

- **Theorem `thm:cell642`**: the cell (6,42) is excluded, so every minimal-depth counterexample with q=6 satisfies |L| >= 43. The package `.ultramath/smy1s4cae/m7/` holds the 329,917 exact rational Farkas certificates, 75,117 sharpened-window and 15,065 width certificates, the 88,664 width-feasible rows, the canonical search rows over 926,330,914 nodes and the verifier scripts.
- **Theorem `thm:directsearch39`**: the direct Kunz cells (7,39) and (8,39) are excluded (4,361,364 and 18,686,322 rows; 2,123,649,935 and 6,235,129,936 nodes); the cell (9,39) is a partial wall of 68 of 155 shards over 4,191,919,112 nodes. The package `.ultramath/smy1s4cae/m2/` holds the row meta files, logs and verifier scripts.
- **Proposition `prop:k7p4wall`**: the K=7 near-miss search is complete for p_4=6..25 (560 cases, 439,353,165 nodes) and leaves p_4 >= 26 open. The package `research/topheavy-beyond-12/D_m6_K7_K13/k7/` holds the log and scripts.
- **Proposition `prop:k13walls`**: the K=13 stream has 867,105,546 solutions and 14,087 signatures; the forced-both wall is 95,622 of 266,204 cases over 2,606,555 nodes with residual 170,582, and the reduced non-forced wall is 1,882 of 869,973 cases over 610,057 nodes with residual 868,091. The certificate is `D_m6_K7_K13/k13_search/logs/k13_search_certificate.json`.
- **Proposition `prop:typeIn16screen`**: the n=16 type-I screen has 495,300,413 rows, 15,668 survivors and the disjoint partition 4,865 + 10,659 + 62 + 82; the 82 residual rows are not excluded. The package `research/topheavy-beyond-12/D_typeI_n16/` holds the data, logs and scripts.
- **Proposition `prop:frontierwalls12`**: exact partial walls for (4,40) (3,303 of 3,343 rows, 15,383,778,308 nodes, 40 residual), (5,39) (629 of 26,372 chunks, 13,469 of 39,212 rows, 6,505,200,560 nodes), (7,43) (109 of 283 shards, 5,469,000 of 14,104,928 rows, 7,641,181,126 nodes), (10,38) (223 of 390 shards, 111,500,000 of 194,586,675 rows, 11,448,121,728 nodes) and (9,39).
- **Propositions `prop:k12walls` and `prop:topheavyaudit`**: updated K=12 walls (forced-both 106,675 of 116,858 cases over 75,898,331 nodes with residual 10,183; non-forced 267,455 of 348,219 cases over 58,924,788 nodes with residual 80,764); the general top-heavy audit (106,985 Kunz vectors, five refuted candidates, delta minimum floor(q/2)-1 for q=4..30, and the P_62 non-realisations at q=4,5,6).

## One reproduction command

```sh
bash verify.sh
```

It prints `V22_VERIFY_PASSED` in a few seconds. `verify_v22.py` checks the shipped certificate counts and hashes, parses every shipped search shard to recompute node totals and zero leaf/found counts, and checks the pinned summaries of the recovered packages.

## What is stored and what is not

The package keeps the Open Math OS relative layout under `research/` and `.ultramath/` so the verifier paths run from this directory. Excluded from this repository: the OMM report files, chat transcripts, `.out` and `.err` logs, compiled binaries, `__pycache__`, and the bulk raw inputs over 5 MB (the 925 MB signature lists, the multi-gigabyte allowed and case files, and the chunk inputs). Their SHA-256 values are pinned in the shipped meta files and certificates and remain in the Open Math OS project, where the packages' own `run_all.sh --saved-only` commands are the full reproduction path. The recovered wall summary `research/topheavy-beyond-12/recovered/verify_recovered_full.log` pins the exact current counts for the m1, m2, m3, m8 and m10 packages; the older saved snapshot `m1/.../wall_state.json` is kept for provenance only.
