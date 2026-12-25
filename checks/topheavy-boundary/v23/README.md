# Top-heavy boundary v23 checkers

Exact checkers and certificates for the new results of Paper 15 v23 (Section "Beyond thirteen: cells (4,40) and (5,39), type-I n=16, and extended walls").

- **Theorem `thm:cell440`**: cell (4,40) excluded; complete search of 3,343 rows over 20,729,644,137 nodes, with row 28 split into 49 exact branches. Certificate `research/topheavy-beyond-13/q4_L40_complete/results/search_certificate_complete.json`.
- **Theorem `thm:cell539`**: cell (5,39) excluded; 26,372 chunks and 39,212 rows over 9,381,021,753 nodes. Summary `research/topheavy-beyond-13/q5_L39_combined_check.log`.
- **Proposition `prop:typeIn16screen`**: all 82 residual n=16 rows excluded in 172 non-positive configurations. Certificate `research/topheavy-beyond-13/m4_typeI_K7/logs/shave82_certificate.json`.
- **Proposition `prop:k7p4wall`**: K=7 search complete for p4=6..36 (868 cases, 912,855,616 nodes). Package `research/topheavy-beyond-13/m4_typeI_K7/k7_ext/`.
- **Proposition `prop:k12walls`**: K=12 non-forced updated wall 279,078/348,219 (residual 69,141, 60,394,208 nodes); forced-both 106,675/116,858. State `research/topheavy-beyond-13/m7_K12_nonforced/K12_nonforced_resume/myaudit/state_latest.json` and `K12_forced_update/logs/k12_forced_update_certificate.json`.
- **Proposition `prop:uniformmacaulay`**: exact symbolic duals, 190,068 dual checks and row-filter counts in `research/topheavy-beyond-13/m1_uniform_inequalities/`.
- **Proposition `prop:frontierwalls12`**: updated direct Kunz walls at (10,38) (307/390 shards, 153,500,000 rows, 19,894,923,512 nodes) and (9,39) (79/155 shards, 39,500,000 rows, 5,208,416,373 nodes); certificates in `m5_q10_m38/` and `m2_m39/`.

## One reproduction command

```sh
bash verify.sh
```

It prints `V23_VERIFY_PASSED` in a few seconds. `verify_v23.py` checks the shipped certificates, counts, canonical hashes and summaries.

## What is stored and what is not

The package keeps the Open Math OS relative layout under `research/`. Excluded from this repository: the OMM reports, chat transcripts, `.out` and `.err` logs, compiled binaries, `__pycache__`, and the bulk raw row lists. Their SHA-256 values are pinned in the shipped certificates and remain in the Open Math OS project; the package's `run_all.sh --saved-only` is the full reproduction path there.
