# Depth 28: boundary complete, residual partial (2256 of 2651 certified; 395 open)

## Boundary (complete)

`certs/q28_boundary_fast.jsonl`: 212 coarse-cell records for the 53
boundary support-{1,2} profiles (n=27: 26 profiles/104 records; n=28:
27/108); SHA-256
`d38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776`.
Verified by `../depth28_boundary/verify_boundary_fast.py --q 28` and
`check_coarse_containment.py --qmin 28 --qmax 28` (460 fine cells).

## Residual (partial)

Exact margin reduction (`q28_margin.py`, `q28_margin_summary.json`):
q=28 residual universe = 4,984 profiles (Jmin table q=28: n=3 J=22 total
230; n=4 J=15 total 559; n=5 J=11 total 714; n=6 J=9 total 791; n=7
J=8 total 923; n=9 J=6 total 494; n=10 J=6 total 714; n=14 J=5 total
559). `margin_J` covers 2,282 profiles; `margin_profile` covers 51;
kept list = 2,651 profiles (`q28_residual_after_margin.jsonl`, SHA
`2745a61588f7339db72f49310465748db1518a6f4edbedd5cee1a05c1ab0daf2`).

**Certified part (2020 profiles, 3,397 records):**
* 1,781 free records (`certs/q28_residual.jsonl` pre-merge generation);
* 98 free (`q28_residual_A.jsonl`) + 101 free (`q28_residual_B.jsonl`);
* 37 free records from the float-first screening of the remaining list
  (`q28_scan_easy.jsonl`);
* 3 hard n=14 profiles (2,12,0^22), (3,11,0^22), (4,10,0^22) with the
  complete 460-cell bundle each (1,380 cell records) from
  `gen_extra3_q28.py` / `gen_cells_q28.py`.

Merged final certificate: `certs/q28_residual.jsonl` (3,397 records,
2,020 profiles; 2,017 free + 3 cell profiles x460; SHA-256
`259b2d3dc69d4f51af95eab9043840b40ef0114ed7933457da2b4d20890227c0`).

**m2 extension (236 profiles, 695 records):** `m2_extension/` holds the
source scripts/logs. Raw free slices `q28_free_slice*.jsonl` and
`q28_free_tail60.jsonl` had 257 lines but only 235 distinct profiles
(22 duplicates across slices); deduplicated as
`certs/q28_residual_m2_free.jsonl` (235 records, SHA
`274accab2ebf0e8f7a1f8efff11d9233d8a71f746370956f957676e35026cb30`).
One complete 460-cell bundle for p=(1,13,0^24) is
`certs/q28_residual_m2_cells.jsonl` (460 records, SHA
`34a512dbff6d5f57e0b4190d3dc1abbaf585e857a91d3ee5c165df7131553d68`).
Merged v2:`certs/q28_residual_v2.jsonl` (4,092 records = original 3,397 +
235 free + 460 cell, 2,256 profiles: 2,252 free + 4 cell profiles x460;
SHA `24b9272b3a02f38238108e38a1a818a6bf8ef5b8bc8613552143c4596c345290`);
native Lean `CertCheck 28` verifies all 4,092 records on all N variables
(bad=0, minLB=30; log `logs/verify_depth28_v2_lean.log`).

**Open residual v2 (395 kept profiles not certified):**
`q28_open_residual_v2.json` (395 entries: 75 at n=10, 320 at n=14; SHA
`46c982efaf7a36b6db81853d13a1426680299c035749ea03b4f1fb25e634ec9e`);
`q28_open_sorted_v2.jsonl` gives the same in sorted record form. The
original 631-list `q28_open_residual.json` and original 2,020-profile
file `certs/q28_residual.jsonl` (SHA `259b2d...`) are preserved.

## Verification

`check_v2_coverage.py` is a fast exact set/coverage check (no model
rebuild): records 3397+235+460=4092, certified 2256, open 395 (75 n=10,
320 n=14), disjoint union = kept 2651, complete 460-cell bundles; log
`../logs/check_v2_coverage.log`.

`verify_depth28_par.py` / `verify_depth28_v2.py` recompute
J_min(28,n)/residual universe (4984), check all residual records exactly
with `verify_certs.py` (all-coordinate dual check), check margin_J and
margin_profile coverage of the non-certified profiles, check the 212
boundary records and coarse containment (460 fine cells), and write the
exact uncovered list (`q28_open_uncovered.json` / `_v2.json`).

```sh
cd research/corrected-depth-6/depth28
VERIFY_PROCS=8 python3 verify_depth28_v2.py
```
