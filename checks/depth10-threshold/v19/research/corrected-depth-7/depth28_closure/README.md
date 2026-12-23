# Depth-28 completion package (v3): all residual profiles closed

Coordinator package, `research/corrected-depth-7/depth28_closure/`.
All certificate assertions use exact Python `int` / `fractions.Fraction`;
floating-point LP was used only as a discovery oracle by `gen_lp_repair.py`
and every emitted record is exact-checked on all coordinates before saving.

## Result

The 395-profile open list of `research/corrected-depth-6/depth28/q28_open_residual_v2.json`
(75 at $n=10$, 320 at $n=14$) is completely certified. Combined with the
existing v2 records (2,256 profiles, 4,092 records) and the 2,333 exact
margin-covered profiles, all 4,984 residual profiles of depth 28 are covered.

* Merged v3 certificate file `certs/q28_residual_v3.jsonl`:
  **4,946 records / 2,651 distinct profiles**
  = 2,646 free profiles + 5 cell profiles with complete 460-cell bundles
  (2,300 cell records); SHA-256
  `c35644802f5764333b8f0ed63ad0fc176aae1544c2379f32785d26298da11ed5`.
* Exact minimum certificate lower bound over all 4,946 records
  (independent of integrality):
  `52110783413/10000000000 = 5.2110783413` at $n=14$, $p=(5,9,0,0,0^{22})$.
* Residual accounting: `4984 = 2651 certified + 2333 margin-covered + 0 open`;
  margin split `2282 margin_J + 51 margin_profile`, uncovered `0`.
* Boundary (unchanged): 53 profiles (26 at $n=27$, 27 at $n=28$), 212
  coarse-cell records, SHA-256
  `d38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776`,
  exact minLB $> 8.315\times10^{12}$, coarse containment verified on all 460
  fine Farey cells of order 28.
* Depth-28 theorem: every numerical semigroup of depth $q=28$ and every
  $n=|P\cap L|\ge1$ satisfies $W_0(S)\ge B_{28}(n)$.

## Erratum inherited from corrected-depth-6

The v2 open list of 395 profiles was overcounted by 35 profiles (all at
$n=10$).  Three valid free-certificate files existed in
`research/corrected-depth-6/depth28/` but were omitted from
`merge_certs.py`'s input list:
`certs/q28_residual_C.jsonl` (11 open-list profiles),
`certs/q28_residual_D.jsonl` (19) and `q28_scan_easy.jsonl` (5, from the
later second scan).  All 35 records were re-verified exactly here
(`check_missing_cd.log`; minLB $=170$).  Thus the true prior open list was
**360 profiles** (40 at $n=10$, 320 at $n=14$).  All 395 in the v2 list are
certified in v3 (35 by these restored legacy records, 360 newly).

## New closure sources (priority order used by `merge_v3.py`)

| source | generated | used in v3 | exact minLB | notes |
|---|---:|---:|---:|---|
| restored legacy (`C`/`D`/`scan_easy`) | 35 | 35 (all $n=10$) | 170 | D=1/other free records already verified |
| closed-form type+degree duals (`gen_type_dual.py`) | 277 (18 $n=10$, 259 $n=14$) | 264 (5 $n=10$, 259 $n=14$) | 2126538 | $D=1$ integer $y\le0$ on type-cap/degree rows |
| m3 rounded-marginal free records (`certs/m3_free_pass1.jsonl`) | 64 ($n=10$) | 27 ($n=10$) | $18350309972302534/1262268819\approx14.54$ | exact record verified in v3 |
| scaled LP repair (`gen_lp_repair.py`) | 68 (7 $n=10$, 61 $n=14$) | 68 | $52110783413/10000000000\approx5.211$ | $D\le10^{10}$; LP insufficient only at $p=(1,9,0^{24})$ |
| complete 460-cell bundle (`gen_cells_for.py`) | 1 profile / 460 records | 1 ($n=10$, $p=(1,9,0^{24})$) | $803748945/23\approx34\,945\,606.3$ | free LP LB $=-90$ insufficient; all 460 cells dual-certified |

Overlaps among the generated sources: legacy $\cap$ type-duals 13 profiles,
legacy $\cap$ m3 32, type-duals $\cap$ m3 18; `gen_lp_repair` profiles are
disjoint from legacy/type/m3 (its task list was the exact uncovered set at
snapshot time).  `certs/q28_n14_free.jsonl` (23 records from an aborted
early generator) are all already in the type-dual set and are unused.
`q28_lp_repair.jsonl.status` records the one `lp_insufficient` profile
$p=(1,9,0^{24})$ (`lplb=-90`) handled by the cell bundle.

## Constructions (exact)

* **Type+degree closed form.** For the cell-free base relaxation the
  objective coefficient of a variable at level $j$ is $c_j=n(28-j)-28$,
  decreasing in $j$; on a type $\tau$ with level window $[\ell_\tau,h_\tau]$
  the largest requirement is $d_\tau=\max(0,-c_{h_\tau})$.  With $y=-z$,
  $z\ge0$, feasibility on every variable of type $\tau$ is
  $z_\tau+z_r\ge d_\tau$ and the dual cost is
  $\sum_\tau z_\tau\mathrm{cap}_\tau+\sum_r z_r\binom{n+r-2}{r}$.
  For each $r$ the cost is convex piecewise linear in $z_r$ with
  breakpoints $0$ and the occurring $d_\tau$'s, so an optimal integer
  solution is found by trying the breakpoints exactly; $D=1$.
* **Scaled LP repair.** Starting from HiGHS simplex row marginals $y\le0$
  (oracle only), scale by $D\in\{10^8,10^{10},10^{12},10^{14}\}$, round
  to integers $Z_i\ge0$ with $y_i=-Z_i/D$, and repair every violated
  coordinate by increasing only the type-cap multipliers (disjoint
  variable blocks): $Z_\tau\leftarrow\max(Z_\tau,\max_{k\in\tau}(-D c_k-\mathrm{LHS}_{-type}(k)))$.
  This one-shot repair is exact; the record is emitted only if the exact
  overall bound $> -1$.  Every record was checked on all $N$ coordinates
  independently (Python `verify_certs.py`, Lean `CertCheck`).
* **Cell bundle.** For $p=(1,9,0^{24})$ the free LP optimum is $-90$ below
  target (insufficient), so all 460 fine Farey cells are certified by the
  audited cell base relaxation (`models_Q.base_model`), using float LP
  only as oracle and exact basis/dual checks; complete coverage of all 460
  cells.

## Verification

```sh
cd research/corrected-depth-7/depth28_closure
python3 check_v3_coverage.py          # fast structural/coverage check
VERIFY_PROCS=4 python3 verify_depth28_v3.py   # full exact model rebuild + all records + margins + boundary
```

Coordinator full verification log:
`research/corrected-depth-7/logs/coord_depth28_v3_verify.log`:
```
residual certified profiles=2651 records=4946 modes={'free': 2646, 'cell': 5} minLB=52110783413/10000000000 at p=[5, 9, 0, 0, 0, ...]
margin-covered residual profiles=2333 (margin_J=2282, margin_profile=51; distinct margin_J cells=15); open_uncovered=0
total residual profiles=4984 (2651+2333+0); boundary records=212 pairs=212 profiles=53 minLB=5365892.../6453065... at p=[26, 1, 0, ...]; coarse_fine_cells=460
SHA256 c35644802f5764333b8f0ed63ad0fc176aae1544c2379f32785d26298da11ed5 .../q28_residual_v3.jsonl
SHA256 d38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776 .../q28_boundary_fast.jsonl
DEPTH 28 FULL EXACT VERIFICATION PASSED (certified=2651 margin=2333 open=0) elapsed=421.0s
```
Native Lean 4 exact check of all 4,946 v3 records (independent model
builder, all variables): `bad=0`, `records=4946 free=2646 cell=2300
distinct_profiles=2651`, `minLB_num=52110783413 minLB_den=10000000000`
(m7 package `lean_m7`, log `lean_certcheck_q28_v3.log`).

## Files

* `gen_type_dual.py` — closed-form type+degree dual generator.
* `gen_lp_repair.py` — scaled LP-marginal exact repair generator.
* `gen_cells_for.py` — cell-wise generator for the remaining profile.
* `merge_v3.py` — canonical v3 merge.
* `check_v3_coverage.py`, `verify_depth28_v3.py` — verifiers.
* `verify_certs.py`, `chain_cap.py`, `margin.py` — verbatim copies of the
  audited corrected-depth-6 model/chain modules (SHAs in SHA256SUMS).
* `certs/` — v3 merged certificate plus all source certificate files.
* `q28_uncovered_after_type_m3_saved.json` — 69-profile intermediate task list.
* `q28_cell_profiles_pending.json` — $(1,9,0^{24})$ list.
