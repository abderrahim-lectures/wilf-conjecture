# Direction D8 — independent soundness audit and shared verification tooling

**Member.** `m7` of swarm `smxyij5i2` (direction `d8`). **Date.** 2026-12-22.
**Package.** `research/topheavy-beyond-6/d8_audit/`.
**Arithmetic.** Every assertion in every audit script, certificate check and
log below uses exact Python integers / `fractions.Fraction` or exact C++
integers (`int`, `long long`, `__int128`). No floating point occurs in any
assertion; the only floating point anywhere in the inherited pipeline is the
HiGHS LP dual proposal, and every saved dual is re-checked in exact
`Fraction` arithmetic by our own independent implementation `scripts/lp_core.py`.

---

## 0. What this audit establishes

All items below are **independently re-derived / exact-checked** by code in
`scripts/` (not by calling the member packages' own verifiers):

| item | independent check | outcome |
|---|---|---|
| q=4, L=30 row list | fresh enumeration from admitted necessary conditions + row predicate on all 704,049 rows | symmetric difference 0; all rows pass |
| q=4, L=30 LP/sharp/width certs | new Fraction implementation of the LP models | 13,734 + 1,038 + 529 = 15,301 certs, `bad=0` |
| q=4, L=30 partitions | keys -> LP survivors -> sharp -> width | 13,945 -> 211 keys / 1,908 rows -> 870 -> 341 rows |
| q=4, L=30 final rows | exact checks | all 341 have `p_q=0`, `W=eL-c in [-16,-1]` |
| accepted m2 L=13..29 certs | same new independent verifier | 44,601 + 3,761 + 465 = 48,827 certs, `bad=0` |
| D1 (4,30) exclusion | fresh compile + rerun of `search_q4.cpp` | 341 rows / 9,768,260 nodes / `leaves=valid=found=0`, canonical SHA reproduced |
| D1 controls | fresh mode 0/1 rerun | 6,948 + 500 rows, all valid>0, row-by-row equality |
| K=9 auxiliary enumeration | all 2,655,082 SOL lines + 941 SIG summaries validated; canonical files reproduced | byte-identical six D5 data files |
| K=9 reduction | recomputed from sols_k9 + exact D3 | 403 forced, 73 bound-A kills, 330, 9 `p_max=1`, 31 D3 kills, 299 sigs / 4,163 cases, 0 `p4=1` cases |
| exact D3 tables m<=4 | independent C++ brute force for L<=60 | all 240 entries match |
| `search_k` K=9 adaptation | buffer/format checks + capped K=9 cases + K=3,4 brute cross-check | fresh==existing; 21 brute signature cases exact |
| m1 search_v7 prunings | differential vs unpruned `indep_search` | 5,109 + 3,060 control rows: valid/found/leaves match |
| m8 fast_search prunings | differential modes 0/1 vs freshly built fully-unpruned mode 2 | positive q=2..6 + small-Kunz q=5,6 + q5 rows: row-by-row match |
| m8 baseline | fresh fast_search mode 0 on accepted q=10,m=32 chunk 0 | 20,279,518 nodes reproduced |
| D4 (7,40) exclusion | fresh double enumeration, verify_rows, 93-shard aggregate, fresh shard s000 rerun | 4,646,097 rows; 1,826,743,748 nodes; shard s000 27,638,931 nodes; leaves=valid=found=0 |
| m7/m8 cross-enumeration | gen_rows vs gen_rows_stream vs m7 enum_m7 at (q,m)=(7,20) | exact multiset equality (820 rows; ordering note §6) |
| source/binary integrity | SHA-256 inventory + fresh compilation + semantic comparisons | all documented source hashes match; existing binaries agree with fresh compiles |

**No accepted theorem or certificate is refuted.** Two documentation/proof
nuances are recorded (§5.4, §6.1) and one inherited manifest is stale in a
non-mathematical file (`m1/logs/MANIFEST_final.sha256`, §1).

---

## 1. Source/binary inventory and manifests

`scripts/audit_prunings.py` records SHA-256 of every inherited source and
binary it compiles/uses in `logs/source_inventory.json`. Verified against
hashes stated in the accepted reports:

* `m1/scripts/search_v7.cpp` = `6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c`;
* `smxxp4gfx/m1/scripts/indep_search.cpp` = `m2/tools/indep_search.cpp` =
  `m7/indep_search.cpp` = `fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5`;
* `m7/enum_m7.cpp` = `701758d8630aef7a4c585e29b44725fc3e1eb4aab1e5b64049bd2dcd1bdd80e0`;
* `m7/indep_enum_m7.cpp` = `b63c3d981f41f72714c4e9674f1838ec6f5f2e7ac57ca5608a77346528ff1892`;
  `m7/indep_enum_fast.cpp` = `ca3953f5ea1767005fcfe7b012ab8eec956b0636a7c2fa4ceced2572426268c2`;
* `m8/gen_rows.cpp`, `m8/gen_rows_stream.cpp`, `m8/fast_search.cpp`,
  `m5/search_k.cpp`, `m2/indep_search.cpp` (all hashes saved in
  `logs/source_inventory.json`).

All 11 sources were freshly compiled in `build/` and compared against the
existing package binaries on deterministic inputs (ignoring timing fields):
every existing binary agrees semantically with its fresh compilation. The
existing `m8/gen_rows` binary is even byte-identical to our fresh build.

Manifest checks (`sha256sum -c`):
* `.ultramath/smxy17cya/m2/SHA256SUMS`, `m3/SHA256SUMS`, `m5/SHA256SUMS`,
  `m6/SHA256SUMS`, `m7/SHA256SUMS` all pass;
* `.ultramath/smxy17cya/m1/logs/MANIFEST_core.sha256` passes;
* `.ultramath/smxy17cya/m1/logs/MANIFEST_final.sha256` is **stale for
  `run_all.sh` only** (`REPORT.md` and `scripts/search_v7.cpp: OK`; the
  current `run_all.sh` SHA `99aea611...` is the one recorded in
  `MANIFEST_core.sha256`). This is a packaging note, no mathematical effect.

---

## 2. q=4 frontier reduction audit (m2: 704,049 -> 341 rows)

Scripts: `scripts/lp_core.py`, `scripts/audit_q4_L30.py`,
`scripts/audit_m2_all_certs.py`. Logs: `logs/audit_q4_L30.out`,
`logs/audit_m2_all_certs.out`.

### 2.1 Models re-derived in `lp_core.py`

`lp_core.py` re-derives the LP relaxation from the definitions of
`results/topheavy-beyond.md` Theorem 2.1 and Proposition 3.1 without
importing any member generator/verifier:

* type `tau` = multiset of active levels with multiplicity `k_u>0`,
  `r=sum k_u`, `S=sum u k_u`, `c1=k_1+1-r`,
  `cap(tau)=prod C(b_u+k_u-1,k_u)` with `b_1=alpha_1`, `b_u=p_u`;
* admissible windows:
  coarse `lo=max(r,S+min(0,c1),2)`, `hi=min(q,S+r-1)`;
  sharpened `lo=max(r,S+floor((Tmin+rho)/m),2)`,
  `hi=min(q,S+floor((Tmax+rho)/m))`, `Tmin=k_1-rho(r-k_1)`,
  `Tmax=r*tmax` with `tmax=rstar-1` if `rstar=m-1-rho>=2` else `-1`.
  The sharpened offset bound is sound: a below-`c` Apéry element at level
  `u` has offset in `[-rho,rstar]`, cannot be `0` (otherwise decomposable by
  `m`), and cannot be `rstar` because that residue is `(c-1) mod m` and any
  `S`-element in that residue below `c` would force `c-1 in S`, contradicting
  conductor `c`; level-1 offsets are in `[1,rstar-1]`;
* equality rows `E_j`, capacity rows `C_tau`, offset-width rows `W_{tau,j}`,
  degree rows `D_r`, and condensed Macaulay rows `M2_w`, `M_{r,w}`;
* a certificate is accepted iff every variable coefficient is `>=0` and the
  summed right-hand side is `<0` in exact `Fraction` arithmetic.

**Positive controls (LP model soundness).** On 120 actual numerical
semigroups (`q=4`:41, `q=3`:23, `q=5`:56) we constructed, for every
decomposable Apéry element, a shortest-length primitive representation,
formed the exact `x_{tau,j}` and verified every constraint of both the
coarse and sharpened models (equalities, capacities, windows, `D`, `M2`,
`M`). All 120 pass; no realizable row can be certified infeasible.
**Negative controls.** Flipping the sign of a multiplier or incrementing a
denominator in saved certificates makes `lp_core` reject them.

### 2.2 Exact results for L=30 and L=13..29

For L=30:
* saved row list SHA-256
  `db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1`,
  704,049 distinct rows; independent fresh enumeration from the admitted
  necessary conditions (N1)-(N5), exact `p_q` criterion and depth bounds
  gives symmetric difference 0; all 704,049 rows pass the independent
  row-predicate;
* 13,945 keys; all 13,734 LP certificates verified exactly, leaving 211
  survivor keys and exactly the saved 1,908 LP-survivor rows (order and
  content);
* 1,038 sharp certificates verified exactly, leaving 870 rows;
* 529 width certificates verified exactly, leaving 341 rows whose SHA-256
  matches `.ultramath/smxy17cya/m2/data/q4_L30_width_feasible.txt`
  (`4509ae7b09eff16c98b2a887dc09cac31b7e5c3fa0ec4c31f6363e51e863efbc`);
* all 341 final rows satisfy `p_q=0` and `W=eL-c in [-16,-1]`.

For the accepted L=13..29 layers, `audit_m2_all_certs.py` re-verified every
saved certificate with the same independent checker:
`44,601 LP + 3,761 sharp + 465 width = 48,827`, all `bad=0`, and every row
in the LP-survivor file passes the independent row predicate.

---

## 3. Independent audit of the D1 (q=4, L=30) exclusion package

Script: `scripts/audit_d1_result.py`; log: `logs/audit_d1_result.out`.
Package audited: `research/topheavy-beyond-6/d1_q4_L30/`.

* `SHA256SUMS` manifest verifies; the 341-row width-feasible input equals the
  independently audited m2 list byte-for-byte (same SHA `4509ae7b...`); copied
  LP-survivor/sharp-feasible lists match m2 originals; decompressed full-row
  gzip has SHA `db57af5c...`.
* Fresh compilation of `src/search_q4.cpp` (`g++ -O3 -std=c++17`) and fresh
  run `mode=1` over all 341 rows reproduces the canonical search log exactly
  (SHA-256 `8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f`):
  341 rows, **9,768,260 nodes**, `leaves=0 valid=0 found=0`.
* All 9 saved shard logs are individually SHA-checked, sum to 9,768,260
  nodes, and concatenate row-for-row to the canonical log.
* Fresh positive-control runs:
  * exhaustive q=4 semigroups m=5..10 (6,948 rows): mode 0
    1,665,616 nodes / 737,921 leaves / valid=69,649; mode 1 1,443,341
    nodes / 435,707 leaves / valid=69,649; all 6,948 rows have valid>0 and
    valid/found agree row-by-row between modes;
  * random q=4 m=11..40 (500 rows): mode 0 6,258,344 nodes / 132,028
    leaves / valid=7,981; mode 1 6,209,839 nodes / 40,638 leaves /
    valid=7,981; all 500 rows valid>0 and row-by-row equal.
* The only pruning in `search_q4.cpp` is the future-multiset coverage bound
  (§5.2), whose soundness is proved independently in §5.2.

Consequently the D1 cell exclusion is independently confirmed, conditional
on the accepted necessary-condition enumeration chain (which our §2 audit
also re-derived and checked).

---

## 3b. Independent cross-audit of the D4 (q=7, |L|=40) exclusion package

Script: `scripts/audit_D4_result.py`; log: `logs/audit_D4_result.out`.
Package audited: `research/topheavy-beyond-6/D4/`.

* `SHA256SUMS` verifies; the D4 copies of `enum_m7.cpp`,
  `indep_enum_m7.cpp`, `indep_enum_fast.cpp`, `verify_rows.cpp`,
  `indep_search_unpruned.cpp` and `search_v7_m1_original.cpp` are
  byte-identical to the accepted m7/m1 sources (hashes in §1).
* Fresh compiles from D4's `src/`:
  * `enum_m7 7 40` and `indep_enum_fast 7 40` both reproduce the canonical
    4,646,097-row list byte-for-byte (SHA-256
    `2362bd02d8c8d763c0776e3bee3b0161cad3b36c3a42564fb28b92e8f783b27a`);
  * `verify_rows` reports `VERIFY_ROWS PASS q=7 rows=4646097`;
  * independent aggregation of all 93 shard logs gives exactly
    4,646,097 rows and **1,826,743,748 nodes**, with
    `leaves=valid=found=0` in every shard; the aggregate matches
    `search_shards_summary.json`;
  * a fresh rerun of shard `s000` (first 50,000 canonical rows) with freshly
    compiled `search_pruned.cpp` reproduces its exact node count
    **27,638,931** with `leaves=valid=found=0`;
  * on the first 200 rows of the q=7 m<=15 control file, live
    unpruned-vs-pruned runs both give valid=16,446, found=0 and agree
    row-by-row on valid/found.
* D4's DFS/pruning source is the accepted m1 `search_v7.cpp` (whose prunings
  are audited in §5.2) with only the `main` driver loop changed; our fresh
  compile and shard rerun confirm the saved counts.

---

## 4. K=9 concentrated depth-4 reduction audit

Script: `scripts/audit_k9.py`; log: `logs/audit_k9.out`.
Input: `.ultramath/smxxp4gfx/m5/work/sols_k9.txt` (SHA-256
`27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631`).

* All **2,655,082** `SOL` lines validate against the exact identities
  `a3=U+r`, `a4=W+q0`, `r=V-o`, `q=z-q0`, the Macaulay shadow bounds
  `V+W<=h2^{<2>}`, `r<=a^{<2>}`, `z<=(V+W)^{<3>}`, `q0<=r^{<3>}`,
  `S2=390+6(a+U)-4(V+W)>=0`, `S3=10(a+r)-4q0>=0`,
  `de=S2+S3+4o=390+16a+6a3-4a4`, `0<=de<=119`; all **941** appended `SIG`
  summaries agree with our recomputation.
* Recompute independent of the member scripts:
  * 403 forced-both signatures, 538 nonforced;
  * bound A kills 73, leaving 330 forced-both;
  * 9 signatures have `p_max=1`:
    `(2,44,162),(2,44,163),(2,44,164),(2,44,165),(2,45,164),(2,45,165),(3,43,164),(3,43,165),(3,44,165)`;
  * sharp D3 filter kills 31 more, leaving **299 signatures / 4,163
    p4=0 rho-cases**; p4>=1 adds **0** cases;
  * all six canonical D5 files in `research/topheavy-beyond-6/d5/data/`
    (`k9_signatures_all941.txt`, `k9_forced403.txt`,
    `k9_boundA_survivors330.txt`, `k9_search_survivors299.txt`,
    `k9_allowed_full.txt`, `k9_cases_full.txt`) are reproduced **byte-for-byte**
    (expected SHA-256 in §8);
  * the inherited `.ultramath/smxy17cya/m5/work/k9_uvw.pkl` equals our
    recomputed distinct `(a+U,V,W)` sets; `k9_allowed_a9.txt` and
    `k9_cases_a9.txt` are exactly the `alpha_2>=9` subsets of the full data
    (780 allowed lines / 230 cases).
* Independent C++ brute force from the definition
  `D3(m,L)=max_{Y subset [0,L), |Y|=m} |{distinct triple sums < L}|`
  reproduces all 240 entries of `d3_m{1..4}_60.txt` for `L<=60` (in
  particular the table values used by the K=9 filter are valid upper
  bounds).
* `search_k.cpp` K=9 adaptation: source review confirms all formulas use `K`
  (no K=8 constants); max multiplicity over the 4,163 cases is `m=235<500`
  (`lev[500]`), triple multiset count `C(11,3)=165<=200`, pair count
  `45<=64`, `MAXK=10>=9`. Fresh compile and existing binary run identically
  on capped (`20000` node cap) K=9 case indices 0,100,1000 from
  `k9_cases_full.txt`; an empty allowed file correctly yields `NO_ALLOWED`
  (exit 2). Direct-semigroup brute-force cross-check for K=3,4 (21 signature
  cases, `m<=11`, `rho<=4`) matches `search_k` found counts exactly.

We did **not** run the full 4,163-case K=9 search (owned by D5); this audit
certifies the reduction data, D3 tables and the search binary's K=9 format
readiness.

---

## 5. Pruning soundness audit

Script: `scripts/audit_prunings.py`; log: `logs/audit_prunings.out`.

### 5.1 m8 cumulative level-count monotonicity and nested Hall inequality

With `x(r)=clamp(floor((d(r)+rho)/m),1,q+1)` for `d(r)<INF` and `x(r)=q+1`
otherwise: adding a primitive only decreases `d(r)`, hence only decreases
`x(r)`. At a valid leaf the Apéry distances give
`#{r>=1:x(r)<=j} = sum_{i=1}^j alpha_i` for `1<=j<=q-1` and
`sum_{i=1}^{q-1}alpha_i+alpha_q = m-1-p_q` for `j=q`. Thus every partial
state satisfies `count <= target`, so `cumOK`'s cumulative check is sound.
For the Hall condition: a remaining level-`l` primitive `b=l m+t` has
`b` in `I_l`, and if the current distance of its residue has `x(r)<=l`
then either the current distance is `<b` (so `b` is decomposable by
multiples of `m`, since same residue) or `>b` in the same interval of
length `m` (impossible if not equal). Hence remaining primitives at levels
`l>=L` occupy distinct residues with current `x(r)>L`:
`sum_{l=L}^{q-1} r_l <= #{r:x(r)>L}`. The code's `pref`/`req` loop is
exactly this.

### 5.2 m1 search_v7 prunings

* **Future-multiset coverage bound.** At a state with current exact
  distances `d_s`, remaining `left` slots at current level `lev` and future
  counts `p_j`, `repTab[lev][left][B]` counts multisets of future primitive
  occurrences with lower-bound cost `<=B` (`b_1=m+1`, `b_j=jm-rho` for
  `j>=2`; multiset counts `C(s_j+c_j-1,c_j)`). For every final covered
  nonzero residue `r`, split one minimal representation into chosen terms
  (residue `s`, sum `F>=d_s`) and future terms (`U`):
  `U <= tail_r - d_s <= maxv-d_s`; distinct `r` give distinct `(s,future
  multiset)` pairs because `r mod m` is determined. Hence
  `#{covered nonzero r} <= sum_s repTab[lev][left][maxv-d_s] - 1` (the
  `-1` is `(s=0,empty)`), and pruning when this is `< m-1-p_q` is exact.
  Overflow is impossible on the audited cells (saturation threshold
  `4e18`, counts tiny for `q<=6,m<=~150`).
* **Level-2 forced removal.** Sums of a new level-2 primitive with any
  positive element (or repeated multiples) have level `>=3`, so a current
  level-3 residue can leave level 3 only by being selected itself as a
  later level-2 primitive. Therefore `cur3-(alpha_3-p_3)` current level-3
  residues must be among the remaining selectable candidates; the checks
  `needRemove <= left` and `<= futureAvail` are sound.

### 5.3 Differential tests (positive controls)

All results are exact integer counts; `logs/pruning_controls.json` saves
machine-readable totals.

* **m1 search_v7 vs unpruned `indep_search.cpp`** (fresh compiles from
  source), row-by-row including leaves on rows with valid>0:

  | control set | rows | unpruned nodes | search_v7 nodes | leaves | valid | found |
  |---|---:|---:|---:|---:|---:|---:|
  | m1 positive_rows (q=5) | 1,109 | 47,360 | 44,775 | 11,774 | 3,771 | 0 |
  | m1 positive_random (q=5) | 2,000 | 6,323,910 | 6,037,327 | 69,648 | 17,493 | 0 |
  | m1 positive_random_q6 (q=6) | 2,000 | 18,039,055 | 16,953,367 | 104,653 | 19,610 | 0 |
  | small Kunz m<=7 (q=5) | 1,145 | 47,494 | 44,909 | 11,851 | 3,815 | 0 |
  | small Kunz m<=7 (q=6) | 1,915 | 105,110 | 98,990 | 26,489 | 7,853 | 0 |

  Totals and every reported row agree exactly.

* **m8 fast_search modes 0 (old Blev pruning), 1 (both new prunings), and a
  newly built mode 2 with all top-count/Blev/cumulative/Hall pruning
  disabled** (fresh compiles from source; per-row valid/found equality):

  | control set | rows | valid | found | nodes mode 0 / 1 / 2 |
  |---|---:|---:|---:|---|
  | positive q=2 | 26 | 30 | 0 | 76 / 76 / 76 |
  | positive q=3 | 64 | 96 | 0 | 334 / 334 / 334 |
  | positive q=4 | 118 | 228 | 0 | 948 / 948 / 951 |
  | positive q=5 | 192 | 408 | 0 | 1,925 / 1,925 / 2,041 |
  | positive q=6 | 295 | 719 | 0 | 3,640 / 3,636 / 3,805 |
  | small Kunz q=5 | 1,145 | 3,815 | 0 | 47,494 / 47,141 / 53,269 |
  | small Kunz q=6 | 1,915 | 7,853 | 0 | 105,110 / 103,630 / 118,006 |
  | m1 positive_rows q=5 | 1,109 | 3,771 | 0 | 47,360 / 47,007 / 53,131 |

  The q=2..6 valid counts reproduce the accepted m8 totals
  `30,96,228,408,719`. On 2,000 real rows each from the saved q=7,m=33 and
  q=10,m=33 lists, an instrumented binary asserted `hist[q+1]==countTop`
  at every visited state without failure.

* **m8 baseline.** Fresh `fast_search` mode 0 on the accepted previous
  `q=10,m=32` chunk 0 reproduces the accepted node count **20,279,518**
  (`rows=250000 leaves=valid=found=0`).

* Existing binary vs fresh compile comparisons (m1, m8, m7, m2, m5) all
  agree semantically on deterministic inputs.

### 5.4 Proof nuance on Lemma 2.3(4) (`maxDecBound` / Blev)

The final one-primitive inequality stated inside the proof of Lemma 2.3(4)
("each new primitive reduces `countTop` by at most `B_l`") is **false for
arbitrary partial states that do not extend to a valid leaf**. Concrete
witness found by instrumentation:
`q=4, m=5, rho=3, alpha=(0,1,0), p=(0,1,0), p_q=2`, state
`d(1..4)=(INF,INF,INF,INF)`, add level-2 primitive `b=7`:
new `d=(21,7,INF,14)`, tails `(21,17,18,19)`, `countTop` drops `4->1`
(drop 3) while `B_2=1+alpha_1+alpha_2+alpha_3=2`; this branch is dead
(`tc=1<p_q=2`, so the search prunes on `tc<p_q` before the B_l test).

The pruning rule itself remains **sound**: along any branch that reaches a
valid leaf, every residue `c` that newly leaves the top set has a minimal
new representation `w_c=b+x`, `x>0`; setting `d=res(x)` and
`w_d=d'(d)` gives `w_c=b+w_d` with `w_d` finite/generated because
`w_d<=x<=maxv`. Writing `b=l m+u_b`, `w_d=j m+u_d` with
`u_b,u_d in [-rho,m-rho)`, `lev(w_c)=l+j+floor((u_b+u_d+rho)/m)`
with floor `>=-1`, while `lev(w_c)<=q`, hence `j<=q-l+1`. Final Apéry
levels are at most intermediate levels, so the injective map
`c -> d` lands among at most `sum_{j<=q-l+1} T_alpha(j)` final residue
classes (plus the `c=b` term), giving per-step decrease `<=B_l` along every
valid completion and hence the summed bound of Lemma 2.3(4) at any state
extending to a valid leaf. That is exactly what the search needs; all
differential tests in §5.3 confirm no valid leaf is lost. (D1's
`search_q4.cpp` disables `maxDecBound` altogether.)

---

## 6. Cross-enumeration and pipeline baseline checks

* **gen_rows vs gen_rows_stream.** At `(q,m)=(7,20)` both produce 820 rows
  with identical multisets; `gen_rows` outputs rows sorted by the numeric
  field array, while `gen_rows_stream` streams in DFS order (unsorted).
  Therefore the two binaries' row files have **different SHA-256 for the
  same row multiset**; the accepted q=10,m=33 list was generated by
  `gen_rows_stream` (check §6.1 note). Any re-generation intended to match a
  saved row hash must use the same binary. Existing binaries match our
  fresh compiles byte-for-byte.
* **m8 gen_rows vs m7 enum_m7.** The union of m7 `enum_m7` lists for
  `L=24,25,26,27` restricted to `m=20` equals the m8 `gen_rows 7 20 0`
  output exactly (820 rows), confirming the fixed-m enumerator agrees with
  the accepted m7 pipeline enumerator across all L.
* **m7 baseline.** Fresh `enum_m7 7 24` and `indep_enum_fast 7 24` both
  reproduce the accepted `(7,24)` list byte-for-byte (22 rows, SHA-256
  `c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff`);
  `verify_rows` prints `VERIFY_ROWS PASS q=7 rows=22`; `indep_search`
  gives `nodes=2156 leaves=0 valid=0 found=0`.
* **m2 indep_search controls.** `q4_controls.txt` gives rows=4, nodes=147,
  leaves=45, valid=10, found=0 (matches the accepted report), existing
  binary = fresh compile.
* **m5 search_k.** Fresh compile matches existing binary on a capped K=8
  case (`TOTAL ... nodes=20000 ... CAPPED`); K=9 format and brute checks
  are in §4.

### 6.1 Documentation/packaging notes
* `gen_rows` vs `gen_rows_stream` output ordering differs (§6); saved
  q=7..9 m=33 row lists match `gen_rows` (sorted), saved q=10,m=33 matches
  `gen_rows_stream` (DFS order), as used in `.ultramath/smxy17cya/m8/run_all.sh`.
  Searches and node totals are independent of row order.
* `m1/logs/MANIFEST_final.sha256` is stale for `run_all.sh` only (§1);
  `MANIFEST_core.sha256` matches.
* `.ultramath/smxy17cya/m5/work/k9_allowed_a9.txt` / `k9_cases_a9.txt` are
  the exact `alpha_2>=9` subset (26 signatures / 230 rho-cases); the full
  299-signature / 4,163-case lists are `research/topheavy-beyond-6/d5/data/k9_*_full.txt`,
  independently reproduced byte-for-byte in §4.

---

## 7. Proved / checked exactly / refuted / still open

**Proved analytically in this audit (with code/log witnesses).**
* Soundness of the coarse/sharpened/width LP relaxations re-derived from
  Theorem 2.1 and Proposition 3.1 (including the sharpened offset bound
  `t != 0, r*`).
* Soundness of the future-multiset coverage bound, the level-2 forced
  removal pruning, the m8 cumulative level-count and nested Hall prunings,
  and the conditional validity of Lemma 2.3(4)'s Blev sum bound along any
  valid completion (§5.4).

**Checked exactly (saved logs, SHA-256 manifests, positive controls).**
* 64,128 LP/sharp/width certificates (48,827 for m2 L=13..29 + 15,301 for
  L=30) re-verified with `lp_core.py`, `bad=0`; exact partitions and row
  lists; independent re-enumeration of 704,049 rows (symdiff 0); LP model
  soundness on 120 actual semigroups; tamper negative controls.
* D1 package: canonical search SHA and 9,768,260 nodes; 9 shard sum;
  7,448 positive-control rows all valid>0 and mode 0/1 row-equal.
* K=9: all 2,655,082 SOL lines + 941 SIG summaries; exact 240 D3 entries
  brute-forced; six D5 canonical files byte-equal; `search_k` K=9 format,
  bounds, capped fresh==existing checks, and 21 K=3,4 direct-semigroup brute
  cases.
* Pruning differential controls: m1 5,109 + 3,060 rows; m8 695 + 3,060 +
  1,109 rows across modes 0/1/2; m8 baseline 20,279,518 nodes; instrumented
  identity `hist[q+1]==countTop` on all visited states of positive controls
  and 4,000 real m=33 rows.
* Source/binary inventory: 11 fresh compiles, documented source hashes,
  package manifests (with the one stale non-source manifest entry noted).

**Refuted / corrected.**
* No accepted theorem, exclusion, or certificate is refuted.
* Corrected/proof-scope note: the literal per-primitive `countTop` decrease
  bound inside the proof of Lemma 2.3(4) fails on non-extendable partial
  states (§5.4 witness); the pruning itself and the accepted results remain
  sound, with the corrected conditional proof recorded here.
* Packaging notes: m1 `MANIFEST_final` stale for `run_all.sh`; `gen_rows` vs
  `gen_rows_stream` ordering/SHA caveat; `k9_*_a9` is an `alpha_2>=9` subset
  of the full 299-signature data.

**Still open / not audited here.**
* We did not re-prove from first principles the accepted necessary
  conditions (N1)-(N5), the depth bounds `Phi_q`/`B_10`, the exact `p_q`
  criterion, or the K=8/Theorem C counting/D3 bound formulations; all
  finiteness/exclusion audits above are conditional on those accepted
  results.
* We did not run the full K=9 4,163-case search, the full 93-shard D4
  search (we independently aggregated all 93 saved shard logs and freshly
  reran shard s000), any other new frontier search (q=5 L=36, q=6 L=38,
  Kunz m>=34, etc.), nor new combinatorial/constant work; those belong to
  other directions.
* The two preservation/consistency points worth tracking: output ordering of
  future row-list regenerations (§6.1), and the corrected proof wording for
  Lemma 2.3(4) (§5.4).

---

## 8. Reproduction, files and SHA-256

Single command from the repository root:

```sh
bash research/topheavy-beyond-6/d8_audit/run_all.sh
```

Expected last line: `D8_ALL_AUDITS_PASSED` (runtime ~5-10 min depending
on shared-VM load; all arithmetic exact Python/C++).

Files:
* `REPORT.md` (this file), `README.md`, `run_all.sh`;
* `scripts/lp_core.py`, `scripts/audit_q4_L30.py`,
  `scripts/audit_d1_result.py`, `scripts/audit_k9.py`,
  `scripts/audit_prunings.py`, `scripts/audit_m2_all_certs.py`,
  `scripts/audit_D4_result.py`;
* `logs/audit_q4_L30.out`, `logs/audit_d1_result.out`,
  `logs/audit_k9.out`, `logs/audit_prunings.out`,
  `logs/audit_m2_all_certs.out`, `logs/audit_D4_result.out`,
  `logs/source_inventory.json`,
  `logs/pruning_controls.json`;
* `SHA256SUMS` (manifest of scripts/logs/README/REPORT).

Key external input hashes verified in the logs:
* sols_k9.txt: `27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631`;
* D5 canonical files: signatures `50f34453...`, forced `8d659a68...`,
  boundA `df15c872...`, search299 `8cabfd27...`, allowed `63400dc4...`,
  cases `df242533...` (full hashes in `logs/audit_k9.out` and D5 dir);
* m2 L=30 lists: full `db57af5c...`, LP surv `8ee91169...`, sharp `2f863116...`,
  width `4509ae7b...`;
* D1 canonical search log: `8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f`.
