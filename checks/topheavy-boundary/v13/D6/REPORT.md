# D6 (board direction d4) — Direct Kunz search beyond $m=33$ at $q=7,8,9,10$: complete cells $m=34,35$ and partial $m=36$ ($q=7,8,9$)

**Date.** 2026-12-22. **Member.** m8 (swarm `smxyij5i2`, direction D6 / board id d4).
**Package.** `research/topheavy-beyond-6/D6/` (all paths below are relative to it
unless prefixed by the repository root).
**Arithmetic.** Every assertion in the solver, row enumerator, row verifier,
search logs and verifier is exact C++ integer (`long long`/`__int128`,
`int16_t` distances) or Python integer / SHA-256 arithmetic. No floating point
occurs in any certificate assertion. The only floating-point value is the
wall-clock `time=` field of saved search logs.

---

## 0. Result

Let a *minimal-depth counterexample candidate* be a signature row satisfying
the proved necessary conditions (N1)–(N5), the exact $p_q$ criterion
$W(S)<0\le W(T)$ for the conductor truncation $T$, the all-profile depth
bounds ($W_0\ge\Phi_q(n)$ for $q\le9$, $W_0\ge B_{10}(n)$ for $q=10$,
$W_0(T)\ge\Phi_{q-1}(n(T))$) and $\alpha_1\le m-1-\rho$, as enumerated by the
accepted `gen_rows_stream.cpp` of `.ultramath/smxy17cya/m8/`.

We enumerate all such rows and run the exact level-freezing search on every
row. All counts are exact integers and all logs have
`leaves=0 valid=0 found=0`.

| $m$ | $q$ | rows | search nodes | shards | row-list SHA-256 |
|---:|---:|---:|---:|---:|---|
| 34 | 7  | 1,183,624 | 344,084,545 | 3 | `1a2050db0021e0641a69b73cf2e09298b3e0611891936591b16010c189208c12` |
| 34 | 8  | 4,315,187 | 865,152,142 | 9 | `5f785044bc927adfaebaeda5abdac32a947519b469f3289b37e064b82863fff8` |
| 34 | 9  | 15,715,614 | 2,335,145,729 | 32 | `d4f6631cd4e5fda019bf8334c9a5285d357c09950fb41ed0f28c86755f322914` |
| 34 | 10 | 47,104,464 | 5,390,738,758 | 95 | `ac8052dbc116e3537721af1d37a85db0ecd772335545cf1e462605041ab7ea71` |
| **34 total** | | **68,318,889** | **8,935,121,174** | **139** | |
| 35 | 7  | 1,564,718 | 518,810,901 | 4 | `a2b7a42ae73bd142b111fc9dd320f91f326cf4a4bee69a19af541508c7f4c0dd` |
| 35 | 8  | 5,936,687 | 1,328,106,207 | 12 | `2e7fc8080efd33c97eb2a86e7a2d4e5c3dcd9da44fdce1037b3fc1cd07a1f1cd` |
| 35 | 9  | 22,274,116 | 3,714,903,497 | 45 | `17c85f75cb23b3558fe056b30ec18915aab4d227c156013e4d484dd0aa9e62f6` |
| 35 | 10 | 68,680,221 | 8,826,495,100 | 138 | `9ba3c94b6fa9e7b829025873fad344a5b7d5edfe7319b900b45049cb40ddda4e` |
| **35 total** | | **98,455,742** | **14,388,315,705** | **199** | |
| 36 | 7  | 2,058,131 | 713,338,409 | 5 | `92a0b70d1ceac26227137a96bf2cb7dc90dab0f33d9bbbce6c258aae9ae53f18` |
| 36 | 8  | 8,059,102 | 1,940,297,772 | 17 | `78dfd6f008eb75df63a39d69a5aa2d3764f09a71ea74a95c6f3abf91873864c0` |
| 36 | 9  | 31,016,209 | 5,489,495,338 | 63 | `45b45b26aa2edd4480daa7991f7eede2cfbe3a209110758de1c5d8a4ed2cf6c4` |
| **36 partial** | | **41,133,442** | **8,143,131,519** | **85** | (q=10 not attempted) |
| **ALL SAVED** | | **207,908,073** | **31,466,568,398** | **423** | all `leaves=valid=found=0` |

**Certified exclusions.**
* Complete rows for $m=34$ and $m=35$ at $q=7,8,9,10$: no realizable signature
  row with $W<0$ exists, hence **no minimal-depth counterexample with
  $(q,m)\in\{7,8,9,10\}\times\{34,35\}$**.
* Partial $m=36$: **no minimal-depth counterexample with
  $(q,m)\in\{(7,36),(8,36),(9,36)\}$**; the cell $(10,36)$ is **open**
  (not attempted).
* Combined with the accepted direct Kunz boxes (`.ultramath/smxy17cya/m8/`,
  `results/topheavy-beyond-5.md` §7: $q=7..10,m\le33$; earlier
  $m\le27$, $m=28..31$, $m=32$ at $q=7,8,9$), this extends the exact
  excluded fixed-multiplicity direct Kunz box to **$m\le35$ for $q=7..10$**,
  and additionally excludes $(7,36),(8,36),(9,36)$. No claim is made for
  $(10,36)$ or any $m\ge36$ at $q=10$.

---

## 1. Audited inherited code and row enumeration

The following files were copied **verbatim** from
`.ultramath/smxy17cya/m8/` (or m7 where noted) into `src/` and recompiled:

| source | SHA-256 (identical to prior accepted source) | binary SHA-256 (identical to prior m8 binary) |
|---|---|---|
| `gen_rows.cpp` | `8fda92d61cf9738e4650836f102f69d32a41e051df7760202fa465b33d1d8378` | `64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba` |
| `gen_rows_stream.cpp` | `bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a` | `e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8` |
| `fast_search.cpp` | `3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a` | `72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb` |
| `verify_rows.cpp` (m7) | `28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b` | `ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc` |
| `compare_multiset.cpp` (m7) | `1356e5f8af4904431c1718ef4dfaba151d5bb2c2f7e2abed6c09b57ea38dacb4` | `97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc` |
| `gen_positive.py` (m8) | `7d6865092c7dd407fe5f1a0f1e807f80b40332c0f4c5bb062be6788915ada48c` | (positive-control generator) |

Recompiling the first three with the recorded flags reproduces the prior
accepted physical binaries **byte-identically** (the verifier checks this
against `.ultramath/smxy17cya/m8/` whenever that read-only path is present).
The enumerator `gen_rows.cpp` also reproduces the prior accepted
$(q,m)=(7,33)$ row list SHA-256
`899b56ce877edb985aa2406606c823096fad36349019f2d490a09d309687975f` exactly
(`work/crosscheck/reproduce_q7_m33_sha.txt`).

**Enumerator audit.**
* `diff gen_rows.cpp gen_rows_stream.cpp` changes only storage/output/sorting:
  both compute the same row predicates and loop over the same signature
  parameter tuples; `gen_rows_stream` avoids storing all rows in memory.
* As exact multiset checks (`compare_multiset`, memory-safe for these sizes),
  the sorted `gen_rows` output equals the streamed `gen_rows_stream` output on
  the four smallest new cells: $(7,34)$ 1,183,624 rows; $(7,35)$ 1,564,718;
  $(8,34)$ 4,315,187; $(8,35)$ 5,936,687; all `EQUAL ... duplicates=no`
  (`work/crosscheck/compare_q{7,8}_m{34,35}.txt`). No represented row is
  duplicated in those cells.
* **Independent row-by-row check:** the third exact checker `verify_rows.cpp`
  (written from the identities and (N1)–(N5), *not* using the enumerator's
  loop order) was run over **every one of the 207,908,073 rows** of all 11 new
  lists and passed: `VERIFY_ROWS PASS q=.. rows=..` saved in
  `work/m{34,35,36}/verify_rows_q*_m*.out`.
* **Completeness audit of the loop structure.** `gen_rows_stream` enumerates
  every $\Delta=\sum_{i=1}^{q-1}(q-i)\alpha_i\le\max\Delta=\lfloor
  (qm-1)/5\rfloor-q$ (valid since $W<0\Rightarrow e|L|<qm$ and $e\ge n\ge5$);
  for each $\Delta$ every composition $\alpha_1,\dots,\alpha_{q-1}$ with
  weighted sum $\Delta$; every $\rho\in[0,m-2]$; every $p_i\in
  [\max(0,\alpha_i-\mathrm{cap}_i),\alpha_i]$ ($i=2..q-1$); and every
  $p_q\in[\max(0,\alpha_q+\!p_q-\mathrm{cap}_q),\,\min(\alpha_q+\!p_q-1,
  \lfloor(m-1)/3\rfloor-n)]$ with $\alpha_q=m-1-\sum_{i=1}^{q-1}\alpha_i-p_q\ge1$.
  It then filters exactly by $n\ge5$, $3e<m$, $n(T)\ge2$, $\delta\ge q/2-1$,
  $\alpha_1\le m-1-\rho$, $W(S)=e|L|-c<0$, $W(T)\ge0$, $W_0(S)\ge
  \Phi_q(n)$ (or $B_{10}(n)$) and $W_0(T)\ge\Phi_{q-1}(n(T))$. All of these
  are proved necessary conditions for a minimal-depth counterexample as
  recorded in `results/topheavy-beyond-5.md` and earlier reports; no
  additional filter is imposed. The exact `$p_q$` interval is retained
  through the direct $W(S)<0\le W(T)$ check (and `verify_rows` separately
  checks the equivalent $A_0,B_0$ interval).

**Inherited positive-control generator note.** The copied
`gen_positive.py` writes `e=1+p_q` instead of `e=n+p_q` (and `n` without the
$+1$ from $p_1=\alpha_1+1$) in its emitted positive-control rows. This does
not affect the differential search tests because `fast_search` ignores the
stored $L,n,D,\delta,e$ fields and recomputes $L,e$ from $\alpha,p,p_q$.
For our new genuine positive controls we generated rows from exact semigroup
invariants with all stored fields consistent (`src/gen_positive2.py`,
`src/gen_positive_highq.py`).

---

## 2. Exact search, sharding and soundness of prunings

### 2.1 Search semantics and sharding
`fast_search.cpp` is the accepted level-freezing exact search. For a fixed
signature row it chooses level-1 primitives among residues
$1,\dots,r^*=m-1-\rho$, then for $\ell=2,\dots,q-1$ requires the number of
current residues at level $\ell$ to equal $\alpha_\ell-p_\ell$ and chooses
$p_\ell$ residues with current level $>\ell$; at $\ell=q$ it requires
$\mathrm{dist}(r^*)>c-1$ and $\#\{r:\mathrm{dist}(r)>\mathrm{tail}(r)\}=p_q$.
All distances are `int16_t` capped at $c+m-1$ (exact since Apéry elements are
at most $c+m-1$; $m\le36$ here).

Rows were split deterministically with `split -l 500000` into **423 shards**
over the 11 cells listed above (see logs; 139 shards for m=34, 199 for m=35,
85 for the m=36 partial cells), searched
independently by the same `fast_search` binary in mode 1, with
`OMP_NUM_THREADS=2`; exact integer counts were summed per shard by
`run_sharded.sh`. The driver skips a shard iff a complete single-`DONE` log
with the exact expected shard row count already exists (resumable; partial
logs use a `.tmp` name). Every shard log has exactly one `DONE` line with
`leaves=valid=found=0`; per-cell summaries `work/m*/search_q*_m*.out` give
the exact totals.

### 2.2 Cumulative level-count monotonicity (proved, sound)
For residue $r$, let $d(r)$ be the current least sum of chosen primitives
congruent to $r$ (capped at $\infty$), and define the clamped level
$x(r)=\min(q+1,\max(1,\lfloor(d(r)+\rho)/m\rfloor))$ for finite $d$, and
$x(r)=q+1$ if $d(r)=\infty$. Adding a primitive only decreases every
$d(r)$ (`addPrim` is a min-plus relaxation), hence $x(r)$ is nonincreasing
during the search. At a valid leaf, for $1\le j\le q-1$ the number of
nonzero residues with $x(r)\le j$ equals $\sum_{i=1}^j\alpha_i$ (the Apéry
elements in levels $1..j$), and for $j=q$ it equals
$\sum_{i=1}^{q-1}\alpha_i+\alpha_q=m-1-p_q$. Therefore every partial state
must satisfy
$$\#\{r\in[1,m-1]:x(r)\le j\}\le C_j,\quad
C_j=\sum_{i=1}^j\alpha_i\ (j<q),\quad C_q=m-1-p_q,$$
which is exactly `cumOK`'s first loop. Likewise
$\#\{r:x(r)=q+1\}$ (equivalently $\#\{r:d(r)>\mathrm{tail}(r)\}$, since a
finite $d\le c+m-1$ cannot exceed $\mathrm{tail}(r)$ in the same residue)
is nonincreasing and must stay $\ge p_q$; prune if $<p_q$ is sound.

### 2.3 Nested future-slot Hall inequality (proved, sound)
At a partial state entering level $\ell$, suppose $r_l$ primitives remain to
be chosen at level $l\ge\ell$ ($r_\ell$ is the current remaining count).
A primitive at level $l$ is chosen only from residues with current level
$>l$; levels are processed in increasing order and $x$ only decreases, so
it must currently satisfy $x(r)>l\ge L$ for every $L\le l$. Distinct
primitives use distinct residues (after using residue $r$ at level $l$, its
new level is $\le l$, so it cannot be selected again at a higher level, and
within a level candidates are distinct indices). Hence the nested sets
$\{r:x(r)>L\}$ must contain all remaining slots at levels $l\ge L$:
$$\sum_{l=L}^{q-1}r_l\le \#\{r:x(r)>L\}= (m-1)-\#\{r:x(r)\le L\},
\quad \ell\le L\le q-1,$$
which is exactly the second loop in `cumOK`. Sound.

### 2.4 Inherited top-count decrease bound (re-audited)
The inherited `Blev` pruning is Lemma 2.3(4) of
`results/topheavy-beyond.md`: a primitive $b\in I_l$ reduces
$\mathrm{top}=\#\{r:d(r)>\mathrm{tail}(r)\}$ by at most
$B_l=1+\sum_{j=1}^{\min(q,q-l+1)}T_\alpha(j)$, where $T_\alpha(j)=
\alpha_j$ for $j<q$ and $T_\alpha(q)=\alpha_q+p_q$. Re-audit: any residue
newly leaving the top set maps injectively to $d=c-b\pmod m$ whose
intermediate Apéry element $w_d$ satisfies $w_c=b+w_d$, and interval
arithmetic gives $\mathrm{lev}(w_d)\le q-l+1$; on any branch that reaches a
*valid* leaf, adding future primitives can only lower Apéry levels, so the
possible $d$'s are bounded by the final residues in levels $\le q-l+1$,
whose count is $\sum_{j=1}^{q-l+1}\alpha_j$ (plus the $+1$ for $d=0$).
On unrealisable rows/partial dead branches this bound can be violated (we
observed such states, e.g., invalid rows in the positive-control list), which
is harmless because no valid leaf lies below them. Empirically we verified
soundness on genuine realizable controls by running a variant with this
bound disabled (`src/fast_search_noblev.cpp`): per-row `valid` and `found`
counts agree with mode 1 on all controls below.

### 2.5 Positive controls
* **Inherited m8 controls** (695 semigroups, $m\le5$, $q=2..6$): saved mode
  0 and mode 1 outputs in `.ultramath/smxy17cya/m8/work/positive/` reproduce
  identical aggregate `valid` counts $30,96,228,408,719$ (`found=0`); the
  verifier checks this.
* **Genuine semigroup controls 1** (`src/gen_positive2.py`): all 3,490
  genuine numerical semigroups from Kunz vectors with $2\le m\le6$ and
  $1\le k_i\le6$, grouped by depth $q=2..6$: $(57,202,488,977,1766)$ rows;
  every row is realized (`valid>0`). Exact totals `valid`:
  $89,410,1502,3715,8534$ (sum 14,250), `found=0`. Mode 0, mode 1 and
  Blev-disabled runs agree on `valid`/`found` **per row** for every $q$
  (`work/positive2/out_q*_mode0/mode1/noblev.txt`).
* **Genuine semigroup controls 2** (`src/gen_positive_highq.py`): 100 random
  genuine semigroups with $q=7,8,9,10$ built from Apéry Dijkstra data (25
  rows per $q$, all realized): `valid` totals $58,83,82,61$, `found=0`;
  mode 0, mode 1 and Blev-disabled runs agree per row
  (`work/positive_highq/out_q*_mode0/mode1/noblev.txt`).

---

## 3. Exact verifier, files and reproduction

Single reproduction command (from this directory, or with its path):
```
bash research/topheavy-beyond-6/D6/run_all.sh
```
Default: recompiles all C++ tools from the saved sources (verifier asserts
byte-identical main-binary SHA-256 values to the accepted m8 binary), then
runs `python3 verify.py --deep`, which checks source/binary hashes, line
counts and SHA-256 of every row list, every `verify_rows` PASS log, every
shard log against its SHA-256 manifest, the shard manifests themselves
(`--deep`), exact per-cell and grand totals, enumerator cross-check logs, and
all positive-control differential outputs. It prints
`VERIFY_D6_ALL_PASSED`. Saved output (`work/verify_deep_final.out`):
```
SOURCE/BINARY SHA OK
PRIOR m8 SOURCE/BINARY SHA MATCH OK
m34 q7 OK rows=1183624 nodes=344084545 shards=3 leaves=valid=found=0
m34 q8 OK rows=4315187 nodes=865152142 shards=9 leaves=valid=found=0
m34 q9 OK rows=15715614 nodes=2335145729 shards=32 leaves=valid=found=0
m34 q10 OK rows=47104464 nodes=5390738758 shards=95 leaves=valid=found=0
m35 q7 OK rows=1564718 nodes=518810901 shards=4 leaves=valid=found=0
m35 q8 OK rows=5936687 nodes=1328106207 shards=12 leaves=valid=found=0
m35 q9 OK rows=22274116 nodes=3714903497 shards=45 leaves=valid=found=0
m35 q10 OK rows=68680221 nodes=8826495100 shards=138 leaves=valid=found=0
m36 q7 OK rows=2058131 nodes=713338409 shards=5 leaves=valid=found=0
m36 q8 OK rows=8059102 nodes=1940297772 shards=17 leaves=valid=found=0
m36 q9 OK rows=31016209 nodes=5489495338 shards=63 leaves=valid=found=0
m34 FULL rows=68318889 nodes=8935121174; m35 FULL rows=98455742 nodes=14388315705
m36 PARTIAL q7..9 rows=41133442 nodes=8143131519 (q=10 not attempted)
GRAND ALL SAVED CELLS rows=207908073 nodes=31466568398 all leaves=valid=found=0
ENUMERATOR CROSS-CHECK OK
POSITIVE CONTROLS OK (mode0=mode1=noblev per row; all genuine rows realized)
VERIFY_D6_ALL_PASSED
```
`bash run_all.sh --full` additionally regenerates all row lists, re-runs
`verify_rows`, all 423 shard searches, cross-checks and positive controls
(about 4–5 hours on the shared VM). Run time of the default verifier is about
1.5 minutes (reads ~25 GB of row/shards files including deep shard hash checks).

Key files:
* `src/` — audited copied sources + `fast_search_noblev.cpp`,
  `gen_positive2.py`, `gen_positive_highq.py`, `compare_pos.py`.
* `bin/` — recompiled exact binaries; hashes in `verify.py` and top-level
  `SHA256SUMS`.
* `work/m34/`, `work/m35/`, `work/m36/` — row lists, `verify_rows` logs,
  shard directories with `SHA256SUMS`, per-shard logs with
  `SHA256SUMS_logs`, aggregate `search_q*_m*.out`.
* `work/crosscheck/` — enumerator multiset checks and prior m33 SHA
  reproduction.
* `work/positive2/`, `work/positive_highq/` — genuine positive-control rows
  and mode 0 / mode 1 / Blev-disabled logs.
* `verify.py`, `run_all.sh`, `run_sharded.sh`, `SHA256SUMS`.

The top-level `SHA256SUMS` (125 entries) lists `REPORT.md`, sources,
binaries, row lists, `verify_rows` logs, search summaries, per-cell
log/shard manifests, cross-checks and positive-control artifacts; check it
from this directory with `sha256sum -c SHA256SUMS`.

---

## 4. Proved / checked exactly / refuted / still open

**Proved (analytic).**
* Cumulative level-count monotonicity pruning is sound (§2.2).
* Nested future-slot Hall pruning is sound (§2.3).
* The inherited top-count decrease bound `Blev` is sound on every branch
  reaching a valid leaf (re-audit §2.4), and `fast_search` is sound and
  complete for realisability of a fixed signature row by Lemmas 2.1–2.3 of
  `results/topheavy-beyond.md`.
* The row enumerator's loop structure covers all necessary minimal-depth
  counterexample signature parameters, with no additional unproved filter
  (§1).

**Checked exactly (certified by saved certificates + verifier).**
* 207,908,073 exact necessary-condition rows across 11 cells (m=34,35 all
  q=7..10; m=36 q=7,8,9), each row additionally checked independently by
  `verify_rows` (all PASS).
* 31,466,568,398 exact search nodes, 423 shard logs, all
  `leaves=0 valid=0 found=0`; per-cell and grand totals verified.
* Row-list SHA-256, log-manifest SHA-256, shard-manifest SHA-256 (deep
  re-hash), and binary/source SHA-256 all verified.
* Enumerator agreement: `gen_rows` vs `gen_rows_stream` multiset equality on
  four cells (13,000,216 rows total, no duplicates); `gen_rows` reproduces
  prior accepted $(7,33)$ SHA-256 exactly.
* Positive controls: inherited 695 + 3,490 genuine $m\le6$ + 100 genuine
  $q=7..10$; mode 0 vs mode 1 vs Blev-disabled agree on `valid`/`found` per
  row; every genuine control row is realized.

**Refuted / corrected.** None of our new results refute a prior claim. Audit
note: the inherited positive-control generator `gen_positive.py` stores
inconsistent `e` (and `n` off by one) in its emitted rows; this is harmless
because `fast_search` ignores those stored fields and recomputes them, and
our new genuine generators emit fully consistent rows.

**Still open.**
* Direct Kunz cell $(q,m)=(10,36)$ (not attempted) and all $m\ge36$ at
  $q=10$; $m\ge37$ at $q=7,8,9$; the cell $(10,34)$-adjacent ranges are now
  closed through $m=35$ at $q=7..10$.
* Other campaigns' open frontiers ($(4,30)$, $q=5\,|L|\ge36$, $q=6\,|L|\ge38$,
  $(7,40)$, $K\ge9$, actual-$W<0$ constant, Wilf/completion inequality).
