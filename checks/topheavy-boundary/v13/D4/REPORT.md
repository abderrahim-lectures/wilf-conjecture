# Direction D4 report — exact exclusion of the minimal-depth frontier cell $(q,|L|)=(7,40)$

**Swarm / member.** `smxyij5i2`, member `m4` (board direction id `d3`, label **D4**).
**Date.** 2026-12-22.
**Arithmetic.** Every assertion, certificate and verifier in this package uses
exact integer arithmetic (C++ `int64`/`__int128`, Python arbitrary-precision
`int`). No floating point occurs in any certificate or verifier assertion.

---

## 0. Result

Let $S$ be a minimal-depth counterexample to Wilf's conjecture
($W(S)<0\le W(T)$ for the conductor truncation $T$).  Then

$$\boxed{q(S)=7 \implies |L(S)|\ge 41.}$$

Equivalently, the frontier cell $(q,|L|)=(7,40)$ is excluded.  Combined with
the previously accepted frontiers ($|L|\le 39$ excluded at $q=7$:
`results/topheavy-beyond-5.md` §9 and its predecessors), this advances the
$q=7$ frontier from $|L|\ge 40$ to $|L|\ge 41$.

Exact certificate summary for the cell $(7,40)$:

| quantity | exact value |
|---|---:|
| necessary-condition rows enumerated | **4,646,097** |
| SHA-256 of the canonical row list `list/sigs_q7_L40.txt` | `2362bd02d8c8d763c0776e3bee3b0161cad3b36c3a42564fb28b92e8f783b27a` |
| independent enumerators byte-identical | `enum_m7`, `indep_enum_m7`, `indep_enum_fast` (3 of 3) |
| rows passing third exact verifier `verify_rows` | **4,646,097 / 4,646,097** (`VERIFY_ROWS PASS q=7 rows=4646097`) |
| deterministic search shards | 93 (50,000 rows each; last 46,097) |
| exact level-freezing search nodes | **1,826,743,748** |
| `leaves` / `valid` / `found` | **0 / 0 / 0** in every shard |

The exact verifier command and its final line:

```sh
bash research/topheavy-beyond-6/D4/run_all.sh
```

produces `logs/VERIFY.out` ending with

```
VERIFY_ALL_PASSED rows=4646097 nodes=1826743748 shards=93 leaves=0 valid=0 found=0 list_sha256=2362bd02d8c8d763c0776e3bee3b0161cad3b36c3a42564fb28b92e8f783b27a elapsed=126.4s
```

(`--full` additionally re-executes all 93 exact search shards and checks that
every shard reproduces its saved exact node total; see §5.)

---

## 1. Necessary-condition row list and independent enumeration

The row format, all definitions and the accepted necessary conditions are
those of `results/topheavy-exclusion.md` §2.4 (N1)–(N5), the exact $p_q$
criterion of `results/near-miss-topheavy.md` Theorem 3.1 and
`results/topheavy-beyond-4.md` Lemma 6.1, the proved all-profile depth bounds
$W_0(S)\ge\Phi_q(n)$ ($q\le9$; for $q=10$ the proved $B_{10}(n)$),
$W_0(T)\ge\Phi_{q-1}(n(T))$, and $\alpha_1\le m-1-\rho$.  A row is

```
L0, alpha_1..alpha_{q-1}, p_2..p_{q-1}, n, D, delta, alpha_q, p_q, m, e, rho, 0, 0
```

with all derived identities checked directly by the third verifier.  The
enumerators are byte-identical copies of the accepted m7 sources (source
audit in `logs/inherited_source_audit.txt`; the accepted m7
`SHA256SUMS` verifies):

- `src/enum_m7.cpp` — SHA-256 `701758d8630aef7a4c585e29b44725fc3e1eb4aab1e5b64049bd2dcd1bdd80e0`
  (accepted enumerator, uses the exact $A_0/B_0$ interval form of the $p_q$
  criterion);
- `src/indep_enum_fast.cpp` — SHA-256 `ca3953f5ea1767005fcfe7b012ab8eec956b0636a7c2fa4ceced2572426268c2`
  (written directly from $W_0,W,W(T)$ and the capacity caps, no $A_0/B_0$
  interval formula; only loop narrowing by equivalent inequalities);
- `src/indep_enum_m7.cpp` — SHA-256 `b63c3d981f41f72714c4e9674f1838ec6f5f2e7ac57ca5608a77346528ff1892`
  (original independent enumerator).

For $(q,L)=(7,40)$ all three produce **4,646,097** rows, byte-for-byte
identical, with SHA-256
`2362bd02d8c8d763c0776e3bee3b0161cad3b36c3a42564fb28b92e8f783b27a`.
The list has no duplicate lines (exact `LC_ALL=C sort` + `uniq -d` check:
4,646,097 lines, 0 duplicate lines).

The third exact row checker `src/verify_rows.cpp` (SHA-256
`28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b`) checks
on every line: all level/profile identities; (N1) $n\ge5$, $m\ge20$,
$3e<m$, $0\le\rho\le m-2$; (N2) $\alpha_q\ge1$,
$\delta\ge\lfloor q/2\rfloor-1$, $n(T)\ge2$; $p_j\le\alpha_j$;
$\alpha_1\le m-1-\rho$; the exact $p_q$ interval $B\le\rho\le A-1$ and the
direct forms $W=\rho-A<0$, $W(T)=\rho-B\ge0$ and the strict consequence
$\alpha_q(q+\delta)>(n-1)H$; (N3) both depth bounds; (N5) all carry caps and
the raw pair bound.  It prints `VERIFY_ROWS PASS q=7 rows=4646097`.

Row-list statistics from this list: $29\le m\le67$, $2\le e\le10$,
$0\le\alpha_1\le3$, $0\le p_q\le5$; used below for the overflow bound on the
coverage tables.

---

## 2. Exact level-freezing search and the two sound prunings

The search is the accepted exact level-freezing DFS implementing Lemmas
2.1–2.3 of `results/topheavy-beyond.md`: choose level-1 primitives among
residues $1,\dots,m-1-\rho$; at each level $\ell$ the number of residues
whose current closed distance has level exactly $\ell$ must equal
$\alpha_\ell-p_\ell$, and the $p_\ell$ level-$\ell$ primitives are chosen
among residues whose current level exceeds $\ell$; at the leaf require
$\mathrm{dist}(r^*)>c-1$ and
$\#\{r:\mathrm{dist}(r)>\mathrm{tail}(r)\}=p_q$; check
$W=e|L|-c$ exactly.

Our `src/search_pruned.cpp` (SHA-256
`131d48d0d08104dd948142cb9a8379f16d78bc6824ae1c5b0e5dc27ccc5d58ff`) is
exactly the accepted m1 `search_v7.cpp` (SHA-256
`6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c`, validated
in `.ultramath/smxy17cya/m1/REPORT.md`) with **only** the `main` driver loop
changed (OpenMP `parallel for` reduction and printing `ROW` lines only when
`valid>0 || found>0`).  The verifier proves this exact patch equality from
the two source files (`SOURCE_AUDIT_PASSED`).  The DFS, including the
accepted Lemma 2.3(4) pruning and the two additional sound prunings below,
is byte-identical to `search_v7.cpp`.

### Pruning A (future-multiset coverage bound)

At a partial state at level $\ell$, let $d_s$ be the exact current closed
distances (minimum sum of already chosen primitives congruent to $s\bmod m$,
$\infty$ if none), let `left` be the number of level-$\ell$ primitives
remaining to choose, and let $p_j$ ($j>\ell$) be the numbers of primitives
at future levels.  Define lower bounds on future primitive values
$b_{\min,1}=m+1$ (a level-1 primitive is $m+r$ with $1\le r\le r^*$) and
$b_{\min,j}=jm-\rho$ ($j\ge2$, the lower endpoint of $I_j$).
Let $\mathrm{repTab}[\ell][\text{left}][B]$ count multisets formed from
`left` level-$\ell$ slots and the $p_j$ slots at levels $j>\ell$ whose total
value (using $b_{\min}$) is at most $B$.

At a valid leaf with top count $p_q$, at least $m-1-p_q$ nonzero residues
satisfy $\mathrm{dist}(r)\le\mathrm{tail}(r)\le\max v=c+m-1$.  For each such
residue $r$, write the final Apéry element as a sum of already chosen
primitives plus a multiset of not-yet-chosen primitives.  If the
already-chosen part lies in residue $s$, replacing it by $d_s$ only
decreases the value, so $d_s+\mathrm{cost}(\text{multiset})\le\max v$.
The map $r\mapsto(s,\text{multiset})$ is injective because
$r\equiv s+\sum\text{multiset}\pmod m$.  Hence

$$\#\{r\ne0:\mathrm{dist}_{\rm final}(r)\le\mathrm{tail}(r)\}
\le
\sum_{\substack{s:\,d_s<\infty\\ d_s\le\max v}}
\mathrm{repTab}[\ell][\text{left}][\max v-d_s]-1,$$

the $-1$ removing the pair $(s=0,\varnothing)$ which represents residue $0$.
If this right-hand side is $<m-1-p_q$, no valid leaf exists in the subtree
and `coverageRepBound` prunes it.  `repTab` is computed exactly in `int64`.
For our list $e\le10$ and $m\ge29$, so there are at most $9$ slots and every
future primitive is $\ge m+1$, hence every multiset with total
$\le\max v\le8m-1$ has size $\le7$; the largest possible table entry is
$\binom{9+7}{7}=11{,}440$, so no overflow can occur.

### Pruning B (level-2 forced-removal bound)

At level $\ell=2$, let $\mathrm{cur}_3$ be the current number of residues
whose closed distance has level exactly $3$, and let
$\mathrm{want}_3=\alpha_3-p_3$.  Adding a level-2 primitive $b=2m+v$
($v\ge-\rho$) cannot lower a residue to level $\le2$: any sum of $b$ with a
primitive of level $\ge2$ has level $\ge3$ by Lemma 2.1(2); any sum with a
level-1 primitive $m+u$ ($u\ge1$) has level
$3+\lfloor(u+v+\rho)/m\rfloor\ge3$; multiples $kb$ ($k\ge2$) have level
$\ge2k-(k-1)\ge3$.  Therefore a residue currently at level $3$ can leave
level $3$ only by being chosen itself as a remaining level-2 primitive (it
then moves to level $2$).  If $\mathrm{cur}_3>\mathrm{want}_3$, at least
$\mathrm{cur}_3-\mathrm{want}_3$ such residues must still be chosen; the
code checks this number is at most both `left` and the number of still
available level-2 candidate positions (`futureAvail`) and prunes otherwise.
The code recomputes $\mathrm{cur}_3$ after every trial primitive, so new
level-3 residues created by earlier chosen level-2 primitives are accounted
for.

Both prunings remove only subtrees with no valid leaf; neither changes the
set of valid leaves or the `valid`/`found` counts.

### Positive controls (freshly compiled pruned vs unpruned search)

`src/gen_controls_q7.py` constructs actual numerical semigroups from exact
Kunz/Apéry vectors and random generating sets and writes their exact q=7
signature rows (3,531 unique q=7 rows).  All comparisons are exact
row-by-row on `ROW` lines and on the `DONE` totals, using freshly compiled
`indep_search` (unpruned, SHA `fc2ec80b…`) and `search_pruned`:

| control set | rows | leaves | valid | found | unpruned nodes | pruned nodes |
|---|---:|---:|---:|---:|---:|---:|
| `controls_q7_mle15.txt` ($m\le15$) | 2,171 | 14,264,671 | **3,276,991** | 0 | 51,201,489 | 49,605,395 |
| `controls_q7_large_e8.txt` ($m>15,e\le8$) | 1,350 | 426,856 | **35,952** | 0 | 119,175,216 | 114,994,833 |
| live first 200 rows of `large_e8` | 200 | 3,351 | 633 | 0 | 149,636 | 143,969 |

Every one of the 3,721 tested control rows agrees **exactly** on
`(leaves, valid, found, m, rho)`, and every reported row set and total
`rows/leaves/valid/found` agrees.  The remaining 10 rows of the 3,531-row
control pool have $m>15,e>8$ and were not used (slow searches; not needed).
Baseline controls: `enum_m7 7 24` reproduces the accepted $(7,24)$ list
byte-for-byte (SHA `c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff`);
`indep_search` reproduces the accepted node count 2,156 and
`search_pruned` gives 742 nodes, both `leaves=0 valid=0 found=0`;
`verify_rows` accepts the accepted old frontier lists
$(7,36),(8,41),(9,44),(10,48)$ (`logs/baseline_verify_rows_old_frontiers.out`).
The accepted m1 validation of `search_v7` on q=5,6 exhaustive/random controls
is inherited unchanged because the DFS is byte-identical.

---

## 3. Exact sharded search certificate

The canonical list was split deterministically into 93 chunks of 50,000
lines (last chunk 46,097); each shard was searched by `search_pruned` with
exact integer `int64` counters, `OMP_NUM_THREADS=2`, and resumable logs
`logs/shards/search_s000.out` … `search_s092.out`.  Every DONE line is of the
form

```
DONE q=7 rows=<expected shard lines> nodes=<exact int> leaves=0 valid=0 found=0
```

with no `ROW`/counterexample lines.  Exact aggregation (Python integers) of
the 93 shard logs gives

```
AGGREGATE PASSED rows=4646097 shards=93 nodes=1826743748 leaves=0 valid=0 found=0
```

The concatenation `s000 || s001 || ... || s092` of the shard row files has
SHA-256 `2362bd02…` equal to the canonical list (and `verifier` checks each
shard's row count against deterministic chunk boundaries).  The exact
per-shard counts are saved in `logs/search_shards_summary.json`.  Our full
run took 3 resumable batches (5 + 30 + 58 shards; 380 s user CPU, ~24 min
wall at ~26% CPU share on the shared VM); the node total is deterministic
and independent of thread count.

---

## 4. Exact verifier and reproduction

Package directory: `research/topheavy-beyond-6/D4/`.

Single reproduction/audit command (from the repository root):

```sh
bash research/topheavy-beyond-6/D4/run_all.sh
```

The default audit takes about 2–3 minutes on the shared VM.  It:

1. audits all 7 source SHA-256 values and proves the exact main-loop patch
   from accepted m1 `search_v7.cpp` to our `search_pruned.cpp`;
2. compiles all six binaries fresh from source with `g++ -O3 -march=native
   -std=c++17` (OpenMP only for the two search drivers);
3. re-enumerates all 4,646,097 rows with `enum_m7` and `indep_enum_fast` and
   requires byte identity + SHA-256 `2362bd02…` with `list/sigs_q7_L40.txt`;
4. runs `verify_rows` on every row (`VERIFY_ROWS PASS q=7 rows=4646097`);
5. audits all 93 shard logs and `logs/search_shards_summary.json`, checking
   rows sum, nodes sum `1,826,743,748`, and `leaves=valid=found=0`;
6. re-executes shards `s000` and `s011` from the canonical list and matches
   their saved exact node totals (`27,638,931` and `10,284,831`);
7. re-checks saved full control logs and runs live unpruned-vs-pruned
   controls on all 2,171 $m\le15$ rows and 200 $m>15$ rows;
8. reproduces baseline $(7,24)$ enumeration SHA and node counts and writes
   `SHA256SUMS`, verifying it with `sha256sum -c`.

Additional modes:

```sh
bash research/topheavy-beyond-6/D4/run_all.sh --deep   # also re-run indep_enum_m7 (3rd enumerator)
bash research/topheavy-beyond-6/D4/run_all.sh --full   # also re-run all 93 shards, compare per-shard exact nodes
```

Verifier output from our run is saved in `logs/VERIFY.out`; the final line is
quoted in §0.  The 93 shard logs, canonical list SHA, row verifier output,
control logs, source audit and `SHA256SUMS` are all in this package.

### File map

- `REPORT.md`, `SHA256SUMS`, `logs/VERIFY.out`.
- `list/sigs_q7_L40.txt` — canonical 4,646,097-row list (SHA `2362bd02…`).
- `src/enum_m7.cpp`, `src/indep_enum_m7.cpp`, `src/indep_enum_fast.cpp`,
  `src/verify_rows.cpp`, `src/indep_search_unpruned.cpp` — byte-identical
  accepted m7 sources; `src/search_v7_m1_original.cpp` — accepted m1
  `search_v7` source; `src/search_pruned.cpp` — our main-loop patch;
  `src/gen_controls_q7.py`, `src/aggregate.py`, `src/check_controls.py`,
  `src/verify_all.py`, `src/make_sha.py`, `src/run_shards.sh`,
  `run_all.sh`.
- `logs/shards/search_s000.out` … `search_s092.out`,
  `logs/search_shards_summary.json`, `logs/enum_*.out`,
  `logs/indep_enum_*.out`, `logs/verify_rows_q7_L40.out`,
  `logs/controls_q7_*.out`, `logs/baseline_*`,
  `logs/inherited_source_audit.txt`.
- `controls/controls_q7_all.txt`, `controls/controls_q7_mle15.txt`,
  `controls/controls_q7_large_e8.txt`, `controls/sigs_q7_L24.txt`.

---

## 5. Proved / checked exactly / refuted / still open

**Proved (conditional on the accepted necessary conditions (N1)–(N5), the
exact $p_q$ criterion, the proved all-profile depth bounds, and the accepted
level-freezing Lemmas 2.1–2.3, whose sources are cited above and byte-audited
here):** No minimal-depth counterexample to Wilf's conjecture has
$(q(S),|L(S)|)=(7,40)$.  Together with the accepted frontiers
(`results/topheavy-beyond-5.md` §9: $q=7,|L|\le39$ excluded), every
minimal-depth counterexample with $q(S)=7$ satisfies $|L(S)|\ge41$.

**Checked exactly:** 4,646,097 necessary-condition rows (three byte-identical
enumerators and third exact row verifier on every row); 93 deterministic
exact level-freezing search shards totaling 1,826,743,748 nodes with
`leaves=valid=found=0`; exact aggregate and per-shard counts; positive
controls on 3,521 distinct q=7 rows (plus a live 200-row subset re-run) with
3,312,943 valid leaves (row-by-row exact agreement of the pruned and
unpruned searches) plus saved full control logs;
baseline $(7,24)$ SHA and node counts; source hashes and exact patch audit;
`SHA256SUMS`.

**Refuted / corrections:** None.  No counterexample was found; no accepted
statement is refuted.

**Still open:** The next $q=7$ cell $(7,41)$ and all higher $q=7$ layers;
$q\ge8$ upper frontiers at larger $|L|$ (the accepted $q=8,9,10$ bounds are
$|L|\ge46,49,53$); general top-heavy exclusion for arbitrary $|L|$; Wilf's
conjecture itself.  The exclusion here is exhaustive only for the single
finite cell $(7,40)$ under the cited accepted necessary conditions.
