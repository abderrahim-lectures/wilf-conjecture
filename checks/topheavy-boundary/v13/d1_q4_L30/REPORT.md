# Direction D1: exact exclusion of the $q=4$, $|L|=30$ frontier cell

**Member.** `m1` of swarm `smxyij5i2` (direction `d1`).
**Date.** 2026-12-22.
**Package.** `research/topheavy-beyond-6/d1_q4_L30/`.
**Arithmetic.** Every assertion in the saved verifier and certificates uses
exact Python integers / `fractions.Fraction`, exact C++ integer arithmetic
(`int`/`long long`), or SHA-256 checksums of deterministic files. No floating
point occurs in any certificate assertion or verifier check. The inherited LP
certificates were originally proposed by floating-point HiGHS, but every
saved dual is re-checked here in exact `Fraction` arithmetic.

## 1. Result

**Exact certified theorem.** No minimal-depth counterexample to Wilf's
conjecture of depth $q=4$ has $|L(S)|=30$. More explicitly, all 704,049
necessary-condition rows of the accepted $(N1)$--$(N5)$ + exact-$p_q$ +
depth-bound enumeration for $(q,|L|)=(4,30)$ are eliminated by exact
rational Hilbert--Macaulay Farkas certificates and an exact level-freezing
search:

| stage | count | outcome |
|---|---:|---|
| full enumerated rows | 704,049 | SHA-256 `db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1` |
| distinct $(\\alpha,p,\\alpha_q)$ keys | 13,945 | exact input key set |
| LP Farkas certificates | 13,734 | exact `Fraction` re-check, `bad=0` |
| LP-survivor keys / rows | 211 / 1,908 | exact filter match |
| sharpened-window certificates | 1,038 | exact `Fraction` re-check, `bad=0` |
| sharp-feasible rows | 870 | exact partition |
| width certificates | 529 | exact `Fraction` re-check, `bad=0` |
| width-feasible / search rows | 341 | all have $p_q=0$, $W\\in[-16,-1]$ |
| exact search over all 341 rows | **9,768,260 nodes** | **`leaves=0 valid=0 found=0`** |

Thus the cell $(q,|L|)=(4,30)$ is excluded. Combined with the accepted m2
package (`results/topheavy-beyond-5.md` §4, cells $L=4,\\ldots,29$ excluded),
every minimal-depth counterexample at depth $q=4$ satisfies
$$\\boxed{|L(S)|\\ge 31.}$$
The cell $|L|=31$ and higher remain open.

## 2. Exact reduction audit (704,049 $\\to$ 341)

The saved canonical list for $(4,30)$ has 704,049 rows and 13,945 distinct LP
keys. The exact partition verified by `src/verify_all.py` is

```
13,945 keys = 13,734 LP-certified keys + 211 LP-survivor keys
1,908 LP-survivor rows = 1,038 sharp-certified + 870 sharp-feasible rows
  870 sharp-feasible rows = 529 width-certified + 341 width-feasible rows
```

All 13,734 LP certificates, all 1,038 sharpened-window certificates and all
529 width certificates were re-checked from the definitions in exact
`Fraction` arithmetic; no `bad` certificate exists. Every certified key/row
occurs in the preceding list, duplicates and overlaps are absent, and the
unions are exact. The `verify_all.py` script also filters the full 704,049-row
list through the 211 survivor keys and checks the result is identical, row by
row and in order, to the saved 1,908-row list. All 341 final rows satisfy the
exact level/profile identities ($n=\\sum p_i$, $D=H-n$, $\\delta=2\\alpha_1+
\\alpha_2$, $m=H+\\alpha_q+p_q$, $e=n+p_q$, $|L|=4+3\\alpha_1+2\\alpha_2+
\\alpha_3$, $W=e|L|-c=W_0+p_q(|L|-4)$).

The enumeration itself was independently reproduced in two ways:

* the canonical enumerator `src/enum_signatures.py` was rerun from scratch and
  produced 704,049 rows, byte-identical to the saved gzip list, with SHA-256
  `db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1`;
* the independent enumerator `src/indep_enum.py` (`enum_sigs(4,30)`) produced
  a set of 704,049 rows with symmetric difference $0$.

Both copied enumerators are byte-identical to the accepted m2 scripts
(`logs/INHERITED_AUDIT.txt`).

## 3. Exact search and the sound pruning used

The package uses a clean exact level-freezing search (`src/search_q4.cpp`):
primitives are chosen level by level; at level $\\ell$ the number of residues
whose current distance lies in $I_\\ell$ must equal
$\\alpha_\\ell-p_\\ell$; level-1 primitives are restricted to residues
$1,\\ldots,m-1-\\rho$; at the leaf it checks $d_{r^*}>c-1$ for
$r^*=m-1-\\rho$ and $\\#\\{r:d_r>\\mathrm{tail}_r\\}=p_q$ exactly.

Only one pruning is enabled. (`maxDecBound` and the level-2 forced-removal
pruning from the prior `search_v7` are **not** used; the latter two were
disabled to minimize the trusted base.) At a state with current exact
distances $d_s$, current level $\\ell$, `left` remaining level-$\\ell$
primitives, and future primitive counts $p_j$, define the lower-bound costs
$$b_1=m+1,\\qquad b_j=jm-\\rho\\quad(2\\le j<q),$$
and let $M(\\ell,\\mathrm{left},B)$ be the number of multisets of future
primitive occurrences with total lower-bound cost at most $B$, where a level
$j$ has $s_j=p_j$ slots ($j>\\ell$) and the current level has
$s_\\ell=\\mathrm{left}$ slots:
$$M(\\ell,\\mathrm{left},B)=
\\sum_{\\substack{c_\\ell,\\ldots,c_{q-1}\\ge0\\\\ \\sum_j c_jb_j\\le B}}
\\prod_{j=\\ell}^{q-1}\\binom{s_j+c_j-1}{c_j}.$$
Every final covered nonzero residue $r$ (i.e. $d^*_r\\le\\mathrm{tail}_r\\le
\\max v=c+m-1$) has a representation of its Apéry element as a sum of chosen
primitives. Splitting that representation into already chosen terms (residue
$s$, sum $F$) and future terms (sum $U$), minimality gives $d_s\\le F$, so
$U=d^*_r-F\\le\\mathrm{tail}_r-d_s\\le\\max v-d_s$, and the future multiset
is counted by $M(\\ell,\\mathrm{left},\\max v-d_s)$. Distinct residues $r$
give distinct pairs $(s,\\text{future multiset})$ in any fixed completion,
because their residues mod $m$ differ. Hence
$$\\#\\{r\\ne0:d^*_r\\le\\mathrm{tail}_r\\}
\\le \\sum_{s:d_s<\\infty}M(\\ell,\\mathrm{left},\\max v-d_s)-1,$$
where the $-1$ subtracts the pair $(s=0,\\varnothing)$ representing residue
$0$. A valid leaf needs exactly $m-1-p_q$ covered nonzero residues, so
pruning when the right side is $<m-1-p_q$ is exact. The C++ table
`repTab` computes precisely $M(\\ell,\\mathrm{left},B)$, with no overflow for
$q=4,m\\le86$ (counts are tiny compared with the saturating threshold
$4\\times10^{18}$).

The full search is split deterministically into 9 row shards of size 40
(`results/search_shards/`) and merged into `results/search_canonical.log`.
The canonical search log has SHA-256
`8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f`
and totals 341 rows, 9,768,260 nodes, `leaves=0 valid=0 found=0`.

## 4. Positive controls

The pruned search (`mode=1`) was compared row-by-row against the completely
unpruned level-freezing DFS (`mode=0`) on two saved control sets:

1. **Exhaustive $q=4$ semigroups, $m=5,\\ldots,10$.**
   `data/q4_controls_exhaustive_m5_m10.txt` contains all 6,948 distinct
   signature rows obtained from all numerical semigroups with multiplicity
   $m=5..10$ and depth $q=4$ (enumerated by all Kunz coordinates
   $1\\le k_r\\le4$ with max $4$ and the Kunz inequalities; SHA-256
   `56127f40a7cbfe196e36add6266f2d65b550d03f95b3f7faeb77899f95c8c6f0`).
   Results:
   * unpruned mode 0: 1,665,616 nodes, 737,921 leaves, `valid=69,649`,
     `found=0`;
   * pruned mode 1: 1,443,341 nodes, 435,707 leaves, `valid=69,649`,
     `found=0`;
   * every one of the 6,948 rows has `valid>0`, and `valid`/`found` agree
     row-by-row on all 6,948 rows.
2. **Random larger-multiplicity $q=4$ semigroups, $m=11..40$.**
   `data/q4_controls_random_m11_40.txt` contains 500 distinct realizable rows
   (fixed seed 12345, exact Apéry-set Dijkstra and exact invariants; SHA-256
   `bcc9db31087ec9cf191fe98c654f19ac93c5d5c7182f3fcd3b76114c493b2889`).
   Results:
   * unpruned mode 0: 6,258,344 nodes, 132,028 leaves, `valid=7,981`,
     `found=0`;
   * pruned mode 1: 6,209,839 nodes, 40,638 leaves, `valid=7,981`,
     `found=0`;
   * every row has `valid>0`, and `valid`/`found` agree row-by-row.

Thus the pruning never removes a valid leaf on either exhaustive small-$m$
or larger-$m$ positive controls, and the pruned/unpruned totals match exactly
in both control families.

## 5. Inherited-source audit

`logs/INHERITED_AUDIT.txt` records SHA-256 equality between each copied
source/data artifact and its read-only m2 original:

* `src/enum_signatures.py` = `m2/tools/enum_signatures.py`
  (`96780bd4...`);
* `src/indep_enum.py` = `m2/tools/indep_enum.py` (`5e65fec...`);
* `src/verify_farkas_ref.py` = `m2/tools/verify_farkas.py`
  (`77a546c9...`);
* `src/verify_sharp_ref.py` = `m2/tools/verify_sharp_m1.py`
  (`e6b23507...`);
* all eight copied data files (full list, LP/sharp/width certificates,
  survivor lists, final width-feasible list) equal their m2 originals.

No prior binary is used. The unsound `indep_search4.cpp` ("fast3"), the
all-divisor Kneser screen, carry-free depth-4 formulas, and the `W_fake`
invariant are not used anywhere in this package.

Key data hashes:

```
4267a8d5555cb8656c576b369216de522f61f3b621c06389a43ee7d69250adeb  data/q4_L30_sigs.txt.gz
d76648d2aa219b0147e16456b84a731fefe572e2f3a701fa8b5ac4596e9c706f  data/q4_L30_farkas.jsonl.gz
8ee911696a7b5b6ef19d730fc6ed03fa4502357f620786bb93b067fe5f4f70d5  data/q4_L30_lp_surv.txt
beff3c0113e51ad34c9e15dae5fe66bb44b80205078543d8c320ade5a7fbf445  data/q4_L30_sharp_farkas.jsonl.gz
2f8631169573013bc7b92eddc6664c21503485912982bd2903b4339cae8edbcf  data/q4_L30_sharp_feasible.txt
3c3edee8c435419ccf773a6b82953d41b0a492a2e57d5d81adac2eb9417e895b  data/q4_L30_width_farkas.jsonl.gz
4509ae7b09eff16c98b2a887dc09cac31b7e5c3fa0ec4c31f6363e51e863efbc  data/q4_L30_width_feasible.txt
8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f  results/search_canonical.log
```

The full package manifest is `SHA256SUMS` (verified by
`src/verify_all.py`).

## 6. Exact verifier command and output

Single full reproduction command (compiles `src/search_q4.cpp`, re-enumerates
704,049 rows by both enumerators, re-checks every certificate/partition,
reruns the sharded search, and reruns both positive-control families):

```sh
bash research/topheavy-beyond-6/d1_q4_L30/run_all.sh
```

Latest full run output (`logs/run_all_full.out`):

```
=== 1. full 704,049-row enumeration and exact certificate partitions ===
FULL rows=704049 keys=13945 sha256=db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1 decompressed_bytes=27307428
LP_CERTS checked=13734 bad=0 surv_keys=211 partition=exact
LP_SURV rows=1908 exact_filter_match=1
SHARP_CERTS checked=1038 bad=0 sharp_feas=870 partition=exact
WIDTH_CERTS checked=529 bad=0 width_feas=341 partition=exact pq_values=[0] W_range=[-16,-1]
=== 2. byte-exact re-enumeration and controls regeneration ===
CANONICAL_ENUM rows=704049 sha256=db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1 byte_identical=1
INDEP_ENUM rows=704049 symmetric_diff=0 time=64.2s
CONTROLS_REGEN rows=6948 sha256=56127f40a7cbfe196e36add6266f2d65b550d03f95b3f7faeb77899f95c8c6f0 byte_identical=1
RANDOM_CONTROLS_REGEN rows=500 sha256=bcc9db31087ec9cf191fe98c654f19ac93c5d5c7182f3fcd3b76114c493b2889 byte_identical=1
=== 3. exact search over 341 width-feasible rows ===
SHARDED_SEARCH_DONE q=4 mode=1 rows=341 nodes=9768260 leaves=0 valid=0 found=0 sha256=8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f
SEARCH rows=341 nodes=9768260 leaves=0 valid=0 found=0 sha256=8780a95e7fd4c2f46e54dd51ea60945ae8e576cc192a8aca003de4730bc9132f
=== 4. positive controls: pruned vs unpruned on 6,948 q=4 signatures ===
DONE q=4 mode=0 rows=6948 start=0 end=6948 nodes=1665616 leaves=737921 valid=69649 found=0
DONE q=4 mode=1 rows=6948 start=0 end=6948 nodes=1443341 leaves=435707 valid=69649 found=0
CONTROLS rows_compared=6948 all_valid_positive=6948 mode0_nodes=1665616 mode0_valid=69649 mode1_nodes=1443341 mode1_valid=69649 found=0 row_equal=1
DONE q=4 mode=0 rows=500 start=0 end=500 nodes=6258344 leaves=132028 valid=7981 found=0
DONE q=4 mode=1 rows=500 start=0 end=500 nodes=6209839 leaves=40638 valid=7981 found=0
RANDOM_CONTROLS rows_compared=500 mode0_nodes=6258344 mode0_valid=7981 mode1_nodes=6209839 mode1_valid=7981 found=0 row_equal=1
D1_Q4_L30_VERIFY_PASSED time=208.1s
```

A quick saved-artifact verification (no re-enumeration; verifies all
certificates, partitions, saved search/control logs and `SHA256SUMS`) is:

```sh
bash research/topheavy-beyond-6/d1_q4_L30/run_all.sh --saved-only
```

## 7. Proved / checked exactly / refuted / still open

* **Proved (modulo the accepted m2 enumeration reduction chain and exact
  certificates):** no minimal-depth counterexample of depth $q=4$ has
  $|L|=30$; combining with the accepted $L\\le29$ cells gives $|L|\\ge31$
  for every minimal-depth counterexample at $q=4$.
* **Proved analytically here:** soundness of the future-multiset coverage
  pruning used by the search (§3).
* **Checked exactly:** 13,734 LP + 1,038 sharpened-window + 529 width Farkas
  certificates (`bad=0`), all partitions and filter matches, 704,049-row
  canonical and independent enumeration, all 341 row identities, the
  9,768,260-node exact search (`leaves=0 valid=0 found=0`), and 7,448
  positive-control rows (6,948 exhaustive $m=5..10$ + 500 random
  $m=11..40$) with row-by-row pruned/unpruned equality.
* **Refuted / corrected:** none. In particular, the previously known unsound
  `indep_search4.cpp`, carry-free depth-4 formulas, Kneser screen and
  `W_fake` invariant are not reused.
* **Still open:** frontier cells $(4,L)$ for $|L|\\ge31$, the general
  top-heavy exclusion and completion inequality, and Wilf's conjecture.
