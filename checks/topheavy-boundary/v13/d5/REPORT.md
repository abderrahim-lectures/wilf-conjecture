# D5 — K=9 forced-both exclusion (all 403 signatures) and K=10 partial reduction

**Member.** m5, swarm `smxyij5i2` (direction D5). **Date.** 2026-12-22.
All assertions in every certificate, verifier and search use exact integer
arithmetic only (C++ `int`/`long long`, Python `int`). No floating point is
used in any certificate assertion; the inherited `enum_abstract` enumerator
is integer-only.

## 0. Headline results

1. **All 403 forced-both K=9 concentrated depth-4 signatures admit no
   realization with $W<0$** (regardless of $p_4$).
   * Independent audit of the accepted K=9 auxiliary enumeration:
     **2,655,082 auxiliary solutions / 941 signatures**, all constraints
     re-checked (`audit_k9.py`); **403 forced-both** signatures
     (every auxiliary solution has $\alpha_2+U=45$, $V\ge1$).
   * Bound A kills **73** signatures; the exact $D_3$ counting bound kills
     **31** more; **299 signatures / 4,163 $\rho$-cases** remain, all with
     $p_4=0$ (the 9 signatures with $p_{\max}=1$ have all $p_4\ge1$ cases
     eliminated by the same $D_3$ inequality, min slack 51).
   * Exact sequential sharded search over all **4,163 cases**:
     $$\boxed{4{,}163\ \text{cases},\qquad 278{,}648{,}214\ \text{nodes},\qquad
     \text{leaves}=0,\qquad \text{found}=0,\qquad \text{no node cap}.}$$
     Maximum single case: $(9,37,160),\rho=2$, **1,280,854 nodes**.
     Canonical output SHA-256
     `acd0a0039958ba47ec24f5e5978ff2f63569f769302dbf045f7637ec9fd0e608`.
2. **K=10 exact partial reduction and feasible partial search.**
   * Independent validator over the K=10 auxiliary enumeration stream:
     **13,144,005 auxiliary solutions / 2,043 signatures** (`analyze_k10.cpp`;
     all Theorem C/Macaulay constraints re-checked).
   * **775 forced-both** signatures ($\alpha_2+U=55$, $V\ge1$); bound A kills
     **102** leaving 673; the sharp $D_3$ bound (exact tables $m\le6,L\le60$,
     trivial upper bound otherwise) kills **16** more, leaving **657
     signatures / 15,680 $\rho$-cases** (all $p_4=0$; 52 signatures have
     $p_{\max}\ge1$, and the $D_3$ bound eliminates every $p_4\ge1$ case,
     total cases equals p4=0 cases). This is a **reduction only**.
   * Feasible exact search of a deterministic 11-signature slice (all
     single-case surviving signatures with $\alpha_2\in\{2,3,6,7,8,9,13\}$):
     11 cases, **98,740 nodes**, `leaves=0 found=0`. No claim is made for the
     remaining 648 signatures / 15,669 cases.
3. New sound pruning lemmas for forced-both search (proved in §3): exact
   conductor condition $\tau-1\notin D_1\cup D_2\cup D_3$, exact high pair-sum
   Bad$_U$ propagation, and a low-pair budget completion lower bound $g$ for
   future elements giving tighter $V/W$ upper bounds. These prunings are
   cross-checked on 13 actual concentrated depth-4 $p_4=0$ forced-both
   semigroups ($K=4,5,6$) against the inherited `search_k`, and the inherited
   search cross-checks 70 deterministic K=9 cases; all found counts agree.

---

## 1. K=9 reduction audit (exact recomputation from `sols_k9.txt`)

Input: `.ultramath/smxxp4gfx/m5/work/sols_k9.txt`, SHA-256
`27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631`
(accepted enumeration, 122,859,312 bytes). `scripts/audit_k9.py`:

* verifies the SHA-256 and parses every `SOL` line;
* re-checks every one of the 15 integers per line against the exact K=9
  constraints: $K=9$, $0\le \alpha_2$, $\alpha_2+U\le45$, $0\le o\le\min(U,V)$,
  $r=V-o$, $V+W\le \alpha_2^{(2)}$, $r\le\alpha_2^{(2)}$,
  $z\le(V+W)^{(3)}$, $q_0\le z$, $q=z-q_0\le W$, $q_0\le r^{(3)}$,
  $\alpha_3=U+r$, $\alpha_4=W+q_0$,
  $S_2=390+6(\alpha_2+U)-4(V+W)\ge0$,
  $S_3=10(\alpha_2+r)-4q_0\ge0$,
  $\mathrm{defect}=S_2+S_3+4o=390+16\alpha_2+6\alpha_3-4\alpha_4\in[0,119]$
  (Macaulay tables independently computed);
* reproduces all 941 signature summaries in `enum_k9.txt` exactly;
* matches the distinct $(\alpha_2+U,V,W)$ sets in the prior cache
  `k9_uvw.pkl` exactly;
* recomputes from scratch:
  - 941 signatures, **403 forced-both** (`all g=45, V>=1`), 538 nonforced;
  - bound A $W\le 165-\binom{11-\alpha_2}{3}+\max(0,r_{\max}-1)$ with
    $r_{\max}=119-\mathrm{defect}$ (convention $\binom{n}{3}=0$ for $n<3$):
    kills **73**, leaves **330**;
  - exact $D_3$ bound (with local copies of accepted exact tables $m\le4$,
    $L\le60$, and the trivial upper bound $\min(\binom{m+2}{3},L)$ for
    $m\ge5$): kills **31** more, leaves **299 signatures / 4,163
    $p_4=0$ $\rho$-cases**;
  - 9 signatures have $p_{\max}=1$, namely
    $(2,44,162),(2,44,163),(2,44,164),(2,44,165),(2,45,164),(2,45,165),
    (3,43,164),(3,43,165),(3,44,165)$.  For $p_4=1$, the same $D_3$
    inequality has strictly positive slack for every admissible tuple and
    every $\rho\le r_{\max}-(27+2\alpha_2+\alpha_3)$ (minimum slack 51,
    values 77,74,71,68,78,75,54,51,56); thus zero $p_4\ge1$ cases survive.
  - $W<0$ for $p_4=0$ is $\rho\le r_{\max}$ and for $p_4\ge1$ is
    $\rho\le r_{\max}-p_4(27+2\alpha_2+\alpha_3)$, since
    $W=\mathrm{defect}-120+\rho+p_4(27+2\alpha_2+\alpha_3)$.
* writes canonical `data/k9_cases_full.txt` (4,163 cases) and
  `data/k9_allowed_full.txt` (780 allowed $(\alpha_2,\alpha_3,\alpha_4,\rho,U,V,W)$
  rows; every row has $U=45-\alpha_2$).

**Proof of the K=9 $\rho$-case reduction from the accepted auxiliary
enumeration.** Every concentrated depth-4 semigroup with signature
$(\alpha_2,\alpha_3,\alpha_4)$ and $p_4=0$ has exact invariants generating an
auxiliary solution (Theorem C / Macaulay constraints, accepted in prior
reports) with defect $\mathrm{defect}=390+16\alpha_2+6\alpha_3-4\alpha_4$
and $W=\mathrm{defect}-120+\rho$. Hence $W<0\Rightarrow \rho\le r_{\max}$.
For a forced-both signature every auxiliary solution has $g=\alpha_2+U=45$
and $V\ge1$: total pair multisets $=45$, all pair sums $<\tau$ satisfy
$s\le2\tau-2<2\tau+\rho=T$, so equality $\alpha_2+U=45$ forces all 45 pair
sums distinct, none in $\Delta$, none in $\mathrm{Bad}_U$. Bound A and the
$D_3$ bound are the accepted K=8/K=9 $D_3$ counting bounds; only tuples
(V,W) satisfying $V+W\le165-\binom{m_{\rm up}+2}{3}+D_3(m_{\rm up},\max(0,L))$
with $m_{\rm up}=\max(0,9-\alpha_2)$, $L=T-3b_0$,
$b_0=\lfloor2\tau/3\rfloor+1$, can be realized.  All other $\rho$ are
analytically impossible.

---

## 2. Exact search implementation and soundness proof

`scripts/search_k9_fast.cpp` (SHA-256
`520f71b0c3b9ad64659335cad4e469f0a37356b614280db22314a5ad99977b1c`,
binary `outputs/search_k9_fast` SHA-256
`cb820d5091fcc25a8f7d05a1af7bac44167bec9e9583d21350a61126f2f64421`) is a
sequential deterministic branch-and-bound over ordered
$K$-subsets $\Delta\subset[1,\tau)$, $K=9$, with exact leaf evaluation of
levels $I_1,\dots,I_4$ (conductor condition $\mathrm{lev}[m-1]>3$,
$p_4$, $\alpha_2,\alpha_3,\alpha_4$), plus exact prunings:

1. **Defect-0 pair pruning** (incremental): when adding $v$, all new pair
   sums $2v,v+\Delta_i$ must be new (not in the current `pairMark`), and $v$
   must not equal any existing pair sum. This enforces all pair multisets
   distinct and disjoint from $\Delta$, necessary for forced-both.
2. **Exact low-pair count**: maintain `lowCount` = number of distinct pair
   sums $<\tau$. Final value must equal $\alpha_2$. At a prefix of size $n_k$
   with remaining $r=K-n_k$ elements, the maximum possible additional low
   pairs is attained by the smallest completion
   $A=\mathrm{cur}\cup\{\mathrm{next},\dots,\mathrm{next}+r-1\}$ and the
   minimum by the largest completion $B=\mathrm{cur}\cup\{\tau-r,\dots,\tau-1\}$;
   prune if `lowCount+minAdd>a2` or `lowCount+maxAdd<a2`. (Elementwise
   dominance proves both bounds.)
3. **Exact high-pair Bad$_U$ propagation**: for every current pair sum
   $s\in[\tau,T)$, maintain `badTarget[s-m]` (for $0<s-m<\tau$). If a new
   future element equals $t$ with `badTarget[t]>0`, or a new low pair sum
   equals $t$, or a new high pair sum has $s-m\in\{0\}\cup\Delta\cup D_{2,\rm low}$
   (including new elements/pairs in the same step), then that high pair sum
   lies in $\mathrm{Bad}_U=m(\{0\}\cup\Delta\cup D_{2,\rm low})$, so it
   contributes $0$ to $U$; since equality $\alpha_2+U=45$ is necessary for
   forced-both realizations and all pair sums are distinct, such a state is
   impossible and is pruned immediately.  Note if all high pair sums are
   good, final low pair count $=\alpha_2$ automatically gives
   $\alpha_2+U=45$.
4. **Exact carry-corrected $V,W$ bounds** (as in accepted `search_k.cpp`,
   reimplemented incrementally): maintain exact current
   $V_{\rm cur}=\#\{\text{distinct triple sums }s\in(0,\tau):s\notin\Delta,\ s\notin D_{2,\rm low}\}$
   and
   $W_{\rm cur}=\#\{\text{distinct triple sums }s\in[\tau,T):s\notin D_2,\
   s-m\notin\{0\}\cup\Delta\cup D_{2,\rm low}\cup D_{3,\rm low}\}$.
   The future upper bounds count future triple multisets from $A$ with sum
   $<\tau$ / $<T$ (`futV`, `futWT`); lower bounds subtract future elements,
   future low pair multisets, future low triple multisets and future high
   pair multisets from $B$. The allowed rectangle is checked against the
   saved allowed $(V,W)$ list for that $(\text{sig},\rho)$.
5. **Exact new completion lower bound $g$** (tightens $V,W$ upper bounds).
   At a prefix $C$ of size $n_k$ with remaining $r$, let
   `rbudget`$=\alpha_2-\mathrm{lowCount}$. Any feasible future vector
   $f_0<\dots<f_{r-1}$ in $[\mathrm{next},\tau)$ must have:
   * for each $w=1,\dots,n_k$: $f_{\lfloor\mathrm{rbudget}/w\rfloor}\ge
     \tau-c_{w-1}$ whenever $\lfloor\mathrm{rbudget}/w\rfloor<r$ (because
     $f<\tau-c_{w-1}$ creates at least $w$ low prefix-future pairs, and the
     total number of remaining low pairs is exactly `rbudget`);
   * $f_{r_0}\ge\lceil\tau/2\rceil$ whenever $r_0<r$, where
     $r_0=\max\{r:r(r+1)/2\le\mathrm{rbudget}\}$ (more than $r_0$ future
     elements below $\tau/2$ would already create $>r$ low future-future
     pairs);
   * $f_i$ cannot be a forbidden value: existing pair sums (`pairMark`),
     existing high-pair bad-targets (`badTarget`), or $\tau-1$
     (conductor condition below).
   Propagating these lower bounds forward (strictly increasing, skipping
   forbidden values) gives a vector $g\le f$ elementwise for every feasible
   completion $f$. Therefore the number of future triple multisets of $g$
   with sum $<\tau$ (resp. $<T$) is a valid upper bound on `futV` (resp.
   `futWT`), since triple sums are monotone in each element. If any $g_i\ge\tau$
   no completion exists.
6. **Exact conductor pruning**: in concentrated depth-4 with conductor
   $c=4m-\rho=3m+\tau$, we have $c-1=3m+\tau-1$. Using generators
   $m$ and $m+\delta$ ($\delta\in\Delta$), any representation of $c-1$
   uses at most 3 generators (since $4m>c-1$) and forces
   $\tau-1\in D_1\cup D_2\cup D_3$ (1-, 2- or 3-fold sum of $\Delta$).
   Conversely, if $\tau-1\in D_t$ for $t\le3$, then
   $c-1=(3-t)m+t m+\tau-1\in S$, so the conductor is $<c$. Hence a valid
   realization requires $\tau-1\notin D_1\cup D_2\cup D_3$. The search
   rejects immediately when the new element, a new pair sum, or a new triple
   sum equals $\tau-1$.
7. **Exact $V/W$ interval and signature necessary conditions**, inherited
   from accepted `search_k.cpp` and retained with exact integer arithmetic:
   allowed rectangle; $(45-\alpha_2)+V_{\rm ub}\ge\alpha_3$; and
   $W_{\rm ub}+\#\{4\text{-multisets of }A\text{ with sum}<\tau\}\ge\alpha_4$.
   `max_last_value` bounds the final element using the exact threshold
   list equivalence to inherited `count3_lt`: with
   $P=\mathrm{cur}\cup\{\mathrm{next},\dots,\mathrm{next}+r-2\}$,
   $\mathrm{count3\_lt}(P\cup\{v\},K,T)=
   \mathrm{fixed}(P)+H(v)$ where $H(v)$ counts a list of explicit thresholds
   $\ge v$ (pair/single/triple sums of $P$); the largest $v$ with
   $H(v)\ge \mathrm{need}$ is selected by exact `nth_element` on integers.
   It reproduces the inherited bound exactly.

**Soundness controls.** (i) `scripts/gen_pos_controls.py` finds 13 actual
concentrated depth-4 $p_4=0$ forced-both semigroups (6 at $K=4$, 6 at $K=5$,
1 at $K=6$, each verified from definitions: conductor, Apéry levels,
primitives, signature, $U,V,W$, $\alpha_2+U=\binom{K+1}{2}$). Both the
inherited `search_k` and `search_k9_fast` find every one, with matching
`found` counts (`logs/crosscheck_k9.out`).
(ii) `scripts/crosscheck_k9.py` runs the independently compiled inherited
`search_k.cpp` on 70 deterministic K=9 cases (60 smallest-node + 10 medium;
all selected cases from canonical output); all agree `found=0`.
(iii) A debug build checked the incremental $V_{\rm cur},W_{\rm cur}$,
`highTgood`, `badTarget` invariants against brute recomputation at every
node on several cases (`2 44 164 rho87`, `9 37 165 rho0`, `11 35 165 rho0/3`);
all passed. (Debug script removed from final package; logic is in
`search_k9_fast.cpp` and verified by positive controls.)

---

## 3. Search results

Canonical output `outputs/search_canonical.txt`, 4,163 lines, SHA-256
`acd0a0039958ba47ec24f5e5978ff2f63569f769302dbf045f7637ec9fd0e608`.
Produced by two deterministic shards (`--batch ... 0 2` and `... 1 2`,
`outputs/search_k9_fast`, 25m10s wall / 8m28s user under shared load).
`verify_k9_final.py` checks every line: key matches cases file one-to-one,
`D` length 10, `D[0]=1`, `sum(D)=nodes`, `leaves=0`, `found=0`, no `CAP`
marker; totals match 278,648,214 nodes.

Together with the analytic kills:
* 73 bound-A signatures excluded for all $W<0$;
* 31 sharp-$D_3$ signatures excluded for all $W<0$;
* 299 remaining signatures / 4,163 cases exact searched `found=0`;
* $p_4\ge1$ impossible for the 9 $p_{\max}=1$ signatures (D3 slack >0).
**Hence every one of the 403 forced-both K=9 signatures admits no
realization with $W<0$.**

---

## 4. K=10 partial reduction and search

`scripts/analyze_k10.cpp` reads `enum_abstract 10 1` (accepted exact
enumerator source SHA
`97ea93e2a52825b9fe1e675b2f1cedf79a27ae1c495633c64273590a8b0d5c01`) and
independently validates all **13,144,005** lines with the exact K=10
constraints (Macaulay tables recomputed):
* 2,043 signatures; **775 forced-both** ($g=55$, $V\ge1$), 1,268 nonforced;
* defect $=495+18\alpha_2+7\alpha_3-4\alpha_4\in[0,164]$,
  $W_0=\mathrm{defect}-165+\rho$, $p_{\max}=\lfloor(164-\mathrm{defect})/
  (30+2\alpha_2+\alpha_3)\rfloor$;
* bound A ($220-\binom{12-\alpha_2}{3}+\max(0,r_{\max}-1)$): kills **102**,
  leaves 673;
* sharp $D_3$ bound with exact tables for $m\le6,L\le60$ (hashes in
  `data/d3/`, identical to accepted `.ultramath/smxxp4gfx/m5/SHA256SUMS`)
  and trivial upper bound otherwise: kills **16** more, leaves **657
  signatures / 15,680 $\rho$-cases**; all surviving cases have $p_4=0$ and
  all $p_4\ge1$ cases (including 52 signatures with $p_{\max}\ge1$) are
  killed by the same $D_3$ inequality.
* Saved files: `data/k10_signatures_all.txt`, `data/k10_forced.txt`,
  `data/k10_survD3.txt`, `data/k10_cases_full.txt`,
  `data/k10_allowed_full.txt` (every allowed row has $U=55-\alpha_2$).
* Feasible partial search: `scripts/run_k10_partial.py` selects all
  single-case surviving signatures with $\alpha_2\in\{2,3,6,7,8,9,13\}$
  (11 signatures / 11 cases), runs `search_k9_fast` in K=10 mode
  (`outputs/k10_partial_search.txt`, SHA-256
  `5841252446ca6f38c2c549b4f1a191f26c5f98f8494c3e9283fdc233ca0e184b`):
  **nodes=98,740, leaves=0, found=0**. These 11 signatures have no $W<0$
  realization in the search model (p4≥1 already killed analytically).
* **Still open at K=10: 648 signatures / 15,669 cases** (plus all K≥11).
  This is a partial reduction and partial search only, not a K=10 exclusion.

---

## 5. Files, SHA-256, reproduction

Single commands from the repository root:

```bash
bash research/topheavy-beyond-6/d5/run_all.sh --verify    # ~50 s under load; verifies everything saved
bash research/topheavy-beyond-6/d5/run_all.sh --rebuild   # recompiles all binaries then verifies
bash research/topheavy-beyond-6/d5/run_all.sh --full      # rebuilds, verifies, reruns all 4163 K=9 searches (~25 min wall) and requires byte-identical canonical output
```

Key SHA-256 (full list in `SHA256SUMS`):
| file | SHA-256 |
|---|---|
| `sols_k9.txt` (prior, read-only) | `27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631` |
| `scripts/search_k9_fast.cpp` | `520f71b0c3b9ad64659335cad4e469f0a37356b614280db22314a5ad99977b1c` |
| `outputs/search_k9_fast` | `cb820d5091fcc25a8f7d05a1af7bac44167bec9e9583d21350a61126f2f64421` |
| `outputs/search_canonical.txt` | `acd0a0039958ba47ec24f5e5978ff2f63569f769302dbf045f7637ec9fd0e608` |
| `data/k9_cases_full.txt` | `def24253384001630fe04563cdd564627c4b1dfbe53e3742339a53133829802d` |
| `data/k9_allowed_full.txt` | `63400dc494b0f50410534c3134fd77aa57e599979d25164f89ac452fca6409b8` |
| `outputs/k10_partial_search.txt` | `5841252446ca6f38c2c549b4f1a191f26c5f98f8494c3e9283fdc233ca0e184b` |
| `data/k10_cases_full.txt` | `88027c0f2045ca82abf02439b1be23cf95fdb280563df35d650572e1df5efc41` |
| `data/k10_allowed_full.txt` | `5d145dc364a5481d68adf71cbdc86c04cf869da9333fea910c1591ebeb3212e0` |

Verifier outputs saved in `logs/verify_k9_final.out`,
`logs/crosscheck_k9.out`, `logs/verify_k10_partial.out`,
`logs/run_all_verify.out`.

---

## 6. Proved / checked exactly / refuted / still open

**Proved / exact-certified.**
* Every forced-both K=9 concentrated depth-4 signature (403/403) admits no
  realization with $W<0$: 73 bound A + 31 sharp $D_3$ analytic, 299
  signatures / 4,163 cases exact search with 278,648,214 nodes and
  `leaves=0 found=0`; all $p_4\ge1$ cases eliminated by the $D_3$ bound.
* K=10 partial exact reduction: 13,144,005 solutions / 2,043 signatures,
  775 forced-both, 102 bound A kills, 16 sharp $D_3$ kills, leaving 657
  signatures / 15,680 cases; 11 feasible single-case signatures searched
  exactly (98,740 nodes, found=0).
* Soundness proofs of the new pruning lemmas (conductor condition,
  Bad$_U$ propagation, low-pair budget completion bound $g$).

**Checked exactly.**
* `sols_k9.txt` SHA and all 2,655,082 lines against exact constraints;
  941 signature summaries match `enum_k9.txt`; 941 signature distinct
  tuples match `k9_uvw.pkl`; 403/73/330/31/299/4163 counts reproduced;
  allowed and cases files recomputed byte-identically.
* All 4,163 search results checked key-by-key and count-by-count; canonical
  SHA verified; deterministic rerun available via `run_all.sh --full`.
* K=10 enumeration re-validated and data files reproduced byte-identically;
  D3 table SHA-256s equal accepted package manifest.
* 13 positive control actual semigroups ($K=4,5,6$) found by both fast and
  inherited searches with matching found counts; 70 deterministic K=9 cases
  cross-checked against independently compiled inherited `search_k.cpp`;
  incremental $V,W$/target invariant debug checks passed.

**Refuted / corrected.** None. (Clarifies prior open item: the 9
$p_{\max}=1$ K=9 forced-both signatures have all $p_4\ge1$ $\rho$-cases
analytically killed by $D_3$, so only $p_4=0$ needed search.)

**Still open.**
* K=9 nonforced 538 signatures (not searched; no claim on $K=9$ all-m Wilf
  or non-forced realizations).
* K=10 remaining 648 signatures / 15,669 cases; K≥11.
* Higher K concentrated depth-4 / general minimal-depth frontiers etc.,
  unchanged from prior reports.
