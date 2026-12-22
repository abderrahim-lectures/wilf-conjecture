# Direction D2 (board direction id `d5`) — exact exclusion of the frontier cell $(q,|L|)=(5,36)$

**Swarm / member.** `smxyij5i2`, member `m3` (board direction `d5`, suggested split label **D2**).
**Date.** 2026-12-22.
**Package.** `research/topheavy-beyond-6/d2_q5_L36/`.
**Arithmetic.** Every assertion in every certificate and verifier below uses
exact Python integers / `fractions.Fraction`, C++ `long long` integers, or
exact integer formulas. Floating point (HiGHS via SciPy) is used only to
propose LP dual vectors; every proposed dual is re-checked in exact rational
arithmetic before being saved, and independently re-checked by separate
exact verifiers. No floating-point arithmetic occurs in any verifier
assertion.

---

## 0. Result

Let $S$ be a minimal-depth counterexample to Wilf's conjecture
($W(S)<0\le W(T)$ for the conductor truncation $T$; equivalently
$q(S)=q(T)+1$, $W(S)<0\le W(T)$ in the accepted reduction). Then

$$\boxed{q(S)=5\implies |L(S)|\ge 37.}$$

Equivalently, the frontier cell $(q,|L|)=(5,36)$ is **excluded**.
Combined with the previously accepted frontier $|L|\le35$ excluded at $q=5$
(`results/topheavy-beyond-5.md` §0,§3, from six accepted cells
$(5,32)\ldots(5,35),(6,36),(6,37)$ and their predecessors), the $q=5$
frontier advances from $|L|\ge36$ to $|L|\ge37$.

Exact certificate summary for $(q,|L|)=(5,36)$:

| quantity | exact value |
|---|---:|
| necessary-condition rows enumerated | **7,165,900** |
| SHA-256 of `cells/q5_L36/sigs_q5_L36.txt` | `d7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39` |
| distinct LP keys `(alpha, p, alpha_q)` | **106,178** |
| LP Farkas certificates (exact rational, verified `bad=0`) | **103,861** |
| LP-surviving keys / LP-surviving rows | **2,317** / **33,937** |
| SHA-256 of `sigs_q5_L36_lp_surv.txt` | `b84493148e397e21bedad7dfbcfcfbd9e93e4e8a0d50b5fccdc9b5547a0b823c` |
| sharpened-window Farkas certificates (`bad=0`) | **11,766** |
| sharp-feasible rows | **22,171** |
| SHA-256 of `sharp_feasible_q5_L36.txt` | `70a203595c4df71858bd3439ff941809ce6e582b7c511593196ae0d574b73a44` |
| width-LP Farkas certificates (`bad=0`) | **4,172** |
| width-feasible exact-search rows | **17,999** |
| SHA-256 of `width_feasible_q5_L36.txt` | `3c112d504e4daef96708a6d09508a33ba3954111b6224cf92597c4dd30ab4ec8` |
| exact level-freezing search nodes | **974,960,608** |
| search `leaves / valid / found` | **0 / 0 / 0** |
| SHA-256 of canonical per-row search output `search_v7_canonical.txt` | `51709989bc46db86e334493da9bf24189500c102969ad73b3c41e0ffd3df27ae` |
| SHA-256 of merged search log `search_v7_all.out` | `264740119edce8ef72df809130fe62b780deb42bf5d80e00f1f445afae5c8a8a` |

All 119,799 stored exact certificates
($103{,}861+11{,}766+4{,}172$) were re-verified in exact `Fraction`
arithmetic by independent verifiers (not importing generator code):
`bad=0` everywhere. All partitions are exact disjoint unions, checked by
`scripts/audit_q5_L36.py` (`Q5_L36_AUDIT_PASSED`).

---

## 1. Reduction chain and why the cell is excluded

We use the standard definitions and exact identities recorded in
`results/topheavy-beyond-5.md` §1 and `results/topheavy-exclusion.md`
(definitions of $m,c,q,\rho,I_j,P_j,p_j,X_j,\alpha_j,d_q,H,|L|,n,e,W_0,W$,
the identities $|L|=\sum_{i=0}^{q-1}(q-i)\alpha_i$,
$m=H+\alpha_q+p_q$, $e=n+p_q$,
$W=W_0+p_q(|L|-q)=e|L|-c$). For a minimal-depth counterexample the accepted
reduction gives top-heaviness $\alpha_q\ge1$ and the proved necessary
conditions (N1)–(N5), the exact $p_q$ criterion
(Theorem 3.1 of `results/near-miss-topheavy.md`), the all-profile depth
bounds $W_0(S)\ge\Phi_q(n)$ and $W_0(T)\ge\Phi_{q-1}(n(T))$, and
$\alpha_1\le m-1-\rho$; these are exactly the conditions enumerated by the
accepted reference enumerator `.ultramath/smxxp4gfx/m1/scripts/enum_signatures.py`.

The exclusion chain for $(q,|L|)=(5,36)$ is:

1. **Exact enumeration.** `scripts/enum_q5_fast.cpp` is an exact C++
   port of the accepted enumerator, in the same loop order. It produces
   7,165,900 rows
   `(L, alpha_1..alpha_4, p_2..p_4, n, D, delta, alpha_q, p_q, m, e, rho, 0, 0)`.
   The port was audited:
   * `enum_q5_fast 5 25` and the reference
     `enum_signatures.py 5 25` are **byte-identical** (`107,330` rows,
     SHA-256 `0c8644ef81348359e664f95a457877458d6c71713b515c58b5b303fbced79f7e`);
   * `enum_q5_fast 5 35` reproduces the accepted production file
     `.ultramath/smxy17cya/m1/cells/q5_L35/sigs_q5_L35.txt`
     **byte-identically** (`5,205,724` rows,
     SHA-256 `03fa5912704a248240c5a9aa29c6dcf253414f55affaf31d1e7accfbb3e63400`);
   * `verify_all.py` recomputes the full $L=36$ output from the C++ source
     (streamed into `sha256sum`) and checks its SHA-256.
   For complete independence we also record the full Python reference
   enumeration of $L=36$ under `logs/enum_py_L36.out` (see §4).

2. **Coarse Hilbert/Macaulay LP (exact Farkas certificates).**
   For each distinct key
   $(\alpha,p,\alpha_q)$ the accepted level-profile Hilbert/Macaulay
   relaxation is built from the definitions (types/multisets, capacities,
   degree caps, condensed Macaulay rows) and either found feasible or
   certified infeasible by an exact rational Farkas dual `(y,z)` satisfying
   $\sum_j y_j [\text{eq row }j] + \sum_r z_r[\text{row }r]\ge0$ on every
   variable and $y\cdot b_{\rm eq}+z\cdot u_{\rm row}<0$. The generator
   `.ultramath/smxxp4gfx/m1/scripts/gen_farkas.py` (copied verbatim;
   SHA-256 `39811fd9387b65149080f318d46c79e00f34fc5751d50fe6b0a2bd3b14d093ea`)
   uses HiGHS only to propose duals and calls `exact_check_cert` in exact
   `Fraction` arithmetic before writing. Independent verifier
   `scripts/verify_farkas.py` (copied verbatim; SHA-256
   `77a546c95ac1dfb92a633c8713966893fd3c1d59d657082ec8574a4771a07346`)
   re-derives the matrix from definitions and re-checks every certificate in
   exact `Fraction` arithmetic: **103,861 checked, `bad=0`**.
   Exact partition: the 106,178 distinct keys split into 103,861 certified
   keys and 2,317 feasible keys; filtering the 7,165,900 full rows by these
   2,317 keys gives exactly the 33,937 LP-survivor rows.

3. **Sharpened-window LP (exact Farkas certificates).**
   On all 33,937 LP-survivor rows the sharpened offset-window
   Hilbert/Macaulay relaxation is built (`analytic_core.py` +
   `sharp_lp.py`, copied verbatim from `.ultramath/smxxgjycj/m3/work/`,
   SHA-256s `4eece7741f7f962f3b1ecd46809c7c71ac3594aa8a48c6fceb1233f34524cbec`
   and `733432b8a8512bbe75fa5a3423016668f12fba219b71b180c3ac34c8f0b27a36`).
   Every infeasible row gets an exact rational dual, re-checked in exact
   `Fraction` arithmetic by the independent verifier `scripts/verify_sharp.py`
   (copied verbatim from the accepted `verify_sharp_ours.py`; it re-derives
   sharpened windows, type capacities, degree/Macaulay rows from
   definitions and does not import generator code):
   **11,766 certificates, `bad=0`**. Exact partition: 33,937 LP-survivor
   rows = 11,766 certified rows disjoint union 22,171 sharp-feasible rows.

4. **Width LP (exact Farkas certificates).**
   On all 22,171 sharp-feasible rows the per-level offset-interval upper
   bounds $x_{\tau,j}\le\#\{T\in[T_{\min},T_{\max}]\cap ((j-S)m-\rho,\dots)\}$
   are added (`width_lp.py`, copied from m1 with only its module path
   pointed at the frozen copies). Independent exact verifier
   `scripts/verify_sharp.py` re-checks all **4,172 certificates, `bad=0`**;
   exact partition: 22,171 sharp-feasible rows = 4,172 certified rows
   disjoint union 17,999 width-feasible search rows. No row failed
   certification (`width_fail_q5_L36.txt` is empty, SHA-256 `e3b0c442...`).

5. **Exact level-freezing search.** Every one of the 17,999 width-feasible
   rows is searched by `scripts/search_v7.cpp` (copied verbatim from the
   accepted m1 search; SHA-256
   `6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c`),
   compiled locally from source into `scripts/search_v7`. The search is the
   exact level-freezing DFS (Lemmas 2.1–2.3 of `results/topheavy-beyond.md`):
   choose level-1 primitives among residues $1,\dots,m-1-\rho$; at level
   $\ell$ require that the number of residues at current level $\ell$ equals
   $\alpha_\ell-p_\ell$; choose $p_\ell$ level-$\ell$ primitives among
   residues currently at level $>\ell$; at the leaf check
   $\operatorname{dist}(r^*)>c-1$ and
   $\#\{r:\operatorname{dist}(r)>\operatorname{tail}(r)\}=p_q$; compute
   $W=e|L|-c$ exactly and count `found` when $W<0$.
   The search uses three sound pruning rules, each audited:
   * the accepted `maxDecBound` top-count bound (Lemma 2.3(4) of
     `results/topheavy-beyond.md`; proved: a newly top-leaving residue is
     determined by a level-$\le q-l+1$ Apéry element or is the new primitive
     itself, giving $B_l=1+\sum_{j\le q-l+1}T_\alpha(j)$ decrease per
     level-$l$ primitive);
   * `coverageRepBound`: every final covered nonzero residue injects into a
     pair `(current residue s, future primitive multiset)` with
     lower-bound cost $\le\max v-d_s$; pruning when the count is
     $<m-1-p_q$ is exact (independent proof in
     `research/topheavy-beyond-6/d8_audit/REPORT.md` §5.2; our controls
     below);
   * `lev2_forced_ok`: a current level-3 residue can leave level 3 only by
     being chosen itself as a later level-2 primitive, so
     `cur3-(alpha_3-p_3) <= left` and `<= futureAvail` is exact.
   The 17,999 rows were split into 12 deterministic contiguous chunks,
   searched with two workers, and merged bit-for-bit in original row order.
   Exact totals over all chunks:
   **rows=17,999, nodes=974,960,608, leaves=0, valid=0, found=0**.
   In particular there is no $W<0$ realization of any width-feasible row;
   indeed no valid leaf at all. Therefore no minimal-depth counterexample
   with $(q,|L|)=(5,36)$ exists.

Combining with the accepted exclusion of all $(5,L)$ with $L\le35$
(`results/topheavy-beyond-5.md` §0,§3 and prior reports) proves
$|L|\ge37$ for every minimal-depth counterexample at $q=5$. $\square$

---

## 2. Exact verifier command and its output

Single reproduction/verifier command:

```bash
bash research/topheavy-beyond-6/d2_q5_L36/run_all.sh --deep
```

It runs `scripts/verify_all.py --deep` (exact verifier orchestration:
recomputes the enumeration from source and compares hashes, re-verifies all
119,799 stored Farkas/sharp/width certificates with independent Fraction
verifiers, re-runs the partition/count/SHA audit, and re-runs the unpruned
vs pruned positive controls including the deep 50-row L=36 sample),
regenerates `SHA256SUMS`, and checks the manifest. The saved output is
`logs/VERIFY.out`; its final lines are:

```
VERIFY enum L=36 recomputed sha256=d7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39
VERIFY enum L=35 reproduces accepted production file sha256=03fa5912704a248240c5a9aa29c6dcf253414f55affaf31d1e7accfbb3e63400
VERIFY enum L=25 C++ and Python reference byte-identical sha256=0c8644ef81348359e664f95a457877458d6c71713b515c58b5b303fbced79f7e
VERIFY LP Farkas certificates checked=103861 bad=0
VERIFY sharp certificates checked=11766 bad=0
VERIFY width certificates checked=4172 bad=0
AUDIT full rows=7165900 keys=106178 sha256=d7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39
AUDIT LP partition cert_keys=103861 surv_keys=2317 total=106178
AUDIT LP survivor rows=33937 sha256=b84493148e397e21bedad7dfbcfcfbd9e93e4e8a0d50b5fccdc9b5547a0b823c
AUDIT sharp partition certs=11766 feas=22171 sha256=70a203595c4df71858bd3439ff941809ce6e582b7c511593196ae0d574b73a44
AUDIT width partition certs=4172 feas=17999 sha256=3c112d504e4daef96708a6d09508a33ba3954111b6224cf92597c4dd30ab4ec8
AUDIT search rows=17999 nodes=974960608 leaves=0 valid=0 found=0 canonical_sha256=51709989bc46db86e334493da9bf24189500c102969ad73b3c41e0ffd3df27ae log_sha256=264740119edce8ef72df809130fe62b780deb42bf5d80e00f1f445afae5c8a8a
VERIFY audit_q5_L36 PASSED
VERIFY positive control positive_rows.txt: PASSED v7=(44775, 11774, 3771, 0)
VERIFY positive control positive_random.txt: PASSED v7=(6037327, 69648, 17493, 0)
VERIFY positive control positive_random_q6.txt: PASSED v7=(16953367, 104653, 19610, 0)
VERIFY deep L=36 sample control: PASSED leaves=valid=found=0 (50 rows)
D2_Q5_L36_VERIFY_PASSED
```

(Without `--deep` the same command takes about 3–4 min and checks all of the
above except the 50-row deep sample; the deep sample takes about 66 s more.
The saved `logs/VERIFY.out` is from the `--deep` run.)

---

## 3. Positive controls and inherited-code audit

* **Enumeration.** `enum_q5_fast 5 25` ≡ `enum_signatures.py 5 25` byte for
  byte (107,330 rows, SHA-256 `0c8644ef...`); `enum_q5_fast 5 35` reproduces
  the accepted 5,205,724-row production file byte for byte (SHA-256
  `03fa5912...`); `verify_all.py` streams a fresh `enum_q5_fast 5 36` into
  `sha256sum` and matches `d7f143e7...`.
* **Search pruning controls (search_v7 vs unpruned `indep_search.cpp`,
  fresh local compiles from copied sources).**

  | control set | rows | unpruned leaves/valid/found | search_v7 leaves/valid/found | v7 nodes |
  |---|---:|---:|---:|---:|
  | m1 `positive_rows.txt` (q=5, exhaustive small-m) | 1,109 | 11,774 / 3,771 / 0 | 11,774 / 3,771 / 0 | 44,775 |
  | m1 `positive_random.txt` (q=5) | 2,000 | 69,648 / 17,493 / 0 | 69,648 / 17,493 / 0 | 6,037,327 |
  | m1 `positive_random_q6.txt` (q=6) | 2,000 | 104,653 / 19,610 / 0 | 104,653 / 19,610 / 0 | 16,953,367 |

  Every reported row agrees exactly (`check_positive.py`:
  `CHECK_POSITIVE_PASSED` for all three sets). The first 20 rows of the
  accepted m1 $L=35$ search also reproduce identically
  (`logs/audit_l35_first20.out`). As an additional infeasible-row control,
  the first 50 actual rows of `width_feasible_q5_L36.txt` were run with the
  **unpruned** search (`nodes=141,413,234`, 65.8 s) and with `search_v7`
  (`nodes=40,642`, 0.05 s); both report
  `leaves=0 valid=0 found=0` (`logs/sample_l36_50_orig.out`,
  `logs/sample_l36_50_v7.out`). This confirms the pruned search does not
  accept a row the unpruned search rejects on actual L=36 input.
* **Inherited code.** All inherited source files were copied into
  `scripts/` (originals read-only); their original and copied SHA-256s are
  in `PROVENANCE.txt`. We compiled `search_v7` and `unpruned_search` locally
  from those sources; no prebuilt binary from a prior package was used.
  The only edits to copied copies were changing the `sys.path` of
  `sharp_filter_cell.py` and `width_lp.py` to point at our frozen copies of
  `analytic_core.py`/`sharp_lp.py`. All non-copied code
  (`enum_q5_fast.cpp`, `run_search_sharded.sh`, `merge_search.py`,
  `audit_q5_L36.py`, `verify_all.py`, `make_manifest.py`) is new here.
  The prior unsound `indep_search4.cpp` is not used.
* **Certificate generators vs verifiers.** `verify_farkas.py` and
  `verify_sharp.py` re-derive the LP matrices and windows from the
  definitions and re-check every saved rational dual in exact `Fraction`
  arithmetic; they do not import `gen_farkas.py`, `sharp_lp.py` or
  `analytic_core.py`. All 103,861 + 11,766 + 4,172 certificates pass
  `bad=0`.
* **Deep independence check (recorded).** The full L=36 row list was also
  recomputed by the original Python enumerator
  `enum_signatures.py 5 36`; `logs/enum_py_L36.out` records
  `q=5 L=36 rows=7165900 sha256=d7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39`,
  byte-identical to our C++ output.

---

## 4. File map and SHA-256 manifest

All package files are listed with exact SHA-256s in `SHA256SUMS` (112
entries; `sha256sum -c SHA256SUMS` passes). Key files:

* `scripts/enum_q5_fast.cpp` — new C++ exact enumerator; binary
  `scripts/enum_q5_fast`.
* `scripts/gen_farkas.py`, `scripts/verify_farkas.py`, `scripts/analytic_core.py`,
  `scripts/sharp_lp.py`, `scripts/sharp_filter_cell.py`, `scripts/width_lp.py`,
  `scripts/verify_sharp.py`, `scripts/search_v7.cpp`,
  `scripts/unpruned_search.cpp`, `scripts/check_positive.py`,
  `scripts/filter_surv.py`, `scripts/shard_by_key.py` — inherited/copied
  exact components (hashes/provenance in `PROVENANCE.txt`).
* `scripts/run_search_sharded.sh`, `scripts/merge_search.py`,
  `scripts/audit_q5_L36.py`, `scripts/verify_all.py`,
  `scripts/make_manifest.py` — new sharded driver, merger, exact audit,
  verifier and manifest tools.
* `cells/q5_L36/sigs_q5_L36.txt` — 7,165,900 rows.
* `cells/q5_L36/shard_q5_L36_{0,1}.txt` — deterministic key shards used for
  LP generation; `shard.log`, `shard_sha256.txt`.
* `cells/q5_L36/farkas_q5_L36_s{0,1}.jsonl.gz` and merged
  `farkas_q5_L36.jsonl.gz`; `survkeys_q5_L36_s{0,1}.jsonl` and merged
  `survkeys_q5_L36.jsonl`; `sigs_q5_L36_lp_surv.txt`.
* `cells/q5_L36/sharp_farkas_q5_L36.jsonl.gz`,
  `sharp_feasible_q5_L36.txt`,
  `width_farkas_q5_L36.jsonl.gz`,
  `width_feasible_q5_L36.txt`, `width_fail_q5_L36.txt`,
  `width_lp_summary.json`.
* `cells/q5_L36/search_chunks/chunk_XX.txt` and `chunk_XX.out`,
  `chunks_manifest.txt`, `search_chunk_stats.txt`;
  `search_v7_canonical.txt`; `search_v7_all.out`.
* `logs/` — enumeration, generator, verifier, audit, positive-control and
  sharded-search logs; `logs/VERIFY.out` is the full verifier output.
* `PROVENANCE.txt`, `SHA256SUMS`, `run_all.sh`.

The full pipeline from a clean state is deterministic in all text outputs
and was run in stages:
1. `enum_q5_fast 5 36 cells/q5_L36/sigs_q5_L36.txt`
2. `shard_by_key.py 5 2 ...`, then `gen_farkas.py` on both shards in
   parallel; merge gzip/JSONL; `filter_surv.py`
3. `sharp_filter_cell.py 5 cells/q5_L36/sigs_q5_L36_lp_surv.txt q5_L36`
   (then rename its two outputs to the canonical `sharp_*q5_L36` names)
4. `width_lp.py --cells 5:36 --dir cells/q5_L36`
5. `run_search_sharded.sh` (12 chunks, `WORKERS=2`), `merge_search.py`
6. `audit_q5_L36.py`, `run_all.sh --deep`.

---

## 5. Proved / checked exactly / refuted / still open

* **Proved (modulo the accepted necessary-condition reduction chain and the
  saved exact certificates):** no minimal-depth counterexample to Wilf's
  conjecture has $(q,|L|)=(5,36)$; hence every minimal-depth counterexample
  with $q=5$ satisfies $|L|\ge37$. Equivalently, the $q=5$ frontier cell
  $|L|=36$ is excluded.
* **Checked exactly:** 7,165,900 rows enumerated (with independent Python
  reference and accepted L=35 byte-identity controls); all 103,861 LP
  Farkas certificates, 11,766 sharpened-window certificates and 4,172 width
  certificates re-verified in exact rational arithmetic with `bad=0`; all
  row/key partitions and SHA-256s match the stated counts exactly; all
  17,999 width-feasible rows searched over 974,960,608 nodes with
  `leaves=valid=found=0`; all positive controls pass.
* **Refuted:** nothing new. No counterexample to Wilf's conjecture is
  produced; the prior unsound tool `indep_search4.cpp` is not used in any
  part of this package. The cell exclusion is a negative result.
* **Still open / not claimed:** the next $q=5$ frontier $|L|\ge37$, the
  $q=6$ frontier $|L|\ge38$, the $q\ge7$ frontiers, the K=9/K≥10
  concentrated ranges, direct Kunz cells $m\ge34$, the optimal constant
  under actual $W<0$, and Wilf's conjecture itself. This package makes no
  claim about any other cell.
