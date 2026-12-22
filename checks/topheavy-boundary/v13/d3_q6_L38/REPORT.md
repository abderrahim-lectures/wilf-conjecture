# Exclusion of the minimal-depth top-heavy cells $(q,|L|)=(6,38)$ and $(6,39)$

**Member.** `m2` of swarm `smxyij5i2`, board direction `d7` (campaign direction **D3**).
**Date.** 2026-12-22.
**Arithmetic.** Every assertion and verifier below uses exact Python
integers/`fractions.Fraction` or exact C++ `int64` integer arithmetic.  No
floating point appears in any certificate assertion; floating point (HiGHS via
SciPy) is used only inside the certificate generator to *propose* rational
duals, each of which is re-checked exactly before being saved.

## 1. Result

Let $S$ be a minimal-depth counterexample to Wilf's conjecture.  Then neither
$(q(S),|L(S)|)=(6,38)$ nor $(q(S),|L(S)|)=(6,39)$ can occur.  Combined with the
previously accepted exclusions for $q=6$ and $|L|\le 37$
(`results/topheavy-beyond-5.md` §0, §5 and its predecessors), every
minimal-depth counterexample with $q=6$ satisfies

$$\boxed{|L|\ge 40}.$$

Within the top-heavy minimal-depth framework, this advances the $q=6$ frontier
from $|L|\ge 38$ to $|L|\ge 40$.

### Exact reduction counts

| $(q,L)$ | full rows (SHA-256) | keys | LP Farkas certs | LP surv. keys / rows | sharp certs / feas. rows | width certs / search rows | search nodes | leaves / valid / found |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(6,38)$ | 5,526,153 `362bc539…` | 122,939 | 118,917 | 4,022 / 58,425 | 26,162 / 32,263 | 4,901 / 27,362 | 73,255,878 | 0 / 0 / 0 |
| $(6,39)$ | 7,666,385 `068a938c…` | 159,900 | 154,838 | 5,062 / 78,037 | 34,604 / 43,433 | 6,471 / 36,962 | 133,483,454 | 0 / 0 / 0 |
| **total** | **13,192,538** | **282,839** | **273,755** | **9,084 / 136,462** | **60,766 / 75,696** | **11,372 / 64,324** | **206,739,332** | **0 / 0 / 0** |

All certificate generators reported `fails=0`, and every saved certificate was
re-verified exactly:

* LP Farkas certificates: 118,917 (`(6,38)`) + 154,838 (`(6,39)`) = 273,755,
  `bad=0` via `scripts/verify_farkas.py`.
* Sharpened-window and width Farkas certificates: 26,162 + 4,901 + 34,604 +
  6,471 = 72,138, `bad=0` via `scripts/verify_sharp_ours.py` (which independently
  re-derives type windows, capacities, degree/Macaulay rows and width rows from
  definitions in exact `Fraction` arithmetic).
* The two `width_fail` files are empty; every row of every layer is partitioned
  by key (audited exactly, see §4).

## 2. Proof structure (accepted reduction chain, extended exactly)

The reduction is the accepted one of `results/topheavy-beyond-3.md` §2.1–2.2,
`results/topheavy-beyond-4.md` and `results/topheavy-beyond-5.md` §5, applied to
the two new cells:

1. Every minimal-depth counterexample is top-heavy and has a signature
   $(q,\alpha,p,\alpha_q,m,\rho)$ satisfying the proved necessary conditions
   (N1)–(N5) of `results/topheavy-exclusion.md` §2.4, the exact $p_q$ interval
   criterion (Theorem 3.1 of `results/near-miss-topheavy.md`), the depth bounds
   $W_0(S)\ge\Phi_q(n)$, $W_0(T)\ge\Phi_{q-1}(n(T))$, and the sharpened offset
   window of `results/topheavy-beyond.md` Proposition 3.1.
2. For $(q,L)=(6,38)$ and $(6,39)$, all such signatures were enumerated
   exhaustively (`scripts/enum_signatures_fast.cpp`, exact C++ reimplementation
   of the accepted `enum_signatures.py`; see §3 for the byte-identical positive
   controls).
3. Each distinct LP key $(\alpha,p,\alpha_q)$ either received an exact rational
   Farkas certificate for the level-profile Hilbert/Macaulay LP (Theorem 2.1 of
   `results/topheavy-beyond-3.md`), or survived.  The surviving keys were filtered
   to rows whose $m,\rho$ satisfy the exact interval criterion.
4. Each surviving row either received an exact rational Farkas certificate for
   the sharpened-window LP and then (for remaining rows) for the width-bounded LP,
   or remained width-feasible.
5. Every width-feasible row was run through the exact level-freezing search
   `search_v7.cpp`.  At every leaf the conductor condition
   $d_{r^*}>c-1$ and the exact top-primitive count $p_q$ were checked; all
   searches returned `leaves=0 valid=0 found=0`.
   Therefore no numerical semigroup has any signature in either cell, and no
   minimal-depth counterexample has $(q,|L|)=(6,38)$ or $(6,39)$.

The LP/certificate soundness proofs are the accepted ones in
`results/topheavy-beyond-3.md` Theorem 2.1 and `results/topheavy-beyond-5.md`
§5; `search_v7.cpp` is used with the identical accepted source hash
(`6face1e5…`, see §3) and its two exact prunings were cross-checked against the
unpruned search on positive controls (§3).

## 3. Inherited code audit and positive controls

All inherited scripts were copied byte-identically and hashed in
`logs/INHERITED_SOURCE_SHA256.txt`:

* `enum_signatures.py` `96780bd4…` (accepted m1 generator, smxxp4gfx/m1);
* `shard_by_key.py` `35cb4ce0…`;
* `gen_farkas.py` `39811fd9…`;
* `verify_farkas.py` `77a546c9…`;
* `indep_search.cpp` `fc2ec80b…` (unpruned reference, smxxp4gfx/m1);
* `search_v7.cpp` `6face1e5…` (matches `.ultramath/smxy17cya/m1/logs/MANIFEST_core.sha256`);
* `sharp_filter_ours.py` `d8777ea4…`;
* `width_lp_ours.py` `3e544fea…`;
* `verify_sharp_ours.py` `e6b23507…` (matches MANIFEST_core);
* m3 sharp LP core (read-only import): `analytic_core.py` `4eece774…`,
  `sharp_lp.py` `733432b8…`, `verify_sharp.py` `37a830c8…`, matching
  `.ultramath/smxxgjycj/m3/SHA256SUMS`.

The unsafe prior `indep_search4.cpp` is **not** used anywhere.

### Positive controls (all exact)

* **Enumerator.** `scripts/enum_signatures_fast.cpp` was compiled fresh and
  reproduces the accepted m1 full lists byte-identically:
  $(6,36)$: 2,749,240 rows, SHA-256 `56fe6551…`;
  $(6,37)$: 3,929,548 rows, SHA-256 `58dd4962…`.
  It also regenerates the two new stored lists exactly:
  $(6,38)$: 5,526,153 rows, SHA `362bc539…`;
  $(6,39)$: 7,666,385 rows, SHA `068a938c…`.
  Every new row is independently checked by `scripts/verify_rows_q6.cpp`
  against the identities, (N1)–(N5), the exact $p_q$ interval criterion, and the
  depth bounds: `bad=0` for all 5,526,153 and 7,666,385 rows.
* **Search prunings.** `build/search_v7` vs unpruned `build/unpruned_search`
  (both compiled from the saved sources in `run_all.sh`, one thread) agree
  exactly on DONE `leaves/valid/found` and on every reported row:
  - 1,109 small $q=5$ controls: `leaves=11774 valid=3771 found=0`;
  - 2,000 random $q=5$ controls: `leaves=69648 valid=17493 found=0`;
  - 2,000 random $q=6$ controls: `leaves=104653 valid=19610 found=0`.
  `scripts/check_positive_strict.py` compares the DONE totals strictly (stronger
  than the inherited row-only checker).

## 4. Exact verifier command and saved logs

Single verification/reproduction command from the repository root:

```bash
bash research/topheavy-beyond-6/d3_q6_L38/run_all.sh
```

It recompiles all C++ tools from saved sources, regenerates/checks all four
enumeration hashes, row-checks both new lists, exactly re-verifies all 345,893
LP/sharp/width certificates, reruns all positive controls, reruns both exact
searches over all 64,324 width-feasible rows, reruns both full partition/hash
audits, and checks `SHA256SUMS`.  Expected final line:

```
D3_Q6_L38_L39_ALL_CHECKS_PASSED
```

The full verification run saved in `RUN_ALL.out` completed with
`D3_Q6_L38_L39_ALL_CHECKS_PASSED` (`RUN_ALL_WALL=933.13`, about 15.5 minutes on
the shared VM).

Individual verifier logs saved in `logs/` and `cells/q6_L*/`:
`logs/verify_farkas_final.out`, `logs/verify_farkas_final_q6_L39.out`,
`logs/verify_sharp_q6_L38.out`, `logs/verify_width_q6_L38.out`,
`logs/verify_sharp_q6_L39.out`, `logs/verify_width_q6_L39.out`,
`logs/positive_controls_all.out`, `logs/verify_rows_q6_L38.out`,
`logs/verify_rows_q6_L39.out`, `logs/audit_q6_L38.out`,
`logs/audit_q6_L39.out`, `logs/pos_q6_strict_check.out`.

Core SHA-256 values (full lists and certificates):

| artifact | $(6,38)$ | $(6,39)$ |
|---|---|---|
| `sigs_q6_L*.txt` | `362bc539f2502b647157f4b873bb595195dab1092caea297dc87ae74bbfd7740` | `068a938c065ebdb4994e5308b8ee39e4f7d08e95f652623e92d5d5959e9825e4` |
| `sigs_q6_L*_lp_surv.txt` | `74fad46d5af67c3cd3e0027e5d0e997821f70a085c457d1e823dcef16a93d6a8` | `4a37662dce95c43903ea6612611f268dd5caf957b6ed685649ee7a801fee118e` |
| `farkas_q6_L*.jsonl.gz` | `ef60c3e3ecf5940d53cb3425b3edfc67ba9c4a6a3e6f745d61c480638dc371bf` | `0d3c72702fbaa7b7de8065b543bd8853edce4a6951cdcbdbbd38855d3c6b7269` |
| `survkeys_q6_L*.jsonl` | `9a0eddc6a0e688c18ee624a004d0da0e20ee03b8e5a9e6ea9cfc4edc1e4c26ff` | `e9393eb52e131ac1ab37862118285dbf1d08f2d93a38c45402017666630a3e29` |
| `sharp_feasible_q6_L*.txt` | `583c42e4920d633fe61472eaf5ed9d24ed3ab7364672e94008734d6153331c50` | `5acf4a6272a17bf76b14d30efea251229ac38e8566b60580d2de2a1c9840d192` |
| `sharp_farkas_q6_L*.jsonl.gz` | `e99abeec53fed112e5ac70063e4c17a3fcfffa3307aeabb16d58d428fc216223` | `5c206525d7804ac9821d3817301a262c8baaa48e8fbe1d0272c36da0d41f3d02` |
| `width_feasible_q6_L*.txt` | `457571e2b26ebb820531c5c5941e96f74b37f217bb5717ff05bf0bbc4e10d8ae` | `e927bf1f0a0811d20e6e74c9cd19618a6e4403c656a3a4cb5fad74e4ab0712d3` |
| `width_farkas_q6_L*.jsonl.gz` | `f2634b2446cf67206c3e5334c5215cdb4aed1b3eb35b37c1248f85939db6c06f` | `95d83a62d7b173269dd9ce0f5534be464eadb946e808e66f9e3e1eb21e18ef10` |
| `search_v7_all.out` | `911eb62856942df943e821d597c491d07758a2318e4f652e06714866d3cc97e6` | `11c3414b398f0250eaaddbb7af5db528d02fb53c17345029153ed67a47d91eaa` |
| `search_v7_canonical.txt` | `bc58178df1a9dd7ead3df1abe0e1a0aedaa2927b14df8f10320cc3d7e3c6cfd0` | `7ceac2031f08f22a9959689dc5a514c1430e28469b09c8f2bdc7ddf535dadd28` |

Full per-shard hashes are in `cells/q6_L38/shard_sha256.txt` and
`cells/q6_L39/shard_sha256.txt`; all files are covered by `SHA256SUMS`.

### Provenance note on the $(6,38)$ Farkas generation

The first two $(6,38)$ shard generators were interrupted by the 30-minute
single-command tool limit after about 22,500/30,735 keys each.  All complete
certificates already emitted were recovered from the truncated gzip streams
(21,287 and 21,207 records), independently verified exact (`bad=0`), and the
remaining keys of those shards were processed with the original generator on
key-filtered shard files (8,463 and 8,515 certificates; `fails=0`).  The saved
merged certificate file contains 118,917 unique exact certificates and the
survivor key set contains the other 4,022 keys; the key partition is audited
exactly in §4.  The $(6,39)$ shards were generated in one pass each
(`fails=0`).

## 5. Proved / checked / refuted / still open

* **Proved (modulo the saved exact reduction chain and exact verifiers):** no
  minimal-depth counterexample to Wilf's conjecture has
  $(q,|L|)\in\{(6,38),(6,39)\}$; hence every minimal-depth counterexample with
  $q=6$ has $|L|\ge 40$.  Equivalently, every $q=6$ numerical semigroup with
  $|L|\le 39$ either satisfies $W\ge0$ or its conductor truncation $T$ is
  already a counterexample.
* **Checked exactly:** 13,192,538 rows, 273,755 LP Farkas certificates, 72,138
  sharp/width certificates, 64,324 width-feasible search rows, 206,739,332
  search nodes, every key partition, every SHA-256, and all positive controls.
* **Refuted:** nothing new in this package; the unsound `indep_search4.cpp` is
  not used.
* **Still open:** $(q,|L|)=(6,L)$ for $L\ge40$; the general top-heavy/completion
  inequality; Wilf's conjecture.  A full independent rerun of the original
  Python `enum_signatures.py` on $L=38,39$ is not part of the single command
  (the C++ reimplementation matches it byte-identically on $L=36,37$ and every
  new row was independently checked against (N1)–(N5), the $p_q$ criterion and
  depth bounds).
