# Coordinator notes — swarm smxyij5i2 (Top-heavy beyond VI)

Swarm: `smxyij5i2`, 8 members, model deepseek/deepseek-v4.1-flash,
200 member steps, 480 min. All coordinator checks re-ran the member's exact
verifier command from the repository root and read the cited report/code.

## Accepted submissions and coordinator checks

### D1 / m1 — cell (q,|L|)=(4,30) excluded
- Package: `research/topheavy-beyond-6/d1_q4_L30/`.
- Coordinator ran `bash run_all.sh --saved-only` (21.5 s) and full
  `bash run_all.sh` (193.7 s, exit 0): `D1_Q4_L30_VERIFY_PASSED`,
  `MANIFEST_OK files=39`.
- 704,049 rows reproduced byte-identically by both enumerators
  (SHA db57af5c...); 13,734 LP + 1,038 sharp + 529 width exact Fraction
  certificates bad=0; exact partitions 13,945 keys / 1,908 rows / 870 / 341;
  all 341 final rows p_q=0, W in [-16,-1]; search 341 rows,
  9,768,260 nodes, leaves=valid=found=0, canonical SHA 8780a95e...
- Audited future-multiset coverage pruning proof/implementation; positive
  controls row-equal mode0/mode1 on 6,948 exhaustive m=5..10 q=4 signatures
  (valid=69,649) and 500 random m=11..40 (valid=7,981); spot-checked rows
  0,1 directly. Inherited files match accepted m2 originals.
- Consequence: q=4 minimal-depth counterexample |L|>=31.

### D2 / m3 — cell (q,|L|)=(5,36) excluded
- Package: `research/topheavy-beyond-6/d2_q5_L36/`.
- Coordinator ran `bash run_all.sh` (exit 0): `D2_Q5_L36_VERIFY_PASSED`,
  `D2_Q5_L36_ALL_CHECKS_PASSED`, 112-entry SHA256SUMS OK.
- 7,165,900 rows SHA d7f143e7...; C++ enumerator matches accepted L=35
  production file byte-identically and Python reference on L=25;
  103,861 LP + 11,766 sharp + 4,172 width certificates bad=0; partitions
  106,178 keys / 33,937 rows / 22,171 / 17,999; 17,999 rows searched,
  974,960,608 nodes, leaves=valid=found=0, canonical SHA 51709989...;
  positive controls 1,109+2,000+2,000 rows row-equal; saved deep 50-row
  L=36 unpruned control nodes=141,413,234 zero result vs v7 zero.
- Consequence: q=5 minimal-depth counterexample |L|>=37.

### D3 / m2 — cells (q,|L|)=(6,38) and (6,39) excluded
- Package: `research/topheavy-beyond-6/d3_q6_L38/`.
- Coordinator ran `bash run_all.sh` to completion (exit 0):
  `D3_Q6_L38_L39_ALL_CHECKS_PASSED`; full output `.scratch/d3_verify.out`
  (wall ~21 min under shared load). SHA256SUMS verified.
- Enumerator reproduces L=36 (2,749,240 rows), L=37 (3,929,548), L=38
  (5,526,153, SHA 362bc539...), L=39 (7,666,385, SHA 068a938c...);
  verify_rows_q6 bad=0 on all 13,192,538 new rows; 118,917+154,838 LP and
  26,162+4,901+34,604+6,471 sharp/width certificates bad=0; partitions exact
  (122,939 keys -> 118,917+4,022; 58,425 -> 32,263 -> 27,362; 159,900 keys ->
  154,838+5,062; 78,037 -> 43,433 -> 36,962); both searches rerun from source
  reproducing exactly 73,255,878 and 133,483,454 nodes, leaves=valid=found=0,
  canonical SHAs bc58178d... / 7ceac203...; strict positive controls pass.
  The (6,38) salvaged-gzip provenance is covered by exact certificate
  re-verification and exact key partition audit.
- Consequence: q=6 minimal-depth counterexample |L|>=40.

### D4 / m4 — cell (q,|L|)=(7,40) excluded
- Package: `research/topheavy-beyond-6/D4/`.
- Coordinator ran `bash run_all.sh` (exit 0, 146 s):
  `VERIFY_ALL_PASSED rows=4646097 nodes=1826743748 shards=93 leaves=0 valid=0 found=0`,
  `ALL D4 (q=7,|L|=40) CHECKS PASSED`, 127-entry manifest OK.
- Two independent enumerators (enum_m7 and indep_enum_fast) reproduce the
  4,646,097 rows byte-identically (SHA 2362bd02...); verify_rows passes all
  rows; 93 shard logs aggregate to 1,826,743,748 nodes zero leaves/valid/found;
  shards s000, s011 rerun exactly; 3,521 distinct q=7 control rows agree
  pruned/unpruned (3,312,943 valid leaves); listed stats m in [29,67],
  e in [5,10], p_q<=5 confirm coverage table overflow bound.
- Audited coverageRepBound and lev2_forced_ok proofs (same search_v7 as
  D8-audited m1 source; only driver loop patched to OpenMP + suppressed ROW).
- Consequence: q=7 minimal-depth counterexample |L|>=41.

### D5 / m5 — K=9 forced-both exclusion and K=10 partial
- Package: `research/topheavy-beyond-6/d5/`.
- Coordinator ran `bash run_all.sh --rebuild` (exit 0):
  `VERIFY K9 FINAL PASSED`, `CROSSCHECK K9 PASSED`,
  `VERIFY K10 PARTIAL PASSED`, `ALL D5 CHECKS PASSED (--rebuild)`.
  Rebuilt binaries match manifest SHAs.
- K=9: 2,655,082 aux solutions / 941 signatures / 403 forced-both; bound A
  kills 73; sharp D3 kills 31; 299 signatures / 4,163 p4=0 rho-cases searched,
  278,648,214 nodes leaves=0 found=0, canonical SHA acd0a003..., max case
  (9,37,160,rho=2) 1,280,854 nodes; 13 actual semigroup positive controls and
  70-case inherited search cross-check pass; fresh single-case runs reproduce
  5 sampled cases including the max.
- Audited new prunings in search_k9_fast.cpp: forced-both defect-0 pair /
  Bad_U propagation, low-pair min/max dominance, conductor
  tau-1 notin D1 U D2 U D3, exact V/W incremental bounds, low-pair-budget
  completion lower bound g, max_last_value threshold bound, allowed
  rectangle. All sound; D8 independently reproduced K=9 full data lists.
- K=10 partial: 13,144,005 aux solutions / 2,043 signatures; 775 forced;
  bound A kills 102; sharp D3 kills 16; 657 signatures / 15,680 p4=0 cases;
  11-case slice searched 98,740 nodes found=0; 648 signatures / 15,669 cases
  open. Not a K=10 exclusion.
- Consequence: all 403 forced-both K=9 signatures admit no W<0 realization.

### D7 / m6 — constant under actual W<0
- Package: `research/topheavy-beyond-6/d7_constant_wneg/`.
- Coordinator ran `bash run.sh` (exit 0): all scanner outputs byte-identical,
  `ALL D7 EXACT CHECKS PASSED`, SHA256SUMS OK.
- Proved (D7.1)-(D7.6): exact alpha_q identity; under W<0, n>=q gives
  alpha_q>((q-1)/q)n(n-1), m>n+((q-1)/q)n(n-1); p_q>=m-q(tau-1)-1 and
  m(L-q)<L(q tau-q+1-n); high-support q=4 exclusion W>=0 when every
  d in Delta has 2d>=tau and n>=8. D7.7 extends via accepted Theorem C /
  Corollary cor:allk (k<=3 from k<=12 enumeration); coordinator additionally
  checked all valid A<=2 (n=2,3) cases m<=80: min(W0-rho+C(n,3))=0, 0 bad
  (1,517,964 cases). True-W scans: box 52,196, a1 2,378,554, high 125,009,
  random 20,627, all wneg=0; prior m6 totals reproduced.
- Still open: existence of actual W<0 and exact optimal constant.

### D8 / m7 — independent soundness audit
- Package: `research/topheavy-beyond-6/d8_audit/`.
- Coordinator ran `bash run_all.sh` to completion (exit 0):
  `D8_ALL_AUDITS_PASSED`. Independent Fraction LP verifier re-checks
  48,827 m2 certs + 15,301 L=30 certs bad=0; independent re-enumeration of
  704,049 rows symdiff 0; D1/D4 packages fresh reruns match; K=9 reduction
  and six D5 data files byte-reproduced; exact D3 tables brute-forced;
  m8/m1 pruning differential controls mode0/1/2 and baseline 20,279,518
  match; source/binary inventory and 11 fresh compiles match.
- Recorded corrected proof scope for Lemma 2.3(4): per-primitive countTop
  decrease bound false on dead partial states (witness q=4,m=5,rho=3), but
  the pruning is sound along any branch extending to a valid leaf via the
  injective residue map c->d with final level <=q-l+1. Also packaging notes:
  m1 MANIFEST_final stale for run_all.sh only; gen_rows vs gen_rows_stream
  output ordering differs (same row multiset).
- Coordinator rerun overwrote timing-bearing logs/audit_*.out; their six
  SHA256SUMS entries were refreshed (mathematical contents identical;
  PASSED lines unchanged).

## Reproduction commands (single command per package)
- D1: `bash research/topheavy-beyond-6/d1_q4_L30/run_all.sh` (or `--saved-only`)
- D2: `bash research/topheavy-beyond-6/d2_q5_L36/run_all.sh`
- D3: `bash research/topheavy-beyond-6/d3_q6_L38/run_all.sh` (~15-20 min)
- D4: `bash research/topheavy-beyond-6/D4/run_all.sh` (~2.5 min)
- D5: `bash research/topheavy-beyond-6/d5/run_all.sh --verify` (or `--rebuild`)
- D7: `bash research/topheavy-beyond-6/d7_constant_wneg/run.sh`
- D8: `bash research/topheavy-beyond-6/d8_audit/run_all.sh` (~6 min)

### D6 / m8 — direct Kunz m=34,35 complete and m=36 partial (q=7,8,9)
- Package: `research/topheavy-beyond-6/D6/`.
- Coordinator ran `bash research/topheavy-beyond-6/D6/run_all.sh` to completion
  (exit 0): recompiled binaries match the recorded and accepted m8 SHA-256;
  `verify.py --deep` prints `VERIFY_D6_ALL_PASSED`; top-level 125-entry
  `SHA256SUMS` verifies (`D6_MANIFEST_OK`, 17.9 s).
- m=34 q=7..10: 68,318,889 rows / 8,935,121,174 nodes.
  m=35 q=7..10: 98,455,742 rows / 14,388,315,705 nodes.
  m=36 partial q=7,8,9: 41,133,442 rows / 8,143,131,519 nodes.
  Grand total 207,908,073 rows / 31,466,568,398 nodes, 423 deterministic
  500,000-row shards, all `leaves=valid=found=0`.
- All 207,908,073 rows pass the third exact row verifier `verify_rows`;
  row-list SHA-256s and line counts verified; shard log SHA manifests and
  deep shard-input hashes verified; enumerator multiset equality on four cells
  and prior (7,33) SHA 899b56ce... reproduced; positive controls (695
  inherited + 3,490 genuine m<=6 + 100 genuine q=7..10) agree mode0/mode1/
  Blev-disabled per row. Coordinator audited cumulative level-count
  monotonicity, nested Hall inequality, and the valid-completion scope of the
  top-count decrease bound.
- Consequence: direct Kunz box complete q=7..10, m<=35; additionally
  (7,36),(8,36),(9,36) excluded; (10,36) and m>=37 at q=7,8,9 open.

## Coordinator verification logs
Copied under `results/verification/topheavy-beyond-6-*.out` (D1 saved-only and
full, D2, D3, D4, D5, D6, D7, D8, and axiom check/build).
