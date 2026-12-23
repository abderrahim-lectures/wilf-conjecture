# m3 package (swarm smxz9scs6, direction d8)

Independent exact ground-truth re-enumeration of the q=9, p_q=1, Delta=43
pre-SAT census (swarm smxz9scs6 member m3).

## Contents

* `REPORT.md` — full report: what was independently recomputed, exact
  counts, certificate hashes, calibration on Delta=41,42, reproduction,
  limitations.
* `verify_delta43_groundtruth.py` — from-definitions independent verifier
  for Delta=43 (partitions, hits/maxflow, geometry caps, all 22,192 bounds
  groups, B/K/A/R classification, exact comparison with m2 saved files;
  emits `out/delta43_groundtruth_cert.jsonl.gz` and
  `out/delta43_verification_summary.json`).
* `verify_certificate.py` — fast replay checker of the emitted certificate
  against the census counts and saved summary/pkl.
* `calibrate_delta41_42.py` — runs the same independent code on Delta=41,42
  and verifies all 13,572 + 17,779 saved per-hit records (bounds + status).
* `check_partition_count.py` — exact DP triangulation of 14,008 candidates
  (14,012 partitions of 43 into parts <=8 minus 4 top-heavy-inadmissible).
* `out/` — certificate, verification summaries, SHA256SUMS.
* `logs/` — saved run outputs (`verify_delta43_groundtruth.out`,
  `verify_certificate.out`, `calibrate_delta41_42.out`,
  `partition_count.out`).

Reproduction from repository root:

```sh
python3 .ultramath/smxz9scs6/m3/verify_delta43_groundtruth.py
python3 .ultramath/smxz9scs6/m3/verify_certificate.py
python3 .ultramath/smxz9scs6/m3/calibrate_delta41_42.py
python3 .ultramath/smxz9scs6/m3/check_partition_count.py
(cd .ultramath/smxz9scs6/m3/out && sha256sum -c SHA256SUMS)
```
