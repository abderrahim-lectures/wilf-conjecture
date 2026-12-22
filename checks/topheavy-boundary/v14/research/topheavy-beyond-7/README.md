# research/topheavy-beyond-7

Campaign package for `results/topheavy-beyond-7.md` (Top-heavy beyond VII).
Each swarm member writes its exact artifacts, verifier, certificates and
`REPORT.md` under a distinct subdirectory `research/topheavy-beyond-7/<direction>/`.
Prior packages are read-only: `research/topheavy-beyond-6/` (d1_q4_L30,
d2_q5_L36, d3_q6_L38, D4, d5, D6, d7_constant_wneg, d8_audit) and
`.ultramath/smxyij5i2/`. Copy any source you adapt; never edit them.
Do not edit `paper/`, `ledger/`, or `axiom-path/`; the coordinator updates
`results/topheavy-beyond-7.md` and the axiom path after acceptance.

## Shared-VM discipline

- The VM has 4 CPUs and is shared with other project sessions. Never stop or
  kill a process you did not start (other sessions' jobs appear in `ps`).
- Keep each heavy search to 1-2 threads (`OMP_NUM_THREADS=1` or 2), run it as a
  background job, and use deterministic resumable shards (a completed shard log
  is reused on restart). One heavy job per member at a time.
- Watch disk: `df -h .` (about 70 GB free at campaign start). Direct Kunz row
  lists and their shard splits are multi-GB; delete only your own temporary
  shard copies if you are sure they are not needed, or avoid duplicating the
  full list (e.g. split once and keep).
- Every assertion in every certificate/verifier uses exact Python integer /
  `fractions.Fraction`, C++ integer (`long long`, `__int128`), or exact
  SHA-256. Floating point only as a discovery oracle, never in an assertion.
- Every finite claim needs a saved exact verifier + certificate and a single
  reproduction command (`run_all.sh`), plus a `SHA256SUMS` manifest.
- A direction that hits a wall (refuted bound, failed construction, no-go,
  no new result) must record the wall precisely in its `REPORT.md` and on the
  board, then the member may pick up another unclaimed direction.
