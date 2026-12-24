# Top-heavy boundary v20 checkers

Exact checkers for the new results of Paper 15 v20: the concentrated
depth-four classifications at `K = 9` and `K = 11` are complete.

- **Theorem `thm:k9complete`**: all 941 concentrated depth-four `K = 9`
  signatures admit no `W < 0` realization. The 403 forced-both signatures
  and every case with `p_4 >= 1` were already excluded. The remaining 483
  non-forced signatures carry 13,434 reduced `p_4 = 0` cases. They are
  searched in 16 deterministic shards over 12,625,360,209 nodes with
  `leaves = 0` and `found = 0`.
- **Theorem `thm:k11complete`**: all 4,015 concentrated depth-four `K = 11`
  signatures admit no `W < 0` realization. The 1,172 forced-both signatures
  were excluded in v19 (46,687 cases, 48,058,881 nodes). The 2,586
  non-forced signatures carry 129,065 cases, 2,016,823 allowed lines and
  32 deterministic shards over 104,804,216 nodes with `leaves = 0` and
  `found = 0`. The canonical case-order SHA-256 is `fcc049ac...`.

The package keeps the Open Math OS relative layout under `research/` so the
verifier paths run from this directory.

## One reproduction command

```sh
bash verify.sh
```

It takes about three minutes and prints `V20_VERIFY_PASSED`.

`verify_v20.py` checks:

- the K=11 non-forced data SHA-256 pins, 129,065 unique keys, the defect
  formula `def = 616 + 20 a_2 + 8 a_3 - 4 a_4`, the 2,016,823 allowed lines
  on 129,065 groups (largest group 169, `dmax = 66 - min(U + a_2)`), and
  every line of the 32 shard outputs (`CASE11` grammar, key in its shard,
  `D` length 12, `D[0] = 1`, `sum(D) = nodes`, `leaves = found = capped = 0`);
- the K=9 data and source SHA-256 pins, the documented two-line source
  patch, 13,434 unique keys, the defect formula
  `def = 390 + 16 a_2 + 6 a_3 - 4 a_4`, the allowed groups and `dmax`;
- every line of the 16 canonical shard outputs listed in
  `research/topheavy-beyond-9/D1,D2,D3/outputs/shards/` (`CASE9` grammar,
  key in its shard, `D` length 10, `D[0] = 1`, `sum(D) = nodes`,
  `leaves = found = 0`), the byte-exact K9_final dedup files, and the
  K9_final and OMM wrapper certificates;
- it also runs the original OMM verifiers `K9_final/verify_k9_final.py` and
  `K11/scripts/verify_k11_nonforced.py` unchanged.

## What is stored and what is not

The compiled search binaries, OMM reports, chat transcripts and `__pycache__`
are not stored. The OMM controls certificate pins the compiler-dependent K9
binary hashes; a local `g++` may build a different binary from the same
pinned source, so those two binary hashes are not asserted here. The K=11
non-forced `K11/run_all.sh` also checks the v19 forced-both package and the
K=12 audit data, which are kept in `checks/topheavy-boundary/v19/` and in the
Open Math OS project.
