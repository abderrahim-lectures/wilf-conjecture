# Top-heavy boundary v18 checkers

Exact checkers for the new result of Paper 15 v18: the direct Kunz cell
`(q,m) = (10,37)` is excluded, so every numerical semigroup with
`7 <= q <= 9, m <= 38` or `q = 10, m <= 37` satisfies the inequality of Wilf
(Theorem `thm:directsearch1037`). The package keeps the Open Math OS layout
under `research/topheavy-beyond-10/D9/`, `research/topheavy-beyond-9/D9/` and
`research/topheavy-beyond-8/D10_m37_q10/`. Run commands from this directory
(`checks/topheavy-boundary/v18/`).

## One reproduction command

```sh
bash verify.sh
```

The checker `verify_v18.py` uses exact Python integers and SHA-256 only. It
checks:

- the SHA-256 of the nine exact source files of the D9 toolchain (`src/`);
- the 280-shard manifest (`SHA256SUMS`, SHA-256 `40ffcd29...f8f765ac`), the
  meta file (`d362c2f9...09f6f34b`, 139,661,324 rows, 8,623,036,506 bytes,
  row-list SHA-256 `670ebbe5...caf1b24a20`) and the regeneration summary;
- all 280 canonical shard logs in exact `DONE` format, with 500,000 rows per
  shard (161,324 in the last), `leaves = valid = found = 0`, total
  `22,293,588,212` nodes, canonical log SHA-256
  `962da854...c789bfe`, log-manifest SHA-256 `ad35ca7b...a14141c` and summary
  SHA-256 `a65240a3...281f4bb`;
- the 190 new run logs covering `s_0090` to `s_0279` exactly once, the
  regeneration log and the all-280-shard row-verifier log;
- the saved positive controls for `q = 2..6` (3,490 genuine semigroups) and
  `q = 7..10` (100 genuine semigroups) in all three engine modes and their
  recheck copies;
- the live control: `g++` compiles `fast_search` and `verify_rows` from the
  pinned sources, `fast_search 10 s_0205.txt 1` gives
  `DONE q=10 rows=500000 nodes=11648662 leaves=0 valid=0 found=0`, equal to
  the saved log, and `verify_rows 10 s_0205.txt` prints
  `VERIFY_ROWS PASS q=10 rows=500000`.

It takes about ten seconds and prints `D9_V18_VERIFY_PASSED`.

## What is stored and what is regenerated

The 139,661,324-row row stream (8,623,036,506 bytes) is not stored, and the
compiled binaries are not stored. The stream is produced byte-exactly by the
committed enumerator `research/topheavy-beyond-9/D9/src/gen_rows_stream.cpp`
with the command recorded in
`research/topheavy-beyond-10/D9/logs/regenerate_stream_shards.log` (831 s and
8.1 GiB of shards); the per-shard manifest and meta file, the regeneration log
and the all-shard row-verifier log are stored. One shard, `s_0205.txt`
(30,950,840 bytes, SHA-256 `a6a08679...b68d6f88`), is stored for the live
control.

The original Open Math OS verifiers `verify_beyond10_d9.py` and `verify.py`
are included unchanged under `research/`. They also pin the compiled binaries
by SHA-256 (`fast_search` `72f4d068...`, `gen_rows_stream` `e85f5562...`,
`verify_rows` `ce7c4463...`); those binaries are not stored, and a fresh build
from the pinned sources may differ byte-wise with the compiler version. The
public checker pins the sources instead and rebuilds them for the live
control. The original verifiers additionally require the full 8.6 GB row
stream for `--deep`.

The packages `research/topheavy-beyond-10/D9/REPORT.md` and
`research/topheavy-beyond-9/D9/REPORT.md` are not stored in the public
repository.
