# Top-heavy boundary v21 checkers

Exact checkers for the new results of Paper 15 v21 (Section "Depth-four cells
through $|L|=39$ and the $K=6,8,12$ classifications").

- **Theorem `thm:q4L40`**: every minimal-depth depth-four counterexample has
  $|L|\ge40$. The cell $(4,34)$ is excluded by 2,539,913 rows, 32,796 LP,
  2,242 sharpened-window and 1,395 width certificates, and 870 searched rows
  over 245,132,488 nodes. The cells $(4,35),\dots,(4,39)$ are excluded by the
  same pipeline (36,985,379 rows, 331,663 certificates, 9,412 searched rows,
  15,082,722,721 nodes).
- **Theorem `thm:k6complete`**: all 61 concentrated depth-four $K=6$
  signatures admit no $W<0$ realization (272 search cases, 621 nodes).
- **Theorem `thm:k8complete`**: all 415 concentrated depth-four $K=8$
  signatures admit no $W<0$ realization. The new 189 non-forced signatures
  carry 3,968 cases over 33,195 nodes.
- **Proposition `prop:k7p4wall`**: for four $K=7$ signatures the cases
  $2\le p_4\le5$ are excluded (112 cases, 48,973,970 nodes); $p_4\ge6$ is open.
- **Proposition `prop:k12audit`**: the K=12 saved data are reproduced by a
  fresh raw stream (7,824 signatures, 234,358,112 raw solutions, stream
  SHA-256 `70dd041b...`).
- **Proposition `prop:k12walls`**: partial K=12 walls: forced-both
  104,845/116,858 cases (residual 12,013, 64,660,040 nodes) and non-forced
  256,713/348,219 cases (residual 91,506, 57,518,547 nodes).

## One reproduction command

```sh
bash verify.sh
```

It prints `V21_VERIFY_PASSED`. `verify_v21.py` checks the pinned summaries and
shard outputs for the six depth-four cells, the K=6 certificate and shard
files, the K=8 canonical file and 32 shard hashes, the K=7 summary, both K=12
certificates (shard totals equal the totals, residuals and canonical hashes),
and the presence of the independent audit outputs.

## What is stored and what is not

The package keeps the Open Math OS relative layout under `research/` so the
verifier paths run from this directory. Excluded from this repository: the
OMM report files, chat transcripts, compiled binaries, `__pycache__`, and the
bulk raw inputs over 5 MB (the gzipped signature enumerations for the six
depth-four cells, the K=8 input copies, the K=12 allowed/case inputs, and the
D8 audit copies of the K=12 stream). Their SHA-256 values are pinned in the
package certificates and `SHA256SUMS`, and they are kept in the Open Math OS
project. The complete OMM packages and their `run_all.sh --saved-only` commands
are the next verification path when those inputs are available.
