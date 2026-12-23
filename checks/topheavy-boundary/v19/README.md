# Top-heavy boundary v19 checkers

Exact checkers for the new result of Paper 15 v19: all 1,172 forced-both
concentrated depth-four signatures with `K = 11` admit no `W < 0` realization
(Theorem `thm:k11forced`). The package keeps the Open Math OS layout under
`research/topheavy-beyond-10/K11/` and
`research/topheavy-beyond-9/D10/work/brute_k11/`. Run commands from this
directory (`checks/topheavy-boundary/v19/`).

## One reproduction command

```sh
bash verify.sh
```

The checker `verify_v19.py` uses exact Python integers and SHA-256 only. It
checks:

- the SHA-256 of the search source
  `research/topheavy-beyond-10/K11/scripts/search_k11_gen.cpp`
  (`129806a2...e072a2`);
- the SHA-256 of the five canonical K=11 forced-both data files, and rebuilds
  the 46,687 search-ready cases from `k11_cases_full.txt` byte for byte;
- 46,687 unique keys, 1,172 signatures equal to `k11_survD3.txt`, the defect
  formula `def = 616 + 20 a2 + 8 a3 - 4 a4`, and `p4 = 0` in every case;
- 627,998 allowed triples on 46,687 groups, maximum group 95, `U + a2 = 66`
  and `V >= 1` in every triple;
- all 16 shard outputs in `outputs/shards/`: every line has the exact `CASE11`
  grammar, each key belongs to its deterministic shard, no key repeats, and
  the `D` array sums to the node count with `leaves = 0` and `found = 0`; the
  aggregate is 46,687 keys and 48,058,881 nodes, the per-shard hashes match
  `logs/k11_forced_certificate.json`, and the canonical case-order SHA-256 is
  `50a3a3839d303b78b1b22604893371f6ba18b8812642e91de021f483542ea781`;
- the live controls: `g++` compiles `search_k11_gen` from the pinned source,
  the two brute controls (`6` groups, `92` realizations each, `6,299` and
  `3,793` nodes) are byte-identical to the saved outputs, and the 15-case
  sample reruns byte for byte with `151,652` nodes.

It takes about two and a half minutes and prints `K11_V19_VERIFY_PASSED`.

## What is stored and what is regenerated

The compiled binary `bin/search_k11_gen` is not stored; `verify_v19.py` builds
it from the committed source. The original Open Math OS verifier
`research/topheavy-beyond-10/K11/scripts/verify_k11_forced.py` is included
unchanged; it also pins the compiled binary and the D10 originals, which are
not published here. The K=11 non-forced stream (2,586 signatures, 129,065
cases) remains open and is not part of this package.
