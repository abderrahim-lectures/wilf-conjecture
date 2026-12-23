# Top-heavy boundary v15 checkers

This directory holds the exact checkers for the two results of Paper 15 v15.

## Cell `(4,32)` (Theorem `thm:frontier432`)

The package is under `research/topheavy-beyond-8/D1_q4_L32/` and keeps the Open Math OS layout. From this directory:

```sh
cd research/topheavy-beyond-8/D1_q4_L32
bash run_all.sh --saved-only
```

With `--saved-only` it re-checks the exact rational certificates and the saved search and control logs in about 9 s and prints `D1_Q4_L32_VERIFY_PASSED`. Without the flag it also regenerates both enumerations, the certificates and the 15-shard search (about 7 minutes). The saved artifacts cover 1,363,435 rows (SHA-256 `8c5f66e0d2677d0235059043a2c252847e9e26a95e858b864cf7fddd6dd218ed`), 21,572 LP certificates, 1,471 sharpened-window certificates, 930 width certificates and a 50,099,681-node level-freezing search over 571 rows (`leaves=0 valid=0 found=0`). Large row lists are not stored; the included enumerators regenerate them. The OMM report file is not included. `SHA256SUMS` in the package covers exactly the published files (60 entries).

## Lean 4 formalization of the `K=9` non-forced reduction lemmas

The package is under `research/topheavy-beyond-8/Formal_K9_reduction/`. Its `verify.py` tests 6,006 exhaustive small instances and 2,300 deterministic random instances, checks the source for unfinished proofs, and compiles `src/K9Reduction.lean` with a fresh `lean` call. Run it inside the `lean-omm` Lake environment, which supplies Mathlib:

```sh
cd lean-omm
lake env bash -c 'cd ../checks/topheavy-boundary/v15/research/topheavy-beyond-8/Formal_K9_reduction && bash run_all.sh'
```

The run prints `FORMAL_K9_VERIFY_PASSED` and `FORMAL_K9_RUN_ALL_PASSED`; the six main declarations use only `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`, `admit` or `native_decide`. The file is also in the library at `lean-omm/NumericalSemigroup/K9Reduction.lean`. The reduced data anchors are under `research/topheavy-beyond-7/D6/data/` and match the v14 package. The OMM report file is not included.

The top-level `SHA256SUMS` covers every file in this directory.
