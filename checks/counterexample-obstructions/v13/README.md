# Counterexample obstructions v13 checkers

Exact checkers and certificates for Paper 21 v13, Section "The large-second-generator branch split" (Theorems `thm:lsg-branch`, `thm:profile-forcing` and Propositions `prop:lsg-boundary`, `prop:lsg-residual`, `prop:lsg-threshold`, `prop:lsg-equality`).

All commands run from this directory (`checks/counterexample-obstructions/v13/`) and use exact integer or rational arithmetic.

```sh
python3 research/large-second-generator/verify_s3_statements.py
python3 research/large-second-generator/verify_branch_split.py
python3 research/large-second-generator/verify_pruning_lemma.py
python3 research/large-second-generator/verify_sharpness.py
```

The four scripts check the source locators, the $2{,}414$ semigroups of genus at most $13$, the branch split, the profile-forcing lemma, the threshold examples and the equality search for Proposition 2.2(b). The `run_all.sh` in `research/large-second-generator/` runs all four and prints `LSG_ALL_VERIFIERS_OK`. The source text is `sources/large-second-generator-2017.txt`. `SHA256SUMS` at this directory lists every file.
