# Counterexample obstructions v14 checkers

Exact checkers and certificates for Paper 21 v14, Section "The class $a_e=2g+1$: transfer formulas and $W_0$-bounds" (Theorem `thm:ae2g-identities`, Proposition `prop:ae2g-boundary`, Corollary `cor:ae2g-boundary-T`, Lemmas `lem:ae2g-transfer-Sprime`, `lem:ae2g-transfer-T`, `lem:ae2g-transfer-boundary`, Theorems `thm:ae2g-W0` and `thm:ae2g-equality`, and the witness of Remark `rem:ae2g-open`).

All commands run from this directory (`checks/counterexample-obstructions/v14/`) and use exact integer arithmetic.

```sh
bash research/ae-2g-plus-1/run_all.sh
```

The script audits the package for exact-only arithmetic, runs `verify_ae2g.py` (it prints `AE2G_VERIFY_OK`), and checks `SHA256SUMS`. The verifier checks the 22 source locators of `sources/ae-2g-plus-1-2026.txt`, the exact enumeration of all 33,281 proper numerical semigroups of genus at most 18 (921 in the class: 903 with $a_e>2m$, 18 with $a_e<2m$, none with $a_e=2m$), 814 large-genus family instances, the named and equality rows, and the open-node checks against `axiom-path/axiom-path.json`. `SHA256SUMS` at this directory lists every file.
