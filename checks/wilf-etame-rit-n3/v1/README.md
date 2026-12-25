# Residue-injection tameness for three-variable downsets v1 checkers

Exact checkers for Paper 33, "Residue-injection tameness for three-variable monomial downsets: infinite families, exact verification and walls" (`paper/wilf-etame-rit-n3.tex`, v1).

## One reproduction command

```sh
bash research/etame-rit-n3/run_all.sh
```

The package preserves the Open Math relative layout `research/...`. It runs the exact integer and rational verifiers and prints `ALL ETAME-RIT-N3 CHECKS PASSED`.

The verifier checks:

- the two-variable and `|X_1|<=2` reduction, the book families `B_r` and `R_{r1,r2,c}`, the completion wall at `m=19 -> 20`, the corner bound through `m=17`, the simplex obstruction checks and the intermediate refutations;
- the exhaustive scan of all `198,832` nonempty three-variable downsets of size at most `20`, the `320` wild shapes and their hash;
- the degree-`<=4` Python scan, the degree-`<=3` Lean check (included in `m7_formal/`), and the four box scans (`4x4x3`, `4x4x4`, `5x3x3`, `5x4x3`);
- the infinite wild family `Y_d`, the cycle-boundary inequality and the matching formulas in `m4_match/`;
- the supplementary `m2_e4`, `m3_slice`, `m5_cyclic`, `m6_alg`, `m8_d6` package checks.

Compiled helper binaries are not published; the checkers compile their small C helper with `gcc` when it is missing. Data files are listed in `SHA256SUMS`.
