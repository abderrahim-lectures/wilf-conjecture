# The e-tame matching hypothesis v1 checkers

Exact checkers for Paper 32, "The e-tame matching hypothesis for Wilf's conjecture:
proved families, exact audit and residue obstructions" (`paper/wilf-etame-matching.tex`, v1).

## One reproduction command

```sh
bash research/etame-matching/run_all.sh
```

It runs all exact integer and rational checks and prints `ALL ETAME-MATCHING CHECKS PASSED`.
The package preserves the Open Math relative layout `research/...` and `.ultramath/...`.

The verifier checks:

- **Baseline and bridge (`verify_baseline.py`)**: named examples, the near-miss
  `S = <14,22,23> U [56,inf)`, the abstract divset obstruction, the two equality
  families, the small special Kunz boxes and the algebraic bridge.
- **Audit of the ten boxes and boundary cells (`m1_audit/verify_min_cases.py`)**:
  the original 12,335,636 semigroups plus 2,909,592 boundary semigroups, the
  2,000,853 zero-margin cases (1,999,985 with `D=0` and 868 nontrivial cases of
  twelve types) and the SHA-256 values of the saved lists.
- **Structured families (`m5_d4/verify_d4.py`)**: 37,358 special Kunz vectors in
  four boxes, the loop-star family, scalar lifts, the two-generated and
  symmetric/pseudo-symmetric assertions and the graph controls.
- **Matching-number bound (`m4_d7/run.sh`)**: the exact graphs, the equality
  classification for matching number at most two, the box `m<=10, q<=4` and the
  two-chain family scan.
- **Embedding dimension at most three (`m8_d1/run_all.sh`)**: the gap-lemma
  controls, the two-corner shapes, the constructed matchings and the exact
  risky-semigroup certificates.
- **Capping filtration (`m7_d5/verify_d5.py`)**: 50,167 special Kunz vectors,
  124,370 filtration checks, 74,203 one-step formula checks, 1,721 terminal
  vectors and the `m=8` terminal family.
- **Value-level walls (`m3_d6/verify_d6.py --full-old`)**: the critical-`m` and
  persistent-core theorems, the new infinite failure families, the typed
  certificates and the regression over the 20,834 saved failure pairs.
- **Residue injection and the q=25 kill (`verify_divset_residue.py`,
  `verify_q25_wall.py`, `verify_q25_residue_kill.py`)**: the 408 wild divsets,
  the injective divset boxes, RIT_m, the exact max-flow certificates and the
  residue/Kunz kill of F1 and F2.

Dependencies: Python 3 with `networkx` for `m8_d1`, and `g++` for `m8_d1` and
the optional C++ audit. All finite assertions use exact integer or rational
arithmetic. Reports, transcripts and compiled binaries are not part of this
public directory.
