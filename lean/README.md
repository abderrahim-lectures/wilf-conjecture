# Lean library for Wilf's conjecture

This directory holds the Lean 4 library `NumericalSemigroup` that formalizes the definitions and the finite and algebraic steps of the series. It builds with Lean v4.36.0, Mathlib v4.36.0 and TauCeti v4.36.0; the pins are in `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`. The standalone native Lean checks (no Mathlib) are under `lean/native/`.

## Build

```
cd lean
lake exe cache get   # downloads the Mathlib oleans for v4.36.0
lake build
```

The default target `NumericalSemigroup` imports every module in `NumericalSemigroup.lean`, including the `MacaulayReal/` files. The full build completes with exit status 0.

## Files

- `NumericalSemigroup.lean`: the root module; it imports all library files.
- `NumericalSemigroup/*.lean`: the library, including the `MacaulayReal/` directory, `Kunz.lean` and `K9Reduction.lean` (the K = 9 non-forced reduction lemmas of Paper 15).
- `NumericalSemigroup/Kunz.lean`: Kunz coordinates built on TauCeti's `aperySet` and `IsNumericalSemigroup`: `aperyElem_eq`, `mem_iff_kunz_le` (reconstruction), `kunz_zero`, `one_le_kunz`, the two Kunz inequalities `kunz_add_le` and `kunz_add_carry`, and `kunz_injective`.
- `CheckAxioms.lean`, `CheckAxiomsFull.lean`, `CheckGeneralQ4.lean`: axiom checks for named theorems.
- Lean certificate files cited in `axiom-path.json` under `research/` and `.ultramath/` are kept at the cited paths in the repository root. These 89 standalone files are an archive, not part of the `lake build`: 57 compile on their own; 26 import sibling files with no project set up for them; 3 were not ported to Lean v4.36; 3 re-declare names already in the library. The Lean band-table files cited by Paper 11 are in this archive, not in the library.

## Reading the proofs

The axiom checks report only `propext`, `Classical.choice` and `Quot.sound`; no declaration depends on `sorryAx`.

The library was written for Lean v4.35.0. The port to v4.36.0 changes: carriers are written `{n | ...}` because `Set` is a structure from Mathlib v4.36.0; the case name of `Nat.strong_induction_on` is `ind`; `Finsupp.finset_sum_apply` becomes `Finset.sum_apply'`; `high_rho_H_pos` has a heartbeat budget; and one set argument in `MvPolynomialMacaulay.lean` is explicit.
