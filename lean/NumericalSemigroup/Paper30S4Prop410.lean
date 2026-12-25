import NumericalSemigroup.Paper30S4CompleteBridge

/-!
# Paper 30 recalled Proposition 4.10 (root entry point)

This module is the root-style entry point for the completed recalled S4
package.  It re-exports:

* `Paper30S4Complete.mul_stdCard_eq_ell2Card_iff_good` (exponent-vector model);
* `NumericalSemigroup.Paper30.Recalled.RecS4Prop410Proper` (corrected properness
  hypothesis `(0 : Exp σ) ∉ E`);
* `Paper30S4CompleteBridge.recS4Prop410Proper` (proof of the corrected form);
* `Paper30S4CompleteBridge.not_recS4Prop410` (kernel-checked counterexample
  showing the uncorrected predicate is false on the unit ideal);
* `Paper30S4CompleteBridge.recS4AllProper` (all five recalled S4 inputs,
  discharged with the corrected equality criterion).
-/

namespace Paper30S4Prop410

/-- Root-entry-point alias for the corrected recalled Proposition 4.10. -/
theorem recS4Prop410Proper (K : Type*) [Field K] :
    NumericalSemigroup.Paper30.Recalled.RecS4Prop410Proper K :=
  Paper30S4CompleteBridge.recS4Prop410Proper K

/-- Root-entry-point alias: the uncorrected Proposition 4.10 is false on the
unit ideal. -/
theorem not_recS4Prop410 (K : Type*) [Field K] :
    ¬ NumericalSemigroup.Paper30.Recalled.RecS4Prop410 K :=
  Paper30S4CompleteBridge.not_recS4Prop410 K

end Paper30S4Prop410
