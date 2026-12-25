import NumericalSemigroup.Paper33WildFamily
import NumericalSemigroup.Paper33FivePow

/-!
# Paper 33 — unconditional wrapper for `thm:wildfamily`

`Paper33WildFamily.thm_wildfamily` takes the arithmetic bridge
`FivePowNoSolution` (`∀ q e : ℕ, 4 ≤ q → Even q → q*q+1 = 5^e → False`).
`Paper33FivePow.fivePowNoSolution_prop` proves that bridge unconditionally.
This module applies it to obtain the paper's unconditional statement of
`thm:wildfamily`.
-/

namespace NumericalSemigroup.Paper33

/-- Paper 33, Theorem `thm:wildfamily`, unconditional: the bridge hypothesis
`FivePowNoSolution` is discharged by `Paper33FivePow.fivePowNoSolution_prop`. -/
theorem thm_wildfamily_unconditional (d : ℕ)
    (hd : Odd d) (hd3 : 3 ≤ d) :
    let q := d + 1
    let m := q * q + 1
    (Yd q).card = m ∧
    n1 (Yd q) = 3 ∧
    Dcount (Yd q) = m - 4 ∧
    vm (Yd q) = (q * q - 4) / 2 ∧
    margin (Yd q) = -2 ∧
    Wild (Yd q) ∧
    ¬ ResidueInj q :=
  thm_wildfamily fivePowNoSolution_prop d hd hd3

#print axioms NumericalSemigroup.Paper33.thm_wildfamily_unconditional

end NumericalSemigroup.Paper33
