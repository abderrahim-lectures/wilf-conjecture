import NumericalSemigroup.Depth5Phi
import NumericalSemigroup.Depth5Concentrated

/-- Rational cast formula for the third binomial coefficient, by Pascal's rule. -/
theorem Depth5P4.cast_choose_three (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ' n 2]
      push_cast
      rw [ih, Nat.cast_choose_two]
      ring

/-- Rational cast formula for the fourth binomial coefficient, by Pascal's rule. -/
theorem Depth5P4.cast_choose_four (n : ℕ) :
    (n.choose 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 3) / 24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ' n 3]
      push_cast
      rw [ih, cast_choose_three]
      ring

/-- The natural-binomial form of `Φ₅` agrees with the rational polynomial
used by the concentrated-depth-five arithmetic certificates. -/
theorem Depth5P4.phi_eq_Depth5Phi_Phi (n : ℕ) :
    Depth5P4.phi n = Depth5Phi.Phi (n : ℚ) := by
  unfold Depth5P4.phi Depth5Phi.Phi
  rw [cast_choose_four]
  ring

#print axioms Depth5P4.cast_choose_three
#print axioms Depth5P4.cast_choose_four
#print axioms Depth5P4.phi_eq_Depth5Phi_Phi
