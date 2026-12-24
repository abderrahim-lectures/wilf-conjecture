import NumericalSemigroup.MacaulayReal.RealChoose

/-!
# Compatibility of natural and real binomial coefficients

For all `n k : ℕ`, `(Nat.choose n k : ℝ) = realChoose (n : ℝ) k`.
-/

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)

lemma natCast_choose_eq_realChoose (n k : ℕ) :
    ((Nat.choose n k : ℕ) : ℝ) = realChoose (n : ℝ) k := by
  by_cases hk : k ≤ n
  · have hdesc : ((Nat.descFactorial n k : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Nat.cast_sub (le_trans (le_of_lt (Finset.mem_range.mp hi)) hk)]
    have hmul : Nat.descFactorial n k = Nat.factorial k * Nat.choose n k :=
      Nat.descFactorial_eq_factorial_mul_choose n k
    rw [realChoose_def, ← hdesc, hmul]
    push_cast
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp
  · have hnk : n < k := lt_of_not_ge hk
    have hzero : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt hnk
    rw [hzero, Nat.cast_zero, realChoose_def]
    have hmem : n ∈ Finset.range k := Finset.mem_range.mpr hnk
    have hprod : ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) = 0 := by
      apply Finset.prod_eq_zero hmem
      simp
    rw [hprod, zero_div]

end MacaulayReal
