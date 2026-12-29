import NumericalSemigroup.Paper16M5Gaps

open NumericalSemigroup

namespace Paper16.Moments
namespace NumericalSemigroup.NS

/-- The arithmetic part of `thm:mubound` for a height-two poset.  Here
`E` is the number of strict comparable pairs and `mu = (m-1)-1-E`. -/
theorem height_two_abs_sub_le_choose {n E : ℕ} (hn : 2 ≤ n)
    (hE : E ≤ n ^ 2 / 4) :
    |(n : ℤ) - 1 - (E : ℤ)| ≤ (n.choose 2 : ℤ) := by
  have hE4 : E * 4 ≤ n ^ 2 := Nat.mul_le_of_le_div 4 E (n ^ 2) hE
  have hEZ : (E : ℤ) * 4 ≤ (n : ℤ) ^ 2 := by exact_mod_cast hE4
  have hc := congrArg (fun k : ℕ => (k : ℤ)) (Nat.two_mul_choose_two n)
  have hn1 : 1 ≤ n := by omega
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1] at hc
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hEn : (0 : ℤ) ≤ E := by positivity
  norm_num at hc
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Exact arithmetic consequence of the depth-two poset facts.  The remaining
bridge is precisely to produce `E` and the displayed formula for the reduced
Möbius value; no such bridge predicate is hidden in the theorem statement. -/
theorem mubound_arithmetic_of_comparable_pairs (S : NS) (hm : 3 ≤ S.mult)
    (muHat : ℤ) (E : ℕ) (hE : E ≤ (S.mult - 1) ^ 2 / 4)
    (hmu : muHat = (S.mult - 1 : ℕ) - 1 - (E : ℤ)) :
    |muHat| ≤ S.D := by
  rw [hmu]
  have hn : 2 ≤ S.mult - 1 := by omega
  have h := height_two_abs_sub_le_choose hn hE
  have hD := S.choose_mult_pred_le_D
  exact le_trans h hD

/-- The exceptional multiplicity-two case of `thm:mubound`. -/
theorem mubound_mult_eq_two (S : NS) (hm : S.mult = 2) (muHat : ℤ)
    (hmu : muHat = 0) : |muHat| ≤ S.D := by
  rw [hmu, abs_zero, S.D_eq_zero_iff_mult_eq_two.mpr hm]

end NumericalSemigroup.NS
end Paper16.Moments
