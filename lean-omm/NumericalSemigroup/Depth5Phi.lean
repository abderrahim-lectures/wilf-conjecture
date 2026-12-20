import Mathlib
import NumericalSemigroup.Basic

open scoped BigOperators

/-! Integer arithmetic used in the q=5 P4-deletion transfer. -/

namespace Depth5P4

/-- An elementary lower bound for the third binomial coefficient. -/
lemma sub_two_le_choose_three (k : ℕ) : k - 2 ≤ k.choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;> decide
      · have hpos : 0 < k.choose 2 := Nat.choose_pos (by omega)
        have hpas : (k + 1).choose 3 = k.choose 2 + k.choose 3 := by
          simpa using Nat.choose_succ_succ' k 2
        rw [hpas]
        omega

/-- Summed Pascal rule, with the weaker linear lower bound needed below. -/
lemma choose_four_add_mul_le (k s : ℕ) :
    k.choose 4 + s * (k - 2) ≤ (k + s).choose 4 := by
  induction s with
  | zero => simp
  | succ s ih =>
      have h3 : k - 2 ≤ (k + s).choose 3 :=
        (sub_two_le_choose_three k).trans
          (Nat.choose_le_choose 3 (Nat.le_add_right k s))
      rw [show k + Nat.succ s = (k + s) + 1 by omega]
      have hpas : (k + s + 1).choose 4 = (k + s).choose 3 + (k + s).choose 4 := by
        simpa using Nat.choose_succ_succ' (k + s) 3
      rw [hpas, Nat.succ_mul]
      omega

/-- Twice `H(r) = r(r-1)^2/2`, without division. -/
def h2 (r : ℕ) : ℤ := (r : ℤ) * ((r : ℤ) - 1) ^ 2

lemma h2_add_nonneg (k s : ℕ) (hk : 1 ≤ k) : 0 ≤ h2 (k + s) - h2 k := by
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hsZ : (0 : ℤ) ≤ s := by positivity
  have hprod1 : (0 : ℤ) ≤ (3 * k - 1) * (k - 1) := by nlinarith
  have hprod2 : (0 : ℤ) ≤ (s : ℤ) * (3 * k + s - 2) := by nlinarith
  have hprod3 : (0 : ℤ) ≤ (s : ℤ) *
      ((3 * k - 1) * (k - 1) + s * (3 * k + s - 2)) := by nlinarith
  rw [h2, h2]
  push_cast
  nlinarith

/-- The old binomial remainder is at least `s^2`, for all `k ≥ 1`. -/
lemma binomial_remainder_lower {k s p₂ p₃ : ℕ} {Δ : ℤ}
    (hk : 1 ≤ k) (hp₂ : p₂ ≤ k - 1)
    (hΔ : (s : ℤ) * (1 + s - p₂ + 3 * p₃) ≤ Δ) :
    (s : ℤ) ^ 2 ≤ Δ + ((k + s).choose 4 : ℤ) - k.choose 4 := by
  have hp₂Z : (p₂ : ℤ) ≤ k - 1 := by
    have hp : p₂ + 1 ≤ k := by omega
    have hpZ : (p₂ : ℤ) + 1 ≤ k := by exact_mod_cast hp
    omega
  have htruncZ : (k : ℤ) - 2 ≤ ((k - 2 : ℕ) : ℤ) := by
    by_cases h2k : 2 ≤ k
    · simp [Nat.cast_sub h2k]
    · have : k = 1 := by omega
      subst k
      norm_num
  have hsZ : (0 : ℤ) ≤ s := by positivity
  have hE : (0 : ℤ) ≤ (s : ℤ) * (((k - 2 : ℕ) : ℤ) - (k - 2)) :=
    mul_nonneg hsZ (sub_nonneg.mpr htruncZ)
  have hP : (0 : ℤ) ≤ (s : ℤ) * ((k - 1) - p₂) :=
    mul_nonneg hsZ (sub_nonneg.mpr hp₂Z)
  have hT : (0 : ℤ) ≤ (s : ℤ) * p₃ := mul_nonneg hsZ (by positivity)
  have hc := choose_four_add_mul_le k s
  have hcZ : (k.choose 4 : ℤ) + (s : ℤ) * ((k - 2 : ℕ) : ℤ) ≤
      ((k + s).choose 4 : ℤ) := by exact_mod_cast hc
  nlinarith

/-- The corrected Phi5 remainder, multiplied by two, is nonnegative. -/
lemma corrected_remainder_twice {k s p₂ p₃ : ℕ} {Δ : ℤ}
    (hk : 1 ≤ k) (hp₂ : p₂ ≤ k - 1)
    (hΔ : (s : ℤ) * (1 + s - p₂ + 3 * p₃) ≤ Δ) :
    0 ≤ 2 * Δ + 2 * (((k + s).choose 4 : ℤ) - k.choose 4) +
      (h2 (k + s) - h2 k) := by
  have hB := binomial_remainder_lower hk hp₂ hΔ
  have hH := h2_add_nonneg k s hk
  have hsquare : (0 : ℤ) ≤ (s : ℤ) ^ 2 := sq_nonneg _
  nlinarith

/-- `Phi_5`, exactly as a rational number. -/
def phi (r : ℕ) : ℚ := -(r.choose 4 : ℚ) - (r : ℚ) * ((r : ℚ) - 1) ^ 2 / 2

/-- Arithmetic form of the corrected transfer: `Δ + Phi(k) - Phi(k+s) ≥ 0`. -/
theorem corrected_transfer {k s p₂ p₃ : ℕ} {Δ : ℤ}
    (hk : 1 ≤ k) (hp₂ : p₂ ≤ k - 1)
    (hΔ : (s : ℤ) * (1 + s - p₂ + 3 * p₃) ≤ Δ) :
    0 ≤ (Δ : ℚ) + phi k - phi (k + s) := by
  have h := corrected_remainder_twice hk hp₂ hΔ
  have hQ : (0 : ℚ) ≤ (2 * Δ + 2 * (((k + s).choose 4 : ℤ) - k.choose 4) +
      (h2 (k + s) - h2 k) : ℤ) := by exact_mod_cast h
  rw [phi, phi, h2, h2] at *
  push_cast at *
  nlinarith

end Depth5P4

#print axioms Depth5P4.sub_two_le_choose_three
#print axioms Depth5P4.choose_four_add_mul_le
#print axioms Depth5P4.binomial_remainder_lower
#print axioms Depth5P4.corrected_remainder_twice
#print axioms Depth5P4.corrected_transfer
