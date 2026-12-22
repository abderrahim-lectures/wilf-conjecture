import Mathlib

/-!
# Consequences (2.1)-(2.3) from the Macaulay band inequality

The band inequality `d h_d ≤ (h_1 + d - 1) h_{d-1}` (already proved for the
concrete quotient sequences by `ValueBand.band_of_good_values` /
`HilbertBand.band_of_submodules`) implies the three inequalities (2.1)-(2.3)
used in `results/general-q4-complete.md`.
-/

namespace MacaulayReal

open scoped BigOperators

/-- (2.1) from the band inequality at `d = 2`: `h_2 ≤ C(h_1+1, 2)`. -/
theorem consequence_2_1_of_band {h : ℕ → ℕ}
    (hband : ∀ d : ℕ, 1 ≤ d → d * h d ≤ (h 1 + (d - 1)) * h (d - 1)) :
    h 2 ≤ Nat.choose (h 1 + 1) 2 := by
  have hb := hband 2 (by omega)
  have hb' : 2 * h 2 ≤ (h 1 + 1) * h 1 := by
    simpa [Nat.add_sub_cancel, mul_comm, mul_left_comm, mul_assoc] using hb
  rw [Nat.choose_two_right]
  have hsub : h 1 + 1 - 1 = h 1 := by omega
  rw [hsub]
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  nlinarith

/-- (2.2) from the band inequality at `d = 3`: `3 h_3 ≤ (h_1+2) h_2`. -/
theorem consequence_2_2_of_band {h : ℕ → ℕ}
    (hband : ∀ d : ℕ, 1 ≤ d → d * h d ≤ (h 1 + (d - 1)) * h (d - 1)) :
    3 * h 3 ≤ (h 1 + 2) * h 2 := by
  have hb := hband 3 (by omega)
  simpa using hb

/-- (2.3) from the band inequalities at `d = 3, 4`: for `h_1 ≥ 1`,
`4 h_4 ≤ (h_1+1)(h_2+h_3)`. -/
theorem consequence_2_3_of_band {h : ℕ → ℕ}
    (hband : ∀ d : ℕ, 1 ≤ d → d * h d ≤ (h 1 + (d - 1)) * h (d - 1))
    (hh1 : 1 ≤ h 1) :
    4 * h 4 ≤ (h 1 + 1) * (h 2 + h 3) := by
  have h3 := hband 3 (by omega)
  have h4 := hband 4 (by omega)
  simp only [show 3 - 1 = 2 by decide, show 4 - 1 = 3 by decide] at h3 h4
  -- cast to ℤ and solve
  have h3z : (3 : ℤ) * h 3 ≤ ((h 1 : ℤ) + 2) * h 2 := by exact_mod_cast h3
  have h4z : (4 : ℤ) * h 4 ≤ ((h 1 : ℤ) + 3) * h 3 := by exact_mod_cast h4
  have hh1z : (1 : ℤ) ≤ h 1 := by exact_mod_cast hh1
  have hgoal : (4 : ℤ) * h 4 ≤ ((h 1 : ℤ) + 1) * (h 2 + h 3) := by
    have h23 : (2 : ℤ) * h 3 ≤ ((h 1 : ℤ) + 1) * h 2 := by nlinarith
    nlinarith
  exact_mod_cast hgoal

end MacaulayReal
