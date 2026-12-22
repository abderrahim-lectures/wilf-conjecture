import NumericalSemigroup.P1Ge2High

/-!
# Nonnegativity of the low/high remainder coefficients (`R_L`, `R_H`)
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2

noncomputable section

/-- The high-regime auxiliary `A = max 0 ((18-n)/20)`. -/
def AH (n : ℕ) : ℚ := max 0 (((18 : ℚ) - (n : ℚ)) / 20)

/-- The high-regime auxiliary `B = 9/5`. -/
def BH : ℚ := 9 / 5

/-- The low-regime multiplier `μ = min(5/4, n(n+4)/((n+1)(k+s+2)))`. -/
def muLow (n k s : ℕ) : ℚ :=
  min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
    (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2)))

lemma muLow_bounds {n k s : ℕ} (hn : 3 ≤ n) (hks : (k : ℚ) + (s : ℚ) ≤ (n : ℚ)) :
    1 ≤ muLow n k s ∧ muLow n k s ≤ 5 / 4 := by
  have hn0 : (0 : ℚ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
  have hk0 : (0 : ℚ) ≤ k := by exact_mod_cast (by omega : 0 ≤ k)
  have hs0 : (0 : ℚ) ≤ s := by exact_mod_cast (by omega : 0 ≤ s)
  have hden : 0 < ((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2) := by positivity
  have hmu0_ge : 1 ≤ (n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2)) := by
    rw [le_div_iff₀ hden]
    have hn3 : (3 : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hmin_ge : 1 ≤ min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))) := le_min (by norm_num) hmu0_ge
  have hmin_le : min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))) ≤ 5 / 4 := min_le_left _ _
  unfold muLow
  exact ⟨hmin_ge, hmin_le⟩

/-- Nonnegativity of the low-regime remainder `R_L`. -/
lemma RL_nonneg {n k s t mu a b c d f z : ℚ}
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hks : k + s + t = n) (hst : 1 ≤ s + t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hz : 0 ≤ z)
    (hmu1 : 1 ≤ mu) (hmuub : mu ≤ n * (n + 4) / ((n + 1) * (k + s + 2))) :
    0 ≤ n * (2 * n - (k + s) + 1) / (n + 1) * a
      + n * (n - (k + s)) / (n + 1) * b
      - (k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2)
          / (2 * (n + 1)) * c
      + (n * (n + 4) - mu * (k + s + 2) * (n + 1)) / (n + 1) * d
      + (n - k - 1) * f + (1 - (5 - 4 * mu)) * z := by
  have hn1 : 0 < n + 1 := by linarith
  have hkn : k ≤ n := by linarith
  have hksn : k + s ≤ n := by linarith
  have hcoef_a : 0 ≤ n * (2 * n - (k + s) + 1) / (n + 1) := by
    apply div_nonneg
    · nlinarith
    · linarith
  have hcoef_b : 0 ≤ n * (n - (k + s)) / (n + 1) := by
    apply div_nonneg
    · nlinarith
    · linarith
  have hcoef_c : (k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2)
          / (2 * (n + 1)) ≤ 0 := by
    have hDpos : 0 < (n + 1) * (k + s + 2) := by
      have : 0 < k + s + 2 := by linarith
      positivity
    have hmuD : mu * ((n + 1) * (k + s + 2)) ≤ n * (n + 4) :=
      (le_div_iff₀ hDpos).mp hmuub
    have hX : k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2 ≤ 0 := by
      have h2 : 2 * mu * ((n + 1) * (k + s + 2)) ≤ 2 * (n * (n + 4)) := by linarith
      have hk1 : k * (n + 1) ≤ n * (n + 1) := by nlinarith
      nlinarith
    have hden2 : 0 < 2 * (n + 1) := by linarith
    exact div_nonpos_iff.mpr (Or.inr ⟨hX, le_of_lt hden2⟩)
  have hcoef_d : 0 ≤ (n * (n + 4) - mu * (k + s + 2) * (n + 1)) / (n + 1) := by
    apply div_nonneg
    · have hDpos : 0 < (n + 1) * (k + s + 2) := by
        have : 0 < k + s + 2 := by linarith
        positivity
      have hmuD : mu * ((n + 1) * (k + s + 2)) ≤ n * (n + 4) :=
        (le_div_iff₀ hDpos).mp hmuub
      nlinarith
    · linarith
  have hcoef_f : 0 ≤ n - k - 1 := by linarith
  have hcoef_z : 0 ≤ 1 - (5 - 4 * mu) := by linarith
  have t1 : 0 ≤ n * (2 * n - (k + s) + 1) / (n + 1) * a := mul_nonneg hcoef_a ha
  have t2 : 0 ≤ n * (n - (k + s)) / (n + 1) * b := mul_nonneg hcoef_b hb
  have t3 : (k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2)
          / (2 * (n + 1)) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef_c hc
  have t4 : 0 ≤ (n * (n + 4) - mu * (k + s + 2) * (n + 1)) / (n + 1) * d := mul_nonneg hcoef_d hd
  have t5 : 0 ≤ (n - k - 1) * f := mul_nonneg hcoef_f hf
  have t6 : 0 ≤ (1 - (5 - 4 * mu)) * z := mul_nonneg hcoef_z hz
  linarith [t1, t2, t3, t4, t5, t6]

/-- Nonnegativity of the high-regime remainder `R_H`. -/
lemma RH_nonneg {n k s t A B mu a b c d f hh : ℚ}
    (hn : 3 ≤ n) (hk : 2 ≤ k) (hkub : k ≤ n - 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hks : k + s + t = n) (hA : A = max 0 ((18 - n) / 20)) (hB : B = 9 / 5)
    (hmuub : mu ≤ 2 * n * (n + 4) / ((n + 1) * (k + s + 2)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hh0 : 0 ≤ hh) :
    0 ≤ 2 * n * (2 * n - (k + s) + 1) / (n + 1) * a
      + 2 * n * (n - (k + s)) / (n + 1) * b
      + (2 * n - A * (k + 2)) * c
      + (2 * n * (n + 4) - mu * (n + 1) * (k + s + 2)) / (n + 1) * (c + d)
      + (2 * n + 4 * A - B * (k + 3)) * f
      + (5 * B - 9) * hh := by
  have hn1 : 0 < n + 1 := by linarith
  have hksn : k + s ≤ n := by linarith
  have hk2 : k + 2 ≤ n + 1 := by linarith
  have hk3 : k + 3 ≤ n + 2 := by linarith
  -- coefficient of a
  have hca : 0 ≤ 2 * n * (2 * n - (k + s) + 1) / (n + 1) := by
    apply div_nonneg <;> nlinarith
  -- coefficient of b
  have hcb : 0 ≤ 2 * n * (n - (k + s)) / (n + 1) := by
    apply div_nonneg <;> nlinarith
  -- A bounds and coefficient of c
  have hA0 : 0 ≤ A := by rw [hA]; exact le_max_left _ _
  have hcc : 0 ≤ 2 * n - A * (k + 2) := by
    by_cases hn18 : n ≤ 18
    · have hAeq : A = (18 - n) / 20 := by
        rw [hA]
        apply max_eq_right
        nlinarith
      have hk2' : A * (k + 2) ≤ A * (n + 1) := by
        exact mul_le_mul_of_nonneg_left hk2 hA0
      have hbound : A * (n + 1) ≤ 2 * n := by
        rw [hAeq]
        nlinarith
      linarith
    · have hn18' : 18 < n := by linarith
      have hAeq : A = 0 := by
        rw [hA]
        apply max_eq_left
        nlinarith
      rw [hAeq]
      nlinarith
  -- coefficient of (c+d)
  have hcd : 0 ≤ (2 * n * (n + 4) - mu * (n + 1) * (k + s + 2)) / (n + 1) := by
    apply div_nonneg
    · have hDpos : 0 < (n + 1) * (k + s + 2) := by
        have : 0 < k + s + 2 := by linarith
        positivity
      have hmuD : mu * ((n + 1) * (k + s + 2)) ≤ 2 * n * (n + 4) :=
        (le_div_iff₀ hDpos).mp hmuub
      nlinarith
    · linarith
  -- coefficient of f
  have hcf : 0 ≤ 2 * n + 4 * A - B * (k + 3) := by
    by_cases hn18 : n ≤ 18
    · have hAeq : A = (18 - n) / 20 := by
        rw [hA]; apply max_eq_right; nlinarith
      have hBk : B * (k + 3) ≤ B * (n + 2) := by
        rw [hB]
        nlinarith
      have hbound : B * (n + 2) ≤ 2 * n + 4 * A := by
        rw [hB, hAeq]
        nlinarith
      linarith
    · have hn18' : 18 < n := by linarith
      have hAeq : A = 0 := by
        rw [hA]; apply max_eq_left; nlinarith
      have hBk : B * (k + 3) ≤ B * (n + 2) := by
        rw [hB]
        nlinarith
      have hbound : B * (n + 2) ≤ 2 * n + 4 * A := by
        rw [hB, hAeq]
        nlinarith
      linarith
  -- coefficient of hh
  have hch : 5 * B - 9 = 0 := by rw [hB]; norm_num
  have t1 := mul_nonneg hca ha
  have t2 := mul_nonneg hcb hb
  have t3 := mul_nonneg hcc hc
  have t4 := mul_nonneg hcd (add_nonneg hc hd)
  have t5 := mul_nonneg hcf hf
  have t6 : 0 ≤ (5 * B - 9) * hh := by rw [hch]; ring_nf; exact le_rfl
  linarith [t1, t2, t3, t4, t5, t6]

end

end Depth5Gen
end NumericalSemigroup
