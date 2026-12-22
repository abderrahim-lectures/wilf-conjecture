import Mathlib

namespace Depth5Subcase

/-- `F n = -Phi_5(n)` in rational arithmetic. -/
noncomputable def F (n : ℚ) : ℚ :=
  n * (n - 1) * (n - 2) * (n - 3) / 24 + n * (n - 1)^2 / 2

/-- The lower margin in Theorem A is at least one for every n >= 3. -/
theorem theoremA_margin {n : ℚ} (hn : 3 ≤ n) :
    1 ≤ 5 * (n - 1) - 5 * (n * (n - 1) / 2) + F n := by
  have h0 : 0 ≤ n - 3 := by linarith
  have h13 : 0 ≤ n + 13 := by linarith
  have hp := mul_nonneg h0 h13
  have hq : 0 ≤ n^2 + 10 * n - 36 := by nlinarith
  have hprod := mul_nonneg h0 hq
  have hcubic : 12 ≤ n^3 + 7*n^2 - 66*n + 120 := by nlinarith
  have hn1 : 0 ≤ n - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcubic hn1
  have hid : 5 * (n - 1) - 5 * (n * (n - 1) / 2) + F n =
      (n - 1) * (n^3 + 7*n^2 - 66*n + 120) / 24 := by
    simp only [F]
    ring
  rw [hid]
  nlinarith

/-- The lower margin in Theorem B is nonnegative for n >= 3. -/
theorem theoremB_margin {n : ℚ} (hn : 3 ≤ n) :
    0 ≤ F n - n * (n - 1) / 2 := by
  have h0 : 0 ≤ n := by linarith
  have h1 : 0 ≤ n - 1 := by linarith
  have h2 : 0 ≤ n - 2 := by linarith
  have h3 : 0 ≤ n - 3 := by linarith
  have p4 : 0 ≤ n * (n - 1) * (n - 2) * (n - 3) := by positivity
  have p3 : 0 ≤ n * (n - 1) * (n - 2) := by positivity
  have hid : F n - n * (n - 1) / 2 =
      n * (n - 1) * (n - 2) * (n - 3) / 24 +
        3 * (n * (n - 1) * (n - 2) / 6) := by
    simp only [F]
    ring
  rw [hid]
  positivity

end Depth5Subcase
