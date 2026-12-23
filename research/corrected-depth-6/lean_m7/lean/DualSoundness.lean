import Mathlib

/-!
# Exact rational dual-certificate soundness

This file proves the elementary LP-duality inequality used by the
corrected-depth-5/6 certificate verifiers: nonpositive rational multipliers
`y` satisfying the dual feasibility inequalities certify a lower bound on
every nonnegative solution `x` of the row constraints.
No floating point is involved; all arithmetic is over `ℚ`.
-/

open scoped BigOperators

namespace DualCert

/-- Weak duality for the primal/dual pair used in the certificate format.

Primal variables `x : Fin N → ℚ` satisfy `x ≥ 0` and row constraints
`∑_j A i j * x_j ≤ u i`, with objective `const + ∑_j c_j * x_j`.
The certificate is `y : Fin M → ℚ` with `y ≤ 0` and `∑_i y_i * A i j ≤ c_j`.
Then `const + ∑_i y_i * u_i` is a lower bound on the objective. -/
theorem dual_bound
    {N M : ℕ} (const : ℚ) (c : Fin N → ℚ) (A : Fin M → Fin N → ℚ)
    (u : Fin M → ℚ) (y : Fin M → ℚ) (x : Fin N → ℚ)
    (hy : ∀ i, y i ≤ 0)
    (hdual : ∀ j, ∑ i, y i * A i j ≤ c j)
    (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, A i j * x j ≤ u i) :
    const + ∑ i, y i * u i ≤ const + ∑ j, c j * x j := by
  have hstep1 : ∑ i, y i * u i ≤ ∑ i, y i * (∑ j, A i j * x j) := by
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left (hAx i) (hy i)
  have hstep2 : ∑ i, y i * (∑ j, A i j * x j)
      = ∑ j, (∑ i, y i * A i j) * x j := by
    calc ∑ i, y i * (∑ j, A i j * x j)
        = ∑ i, ∑ j, y i * (A i j * x j) := by
            exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ j, ∑ i, y i * (A i j * x j) := Finset.sum_comm
        _ = ∑ j, (∑ i, y i * A i j) * x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  have hstep3 : ∑ j, (∑ i, y i * A i j) * x j ≤ ∑ j, c j * x j := by
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdual j) (hx j)
  calc const + ∑ i, y i * u i
      ≤ const + ∑ i, y i * (∑ j, A i j * x j) := by linarith
    _ = const + ∑ j, (∑ i, y i * A i j) * x j := by rw [hstep2]
    _ ≤ const + ∑ j, c j * x j := by linarith

/-- Integrality step: an integer `z` lying above a rational lower bound
strictly greater than `-1` is nonnegative. -/
theorem nonneg_of_gt_neg_one (z : ℤ) (r : ℚ) (hz : (z : ℚ) ≥ r) (hr : r > -1) :
    (0 : ℤ) ≤ z := by
  by_contra h
  have hle : z ≤ -1 := by omega
  have hcast : (z : ℚ) ≤ (-1 : ℚ) := by exact_mod_cast hle
  linarith

/-- Denominator-cleared form of `dual_bound` with a common positive
denominator `L` for the multipliers `y_i = w_i / L` (integrally scaled).
This is the exact arithmetic actually checked by the Lean verifier. -/
theorem dual_bound_scaled
    {N M : ℕ} (const : ℚ) (c : Fin N → ℚ) (A : Fin M → Fin N → ℚ)
    (u : Fin M → ℚ) (w : Fin M → ℤ) (L : ℤ) (hL : (L : ℚ) > 0)
    (x : Fin N → ℚ)
    (hw : ∀ i, w i ≤ 0)
    (hdual : ∀ j, (∑ i, (w i : ℚ) * A i j) ≤ (L : ℚ) * c j)
    (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, A i j * x j ≤ u i) :
    const + (∑ i, (w i : ℚ) * u i) / (L : ℚ) ≤ const + ∑ j, c j * x j := by
  let y : Fin M → ℚ := fun i => (w i : ℚ) / (L : ℚ)
  have hy : ∀ i, y i ≤ 0 := by
    intro i
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hw i) (le_of_lt hL)
  have hydual : ∀ j, ∑ i, y i * A i j ≤ c j := by
    intro j
    have hsum : ∑ i, y i * A i j = (∑ i, (w i : ℚ) * A i j) / (L : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y]
      field_simp [ne_of_gt hL]
    rw [hsum, div_le_iff₀ hL]
    simpa [mul_comm] using hdual j
  have hmain := dual_bound const c A u y x hy hydual hx hAx
  have hterm : ∑ i, y i * u i = (∑ i, (w i : ℚ) * u i) / (L : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y]
    field_simp [ne_of_gt hL]
  rw [hterm] at hmain
  exact hmain

end DualCert

