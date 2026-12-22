import Mathlib

/-!
# Weak duality for the rational LP relaxation

For `x >= 0` with `A x <= b` and `y <= 0` with `A^T y <= c`, we have
`b · y <= c · x`.  This is the generic weak-duality inequality used by the
exact rational LP certificate checkers (`verify/audit_lp_certs.py`).
All arithmetic is in `ℚ`; no floating point.
-/

namespace M6Audit

open BigOperators Finset

theorem lp_weak_duality {N M : ℕ} (A : Fin M → Fin N → ℚ) (b : Fin M → ℚ)
    (c : Fin N → ℚ) (x : Fin N → ℚ) (y : Fin M → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, A i j * x j ≤ b i)
    (hy : ∀ i, y i ≤ 0)
    (hAty : ∀ j, ∑ i, A i j * y i ≤ c j) :
    ∑ i, b i * y i ≤ ∑ j, c j * x j := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ (c j - ∑ i, A i j * y i) * x j := by
    intro j _
    exact mul_nonneg (sub_nonneg.mpr (hAty j)) (hx j)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ y i * (∑ j, A i j * x j - b i) := by
    intro i _
    exact mul_nonneg_of_nonpos_of_nonpos (hy i) (sub_nonpos.mpr (hAx i))
  have hsum1 : 0 ≤ ∑ j, (c j - ∑ i, A i j * y i) * x j :=
    Finset.sum_nonneg h1
  have hsum2 : 0 ≤ ∑ i, y i * (∑ j, A i j * x j - b i) :=
    Finset.sum_nonneg h2
  have hsum1' : (∑ j, (c j - ∑ i, A i j * y i) * x j)
      = (∑ j, c j * x j) - ∑ i, ∑ j, (A i j * y i) * x j := by
    calc ∑ j, (c j - ∑ i, A i j * y i) * x j
        = ∑ j, (c j * x j - (∑ i, A i j * y i) * x j) := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j, c j * x j) - ∑ j, (∑ i, A i j * y i) * x j := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ j, c j * x j) - ∑ i, ∑ j, (A i j * y i) * x j := by
          congr 1
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
  have hsum2' : (∑ i, y i * (∑ j, A i j * x j - b i))
      = (∑ i, ∑ j, y i * (A i j * x j)) - ∑ i, y i * b i := by
    calc ∑ i, y i * (∑ j, A i j * x j - b i)
        = ∑ i, (y i * (∑ j, A i j * x j) - y i * b i) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = (∑ i, y i * (∑ j, A i j * x j)) - ∑ i, y i * b i := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, y i * (A i j * x j)) - ∑ i, y i * b i := by
          congr 1
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
  have hVU : (∑ i, ∑ j, y i * (A i j * x j))
      = ∑ i, ∑ j, (A i j * y i) * x j := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hcomm : (∑ i, y i * b i) = ∑ i, b i * y i := by
    apply Finset.sum_congr rfl; intro i _; ring
  linarith

end M6Audit
