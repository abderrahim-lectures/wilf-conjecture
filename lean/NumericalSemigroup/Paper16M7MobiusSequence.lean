import Mathlib

/-!
# Paper 16: the coefficients of `(1-z)/(1-z+z^3)`

The sequence is implemented by its order-three state, so all recursion is
structural and kernel-reducible.  We prove the generating identity and that
both signs occur arbitrarily far out.  The latter argument is elementary and
does not use estimates for complex roots.
-/

namespace Paper16

/-- The order-three state `(a_n,a_{n+1},a_{n+2})`. -/
def mobiusStep : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | (u, v, w) => (v, w, w - u)

/-- Iterates of the recurrence, starting at `(1,0,0)`. -/
def mobiusState : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 => mobiusStep (mobiusState n)

/-- The coefficient sequence `a` in `thm:unboundedmu`. -/
def a (n : ℕ) : ℤ := (mobiusState n).1

@[simp] theorem a_zero : a 0 = 1 := rfl
@[simp] theorem a_one : a 1 = 0 := rfl
@[simp] theorem a_two : a 2 = 0 := rfl
@[simp] theorem a_three : a 3 = -1 := rfl

/-- The recurrence in forward form, valid without any side condition. -/
@[simp] theorem a_add_three (n : ℕ) : a (n + 3) = a (n + 2) - a n := rfl

/-- The recurrence in the paper's backward form (in fact also valid at `n=3`). -/
theorem a_sub {n : ℕ} (hn : 3 ≤ n) : a n = a (n - 1) - a (n - 3) := by
  have h := a_add_three (n - 3)
  have h3 : n - 3 + 3 = n := by omega
  have h2 : n - 3 + 2 = n - 1 := by omega
  rw [h3, h2] at h
  exact h

/-- A zero tail propagates backwards through the recurrence. -/
theorem eq_zero_of_eventually_zero {N : ℕ} (h : ∀ n ≥ N, a n = 0) :
    ∀ n, a n = 0 := by
  have htriple : ∀ n, n ≤ N → a n = 0 ∧ a (n + 1) = 0 ∧ a (n + 2) = 0 := by
    intro n hn
    exact Nat.decreasingInduction
      (motive := fun n _ => a n = 0 ∧ a (n + 1) = 0 ∧ a (n + 2) = 0)
      (fun k hk ih => by
        have hrec := a_add_three k
        have h2 : a (k + 2) = 0 := by
          convert ih.2.1 using 1 <;> omega
        have h3 : a (k + 3) = 0 := by
          convert ih.2.2 using 1 <;> omega
        refine ⟨?_, ih.1, ih.2.1⟩
        omega)
      (by
        refine ⟨h N le_rfl, h (N + 1) (by omega), h (N + 2) (by omega)⟩) hn
  intro n
  by_cases hn : n ≤ N
  · exact (htriple n hn).1
  · exact h n (by omega)

/-- No tail of the sequence is nonnegative. -/
theorem not_eventually_nonneg : ¬∃ N, ∀ n ≥ N, 0 ≤ a n := by
  rintro ⟨N, hN⟩
  have hz : ∀ n ≥ N + 5, a n = 0 := by
    intro n hn
    have hr0 := a_sub (n := n) (by omega)
    have hr1 := a_sub (n := n - 1) (by omega)
    have hr2 := a_sub (n := n - 2) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 3 = n - 4 by omega] at hr1
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 3 = n - 5 by omega] at hr2
    have h0 := hN n (by omega)
    have h1 := hN (n - 1) (by omega)
    have h2 := hN (n - 2) (by omega)
    have h3 := hN (n - 3) (by omega)
    have h4 := hN (n - 4) (by omega)
    have h5 := hN (n - 5) (by omega)
    omega
  have hall := eq_zero_of_eventually_zero hz
  have h0 := hall 0
  simp at h0

/-- No tail of the sequence is nonpositive. -/
theorem not_eventually_nonpos : ¬∃ N, ∀ n ≥ N, a n ≤ 0 := by
  rintro ⟨N, hN⟩
  have hz : ∀ n ≥ N + 5, a n = 0 := by
    intro n hn
    have hr0 := a_sub (n := n) (by omega)
    have hr1 := a_sub (n := n - 1) (by omega)
    have hr2 := a_sub (n := n - 2) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 3 = n - 4 by omega] at hr1
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 3 = n - 5 by omega] at hr2
    have h0 := hN n (by omega)
    have h1 := hN (n - 1) (by omega)
    have h2 := hN (n - 2) (by omega)
    have h3 := hN (n - 3) (by omega)
    have h4 := hN (n - 4) (by omega)
    have h5 := hN (n - 5) (by omega)
    omega
  have hall := eq_zero_of_eventually_zero hz
  have h0 := hall 0
  simp at h0

/-- Positive values occur beyond every prescribed index. -/
theorem exists_pos_ge (N : ℕ) : ∃ n ≥ N, 0 < a n := by
  by_contra h
  push_neg at h
  exact not_eventually_nonpos ⟨N, h⟩

/-- Negative values occur beyond every prescribed index. -/
theorem exists_neg_ge (N : ℕ) : ∃ n ≥ N, a n < 0 := by
  by_contra h
  push_neg at h
  exact not_eventually_nonneg ⟨N, h⟩

/-- The generating series of `a`. -/
def A : PowerSeries ℤ := PowerSeries.mk a

open PowerSeries

private theorem coeff_A_mul_X_shift (n : ℕ) :
    coeff (n + 3) (A * X) = a (n + 2) := by
  simpa [A, Nat.add_assoc] using (coeff_succ_mul_X (n + 2) A)

private theorem coeff_A_mul_X3_shift (n : ℕ) :
    coeff (n + 3) (A * X ^ 3) = a n := by
  simpa [A] using (coeff_mul_X_pow A n 3)

/-- `thm:unboundedmu`, generating-function identity. -/
theorem generating_mobius :
    (1 - X + X ^ 3) * A = (1 - X : PowerSeries ℤ) := by
  have hform : (1 - X + X ^ 3) * A = A - A * X + A * X ^ 3 := by ring
  rw [hform]
  ext n
  rcases n with _ | _ | _ | n
  · simp [A, a, mobiusState, mobiusStep]
  · have hX3 : A * X ^ 3 = ((A * X) * X) * X := by ring
    rw [hX3]
    simp [A, a, mobiusState, mobiusStep]
  · have hX3 : A * X ^ 3 = ((A * X) * X) * X := by ring
    rw [hX3]
    simp [A, a, mobiusState, mobiusStep, coeff_X]
  · have hn : n + 1 + 1 + 1 = n + 3 := by omega
    rw [hn]
    simp [A, a_add_three, coeff_one, coeff_X]

end Paper16
