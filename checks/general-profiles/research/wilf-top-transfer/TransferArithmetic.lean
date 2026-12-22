import Mathlib

/-!
Kernel-checked integer arithmetic for the uniform top-layer transfer.
No semigroup definitions are needed here: the combinatorial argument reduces
to the following polynomial identities and sign statements.
-/

namespace WilfTopTransfer

/-- The quadratic in the sum-free transfer certificate. -/
def Q (k s : ℤ) : ℤ := 3*k^2 + 3*k*s - 12*k + s^2 - 6*s + 11

lemma q_eq_at_one (s : ℤ) : Q 1 s = (s-1)*(s-2) := by
  simp [Q]
  ring

lemma q_eq_for_k_ge_two (k s : ℤ) :
    Q k s = (s-1)*(s+1) + 3*(k-2)*(k+s-2) := by
  simp [Q]
  ring

lemma q_nonneg (k s : ℤ) (hk : 1 ≤ k) (hs : 1 ≤ s) : 0 ≤ Q k s := by
  rcases eq_or_lt_of_le hk with hk1 | hk1
  · have hkval : k = 1 := hk1.symm
    subst k
    rw [q_eq_at_one]
    have hcases : s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
    rcases hcases with hs1 | hs2 | hs3
    · subst s; norm_num
    · subst s; norm_num
    · exact mul_nonneg (by omega) (by omega)
  · have hk2 : 2 ≤ k := hk1
    rw [q_eq_for_k_ge_two]
    have h₁ : 0 ≤ (s-1)*(s+1) := mul_nonneg (by omega) (by omega)
    have h₂₀ : 0 ≤ (k-2)*(k+s-2) :=
      mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ 3*(k-2)*(k+s-2) := by nlinarith
    omega

/-- Six times the margin remaining after the coarse deletion estimate,
the cubic Pascal increment, and subtraction of `s*(3*s+1)/2`. -/
def sixMargin (s k b : ℤ) : ℤ :=
  6*s*(1+s-b)
    + ((k+s)*(k+s-1)*(k+s-2) - k*(k-1)*(k-2))
    - 3*s*(3*s+1)

lemma sixMargin_eq (s k b : ℤ) :
    sixMargin s k b = 6*s*(k-1-b) + s*Q k s := by
  simp [sixMargin, Q]
  ring

lemma sixMargin_nonneg (s k b : ℤ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hb : b ≤ k-1) : 0 ≤ sixMargin s k b := by
  rw [sixMargin_eq]
  have h₁ : 0 ≤ 6*s*(k-1-b) := by positivity
  have h₂ : 0 ≤ s*Q k s := mul_nonneg (by omega) (q_nonneg k s hk hs)
  omega

/-- The displayed remainder itself has the claimed uniform positive lower
bound after clearing the (integral) cubic binomial numerator by six. -/
lemma transfer_certificate (s k b : ℤ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hb : b ≤ k-1) :
    3*s*(3*s+1) ≤
      6*s*(1+s-b)
        + ((k+s)*(k+s-1)*(k+s-2) - k*(k-1)*(k-2)) := by
  have h := sixMargin_nonneg s k b hs hk hb
  simp only [sixMargin] at h
  omega

end WilfTopTransfer

#print axioms WilfTopTransfer.q_nonneg
#print axioms WilfTopTransfer.transfer_certificate
