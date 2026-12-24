import Mathlib

/-!
Exact arithmetic certificates for `proof.md`.

This file deliberately starts with the five Macaulay/sumset inequalities as
hypotheses.  It proves the entire remaining rational-arithmetic part of the
concentrated depth-five theorem.  It does not assert that Mathlib formalizes
numerical semigroups or Eliahou's theorem.
-/

namespace Depth5Phi

/-- `C(n,4) + n(n-1)(n+7)/2`, as a polynomial over the rationals. -/
def K (n : ℚ) : ℚ :=
  n*(n-1)*(n-2)*(n-3)/24 + n*(n-1)*(n+7)/2

/-- The reduced linear form in equation (6a) of `proof.md`. -/
def Qform (n a b c d e : ℚ) : ℚ :=
  (3*n-5)*a + (2*n-5)*b - 9*c - (n+30)/4*d - 5*e

/-- The exact concentrated depth-five expression `W0-rho`. -/
def Fform (n a b c d e f g h : ℚ) : ℚ :=
  4*n*(n-1) + (3*n-5)*a + (2*n-5)*(b+c)
    + (n-5)*(d+f) - 5*(e+g+h)

/-- The target `Phi_5(n)`. -/
def Phi (n : ℚ) : ℚ := -n*(n-1)*(n^2+7*n-6)/24

theorem reduction_identity (n a b c d e f g h : ℚ) :
    Fform n a b c d e f g h =
      4*n*(n-1) + Qform n a b c d e
      + ((n+3)*f-5*h)
      + (5/4 : ℚ)*((n+2)*(c+d)-4*(f+g))
      + (3/4 : ℚ)*((n+2)*c-4*f) := by
  simp only [Fform, Qform]
  ring

theorem target_identity (n : ℚ) : 4*n*(n-1) - K n = Phi n := by
  simp only [K, Phi]
  ring

/-- Explicit nonnegative-slack certificate for every `n >= 6`. -/
theorem large_certificate (n a b c d e : ℚ) :
    Qform n a b c d e + K n =
      ((n+30)/4-9)*c + ((n+30)/4-5)*e
      + ((n+30)/4)/3*((n+1)*(a+b)-3*(c+d+e))
      + (-(2*n-5-((n+30)/4)*(n+1)/3))*(n*(n-1)/2-a-b)
      + n*a := by
  simp only [Qform, K]
  ring

theorem large_n_nonneg (n a b c d e : ℚ)
    (hn : (6 : ℚ) ≤ n) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hcap : a+b ≤ n*(n-1)/2)
    (hM33 : 3*(c+d+e) ≤ (n+1)*(a+b)) :
    0 ≤ Qform n a b c d e + K n := by
  have hn0 : (0 : ℚ) ≤ n := by linarith
  have hD9 : (0 : ℚ) ≤ (n+30)/4-9 := by linarith
  have hD5 : (0 : ℚ) ≤ (n+30)/4-5 := by linarith
  have hD0 : (0 : ℚ) ≤ ((n+30)/4)/3 := by positivity
  have hmu : (0 : ℚ) ≤ -(2*n-5-((n+30)/4)*(n+1)/3) := by
    nlinarith [sq_nonneg n]
  have hcap0 : (0 : ℚ) ≤ n*(n-1)/2-a-b := by linarith
  have hM0 : (0 : ℚ) ≤ (n+1)*(a+b)-3*(c+d+e) := sub_nonneg.mpr hM33
  rw [large_certificate]
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg hD9 hc) (mul_nonneg hD5 he))
        (mul_nonneg hD0 hM0))
      (mul_nonneg hmu hcap0))
    (mul_nonneg hn0 ha)

/-- The four small cases are linear-arithmetic consequences of the same
sumset and Macaulay inequalities. -/
theorem small_n_nonneg (n a b c d e : ℚ)
    (hn : n=2 ∨ n=3 ∨ n=4 ∨ n=5)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hcap2 : a+b ≤ n*(n-1)/2)
    (hcap3 : c+d+e ≤ (n+1)*n*(n-1)/6)
    (hM13 : 3*c ≤ (n+1)*a)
    (hM33 : 3*(c+d+e) ≤ (n+1)*(a+b)) :
    0 ≤ Qform n a b c d e + K n := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    norm_num [Qform, K] at * <;> linarith

/-- Combining the two certificates covers every integer `n >= 2`. -/
theorem integer_cases_nonneg (n : ℤ) (a b c d e : ℚ)
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e)
    (hcap2 : a+b ≤ (n:ℚ)*((n:ℚ)-1)/2)
    (hcap3 : c+d+e ≤ ((n:ℚ)+1)*(n:ℚ)*((n:ℚ)-1)/6)
    (hM13 : 3*c ≤ ((n:ℚ)+1)*a)
    (hM33 : 3*(c+d+e) ≤ ((n:ℚ)+1)*(a+b)) :
    0 ≤ Qform (n:ℚ) a b c d e + K (n:ℚ) := by
  by_cases hlarge : 6 ≤ n
  · apply large_n_nonneg (n:ℚ) a b c d e (by exact_mod_cast hlarge)
      ha hc he hcap2 hM33
  · have hnsmall : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    have hnq : (n:ℚ)=2 ∨ (n:ℚ)=3 ∨ (n:ℚ)=4 ∨ (n:ℚ)=5 := by
      exact_mod_cast hnsmall
    exact small_n_nonneg (n:ℚ) a b c d e hnq ha hb hc hd he
      hcap2 hcap3 hM13 hM33

end Depth5Phi
