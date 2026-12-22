import Mathlib

/-!
# General conductor-truncation arithmetic

This file proves the integer/algebraic identities for conductor truncation
`T = (S ∩ [0,c-m)) ∪ [c-m,∞)` for arbitrary profiles, the minimal-
counterexample localization inequalities, and the q=4 `B ≥ 0` energy
inequality used in the report.  No `native_decide` and no added axioms.
-/

namespace TruncationGeneral

open scoped BigOperators

/-- Exact `W_0(S)-W_0(T)` identity for arbitrary profiles.

Variables:
`q` depth of `S`; `n = |P ∩ L|`; `s = p_{q-1}`;
`P = p_q` top primitives; `A = alpha_q`; `a` primitive Apéry count at
level `q-1`; `H = d_q - alpha_q`; `L = |L(S)|`; `m` multiplicity;
`rho = q m - c`. -/
lemma W0_diff (q n s P A a H L m rho : ℤ) (hm : m = H + A + P) :
    -- W_0(S)
    (n * L - (q * m - rho) + q * P) -
    -- W_0(T): n' = n-s, L' = L-H, c' = c-m, q' = q-1,
    -- top primitives of T = P+A+a
    ((n - s) * (L - H) - ((q - 1) * m - rho) + (q - 1) * (P + A + a))
    = s * L + (n - s - 1) * H - q * A - (q - 1) * a := by
  subst hm
  ring

/-- Exact `W(S)-W(T)` identity for arbitrary profiles. -/
lemma W_diff (q n s P A a H L m rho : ℤ) (hm : m = H + A + P) :
    -- W(S) = e_S |L(S)| - c
    ((n + P) * L - (q * m - rho)) -
    -- W(T) = e_T |L(T)| - (c-m)
    ((n - s + P + A + a) * (L - H) - ((q - 1) * m - rho))
    = (s - A - a) * (L - H) + (n + P) * H - m := by
  subst hm
  ring

/-- Completion defect identity used for the equivalence with Wilf. -/
lemma completion_identity (q n L c P W0 W : ℤ)
    (hW0 : W0 = n * L - c + q * P) (hW : W = (n + P) * L - c) :
    q * W = L * W0 - (L - q) * (n * L - c) := by
  subst hW0; subst hW; ring

/-- If `S` is a minimal-depth counterexample (`W(S)<0`, `W(T)≥0`) then
the truncation increment is strictly less than `m`. -/
lemma increment_lt_m {WS WT X m : ℤ}
    (hm : 0 < m) (hWT : 0 ≤ WT) (hWS : WS < 0) (hX : WS = WT + X) : X < m := by
  omega

/-- Minimal-counterexample localization: if `B = e_S-e_T ≥ 0` then
`e_S H < m`. -/
lemma B_nonneg_case {B Lp e H m : ℤ}
    (hB : 0 ≤ B) (hLp : 0 < Lp) (hI : B * Lp + e * H < m) :
    e * H < m := by
  nlinarith

/-- Minimal-counterexample top-heavy case: if `B < 0` then the negative
increment is paid by the top-heavy term `(e_T-e_S) L'`. -/
lemma B_neg_case {B Lp e H m : ℤ}
    (hI : B * Lp + e * H < m) :
    e * H - m < (-B) * Lp := by
  nlinarith

#print axioms W0_diff
#print axioms W_diff
#print axioms completion_identity
#print axioms increment_lt_m
#print axioms B_nonneg_case
#print axioms B_neg_case

/-- General energy inequality for arbitrary profiles when `B = s-A-a ≥ 0`.

With `n = |P ∩ L|`, `s = p_{q-1}`, `A = alpha_q`, `a` the primitive
Apéry count at level `q-1`, `P = p_q`, `H = d_q - alpha_q`, `m` the
multiplicity, one has `s ≤ n-1`, `H ≥ n` and `m = H+A+P`.  If
`B = s-A-a ≥ 0`, then `(n+P) H ≥ m`.  (No q=4-specific hypothesis is
used.) -/
lemma energy_B_nonneg (n s A P a H m : ℤ)
    (hn1 : 1 ≤ n) (hsn : s ≤ n - 1) (hHn : n ≤ H)
    (hP : 0 ≤ P) (ha : 0 ≤ a) (hA0 : 0 ≤ A)
    (hB : 0 ≤ s - A - a)
    (hm : m = H + A + P) :
    m ≤ (n + P) * H := by
  have hAs : A ≤ s := by linarith
  have hAn : A ≤ n := by linarith
  have key : (n + P) * H - m = (n + P - 1) * H - A - P := by
    rw [hm]; ring
  rw [← sub_nonneg, key]
  by_cases hn1' : n = 1
  · have hs0 : s = 0 := by linarith
    have hA0' : A = 0 := by linarith
    have hH1 : 1 ≤ H := by linarith
    rw [hn1', hA0']
    nlinarith
  · have hn2 : 2 ≤ n := by omega
    by_cases hP0 : P = 0
    · rw [hP0]
      nlinarith [mul_le_mul_of_nonneg_right hHn (show 0 ≤ n - 1 by omega)]
    · have hP1 : 1 ≤ P := by omega
      have hcoef : 0 ≤ n + P - 1 := by omega
      have h1 : (n + P - 1) * n ≤ (n + P - 1) * H :=
        mul_le_mul_of_nonneg_left hHn hcoef
      have h2 : n + P ≤ (n + P - 1) * n := by nlinarith
      nlinarith

/-- Minimal-counterexample top-heaviness for arbitrary profiles: if
`W(S)<0` and `W(T)≥0`, so that the truncation increment satisfies
`(s-A-a)|L(T)|+(n+P)H-m < 0`, then necessarily `B = s-A-a < 0`. -/
lemma minimal_counterexample_B_neg (n s A P a H m Lp : ℤ)
    (hn1 : 1 ≤ n) (hsn : s ≤ n - 1) (hHn : n ≤ H)
    (hP : 0 ≤ P) (ha : 0 ≤ a) (hA0 : 0 ≤ A) (hLp : 0 ≤ Lp)
    (hm : m = H + A + P)
    (hI : (s - A - a) * Lp + (n + P) * H < m) :
    s - A - a < 0 := by
  by_contra h
  have hB : 0 ≤ s - A - a := by omega
  have henergy := energy_B_nonneg n s A P a H m hn1 hsn hHn hP ha hA0 hB hm
  nlinarith

#print axioms energy_B_nonneg
#print axioms minimal_counterexample_B_neg

end TruncationGeneral
