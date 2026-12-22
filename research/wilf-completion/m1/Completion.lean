import Mathlib

set_option linter.unusedVariables false

/-!
# Arithmetic of the completion profile identity

Swarm `smxw0w1t5`, member m1 (direction d9).  All statements are integer-arithmetic
consequences of the bookkeeping identities of the project (Lemma 1.1 of
`completion-note.md`).  No numerical-semigroup theory is formalised here: the
hypotheses are the exact integer relations between the invariants.

Conventions (see the note):
  `q`  = ceil(c/m) >= 2,         `rho = q*m - c` in `[0, m-1]`,
  `n`  = |P cap L|,              `p` = p_q = |P cap I_q|,   `e = n + p`,
  `Sigma` = sum_{i=1}^{q-1} alpha_i,   `D` = sum_{i=1}^{q-2} (q-1-i) alpha_i,
  `alphaq` = alpha_q = |X_q \ P|,      `L` = |L| = |S cap [0,c)|,
  `W` = e*L - c.
-/

namespace WilfCompletion

/-- **Theorem 2.1 (profile identity)**:
`W = (e-q)*Sigma + e*D + q*(n-1-alpha_q) + rho`. -/
theorem profile_identity
    (q m c rho n p e Sigma D alphaq L W : ℤ)
    (he : e = n + p) (hm : m = 1 + Sigma + alphaq + p)
    (hL : L = q + Sigma + D) (hc : c = q * m - rho) (hW : W = e * L - c) :
    W = (e - q) * Sigma + e * D + q * (n - 1 - alphaq) + rho := by
  rw [hW, hL, hc, he, hm]; ring

/-- **Theorem 4.1(i)**: if `e >= q` and `alpha_q <= n-1` then `W >= 0`. -/
theorem nonneg_of_alpha_le
    (q m c rho n p e Sigma D alphaq L W : ℤ)
    (he : e = n + p) (hm : m = 1 + Sigma + alphaq + p)
    (hL : L = q + Sigma + D) (hc : c = q * m - rho) (hW : W = e * L - c)
    (hq : 0 ≤ q) (hSigma : 0 ≤ Sigma) (hD : 0 ≤ D) (hrho : 0 ≤ rho)
    (heq : q ≤ e) (ha : alphaq ≤ n - 1) : 0 ≤ W := by
  rw [profile_identity q m c rho n p e Sigma D alphaq L W he hm hL hc hW]
  have h1 : 0 ≤ (e - q) * Sigma := mul_nonneg (by linarith) hSigma
  have h2 : 0 ≤ e * D := by
    have : 0 ≤ e := by linarith
    exact mul_nonneg this hD
  have h3 : 0 ≤ q * (n - 1 - alphaq) := mul_nonneg hq (by linarith)
  linarith

/-- **Theorem 4.1(ii)**: the general criterion
`q*alpha_q <= e*D + q*(n-1) + rho` together with `e >= q` implies `W >= 0`. -/
theorem nonneg_of_criterion
    (q m c rho n p e Sigma D alphaq L W : ℤ)
    (he : e = n + p) (hm : m = 1 + Sigma + alphaq + p)
    (hL : L = q + Sigma + D) (hc : c = q * m - rho) (hW : W = e * L - c)
    (hq : 0 ≤ q) (hSigma : 0 ≤ Sigma) (hrho : 0 ≤ rho)
    (heq : q ≤ e) (hcrit : q * alphaq ≤ e * D + q * (n - 1) + rho) : 0 ≤ W := by
  rw [profile_identity q m c rho n p e Sigma D alphaq L W he hm hL hc hW]
  have h1 : 0 ≤ (e - q) * Sigma := mul_nonneg (by linarith) hSigma
  linarith

/-- **Theorem 4.1(iii)**: if `q >= 4`, `D = 0` (so `alpha_q = 0`, Corollary 3.3) and
`e >= q` then `W >= 0`. -/
theorem nonneg_of_D_zero
    (q m c rho n p e Sigma D alphaq L W : ℤ)
    (he : e = n + p) (hm : m = 1 + Sigma + alphaq + p)
    (hL : L = q + Sigma + D) (hc : c = q * m - rho) (hW : W = e * L - c)
    (hq : 4 ≤ q) (hSigma : 0 ≤ Sigma) (hrho : 0 ≤ rho) (hn : 1 ≤ n)
    (heq : q ≤ e) (hD0 : D = 0) (ha0 : alphaq = 0) : 0 ≤ W := by
  rw [profile_identity q m c rho n p e Sigma D alphaq L W he hm hL hc hW]
  have h1 : 0 ≤ (e - q) * Sigma := mul_nonneg (by linarith) hSigma
  have hq0 : 0 ≤ q := by linarith
  have h3 : 0 ≤ q * (n - 1 - alphaq) := mul_nonneg hq0 (by linarith)
  nlinarith

/-- **Consequence of `W < 0` with `e >= 5` and `|L| >= 0`**: `5*|L| < q*m`, i.e.
`|L| < q*m/e <= q*m/5`.  (This is an upper bound on `|L|` in terms of `m`.) -/
theorem five_mul_lt_of_neg
    (q m c rho e L : ℤ) (he5 : 5 ≤ e) (hL0 : 0 ≤ L) (hrho : 0 ≤ rho)
    (hc : c = q * m - rho) (hW : e * L - c < 0) : 5 * L < q * m := by
  nlinarith [mul_le_mul_of_nonneg_right he5 hL0]

/-- **Consequence of the identity**: if `e >= q` and `W < 0` then `alpha_q >= n`. -/
theorem alpha_ge_of_neg
    (q m c rho n p e Sigma D alphaq L W : ℤ)
    (he : e = n + p) (hm : m = 1 + Sigma + alphaq + p)
    (hL : L = q + Sigma + D) (hc : c = q * m - rho) (hW : W = e * L - c)
    (hq : 0 ≤ q) (hSigma : 0 ≤ Sigma) (hD : 0 ≤ D) (hrho : 0 ≤ rho)
    (heq : q ≤ e) (hneg : W < 0) : n ≤ alphaq := by
  rw [profile_identity q m c rho n p e Sigma D alphaq L W he hm hL hc hW] at hneg
  have h1 : 0 ≤ (e - q) * Sigma := mul_nonneg (by linarith) hSigma
  have h2 : 0 ≤ e * D := mul_nonneg (by linarith) hD
  by_contra hcon
  have hlt : alphaq < n := by omega
  have h3 : 0 ≤ q * (n - 1 - alphaq) := mul_nonneg hq (by linarith)
  linarith

/-- The dead-end profile of Section 5: an integer profile satisfying the relaxed
constraints with `W < 0`.  (`q=4, alpha=(1,5,0), alpha_4=23, n=5, p=0, e=5, m=30`,
`Sigma=6`, `D=7`, `L=17`, `rho=0`, `W=-35`.) -/
theorem dead_end_profile :
    ∃ (q m c rho n p e Sigma D alphaq L W : ℤ),
      e = n + p ∧ m = 1 + Sigma + alphaq + p ∧ L = q + Sigma + D ∧
      c = q * m - rho ∧ W = e * L - c ∧
      q = 4 ∧ Sigma = 6 ∧ D = 7 ∧ alphaq = 23 ∧ n = 5 ∧ p = 0 ∧ e = 5 ∧
      m = 30 ∧ L = 17 ∧ rho = 0 ∧ W = -35 ∧
      -- relaxed constraints
      5 ≤ n ∧ 5 ≤ e ∧ 20 ≤ m ∧ 3 * e < m ∧ alphaq ≤ 2 * 1 * 5 + 5 ^ 2 := by
  refine ⟨4, 30, 120, 0, 5, 0, 5, 6, 7, 23, 17, -35, ?_⟩
  norm_num

#print axioms WilfCompletion.profile_identity
#print axioms WilfCompletion.nonneg_of_alpha_le
#print axioms WilfCompletion.nonneg_of_criterion
#print axioms WilfCompletion.nonneg_of_D_zero
#print axioms WilfCompletion.five_mul_lt_of_neg
#print axioms WilfCompletion.alpha_ge_of_neg
#print axioms WilfCompletion.dead_end_profile

end WilfCompletion
