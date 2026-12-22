import Mathlib

/-!
# Wilf number under gluing and dilation: arithmetic layer

This file checks the exact algebraic identities used in
`gluing-dilation.md`.

The geometric/combinatorial inputs (Apéry set decomposition for a gluing,
the gap bijection for a dilation, and the lattice-point/floor-sum identity
`∑_{k=1}^{d-1} floor(a k / d) = (a-1)(d-1)/2` for `gcd(a,d)=1`) are stated
as explicit hypotheses or verified in a finite box with `native_decide`.
No analytic or asymptotic assumption is hidden.
-/

namespace GluingDilation

/-! ## 1. Gluing -/

/-- Exact rational identity for the Wilf number of a gluing.
Here `e` is the embedding dimension of the glued semigroup; no relation
between `e` and `e1,e2` is needed for this identity. -/
theorem gluing_W_Q (e1 e2 k1 k2 e L1 L2 c1 c2 W1 W2 L c W : ℚ)
    (hW1 : W1 = e1 * L1 - c1) (hW2 : W2 = e2 * L2 - c2)
    (hL : L = k1 * L1 + k2 * L2 + (k1 - 1) * (k2 - 1) / 2)
    (hc : c = k1 * c1 + k2 * c2 + (k1 - 1) * (k2 - 1))
    (hW : W = e * L - c) :
    W = k1 * W1 + k2 * W2 + k1 * (e - e1) * L1 + k2 * (e - e2) * L2
      + (e - 2) * (k1 - 1) * (k2 - 1) / 2 := by
  subst hW1
  subst hW2
  subst hL
  subst hc
  subst hW
  ring

/-- The same identity with the factor `1/2` cleared, over `ℤ`. -/
theorem gluing_W_int (e1 e2 k1 k2 e L1 L2 c1 c2 W1 W2 L c W : ℤ)
    (hW1 : W1 = e1 * L1 - c1) (hW2 : W2 = e2 * L2 - c2)
    (hL : 2 * L = 2 * (k1 * L1 + k2 * L2) + (k1 - 1) * (k2 - 1))
    (hc : c = k1 * c1 + k2 * c2 + (k1 - 1) * (k2 - 1))
    (hW : W = e * L - c) :
    2 * W = 2 * (k1 * W1 + k2 * W2 + k1 * (e - e1) * L1
                 + k2 * (e - e2) * L2)
        + (e - 2) * (k1 - 1) * (k2 - 1) := by
  subst hW1
  subst hW2
  subst hc
  subst hW
  linear_combination (e : ℤ) * hL

/-- Non-negativity of the Wilf number of a gluing. -/
theorem gluing_W_nonneg (e1 e2 k1 k2 e L1 L2 c1 c2 W1 W2 L c W : ℤ)
    (hW1 : W1 = e1 * L1 - c1) (hW2 : W2 = e2 * L2 - c2)
    (hL : 2 * L = 2 * (k1 * L1 + k2 * L2) + (k1 - 1) * (k2 - 1))
    (hc : c = k1 * c1 + k2 * c2 + (k1 - 1) * (k2 - 1))
    (hW : W = e * L - c)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (he1 : e1 ≤ e) (he2 : e2 ≤ e) (he : 2 ≤ e)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hW1n : 0 ≤ W1) (hW2n : 0 ≤ W2) : 0 ≤ W := by
  have h2 := gluing_W_int e1 e2 k1 k2 e L1 L2 c1 c2 W1 W2 L c W
      hW1 hW2 hL hc hW
  have hk1' : 0 ≤ k1 := by omega
  have hk2' : 0 ≤ k2 := by omega
  have hterm1 : 0 ≤ k1 * (e - e1) * L1 := by
    exact mul_nonneg (mul_nonneg hk1' (by omega)) hL1
  have hterm2 : 0 ≤ k2 * (e - e2) * L2 := by
    exact mul_nonneg (mul_nonneg hk2' (by omega)) hL2
  have hcorr : 0 ≤ (e - 2) * (k1 - 1) * (k2 - 1) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hR : 0 ≤ 2 * (k1 * W1 + k2 * W2 + k1 * (e - e1) * L1
                 + k2 * (e - e2) * L2) + (e - 2) * (k1 - 1) * (k2 - 1) := by
    have hWsum : 0 ≤ k1 * W1 + k2 * W2 :=
      add_nonneg (mul_nonneg hk1' hW1n) (mul_nonneg hk2' hW2n)
    have hsum : 0 ≤ k1 * W1 + k2 * W2 + k1 * (e - e1) * L1
                 + k2 * (e - e2) * L2 := by linarith
    nlinarith
  omega

/-- Strict positivity: a gluing with `k1,k2 ≥ 2` and `e ≥ 3` and
nonnegative component Wilf numbers has strictly positive Wilf number. -/
theorem gluing_W_pos (e1 e2 k1 k2 e L1 L2 c1 c2 W1 W2 L c W : ℤ)
    (hW1 : W1 = e1 * L1 - c1) (hW2 : W2 = e2 * L2 - c2)
    (hL : 2 * L = 2 * (k1 * L1 + k2 * L2) + (k1 - 1) * (k2 - 1))
    (hc : c = k1 * c1 + k2 * c2 + (k1 - 1) * (k2 - 1))
    (hW : W = e * L - c)
    (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) (he1 : e1 ≤ e) (he2 : e2 ≤ e) (he : 3 ≤ e)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hW1n : 0 ≤ W1) (hW2n : 0 ≤ W2) : 0 < W := by
  have h2 := gluing_W_int e1 e2 k1 k2 e L1 L2 c1 c2 W1 W2 L c W
      hW1 hW2 hL hc hW
  have hterm1 : 0 ≤ k1 * (e - e1) * L1 := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) hL1
  have hterm2 : 0 ≤ k2 * (e - e2) * L2 := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) hL2
  have hcorr : 1 ≤ (e - 2) * (k1 - 1) * (k2 - 1) := by
    have h1 : 1 ≤ e - 2 := by omega
    have h2' : 1 ≤ k1 - 1 := by omega
    have h3 : 1 ≤ k2 - 1 := by omega
    have h12 : 1 ≤ (e - 2) * (k1 - 1) := by
      nlinarith [mul_nonneg (show 0 ≤ e - 2 - 1 by omega)
                    (show 0 ≤ k1 - 1 - 1 by omega)]
    have h123 : 1 ≤ ((e - 2) * (k1 - 1)) * (k2 - 1) := by
      nlinarith [mul_nonneg (show 0 ≤ (e - 2) * (k1 - 1) - 1 by omega)
                    (show 0 ≤ k2 - 1 - 1 by omega)]
    simpa [mul_assoc] using h123
  have hWsum : 0 ≤ k1 * W1 + k2 * W2 :=
    add_nonneg (mul_nonneg (by omega) hW1n) (mul_nonneg (by omega) hW2n)
  have hR : 1 ≤ 2 * (k1 * W1 + k2 * W2 + k1 * (e - e1) * L1
                 + k2 * (e - e2) * L2) + (e - 2) * (k1 - 1) * (k2 - 1) := by
    nlinarith [hWsum, hterm1, hterm2, hcorr]
  omega

/-- Proper gluings (`k1,k2 ≥ 2`, `e = e1+e2`): the simplified correction. -/
theorem gluing_W_proper (e1 e2 k1 k2 L1 L2 c1 c2 W1 W2 L c W : ℚ)
    (hW1 : W1 = e1 * L1 - c1) (hW2 : W2 = e2 * L2 - c2)
    (hL : L = k1 * L1 + k2 * L2 + (k1 - 1) * (k2 - 1) / 2)
    (hc : c = k1 * c1 + k2 * c2 + (k1 - 1) * (k2 - 1))
    (hW : W = (e1 + e2) * L - c) :
    W = k1 * W1 + k2 * W2 + k1 * e2 * L1 + k2 * e1 * L2
      + (e1 + e2 - 2) * (k1 - 1) * (k2 - 1) / 2 := by
  subst hW1
  subst hW2
  subst hL
  subst hc
  subst hW
  ring

/-! ## 2. Dilation -/

/-- Exact rational identity for a dilation `S = d S' + a N`, with
`U = S' + a N` and `e = e(U)`. -/
theorem dilation_W_Q (d a e LU cU WU L c W : ℚ)
    (hWU : WU = e * LU - cU)
    (hL : L = d * LU + (a - 1) * (d - 1) / 2)
    (hc : c = d * cU + (a - 1) * (d - 1))
    (hW : W = e * L - c) :
    W = d * WU + (a - 1) * (d - 1) * (e - 2) / 2 := by
  subst hWU
  subst hL
  subst hc
  subst hW
  ring

/-- The same identity with the factor `1/2` cleared, over `ℤ`. -/
theorem dilation_W_int (d a e LU cU WU L c W : ℤ)
    (hWU : WU = e * LU - cU)
    (hL : 2 * L = 2 * (d * LU) + (a - 1) * (d - 1))
    (hc : c = d * cU + (a - 1) * (d - 1))
    (hW : W = e * L - c) :
    2 * W = 2 * (d * WU) + (a - 1) * (d - 1) * (e - 2) := by
  subst hWU
  subst hc
  subst hW
  linear_combination (e : ℤ) * hL

/-- Non-negativity of a dilation when the intermediate semigroup `U`
has `W(U) ≥ 0` and `e(U) ≥ 2`. -/
theorem dilation_W_nonneg (d a e LU cU WU L c W : ℤ)
    (hWU : WU = e * LU - cU)
    (hL : 2 * L = 2 * (d * LU) + (a - 1) * (d - 1))
    (hc : c = d * cU + (a - 1) * (d - 1))
    (hW : W = e * L - c)
    (hd : 1 ≤ d) (ha : 1 ≤ a) (he : 2 ≤ e) (hWUn : 0 ≤ WU) : 0 ≤ W := by
  have h2 := dilation_W_int d a e LU cU WU L c W hWU hL hc hW
  have hcorr : 0 ≤ (a - 1) * (d - 1) * (e - 2) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hR : 0 ≤ 2 * (d * WU) + (a - 1) * (d - 1) * (e - 2) := by
    have hdW : 0 ≤ d * WU := mul_nonneg (by omega) hWUn
    nlinarith
  omega

/-- Dilation descent: if `W(S) < 0` in the case `a ∉ S'`, then the
intermediate semigroup `U = S' + aN` also has negative Wilf number. -/
theorem dilation_descent (d a e LU cU WU L c W : ℤ)
    (hWU : WU = e * LU - cU)
    (hL : 2 * L = 2 * (d * LU) + (a - 1) * (d - 1))
    (hc : c = d * cU + (a - 1) * (d - 1))
    (hW : W = e * L - c)
    (hd : 1 ≤ d) (ha : 1 ≤ a) (he : 2 ≤ e) (hWneg : W < 0) : WU < 0 := by
  have h2 := dilation_W_int d a e LU cU WU L c W hWU hL hc hW
  have hcorr : 0 ≤ (a - 1) * (d - 1) * (e - 2) := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have hdpos : 0 < d := by omega
  by_contra hcon
  have hWUn : 0 ≤ WU := by omega
  have hdW : 0 ≤ d * WU := mul_nonneg (by omega) hWUn
  nlinarith

/-- In the same dilation case, `|L(S)| > |L(U)|` whenever `d ≥ 2`
and `|L(U)| ≥ 1`. -/
theorem dilation_L_descent (d a LU L : ℤ)
    (hL : 2 * L = 2 * (d * LU) + (a - 1) * (d - 1))
    (hd : 2 ≤ d) (ha : 1 ≤ a) (hLU : 1 ≤ LU) : LU < L := by
  have h1 : 0 ≤ (a - 1) * (d - 1) := by
    exact mul_nonneg (by omega) (by omega)
  nlinarith

/-- The case `a ∈ S' \ P'`: the extra term `d |L(S')|`. -/
theorem dilation_W_ainS_notP_Q (d a e L c W L' c' W' : ℚ)
    (hW' : W' = e * L' - c')
    (hL : L = d * L' + (a - 1) * (d - 1) / 2)
    (hc : c = d * c' + (a - 1) * (d - 1))
    (hW : W = (e + 1) * L - c) :
    W = d * W' + d * L' + (a - 1) * (d - 1) * (e - 1) / 2 := by
  subst hW'
  subst hL
  subst hc
  subst hW
  ring

/-! ## 3. Finite check of the floor-sum identity -/

/-- `∑_{k=0}^{d-1} ⌊a k / d⌋ = (a-1)(d-1)/2` for coprime `a,d`,
checked by `native_decide` for `1 ≤ a,d ≤ 40`. -/
def floorSum (a d : ℕ) : ℕ :=
  ∑ k ∈ Finset.range d, (a * k) / d

example : ∀ a d : Fin 41, 1 ≤ a.val → 1 ≤ d.val →
    Nat.Coprime a.val d.val →
    2 * floorSum a.val d.val = (a.val - 1) * (d.val - 1) := by
  native_decide

/-! ## 4. Parity of `(a-1)(d-1)` for coprime `a,d` -/

theorem two_dvd_mul_pred_coprime (a d : ℕ) (h : Nat.Coprime a d) :
    2 ∣ (a - 1) * (d - 1) := by
  have hnot : ¬ (a % 2 = 0 ∧ d % 2 = 0) := by
    rintro ⟨ha, hd⟩
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd
    have h2g : 2 ∣ Nat.gcd a d := Nat.dvd_gcd h2a h2d
    rw [h.gcd_eq_one] at h2g
    omega
  have hca : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hcd : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
  rcases hca with ha | ha
  · rcases hcd with hd | hd
    · exact absurd ⟨ha, hd⟩ hnot
    · have h2 : 2 ∣ d - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right h2 (a - 1)
  · have h2 : 2 ∣ a - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact dvd_mul_of_dvd_left h2 (d - 1)

/-! ## 5. Positivity in the explicit families -/

theorem dilation_family_W_pos (k d : ℚ) (hk : 3 ≤ k) (hd : 1 ≤ d) :
    0 < (3 / 2) * ((3 * k ^ 2 - 7) * d - (k ^ 2 - 1)) := by
  have h1 : 0 ≤ 3 * k ^ 2 - 7 := by nlinarith [sq_nonneg k]
  have h2 : 0 ≤ d - 1 := by linarith
  have h3 : 0 < 2 * k ^ 2 - 6 := by nlinarith [sq_nonneg k]
  have hsplit : (3 * k ^ 2 - 7) * d - (k ^ 2 - 1)
      = (3 * k ^ 2 - 7) * (d - 1) + (2 * k ^ 2 - 6) := by ring
  have hprod : 0 ≤ (3 * k ^ 2 - 7) * (d - 1) := mul_nonneg h1 h2
  rw [hsplit]
  nlinarith

theorem gluing_family_G_W_pos (k1 k2 : ℚ) (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) :
    0 < 3 * k1 + 10 * k2 + 3 * (k1 - 1) * (k2 - 1) / 2 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ k1 - 1) (by linarith : 0 ≤ k2 - 1)]

theorem gluing_family_H_W_pos (k1 k2 : ℚ) (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2) :
    0 < 4 * k1 + 2 * k2 + 2 * (k1 - 1) * (k2 - 1) := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ k1 - 1) (by linarith : 0 ≤ k2 - 1)]

end GluingDilation

#print axioms GluingDilation.gluing_W_Q
#print axioms GluingDilation.gluing_W_int
#print axioms GluingDilation.gluing_W_nonneg
#print axioms GluingDilation.gluing_W_pos
#print axioms GluingDilation.gluing_W_proper
#print axioms GluingDilation.dilation_W_Q
#print axioms GluingDilation.dilation_W_int
#print axioms GluingDilation.dilation_W_nonneg
#print axioms GluingDilation.dilation_descent
#print axioms GluingDilation.dilation_L_descent
#print axioms GluingDilation.dilation_W_ainS_notP_Q
#print axioms GluingDilation.two_dvd_mul_pred_coprime
#print axioms GluingDilation.dilation_family_W_pos
#print axioms GluingDilation.gluing_family_G_W_pos
#print axioms GluingDilation.gluing_family_H_W_pos
