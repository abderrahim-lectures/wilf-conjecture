import NumericalSemigroup.Section5
import NumericalSemigroup.Depth5Concentrated
import NumericalSemigroup.Depth5Phi

set_option maxHeartbeats 20000

/-!
# Independent arithmetic audit of the concentrated depth-four/five proofs

This file contains no geometrical or algebraic input.  It checks the exact
polynomial identities, the four exceptional certificates, and the final
passage from the two sumset bounds and five band inequalities to the
concentrated depth-five inequality.  All casts from `Nat.choose` to the
rational binomial polynomials are proved, rather than evaluated numerically.
-/

namespace ConcentratedAudit

/-- The rational binomial polynomial at `k = 2`, including `n < 2`. -/
theorem cast_choose_two (n : ℕ) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih]
      simp only [Nat.choose_one_right]
      ring

/-- The rational binomial polynomial at `k = 3`, including `n < 3`. -/
theorem cast_choose_three (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih, cast_choose_two]
      ring

/-- The rational binomial polynomial at `k = 4`, including `n < 4`. -/
theorem cast_choose_four (n : ℕ) :
    (n.choose 4 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih, cast_choose_three]
      ring

/-- The polynomial used in `Depth5Concentrated.lean` is exactly
`C(n,4) + n(n-1)^2/2` with a negative sign. -/
theorem Phi_eq_choose_form (n : ℕ) :
    Depth5Phi.Phi (n : ℚ) =
      -(n.choose 4 : ℚ) - (n : ℚ) * ((n : ℚ) - 1)^2 / 2 := by
  rw [Depth5Phi.Phi, cast_choose_four]
  ring

/-- The two independently introduced Lean definitions of `Phi_5` agree. -/
theorem Phi_eq_phi (n : ℕ) : Depth5Phi.Phi (n : ℚ) = Depth5P4.phi n := by
  rw [Phi_eq_choose_form, Depth5P4.phi]

/-- Cast of the depth-four constant `R(k)`, with no hypothesis `3 ≤ k`. -/
theorem cast_R (k : ℕ) :
    (NumericalSemigroup.Section5.R k : ℚ) =
      3 * (k : ℚ) * ((k : ℚ) - 1) +
        (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  cases k with
  | zero => norm_num [NumericalSemigroup.Section5.R]
  | succ k =>
      simp only [NumericalSemigroup.Section5.R, Nat.add_sub_cancel]
      push_cast
      rw [cast_choose_three]
      push_cast
      ring

/-- Exact equivalence between paper equation `eq:T` and the claimed lower
bound for the expression in paper equation `eq:W0`. -/
theorem depth4_target_iff (k α2 α3 α4 C : ℚ) :
    4 * α4 ≤ 3 * k * (k - 1) + C + (2 * k - 4) * α2 + (k - 4) * α3 ↔
      -(C) ≤ 3 * k * (k - 1) + (2 * k - 4) * α2 + (k - 4) * α3 - 4 * α4 := by
  constructor <;> intro h <;> linarith

/-- The two-term sumset slack. -/
def T2 (n a b : ℚ) : ℚ := n * (n - 1) / 2 - a - b

/-- The three-term sumset slack. -/
def T3 (n c d e : ℚ) : ℚ := (n + 1) * n * (n - 1) / 6 - c - d - e

/-- The first-band degree-three Macaulay slack. -/
def T13 (n a c : ℚ) : ℚ := (n + 1) * a - 3 * c

/-- The third-band degree-three Macaulay slack. -/
def T33 (n a b c d e : ℚ) : ℚ := (n + 1) * (a + b) - 3 * (c + d + e)

/-- Paper's `n = 2` row in the small-`n` table, exactly. -/
theorem small_certificate_two (a b c d e : ℚ) :
    Depth5Phi.Qform 2 a b c d e + Depth5Phi.K 2 =
      T2 2 a b + 8 * T3 2 c d e + (2 / 3 : ℚ) * T13 2 a c + c + 3 * e := by
  simp only [Depth5Phi.Qform, Depth5Phi.K, T2, T3, T13]
  ring

/-- Paper's `n = 3` row in the small-`n` table, exactly. -/
theorem small_certificate_three (a b c d e : ℚ) :
    Depth5Phi.Qform 3 a b c d e + Depth5Phi.K 3 =
      (15 / 2 : ℚ) * T3 3 c d e + (3 / 4 : ℚ) * T13 3 a c +
        (1 / 4 : ℚ) * T33 3 a b c d e + (3 / 2 : ℚ) * c + (13 / 4 : ℚ) * e := by
  simp only [Depth5Phi.Qform, Depth5Phi.K, T3, T13, T33]
  ring

/-- Paper's `n = 4` row in the small-`n` table, exactly. -/
theorem small_certificate_four (a b c d e : ℚ) :
    Depth5Phi.Qform 4 a b c d e + Depth5Phi.K 4 =
      (67 / 10 : ℚ) * T3 4 c d e + (4 / 5 : ℚ) * T13 4 a c +
        (3 / 5 : ℚ) * T33 4 a b c d e + (19 / 10 : ℚ) * c + (7 / 2 : ℚ) * e := by
  simp only [Depth5Phi.Qform, Depth5Phi.K, T3, T13, T33]
  ring

/-- Paper's `n = 5` row in the small-`n` table, exactly. -/
theorem small_certificate_five (a b c d e : ℚ) :
    Depth5Phi.Qform 5 a b c d e + Depth5Phi.K 5 =
      (25 / 4 : ℚ) * T3 5 c d e + (1 / 12 : ℚ) * T13 5 a c +
        (5 / 6 : ℚ) * T33 5 a b c d e + (9 / 2 : ℚ) * a + (15 / 4 : ℚ) * e := by
  simp only [Depth5Phi.Qform, Depth5Phi.K, T3, T13, T33]
  ring

/-- Independent re-proof of paper equation `eq:depth5id`. -/
theorem depth5_reduction_identity (n a b c d e f g h : ℚ) :
    Depth5Phi.Fform n a b c d e f g h =
      4*n*(n-1) + Depth5Phi.Qform n a b c d e
      + ((n+3)*f-5*h)
      + (5/4 : ℚ)*((n+2)*(c+d)-4*(f+g))
      + (3/4 : ℚ)*((n+2)*c-4*f) := by
  simp only [Depth5Phi.Fform, Depth5Phi.Qform]
  ring

/-- Independent re-proof of the target polynomial identity. -/
theorem depth5_target_identity (n : ℚ) :
    4*n*(n-1) - Depth5Phi.K n = Depth5Phi.Phi n := by
  simp only [Depth5Phi.K, Depth5Phi.Phi]
  ring

/-- Independent re-proof of paper equation `eq:depth5large`. -/
theorem depth5_large_certificate (n a b c d e : ℚ) :
    Depth5Phi.Qform n a b c d e + Depth5Phi.K n =
      ((n+30)/4-9)*c + ((n+30)/4-5)*e
      + ((n+30)/4)/3*((n+1)*(a+b)-3*(c+d+e))
      + (-(2*n-5-((n+30)/4)*(n+1)/3))*(n*(n-1)/2-a-b)
      + n*a := by
  simp only [Depth5Phi.Qform, Depth5Phi.K]
  ring

/-- The large-`n` certificate proves nonnegativity directly. -/
theorem large_Q_nonneg (n a b c d e : ℚ)
    (hn : (6 : ℚ) ≤ n) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hcap : a+b ≤ n*(n-1)/2)
    (hM33 : 3*(c+d+e) ≤ (n+1)*(a+b)) :
    0 ≤ Depth5Phi.Qform n a b c d e + Depth5Phi.K n := by
  have hn0 : (0 : ℚ) ≤ n := by linarith
  have hD9 : (0 : ℚ) ≤ (n+30)/4-9 := by linarith
  have hD5 : (0 : ℚ) ≤ (n+30)/4-5 := by linarith
  have hD0 : (0 : ℚ) ≤ ((n+30)/4)/3 := by positivity
  have hmu : (0 : ℚ) ≤ -(2*n-5-((n+30)/4)*(n+1)/3) := by
    nlinarith [sq_nonneg n]
  have hcap0 : (0 : ℚ) ≤ n*(n-1)/2-a-b := by linarith
  have hM0 : (0 : ℚ) ≤ (n+1)*(a+b)-3*(c+d+e) := sub_nonneg.mpr hM33
  rw [depth5_large_certificate]
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg hD9 hc) (mul_nonneg hD5 he))
        (mul_nonneg hD0 hM0))
      (mul_nonneg hmu hcap0))
    (mul_nonneg hn0 ha)

/-- The four displayed small-`n` certificates prove nonnegativity directly;
this does not invoke `Depth5Phi.small_n_nonneg`. -/
theorem small_Q_nonneg (n a b c d e : ℚ)
    (hn : n=2 ∨ n=3 ∨ n=4 ∨ n=5)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d) (he : 0 ≤ e)
    (hcap2 : a+b ≤ n*(n-1)/2)
    (hcap3 : c+d+e ≤ (n+1)*n*(n-1)/6)
    (hM13 : 3*c ≤ (n+1)*a)
    (hM33 : 3*(c+d+e) ≤ (n+1)*(a+b)) :
    0 ≤ Depth5Phi.Qform n a b c d e + Depth5Phi.K n := by
  have hT2 : 0 ≤ T2 n a b := by simp only [T2]; linarith only [hcap2]
  have hT3 : 0 ≤ T3 n c d e := by simp only [T3]; linarith only [hcap3]
  have hT13 : 0 ≤ T13 n a c := by simp only [T13]; linarith only [hM13]
  have hT33 : 0 ≤ T33 n a b c d e := by simp only [T33]; linarith only [hM33]
  rcases hn with rfl | rfl | rfl | rfl
  · rw [small_certificate_two]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg hT2 (mul_nonneg (by norm_num) hT3))
          (mul_nonneg (by norm_num) hT13))
        hc)
      (mul_nonneg (by norm_num) he)
  · rw [small_certificate_three]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) hT3) (mul_nonneg (by norm_num) hT13))
          (mul_nonneg (by norm_num) hT33))
        (mul_nonneg (by norm_num) hc))
      (mul_nonneg (by norm_num) he)
  · rw [small_certificate_four]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) hT3) (mul_nonneg (by norm_num) hT13))
          (mul_nonneg (by norm_num) hT33))
        (mul_nonneg (by norm_num) hc))
      (mul_nonneg (by norm_num) he)
  · rw [small_certificate_five]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) hT3) (mul_nonneg (by norm_num) hT13))
          (mul_nonneg (by norm_num) hT33))
        (mul_nonneg (by norm_num) ha))
      (mul_nonneg (by norm_num) he)

/-- Rational nonnegativity of `Q+K`, with the exact natural-number sumset
and degree-three band hypotheses. -/
theorem depth5_Q_nonneg_nat (n a b c d e : ℕ) (hn2 : 2 ≤ n)
    (hcap2 : a + b ≤ n.choose 2)
    (hcap3 : c + d + e ≤ (n + 1).choose 3)
    (hM13 : 3 * c ≤ (n + 1) * a)
    (hM33 : 3 * (c + d + e) ≤ (n + 1) * (a + b)) :
    0 ≤ Depth5Phi.Qform (n : ℚ) a b c d e + Depth5Phi.K (n : ℚ) := by
  have hcap2Q : (a : ℚ) + (b : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [← cast_choose_two n]
    exact_mod_cast hcap2
  have hcap3Q : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
    calc
      (c : ℚ) + (d : ℚ) + (e : ℚ) ≤ (((n + 1).choose 3 : ℕ) : ℚ) := by
        exact_mod_cast hcap3
      _ = ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
        rw [cast_choose_three]
        push_cast
        ring
  have hM13Q : 3 * (c : ℚ) ≤ ((n : ℚ) + 1) * (a : ℚ) := by exact_mod_cast hM13
  have hM33Q : 3 * ((c : ℚ) + (d : ℚ) + (e : ℚ)) ≤
      ((n : ℚ) + 1) * ((a : ℚ) + (b : ℚ)) := by exact_mod_cast hM33
  by_cases hlarge : 6 ≤ n
  · exact large_Q_nonneg (n : ℚ) a b c d e (by exact_mod_cast hlarge)
      (by positivity) (by positivity) (by positivity) hcap2Q hM33Q
  · have hnsmall : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    have hnsmallQ : (n : ℚ)=2 ∨ (n : ℚ)=3 ∨ (n : ℚ)=4 ∨ (n : ℚ)=5 := by
      exact_mod_cast hnsmall
    exact small_Q_nonneg (n : ℚ) a b c d e hnsmallQ (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      hcap2Q hcap3Q hM13Q hM33Q

/-- The final inequality in the case `2 ≤ n`. -/
theorem depth5_Fform_lower_bound_ne_one (n a b c d e f g h : ℕ) (hn2 : 2 ≤ n)
    (hcap2 : a + b ≤ n.choose 2)
    (hcap3 : c + d + e ≤ (n + 1).choose 3)
    (hM13 : 3 * c ≤ (n + 1) * a)
    (hM14 : 4 * f ≤ (n + 2) * c)
    (hM15 : 5 * h ≤ (n + 3) * f)
    (hM24 : 4 * (f + g) ≤ (n + 2) * (c + d))
    (hM33 : 3 * (c + d + e) ≤ (n + 1) * (a + b)) :
    Depth5Phi.Phi (n : ℚ) ≤ Depth5Phi.Fform (n : ℚ) a b c d e f g h := by
  have hQ := depth5_Q_nonneg_nat n a b c d e hn2 hcap2 hcap3 hM13 hM33
  have hM14Q : 4 * (f : ℚ) ≤ ((n : ℚ) + 2) * (c : ℚ) := by exact_mod_cast hM14
  have hM15Q : 5 * (h : ℚ) ≤ ((n : ℚ) + 3) * (f : ℚ) := by exact_mod_cast hM15
  have hM24Q : 4 * ((f : ℚ) + (g : ℚ)) ≤
      ((n : ℚ) + 2) * ((c : ℚ) + (d : ℚ)) := by exact_mod_cast hM24
  rw [depth5_reduction_identity]
  have htarget := depth5_target_identity (n : ℚ)
  have hT15 : 0 ≤ ((n : ℚ) + 3) * (f : ℚ) - 5 * (h : ℚ) := by
    linarith only [hM15Q]
  have hT24 : 0 ≤ ((n : ℚ) + 2) * ((c : ℚ) + (d : ℚ)) -
      4 * ((f : ℚ) + (g : ℚ)) := by
    linarith only [hM24Q]
  have hT14 : 0 ≤ ((n : ℚ) + 2) * (c : ℚ) - 4 * (f : ℚ) := by
    linarith only [hM14Q]
  linarith only [htarget, hQ, hT15, hT24, hT14]

/-- The final inequality at `n=1`; the hypotheses force all eight stratum
variables to vanish. -/
theorem depth5_Fform_lower_bound_one (a b c d e f g h : ℕ)
    (hcap2 : a + b ≤ (1 : ℕ).choose 2)
    (hcap3 : c + d + e ≤ (1 + 1).choose 3)
    (hM13 : 3 * c ≤ (1 + 1) * a)
    (hM14 : 4 * f ≤ (1 + 2) * c)
    (hM15 : 5 * h ≤ (1 + 3) * f)
    (hM24 : 4 * (f + g) ≤ (1 + 2) * (c + d))
    (hM33 : 3 * (c + d + e) ≤ (1 + 1) * (a + b)) :
    Depth5Phi.Phi ((1 : ℕ) : ℚ) ≤
      Depth5Phi.Fform ((1 : ℕ) : ℚ) a b c d e f g h := by
  norm_num [Nat.choose] at hcap2 hcap3 hM13 hM14 hM15 hM24 hM33
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  have hd : d = 0 := by omega
  have he : e = 0 := by omega
  have hf : f = 0 := by omega
  have hg : g = 0 := by omega
  have hh : h = 0 := by omega
  subst a; subst b; subst c; subst d; subst e; subst f; subst g; subst h
  norm_num [Depth5Phi.Phi, Depth5Phi.Fform]

/-- Final arithmetic form of the concentrated depth-five theorem.  The
hypotheses are precisely the two sumset bounds in `eq:depth5sums` and the
five Macaulay band inequalities in `eq:depth5mac1`/`eq:depth5mac2`.  No
nonnegativity hypotheses on `a,...,h` are needed: they are natural numbers.
The case `n = 1` is included. -/
theorem concentrated_bound_of_sumset_and_band_inequalities
    (n a b c d e f g h : ℕ) (hn : 1 ≤ n)
    (hcap2 : a + b ≤ n.choose 2)
    (hcap3 : c + d + e ≤ (n + 1).choose 3)
    (hM13 : 3 * c ≤ (n + 1) * a)
    (hM14 : 4 * f ≤ (n + 2) * c)
    (hM15 : 5 * h ≤ (n + 3) * f)
    (hM24 : 4 * (f + g) ≤ (n + 2) * (c + d))
    (hM33 : 3 * (c + d + e) ≤ (n + 1) * (a + b)) :
    Depth5Phi.Phi (n : ℚ) ≤
      Depth5Phi.Fform (n : ℚ) a b c d e f g h := by
  by_cases hn1 : n = 1
  · subst n
    exact depth5_Fform_lower_bound_one a b c d e f g h
      hcap2 hcap3 hM13 hM14 hM15 hM24 hM33
  · exact depth5_Fform_lower_bound_ne_one n a b c d e f g h (by omega)
      hcap2 hcap3 hM13 hM14 hM15 hM24 hM33

#print axioms ConcentratedAudit.cast_choose_four
#print axioms ConcentratedAudit.Phi_eq_phi
#print axioms ConcentratedAudit.depth5_reduction_identity
#print axioms ConcentratedAudit.depth5_large_certificate
#print axioms ConcentratedAudit.large_Q_nonneg
#print axioms ConcentratedAudit.small_Q_nonneg
#print axioms ConcentratedAudit.small_certificate_two
#print axioms ConcentratedAudit.small_certificate_three
#print axioms ConcentratedAudit.small_certificate_four
#print axioms ConcentratedAudit.small_certificate_five
#print axioms ConcentratedAudit.concentrated_bound_of_sumset_and_band_inequalities

end ConcentratedAudit
