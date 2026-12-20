import NumericalSemigroup.NSBridge
import NumericalSemigroup.Depth5Phi
import NumericalSemigroup.Depth5Concentrated

open scoped BigOperators

namespace NumericalSemigroup
namespace TauCetiPath

open AddSubmonoid

variable (S : AddSubmonoid ℕ)

/-- Concentration in the first level, in the paper's form
`P ∩ L = {m} ∪ X₁`. -/
def IsConcentrated (S : AddSubmonoid ℕ) : Prop :=
  Pleft S = insert (mult S) (Xlevel S 1)

lemma mult_not_mem_Xlevel_one (hS : S.IsNumericalSemigroup) :
    mult S ∉ Xlevel S 1 := by
  intro hm
  have hap := ((mem_Xlevel' S hS).1 hm).1
  rw [mem_aperySet] at hap
  exact hap.2 0 S.zero_mem (by simp)

lemma nLeft_eq_alpha_one_add_one (hS : S.IsNumericalSemigroup)
    (hq : 1 < q S) (hconc : IsConcentrated S) :
    nLeft S = alpha S 1 + 1 := by
  unfold nLeft
  rw [hconc, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S hS),
    alpha_of_lt S hq]

lemma nLeft_pos_of_concentrated (hS : S.IsNumericalSemigroup)
    (hq : 1 < q S) (hconc : IsConcentrated S) : 0 < nLeft S := by
  rw [nLeft_eq_alpha_one_add_one S hS hq hconc]
  omega

/-- Depth-four `d₄` on the actual `TauCetiPath.dq` used by `W0`. -/
theorem q4_dq (hS : S.IsNumericalSemigroup) (hq : q S = 4)
    (hconc : IsConcentrated S) :
    dq S = nLeft S + alpha S 2 + alpha S 3 + alpha S 4 := by
  have hdq := proposition_4_5_dq S hS (by omega : 2 ≤ q S)
  rw [dqT_eq_dq S, hq] at hdq
  have h0 := alpha_zero S hS (by omega : 1 ≤ q S)
  have h1 := nLeft_eq_alpha_one_add_one S hS (by omega : 1 < q S) hconc
  norm_num [Finset.sum_range_succ] at hdq
  omega

/-- Depth-four left-part cardinality in terms of `n = |P ∩ L|` and the
Apéry profile. -/
theorem q4_L_card (hS : S.IsNumericalSemigroup) (hq : q S = 4)
    (hconc : IsConcentrated S) :
    (L S).card = 1 + 3 * nLeft S + 2 * alpha S 2 + alpha S 3 := by
  have hL := proposition_4_5_L_card S hS (by omega : 2 ≤ q S)
  rw [hq] at hL
  have h0 := alpha_zero S hS (by omega : 1 ≤ q S)
  have h1 := nLeft_eq_alpha_one_add_one S hS (by omega : 1 < q S) hconc
  norm_num [Finset.sum_range_succ] at hL
  omega

/-- Paper equation `eq:W0`, with `W0` and `rho` on the Mathlib/TauCeti base. -/
theorem q4_W0_sub_rho (hS : S.IsNumericalSemigroup) (hq : q S = 4)
    (hconc : IsConcentrated S) :
    W0 S - (rho S : ℤ) =
      3 * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) +
        (2 * (nLeft S : ℤ) - 4) * (alpha S 2 : ℤ) +
        ((nLeft S : ℤ) - 4) * (alpha S 3 : ℤ) -
        4 * (alpha S 4 : ℤ) := by
  have hdq := q4_dq S hS hq hconc
  have hL := q4_L_card S hS hq hconc
  unfold W0
  change (nLeft S : ℤ) * ((L S).card : ℤ) -
    (q S : ℤ) * (dq S : ℤ) + (rho S : ℤ) - (rho S : ℤ) = _
  rw [hq, hdq, hL]
  push_cast
  ring

/-- Depth-five `d₅` on the actual `TauCetiPath.dq` used by `W0`. -/
theorem q5_dq (hS : S.IsNumericalSemigroup) (hq : q S = 5)
    (hconc : IsConcentrated S) :
    dq S = nLeft S + alpha S 2 + alpha S 3 + alpha S 4 + alpha S 5 := by
  have hdq := proposition_4_5_dq S hS (by omega : 2 ≤ q S)
  rw [dqT_eq_dq S, hq] at hdq
  have h0 := alpha_zero S hS (by omega : 1 ≤ q S)
  have h1 := nLeft_eq_alpha_one_add_one S hS (by omega : 1 < q S) hconc
  norm_num [Finset.sum_range_succ] at hdq
  omega

/-- The correct general depth-five left-part formula.  In particular the
coefficients of `α₂,α₃,α₄` are `3,2,1`, not `2,1,0`. -/
theorem q5_L_card (hS : S.IsNumericalSemigroup) (hq : q S = 5)
    (hconc : IsConcentrated S) :
    (L S).card = 1 + 4 * nLeft S + 3 * alpha S 2 + 2 * alpha S 3 + alpha S 4 := by
  have hL := proposition_4_5_L_card S hS (by omega : 2 ≤ q S)
  rw [hq] at hL
  have h0 := alpha_zero S hS (by omega : 1 ≤ q S)
  have h1 := nLeft_eq_alpha_one_add_one S hS (by omega : 1 < q S) hconc
  norm_num [Finset.sum_range_succ] at hL
  omega

/-- Paper equation `eq:depth5F` in the four Apéry counts. -/
theorem q5_W0_sub_rho (hS : S.IsNumericalSemigroup) (hq : q S = 5)
    (hconc : IsConcentrated S) :
    W0 S - (rho S : ℤ) =
      4 * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) +
        (3 * (nLeft S : ℤ) - 5) * (alpha S 2 : ℤ) +
        (2 * (nLeft S : ℤ) - 5) * (alpha S 3 : ℤ) +
        ((nLeft S : ℤ) - 5) * (alpha S 4 : ℤ) -
        5 * (alpha S 5 : ℤ) := by
  have hdq := q5_dq S hS hq hconc
  have hL := q5_L_card S hS hq hconc
  unfold W0
  change (nLeft S : ℤ) * ((L S).card : ℤ) -
    (q S : ℤ) * (dq S : ℤ) + (rho S : ℤ) - (rho S : ℤ) = _
  rw [hq, hdq, hL]
  push_cast
  ring

/-- `R(k) = 3k(k-1) + C(k,3)`, isolated here so this file need not depend on
the older `NS` development. -/
def concentratedR (k : ℕ) : ℕ := 3 * k * (k - 1) + k.choose 3

/-- **Theorem C, theorem-facing reduction.**  The paper's inequality `eq:T`
for the actual Apéry counts implies its `W0-rho` conclusion on TauCeti. -/
theorem q4_theorem_C_of_macaulay (hS : S.IsNumericalSemigroup) (hq : q S = 4)
    (hconc : IsConcentrated S) (hk : 4 ≤ nLeft S)
    (hM : 4 * (alpha S 4 : ℤ) ≤ (concentratedR (nLeft S) : ℤ) +
      (2 * (nLeft S : ℤ) - 4) * (alpha S 2 : ℤ) +
      ((nLeft S : ℤ) - 4) * (alpha S 3 : ℤ)) :
    -((nLeft S).choose 3 : ℤ) ≤ W0 S - (rho S : ℤ) := by
  have hR : (concentratedR (nLeft S) : ℤ) =
      3 * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) + ((nLeft S).choose 3 : ℤ) := by
    unfold concentratedR
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ nLeft S)]
    norm_num
  rw [hR] at hM
  rw [q4_W0_sub_rho S hS hq hconc]
  linarith

/-- Equation `eq:depth5F` in the eight exact-representation strata. -/
theorem q5_W0_sub_rho_strata (hS : S.IsNumericalSemigroup) (hq : q S = 5)
    (hconc : IsConcentrated S) {a b c d e f g h : ℕ}
    (h2 : alpha S 2 = a) (h3 : alpha S 3 = b + c)
    (h4 : alpha S 4 = d + f) (h5 : alpha S 5 = e + g + h) :
    W0 S - (rho S : ℤ) =
      4 * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) +
        (3 * (nLeft S : ℤ) - 5) * (a : ℤ) +
        (2 * (nLeft S : ℤ) - 5) * ((b : ℤ) + (c : ℤ)) +
        ((nLeft S : ℤ) - 5) * ((d : ℤ) + (f : ℤ)) -
        5 * ((e : ℤ) + (g : ℤ) + (h : ℤ)) := by
  rw [q5_W0_sub_rho S hS hq hconc, h2, h3, h4, h5]
  push_cast
  ring

/-- The same identity after casting to the field used by the existing
`Depth5Concentrated` arithmetic certificates. -/
theorem q5_W0_sub_rho_Fform (hS : S.IsNumericalSemigroup) (hq : q S = 5)
    (hconc : IsConcentrated S) {a b c d e f g h : ℕ}
    (h2 : alpha S 2 = a) (h3 : alpha S 3 = b + c)
    (h4 : alpha S 4 = d + f) (h5 : alpha S 5 = e + g + h) :
    ((W0 S - (rho S : ℤ) : ℤ) : ℚ) =
      Depth5Phi.Fform (nLeft S : ℚ) (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ)
        (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) := by
  have h := q5_W0_sub_rho_strata S hS hq hconc h2 h3 h4 h5
  simp only [Depth5Phi.Fform]
  exact_mod_cast h

/-- The rational binomial coefficient `C(n,4)` in its polynomial form. -/
lemma natCast_choose_four (n : ℕ) :
    (n.choose 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) *
      ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [Nat.choose]
  · have hn4 : 4 ≤ n := by omega
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rw [Nat.cast_div (Nat.factorial_dvd_descFactorial n 4)
      (by norm_num [Nat.factorial] : (Nat.factorial 4 : ℚ) ≠ 0)]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
      Nat.cast_one, Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_ofNat]
    norm_num [Nat.factorial]
    ring

/-- The two definitions of `Phi_5` already present in the project agree. -/
lemma phi_eq_Phi (n : ℕ) : Depth5P4.phi n = Depth5Phi.Phi (n : ℚ) := by
  rw [Depth5P4.phi, Depth5Phi.Phi, natCast_choose_four]
  ring

/-- Pure arithmetic endpoint for the depth-five proof.  Its hypotheses are
exactly the two sumset bounds and five band-Macaulay inequalities of Section
10. -/
theorem depth5_arithmetic_endpoint (n : ℤ) (a b c d e f g h : ℚ)
    (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e)
    (hcap2 : a + b ≤ (n : ℚ) * ((n : ℚ) - 1) / 2)
    (hcap3 : c + d + e ≤ ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6)
    (hM13 : 3 * c ≤ ((n : ℚ) + 1) * a)
    (hM14 : 4 * f ≤ ((n : ℚ) + 2) * c)
    (hM15 : 5 * h ≤ ((n : ℚ) + 3) * f)
    (hM24 : 4 * (f + g) ≤ ((n : ℚ) + 2) * (c + d))
    (hM33 : 3 * (c + d + e) ≤ ((n : ℚ) + 1) * (a + b)) :
    Depth5Phi.Phi (n : ℚ) ≤ Depth5Phi.Fform (n : ℚ) a b c d e f g h := by
  have hQ := Depth5Phi.integer_cases_nonneg n a b c d e hn ha hb hc hd he
    hcap2 hcap3 hM13 hM33
  have hT15 : 0 ≤ ((n : ℚ) + 3) * f - 5 * h := by linarith
  have hT24 : 0 ≤ ((n : ℚ) + 2) * (c + d) - 4 * (f + g) := by linarith
  have hT14 : 0 ≤ ((n : ℚ) + 2) * c - 4 * f := by linarith
  rw [Depth5Phi.reduction_identity]
  have htarget := Depth5Phi.target_identity (n : ℚ)
  linarith

/-- Concentrated depth-five theorem for `n ≥ 2`, conditional only on the
Section 10 strata identities and numerical band/sumset bounds. -/
theorem q5_concentrated_of_band_bounds (hS : S.IsNumericalSemigroup)
    (hq : q S = 5) (hconc : IsConcentrated S) {a b c d e f g h : ℕ}
    (h2 : alpha S 2 = a) (h3 : alpha S 3 = b + c)
    (h4 : alpha S 4 = d + f) (h5 : alpha S 5 = e + g + h)
    (hn : 2 ≤ nLeft S)
    (hcap2 : (a : ℚ) + (b : ℚ) ≤
      (nLeft S : ℚ) * ((nLeft S : ℚ) - 1) / 2)
    (hcap3 : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤
      ((nLeft S : ℚ) + 1) * (nLeft S : ℚ) * ((nLeft S : ℚ) - 1) / 6)
    (hM13 : 3 * (c : ℚ) ≤ ((nLeft S : ℚ) + 1) * (a : ℚ))
    (hM14 : 4 * (f : ℚ) ≤ ((nLeft S : ℚ) + 2) * (c : ℚ))
    (hM15 : 5 * (h : ℚ) ≤ ((nLeft S : ℚ) + 3) * (f : ℚ))
    (hM24 : 4 * ((f : ℚ) + (g : ℚ)) ≤
      ((nLeft S : ℚ) + 2) * ((c : ℚ) + (d : ℚ)))
    (hM33 : 3 * ((c : ℚ) + (d : ℚ) + (e : ℚ)) ≤
      ((nLeft S : ℚ) + 1) * ((a : ℚ) + (b : ℚ))) :
    ((Depth5P4.phi (nLeft S) : ℚ) ≤ ((W0 S - (rho S : ℤ) : ℤ) : ℚ)) := by
  rw [phi_eq_Phi, q5_W0_sub_rho_Fform S hS hq hconc h2 h3 h4 h5]
  exact depth5_arithmetic_endpoint (nLeft S : ℤ) (a : ℚ) (b : ℚ) (c : ℚ)
    (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (by exact_mod_cast hn)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hcap2 hcap3 hM13 hM14 hM15 hM24 hM33

/-- Concentrated depth-five theorem for every `n`, conditional only on the
Section 10 strata identities and numerical band/sumset bounds.  At `n = 1`
those bounds themselves force all eight strata to vanish. -/
theorem q5_concentrated_of_band_bounds_all (hS : S.IsNumericalSemigroup)
    (hq : q S = 5) (hconc : IsConcentrated S) {a b c d e f g h : ℕ}
    (h2 : alpha S 2 = a) (h3 : alpha S 3 = b + c)
    (h4 : alpha S 4 = d + f) (h5 : alpha S 5 = e + g + h)
    (hcap2 : (a : ℚ) + (b : ℚ) ≤
      (nLeft S : ℚ) * ((nLeft S : ℚ) - 1) / 2)
    (hcap3 : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤
      ((nLeft S : ℚ) + 1) * (nLeft S : ℚ) * ((nLeft S : ℚ) - 1) / 6)
    (hM13 : 3 * (c : ℚ) ≤ ((nLeft S : ℚ) + 1) * (a : ℚ))
    (hM14 : 4 * (f : ℚ) ≤ ((nLeft S : ℚ) + 2) * (c : ℚ))
    (hM15 : 5 * (h : ℚ) ≤ ((nLeft S : ℚ) + 3) * (f : ℚ))
    (hM24 : 4 * ((f : ℚ) + (g : ℚ)) ≤
      ((nLeft S : ℚ) + 2) * ((c : ℚ) + (d : ℚ)))
    (hM33 : 3 * ((c : ℚ) + (d : ℚ) + (e : ℚ)) ≤
      ((nLeft S : ℚ) + 1) * ((a : ℚ) + (b : ℚ))) :
    ((Depth5P4.phi (nLeft S) : ℚ) ≤ ((W0 S - (rho S : ℤ) : ℤ) : ℚ)) := by
  by_cases hn : 2 ≤ nLeft S
  · exact q5_concentrated_of_band_bounds S hS hq hconc h2 h3 h4 h5 hn
      hcap2 hcap3 hM13 hM14 hM15 hM24 hM33
  · have hnpos := nLeft_pos_of_concentrated S hS (by omega : 1 < q S) hconc
    have hn1 : nLeft S = 1 := by omega
    have hc2 := hcap2
    have hc3 := hcap3
    have h14 := hM14
    have h15 := hM15
    have h24 := hM24
    rw [hn1] at hc2 hc3 h14 h15 h24
    norm_num at hc2 hc3 h14 h15 h24
    have ha0 : (a : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (b : ℚ) := by positivity
      linarith
    have hb0 : (b : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (a : ℚ) := by positivity
      linarith
    have hc0 : (c : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (d : ℚ) := by positivity
      have : (0 : ℚ) ≤ (e : ℚ) := by positivity
      linarith
    have hd0 : (d : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (c : ℚ) := by positivity
      have : (0 : ℚ) ≤ (e : ℚ) := by positivity
      linarith
    have he0 : (e : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (c : ℚ) := by positivity
      have : (0 : ℚ) ≤ (d : ℚ) := by positivity
      linarith
    rw [hc0] at h14
    norm_num at h14
    have hf0 : (f : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (f : ℚ) := by positivity
      linarith
    rw [hf0] at h15
    norm_num at h15
    have hh0 : (h : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (h : ℚ) := by positivity
      linarith
    rw [hf0, hc0, hd0] at h24
    norm_num at h24
    have hg0 : (g : ℚ) = 0 := by
      have : (0 : ℚ) ≤ (g : ℚ) := by positivity
      linarith
    have ha : a = 0 := by exact_mod_cast ha0
    have hb : b = 0 := by exact_mod_cast hb0
    have hc : c = 0 := by exact_mod_cast hc0
    have hd : d = 0 := by exact_mod_cast hd0
    have he : e = 0 := by exact_mod_cast he0
    have hf : f = 0 := by exact_mod_cast hf0
    have hg : g = 0 := by exact_mod_cast hg0
    have hh : h = 0 := by exact_mod_cast hh0
    rw [phi_eq_Phi, q5_W0_sub_rho_Fform S hS hq hconc h2 h3 h4 h5]
    rw [hn1, ha, hb, hc, hd, he, hf, hg, hh]
    norm_num [Depth5Phi.Phi, Depth5Phi.Fform]

#print axioms dqT_eq_dq
#print axioms q4_W0_sub_rho
#print axioms q4_theorem_C_of_macaulay
#print axioms q5_W0_sub_rho
#print axioms q5_W0_sub_rho_Fform
#print axioms phi_eq_Phi
#print axioms depth5_arithmetic_endpoint
#print axioms q5_concentrated_of_band_bounds_all

end TauCetiPath
end NumericalSemigroup
