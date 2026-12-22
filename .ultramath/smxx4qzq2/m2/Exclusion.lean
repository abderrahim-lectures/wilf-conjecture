import PartnerBound
import Mathlib

/-!
# Dominance-failing partner-bound exclusion (Lemma 3.2.6)

Building on `PartnerBound.partner_bound`, this file proves the arithmetic
upper bound `partnerBound ≤ 13` for admissible Kunz vectors with
`q ≥ 41`, `|L| ∈ {2,3,4}`, `Δ ≤ 2q+1`, and dominance failing
(`A_2 ≤ 2 A_1 + 2`).  Consequently no admissible vector with `D ≥ 14`
lies in this parameter range.
-/

namespace PartnerBound

open CarryKunz
open scoped BigOperators

variable {m q rho : ℕ} {x : ℕ → ℕ}

/-- Total deficit `Δ = ∑_{r=1}^{m-1} d_r`. -/
noncomputable def Delta (m q rho : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (m - 1), deficit m q rho x i

/-- Decomposition of `Δ` into the large-deficit sum and the rest. -/
lemma Delta_eq_sum_L_add_sigma (h : Admissible m q rho x) :
    Delta m q rho x =
      (∑ u ∈ Lset m q rho x, deficit m q rho x u) + sigmaSum m q rho x := by
  classical
  have hm := adm_hm h
  have hUnion : Lset m q rho x ∪ Rest m q rho x = Finset.Icc 1 (m - 1) := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hL | hR
      · have := (mem_Lset).mp hL
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · have := (mem_Rest).mp hR
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · intro hi
      have hi' := Finset.mem_Icc.mp hi
      by_cases hL : i ∈ Lset m q rho x
      · exact Finset.mem_union_left _ hL
      · apply Finset.mem_union_right
        exact (mem_Rest).mpr ⟨hi'.1, by omega, hL⟩
  have hDisj : Disjoint (Lset m q rho x) (Rest m q rho x) := by
    rw [Finset.disjoint_left]
    intro a haL haR
    exact (mem_Rest.mp haR).2.2 haL
  unfold Delta sigmaSum
  rw [← hUnion, Finset.sum_union hDisj]

/-- On the large-deficit set, `d_u = q - A_u`. -/
lemma sum_L_deficit_eq (h : Admissible m q rho x) :
    (∑ u ∈ Lset m q rho x, deficit m q rho x u) =
      (Lset m q rho x).card * q - ∑ u ∈ Lset m q rho x, Acoef m rho x u := by
  classical
  have hpoint : ∀ u ∈ Lset m q rho x,
      deficit m q rho x u = q - Acoef m rho x u := by
    intro u hu
    have hu' := (mem_Lset).mp hu
    have := deficit_add_lev h hu'.2.1
    unfold Acoef
    omega
  calc (∑ u ∈ Lset m q rho x, deficit m q rho x u)
      = ∑ u ∈ Lset m q rho x, (q - Acoef m rho x u) := by
          apply Finset.sum_congr rfl; exact hpoint
    _ = ∑ _u ∈ Lset m q rho x, q - ∑ u ∈ Lset m q rho x, Acoef m rho x u := by
          rw [Finset.sum_tsub_distrib]
          intro u hu
          exact Acoef_le_q h ((mem_Lset).mp hu).2.1
    _ = (Lset m q rho x).card * q - ∑ u ∈ Lset m q rho x, Acoef m rho x u := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Every `A_u` on the large-deficit set satisfies `2 A_u ≤ q+1`. -/
lemma Acoef_le_half (h : Admissible m q rho x) {u : ℕ}
    (hu : u ∈ Lset m q rho x) :
    2 * Acoef m rho x u ≤ q + 1 := by
  have hu' := (mem_Lset).mp hu
  have hdu := deficit_add_lev h hu'.2.1
  unfold Acoef
  omega

/-- Every `A_u` on the large-deficit set is at least 1. -/
lemma Acoef_pos (h : Admissible m q rho x) {u : ℕ}
    (hu : u ∈ Lset m q rho x) :
    1 ≤ Acoef m rho x u := by
  have hu' := (mem_Lset).mp hu
  exact Acoef_ge_one h hu'.1 hu'.2.1

/-- The cardinality of the large-deficit set is at most 4. -/
lemma L_card_le_four (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 1) :
    (Lset m q rho x).card ≤ 4 := by
  classical
  by_contra hgt
  have hk5 : 5 ≤ (Lset m q rho x).card := by omega
  have hsum1 : ∑ u ∈ Lset m q rho x, (q - 1) ≤
      ∑ u ∈ Lset m q rho x, (2 * deficit m q rho x u) := by
    apply Finset.sum_le_sum
    intro u hu
    exact ((mem_Lset).mp hu).2.2
  have hsum_const : ∑ u ∈ Lset m q rho x, (q - 1) =
      (Lset m q rho x).card * (q - 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ u ∈ Lset m q rho x, (2 * deficit m q rho x u) =
      2 * ∑ u ∈ Lset m q rho x, deficit m q rho x u := by
    rw [Finset.mul_sum]
  have hsplit := Delta_eq_sum_L_add_sigma h
  have hpart : ∑ u ∈ Lset m q rho x, deficit m q rho x u ≤ Delta m q rho x := by
    omega
  rw [hsum_const, hsum2] at hsum1
  have hkq : 5 * (q - 1) ≤ (Lset m q rho x).card * (q - 1) :=
    Nat.mul_le_mul_right (q - 1) hk5
  have h1 : (Lset m q rho x).card * (q - 1) ≤ 2 * Delta m q rho x :=
    le_trans hsum1 (Nat.mul_le_mul_left 2 hpart)
  have h2 : 5 * (q - 1) ≤ 2 * Delta m q rho x := le_trans hkq h1
  have h3 : 2 * Delta m q rho x ≤ 2 * (2 * q + 1) :=
    Nat.mul_le_mul_left 2 hDelta
  omega

/-- Every `A_u` on the large-deficit set is at most `(q+1)/2`. -/
lemma Acoef_le_half_div (h : Admissible m q rho x) {u : ℕ}
    (hu : u ∈ Lset m q rho x) :
    Acoef m rho x u ≤ (q + 1) / 2 := by
  have hhalf := Acoef_le_half h hu
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  omega

lemma sum_L_Acoef_le (h : Admissible m q rho x) :
    (∑ u ∈ Lset m q rho x, Acoef m rho x u) ≤
      (Lset m q rho x).card * ((q + 1) / 2) := by
  calc (∑ u ∈ Lset m q rho x, Acoef m rho x u)
      ≤ ∑ _u ∈ Lset m q rho x, ((q + 1) / 2) := by
          apply Finset.sum_le_sum
          intro u hu
          exact Acoef_le_half_div h hu
    _ = (Lset m q rho x).card * ((q + 1) / 2) := by
          rw [Finset.sum_const, smul_eq_mul]

lemma sum_L_Acoef_le_card_mul_q (h : Admissible m q rho x) :
    (∑ u ∈ Lset m q rho x, Acoef m rho x u) ≤
      (Lset m q rho x).card * q := by
  calc (∑ u ∈ Lset m q rho x, Acoef m rho x u)
      ≤ ∑ _u ∈ Lset m q rho x, q := by
          apply Finset.sum_le_sum
          intro u hu
          exact Acoef_le_q h ((mem_Lset).mp hu).2.1
    _ = (Lset m q rho x).card * q := by
          rw [Finset.sum_const, smul_eq_mul]

/-- The deficit identity rewritten as a relation between `k = |L|`, the sum
of the `A_u`, and `σ`. -/
lemma sigma_relation (h : Admissible m q rho x)
    (hDelta : Delta m q rho x ≤ 2 * q + 1) :
    (Lset m q rho x).card * q + sigmaSum m q rho x ≤
      (∑ u ∈ Lset m q rho x, Acoef m rho x u) + 2 * q + 1 := by
  have hsplit := Delta_eq_sum_L_add_sigma h
  have hsumL := sum_L_deficit_eq h
  have hSAle := sum_L_Acoef_le_card_mul_q h
  omega

/-- Case `k = 4` of Lemma 3.2.6: the partner bound is at most `10`. -/
lemma partnerBound_le_card_four (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 1)
    (hk : (Lset m q rho x).card = 4) :
    partnerBound m q rho x ≤ 13 := by
  classical
  set L := Lset m q rho x with hL
  set SA := ∑ u ∈ L, Acoef m rho x u with hSA
  set sig := sigmaSum m q rho x with hsig
  set c := (q + 1) / 2 with hc
  have h2c : 2 * c ≤ q + 1 := by
    rw [hc]
    simpa [Nat.mul_comm] using Nat.mul_div_le (q + 1) 2
  have hSAle : SA ≤ 4 * c := by
    have := sum_L_Acoef_le (m := m) (q := q) (rho := rho) (x := x) h
    rw [hk] at this
    simpa [L, SA, hL, hc] using this
  have hrel0 := sigma_relation h hDelta
  have hrel : 4 * q + sig ≤ SA + 2 * q + 1 := by
    simpa [L, SA, sig, hL, hsig, hk] using hrel0
  have hs : sig ≤ 3 := by
    have h4c : 4 * c ≤ 2 * q + 2 := by omega
    omega
  have hSA_low : 2 * q - 1 ≤ SA := by omega
  -- For every u∈L, A_u ≥ 5.
  have hAlarge : ∀ u ∈ L, 5 ≤ Acoef m rho x u := by
    intro u hu
    have herase_card : (L.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu, hk]
    have hsum_erase : ∑ w ∈ L.erase u, Acoef m rho x w ≤ 3 * c := by
      calc ∑ w ∈ L.erase u, Acoef m rho x w
          ≤ ∑ _w ∈ L.erase u, c := by
              apply Finset.sum_le_sum
              intro w hw
              exact Acoef_le_half_div h (Finset.mem_of_mem_erase hw)
        _ = (L.erase u).card * c := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * c := by rw [herase_card]
    have hsplitA : SA = Acoef m rho x u + ∑ w ∈ L.erase u, Acoef m rho x w := by
      dsimp [SA]
      rw [← Finset.sum_erase_add (s := L) (f := fun w => Acoef m rho x w) (a := u) hu]
      exact Nat.add_comm _ _
    rw [hsplitA] at hSA_low
    omega
  have hterms : ∀ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) = 0 := by
    intro u hu
    have hAu := hAlarge u hu
    have hAu5 : 5 ≤ lev m rho x u := by simpa [Acoef] using hAu
    have hAu_ne : lev m rho x u ≠ 1 := by omega
    rw [if_neg hAu_ne]
    apply Nat.div_eq_of_lt
    omega
  have hsumzero : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) = 0 :=
    Finset.sum_eq_zero hterms
  have hsumzero' : ∑ u ∈ Lset m q rho x,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) = 0 := by
    simpa [L, hL] using hsumzero
  unfold partnerBound
  dsimp only
  rw [hsumzero', hk]
  decide

/-- If `a < 3*b` and `b > 0` then `a / b ≤ 2`. -/
lemma div_le_two_of_lt_three_mul {a b : ℕ} (hb : 0 < b) (h : a < 3 * b) :
    a / b ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ a / b := by omega
  have hmul : 3 * b ≤ (a / b) * b := Nat.mul_le_mul_right b h3
  have hdiv : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  omega

/-- Sum bound for `|L| = 3` under dominance failure: with `u0` the minimum
and `v0` another large endpoint satisfying `A_{v0} ≤ 2 A_{u0}+2`,
`S_A ≤ 3 A_{u0} + 2 + (q+1)/2`. -/
lemma sum_L_le_card_three_dom (h : Admissible m q rho x)
    (hk : (Lset m q rho x).card = 3)
    {u0 v0 : ℕ} (hu0 : u0 ∈ Lset m q rho x) (hv0 : v0 ∈ Lset m q rho x)
    (huv : u0 ≠ v0) (hdomv : Acoef m rho x v0 ≤ 2 * Acoef m rho x u0 + 2) :
    (∑ u ∈ Lset m q rho x, Acoef m rho x u) ≤
      3 * Acoef m rho x u0 + 2 + (q + 1) / 2 := by
  classical
  set L := Lset m q rho x with hL
  set f : ℕ → ℕ := fun w => Acoef m rho x w with hf
  have hv0_erase : v0 ∈ L.erase u0 := by
    rw [Finset.mem_erase]
    exact ⟨huv.symm, hv0⟩
  have herase1 : (L.erase u0).card = 2 := by
    rw [Finset.card_erase_of_mem hu0, hk]
  have herase2 : ((L.erase u0).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_erase, herase1]
  have hrest_le : ∑ w ∈ (L.erase u0).erase v0, f w ≤ (q + 1) / 2 := by
    calc ∑ w ∈ (L.erase u0).erase v0, f w
        ≤ ∑ _w ∈ (L.erase u0).erase v0, ((q + 1) / 2) := by
            apply Finset.sum_le_sum
            intro w hw
            have hwL : w ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
            exact Acoef_le_half_div h hwL
      _ = ((L.erase u0).erase v0).card * ((q + 1) / 2) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (q + 1) / 2 := by rw [herase2, one_mul]
  have hsum1 := Finset.sum_erase_add (s := L) (f := f) (a := u0) hu0
  have hsum2 := Finset.sum_erase_add (s := L.erase u0) (f := f) (a := v0) hv0_erase
  have hSA : ∑ w ∈ L, f w = f u0 + f v0 +
      ∑ w ∈ (L.erase u0).erase v0, f w := by
    omega
  have hfv0 : f v0 ≤ 2 * f u0 + 2 := by simpa [f] using hdomv
  have hfu0 : f u0 = Acoef m rho x u0 := rfl
  have hfv0' : f v0 = Acoef m rho x v0 := rfl
  simp only [f] at hSA hfv0 hrest_le ⊢
  rw [hSA]
  omega

/-- Case `k = 3` of Lemma 3.2.6: the partner bound is at most `12`. -/
lemma partnerBound_le_card_three (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 1)
    (hk : (Lset m q rho x).card = 3)
    (hdom : ∃ u0 ∈ Lset m q rho x, ∃ v0 ∈ Lset m q rho x,
      u0 ≠ v0 ∧ Acoef m rho x u0 ≤ Acoef m rho x v0 ∧
      Acoef m rho x v0 ≤ 2 * Acoef m rho x u0 + 2 ∧
      ∀ w ∈ Lset m q rho x, Acoef m rho x u0 ≤ Acoef m rho x w) :
    partnerBound m q rho x ≤ 13 := by
  classical
  rcases hdom with ⟨u0, hu0, v0, hv0, huv, huv_le, hv_dom, hmin⟩
  set L := Lset m q rho x with hL
  set SA := ∑ u ∈ L, Acoef m rho x u with hSA
  set sig := sigmaSum m q rho x with hsig
  set A1 := Acoef m rho x u0 with hA1
  set c := (q + 1) / 2 with hc
  have h2c : 2 * c ≤ q + 1 := by
    rw [hc]
    simpa [Nat.mul_comm] using Nat.mul_div_le (q + 1) 2
  have hSA_le : SA ≤ 3 * A1 + 2 + c := by
    have := sum_L_le_card_three_dom h hk hu0 hv0 huv hv_dom
    simpa [L, SA, A1, c, hL] using this
  have hrel0 := sigma_relation h hDelta
  have hrel : 3 * q + sig ≤ SA + 2 * q + 1 := by
    simpa [L, SA, sig, hL, hsig, hk] using hrel0
  have hA1pos : 1 ≤ A1 := by
    dsimp [A1]
    exact Acoef_pos h hu0
  have hA1_le_c : A1 ≤ c := by
    dsimp [A1, c]
    exact Acoef_le_half_div h hu0
  -- Rule out A1 = 1.
  have hA1_ne_one : A1 ≠ 1 := by
    intro hAone
    have hSAle' : SA ≤ 5 + c := by omega
    have hq_le : q ≤ 6 + c := by omega
    have hc_le : c ≤ (q + 1) / 2 := le_rfl
    -- c = (q+1)/2 and 2c ≤ q+1, so q ≤ 6 + (q+1)/2 contradicts q ≥ 41
    omega
  have hA1_ge_two : 2 ≤ A1 := by omega
  set t := A1 - 1 with ht
  have ht_pos : 1 ≤ t := by omega
  have hSA_le_t : SA ≤ 3 * t + 5 + c := by
    have : A1 = t + 1 := by omega
    omega
  -- Derive σ < 3 t.
  have hsig_lt : sig < 3 * t := by
    have hq_sig : q + sig ≤ SA + 1 := by omega
    have hq_sig' : q + sig ≤ 3 * t + 6 + c := by omega
    have hdouble : 2 * (q + sig) ≤ 2 * (3 * t + 6 + c) :=
      Nat.mul_le_mul_left 2 hq_sig'
    have h2c' : 2 * c ≤ q + 1 := h2c
    omega
  -- Every term in the sum is at most 2.
  have hterms : ∀ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 2 := by
    intro u hu
    have hA_u_ge : A1 ≤ Acoef m rho x u := by
      dsimp [A1]
      exact hmin u (by simpa [L, hL] using hu)
    have hA_u_ge2 : 2 ≤ Acoef m rho x u := le_trans hA1_ge_two hA_u_ge
    have hlev_ne : lev m rho x u ≠ 1 := by
      unfold Acoef at hA_u_ge2
      omega
    rw [if_neg hlev_ne]
    have hAu1_ge_t : t ≤ lev m rho x u - 1 := by
      unfold Acoef at hA_u_ge
      omega
    have hbpos : 0 < lev m rho x u - 1 := by omega
    apply div_le_two_of_lt_three_mul hbpos
    have : 3 * t ≤ 3 * (lev m rho x u - 1) :=
      Nat.mul_le_mul_left 3 hAu1_ge_t
    omega
  have hsum_le : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 6 := by
    calc ∑ u ∈ L, (if lev m rho x u = 1 then sigmaSum m q rho x
          else sigmaSum m q rho x / (lev m rho x u - 1))
        ≤ ∑ _u ∈ L, 2 := by
            apply Finset.sum_le_sum
            intro u hu
            exact hterms u hu
      _ = L.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 6 := by rw [hk]
  have hsum_le' : ∑ u ∈ Lset m q rho x,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 6 := by
    simpa [L, hL] using hsum_le
  unfold partnerBound
  dsimp only
  rw [hk]
  have hchoose : Nat.choose (3 + 1) 2 = 6 := by decide
  rw [hchoose]
  omega

/-- Sum over a two-element finset. -/
lemma sum_eq_two_of_card_two (s : Finset ℕ) (f : ℕ → ℕ) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hcard : s.card = 2) :
    ∑ x ∈ s, f x = f a + f b := by
  classical
  rcases Finset.card_eq_two.mp hcard with ⟨c, d, hcd, rfl⟩
  have ha' : a = c ∨ a = d := by simpa using ha
  have hb' : b = c ∨ b = d := by simpa using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact absurd rfl hab
  · rw [Finset.sum_pair hcd, add_comm]
  · rw [Finset.sum_pair hcd]
    exact Nat.add_comm _ _
  · exact absurd rfl hab

/-- Polynomial inequality for the two-floor estimate. -/
lemma two_floor_poly (u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * u + 3) :
    5 * (u + v + 3) * (u + v) ≤ 54 * u * v := by
  -- Put w = v-u ∈ [0,u+3]; the difference E(u,w) is concave in w
  -- and nonnegative at both endpoints.
  set w := v - u with hw
  have hv_eq : v = u + w := by omega
  have hw_le : w ≤ u + 3 := by omega
  rw [hv_eq]
  -- The following two elementary nonnegativity facts determine the sign
  -- by concavity (identity checked by `ring`).
  have hE0 : (0 : ℤ) ≤ 34 * (u : ℤ) ^ 2 - 30 * (u : ℤ) := by
    have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    nlinarith [sq_nonneg ((u : ℤ) - 1)]
  have hEW : (0 : ℤ) ≤
      34 * (u : ℤ) ^ 2 + 34 * (u : ℤ) * ((u : ℤ) + 3) -
        5 * ((u : ℤ) + 3) ^ 2 - 30 * (u : ℤ) - 15 * ((u : ℤ) + 3) := by
    have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    nlinarith [mul_nonneg (by nlinarith : (0 : ℤ) ≤ u - 1) (by nlinarith : (0 : ℤ) ≤ 7 * u + 10)]
  have hwZ0 : (0 : ℤ) ≤ (w : ℤ) := by positivity
  have hwZle : (w : ℤ) ≤ (u : ℤ) + 3 := by exact_mod_cast hw_le
  -- Concavity identity: W*E(w) = (W-w)E(0) + w E(W) + 5 W w (W-w)
  have hconcat : (((u : ℤ) + 3) - (w : ℤ)) * (34 * (u : ℤ) ^ 2 - 30 * (u : ℤ)) +
      (w : ℤ) * (34 * (u : ℤ) ^ 2 + 34 * (u : ℤ) * ((u : ℤ) + 3) -
        5 * ((u : ℤ) + 3) ^ 2 - 30 * (u : ℤ) - 15 * ((u : ℤ) + 3)) +
      5 * ((u : ℤ) + 3) * (w : ℤ) * (((u : ℤ) + 3) - (w : ℤ)) =
      ((u : ℤ) + 3) * (54 * (u : ℤ) * ((u : ℤ) + (w : ℤ)) -
        5 * (2 * (u : ℤ) + (w : ℤ) + 3) * (2 * (u : ℤ) + (w : ℤ))) := by
    ring
  have hEw : (0 : ℤ) ≤ 54 * (u : ℤ) * ((u : ℤ) + (w : ℤ)) -
      5 * (2 * (u : ℤ) + (w : ℤ) + 3) * (2 * (u : ℤ) + (w : ℤ)) := by
    have hnonneg1 : 0 ≤ (((u : ℤ) + 3) - (w : ℤ)) *
        (34 * (u : ℤ) ^ 2 - 30 * (u : ℤ)) := by
      apply mul_nonneg
      · linarith
      · exact hE0
    have hnonneg2 : 0 ≤ (w : ℤ) *
        (34 * (u : ℤ) ^ 2 + 34 * (u : ℤ) * ((u : ℤ) + 3) -
          5 * ((u : ℤ) + 3) ^ 2 - 30 * (u : ℤ) - 15 * ((u : ℤ) + 3)) :=
      mul_nonneg hwZ0 hEW
    have hnonneg3 : 0 ≤ 5 * ((u : ℤ) + 3) * (w : ℤ) * (((u : ℤ) + 3) - (w : ℤ)) := by
      have h1 : (0 : ℤ) ≤ ((u : ℤ) + 3) := by linarith
      have h2 : (0 : ℤ) ≤ (w : ℤ) := hwZ0
      have h3 : (0 : ℤ) ≤ ((u : ℤ) + 3) - (w : ℤ) := by linarith
      positivity
    have hsum : 0 ≤ (((u : ℤ) + 3) - (w : ℤ)) * (34 * (u : ℤ) ^ 2 - 30 * (u : ℤ)) +
        (w : ℤ) * (34 * (u : ℤ) ^ 2 + 34 * (u : ℤ) * ((u : ℤ) + 3) -
          5 * ((u : ℤ) + 3) ^ 2 - 30 * (u : ℤ) - 15 * ((u : ℤ) + 3)) +
        5 * ((u : ℤ) + 3) * (w : ℤ) * (((u : ℤ) + 3) - (w : ℤ)) := by
      nlinarith
    rw [hconcat] at hsum
    have hWpos : (0 : ℤ) < (u : ℤ) + 3 := by linarith
    nlinarith
  -- Cast back to ℕ.
  have huZ : (0 : ℤ) ≤ (u : ℤ) := by positivity
  have hwZ : (0 : ℤ) ≤ (w : ℤ) := hwZ0
  have hvZ : (v : ℤ) = (u : ℤ) + (w : ℤ) := by exact_mod_cast hv_eq
  have hgoalZ : 5 * ((u : ℤ) + ((u : ℤ) + (w : ℤ)) + 3) *
      ((u : ℤ) + ((u : ℤ) + (w : ℤ))) ≤ 54 * (u : ℤ) * ((u : ℤ) + (w : ℤ)) := by
    nlinarith
  exact_mod_cast hgoalZ

/-- Two-floor estimate: if `1 ≤ u ≤ v ≤ 2u+3` and `σ ≤ u+v+3`, then
`⌊σ/u⌋ + ⌊σ/v⌋ ≤ 10`. -/
lemma two_floor_sum_le {u v σ : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 2 * u + 3) (hσ : σ ≤ u + v + 3) :
    σ / u + σ / v ≤ 10 := by
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have h1 : u * (σ / u) ≤ σ := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self σ u
  have h2 : v * (σ / v) ≤ σ := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self σ v
  have hpoly := two_floor_poly u v hu huv hv
  -- Show 5*(σ/u+σ/v) ≤ 54, then conclude by omega.
  have hmul : u * v * (σ / u + σ / v) ≤ (u + v) * (u + v + 3) := by
    have ha : v * (u * (σ / u)) ≤ v * σ := Nat.mul_le_mul_left v h1
    have hb : u * (v * (σ / v)) ≤ u * σ := Nat.mul_le_mul_left u h2
    have hsum : u * v * (σ / u) + u * v * (σ / v) ≤ v * σ + u * σ := by
      have ha' : u * v * (σ / u) = v * (u * (σ / u)) := by ring
      have hb' : u * v * (σ / v) = u * (v * (σ / v)) := by ring
      rw [ha', hb']
      exact Nat.add_le_add ha hb
    have hleft : u * v * (σ / u + σ / v) =
        u * v * (σ / u) + u * v * (σ / v) := by ring
    have hright : v * σ + u * σ = (u + v) * σ := by ring
    have hσ' : (u + v) * σ ≤ (u + v) * (u + v + 3) :=
      Nat.mul_le_mul_left (u + v) hσ
    omega
  have h5 : 5 * (u * v * (σ / u + σ / v)) ≤ 5 * ((u + v) * (u + v + 3)) :=
    Nat.mul_le_mul_left 5 hmul
  have h5' : 5 * ((u + v) * (u + v + 3)) ≤ 54 * u * v := by
    -- reorder to match two_floor_poly
    have := two_floor_poly u v hu huv hv
    nlinarith
  have hfin : 5 * (σ / u + σ / v) ≤ 54 := by
    have hprod : 5 * (u * v * (σ / u + σ / v)) = u * v * (5 * (σ / u + σ / v)) := by ring
    have hchain : u * v * (5 * (σ / u + σ / v)) ≤ 54 * u * v := by
      rw [← hprod]
      exact le_trans h5 h5'
    have hchain' : u * v * (5 * (σ / u + σ / v)) ≤ u * v * 54 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hchain
    exact Nat.le_of_mul_le_mul_left hchain' (Nat.mul_pos hu0 hv0)
  omega

/-- Arithmetic core of the `k=2` partner bound: if `A_1 ≤ A_2 ≤ 2A_1+2`
and `σ ≤ A_1+A_2+1`, then the two floor terms sum to at most 10. -/
lemma two_terms_bound (A1 A2 σ : ℕ) (hA1pos : 1 ≤ A1) (h12 : A1 ≤ A2)
    (hdom : A2 ≤ 2 * A1 + 2) (hσ : σ ≤ A1 + A2 + 1) :
    (if A1 = 1 then σ else σ / (A1 - 1)) +
      (if A2 = 1 then σ else σ / (A2 - 1)) ≤ 10 := by
  by_cases h1 : A1 = 1
  · subst A1
    have hA2le : A2 ≤ 4 := by omega
    by_cases h2 : A2 = 1
    · subst A2
      simp
      omega
    · have hA2ge2 : 2 ≤ A2 := by omega
      rw [if_pos rfl, if_neg h2]
      interval_cases A2
      · -- A2 = 2
        simp
        omega
      · -- A2 = 3
        have hdiv : σ / 2 ≤ 2 :=
          div_le_two_of_lt_three_mul (by norm_num) (by omega)
        omega
      · -- A2 = 4
        have hdiv : σ / 3 ≤ 2 :=
          div_le_two_of_lt_three_mul (by norm_num) (by omega)
        omega
  · have h1ge2 : 2 ≤ A1 := by omega
    have h2ge2 : 2 ≤ A2 := le_trans h1ge2 h12
    have h2ne : A2 ≠ 1 := by omega
    rw [if_neg h1, if_neg h2ne]
    have hu : 1 ≤ A1 - 1 := by omega
    have huv : A1 - 1 ≤ A2 - 1 := by omega
    have hv : A2 - 1 ≤ 2 * (A1 - 1) + 3 := by omega
    have hσ' : σ ≤ (A1 - 1) + (A2 - 1) + 3 := by omega
    exact two_floor_sum_le hu huv hv hσ'

/-- Case `k = 2` of Lemma 3.2.6: under dominance failure the partner bound
is at most `13`. -/
lemma partnerBound_le_card_two (h : Admissible m q rho x) (hq : 41 ≤ q)
    (hDelta : Delta m q rho x ≤ 2 * q + 1)
    (hk : (Lset m q rho x).card = 2)
    (hdom : ∃ u0 ∈ Lset m q rho x, ∃ v0 ∈ Lset m q rho x,
      u0 ≠ v0 ∧ Acoef m rho x u0 ≤ Acoef m rho x v0 ∧
      Acoef m rho x v0 ≤ 2 * Acoef m rho x u0 + 2 ∧
      ∀ w ∈ Lset m q rho x, Acoef m rho x u0 ≤ Acoef m rho x w) :
    partnerBound m q rho x ≤ 13 := by
  classical
  rcases hdom with ⟨u0, hu0, v0, hv0, huv, huv_le, hv_dom, hmin⟩
  set L := Lset m q rho x with hL
  set SA := ∑ u ∈ L, Acoef m rho x u with hSA
  set sig := sigmaSum m q rho x with hsig
  set A1 := Acoef m rho x u0 with hA1
  set A2 := Acoef m rho x v0 with hA2
  have hsumA : SA = A1 + A2 := by
    dsimp [SA, A1, A2]
    exact sum_eq_two_of_card_two L (fun u => Acoef m rho x u) hu0 hv0 huv hk
  have hrel0 := sigma_relation h hDelta
  have hrel : 2 * q + sig ≤ SA + 2 * q + 1 := by
    simpa [L, SA, sig, hL, hsig, hk] using hrel0
  have hsig_le : sig ≤ A1 + A2 + 1 := by
    rw [hsumA] at hrel
    omega
  have hA12 : A1 ≤ A2 := by simpa [A1, A2] using huv_le
  have hAdom : A2 ≤ 2 * A1 + 2 := by simpa [A1, A2] using hv_dom
  have hterms : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) =
      (if A1 = 1 then sig else sig / (A1 - 1)) +
      (if A2 = 1 then sig else sig / (A2 - 1)) := by
    have := sum_eq_two_of_card_two L
      (fun u => if lev m rho x u = 1 then sigmaSum m q rho x
        else sigmaSum m q rho x / (lev m rho x u - 1))
      hu0 hv0 huv hk
    simpa [A1, A2, sig, Acoef] using this
  have hA1pos : 1 ≤ A1 := by
    dsimp [A1]
    exact Acoef_pos h hu0
  have hbound_terms := two_terms_bound A1 A2 sig hA1pos hA12 hAdom hsig_le
  have hsum_le : ∑ u ∈ L,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 10 := by
    rw [hterms]
    exact hbound_terms
  have hsum_le' : ∑ u ∈ Lset m q rho x,
      (if lev m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (lev m rho x u - 1)) ≤ 10 := by
    simpa [L, hL] using hsum_le
  unfold partnerBound
  dsimp only
  rw [hk]
  have hchoose : Nat.choose (2 + 1) 2 = 3 := by decide
  rw [hchoose]
  omega

/-- Dominance-failure hypothesis: the minimum `A` on `Lset` is attained at
`u0`, and there is another element `v0` with `A_{v0} ≤ 2 A_{u0} + 2`. -/
def DominanceFailing (m q rho : ℕ) (x : ℕ → ℕ) : Prop :=
  ∃ u0 ∈ Lset m q rho x, ∃ v0 ∈ Lset m q rho x,
    u0 ≠ v0 ∧ Acoef m rho x u0 ≤ Acoef m rho x v0 ∧
    Acoef m rho x v0 ≤ 2 * Acoef m rho x u0 + 2 ∧
    ∀ w ∈ Lset m q rho x, Acoef m rho x u0 ≤ Acoef m rho x w

/-- **Lemma 3.2.6 arithmetic bound**: for an admissible Kunz vector with
`q ≥ 41`, `Δ ≤ 2q+1`, `|L| ≥ 2` and dominance failing, the partner bound
is at most `13`. -/
theorem dominance_failing_partnerBound_le_13 (h : Admissible m q rho x)
    (hq : 41 ≤ q) (hDelta : Delta m q rho x ≤ 2 * q + 1)
    (hk2 : 2 ≤ (Lset m q rho x).card)
    (hdom : DominanceFailing m q rho x) :
    partnerBound m q rho x ≤ 13 := by
  have hk4 := L_card_le_four h hq hDelta
  have hcases : (Lset m q rho x).card = 2 ∨ (Lset m q rho x).card = 3 ∨
      (Lset m q rho x).card = 4 := by omega
  rcases hcases with hk | hk | hk
  · exact partnerBound_le_card_two h hq hDelta hk hdom
  · exact partnerBound_le_card_three h hq hDelta hk hdom
  · exact partnerBound_le_card_four h hq hDelta hk

/-- **Exclusion corollary**: no admissible Kunz vector with `q ≥ 41`,
`Δ ≤ 2q+1`, `|L| ≥ 2`, dominance failing and `|D| ≥ 14` exists. -/
theorem no_dominance_failing_with_D_ge_14 (h : Admissible m q rho x)
    (hq : 41 ≤ q) (hDelta : Delta m q rho x ≤ 2 * q + 1)
    (hk2 : 2 ≤ (Lset m q rho x).card)
    (hdom : DominanceFailing m q rho x)
    (hD : 14 ≤ (Dset m q rho x).card) : False := by
  have hbound := dominance_failing_partnerBound_le_13 h hq hDelta hk2 hdom
  have hDle := partner_bound h
  omega

/-- The same exclusion stated directly as an upper bound `|D| ≤ 13`. -/
theorem Dset_card_le_13_of_dominance_failing (h : Admissible m q rho x)
    (hq : 41 ≤ q) (hDelta : Delta m q rho x ≤ 2 * q + 1)
    (hk2 : 2 ≤ (Lset m q rho x).card)
    (hdom : DominanceFailing m q rho x) :
    (Dset m q rho x).card ≤ 13 := by
  have hbound := dominance_failing_partnerBound_le_13 h hq hDelta hk2 hdom
  exact le_trans (partner_bound h) hbound

end PartnerBound
