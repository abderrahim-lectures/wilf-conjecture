import NumericalSemigroup.Paper17Cone
import NumericalSemigroup.Depth5Bands
import NumericalSemigroup.Paper10Q2

/-!
# Paper 17, Section 13: level facts and the depth-two bound

This module formalizes:

* `lem:levelfacts`: for `q ≥ 2`, `|L| ≥ q`, `p_q ≤ |X_q|`,
  `α_q = |X_q| - p_q`, `|X_q| = |PF(S) ∩ [c-m, c-1]| ≤ t(S)`;
* `prop:q2bound`: every numerical semigroup of depth two satisfies
  `W₀ ≥ ρ ≥ 0`, hence a Cohen--Macaulay tangent cone with `W₀ < 0` has
  depth at least three.

The depth-two proof uses the structure of the two levels and the multiset
bound `(sumExact A 2).card ≤ C(|A|+1, 2)` from `Depth5Bands`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17

noncomputable section

attribute [local instance] Classical.propDecidable

/-- **`lem:levelfacts`**: the elementary level facts of the paper. -/
theorem lem_levelfacts (S : NS) (hq : 2 ≤ S.q) :
    S.q ≤ S.L.card ∧
    S.p S.q ≤ (S.Xlevel S.q).card ∧
    S.alpha S.q = (S.Xlevel S.q).card - S.p S.q ∧
    (S.Xlevel S.q).card =
      ((Paper16.PF S).filter fun f =>
        S.conductor - S.mult ≤ f ∧ f ≤ S.conductor - 1).card ∧
    (S.Xlevel S.q).card ≤ Paper16.type S :=
  ⟨L_card_ge_q S hq, p_q_le_Xq_card S hq, alpha_q_eq_Xq_sub_p S hq,
    Xq_card_eq_PF_interval_card S hq, Xq_card_le_type S hq⟩

/-! ## The depth-two bound -/

/-- At depth two, the first Apéry level is the set of primitives in level one
with the multiplicity removed. -/
lemma Xlevel_one_eq_Plevel_one_erase_of_q_two (S : NS) (hq : S.q = 2) :
    S.Xlevel 1 = (S.Plevel 1).erase S.mult := by
  classical
  have hc : S.conductor = 2 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    have hap := (S.mem_apery).1 hx'.1
    have hlv := hx'.2
    unfold NS.inLevel at hlv
    have hlow : S.mult - S.rho ≤ x := by simpa using hlv.1
    have hup : x < S.conductor := by
      rw [hc]
      simpa using hlv.2
    have hxpos : 0 < x := by
      have : 0 < S.mult - S.rho := by omega
      omega
    have hprim : S.IsPrimitive x := by
      refine ⟨hap.1, hxpos, ?_⟩
      intro y z hy hz hyp hzp heq
      have hyge := S.mult_le hy hyp
      have hzge := S.mult_le hz hzp
      have hlt2m : x < 2 * S.mult := by
        rw [hc] at hup
        omega
      omega
    have hne : x ≠ S.mult := by
      intro hxm
      subst hxm
      exact not_mult_mem_apery S hx'.1
    rw [Finset.mem_erase]
    refine ⟨hne, (S.mem_Plevel).mpr ⟨hap.1, hx'.2, (S.mem_primitives).mpr hprim⟩⟩
  · intro hx
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hne, hxP⟩
    rw [S.mem_Plevel] at hxP
    rcases hxP with ⟨hxS, hxLev, hxPrim⟩
    have hp := (S.mem_primitives).mp hxPrim
    have hgtm : S.mult < x := by
      have hge := S.mult_le hxS hp.2.1
      exact lt_of_le_of_ne hge (Ne.symm hne)
    have hnot : x - S.mult ∉ S := by
      intro hsub
      exact hp.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos (by omega)
        (by omega)
    exact (S.mem_Xlevel).mpr ⟨(S.mem_apery).mpr ⟨hxS, Or.inr hnot⟩, hxLev⟩

/-- At depth two, every decomposable top-level Apéry element is a sum of two
first-level Apéry elements. -/
lemma XqMinusP_subset_sumExact_X1_sq_of_q_two (S : NS) (hq : S.q = 2) :
    S.XqMinusP ⊆ Section5.sumExact (S.Xlevel 1) 2 := by
  classical
  have hc : S.conductor = 2 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hPleft := NumericalSemigroup.Paper10.Q2.Pleft_eq_Plevel_one_of_q_two S hq
  have hX1erase := Xlevel_one_eq_Plevel_one_erase_of_q_two S hq
  intro x hx
  unfold NS.XqMinusP at hx
  rcases Finset.mem_filter.mp hx with ⟨hxXq, hxnotprim⟩
  have hx' := (S.mem_Xlevel).1 hxXq
  have hap := (S.mem_apery).1 hx'.1
  have hlv := hx'.2
  have hlv' := (S.inLevel_q_iff).1 hlv
  have hxS : x ∈ S := hap.1
  have hxpos : 0 < x := by
    rw [hc] at hlv'
    omega
  -- non-primitivity gives a sum of two positive semigroup elements
  have hnotp : ¬ S.IsPrimitive x := fun hp => hxnotprim ((S.mem_primitives).mpr hp)
  unfold NS.IsPrimitive at hnotp
  push_neg at hnotp
  rcases hnotp hxS hxpos with ⟨y, z, hy, hz, hyp, hzp, heq⟩
  have hyge := S.mult_le hy hyp
  have hzge := S.mult_le hz hzp
  -- both summands are below the conductor
  have hlv'' : 2 * S.mult - S.rho ≤ x ∧
      x < 3 * S.mult - S.rho := by
    have h1 := hlv'.1
    have h2 := hlv'.2
    rw [hc] at h1 h2
    constructor <;> omega
  have hylt : y < S.conductor := by
    rw [hc]
    by_contra hge
    have hle : 2 * S.mult - S.rho ≤ y := Nat.le_of_not_gt hge
    omega
  have hzlt : z < S.conductor := by
    rw [hc]
    by_contra hge
    have hle : 2 * S.mult - S.rho ≤ z := Nat.le_of_not_gt hge
    omega
  -- both summands are primitive (positive elements below c < 2m)
  have hyprim : S.IsPrimitive y := by
    refine ⟨hy, hyp, ?_⟩
    intro a b ha hb hap hbp heqy
    have hage := S.mult_le ha hap
    have hbge := S.mult_le hb hbp
    rw [hc] at hylt
    omega
  have hzprim : S.IsPrimitive z := by
    refine ⟨hz, hzp, ?_⟩
    intro a b ha hb hap hbp heqz
    have hage := S.mult_le ha hap
    have hbge := S.mult_le hb hbp
    rw [hc] at hzlt
    omega
  -- they lie in the first level and are not the multiplicity
  have hylev : S.inLevel 1 y := by
    unfold NS.inLevel
    constructor <;> omega
  have hzlev : S.inLevel 1 z := by
    unfold NS.inLevel
    constructor <;> omega
  have hyne : y ≠ S.mult := by
    intro hyme
    have : x - S.mult = z := by omega
    have hsub : x - S.mult ∈ S := by rw [this]; exact hz
    rcases hap.2 with hlt | hnot
    · rw [hc] at hlv'; omega
    · exact hnot hsub
  have hzne : z ≠ S.mult := by
    intro hzme
    have : x - S.mult = y := by omega
    have hsub : x - S.mult ∈ S := by rw [this]; exact hy
    rcases hap.2 with hlt | hnot
    · rw [hc] at hlv'; omega
    · exact hnot hsub
  have hyX1 : y ∈ S.Xlevel 1 := by
    rw [hX1erase, Finset.mem_erase]
    refine ⟨hyne, (S.mem_Plevel).mpr ⟨hy, hylev, (S.mem_primitives).mpr hyprim⟩⟩
  have hzX1 : z ∈ S.Xlevel 1 := by
    rw [hX1erase, Finset.mem_erase]
    refine ⟨hzne, (S.mem_Plevel).mpr ⟨hz, hzlev, (S.mem_primitives).mpr hzprim⟩⟩
  -- conclude `x ∈ sumExact X1 2`
  rw [Section5.mem_sumExact_succ]
  refine ⟨y, ?_, z, hzX1, by omega⟩
  rw [Section5.mem_sumExact_succ]
  exact ⟨0, Section5.mem_sumExact_zero.mpr rfl, y, hyX1, by simp⟩

/-- **`prop:q2bound`**: at depth two, `W₀ ≥ ρ ≥ 0`; in particular a
Cohen--Macaulay tangent cone with `W₀ < 0` has depth at least three. -/
theorem prop_q2bound (S : NS) (hq : S.q = 2) :
    (S.rho : ℤ) ≤ S.W0 ∧ (0 : ℤ) ≤ (S.rho : ℤ) ∧
    (IsCMTangent S → S.W0 < 0 → 3 ≤ S.q) := by
  have hq2 : 2 ≤ S.q := by omega
  have hprop := (Paper16.prop_45 S hq2)
  have hdq41 := hprop.2.1
  have hL45 := hprop.2.2
  have hc : S.conductor = 2 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hPleft := NumericalSemigroup.Paper10.Q2.Pleft_eq_Plevel_one_of_q_two S hq
  have hX1erase := Xlevel_one_eq_Plevel_one_erase_of_q_two S hq
  have hmP : S.mult ∈ S.Plevel 1 := by
    refine (S.mem_Plevel).mpr ⟨S.mult_mem, ?_, (S.mem_primitives).mpr (mult_isPrimitive S)⟩
    unfold NS.inLevel
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    constructor <;> omega
  have hn_le : S.Pleft.card = (S.Xlevel 1).card + 1 := by
    rw [hPleft, hX1erase, Finset.card_erase_of_mem hmP]
    have hpos : 0 < (S.Plevel 1).card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
    omega
  have halpha1 : S.alpha 1 = (S.Xlevel 1).card := by
    rw [alpha_eq_Xlevel_card S (by omega : 1 < S.q)]
  have halpha2 : S.alpha 2 = S.XqMinusP.card := by
    unfold NS.alpha
    rw [if_neg (by omega : ¬ 2 < S.q), if_pos hq.symm]
  have halpha0 : S.alpha 0 = 1 := alpha_zero S
  have hsum3 : (∑ i ∈ Finset.range (2 + 1), S.alpha i) =
      S.alpha 0 + S.alpha 1 + S.alpha 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hdq : S.dq = S.Pleft.card + S.XqMinusP.card := by
    rw [hprop.1, hq, hsum3, halpha0, halpha1, halpha2, hn_le]
    omega
  have hsum2 : (∑ i ∈ Finset.range 2, (2 - i) * S.alpha i) =
      (2 - 0) * S.alpha 0 + (2 - 1) * S.alpha 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hLcard : S.L.card = S.Pleft.card + 1 := by
    rw [hL45, hq, hsum2, halpha0, halpha1, hn_le]
    omega
  -- bound on the decomposable top-level Apéry count
  have hsub := XqMinusP_subset_sumExact_X1_sq_of_q_two S hq
  have hcard_le := Finset.card_le_card hsub
  have hsum_bound := Depth5Bands.card_sumExact_le (S.Xlevel 1) 2
  have hchoose : ((S.Xlevel 1).card + 2 - 1).choose 2 =
      S.Pleft.card * (S.Pleft.card - 1) / 2 := by
    rw [show (S.Xlevel 1).card + 2 - 1 = S.Pleft.card by omega]
    -- choose(n,2) = n*(n-1)/2
    exact Nat.choose_two_right S.Pleft.card
  have halpha2_le : S.XqMinusP.card ≤ S.Pleft.card * (S.Pleft.card - 1) / 2 := by
    calc S.XqMinusP.card
        ≤ (Section5.sumExact (S.Xlevel 1) 2).card := hcard_le
      _ ≤ ((S.Xlevel 1).card + 2 - 1).choose 2 := hsum_bound
      _ = S.Pleft.card * (S.Pleft.card - 1) / 2 := hchoose
  -- W₀ - ρ = n(n-1) - 2 α₂
  have hnpos : 0 < S.Pleft.card := by
    rw [hPleft]
    exact Finset.card_pos.mpr ⟨S.mult, hmP⟩
  have hW0rho : S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) -
        2 * (S.XqMinusP.card : ℤ) := by
    unfold NS.W0
    rw [hLcard, hdq, hq]
    push_cast
    ring
  have hlow : (0 : ℤ) ≤ (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) -
      2 * (S.XqMinusP.card : ℤ) := by
    have h2 : 2 * S.XqMinusP.card ≤ S.Pleft.card * (S.Pleft.card - 1) := by omega
    have h2' : (2 : ℤ) * (S.XqMinusP.card : ℤ) ≤
        (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) := by
      have h2z : ((2 * S.XqMinusP.card : ℕ) : ℤ) ≤
          ((S.Pleft.card * (S.Pleft.card - 1) : ℕ) : ℤ) := by exact_mod_cast h2
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hnpos] at h2z
      exact h2z
    linarith
  have hrho_nonneg : (0 : ℤ) ≤ (S.rho : ℤ) := by exact_mod_cast Nat.zero_le S.rho
  have hW0rho' : (S.rho : ℤ) ≤ S.W0 := by
    rw [← hW0rho] at hlow
    linarith
  refine ⟨hW0rho', hrho_nonneg, ?_⟩
  intro _ hneg
  exfalso
  have : (0 : ℤ) ≤ S.W0 := le_trans hrho_nonneg hW0rho'
  linarith

end

end Paper17
end NumericalSemigroup
