import NumericalSemigroup.Depth5GenStrata

/-!
# General depth-five identities on `NS`

Transfer of Eliahou's Proposition 4.5 identities from the TauCeti base to
`NS`, and the general-profile expansion of `W0 - rho`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5

/-- `α_0 = 1` on `NS`. -/
lemma alpha_zero_NS (S : NS) (hq : S.q = 5) : S.alpha 0 = 1 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.alpha_zero S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rwa [NS.alpha_toAddSubmonoid] at h

/-- `d_5 = 1 + α_1 + ... + α_5` for every depth-five `NS`. -/
theorem q5_dq (S : NS) (hq : S.q = 5) :
    S.dq = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 + S.alpha 5 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_dq_for_W0 S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rw [NS.q_toAddSubmonoid, hq] at h
  rw [NS.dq_toAddSubmonoid] at h
  simp only [NS.alpha_toAddSubmonoid] at h
  rw [show Finset.range (5 + 1) = Finset.range 6 by rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := alpha_zero_NS S hq
  rw [h0] at h
  omega

/-- `|L| = 5 + 4α_1 + 3α_2 + 2α_3 + α_4` for every depth-five `NS`. -/
theorem q5_L_card (S : NS) (hq : S.q = 5) :
    S.L.card = 5 + 4 * S.alpha 1 + 3 * S.alpha 2 + 2 * S.alpha 3 + S.alpha 4 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_L_card S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rw [NS.q_toAddSubmonoid, hq, NS.L_toAddSubmonoid] at h
  simp only [NS.alpha_toAddSubmonoid] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := alpha_zero_NS S hq
  rw [h0] at h
  omega

/-- General depth-five expansion of `W0 - rho` in the Apéry counts `α_i`. -/
theorem q5_W0_sub_rho (S : NS) (hq : S.q = 5) :
    S.W0 - (S.rho : ℤ) =
      5 * ((S.Pleft.card : ℤ) - 1) +
        (4 * (S.Pleft.card : ℤ) - 5) * (S.alpha 1 : ℤ) +
        (3 * (S.Pleft.card : ℤ) - 5) * (S.alpha 2 : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 5) * (S.alpha 3 : ℤ) +
        ((S.Pleft.card : ℤ) - 5) * (S.alpha 4 : ℤ) -
        5 * (S.alpha 5 : ℤ) := by
  have hdq := q5_dq S hq
  have hL := q5_L_card S hq
  unfold NS.W0
  rw [hq, hdq, hL]
  push_cast
  ring

/-- `α_1 = p_1 - 1` at depth five. -/
lemma alpha_one_eq (S : NS) (hq : S.q = 5) : S.alpha 1 = S.p 1 - 1 := by
  have hq2 : 2 ≤ S.q := by omega
  have hα : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  have hp := Plevel_one_eq hq2
  have hcard : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [hp, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  omega

/-- The rational identity `W0 - Phi_5(n) = G(...)` in the `p_1 = 1` stratum
variables. -/

lemma Xlevel_zero_eq (S : NS) : S.Xlevel 0 = {0} := by
  ext x
  rw [S.mem_Xlevel]
  constructor
  · rintro ⟨hxAp, hlev⟩
    have hxS := ((S.mem_apery).1 hxAp).1
    have hxlt : x < S.mult - S.rho := by
      simpa using hlev.2
    by_contra hx0
    have hxne : x ≠ 0 := by
      intro h
      exact hx0 (Finset.mem_singleton.mpr h)
    have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
    have hxge := S.mult_le hxS hxpos
    have := S.rho_lt_mult
    omega
  · intro hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst hx0
    refine ⟨(S.mem_apery).2 (S.isApery_zero), ?_⟩
    unfold NS.inLevel
    have := S.rho_lt_mult
    have := S.mult_pos
    omega

lemma Xlevel_five_filter_prim (S : NS) (hq : S.q = 5) :
    (S.Xlevel 5).filter (fun x => x ∈ S.primitives) = S.Plevel 5 := by
  ext x
  simp only [Finset.mem_filter, NS.mem_Plevel]
  constructor
  · rintro ⟨hxX, hxprim⟩
    exact ⟨Xlevel_mem_S hxX, ((S.mem_Xlevel).1 hxX).2, hxprim⟩
  · rintro ⟨hxS, hlev, hxprim⟩
    refine ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩, hxprim⟩
    by_cases hlt : x < S.mult
    · exact Or.inl hlt
    · right
      intro hsub
      have hxprim' := (S.mem_primitives).1 hxprim
      have hlev1 : S.inLevel 1 S.mult := by
        unfold NS.inLevel
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      have hxm : x ≠ S.mult := by
        intro h
        subst h
        exact absurd (inLevel_unique hlev1 hlev) (by norm_num)
      have hxge : S.mult ≤ x :=
        S.mult_le hxS (level_lower_pos (by norm_num) hlev)
      have hpos : 0 < x - S.mult := by omega
      exact hxprim'.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
        (by omega : x = S.mult + (x - S.mult))

lemma Xlevel_five_filter_not_prim (S : NS) (hq : S.q = 5) :
    (S.Xlevel 5).filter (fun x => x ∉ S.primitives) = S.XqMinusP := by
  ext x
  unfold NS.XqMinusP
  rw [← hq]

lemma Xlevel5_card_eq (S : NS) (hq : S.q = 5) :
    (S.Xlevel 5).card = S.alpha 5 + S.p 5 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel 5) (p := fun x => x ∈ S.primitives)
  have h1 := Xlevel_five_filter_prim S hq
  have h2 := Xlevel_five_filter_not_prim S hq
  have hα5 : S.alpha 5 = S.XqMinusP.card := by
    unfold NS.alpha
    rw [if_neg (by omega), if_pos (by omega)]
  rw [h1, h2, ← hα5] at hsplit
  unfold NS.p
  omega

lemma apery_eq_biUnion_Xlevel (S : NS) (hq : S.q = 5) :
    S.apery = (Finset.range 6).biUnion S.Xlevel := by
  ext x
  constructor
  · intro hx
    have hap := (S.mem_apery).1 hx
    obtain ⟨j, hj5, hlev⟩ := Depth5Bands.exists_level_of_apery (S := S) hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      (S.mem_Xlevel).2 ⟨hx, hlev⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
    exact ((S.mem_Xlevel).1 hxj).1

lemma apery_card_eq_sum_Xlevel (S : NS) (hq : S.q = 5) :
    S.mult = ∑ j ∈ Finset.range 6, (S.Xlevel j).card := by
  rw [← S.apery_card, apery_eq_biUnion_Xlevel S hq, Finset.card_biUnion]
  intro i hi j hj hij
  exact Finset.disjoint_left.mpr (fun x hxi hxj =>
    hij (inLevel_unique ((S.mem_Xlevel).1 hxi).2 ((S.mem_Xlevel).1 hxj).2))

lemma mult_eq_sum_alpha_p5 (S : NS) (hq : S.q = 5) :
    S.mult = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 + S.alpha 5 + S.p 5 := by
  have hap := apery_card_eq_sum_Xlevel S hq
  have hsum : (∑ j ∈ Finset.range 6, (S.Xlevel j).card) =
      (S.Xlevel 0).card + (S.Xlevel 1).card + (S.Xlevel 2).card +
        (S.Xlevel 3).card + (S.Xlevel 4).card + (S.Xlevel 5).card := by
    norm_num [Finset.sum_range_succ, add_assoc]
  rw [hsum] at hap
  have h0 : (S.Xlevel 0).card = 1 := by rw [Xlevel_zero_eq]; simp
  have h1 : S.alpha 1 = (S.Xlevel 1).card := by unfold NS.alpha; rw [if_pos (by omega)]
  have h2 : S.alpha 2 = (S.Xlevel 2).card := by unfold NS.alpha; rw [if_pos (by omega)]
  have h3 : S.alpha 3 = (S.Xlevel 3).card := by unfold NS.alpha; rw [if_pos (by omega)]
  have h4 : S.alpha 4 = (S.Xlevel 4).card := by unfold NS.alpha; rw [if_pos (by omega)]
  have h5 := Xlevel5_card_eq S hq
  rw [h0, ← h1, ← h2, ← h3, ← h4, h5] at hap
  omega

lemma W0_sub_phi_eq_G {S : NS} (hq : S.q = 5) (hp1 : S.p 1 = 1)
    {a z b u v d e g : ℕ} (hp2 : S.p 2 = a) (hp3 : S.p 3 = z)
    (hα1 : S.alpha 1 = 0)
    (hα2 : S.alpha 2 = a) (hα3 : S.alpha 3 = z + b)
    (hα4 : S.alpha 4 = u + d) (hα5 : S.alpha 5 = v + e + g)
    (hn : S.Pleft.card = 1 + a + z) :
    (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card =
      Depth5General.G (S.Pleft.card : ℚ) (z : ℚ) (b : ℚ) (u : ℚ) (v : ℚ)
        (d : ℚ) (e : ℚ) (g : ℚ) (S.rho : ℚ) := by
  have hdq := q5_dq S hq
  have hL := q5_L_card S hq
  have hdqQ : (S.dq : ℚ) =
      1 + (S.alpha 1 : ℚ) + (S.alpha 2 : ℚ) + (S.alpha 3 : ℚ) +
        (S.alpha 4 : ℚ) + (S.alpha 5 : ℚ) := by exact_mod_cast hdq
  have hLQ : (S.L.card : ℚ) =
      5 + 4 * (S.alpha 1 : ℚ) + 3 * (S.alpha 2 : ℚ) +
        2 * (S.alpha 3 : ℚ) + (S.alpha 4 : ℚ) := by exact_mod_cast hL
  have hW0 : (S.W0 : ℚ) =
      (S.Pleft.card : ℚ) * (S.L.card : ℚ) - 5 * (S.dq : ℚ) + (S.rho : ℚ) := by
    unfold NS.W0
    rw [hq]
    push_cast
    ring
  have hphi : Depth5P4.phi S.Pleft.card =
      -((S.Pleft.card.choose 4 : ℚ)) -
        (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) ^ 2 / 2 := rfl
  have hchoose := Depth5Bands.cast_choose_four S.Pleft.card
  rw [hW0, hdqQ, hLQ, hα1, hα2, hα3, hα4, hα5, hphi, hchoose]
  unfold Depth5General.G Depth5General.H
  rw [hn]
  push_cast
  field_simp
  ring

end Depth5Gen
end NumericalSemigroup
