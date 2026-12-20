import NumericalSemigroup.Depth5GenIdentity

/-!
# Depth-five general profiles: the `p_1 = 1` case

Formalizes the analytic inputs of Section 3 of
`results/depth5-phi5-general.md`: the stratum vanishings, the exact
`α`-identities, the sumset caps, the band inequalities, the bounds on
`e` and `g`, and the final `W_0 ≥ Φ_5(n)` conclusion.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5

noncomputable section

variable {S : NS}

lemma mult_mem_Plevel_one : S.mult ∈ S.Plevel 1 := by
  refine (S.mem_Plevel).2 ⟨S.mult_mem, ?_, (S.mem_primitives).2 ?_⟩
  · unfold NS.inLevel
    have := S.rho_lt_mult
    have := S.mult_pos
    omega
  · refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega

lemma mult_inLevel_one : S.inLevel 1 S.mult := by
  unfold NS.inLevel
  have := S.rho_lt_mult
  have := S.mult_pos
  omega

lemma Plevel_one_eq_singleton (hp1 : S.p 1 = 1) :
    S.Plevel 1 = {S.mult} := by
  have hcard : (S.Plevel 1).card = 1 := hp1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hm : S.mult ∈ S.Plevel 1 := mult_mem_Plevel_one
  rw [hx] at hm
  have hxm : x = S.mult := (Finset.mem_singleton.mp hm).symm
  rw [hx, hxm]

lemma Pleft_erase_mult_eq (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    S.Pleft.erase S.mult = S.Plevel 2 ∪ S.Plevel 3 := by
  classical
  have hP1 := Plevel_one_eq_singleton hp1
  have hP4 : S.Plevel 4 = ∅ := by
    have h : (S.Plevel 4).card = 0 := hp4
    exact Finset.card_eq_zero.mp h
  ext x
  constructor
  · intro hx
    rcases Finset.mem_erase.mp hx with ⟨hxm, hxP⟩
    have hxmem := (Finset.ext_iff.mp (Pleft_eq_biUnion_Plevel hq) x).mp hxP
    rcases Finset.mem_biUnion.mp hxmem with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    have hj1 := hj'.1
    have hj2 := hj'.2
    interval_cases j
    · have hx1 : x ∈ S.Plevel 1 := hxj
      rw [hP1] at hx1
      exact absurd (Finset.mem_singleton.mp hx1) hxm
    · exact Finset.mem_union_left _ hxj
    · exact Finset.mem_union_right _ hxj
    · rw [hP4] at hxj; simp at hxj
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hxm
        subst hxm
        have h2 : S.inLevel 2 S.mult := ((S.mem_Plevel).1 hx).2.1
        exact absurd (inLevel_unique h2 mult_inLevel_one) (by norm_num)
      · exact (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hx).2.2,
          Plevel_lt_conductor hq (by norm_num) (by norm_num) hx⟩
    · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hxm
        subst hxm
        have h3 : S.inLevel 3 S.mult := ((S.mem_Plevel).1 hx).2.1
        exact absurd (inLevel_unique h3 mult_inLevel_one) (by norm_num)
      · exact (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hx).2.2,
          Plevel_lt_conductor hq (by norm_num) (by norm_num) hx⟩

/-- Every stratum element in positive degree is at least `r(2m-ρ)` under
the `p_1 = 1, p_4 = 0` hypothesis. -/
lemma gStratum_ge_B (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0)
    {j r x : ℕ} (hj : 1 ≤ j) (hx : x ∈ gStratum S S.Pleft j r) :
    r * (2 * S.mult - S.rho) ≤ x := by
  rcases (mem_gStratum.mp hx) with ⟨hxa, hexact, -⟩
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hap := Xlevel_isApery hxX
  have hxge : S.mult ≤ x := Xlevel_ge_mult hj hxX
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro h
    rcases hap.2 with hlt | hnot
    · omega
    · exact hnot h.2
  have hxer := sumExact_erase_mult (Pleft_subset_S S) hexact hnot
  rw [Pleft_erase_mult_eq hq hp1 hp4] at hxer
  exact sumExact_ge (m := 2 * S.mult - S.rho) (fun a ha => by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact ((S.mem_Plevel).1 ha).2.1.1
    · have h2 := ((S.mem_Plevel).1 ha).2.1.1
      omega) hxer

lemma gbeta_two_two_eq_zero (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 2 2 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hge := gStratum_ge_B hq hp1 hp4 (j := 2) (r := 2) (by norm_num) hx
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 2 (mem_gStratum.mp hx).1
  have hup := ((S.mem_Xlevel).1 hxX).2.2
  have := S.rho_lt_mult
  omega

lemma gbeta_three_three_eq_zero (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 3 3 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hge := gStratum_ge_B hq hp1 hp4 (j := 3) (r := 3) (by norm_num) hx
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 3 (mem_gStratum.mp hx).1
  have hup := ((S.mem_Xlevel).1 hxX).2.2
  have := S.rho_lt_mult
  omega

lemma gbeta_four_four_eq_zero (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 4 4 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hge := gStratum_ge_B hq hp1 hp4 (j := 4) (r := 4) (by norm_num) hx
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 4 (mem_gStratum.mp hx).1
  have hup := ((S.mem_Xlevel).1 hxX).2.2
  have := S.rho_lt_mult
  omega

lemma gbeta_five_five_eq_zero (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 5 5 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hge := gStratum_ge_B hq hp1 hp4 (j := 5) (r := 5) (by norm_num) hx
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 5 (mem_gStratum.mp hx).1
  have hup := ((S.mem_Xlevel).1 hxX).2.2
  have := S.rho_lt_mult
  omega


/-- The exact `α`-identities in the `p_1 = 1, p_4 = 0` case. -/
lemma p1one_alpha_eqs (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    S.alpha 1 = 0 ∧ S.alpha 2 = S.p 2 ∧
    S.alpha 3 = S.p 3 + gbeta S S.Pleft 3 2 ∧
    S.alpha 4 = gbeta S S.Pleft 4 2 + gbeta S S.Pleft 4 3 ∧
    S.alpha 5 = gbeta S S.Pleft 5 2 + gbeta S S.Pleft 5 3 +
      gbeta S S.Pleft 5 4 := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := gbeta_one_eq S hq
  have h22 := gbeta_two_two_eq_zero (S := S) hq hp1 hp4
  have h33 := gbeta_three_three_eq_zero (S := S) hq hp1 hp4
  have h44 := gbeta_four_four_eq_zero (S := S) hq hp1 hp4
  have h55 := gbeta_five_five_eq_zero (S := S) hq hp1 hp4
  have h51 := gbeta_five_one_eq_zero S hq
  have hα1 : S.alpha 1 = 0 := by
    rw [alpha_one_eq S hq, hp1]
  have hα2 : S.alpha 2 = S.p 2 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 2) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 2 = {1, 2} by decide]
    simp [hg2, h22]
  have hα3 : S.alpha 3 = S.p 3 + gbeta S S.Pleft 3 2 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 3) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [hg3, h33]
  have hα4 : S.alpha 4 = gbeta S S.Pleft 4 2 + gbeta S S.Pleft 4 3 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 4) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp [hg4, hp4, h44]
  have hα5 : S.alpha 5 = gbeta S S.Pleft 5 2 + gbeta S S.Pleft 5 3 +
      gbeta S S.Pleft 5 4 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 5) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp [h51, h55]
    omega
  exact ⟨hα1, hα2, hα3, hα4, hα5⟩

lemma p1one_T2 (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 3 2 + gbeta S S.Pleft 4 2 + gbeta S S.Pleft 5 2 ≤
      S.Pleft.card.choose 2 := by
  have h := sum_gbeta_le_choose (S := S) hq (r := 2) (by norm_num)
  have h22 := gbeta_two_two_eq_zero (S := S) hq hp1 hp4
  have hsum : ∑ j ∈ Finset.Icc 2 5, gbeta S S.Pleft j 2 =
      gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2 + gbeta S S.Pleft 4 2 +
        gbeta S S.Pleft 5 2 := by
    rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]
    simp
    omega
  rw [hsum, h22] at h
  simpa using h

/-- The multiset `B = P_2 ∪ P_3` lower bound. -/
lemma B_ge (a : ℕ) (ha : a ∈ S.Plevel 2 ∪ S.Plevel 3) :
    2 * S.mult - S.rho ≤ a := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ((S.mem_Plevel).1 ha).2.1.1
  · have h := ((S.mem_Plevel).1 ha).2.1.1
    omega

lemma B_subset_S (a : ℕ) (ha : a ∈ S.Plevel 2 ∪ S.Plevel 3) : a ∈ S := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ((S.mem_Plevel).1 ha).1
  · exact ((S.mem_Plevel).1 ha).1

/-- Multiplicity formula in the `p_1 = 1, p_4 = 0` case. -/
lemma p1one_mult_eq (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    S.mult = S.Pleft.card +
      gbeta S S.Pleft 3 2 + gbeta S S.Pleft 4 2 + gbeta S S.Pleft 5 2 +
      gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 + gbeta S S.Pleft 5 4 +
      S.p 5 := by
  have hm := mult_eq_sum_alpha_p5 S hq
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := p1one_alpha_eqs (S := S) hq hp1 hp4
  have hn := Pleft_card_eq_profile hq hp4
  rw [hp1] at hn
  rw [hα1, hα2, hα3, hα4, hα5] at hm
  omega

/-- In the low regime `2ρ ≤ m`, the stratum count `e = β_{5,3}` is at most `2ρ`. -/
lemma gbeta_five_three_le_two_rho (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 5 3 ≤ 2 * S.rho := by
  by_cases hcase : 2 * S.rho ≤ S.mult
  · have hsub : gStratum S S.Pleft 5 3 ⊆
        Finset.Ico (6 * S.mult - 3 * S.rho) (6 * S.mult - S.rho) := by
      intro x hx
      rw [Finset.mem_Ico]
      constructor
      · have hge := gStratum_ge_B hq hp1 hp4 (j := 5) (r := 3) (by norm_num) hx
        have : 3 * (2 * S.mult - S.rho) = 6 * S.mult - 3 * S.rho := by omega
        omega
      · have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 5 (mem_gStratum.mp hx).1
        exact ((S.mem_Xlevel).1 hxX).2.2
    have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
    have hlen : (6 * S.mult - S.rho) - (6 * S.mult - 3 * S.rho) = 2 * S.rho := by
      have := S.rho_lt_mult
      omega
    rw [hlen] at hcard
    exact hcard
  · have hgt : S.mult < 2 * S.rho := by omega
    have hsub : gStratum S S.Pleft 5 3 ⊆
        Finset.Ico (5 * S.mult - S.rho) (6 * S.mult - S.rho) := by
      intro x hx
      rw [Finset.mem_Ico]
      have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 5 (mem_gStratum.mp hx).1
      have hlev := ((S.mem_Xlevel).1 hxX).2
      exact ⟨hlev.1, hlev.2⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
    have hlen : (6 * S.mult - S.rho) - (5 * S.mult - S.rho) = S.mult := by
      have := S.rho_lt_mult
      have := S.mult_pos
      omega
    rw [hlen] at hcard
    change (gStratum S S.Pleft 5 3).card ≤ 2 * S.rho
    omega

/-- Refined triple-type cap: `d + e ≤ C(p_2+2,3) + p_3 C(p_2+1,2)`. -/
lemma p1one_T3_cap (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 ≤
      (S.p 2 + 2).choose 3 + S.p 3 * (S.p 2 + 1).choose 2 := by
  classical
  let P2 := S.Plevel 2
  let P3 := S.Plevel 3
  let img1 := (P2.sym 3).image (fun m : Sym ℕ 3 => Depth5Bands.symSum m)
  let img2 := ((P2.sym 2) ×ˢ P3).image
    (fun q : Sym ℕ 2 × ℕ => Depth5Bands.symSum q.1 + q.2)
  let Img := img1 ∪ img2
  have hsub : gStratum S S.Pleft 4 3 ∪ gStratum S S.Pleft 5 3 ⊆ Img := by
    have key : ∀ j, (j = 4 ∨ j = 5) → ∀ x,
        x ∈ gStratum S S.Pleft j 3 → x ∈ Img := by
      intro j hj x hx
      rcases (mem_gStratum.mp hx) with ⟨hxa, hexact, -⟩
      have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
      have hap := Xlevel_isApery hxX
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by omega) hxX
      have hup := ((S.mem_Xlevel).1 hxX).2.2
      have hxlt : x < 6 * S.mult - S.rho := by
        have hmul : (j + 1) * S.mult ≤ 6 * S.mult :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
        intro h
        rcases hap.2 with hlt | hn
        · omega
        · exact hn h.2
      have hxer := sumExact_erase_mult (Pleft_subset_S S) hexact hnot
      rw [Pleft_erase_mult_eq hq hp1 hp4] at hxer
      rw [Depth5Bands.sumExact_eq_image_symSum] at hxer
      rcases Finset.mem_image.mp hxer with ⟨m, hm, hmsum⟩
      have hmAB : ∀ y ∈ (m : Multiset ℕ), y ∈ P2 ∪ P3 := Finset.mem_sym_iff.mp hm
      obtain ⟨a, m2, rfl⟩ := m.exists_eq_cons_of_succ (n := 2)
      obtain ⟨b, m1, rfl⟩ := m2.exists_eq_cons_of_succ (n := 1)
      obtain ⟨c, m0, rfl⟩ := m1.exists_eq_cons_of_succ (n := 0)
      have h0sum : (m0 : Multiset ℕ).sum = 0 := by
        have h : (m0 : Multiset ℕ) = 0 := by
          apply Multiset.card_eq_zero.mp
          exact m0.2
        rw [h]; simp
      have hms : x = a + b + c := by
        rw [← hmsum]
        simp [Depth5Bands.symSum, Sym.coe_cons, h0sum]
        omega
      have haAB : a ∈ P2 ∪ P3 := hmAB a (by simp)
      have hbAB : b ∈ P2 ∪ P3 := hmAB b (by simp)
      have hcAB : c ∈ P2 ∪ P3 := hmAB c (by simp)
      have halo := B_ge a haAB
      have hblo := B_ge b hbAB
      have hclo := B_ge c hcAB
      have ha2 : a ∈ P2 ∨ a ∈ P3 := Finset.mem_union.mp haAB
      have hb2 : b ∈ P2 ∨ b ∈ P3 := Finset.mem_union.mp hbAB
      have hc2 : c ∈ P2 ∨ c ∈ P3 := Finset.mem_union.mp hcAB
      have hzero0 : (m0 : Multiset ℕ) = 0 := by
        apply Multiset.card_eq_zero.mp
        exact m0.2
      rcases ha2 with haP2 | haP3 <;> rcases hb2 with hbP2 | hbP3 <;>
        rcases hc2 with hcP2 | hcP3
      · -- all in P2
        apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨Sym.cons a (Sym.cons b (Sym.cons c m0)), ?_, ?_⟩
        · rw [Finset.mem_sym_iff]
          intro y hy
          simp [Sym.coe_cons] at hy
          rcases hy with rfl | rfl | rfl | hy0
          · exact haP2
          · exact hbP2
          · exact hcP2
          · change y ∈ (m0 : Multiset ℕ) at hy0
            rw [hzero0] at hy0; simp at hy0
        · exact hmsum
      · -- only c in P3
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(Sym.cons a (Sym.cons b m0), c), ?_, ?_⟩
        · apply Finset.mem_product.mpr
          refine ⟨?_, hcP3⟩
          rw [Finset.mem_sym_iff]
          intro y hy
          simp [Sym.coe_cons] at hy
          rcases hy with rfl | rfl | hy0
          · exact haP2
          · exact hbP2
          · change y ∈ (m0 : Multiset ℕ) at hy0
            rw [hzero0] at hy0; simp at hy0
        · simp [Depth5Bands.symSum, Sym.coe_cons, hzero0]
          omega
      · -- only b in P3
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(Sym.cons a (Sym.cons c m0), b), ?_, ?_⟩
        · apply Finset.mem_product.mpr
          refine ⟨?_, hbP3⟩
          rw [Finset.mem_sym_iff]
          intro y hy
          simp [Sym.coe_cons] at hy
          rcases hy with rfl | rfl | hy0
          · exact haP2
          · exact hcP2
          · change y ∈ (m0 : Multiset ℕ) at hy0
            rw [hzero0] at hy0; simp at hy0
        · simp [Depth5Bands.symSum, Sym.coe_cons, hzero0]
          omega
      · exfalso
        have hb3' := ((S.mem_Plevel).1 hbP3).2.1.1
        have hc3' := ((S.mem_Plevel).1 hcP3).2.1.1
        have := S.rho_lt_mult
        omega
      · -- only a in P3
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(Sym.cons b (Sym.cons c m0), a), ?_, ?_⟩
        · apply Finset.mem_product.mpr
          refine ⟨?_, haP3⟩
          rw [Finset.mem_sym_iff]
          intro y hy
          simp [Sym.coe_cons] at hy
          rcases hy with rfl | rfl | hy0
          · exact hbP2
          · exact hcP2
          · change y ∈ (m0 : Multiset ℕ) at hy0
            rw [hzero0] at hy0; simp at hy0
        · simp [Depth5Bands.symSum, Sym.coe_cons, hzero0]
          omega
      · exfalso
        have ha3' := ((S.mem_Plevel).1 haP3).2.1.1
        have hc3' := ((S.mem_Plevel).1 hcP3).2.1.1
        have := S.rho_lt_mult
        omega
      · exfalso
        have ha3' := ((S.mem_Plevel).1 haP3).2.1.1
        have hb3' := ((S.mem_Plevel).1 hbP3).2.1.1
        have := S.rho_lt_mult
        omega
      · exfalso
        have ha3' := ((S.mem_Plevel).1 haP3).2.1.1
        have hb3' := ((S.mem_Plevel).1 hbP3).2.1.1
        have := S.rho_lt_mult
        omega
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact key 4 (Or.inl rfl) x hx
    · exact key 5 (Or.inr rfl) x hx
  have hdisj : Disjoint (gStratum S S.Pleft 4 3) (gStratum S S.Pleft 5 3) :=
    gStratum_disjoint_level (by norm_num : (4 : ℕ) ≠ 5)
  have hImg : Img.card ≤ (P2.sym 3).card + (P2.sym 2 ×ˢ P3).card := by
    unfold Img img1 img2
    calc ((P2.sym 3).image (fun m : Sym ℕ 3 => Depth5Bands.symSum m) ∪
          ((P2.sym 2) ×ˢ P3).image
            (fun q : Sym ℕ 2 × ℕ => Depth5Bands.symSum q.1 + q.2)).card
        ≤ ((P2.sym 3).image (fun m : Sym ℕ 3 => Depth5Bands.symSum m)).card +
          (((P2.sym 2) ×ˢ P3).image
            (fun q : Sym ℕ 2 × ℕ => Depth5Bands.symSum q.1 + q.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (P2.sym 3).card + ((P2.sym 2) ×ˢ P3).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
  have hP2card : P2.card = S.p 2 := rfl
  have hP3card : P3.card = S.p 3 := rfl
  have hc23 : (P2.sym 3).card = (S.p 2 + 2).choose 3 := by
    rw [Depth5Bands.card_sym, hP2card]
    have h : S.p 2 + 3 - 1 = S.p 2 + 2 := by omega
    rw [h]
  have hc22 : (P2.sym 2).card = (S.p 2 + 1).choose 2 := by
    rw [Depth5Bands.card_sym, hP2card]
    have h : S.p 2 + 2 - 1 = S.p 2 + 1 := by omega
    rw [h]
  rw [Finset.card_product, hc23, hc22, hP3card] at hImg
  calc gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3
      = (gStratum S S.Pleft 4 3 ∪ gStratum S S.Pleft 5 3).card := by
          rw [Finset.card_union_of_disjoint hdisj]; rfl
    _ ≤ Img.card := Finset.card_le_card hsub
    _ ≤ (S.p 2 + 2).choose 3 + (S.p 2 + 1).choose 2 * S.p 3 := hImg
    _ = (S.p 2 + 2).choose 3 + S.p 3 * (S.p 2 + 1).choose 2 := by
          rw [Nat.mul_comm]


/-- In the `p_1 = 1, p_4 = 0` case, every degree-4 survivor in level 5 uses
only `P_2` summands. -/
lemma gStratum_five_four_subset_P2 (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    gStratum S S.Pleft 5 4 ⊆ sumExact (S.Plevel 2) 4 := by
  classical
  intro x hx
  rcases (mem_gStratum.mp hx) with ⟨hxa, hexact, -⟩
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 5 hxa
  have hap := Xlevel_isApery hxX
  have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hxX
  have hup := ((S.mem_Xlevel).1 hxX).2.2
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro h
    rcases hap.2 with hlt | hn
    · omega
    · exact hn h.2
  have hxer := sumExact_erase_mult (Pleft_subset_S S) hexact hnot
  rw [Pleft_erase_mult_eq hq hp1 hp4] at hxer
  rw [Depth5Bands.sumExact_eq_image_symSum] at hxer
  rcases Finset.mem_image.mp hxer with ⟨m, hm, hmsum⟩
  have hmAB : ∀ y ∈ (m : Multiset ℕ), y ∈ S.Plevel 2 ∪ S.Plevel 3 :=
    Finset.mem_sym_iff.mp hm
  obtain ⟨a, m3, rfl⟩ := m.exists_eq_cons_of_succ (n := 3)
  obtain ⟨b, m2, rfl⟩ := m3.exists_eq_cons_of_succ (n := 2)
  obtain ⟨c, m1, rfl⟩ := m2.exists_eq_cons_of_succ (n := 1)
  obtain ⟨d, m0, rfl⟩ := m1.exists_eq_cons_of_succ (n := 0)
  have hzero0 : (m0 : Multiset ℕ) = 0 := by
    apply Multiset.card_eq_zero.mp
    exact m0.2
  have hms : a + b + c + d = x := by
    rw [← hmsum]
    simp [Depth5Bands.symSum, Sym.coe_cons, hzero0]
    omega
  have haAB : a ∈ S.Plevel 2 ∪ S.Plevel 3 := hmAB a (by simp)
  have hbAB : b ∈ S.Plevel 2 ∪ S.Plevel 3 := hmAB b (by simp)
  have hcAB : c ∈ S.Plevel 2 ∪ S.Plevel 3 := hmAB c (by simp)
  have hdAB : d ∈ S.Plevel 2 ∪ S.Plevel 3 := hmAB d (by simp)
  have halo := B_ge a haAB
  have hblo := B_ge b hbAB
  have hclo := B_ge c hcAB
  have hdlo := B_ge d hdAB
  have ha2 : a ∈ S.Plevel 2 := by
    rcases Finset.mem_union.mp haAB with h | h
    · exact h
    · exfalso
      have ha3 := ((S.mem_Plevel).1 h).2.1.1
      have := S.rho_lt_mult
      omega
  have hb2 : b ∈ S.Plevel 2 := by
    rcases Finset.mem_union.mp hbAB with h | h
    · exact h
    · exfalso
      have hb3 := ((S.mem_Plevel).1 h).2.1.1
      have := S.rho_lt_mult
      omega
  have hc2 : c ∈ S.Plevel 2 := by
    rcases Finset.mem_union.mp hcAB with h | h
    · exact h
    · exfalso
      have hc3 := ((S.mem_Plevel).1 h).2.1.1
      have := S.rho_lt_mult
      omega
  have hd2 : d ∈ S.Plevel 2 := by
    rcases Finset.mem_union.mp hdAB with h | h
    · exact h
    · exfalso
      have hd3 := ((S.mem_Plevel).1 h).2.1.1
      have := S.rho_lt_mult
      omega
  rw [Depth5Bands.sumExact_eq_image_symSum]
  refine Finset.mem_image.mpr ⟨Sym.cons a (Sym.cons b (Sym.cons c (Sym.cons d m0))),
    ?_, hmsum⟩
  rw [Finset.mem_sym_iff]
  intro y hy
  simp [Sym.coe_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | hy0
  · exact ha2
  · exact hb2
  · exact hc2
  · exact hd2
  · change y ∈ (m0 : Multiset ℕ) at hy0
    rw [hzero0] at hy0; simp at hy0

/-- Low regime (`3ρ ≤ 2m`): `g = β_{5,4} = 0`. -/
lemma gbeta_five_four_eq_zero_low (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0)
    (hlow : 3 * S.rho ≤ 2 * S.mult) :
    gbeta S S.Pleft 5 4 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hge := gStratum_ge_B hq hp1 hp4 (j := 5) (r := 4) (by norm_num) hx
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S 5 (mem_gStratum.mp hx).1
  have hup := ((S.mem_Xlevel).1 hxX).2.2
  omega

/-- High regime (`3ρ > 2m`): `g ≤ 3ρ - 2m`. -/
lemma gbeta_five_four_le_high (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0)
    (hhigh : 2 * S.mult < 3 * S.rho) :
    gbeta S S.Pleft 5 4 ≤ 3 * S.rho - 2 * S.mult := by
  have hsub : gStratum S S.Pleft 5 4 ⊆
      Finset.Ico (8 * S.mult - 4 * S.rho) (6 * S.mult - S.rho) := by
    intro x hx
    rw [Finset.mem_Ico]
    constructor
    · have hxP2 := gStratum_five_four_subset_P2 hq hp1 hp4 hx
      have hge := sumExact_ge (m := 2 * S.mult - S.rho)
        (fun a ha => ((S.mem_Plevel).1 ha).2.1.1) hxP2
      have : 4 * (2 * S.mult - S.rho) = 8 * S.mult - 4 * S.rho := by omega
      omega
    · exact ((S.mem_Xlevel).1
        (Depth5Bands.aperyLevel_subset_Xlevel S 5 (mem_gStratum.mp hx).1)).2.2
  have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
  have hlen : (6 * S.mult - S.rho) - (8 * S.mult - 4 * S.rho) =
      3 * S.rho - 2 * S.mult := by
    have hr := S.rho_lt_mult
    have h1 : 4 * S.rho ≤ 8 * S.mult := by omega
    have h2 : 2 * S.mult ≤ 3 * S.rho := by omega
    omega
  rw [hlen] at hcard
  exact hcard

/-- The three band inequalities `(3.3)` in the `p_1 = 1` case. -/
lemma p1one_band_ineqs (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0) :
    (3 * gbeta S S.Pleft 4 3 ≤ (S.p 2 + 2) * gbeta S S.Pleft 3 2) ∧
    (4 * gbeta S S.Pleft 5 4 ≤ (S.p 2 + 3) * gbeta S S.Pleft 4 3) ∧
    (3 * (gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3) ≤
      (S.Pleft.card + 1) * (gbeta S S.Pleft 3 2 + gbeta S S.Pleft 4 2)) := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := gbeta_one_eq S hq
  have h22 := gbeta_two_two_eq_zero (S := S) hq hp1 hp4
  have h33 := gbeta_three_three_eq_zero (S := S) hq hp1 hp4
  have h44 := gbeta_four_four_eq_zero (S := S) hq hp1 hp4
  have h1 := card_bandSurv_one (S := S) hq
  have hsubP : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hgeP : ∀ a ∈ S.Pleft, S.mult ≤ a := Pleft_ge_mult S
  -- cardinality evaluations
  have hb21 : (bandSurv S S.Pleft 2 1).card = S.p 2 := by
    rw [h1.2.1, hp1]; omega
  have hb22 : (bandSurv S S.Pleft 2 2).card = gbeta S S.Pleft 3 2 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 2 (min 5 (2 + 2 - 1)) = {2, 3} by decide]
    simp [h22]
  have hb23 : (bandSurv S S.Pleft 2 3).card = gbeta S S.Pleft 4 3 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 3 (min 5 (3 + 2 - 1)) = {3, 4} by decide]
    simp [h33]
  have hb24 : (bandSurv S S.Pleft 2 4).card = gbeta S S.Pleft 5 4 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 4 (min 5 (4 + 2 - 1)) = {4, 5} by decide]
    simp [h44]
  have hb31 : (bandSurv S S.Pleft 3 1).card = S.Pleft.card - 1 := by
    rw [h1.2.2]
    have hn := Pleft_card_eq_profile hq hp4
    rw [hp1] at hn
    omega
  have hb32 : (bandSurv S S.Pleft 3 2).card =
      gbeta S S.Pleft 3 2 + gbeta S S.Pleft 4 2 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 2 (min 5 (2 + 3 - 1)) = {2, 3, 4} by decide]
    simp [h22]
  have hb33 : (bandSurv S S.Pleft 3 3).card =
      gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 3 (min 5 (3 + 3 - 1)) = {3, 4, 5} by decide]
    simp [h33]
  have hb1 := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 2) (by norm_num) (d := 3) (by norm_num)
  have hb2 := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 2) (by norm_num) (d := 4) (by norm_num)
  have hb3 := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 3) (by norm_num) (d := 3) (by norm_num)
  rw [hb21, hb22, hb23] at hb1
  rw [hb21, hb23, hb24] at hb2
  rw [hb31, hb32, hb33] at hb3
  have hcoef1 : S.p 2 + 3 - 1 = S.p 2 + 2 := by omega
  rw [hcoef1] at hb1
  have hcoef2 : S.p 2 + 4 - 1 = S.p 2 + 3 := by omega
  rw [hcoef2] at hb2
  have hcoef3 : (S.Pleft.card - 1) + 3 - 1 = S.Pleft.card + 1 := by
    have : 1 ≤ S.Pleft.card := by
      have := mult_mem_Pleft hq
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rw [hcoef3] at hb3
  exact ⟨hb1, hb2, hb3⟩


/-! ## Rational arithmetic bridges -/

lemma T2_nonneg_nat {n b u v : ℕ} (h : b + u + v ≤ n.choose 2) :
    0 ≤ Depth5General.T2 (n : ℚ) (b : ℚ) (u : ℚ) (v : ℚ) := by
  unfold Depth5General.T2
  have hcast : ((b + u + v : ℕ) : ℚ) ≤ ((n.choose 2 : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [Nat.cast_choose_two] at hcast
  push_cast at hcast ⊢
  linarith

lemma C3_cast_eq (a z : ℕ) :
    Depth5General.C3 ((1 + a + z : ℕ) : ℚ) (z : ℚ) =
      (((a + 2).choose 3 : ℕ) : ℚ) +
        (z : ℚ) * (((a + 1).choose 2 : ℕ) : ℚ) := by
  unfold Depth5General.C3
  have hca : (((1 + a + z : ℕ) : ℚ) - 1 - (z : ℚ)) = (a : ℚ) := by
    push_cast; ring
  simp only [hca]
  have h3 : (((a + 2).choose 3 : ℕ) : ℚ) =
      ((a : ℚ) + 2) * ((a : ℚ) + 1) * (a : ℚ) / 6 := by
    have h := Depth5Bands.cast_choose_three (a + 1) (by omega)
    have h' : (((a + 1) + 1).choose 3 : ℕ) = ((a + 2).choose 3) := by
      have hle : (a + 1) + 1 = a + 2 := by omega
      rw [hle]
    rw [h'] at h
    rw [h]
    push_cast
    ring
  have h2 : (((a + 1).choose 2 : ℕ) : ℚ) = ((a : ℚ) + 1) * (a : ℚ) / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  rw [h3, h2]
  ring

lemma T3_nonneg {n a z d e : ℕ} (hn : n = 1 + a + z)
    (h : d + e ≤ (a + 2).choose 3 + z * (a + 1).choose 2) :
    0 ≤ Depth5General.T3 (n : ℚ) (z : ℚ) (d : ℚ) (e : ℚ) := by
  unfold Depth5General.T3
  have hC := C3_cast_eq a z
  rw [← hn] at hC
  rw [hC]
  have hcast : (d : ℚ) + (e : ℚ) ≤
      ((((a + 2).choose 3 : ℕ) : ℚ) + (z : ℚ) * (((a + 1).choose 2 : ℕ) : ℚ)) := by
    have h' : ((d + e : ℕ) : ℚ) ≤
        (((a + 2).choose 3 + z * (a + 1).choose 2 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  linarith

lemma M33_nonneg_nat {n b u d e : ℕ} (h : 3 * (d + e) ≤ (n + 1) * (b + u)) :
    0 ≤ Depth5General.M33 (n : ℚ) (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) := by
  unfold Depth5General.M33
  have h' : ((3 * (d + e) : ℕ) : ℚ) ≤ (((n + 1) * (b + u) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma M23_nonneg_nat {n b d : ℕ} (h : 3 * d ≤ (n + 1) * b) :
    0 ≤ Depth5General.M23 (n : ℚ) (b : ℚ) (d : ℚ) := by
  unfold Depth5General.M23
  have h' : ((3 * d : ℕ) : ℚ) ≤ (((n + 1) * b : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma M24_nonneg_nat {n d g : ℕ} (h : 4 * g ≤ (n + 2) * d) :
    0 ≤ Depth5General.M24 (n : ℚ) (d : ℚ) (g : ℚ) := by
  unfold Depth5General.M24
  have h' : ((4 * g : ℕ) : ℚ) ≤ (((n + 2) * d : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma bonus0_cast (n z : ℕ) (hn : 3 ≤ n) (hzn : z ≤ n - 1) :
    (n : ℚ) * (z : ℚ) ≤
      Depth5General.lam0 (n : ℚ) * Depth5General.Q (n : ℚ) (z : ℚ) := by
  by_cases hz : z = 0
  · subst hz
    simp [Depth5General.Q]
  · have hz1 : 1 ≤ z := by omega
    have hle : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have hznQ : (z : ℚ) ≤ (n : ℚ) - 1 := by
      have h := Nat.cast_le (α := ℚ).mpr hzn
      rwa [hle] at h
    have h := Depth5General.bonus0_aux (n : ℚ) (z : ℚ) (by exact_mod_cast hn)
      (by exact_mod_cast hz1) hznQ
    linarith

lemma bonus1_cast (n z : ℕ) (hn : 3 ≤ n) (hzn : z ≤ n - 1) :
    (n : ℚ) * (z : ℚ) ≤
      Depth5General.lam1 (n : ℚ) * Depth5General.Q (n : ℚ) (z : ℚ) := by
  by_cases hz : z = 0
  · subst hz
    simp [Depth5General.Q]
  · have hz1 : 1 ≤ z := by omega
    have hle : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    have hznQ : (z : ℚ) ≤ (n : ℚ) - 1 := by
      have h := Nat.cast_le (α := ℚ).mpr hzn
      rwa [hle] at h
    have h := Depth5General.bonus1_aux (n : ℚ) (z : ℚ) (by exact_mod_cast hn)
      (by exact_mod_cast hz1) hznQ
    linarith

/-- **Depth-five general bound in the `p_1 = 1, p_4 = 0` case.** -/
theorem depth5_general_p1one (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0)
    (hn3 : 3 ≤ S.Pleft.card) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  set a := S.p 2
  set z := S.p 3
  set b := gbeta S S.Pleft 3 2
  set u := gbeta S S.Pleft 4 2
  set v := gbeta S S.Pleft 5 2
  set d := gbeta S S.Pleft 4 3
  set e := gbeta S S.Pleft 5 3
  set g := gbeta S S.Pleft 5 4
  have hn : S.Pleft.card = 1 + a + z := by
    have h := Pleft_card_eq_profile hq hp4
    rw [hp1] at h
    simp only [a, z]
    omega
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := p1one_alpha_eqs (S := S) hq hp1 hp4
  have hp2 : S.p 2 = a := rfl
  have hp3 : S.p 3 = z := rfl
  have hα2' : S.alpha 2 = a := hα2
  have hα3' : S.alpha 3 = z + b := by rw [hα3]
  have hα4' : S.alpha 4 = u + d := by rw [hα4]
  have hα5' : S.alpha 5 = v + e + g := by rw [hα5]
  have hG := W0_sub_phi_eq_G (S := S) hq hp1 (a := a) (z := z) (b := b)
    (u := u) (v := v) (d := d) (e := e) (g := g) hp2 hp3 hα1 hα2' hα3' hα4' hα5' hn
  rw [← sub_nonneg]
  rw [hG]
  -- combinatorial inputs
  have hnz : z ≤ S.Pleft.card - 1 := by omega
  have hT2cap := p1one_T2 (S := S) hq hp1 hp4
  have hT3cap := p1one_T3_cap (S := S) hq hp1 hp4
  have hT3cap' : d + e ≤ (a + 2).choose 3 + z * (a + 1).choose 2 := by
    simpa [a, z, d, e] using hT3cap
  have hT2cap' : b + u + v ≤ S.Pleft.card.choose 2 := by
    simpa [b, u, v] using hT2cap
  have hband := p1one_band_ineqs (S := S) hq hp1 hp4
  obtain ⟨hb1, hb2, hb3⟩ := hband
  have hb1' : 3 * d ≤ (a + 2) * b := by simpa [a, b, d] using hb1
  have hb2' : 4 * g ≤ (a + 3) * d := by simpa [a, d, g] using hb2
  have hb3' : 3 * (d + e) ≤ (S.Pleft.card + 1) * (b + u) := by
    simpa [b, u, d, e] using hb3
  have he_le := gbeta_five_three_le_two_rho (S := S) hq hp1 hp4
  by_cases hlow : 3 * S.rho ≤ 2 * S.mult
  · have hg0 := gbeta_five_four_eq_zero_low (S := S) hq hp1 hp4 hlow
    have hres := Depth5General.low_nonneg
      (n := (S.Pleft.card : ℚ)) (z := (z : ℚ)) (b := (b : ℚ)) (u := (u : ℚ))
      (v := (v : ℚ)) (d := (d : ℚ)) (e := (e : ℚ)) (rho := (S.rho : ℚ))
      (by exact_mod_cast hn3) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)
      (T2_nonneg_nat hT2cap')
      (T3_nonneg hn hT3cap')
      (M33_nonneg_nat hb3')
      (by exact_mod_cast he_le)
      (bonus0_cast S.Pleft.card z hn3 hnz)
    have hgQ : (g : ℚ) = 0 := by exact_mod_cast hg0
    simpa [hgQ] using hres
  · have hgt : 2 * S.mult < 3 * S.rho := by omega
    have hg_high := gbeta_five_four_le_high (S := S) hq hp1 hp4 hgt
    have hm := p1one_mult_eq (S := S) hq hp1 hp4
    have hmQ : (S.mult : ℚ) = (S.Pleft.card : ℚ) + (b : ℚ) + (u : ℚ) +
        (v : ℚ) + (d : ℚ) + (e : ℚ) + (g : ℚ) + (S.p 5 : ℚ) := by
      have hm' := congrArg (fun x : ℕ => (x : ℚ)) hm
      push_cast at hm'
      simpa [b, u, v, d, e, g] using hm'
    have hmg : (g : ℚ) ≤ 3 * (S.rho : ℚ) -
        2 * ((S.Pleft.card : ℚ) + (b : ℚ) + (u : ℚ) + (v : ℚ) + (d : ℚ) +
          (e : ℚ) + (g : ℚ) + (S.p 5 : ℚ)) := by
      have hgold : (g : ℚ) ≤ 3 * (S.rho : ℚ) - 2 * (S.mult : ℚ) := by
        have hcast : (g : ℚ) ≤ ((3 * S.rho - 2 * S.mult : ℕ) : ℚ) := by
          exact_mod_cast hg_high
        rw [Nat.cast_sub (by omega : 2 * S.mult ≤ 3 * S.rho)] at hcast
        push_cast at hcast
        linarith
      rw [hmQ] at hgold
      exact hgold
    have hM23 : 0 ≤ Depth5General.M23 (S.Pleft.card : ℚ) (b : ℚ) (d : ℚ) := by
      apply M23_nonneg_nat
      have hle : a + 2 ≤ S.Pleft.card + 1 := by omega
      calc 3 * d ≤ (a + 2) * b := hb1'
        _ ≤ (S.Pleft.card + 1) * b := Nat.mul_le_mul_right b hle
    have hM24 : 0 ≤ Depth5General.M24 (S.Pleft.card : ℚ) (d : ℚ) (g : ℚ) := by
      apply M24_nonneg_nat
      have hle : a + 3 ≤ S.Pleft.card + 2 := by omega
      calc 4 * g ≤ (a + 3) * d := hb2'
        _ ≤ (S.Pleft.card + 2) * d := Nat.mul_le_mul_right d hle
    have hres := Depth5General.high_nonneg
      (n := (S.Pleft.card : ℚ)) (z := (z : ℚ)) (b := (b : ℚ)) (u := (u : ℚ))
      (v := (v : ℚ)) (d := (d : ℚ)) (e := (e : ℚ)) (g := (g : ℚ))
      (rho := (S.rho : ℚ)) (p5 := (S.p 5 : ℚ))
      (by exact_mod_cast hn3) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (T2_nonneg_nat hT2cap')
      (T3_nonneg hn hT3cap')
      hM23 hM24 (M33_nonneg_nat hb3')
      hmg
      (bonus1_cast S.Pleft.card z hn3 hnz)
    exact hres


end

end Depth5Gen
end NumericalSemigroup
