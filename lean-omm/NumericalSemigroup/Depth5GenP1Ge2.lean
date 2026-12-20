import NumericalSemigroup.Depth5GenP1One

/-!
# Depth-five general profiles: the `p_1 ≥ 2` case (combinatorics)

Exact-length strata, sumset caps, band inequalities and the fourfold caps
from Section 4 of `results/depth5-phi5-general.md`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5

noncomputable section

variable {S : NS}

lemma Pleft_eq_levels_123 (hq : S.q = 5) (hp4 : S.p 4 = 0) :
    S.Pleft = S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3 := by
  have hP4 : S.Plevel 4 = ∅ := by
    have h : (S.Plevel 4).card = 0 := hp4
    exact Finset.card_eq_zero.mp h
  have heq := Pleft_eq_biUnion_Plevel hq
  ext x
  rw [heq]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union]
  constructor
  · rintro ⟨j, ⟨hj1, hj4⟩, hxj⟩
    interval_cases j
    · exact Or.inl (Or.inl hxj)
    · exact Or.inl (Or.inr hxj)
    · exact Or.inr hxj
    · rw [hP4] at hxj; simp at hxj
  · intro hx
    rcases hx with (hx | hx) | hx
    · exact ⟨1, ⟨le_rfl, by norm_num⟩, hx⟩
    · exact ⟨2, ⟨by norm_num, by norm_num⟩, hx⟩
    · exact ⟨3, ⟨by norm_num, by norm_num⟩, hx⟩

lemma Pleft_erase_mult_eq_ge2 (hq : S.q = 5) (hp4 : S.p 4 = 0) :
    S.Pleft.erase S.mult =
      (S.Plevel 1).erase S.mult ∪ S.Plevel 2 ∪ S.Plevel 3 := by
  classical
  have hm2 : S.mult ∉ S.Plevel 2 := by
    intro h
    exact absurd (inLevel_unique ((S.mem_Plevel).1 h).2.1 mult_inLevel_one) (by norm_num)
  have hm3 : S.mult ∉ S.Plevel 3 := by
    intro h
    exact absurd (inLevel_unique ((S.mem_Plevel).1 h).2.1 mult_inLevel_one) (by norm_num)
  ext x
  constructor
  · intro hx
    rcases Finset.mem_erase.mp hx with ⟨hxm, hxP⟩
    have hx' := hxP
    rw [Pleft_eq_levels_123 hq hp4] at hx'
    rcases Finset.mem_union.mp hx' with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_erase.mpr ⟨hxm, hx1⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr hx2)))
    · exact Finset.mem_union.mpr (Or.inr hx3)
  · intro hx
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · rcases Finset.mem_erase.mp hx1 with ⟨hxm, hx1'⟩
        refine Finset.mem_erase.mpr ⟨hxm, ?_⟩
        rw [Pleft_eq_levels_123 hq hp4]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx1')))
      · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro h; subst h; exact hm2 hx2
        · rw [Pleft_eq_levels_123 hq hp4]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx2)))
    · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h; subst h; exact hm3 hx3
      · rw [Pleft_eq_levels_123 hq hp4]
        exact Finset.mem_union.mpr (Or.inr hx3)

lemma Plevel1_erase_card (S : NS) (hq : 2 ≤ S.q) :
    ((S.Plevel 1).erase S.mult).card = S.p 1 - 1 := by
  have hp := Plevel_one_eq (S := S) hq
  have her : (S.Plevel 1).erase S.mult = S.Xlevel 1 := by
    rw [hp]
    exact erase_mult_firstLevelPrims S
  rw [her]
  have hpcard := congrArg Finset.card hp
  rw [Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)] at hpcard
  unfold NS.p
  omega

/-- Elements of `Pleft \\ {m}` are at least `m+1`. -/
lemma Pleft_erase_ge_succ (a : ℕ) (ha : a ∈ S.Pleft.erase S.mult) :
    S.mult + 1 ≤ a := by
  rcases Finset.mem_erase.mp ha with ⟨hne, hP⟩
  have hprim := (S.mem_primitives).1 ((S.mem_Pleft).1 hP).1
  have hge := S.mult_le hprim.1 hprim.2.1
  have hne' : a ≠ S.mult := hne
  omega

/-- Elements of `P_2 ∪ P_3` are at least `2m-ρ`. -/
lemma P2P3_ge (a : ℕ) (ha : a ∈ S.Plevel 2 ∪ S.Plevel 3) :
    2 * S.mult - S.rho ≤ a := B_ge a ha

/-- General `α`-identities in the `p_1 ≥ 2, p_4 = 0` case. -/
lemma p1ge2_alpha_eqs (hq : S.q = 5) (hp4 : S.p 4 = 0) :
    S.alpha 1 = S.p 1 - 1 ∧
    S.alpha 2 = S.p 2 + gbeta S S.Pleft 2 2 ∧
    S.alpha 3 = S.p 3 + gbeta S S.Pleft 3 2 + gbeta S S.Pleft 3 3 ∧
    S.alpha 4 = gbeta S S.Pleft 4 2 + gbeta S S.Pleft 4 3 +
      gbeta S S.Pleft 4 4 ∧
    S.alpha 5 = gbeta S S.Pleft 5 2 + gbeta S S.Pleft 5 3 +
      gbeta S S.Pleft 5 4 + gbeta S S.Pleft 5 5 := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := gbeta_one_eq S hq
  have h51 := gbeta_five_one_eq_zero S hq
  have hα1 : S.alpha 1 = S.p 1 - 1 := alpha_one_eq S hq
  have hα2 : S.alpha 2 = S.p 2 + gbeta S S.Pleft 2 2 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 2) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 2 = {1, 2} by decide]
    simp [hg2]
  have hα3 : S.alpha 3 = S.p 3 + gbeta S S.Pleft 3 2 + gbeta S S.Pleft 3 3 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 3) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [hg3]
    omega
  have hα4 : S.alpha 4 = gbeta S S.Pleft 4 2 + gbeta S S.Pleft 4 3 +
      gbeta S S.Pleft 4 4 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 4) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp [hg4, hp4]
    omega
  have hα5 : S.alpha 5 = gbeta S S.Pleft 5 2 + gbeta S S.Pleft 5 3 +
      gbeta S S.Pleft 5 4 + gbeta S S.Pleft 5 5 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 5) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp [h51]
    omega
  exact ⟨hα1, hα2, hα3, hα4, hα5⟩

lemma p1ge2_T2 (hq : S.q = 5) :
    gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2 +
      gbeta S S.Pleft 4 2 + gbeta S S.Pleft 5 2 ≤ S.Pleft.card.choose 2 := by
  have h := sum_gbeta_le_choose (S := S) hq (r := 2) (by norm_num)
  have hsum : ∑ j ∈ Finset.Icc 2 5, gbeta S S.Pleft j 2 =
      gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2 +
        gbeta S S.Pleft 4 2 + gbeta S S.Pleft 5 2 := by
    rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]
    simp
    omega
  rwa [hsum] at h

lemma p1ge2_T3 (hq : S.q = 5) :
    gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 ≤
      (S.Pleft.card + 1).choose 3 := by
  have h := sum_gbeta_le_choose (S := S) hq (r := 3) (by norm_num)
  have hsum : ∑ j ∈ Finset.Icc 3 5, gbeta S S.Pleft j 3 =
      gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 := by
    rw [show Finset.Icc 3 5 = {3, 4, 5} by decide]
    simp
    omega
  rw [hsum] at h
  have hle : S.Pleft.card + 3 - 2 = S.Pleft.card + 1 := by omega
  rwa [hle] at h

/-- Disjointness of `P_1 \\ {m}` and `P_2`. -/
lemma Plevel1_erase_disjoint_Plevel2 (S : NS) :
    Disjoint ((S.Plevel 1).erase S.mult) (S.Plevel 2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hx1' := (Finset.mem_erase.mp hx1).2
  exact absurd (inLevel_unique ((S.mem_Plevel).1 hx1').2.1
    ((S.mem_Plevel).1 hx2).2.1) (by norm_num)

lemma Plevel1_erase_union_Plevel2_card (S : NS) (hq : 2 ≤ S.q) :
    (((S.Plevel 1).erase S.mult) ∪ S.Plevel 2).card = S.p 1 - 1 + S.p 2 := by
  rw [Finset.card_union_of_disjoint (Plevel1_erase_disjoint_Plevel2 S),
    Plevel1_erase_card S hq]
  rfl

/-- The five band inequalities for `p_1 ≥ 2` (the slacks `T_{ij}`). -/
lemma p1ge2_band_ineqs (hq : S.q = 5) (hp4 : S.p 4 = 0) :
    (4 * gbeta S S.Pleft 4 4 ≤ (S.p 1 + 2) * gbeta S S.Pleft 3 3) ∧
    (5 * gbeta S S.Pleft 5 5 ≤ (S.p 1 + 3) * gbeta S S.Pleft 4 4) ∧
    (3 * (gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3) ≤
      (S.p 1 + S.p 2 + 1) * (gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2)) ∧
    (4 * (gbeta S S.Pleft 4 4 + gbeta S S.Pleft 5 4) ≤
      (S.p 1 + S.p 2 + 2) * (gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3)) ∧
    (3 * (gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3) ≤
      (S.Pleft.card + 1) * (gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2 +
        gbeta S S.Pleft 4 2)) := by
  have h1 := card_bandSurv_one (S := S) hq
  have hsubP : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hgeP : ∀ a ∈ S.Pleft, S.mult ≤ a := Pleft_ge_mult S
  have hb11 : (bandSurv S S.Pleft 1 1).card = S.p 1 - 1 := by
    simpa using h1.1
  have hb13 : (bandSurv S S.Pleft 1 3).card = gbeta S S.Pleft 3 3 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 3 (min 5 (3 + 1 - 1)) = {3} by decide]
    simp [gbeta]
  have hb14 : (bandSurv S S.Pleft 1 4).card = gbeta S S.Pleft 4 4 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 4 (min 5 (4 + 1 - 1)) = {4} by decide]
    simp [gbeta]
  have hb15 : (bandSurv S S.Pleft 1 5).card = gbeta S S.Pleft 5 5 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 5 (min 5 (5 + 1 - 1)) = {5} by decide]
    simp [gbeta]
  have hb21 : (bandSurv S S.Pleft 2 1).card = S.p 1 + S.p 2 - 1 := by
    rw [h1.2.1]
  have hb22 : (bandSurv S S.Pleft 2 2).card =
      gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 2 (min 5 (2 + 2 - 1)) = {2, 3} by decide]
    simp
  have hb23 : (bandSurv S S.Pleft 2 3).card =
      gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 3 (min 5 (3 + 2 - 1)) = {3, 4} by decide]
    simp
  have hb24 : (bandSurv S S.Pleft 2 4).card =
      gbeta S S.Pleft 4 4 + gbeta S S.Pleft 5 4 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 4 (min 5 (4 + 2 - 1)) = {4, 5} by decide]
    simp
  have hb31 : (bandSurv S S.Pleft 3 1).card = S.Pleft.card - 1 := by
    rw [h1.2.2]
    have hn := Pleft_card_eq_profile hq hp4
    omega
  have hb32 : (bandSurv S S.Pleft 3 2).card =
      gbeta S S.Pleft 2 2 + gbeta S S.Pleft 3 2 + gbeta S S.Pleft 4 2 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 2 (min 5 (2 + 3 - 1)) = {2, 3, 4} by decide]
    simp
    omega
  have hb33 : (bandSurv S S.Pleft 3 3).card =
      gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 3 (min 5 (3 + 3 - 1)) = {3, 4, 5} by decide]
    simp
    omega
  have hb14' := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 1) (by norm_num) (d := 4) (by norm_num)
  have hb15' := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 1) (by norm_num) (d := 5) (by norm_num)
  have hb23' := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 2) (by norm_num) (d := 3) (by norm_num)
  have hb24' := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 2) (by norm_num) (d := 4) (by norm_num)
  have hb33' := bandMacaulay_gen (S := S) (A := S.Pleft) hsubP hgeP (w := 3) (by norm_num) (d := 3) (by norm_num)
  rw [hb11, hb13, hb14] at hb14'
  have hc14 : S.p 1 - 1 + 4 - 1 = S.p 1 + 2 := by
    have : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rw [hc14] at hb14'
  rw [hb11, hb14, hb15] at hb15'
  have hc15 : S.p 1 - 1 + 5 - 1 = S.p 1 + 3 := by
    have : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rw [hc15] at hb15'
  rw [hb21, hb22, hb23] at hb23'
  have hc23 : S.p 1 + S.p 2 - 1 + 3 - 1 = S.p 1 + S.p 2 + 1 := by
    have : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rw [hc23] at hb23'
  rw [hb21, hb23, hb24] at hb24'
  have hc24 : S.p 1 + S.p 2 - 1 + 4 - 1 = S.p 1 + S.p 2 + 2 := by
    have : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rw [hc24] at hb24'
  rw [hb31, hb32, hb33] at hb33'
  have hc33 : S.Pleft.card - 1 + 3 - 1 = S.Pleft.card + 1 := by
    have : 1 ≤ S.Pleft.card := by
      have := mult_mem_Pleft hq
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rw [hc33] at hb33'
  exact ⟨hb14', hb15', hb23', hb24', hb33'⟩

/-- Helper: every element of `Pleft \\ {m}` is `> m`. -/
lemma Pleft_erase_pos_succ (a : ℕ) (ha : a ∈ S.Pleft.erase S.mult) :
    S.mult + 1 ≤ a := Pleft_erase_ge_succ a ha

/-- The allowed level-1/2 generator set `(P_1 \ {m}) ∪ P_2`. -/
noncomputable def Bx (S : NS) : Finset ℕ :=
  ((S.Plevel 1).erase S.mult) ∪ S.Plevel 2

lemma Bx_card (S : NS) (hq : 2 ≤ S.q) :
    (Bx S).card = S.p 1 - 1 + S.p 2 :=
  Plevel1_erase_union_Plevel2_card S hq

lemma mem_Bx_of_mem_erase_not_mem_P3 (hq : S.q = 5) (hp4 : S.p 4 = 0)
    {y : ℕ} (hy : y ∈ S.Pleft.erase S.mult) (h3 : y ∉ S.Plevel 3) :
    y ∈ Bx S := by
  have h := hy
  rw [Pleft_erase_mult_eq_ge2 hq hp4] at h
  rw [Bx]
  rcases Finset.mem_union.mp h with h12 | h3'
  · exact h12
  · exact absurd h3' h3

/-- Every element of `(P_1 \ {m}) ∪ P_2 ∪ P_3` is at least `m+1`. -/
lemma union123_ge_succ {y : ℕ}
    (hy : y ∈ (S.Plevel 1).erase S.mult ∪ S.Plevel 2 ∪ S.Plevel 3) :
    S.mult + 1 ≤ y := by
  have hr := S.rho_lt_mult
  rcases Finset.mem_union.mp hy with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · have h1' := Finset.mem_erase.mp h1
      have hprim := (S.mem_primitives).1 ((S.mem_Plevel).1 h1'.2).2.2
      have hyge := S.mult_le hprim.1 hprim.2.1
      omega
    · have h := ((S.mem_Plevel).1 h2).2.1.1
      omega
  · have h := ((S.mem_Plevel).1 h3).2.1.1
    omega

lemma mem_Bx_of_mem_union_four {x : ℕ}
    (hx : x ∈ sumExact (((S.Plevel 1).erase S.mult) ∪ S.Plevel 2 ∪ S.Plevel 3) 4)
    (hxlt : x < 6 * S.mult - S.rho) : x ∈ sumExact (Bx S) 4 := by
  classical
  rw [Depth5Bands.sumExact_eq_image_symSum
    (((S.Plevel 1).erase S.mult) ∪ S.Plevel 2 ∪ S.Plevel 3) 4] at hx
  rcases Finset.mem_image.mp hx with ⟨m, hm, hmsum⟩
  have hmU : ∀ y ∈ (m : Multiset ℕ),
      y ∈ (S.Plevel 1).erase S.mult ∪ S.Plevel 2 ∪ S.Plevel 3 :=
    Finset.mem_sym_iff.mp hm
  have hmemBx : ∀ y ∈ (m : Multiset ℕ), y ∈ Bx S := by
    intro y hy
    have hyU := hmU y hy
    by_cases hy3 : y ∈ S.Plevel 3
    · exfalso
      have hr := S.rho_lt_mult
      have hy3lo := ((S.mem_Plevel).1 hy3).2.1.1
      have herase_card : Multiset.card ((m : Multiset ℕ).erase y) = 3 := by
        rw [Multiset.card_erase_of_mem hy]
        have hc : Multiset.card (m : Multiset ℕ) = 4 := m.2
        rw [hc]
        rfl
      have hrest_ge : 3 * (S.mult + 1) ≤ ((m : Multiset ℕ).erase y).sum := by
        have := multiset_sum_ge_mul (m := (m : Multiset ℕ).erase y) (M := S.mult + 1)
          (fun z hz => union123_ge_succ (S := S)
            (hmU z (Multiset.mem_of_mem_erase hz)))
        rwa [herase_card] at this
      have hsum_eq : Depth5Bands.symSum m = y + ((m : Multiset ℕ).erase y).sum := by
        simp only [Depth5Bands.symSum]
        exact msum_eq_add_sum_erase hy
      have hxge : 6 * S.mult - S.rho ≤ x := by
        rw [← hmsum, hsum_eq]
        omega
      omega
    · rcases Finset.mem_union.mp hyU with h12 | h3
      · exact h12
      · exact absurd h3 hy3
  have hmem := symSum_mem_sumExact m hmemBx
  rwa [hmsum] at hmem

set_option maxHeartbeats 2000000 in
/-- High-regime fourfold cap: `f + g ≤ C(Q_0 + 2, 4)`. -/
lemma p1ge2_C4H_cap (hq : S.q = 5) (hp4 : S.p 4 = 0) :
    gbeta S S.Pleft 4 4 + gbeta S S.Pleft 5 4 ≤
      (S.p 1 + S.p 2 + 2).choose 4 := by
  classical
  have hB'card : (Bx S).card = S.p 1 - 1 + S.p 2 :=
    Bx_card S (by omega)
  have hsub : gStratum S S.Pleft 4 4 ∪ gStratum S S.Pleft 5 4 ⊆
      sumExact (Bx S) 4 := by
    have key : ∀ j, (j = 4 ∨ j = 5) → ∀ x,
        x ∈ gStratum S S.Pleft j 4 → x ∈ sumExact (Bx S) 4 := by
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
      rw [Pleft_erase_mult_eq_ge2 hq hp4] at hxer
      exact mem_Bx_of_mem_union_four (S := S) hxer hxlt
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact key 4 (Or.inl rfl) x hx
    · exact key 5 (Or.inr rfl) x hx
  have hdisj : Disjoint (gStratum S S.Pleft 4 4) (gStratum S S.Pleft 5 4) :=
    gStratum_disjoint_level (by norm_num : (4 : ℕ) ≠ 5)
  have hcard := (Finset.card_le_card hsub).trans (Depth5Bands.card_sumExact_le (Bx S) 4)
  have hcard' : (gStratum S S.Pleft 4 4 ∪ gStratum S S.Pleft 5 4).card ≤
      ((Bx S).card + 4 - 1).choose 4 := hcard
  rw [Finset.card_union_of_disjoint hdisj] at hcard'
  rw [hB'card] at hcard'
  have hchoose : (S.p 1 - 1 + S.p 2 + 4 - 1).choose 4 =
      (S.p 1 + S.p 2 + 2).choose 4 := by
    congr 1
    have : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    omega
  rwa [hchoose] at hcard'

end

end Depth5Gen
end NumericalSemigroup
