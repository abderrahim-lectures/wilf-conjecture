import NumericalSemigroup.Paper10Bridge
import NumericalSemigroup.MacaulayReal.QuotientInstantiation
import NumericalSemigroup.Paper10K5Arithmetic

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# The K=5 clean-region reduction

This proves the K=5 input needed by the arithmetic assembly directly from
`CleanQ4`.  Only level-window arguments are used; the more detailed general
residue formulas of `prop:cleanregion` are not needed here.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10
namespace K5

open Section5

/-- Membership in X1 is equivalently a shift by an element of Delta. -/
lemma mem_Xlevel_one_iff {S : NS} {x : ℕ} :
    x ∈ S.Xlevel 1 ↔ ∃ d ∈ Delta S, x = S.mult + d := by
  constructor
  · intro hx
    have hge : S.mult ≤ x := Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx
    have hd : x - S.mult ∈ Delta S := by
      rw [mem_Delta, Nat.add_sub_cancel' hge]
      exact hx
    exact ⟨x - S.mult, hd, (Nat.add_sub_cancel' hge).symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact mem_Delta.mp hd

/-- Unpack an exact two-fold sum. -/
lemma eq_add_of_mem_sumExact_two {A : Finset ℕ} {x : ℕ}
    (hx : x ∈ sumExact A 2) : ∃ a ∈ A, ∃ b ∈ A, x = a + b := by
  rw [show 2 = 1 + 1 by omega, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a, ha, hya⟩
  rw [mem_sumExact_succ] at hy
  rcases hy with ⟨z, hz, b, hb, hzb⟩
  rw [mem_sumExact_zero] at hz
  subst z
  exact ⟨b, hb, a, ha, by simp at hya hzb ⊢; omega⟩

/-- Unpack an exact three-fold sum. -/
lemma eq_add3_of_mem_sumExact_three {A : Finset ℕ} {x : ℕ}
    (hx : x ∈ sumExact A 3) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x = a + b + c := by
  rw [show 3 = 2 + 1 by omega, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, c, hc, hyc⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := eq_add_of_mem_sumExact_two hy
  exact ⟨a, ha, b, hb, c, hc, by omega⟩

/-- Unpack an exact four-fold sum. -/
lemma eq_add4_of_mem_sumExact_four {A : Finset ℕ} {x : ℕ}
    (hx : x ∈ sumExact A 4) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b + c + d := by
  rw [show 4 = 3 + 1 by omega, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, d, hd, hyd⟩
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := eq_add3_of_mem_sumExact_three hy
  exact ⟨a, ha, b, hb, c, hc, d, hd, by omega⟩

/-- In the clean region every sum of two X1 elements lies in level three. -/
lemma inLevel_three_of_sumExact_two {S : NS} (hclean : CleanQ4 S) {x : ℕ}
    (hx : x ∈ sumExact (S.Xlevel 1) 2) : S.inLevel 3 x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := eq_add_of_mem_sumExact_two hx
  obtain ⟨d, hd, rfl⟩ := mem_Xlevel_one_iff.mp ha
  obtain ⟨e, he, rfl⟩ := mem_Xlevel_one_iff.mp hb
  have hmin : tau S ≤ d + e := by
    have hda := minOf_le hd
    have hea := minOf_le he
    have hlo := hclean.2.1
    unfold alphaDelta at hlo
    omega
  have hmax : d + e < S.mult + tau S := by
    have hdb := le_maxOf hd
    have heb := le_maxOf he
    have hhi := hclean.2.2
    unfold betaDelta at hhi
    omega
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold tau at hmin hmax
  unfold NS.inLevel
  omega

/-- In the clean region every sum of three X1 elements lies in level four. -/
lemma inLevel_four_of_sumExact_three {S : NS} (hclean : CleanQ4 S) {x : ℕ}
    (hx : x ∈ sumExact (S.Xlevel 1) 3) : S.inLevel 4 x := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := eq_add3_of_mem_sumExact_three hx
  obtain ⟨d, hd, rfl⟩ := mem_Xlevel_one_iff.mp ha
  obtain ⟨e, he, rfl⟩ := mem_Xlevel_one_iff.mp hb
  obtain ⟨f, hf, rfl⟩ := mem_Xlevel_one_iff.mp hc
  have hmin : tau S ≤ d + e + f := by
    have hda := minOf_le hd
    have hea := minOf_le he
    have hfa := minOf_le hf
    have hlo := hclean.2.1
    unfold alphaDelta at hlo
    omega
  have hmax : d + e + f < S.mult + tau S := by
    have hdb := le_maxOf hd
    have heb := le_maxOf he
    have hfb := le_maxOf hf
    have hhi := hclean.2.2
    unfold betaDelta at hhi
    omega
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold tau at hmin hmax
  unfold NS.inLevel
  omega

/-- A four-fold X1 sum is above the fourth-level interval in the clean region. -/
lemma not_inLevel_four_of_sumExact_four {S : NS} (hclean : CleanQ4 S) {x : ℕ}
    (hx : x ∈ sumExact (S.Xlevel 1) 4) : ¬ S.inLevel 4 x := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := eq_add4_of_mem_sumExact_four hx
  obtain ⟨e, he, rfl⟩ := mem_Xlevel_one_iff.mp ha
  obtain ⟨f, hf, rfl⟩ := mem_Xlevel_one_iff.mp hb
  obtain ⟨g, hg, rfl⟩ := mem_Xlevel_one_iff.mp hc
  obtain ⟨k, hk, rfl⟩ := mem_Xlevel_one_iff.mp hd
  have hmin : 2 * tau S ≤ e + f + g + k := by
    have hea := minOf_le he
    have hfa := minOf_le hf
    have hga := minOf_le hg
    have hka := minOf_le hk
    have hlo := hclean.2.1
    unfold alphaDelta at hlo
    omega
  intro hlev
  have hup := hlev.2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold tau at hmin
  unfold NS.inLevel at hup
  omega

/-- Clean concentrated depth four has X2 empty. -/
lemma Xlevel_two_empty {S : NS} (hclean : CleanQ4 S) : S.Xlevel 2 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hsum := (Xlevel_inclusion hclean.1.1 hclean.1.2).1 x hx
  have h3 := inLevel_three_of_sumExact_two hclean hsum
  have h2 := ((S.mem_Xlevel).1 hx).2
  have heq := inLevel_unique h2 h3
  omega

/-- No element of X3 is a three-fold sum in the clean region. -/
lemma not_Xlevel_three_of_sumExact_three {S : NS} (hclean : CleanQ4 S) {x : ℕ}
    (hx3 : x ∈ S.Xlevel 3) (hx : x ∈ sumExact (S.Xlevel 1) 3) : False := by
  have h4 := inLevel_four_of_sumExact_three hclean hx
  have h3 := ((S.mem_Xlevel).1 hx3).2
  have heq := inLevel_unique h3 h4
  omega

/-- No top-level decomposable Apéry element is a four-fold sum in the clean region. -/
lemma not_X4D_of_sumExact_four {S : NS} (hclean : CleanQ4 S) {x : ℕ}
    (hx4 : x ∈ X4D S) (hx : x ∈ sumExact (S.Xlevel 1) 4) : False := by
  have hnot4 := not_inLevel_four_of_sumExact_four hclean hx
  exact hnot4 (((S.mem_Xlevel).1 (mem_X4D.mp hx4).1).2)

/-- The clean parameter v vanishes. -/
lemma v_eq_zero {S : NS} (hclean : CleanQ4 S) : v S = 0 := by
  unfold v
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx3, hxsum⟩
  exact not_Xlevel_three_of_sumExact_three hclean hx3 hxsum

/-- The clean overlap ov3 vanishes. -/
lemma ov3_eq_zero {S : NS} (hclean : CleanQ4 S) : ov3 S = 0 := by
  unfold ov3
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx23, hxsum⟩
  exact not_Xlevel_three_of_sumExact_three hclean (Finset.mem_inter.mp hx23).1 hxsum

/-- The clean parameter z vanishes. -/
lemma z_eq_zero {S : NS} (hclean : CleanQ4 S) : z S = 0 := by
  unfold z
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx4, hxsum⟩
  exact not_X4D_of_sumExact_four hclean hx4 hxsum

/-- The clean overlap ov4 vanishes. -/
lemma ov4_eq_zero {S : NS} (hclean : CleanQ4 S) : ov4 S = 0 := by
  unfold ov4
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx34, hxsum⟩
  exact not_X4D_of_sumExact_four hclean (Finset.mem_inter.mp hx34).1 hxsum

/-- Clean concentrated depth four has alpha2=0. -/
lemma alpha_two_eq_zero {S : NS} (hclean : CleanQ4 S) : S.alpha 2 = 0 := by
  rw [alpha_two_eq_Xlevel_two hclean.1.1, Xlevel_two_empty hclean]
  exact Finset.card_empty

/-- In the clean region alpha3=u. -/
lemma alpha_three_eq_u {S : NS} (hclean : CleanQ4 S) : S.alpha 3 = u S := by
  have h := alpha_three_eq hclean.1.1 hclean.1.2
  rw [v_eq_zero hclean, ov3_eq_zero hclean] at h
  omega

/-- In the clean region alpha4=w. -/
lemma alpha_four_eq_w {S : NS} (hclean : CleanQ4 S) : S.alpha 4 = w S := by
  have h := alpha_four_eq hclean.1.1 hclean.1.2
  rw [z_eq_zero hclean, ov4_eq_zero hclean] at h
  omega

/-- K=5 means exactly five elements in X1. -/
lemma Xlevel_one_card_eq_five {S : NS} (hclean : CleanQ4 S)
    (hn : S.Pleft.card = 6) : (S.Xlevel 1).card = 5 := by
  have h := Pleft_card_eq_one_add_Xlevel S hclean.1.2
  omega

/-- K=5 means alpha1=5. -/
lemma alpha_one_eq_five {S : NS} (hclean : CleanQ4 S)
    (hn : S.Pleft.card = 6) : S.alpha 1 = 5 := by
  have hq : S.q = 4 := hclean.1.1
  unfold NS.alpha
  rw [if_pos (by omega : 1 < S.q)]
  exact Xlevel_one_card_eq_five hclean hn

/-- The Apéry quotient gives u≤15 and w≤u^<2> in the clean K=5 case. -/
lemma macaulay_bounds {S : NS} (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    u S ≤ 15 ∧ w S ≤ Macaulay.macaulayRaise 2 (u S) := by
  have hq : S.q = 4 := hclean.1.1
  have hconc : S.Pleft = firstLevelPrims S := hclean.1.2
  have h0 : 1 ≤ (Q4Bands.goodJAp S 0).card := by
    have h := (jApQuotientHilbert_formula hq hconc).1
    change 1 ≤ jApQuotientHilbert S 0
    omega
  have hM := Macaulay.integerMacaulay_of_good_values
    (Q4Bands.genX1 S) (Q4Bands.goodJAp S)
    (Q4Bands.goodJAp_hsurj S) (Q4Bands.goodJAp_hclosed S hq hconc) h0
  have hJ := jApQuotientHilbert_formula hq hconc
  have hM1 := MacaulayReal.consequence_2_1 hM
  change jApQuotientHilbert S 2 ≤
    Nat.choose (jApQuotientHilbert S 1 + 1) 2 at hM1
  rw [hJ.2.1, hJ.2.2.1, alpha_two_eq_zero hclean,
    Xlevel_one_card_eq_five hclean hn] at hM1
  have hu : u S ≤ 15 := by norm_num at hM1 ⊢; exact hM1
  have hM2 := hM.macaulay 2 (by norm_num)
  change jApQuotientHilbert S 3 ≤
    Macaulay.macaulayRaise 2 (jApQuotientHilbert S 2) at hM2
  rw [hJ.2.2.1, hJ.2.2.2.1, alpha_two_eq_zero hclean, v_eq_zero hclean] at hM2
  exact ⟨hu, by simpa using hM2⟩

/-- The complete K=5 clean-region reduction used in the final assembly. -/
theorem cleanRegionReduction : CleanRegionReduction := by
  intro S hclean hn
  have hinv : CleanInvariants S := by
    refine ⟨hclean.1.1, hn, alpha_one_eq_five hclean hn,
      alpha_two_eq_zero hclean, alpha_three_eq_u hclean, alpha_four_eq_w hclean⟩
  exact ⟨hinv, macaulay_bounds hclean hn⟩

end K5
end Paper10
end NumericalSemigroup
