import NumericalSemigroup.Paper10Profile120Core

/-!
# Paper 10, Theorem `thm:120`: final assembly
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5
open Profile120

namespace Profile120

/-- Primitive levels and the first two Apéry counts determined by the generators. -/
lemma profile_data_of_generators {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    S.Plevel 1 = {S.mult} ∧ S.Plevel 2 = {a, b} ∧ S.Plevel 3 = ∅ ∧
      S.alpha 1 = 0 ∧ S.alpha 2 = 2 := by
  -- Both displayed generators are left primitives.
  have haP : a ∈ S.Pleft := by rw [hP]; simp
  have hbP : b ∈ S.Pleft := by rw [hP]; simp
  have hm1 : S.inLevel 1 S.mult := Paper9.mult_inLevel_one S
  have ha2 : S.inLevel 2 a := (S.mem_Xlevel.mp ha).2
  have hb2 : S.inLevel 2 b := (S.mem_Xlevel.mp hb).2
  -- Compute the first primitive level.
  have hP1 : S.Plevel 1 = {S.mult} := by
    ext x
    rw [Paper9.mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have ha1 := Paper9.not_inLevel_of_inLevel_ne ha2 (by omega : 2 ≠ 1)
    have hb1 := Paper9.not_inLevel_of_inLevel_ne hb2 (by omega : 2 ≠ 1)
    simp [hm1, ha1, hb1]
  -- Compute the second primitive level.
  have hP2 : S.Plevel 2 = {a, b} := by
    ext x
    rw [Paper9.mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm2 := Paper9.not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 2)
    simp [hm2, ha2, hb2]
  -- Compute the empty third primitive level.
  have hP3 : S.Plevel 3 = ∅ := by
    ext x
    rw [Paper9.mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm3 := Paper9.not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 3)
    have ha3 := Paper9.not_inLevel_of_inLevel_ne ha2 (by omega : 2 ≠ 3)
    have hb3 := Paper9.not_inLevel_of_inLevel_ne hb2 (by omega : 2 ≠ 3)
    simp [hm3, ha3, hb3]
  have hp1 : S.p 1 = 1 := by simp [NS.p, hP1]
  have hp2 : S.p 2 = 2 := by simp [NS.p, hP2, hab]
  have hα1 : S.alpha 1 = 0 := by
    have h := Paper9.p_one_eq_alpha_one_add_one S (by omega)
    omega
  -- Level two has no non-primitive Apéry elements: every pair sum is already too large.
  have hsub : S.Xlevel 2 ⊆ {a, b} := by
    intro x hx
    by_cases hp : x ∈ S.primitives
    · have hxP : x ∈ S.Plevel 2 :=
        (S.mem_Plevel).mpr ⟨Paper9.Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
      rw [hP2] at hxP
      exact hxP
    · have hnform := (Paper9.nonprimitive_normal_forms hq hP (Or.inl rfl) hx hp).1 rfl
      have hx2 := (S.mem_Xlevel.mp hx).2
      have ha2' := ha2
      have hb2' := hb2
      have hr := S.rho_lt_mult
      unfold NS.inLevel at hx2 ha2' hb2'
      rcases hnform with hAA | hAB | hBB
      · rw [hAA] at hx2
        exfalso
        omega
      · rw [hAB] at hx2
        exfalso
        omega
      · rw [hBB] at hx2
        exfalso
        omega
  have hα2up : S.alpha 2 ≤ 2 := by
    rw [Paper9.alpha_below_four_eq_card hq (by norm_num)]
    exact (Finset.card_le_card hsub).trans (Paper9.card_pair_le _ _)
  have hα2low : 2 ≤ S.alpha 2 := by
    have h := (Paper7.lem_alpha S (by omega : 2 ≤ S.q)).2.2 2 (by norm_num) (by omega)
    rw [hp2] at h
    exact h
  exact ⟨hP1, hP2, hP3, hα1, by omega⟩

/-- There are always at most four level-four candidates. -/
lemma candidate4_card_le_four {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    (candidate4 S a b).card ≤ 4 := by
  rcases candidate4_card_le_three_or_all_triples ha hb with h | ⟨h3, h4, h5, h6⟩
  · omega
  · rw [candidate4_card_eq_four_of_all_triples ha hb h3 h4 h5 h6]

/-- The level-four count is four exactly when `X,Y,Z,W` all hold. -/
lemma candidate4_card_eq_four_iff_all_triples {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    (candidate4 S a b).card = 4 ↔
      (S.inLevel 4 (a + a + a) ∧ S.inLevel 4 (a + a + b) ∧
        S.inLevel 4 (a + b + b) ∧ S.inLevel 4 (b + b + b)) := by
  constructor
  · intro hcard
    rcases candidate4_card_le_three_or_all_triples ha hb with hle | hAll
    · omega
    · exact hAll
  · rintro ⟨h3, h4, h5, h6⟩
    exact candidate4_card_eq_four_of_all_triples ha hb h3 h4 h5 h6

/-- The weighted Apéry inequality driving Theorem `thm:120`. -/
lemma weighted_alpha_of_generators {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hP3 : S.Plevel 3 = ∅) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    S.alpha 3 + 4 * S.alpha 4 ≤ 12 + S.rho := by
  -- Transfer from Apéry counts to candidate-index counts.
  have hα3 := alpha3_le_candidate3_card hq hP hP3 ha hb
  have hα4 := alpha4_le_candidate4_card hq hP ha hb
  rcases candidate4_card_le_three_or_all_triples ha hb with hc4 | hAll
  · by_cases hrho : 3 ≤ S.rho
    · have hc3 := candidate3_card_le_three S a b
      omega
    · have hrho2 : S.rho ≤ 2 := by omega
      have hw := weighted_candidates_of_rho_le_two hrho2
        (rho_add_two_le_mult_depth4 S hq) ha hb
      omega
  · rcases hAll with ⟨hAAA, hAAB, hABB, hBBB⟩
    have hc3 := candidate3_card_eq_three_of_all_triples ha hb hAAA hBBB
    have hc4 := candidate4_card_eq_four_of_all_triples ha hb hAAA hAAB hABB hBBB
    by_cases hrho : 7 ≤ S.rho
    · omega
    · have hrho6 : S.rho ≤ 6 := by omega
      obtain ⟨hm8, hrho6', hord⟩ := exceptional_parameters hq hab hrho6 ha hb
        hAAA hAAB hABB hBBB
      have h4 := exceptional_alpha4_le_two hq hP hm8 ha hb
        hAAA hAAB hABB hBBB hord
      omega

end Profile120

/-- **Theorem `thm:120` in generator form**: `W₀ ≥ 0` and `W ≥ 0`. -/
theorem thm120_W0_W_of_generators (S : NS) (a b : ℕ)
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    0 ≤ S.W0 ∧ 0 ≤ S.W := by
  -- Compute the profile data needed in the depth-four slack identity.
  obtain ⟨hP1, hP2, hP3, hα1, hα2⟩ :=
    profile_data_of_generators hq hP ham hbm hab ha hb
  have hn : S.Pleft.card = 3 := by
    simp [hP, ham, ham.symm, hbm, hbm.symm, hab, hab.symm]
  have hwN := weighted_alpha_of_generators hq hP hP3 hab ha hb
  have hwZ : (S.alpha 3 : ℤ) + 4 * (S.alpha 4 : ℤ) ≤ 12 + (S.rho : ℤ) := by
    exact_mod_cast hwN
  have hs := Paper9.q4_slack S hq
  rw [hn, hα1, hα2] at hs
  norm_num at hs
  have hW0 : 0 ≤ S.W0 := by linarith
  refine ⟨hW0, ?_⟩
  -- Proposition 4.5 gives `|L| = 8 + α₃`, so Proposition 2.2 preserves nonnegativity.
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have hL := h45.2.1
  have hα0 := h45.2.2
  rw [hq] at hL
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hL
  rw [hα0, hα1, hα2] at hL
  have hLge : 8 ≤ S.L.card := by omega
  rw [Paper9.prop_22, hq]
  norm_num only [Nat.cast_ofNat]
  have hp : (0 : ℤ) ≤ (S.p 4 : ℤ) := by positivity
  have hLgeZ : (8 : ℤ) ≤ (S.L.card : ℤ) := by exact_mod_cast hLge
  have hL4 : (0 : ℤ) ≤ (S.L.card : ℤ) - 4 := by omega
  have hprod := mul_nonneg hp hL4
  linarith

/-- **Theorem `thm:120`**: nonnegativity for primitive profile `(1,2,0)`. -/
theorem thm_120 (S : NS) (h : Profile120 S) : 0 ≤ S.W0 ∧ 0 ≤ S.W := by
  obtain ⟨a, b, hP, ham, hbm, hab, ha, hb⟩ := exists_generators_of_profile120 h
  exact thm120_W0_W_of_generators S a b h.1 hP ham hbm hab ha hb


end Paper10
end NumericalSemigroup
