import NumericalSemigroup.Paper9Profiles

/-!
# Paper 10, Theorem `thm:120`: general profile argument

Candidate indices, rather than candidate values, count the possible sums.
Consequently coincident numerical normal forms cannot invalidate a bound.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5

/-- The exact primitive-profile hypothesis of Theorem `thm:120`. -/
def Profile120 (S : NS) : Prop :=
  S.q = 4 ∧ S.p 1 = 1 ∧ S.p 2 = 2 ∧ S.p 3 = 0

/-- In profile `(1,2,0)`, the left primitives are `{m,a,b}` with `a,b` in level two. -/
lemma exists_generators_of_profile120 {S : NS} (h : Profile120 S) :
    ∃ a b : ℕ, S.Pleft = {S.mult, a, b} ∧
      a ≠ S.mult ∧ b ≠ S.mult ∧ a ≠ b ∧
      a ∈ S.Xlevel 2 ∧ b ∈ S.Xlevel 2 := by
  -- Unpack the depth and the three primitive-level cardinalities.
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  -- The first Apéry level is empty.
  have hα1 : S.alpha 1 = 0 := by
    have ha := (Paper7.lem_alpha S (by omega : 2 ≤ S.q)).2.1
    rw [hp1] at ha
    norm_num at ha
    exact ha
  have hX1card : (S.Xlevel 1).card = 0 := by
    rwa [Paper9.alpha_below_four_eq_card hq (by norm_num)] at hα1
  have hX1 : S.Xlevel 1 = ∅ := Finset.card_eq_zero.mp hX1card
  -- The first primitive level consists only of the multiplicity.
  have hP1 : S.Plevel 1 = {S.mult} := by
    rw [Paper9.Plevel_one_eq_union, hX1]
    simp
  -- The second primitive level has two distinct elements.
  obtain ⟨a, b, hab, hP2⟩ := Finset.card_eq_two.mp hp2
  have haP : a ∈ S.Plevel 2 := by rw [hP2]; simp
  have hbP : b ∈ S.Plevel 2 := by rw [hP2]; simp
  have haX : a ∈ S.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num) haP
  have hbX : b ∈ S.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num) hbP
  -- The third primitive level is empty.
  have hP3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
  -- Recover the left primitives from the three primitive levels.
  have hP : S.Pleft = {S.mult, a, b} := by
    rw [GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S (by omega)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, ⟨hj1, hj4⟩, hxj⟩
      rw [hq] at hj4
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl
      · rw [hP1, Finset.mem_singleton] at hxj
        exact Or.inl hxj
      · rw [hP2, Finset.mem_insert, Finset.mem_singleton] at hxj
        exact Or.inr hxj
      · rw [hP3] at hxj
        exact (Finset.notMem_empty x hxj).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by omega, by rw [hP1]; simp⟩
      · exact ⟨2, by omega, by rw [hP2]; simp⟩
      · exact ⟨2, by omega, by rw [hP2]; simp⟩
  -- Distinct level intervals imply the remaining distinctness assertions.
  have hm1 : S.inLevel 1 S.mult := Paper9.mult_inLevel_one S
  have ha2 : S.inLevel 2 a := (S.mem_Xlevel.mp haX).2
  have hb2 : S.inLevel 2 b := (S.mem_Xlevel.mp hbX).2
  have ham : a ≠ S.mult := by
    intro h
    subst a
    have : (2 : ℕ) = 1 := Section5.inLevel_unique ha2 hm1
    norm_num at this
  have hbm : b ≠ S.mult := by
    intro h
    subst b
    have : (2 : ℕ) = 1 := Section5.inLevel_unique hb2 hm1
    norm_num at this
  exact ⟨a, b, hP, ham, hbm, hab, haX, hbX⟩

/-! Generic candidate and arithmetic helpers are profile-specific to avoid
name collisions with the profile-`(2,1,0)` development. -/
namespace Profile120

/-- The three level-three normal forms: `2a`, `a+b`, and `2b`. -/
def normalForm3 (a b : ℕ) : Fin 3 → ℕ
  | 0 => a + a
  | 1 => a + b
  | 2 => b + b

/-- The seven level-four normal forms: three pairs and four triples. -/
def normalForm4 (a b : ℕ) : Fin 7 → ℕ
  | 0 => a + a
  | 1 => a + b
  | 2 => b + b
  | 3 => a + a + a
  | 4 => a + a + b
  | 5 => a + b + b
  | 6 => b + b + b

/-- Indices of pair normal forms which actually lie in level three. -/
noncomputable def candidate3 (S : NS) (a b : ℕ) : Finset (Fin 3) := by
  classical
  exact (if S.inLevel 3 (a + a) then {0} else ∅) ∪
    (if S.inLevel 3 (a + b) then {1} else ∅) ∪
    (if S.inLevel 3 (b + b) then {2} else ∅)

/-- Indices of pair or triple normal forms which actually lie in level four. -/
noncomputable def candidate4 (S : NS) (a b : ℕ) : Finset (Fin 7) := by
  classical
  exact (if S.inLevel 4 (a + a) then {0} else ∅) ∪
    (if S.inLevel 4 (a + b) then {1} else ∅) ∪
    (if S.inLevel 4 (b + b) then {2} else ∅) ∪
    (if S.inLevel 4 (a + a + a) then {3} else ∅) ∪
    (if S.inLevel 4 (a + a + b) then {4} else ∅) ∪
    (if S.inLevel 4 (a + b + b) then {5} else ∅) ∪
    (if S.inLevel 4 (b + b + b) then {6} else ∅)

/-- Membership in a conditionally included singleton. -/
private lemma mem_ite_singleton {α : Type} [DecidableEq α]
    (p : Prop) [Decidable p] (i j : α) :
    (i ∈ if p then ({j} : Finset α) else ∅) ↔ p ∧ i = j := by
  split_ifs <;> simp_all

/-- Membership in `candidate3` is precisely the level-three condition. -/
lemma mem_candidate3 {S : NS} {a b : ℕ} {i : Fin 3} :
    i ∈ candidate3 S a b ↔ S.inLevel 3 (normalForm3 a b i) := by
  classical
  fin_cases i <;> simp [candidate3, mem_ite_singleton, normalForm3]

/-- Membership in `candidate4` is precisely the level-four condition. -/
lemma mem_candidate4 {S : NS} {a b : ℕ} {i : Fin 7} :
    i ∈ candidate4 S a b ↔ S.inLevel 4 (normalForm4 a b i) := by
  classical
  fin_cases i <;> simp [candidate4, mem_ite_singleton, normalForm4]

/-- Every level-three Apéry element is named by a candidate index. -/
lemma Xlevel3_subset_candidate3 {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hP3 : S.Plevel 3 = ∅)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    S.Xlevel 3 ⊆ (candidate3 S a b).image (normalForm3 a b) := by
  -- Primitive elements are excluded by `p₃ = 0`.
  intro x hx
  have hx3 := (S.mem_Xlevel.mp hx).2
  by_cases hp : x ∈ S.primitives
  · have hxP : x ∈ S.Plevel 3 :=
      (S.mem_Plevel).mpr ⟨Paper9.Xlevel_subset_S hx, hx3, hp⟩
    rw [hP3] at hxP
    exact (Finset.notMem_empty x hxP).elim
  -- Every non-primitive has one of the Paper 9 normal forms.
  · have hnform := (Paper9.nonprimitive_normal_forms hq hP
      (Or.inr (Or.inl rfl)) hx hp).2.1 rfl
    have ha2 := (S.mem_Xlevel.mp ha).2
    have hb2 := (S.mem_Xlevel.mp hb).2
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    unfold NS.inLevel at hx3 ha2 hb2
    have hi : ∃ i, normalForm3 a b i = x := by
      rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB)
      · exact ⟨0, by simpa [normalForm3] using hAA.symm⟩
      · exact ⟨1, by simpa [normalForm3] using hAB.symm⟩
      · exact ⟨2, by simpa [normalForm3] using hBB.symm⟩
      · rw [hAAA] at hx3
        exfalso
        omega
      · rw [hAAB] at hx3
        exfalso
        omega
      · rw [hABB] at hx3
        exfalso
        omega
      · rw [hBBB] at hx3
        exfalso
        omega
    obtain ⟨i, rfl⟩ := hi
    exact Finset.mem_image.mpr ⟨i, mem_candidate3.mpr hx3, rfl⟩

/-- Every non-primitive top Apéry element is named by a candidate index. -/
lemma XqMinusP_subset_candidate4 {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    S.XqMinusP ⊆ (candidate4 S a b).image (normalForm4 a b) := by
  -- Start with the Paper 9 normal forms in the top level.
  intro x hx0
  obtain ⟨hx, hp⟩ := Paper9.mem_top_level_of_mem_XqMinusP hq hx0
  have hx4 := (S.mem_Xlevel.mp hx).2
  have hnform := (Paper9.nonprimitive_normal_forms hq hP
    (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
  have ha2 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hx4 ha2 hb2
  have hi : ∃ i, normalForm4 a b i = x := by
    rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
      (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
    · exact ⟨0, by simpa [normalForm4] using hAA.symm⟩
    · exact ⟨1, by simpa [normalForm4] using hAB.symm⟩
    · exact ⟨2, by simpa [normalForm4] using hBB.symm⟩
    · exact ⟨3, by simpa [normalForm4] using hAAA.symm⟩
    · exact ⟨4, by simpa [normalForm4] using hAAB.symm⟩
    · exact ⟨5, by simpa [normalForm4] using hABB.symm⟩
    · exact ⟨6, by simpa [normalForm4] using hBBB.symm⟩
    · rw [hAAAA] at hx4
      exfalso
      omega
    · rw [hAAAB] at hx4
      exfalso
      omega
    · rw [hAABB] at hx4
      exfalso
      omega
    · rw [hABBB] at hx4
      exfalso
      omega
    · rw [hBBBB] at hx4
      exfalso
      omega
  obtain ⟨i, rfl⟩ := hi
  exact Finset.mem_image.mpr ⟨i, mem_candidate4.mpr hx4, rfl⟩

/-- The level-three Apéry count is bounded by the candidate-index count. -/
lemma alpha3_le_candidate3_card {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hP3 : S.Plevel 3 = ∅)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    S.alpha 3 ≤ (candidate3 S a b).card := by
  rw [Paper9.alpha_below_four_eq_card hq (by norm_num)]
  exact (Finset.card_le_card (Xlevel3_subset_candidate3 hq hP hP3 ha hb)).trans
    Finset.card_image_le

/-- The non-primitive top Apéry count is bounded by the candidate-index count. -/
lemma alpha4_le_candidate4_card {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    S.alpha 4 ≤ (candidate4 S a b).card := by
  rw [Paper9.alpha_four_eq_card hq]
  exact (Finset.card_le_card (XqMinusP_subset_candidate4 hq hP ha hb)).trans
    Finset.card_image_le

/-- There are at most three level-three candidates. -/
lemma candidate3_card_le_three (S : NS) (a b : ℕ) :
    (candidate3 S a b).card ≤ 3 := by
  simpa using Finset.card_le_univ (candidate3 S a b)

/-- The six incompatibilities between pair and triple candidates in level four. -/
lemma level4_pair_triple_incompatible {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    ¬ (S.inLevel 4 (a + a) ∧ S.inLevel 4 (a + a + a)) ∧
    ¬ (S.inLevel 4 (a + a) ∧ S.inLevel 4 (a + a + b)) ∧
    ¬ (S.inLevel 4 (a + b) ∧ S.inLevel 4 (a + a + b)) ∧
    ¬ (S.inLevel 4 (a + b) ∧ S.inLevel 4 (a + b + b)) ∧
    ¬ (S.inLevel 4 (b + b) ∧ S.inLevel 4 (a + b + b)) ∧
    ¬ (S.inLevel 4 (b + b) ∧ S.inLevel 4 (b + b + b)) := by
  -- Only the level-two input intervals and `ρ < m` are needed.
  have ha2 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  unfold NS.inLevel at ha2 hb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro ⟨h0, h1⟩ <;> unfold NS.inLevel at h0 h1 <;> omega

/-- No triple candidate occurs in level four when `ρ ≤ 2`. -/
lemma no_triple_candidate_of_rho_le_two {S : NS} {a b : ℕ}
    (hrho : S.rho ≤ 2) (hm : S.rho + 2 ≤ S.mult)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    ¬ S.inLevel 4 (a + a + a) ∧
    ¬ S.inLevel 4 (a + a + b) ∧
    ¬ S.inLevel 4 (a + b + b) ∧
    ¬ S.inLevel 4 (b + b + b) := by
  -- Each lower level-two bound contradicts the corresponding upper level-four bound.
  have ha2 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  unfold NS.inLevel at ha2 hb2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold NS.inLevel at h <;> omega

/-- The three triple conditions imply all three pair conditions in level three. -/
lemma pair_candidates3_of_all_triples {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2)
    (hAAA : S.inLevel 4 (a + a + a))
    (hBBB : S.inLevel 4 (b + b + b)) :
    S.inLevel 3 (a + a) ∧ S.inLevel 3 (a + b) ∧ S.inLevel 3 (b + b) := by
  -- The two outer triple conditions force all three pair sums into `I₃`.
  have ha2 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  unfold NS.inLevel at ha2 hb2 hAAA hBBB
  refine ⟨?_, ?_, ?_⟩ <;> unfold NS.inLevel <;> omega

/-- Distinct primitive level-two values give `m ≤ 2ρ-4` when both outer triples occur. -/
lemma mult_le_two_rho_sub_four_of_all_triples {S : NS} {a b : ℕ}
    (hab : a ≠ b) (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2)
    (hAAA : S.inLevel 4 (a + a + a))
    (hBBB : S.inLevel 4 (b + b + b)) :
    S.mult ≤ 2 * S.rho - 4 := by
  -- Use whichever of `a,b` is strictly larger to avoid floor division.
  have ha2 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  unfold NS.inLevel at ha2 hb2 hAAA hBBB
  rcases lt_or_gt_of_ne hab with hab' | hab'
  · omega
  · omega

/-- All four triple candidates force `c₃ = 3`. -/
lemma candidate3_card_eq_three_of_all_triples {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2)
    (hAAA : S.inLevel 4 (a + a + a))
    (hBBB : S.inLevel 4 (b + b + b)) :
    (candidate3 S a b).card = 3 := by
  -- The three pair conditions fill the three-element index type.
  obtain ⟨hAA, hAB, hBB⟩ := pair_candidates3_of_all_triples ha hb hAAA hBBB
  have hset : candidate3 S a b = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    fin_cases i
    · exact mem_candidate3.mpr (by simpa [normalForm3] using hAA)
    · exact mem_candidate3.mpr (by simpa [normalForm3] using hAB)
    · exact mem_candidate3.mpr (by simpa [normalForm3] using hBB)
  rw [hset]
  simp

/-- All four triple candidates force exactly the four triple indices in level four. -/
lemma candidate4_card_eq_four_of_all_triples {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2)
    (hAAA : S.inLevel 4 (a + a + a))
    (hAAB : S.inLevel 4 (a + a + b))
    (hABB : S.inLevel 4 (a + b + b))
    (hBBB : S.inLevel 4 (b + b + b)) :
    (candidate4 S a b).card = 4 := by
  -- Pair indices are excluded by the incompatibilities.
  obtain ⟨e03, e04, e14, e15, e25, e26⟩ := level4_pair_triple_incompatible ha hb
  have h0 : ¬ S.inLevel 4 (a + a) := fun h => e03 ⟨h, hAAA⟩
  have h1 : ¬ S.inLevel 4 (a + b) := fun h => e14 ⟨h, hAAB⟩
  have h2 : ¬ S.inLevel 4 (b + b) := fun h => e26 ⟨h, hBBB⟩
  -- The candidate set is precisely `{3,4,5,6}`.
  have hset : candidate4 S a b = {3, 4, 5, 6} := by
    ext i
    fin_cases i
    · simp [mem_candidate4, normalForm4, h0]
    · simp [mem_candidate4, normalForm4, h1]
    · simp [mem_candidate4, normalForm4, h2]
    · simp [mem_candidate4, normalForm4, hAAA]
    · simp [mem_candidate4, normalForm4, hAAB]
    · simp [mem_candidate4, normalForm4, hABB]
    · simp [mem_candidate4, normalForm4, hBBB]
  rw [hset]
  decide

/-- Unless all four triple conditions hold, there are at most three level-four candidates. -/
lemma candidate4_card_le_three_or_all_triples {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    (candidate4 S a b).card ≤ 3 ∨
      (S.inLevel 4 (a + a + a) ∧ S.inLevel 4 (a + a + b) ∧
        S.inLevel 4 (a + b + b) ∧ S.inLevel 4 (b + b + b)) := by
  -- Enumerate only the seven Boolean level conditions; arithmetic is in the exclusion lemma.
  obtain ⟨e03, e04, e14, e15, e25, e26⟩ := level4_pair_triple_incompatible ha hb
  by_cases h0 : S.inLevel 4 (a + a) <;>
  by_cases h1 : S.inLevel 4 (a + b) <;>
  by_cases h2 : S.inLevel 4 (b + b) <;>
  by_cases h3 : S.inLevel 4 (a + a + a) <;>
  by_cases h4 : S.inLevel 4 (a + a + b) <;>
  by_cases h5 : S.inLevel 4 (a + b + b) <;>
  by_cases h6 : S.inLevel 4 (b + b + b) <;>
    simp [candidate4, normalForm4, h0, h1, h2, h3, h4, h5, h6,
      e03, e04, e14, e15, e25, e26] at *

/-- For `ρ ≤ 2`, the weighted candidate count is at most `12 + ρ`. -/
lemma weighted_candidates_of_rho_le_two {S : NS} {a b : ℕ}
    (hrho : S.rho ≤ 2) (hm : S.rho + 2 ≤ S.mult)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2) :
    (candidate3 S a b).card + 4 * (candidate4 S a b).card ≤ 12 + S.rho := by
  -- Triple indices are absent, and no pair can occur in both level three and level four.
  obtain ⟨h3, h4, h5, h6⟩ := no_triple_candidate_of_rho_le_two hrho hm ha hb
  have d0 : ¬ (S.inLevel 3 (a + a) ∧ S.inLevel 4 (a + a)) := by
    rintro ⟨h3', h4'⟩
    have := Section5.inLevel_unique h3' h4'
    omega
  have d1 : ¬ (S.inLevel 3 (a + b) ∧ S.inLevel 4 (a + b)) := by
    rintro ⟨h3', h4'⟩
    have := Section5.inLevel_unique h3' h4'
    omega
  have d2 : ¬ (S.inLevel 3 (b + b) ∧ S.inLevel 4 (b + b)) := by
    rintro ⟨h3', h4'⟩
    have := Section5.inLevel_unique h3' h4'
    omega
  -- Enumerate the six pair conditions; impossible double-level branches close by `d0,d1,d2`.
  by_cases a3 : S.inLevel 3 (a + a) <;>
  by_cases b3 : S.inLevel 3 (a + b) <;>
  by_cases c3 : S.inLevel 3 (b + b) <;>
  by_cases a4 : S.inLevel 4 (a + a) <;>
  by_cases b4 : S.inLevel 4 (a + b) <;>
  by_cases c4 : S.inLevel 4 (b + b) <;>
    simp [candidate3, candidate4, normalForm3, normalForm4,
      a3, b3, c3, a4, b4, c4, h3, h4, h5, h6, d0, d1, d2] at * <;> omega

/-- Depth four gives the additive form `ρ + 2 ≤ m` of Lemma `lem:tau`. -/
lemma rho_add_two_le_mult_depth4 (S : NS) (hq : S.q = 4) : S.rho + 2 ≤ S.mult := by
  -- First rule out conductor `3m+1`, since `3m` would be a Frobenius element in `S`.
  have hdiv := S.conductor_add_mult_sub_one_eq
  rw [hq] at hdiv
  have hmod := Nat.mod_lt (S.conductor + S.mult - 1) S.mult_pos
  have hclow : 3 * S.mult + 1 ≤ S.conductor := by
    have hm := S.mult_pos
    omega
  have hcne : S.conductor ≠ 3 * S.mult + 1 := by
    intro hc
    have hfrob : S.frob = 3 * S.mult := by
      unfold NS.conductor at hc
      omega
    have hmem : 3 * S.mult ∈ S := by
      have h1 : S.mult + S.mult + S.mult = 3 * S.mult := by ring
      rw [← h1]
      exact S.add_mem (S.add_mem S.mult_mem S.mult_mem) S.mult_mem
    have hnot : S.frob ∉ S := S.frob_not_mem
    rw [hfrob] at hnot
    exact hnot hmem
  have hc : 3 * S.mult + 2 ≤ S.conductor := by omega
  have hc4 := S.conductor_add_rho
  rw [hq] at hc4
  omega

/-- An Apéry element at least `m` cannot remain Apéry if subtracting `m` stays in `S`. -/
lemma not_mem_Xlevel_of_sub_mult_mem {S : NS} {x j : ℕ}
    (hm : S.mult ≤ x) (hsub : x - S.mult ∈ S) : x ∉ S.Xlevel j := by
  intro hx
  have h := (S.mem_apery.mp (S.mem_Xlevel.mp hx).1).2
  rcases h with hlt | hnot
  · exact (Nat.not_lt_of_ge hm) hlt
  · exact hnot hsub

/-- The only possible exceptional parameters in Theorem `thm:120`. -/
lemma exceptional_parameters {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hab : a ≠ b)
    (hrho : S.rho ≤ 6)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2)
    (hAAA : S.inLevel 4 (a + a + a))
    (hAAB : S.inLevel 4 (a + a + b))
    (hABB : S.inLevel 4 (a + b + b))
    (hBBB : S.inLevel 4 (b + b + b)) :
    S.mult = 8 ∧ S.rho = 6 ∧ ((a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 10)) := by
  -- The floor-free bound and `ρ + 2 ≤ m` force `ρ = 6` and `m = 8`.
  have hm := rho_add_two_le_mult_depth4 S hq
  have hle := mult_le_two_rho_sub_four_of_all_triples hab ha hb hAAA hBBB
  have hrho6 : S.rho = 6 := by omega
  have hm8 : S.mult = 8 := by omega
  -- In these parameters both primitives lie in `{10,11}`.
  have ha2 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  unfold NS.inLevel at ha2 hb2 hAAA hBBB
  rw [hrho6, hm8] at ha2 hb2 hAAA hBBB
  have haopt : a = 10 ∨ a = 11 := by omega
  have hbopt : b = 10 ∨ b = 11 := by omega
  refine ⟨hm8, hrho6, ?_⟩
  rcases haopt with ha10 | ha11 <;> rcases hbopt with hb10 | hb11
  · exact (hab (ha10.trans hb10.symm)).elim
  · exact Or.inl ⟨ha10, hb11⟩
  · exact Or.inr ⟨ha11, hb10⟩
  · exact (hab (ha11.trans hb11.symm)).elim

/-- In the exceptional branch, at most two top Apéry elements are non-primitive. -/
lemma exceptional_alpha4_le_two {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hm8 : S.mult = 8)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 2)
    (hAAA : S.inLevel 4 (a + a + a))
    (hAAB : S.inLevel 4 (a + a + b))
    (hABB : S.inLevel 4 (a + b + b))
    (hBBB : S.inLevel 4 (b + b + b))
    (hord : (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 10)) :
    S.alpha 4 ≤ 2 := by
  -- Pair candidates are incompatible with the four triple candidates.
  obtain ⟨e03, e04, e14, e15, e25, e26⟩ := level4_pair_triple_incompatible ha hb
  -- In either ordering, the surviving values are precisely `31` and `33`.
  have hsub : S.XqMinusP ⊆ ({31, 33} : Finset ℕ) := by
    intro x hx
    have hxX := (Paper9.mem_top_level_of_mem_XqMinusP hq hx).1
    have hximg := XqMinusP_subset_candidate4 hq hP ha hb hx
    rcases Finset.mem_image.mp hximg with ⟨i, hi, rfl⟩
    have hlev := mem_candidate4.mp hi
    rcases hord with ⟨ha10, hb11⟩ | ⟨ha11, hb10⟩
    · subst a
      subst b
      -- Here `30-8 = 22 = 11+11` and `32-8 = 24 = 8+8+8`.
      have h22 : 22 ∈ S := by
        have h := S.add_mem (Paper9.Xlevel_subset_S hb) (Paper9.Xlevel_subset_S hb)
        norm_num at h
        exact h
      have h24 : 24 ∈ S := by
        have h := S.add_mem (S.add_mem S.mult_mem S.mult_mem) S.mult_mem
        rw [hm8] at h
        norm_num at h
        exact h
      have h30 : 30 ∉ S.Xlevel 4 :=
        not_mem_Xlevel_of_sub_mult_mem (by rw [hm8]; norm_num) (by rw [hm8]; exact h22)
      have h32 : 32 ∉ S.Xlevel 4 :=
        not_mem_Xlevel_of_sub_mult_mem (by rw [hm8]; norm_num) (by rw [hm8]; exact h24)
      fin_cases i
      · exact (e03 ⟨by simpa [normalForm4] using hlev, hAAA⟩).elim
      · exact (e14 ⟨by simpa [normalForm4] using hlev, hAAB⟩).elim
      · exact (e26 ⟨by simpa [normalForm4] using hlev, hBBB⟩).elim
      · exact (h30 (by simpa [normalForm4] using hxX)).elim
      · simp [normalForm4]
      · exact (h32 (by simpa [normalForm4] using hxX)).elim
      · simp [normalForm4]
    · subst a
      subst b
      -- Here `30-8 = 22 = 11+11` uses `a`, with the same `24` argument for `32`.
      have h22 : 22 ∈ S := by
        have h := S.add_mem (Paper9.Xlevel_subset_S ha) (Paper9.Xlevel_subset_S ha)
        norm_num at h
        exact h
      have h24 : 24 ∈ S := by
        have h := S.add_mem (S.add_mem S.mult_mem S.mult_mem) S.mult_mem
        rw [hm8] at h
        norm_num at h
        exact h
      have h30 : 30 ∉ S.Xlevel 4 :=
        not_mem_Xlevel_of_sub_mult_mem (by rw [hm8]; norm_num) (by rw [hm8]; exact h22)
      have h32 : 32 ∉ S.Xlevel 4 :=
        not_mem_Xlevel_of_sub_mult_mem (by rw [hm8]; norm_num) (by rw [hm8]; exact h24)
      fin_cases i
      · exact (e03 ⟨by simpa [normalForm4] using hlev, hAAA⟩).elim
      · exact (e14 ⟨by simpa [normalForm4] using hlev, hAAB⟩).elim
      · exact (e26 ⟨by simpa [normalForm4] using hlev, hBBB⟩).elim
      · simp [normalForm4]
      · exact (h32 (by simpa [normalForm4] using hxX)).elim
      · simp [normalForm4]
      · exact (h30 (by simpa [normalForm4] using hxX)).elim
  rw [Paper9.alpha_four_eq_card hq]
  exact (Finset.card_le_card hsub).trans (by decide)

end Profile120
end Paper10
end NumericalSemigroup
