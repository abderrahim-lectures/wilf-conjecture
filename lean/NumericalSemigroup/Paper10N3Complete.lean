import NumericalSemigroup.Paper10Core
import NumericalSemigroup.Paper8Generated

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# Paper 10, `cor:n3complete`: corrected three-left-primitive assembly

The paper claims `0 ≤ W₀` and `0 ≤ W`.  Its own `(3,0,0)` exception, and the
library's `CounterS`, have `W₀ = -1`.  Thus the correct uniform statement is
`-1 ≤ W₀` and `0 ≤ W`.  Only the nonnegativity conclusions of `thm:210` and
`thm:120` remain as explicit input predicates.
-/

namespace NumericalSemigroup.Paper10

/-- The `W₀ ≥ 0` conclusion needed from Paper 10 `thm:210`. -/
def Thm210W0Nonneg : Prop :=
  ∀ S : NS, S.q = 4 → S.p 1 = 2 → S.p 2 = 1 → S.p 3 = 0 → 0 ≤ S.W0

/-- The `W₀ ≥ 0` conclusion needed from Paper 10 `thm:120`. -/
def Thm120W0Nonneg : Prop :=
  ∀ S : NS, S.q = 4 → S.p 1 = 1 → S.p 2 = 2 → S.p 3 = 0 → 0 ≤ S.W0

/-- A three-element `Pleft` containing the multiplicity has the displayed form. -/
lemma exists_pair_of_Pleft_card_three {S : NS} (hq : S.q = 4)
    (hn : S.Pleft.card = 3) :
    ∃ a b : ℕ, a ≠ S.mult ∧ b ≠ S.mult ∧ a ≠ b ∧
      S.Pleft = {S.mult, a, b} := by
  rcases Finset.card_eq_three.mp hn with ⟨x, y, z, hxy, hxz, hyz, hset⟩
  have hm : S.mult ∈ ({x, y, z} : Finset ℕ) := by
    rw [← hset]
    exact GeneralProfileBands.mult_mem_Pleft_gen (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨y, z, hxy.symm, hxz.symm, hyz, hset⟩
  · refine ⟨x, z, hxy, hyz.symm, hxz, ?_⟩
    exact hset.trans (by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto)
  · exact ⟨x, y, hxz, hyz, hxy, hset.trans (by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto)⟩

/-- A non-multiplicity left primitive at depth four occurs in level 1, 2, or 3. -/
lemma mem_Xlevel_cases_of_mem_Pleft {S : NS} {x : ℕ} (hq : S.q = 4)
    (hxP : x ∈ S.Pleft) (hxm : x ≠ S.mult) :
    x ∈ S.Xlevel 1 ∨ x ∈ S.Xlevel 2 ∨ x ∈ S.Xlevel 3 := by
  have hxU : x ∈ S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3 := by
    rw [← GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq]
    exact hxP
  rcases Finset.mem_union.mp hxU with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · left
      rw [GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one] at h1
      exact (Finset.mem_insert.mp h1).resolve_left hxm
    · exact Or.inr (Or.inl (Paper7.Plevel_subset_Xlevel_of_two_le (by omega) h2))
  · exact Or.inr (Or.inr (Paper7.Plevel_subset_Xlevel_of_two_le (by omega) h3))

/-- A left primitive in an Apéry level is a primitive in that same level. -/
lemma mem_Plevel_of_mem_Pleft_and_Xlevel {S : NS} {x j : ℕ}
    (hxP : x ∈ S.Pleft) (hx : x ∈ S.Xlevel j) : x ∈ S.Plevel j := by
  exact (S.mem_Plevel).mpr ⟨Paper9.Xlevel_subset_S hx,
    (S.mem_Xlevel.mp hx).2, (S.mem_Pleft.mp hxP).1⟩

/-- Two different Apéry levels are disjoint. -/
lemma not_mem_Xlevel_of_mem_Xlevel_ne {S : NS} {i j x : ℕ}
    (hi : x ∈ S.Xlevel i) (hij : i ≠ j) : x ∉ S.Xlevel j := by
  intro hj
  exact hij (Section5.inLevel_unique (S.mem_Xlevel.mp hi).2 (S.mem_Xlevel.mp hj).2)

/-- If `p₁ ≥ 2`, a non-multiplicity left primitive lies in `X₁`. -/
lemma exists_Xlevel_one_of_two_le_p_one {S : NS} (hq : S.q = 4)
    (hp1 : 2 ≤ S.p 1) : ∃ x, x ∈ S.Xlevel 1 ∧ x ∈ S.Pleft := by
  have ha1 := (Paper7.lem_alpha S (by omega)).2.1
  have hcard : 0 < (S.Xlevel 1).card := by
    unfold NS.alpha at ha1
    rw [if_pos (by omega : 1 < S.q)] at ha1
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨x, hx, Depth5Gen.Xlevel_one_subset_Pleft (by omega) hx⟩

/-- A positive profile entry in level two or three gives an Apéry witness. -/
lemma exists_Xlevel_of_p_pos {S : NS} {j : ℕ} (hq : S.q = 4)
    (hj : j = 2 ∨ j = 3) (hp : 0 < S.p j) :
    ∃ x, x ∈ S.Xlevel j ∧ x ∈ S.Pleft := by
  have hcard : 0 < (S.Plevel j).card := hp
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  have hxP : x ∈ S.Pleft := Paper9.mem_Pleft_of_Plevel_below
    (by rcases hj with rfl | rfl <;> omega) (by rcases hj with rfl | rfl <;> omega) hx
  exact ⟨x, Paper7.Plevel_subset_Xlevel_of_two_le
    (by rcases hj with rfl | rfl <;> omega) hx, hxP⟩

/-- Under profile `(2,0,1)`, the two non-multiplicity primitives occupy
levels one and three, in one of the two possible orders. -/
lemma levels_201 {S : NS} {a b : ℕ} (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b}) (hp1 : S.p 1 = 2) (hp3 : S.p 3 = 1) :
    (a ∈ S.Xlevel 1 ∧ b ∈ S.Xlevel 3) ∨
      (b ∈ S.Xlevel 1 ∧ a ∈ S.Xlevel 3) := by
  obtain ⟨x, hx1, hxP⟩ := exists_Xlevel_one_of_two_le_p_one hq (by omega)
  obtain ⟨y, hy3, hyP⟩ := exists_Xlevel_of_p_pos hq (Or.inr rfl) (by omega)
  have hxm : x ≠ S.mult := by
    intro h
    subst x
    exact Section5.mult_not_mem_Xlevel_one S hx1
  have hym : y ≠ S.mult := by
    intro h
    subst y
    have h1 := Paper9.mult_inLevel_one S
    have h3 := (S.mem_Xlevel.mp hy3).2
    have := Section5.inLevel_unique h1 h3
    omega
  rw [hP] at hxP hyP
  simp only [Finset.mem_insert, Finset.mem_singleton, hxm, hym, false_or] at hxP hyP
  rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
  · exact (not_mem_Xlevel_of_mem_Xlevel_ne hx1 (by norm_num : 1 ≠ 3) hy3).elim
  · exact Or.inl ⟨hx1, hy3⟩
  · exact Or.inr ⟨hx1, hy3⟩
  · exact (not_mem_Xlevel_of_mem_Xlevel_ne hx1 (by norm_num : 1 ≠ 3) hy3).elim

/-- Under profile `(1,1,1)`, levels two and three contain the two distinct
non-multiplicity primitives, in one of the two possible orders. -/
lemma levels_111 {S : NS} {a b : ℕ} (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b}) (hp2 : S.p 2 = 1) (hp3 : S.p 3 = 1) :
    (a ∈ S.Xlevel 2 ∧ b ∈ S.Xlevel 3) ∨
      (b ∈ S.Xlevel 2 ∧ a ∈ S.Xlevel 3) := by
  obtain ⟨x, hx2, hxP⟩ := exists_Xlevel_of_p_pos hq (Or.inl rfl) (by omega)
  obtain ⟨y, hy3, hyP⟩ := exists_Xlevel_of_p_pos hq (Or.inr rfl) (by omega)
  have hxm : x ≠ S.mult := by
    intro h
    subst x
    have h1 := Paper9.mult_inLevel_one S
    have h2 := (S.mem_Xlevel.mp hx2).2
    have := Section5.inLevel_unique h1 h2
    omega
  have hym : y ≠ S.mult := by
    intro h
    subst y
    have h1 := Paper9.mult_inLevel_one S
    have h3 := (S.mem_Xlevel.mp hy3).2
    have := Section5.inLevel_unique h1 h3
    omega
  rw [hP] at hxP hyP
  simp only [Finset.mem_insert, Finset.mem_singleton, hxm, hym, false_or] at hxP hyP
  rcases hxP with rfl | rfl <;> rcases hyP with rfl | rfl
  · exact (not_mem_Xlevel_of_mem_Xlevel_ne hx2 (by norm_num : 2 ≠ 3) hy3).elim
  · exact Or.inl ⟨hx2, hy3⟩
  · exact Or.inr ⟨hx2, hy3⟩
  · exact (not_mem_Xlevel_of_mem_Xlevel_ne hx2 (by norm_num : 2 ≠ 3) hy3).elim

/-- With `p₁=1` and `p₂=0`, a non-multiplicity left primitive is in level three. -/
lemma mem_Xlevel_three_of_p_one_eq_one_p_two_eq_zero {S : NS} {x : ℕ}
    (hq : S.q = 4) (hxP : x ∈ S.Pleft) (hxm : x ≠ S.mult)
    (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0) : x ∈ S.Xlevel 3 := by
  rcases mem_Xlevel_cases_of_mem_Pleft hq hxP hxm with h1 | h2 | h3
  · have ha1 := (Paper7.lem_alpha S (by omega)).2.1
    have hzero : S.alpha 1 = 0 := by omega
    unfold NS.alpha at hzero
    rw [if_pos (by omega : 1 < S.q)] at hzero
    have hX : S.Xlevel 1 = ∅ := Finset.card_eq_zero.mp hzero
    rw [hX] at h1
    exact (Finset.notMem_empty x h1).elim
  · have hP2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp hp2
    have hx2 := mem_Plevel_of_mem_Pleft_and_Xlevel hxP h2
    rw [hP2] at hx2
    exact (Finset.notMem_empty x hx2).elim
  · exact h3

/-- At depth four with three left primitives, `|L|>4`. -/
lemma L_card_gt_four_of_three_left {S : NS} (hq : S.q = 4)
    (hn : S.Pleft.card = 3) : 4 < S.L.card := by
  have hH := Paper7.H_ge_n S (by omega)
  have hL := (Paper7.prop_45 S (by omega)).2
  have ha0 := (Paper7.lem_alpha S (by omega)).1
  rw [hq] at hL
  norm_num [Finset.sum_range_succ, ha0] at hL
  have hH' : Paper7.H S = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 := by
    unfold Paper7.H
    rw [hq]
    norm_num [Finset.sum_range_succ, ha0]
  rw [hn] at hH
  omega

/-- Proposition 2.2 and `|L|>4` turn `W₀≥0` into `W≥0`. -/
lemma W_nonneg_of_W0_nonneg {S : NS} (hq : S.q = 4)
    (hn : S.Pleft.card = 3) (hW0 : 0 ≤ S.W0) : 0 ≤ S.W := by
  have hL : 4 < S.L.card := L_card_gt_four_of_three_left hq hn
  have hLN : S.q ≤ S.L.card := by rw [hq]; omega
  have hLZ : (0 : ℤ) ≤ (S.L.card : ℤ) - (S.q : ℤ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hLN)
  rw [Paper9.prop_22]
  exact add_nonneg hW0 (mul_nonneg (by positivity) hLZ)

/-- Corrected `cor:n3complete`: `W₀≥-1` and `W≥0`.  The only inputs are
precisely the nonnegativity conclusions of the two remaining profile theorems. -/
theorem cor_n3complete_corrected (h210 : Thm210W0Nonneg) (h120 : Thm120W0Nonneg)
    (S : NS) (hq : S.q = 4) (hn : S.Pleft.card = 3) :
    -1 ≤ S.W0 ∧ 0 ≤ S.W := by
  have hsum := Paper7.Pleft_card_eq_sum_p S (by omega)
  rw [hq] at hsum
  have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  rw [hIcc] at hsum
  norm_num [Finset.sum_insert] at hsum
  have hm : S.mult ∈ S.Plevel 1 := Paper9.mult_mem_Plevel_one S
  have hp1pos : 0 < S.p 1 := Finset.card_pos.mpr ⟨S.mult, hm⟩
  have hc :
      (S.p 1 = 3 ∧ S.p 2 = 0 ∧ S.p 3 = 0) ∨
      (S.p 1 = 2 ∧ S.p 2 = 1 ∧ S.p 3 = 0) ∨
      (S.p 1 = 2 ∧ S.p 2 = 0 ∧ S.p 3 = 1) ∨
      (S.p 1 = 1 ∧ S.p 2 = 2 ∧ S.p 3 = 0) ∨
      (S.p 1 = 1 ∧ S.p 2 = 1 ∧ S.p 3 = 1) ∨
      (S.p 1 = 1 ∧ S.p 2 = 0 ∧ S.p 3 = 2) := by
    omega
  rcases hc with h300 | h210p | h201 | h120p | h111 | h102
  · rcases h300 with ⟨hp1, hp2, hp3⟩
    have hp : Paper9.ConcentratedQ4N3 S := ⟨hq, hp1, hp2, hp3⟩
    refine ⟨Paper9.cor_Bshape hp, ?_⟩
    by_cases hneg : S.W0 < 0
    · have h := (Paper9.cor_Bnear hp).2 hneg
      omega
    · exact W_nonneg_of_W0_nonneg hq hn (le_of_not_gt hneg)
  · rcases h210p with ⟨hp1, hp2, hp3⟩
    have hW0 := h210 S hq hp1 hp2 hp3
    exact ⟨by omega, W_nonneg_of_W0_nonneg hq hn hW0⟩
  · rcases h201 with ⟨hp1, hp2, hp3⟩
    obtain ⟨a, b, ham, hbm, hab, hP⟩ := exists_pair_of_Pleft_card_three hq hn
    have hW0 : 0 ≤ S.W0 := by
      rcases levels_201 hq hP hp1 hp3 with h | h
      · have hh := Paper9.prop_profiles_i S a b hq hP ham hbm hab h.1 h.2
        omega
      · have hP' : S.Pleft = {S.mult, b, a} := hP.trans (by
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto)
        have hh := Paper9.prop_profiles_i S b a hq hP' hbm ham hab.symm h.1 h.2
        omega
    exact ⟨by omega, W_nonneg_of_W0_nonneg hq hn hW0⟩
  · rcases h120p with ⟨hp1, hp2, hp3⟩
    have hW0 := h120 S hq hp1 hp2 hp3
    exact ⟨by omega, W_nonneg_of_W0_nonneg hq hn hW0⟩
  · rcases h111 with ⟨hp1, hp2, hp3⟩
    obtain ⟨a, b, ham, hbm, hab, hP⟩ := exists_pair_of_Pleft_card_three hq hn
    have hW0 : 0 ≤ S.W0 := by
      rcases levels_111 hq hP hp2 hp3 with h | h
      · have hh := Paper9.prop_profiles_ii S a b hq hP ham hbm hab h.1 h.2
        omega
      · have hP' : S.Pleft = {S.mult, b, a} := hP.trans (by
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto)
        have hh := Paper9.prop_profiles_ii S b a hq hP' hbm ham hab.symm h.1 h.2
        omega
    exact ⟨by omega, W_nonneg_of_W0_nonneg hq hn hW0⟩
  · rcases h102 with ⟨hp1, hp2, hp3⟩
    obtain ⟨a, b, ham, hbm, hab, hP⟩ := exists_pair_of_Pleft_card_three hq hn
    have haP : a ∈ S.Pleft := by rw [hP]; simp
    have hbP : b ∈ S.Pleft := by rw [hP]; simp
    have ha3 := mem_Xlevel_three_of_p_one_eq_one_p_two_eq_zero hq haP ham hp1 hp2
    have hb3 := mem_Xlevel_three_of_p_one_eq_one_p_two_eq_zero hq hbP hbm hp1 hp2
    have hh := Paper9.prop_profiles_iii S a b hq hP ham hbm hab ha3 hb3
    have hW0 : 0 ≤ S.W0 := by omega
    exact ⟨by omega, W_nonneg_of_W0_nonneg hq hn hW0⟩

/-- Apéry certificate for `〈14,22,23〉 ∪ [56,∞)`, the sharp `(3,0,0)` case. -/
def counterDataN3 : Paper8Witnesses.GeneratedData where
  m := 14
  gs := [14, 22, 23]
  C := 56
  wL := [0, 57, 44, 45, 46, 61, 62, 63, 22, 23, 66, 67, 68, 69]
  wF := fun r => [0, 57, 44, 45, 46, 61, 62, 63, 22, 23, 66, 67, 68, 69].getD r 0
  reps := [[], [], [22, 22], [22, 23], [23, 23], [], [], [], [22], [23], [], [], [], []]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The certified sharp counterexample semigroup. -/
abbrev counterNS3 : NS := counterDataN3.NS

/-- Its depth is four. -/
lemma counterNS3_q : counterNS3.q = 4 := by rw [counterDataN3.q]; decide

/-- Its left primitives are exactly `14,22,23`. -/
lemma counterNS3_Pleft : counterNS3.Pleft = {14, 22, 23} := by
  calc
    counterNS3.Pleft = [14, 22, 23].toFinset :=
      counterDataN3.Pleft_eq (by decide) (by decide)
    _ = {14, 22, 23} := by decide

/-- It has exactly three left primitives. -/
lemma counterNS3_Pleft_card : counterNS3.Pleft.card = 3 := by
  rw [counterNS3_Pleft]
  decide

/-- Its left set has thirteen elements. -/
lemma counterNS3_L_card : counterNS3.L.card = 13 := by
  rw [counterDataN3.L_card]
  decide

/-- Its top decomposable count is ten. -/
lemma counterNS3_dq : counterNS3.dq = 10 := by
  rw [counterDataN3.dq_count]
  decide

/-- Its top-box deficit is zero. -/
lemma counterNS3_rho : counterNS3.rho = 0 := by rw [counterDataN3.rho]; decide

/-- Its Wilf constant is exactly `-1`, refuting the paper's literal corollary. -/
lemma counterNS3_W0 : counterNS3.W0 = -1 := by
  unfold NS.W0
  rw [counterNS3_Pleft_card, counterNS3_L_card, counterNS3_q,
    counterNS3_dq, counterNS3_rho]
  decide

/-- The paper's literal uniform `W₀≥0` assertion is false. -/
theorem cor_n3complete_literal_W0_false :
    ¬ (∀ S : NS, S.q = 4 → S.Pleft.card = 3 → 0 ≤ S.W0) := by
  intro h
  have hw := h counterNS3 counterNS3_q counterNS3_Pleft_card
  rw [counterNS3_W0] at hw
  norm_num at hw


end NumericalSemigroup.Paper10
