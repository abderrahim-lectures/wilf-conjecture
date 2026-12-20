import NumericalSemigroup.GeneralQ4
import NumericalSemigroup.MonomialQuotient

/-!
# General-profile quotient algebras and Hilbert functions (Task 2)

This file formalizes Lemma 7.1 / Lemma 6.1 of
`results/general-q4-complete.md`: for a depth-four numerical semigroup `S`
(`NS` base) and `A = S.Pleft = P ∩ L`, the three standard graded quotient
algebras `H₁`, `H₁'`, `H₂` have the asserted degree-1..4 Hilbert functions,
and their canonical bases are indexed by the explicit survivor finsets
`ordinarySurvivors`, `H1'` survivors and `cumSurvivors`.
-/

namespace NumericalSemigroup
namespace GeneralQ4

open Section5

/-! ## 1. Basic facts about `Pleft`, levels and sumsets -/

lemma Pleft_subset_S (S : NS) : ∀ a ∈ S.Pleft, a ∈ S := by
  intro a ha
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

lemma Pleft_primitive {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1

lemma Pleft_lt_conductor {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

lemma Pleft_ge_mult {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : S.mult ≤ a := by
  have hp := Pleft_primitive ha
  exact S.mult_le hp.1 hp.2.1

lemma Pleft_pos {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : 0 < a :=
  (Pleft_primitive ha).2.1

lemma mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos hsum
  have hy' := S.mult_le hy hypos
  have hz' := S.mult_le hz hzpos
  omega

lemma mult_mem_Pleft {S : NS} (hq : S.q = 4) : S.mult ∈ S.Pleft := by
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (mult_isPrimitive S), ?_⟩
  rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma mult_lt_conductor {S : NS} (hq : S.q = 4) : S.mult < S.conductor := by
  have hmem := mult_mem_Pleft (S := S) hq
  exact Pleft_lt_conductor hmem

/-- The level of an integer is the quotient `(ν + ρ) / m`. -/
lemma inLevel_div (S : NS) (ν : ℕ) : S.inLevel ((ν + S.rho) / S.mult) ν := by
  unfold NS.inLevel
  have hm := S.mult_pos
  set j := (ν + S.rho) / S.mult with hj
  have hdecomp : j * S.mult + (ν + S.rho) % S.mult = ν + S.rho := by
    rw [hj]
    simpa [mul_comm] using Nat.div_add_mod (ν + S.rho) S.mult
  have hmod : (ν + S.rho) % S.mult < S.mult := Nat.mod_lt _ hm
  constructor
  · have : j * S.mult ≤ ν + S.rho := by omega
    omega
  · have : ν + S.rho < (j + 1) * S.mult := by
      rw [Nat.add_mul, one_mul]
      omega
    omega

lemma exists_inLevel (S : NS) (ν : ℕ) : ∃ j, S.inLevel j ν :=
  ⟨(ν + S.rho) / S.mult, inLevel_div S ν⟩

lemma level_le_four_of_apery {S : NS} (hq : S.q = 4) {ν : ℕ}
    (hν : S.IsApery ν) {j : ℕ} (hj : S.inLevel j ν) : j ≤ 4 := by
  by_contra hgt
  have hj5 : 5 ≤ j := by omega
  have hlt := apery_lt_five_mul_sub_rho hq hν
  have hlow : 5 * S.mult - S.rho ≤ j * S.mult - S.rho :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hj5) S.rho
  unfold NS.inLevel at hj
  omega

lemma level_ge_two_of_two_mul_le {S : NS} {ν j : ℕ}
    (hge : 2 * S.mult ≤ ν) (hj : S.inLevel j ν) : 2 ≤ j := by
  by_contra hlt
  have hj2 : j ≤ 1 := by omega
  unfold NS.inLevel at hj
  have hup : (j + 1) * S.mult ≤ 2 * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have : (j + 1) * S.mult - S.rho ≤ 2 * S.mult :=
    Nat.le_trans (Nat.sub_le _ _) hup
  omega

lemma level_ge_three_of_three_mul_le {S : NS} {ν j : ℕ}
    (hge : 3 * S.mult ≤ ν) (hj : S.inLevel j ν) : 3 ≤ j := by
  by_contra hlt
  have hj2 : j ≤ 2 := by omega
  unfold NS.inLevel at hj
  have hup : (j + 1) * S.mult ≤ 3 * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hle : (j + 1) * S.mult - S.rho ≤ 3 * S.mult :=
    Nat.le_trans (Nat.sub_le _ _) hup
  omega

lemma level_ge_four_of_four_mul_le {S : NS} {ν j : ℕ}
    (hge : 4 * S.mult ≤ ν) (hj : S.inLevel j ν) : 4 ≤ j := by
  by_contra hlt
  have hj3 : j ≤ 3 := by omega
  unfold NS.inLevel at hj
  have hup : (j + 1) * S.mult ≤ 4 * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hle : (j + 1) * S.mult - S.rho ≤ 4 * S.mult :=
    Nat.le_trans (Nat.sub_le _ _) hup
  omega

lemma disjoint_Xlevel {S : NS} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (S.Xlevel i) (S.Xlevel j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  exact hij (inLevel_unique ((S.mem_Xlevel).1 hi).2 ((S.mem_Xlevel).1 hj).2)

lemma primitive_isApery_of_ne_mult {S : NS} {x : ℕ}
    (hprim : S.IsPrimitive x) (hne : x ≠ S.mult) : S.IsApery x := by
  refine ⟨hprim.1, Or.inr ?_⟩
  intro hsub
  have hxge : S.mult ≤ x := S.mult_le hprim.1 hprim.2.1
  have hxgt : S.mult < x := lt_of_le_of_ne hxge (Ne.symm hne)
  have hpos : 0 < x - S.mult := by omega
  exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
    (Nat.add_sub_cancel' hxge).symm

lemma Plevel_one_eq_firstLevelPrims (S : NS) :
    S.Plevel 1 = firstLevelPrims S := by
  ext x
  rw [S.mem_Plevel, firstLevelPrims, Finset.mem_insert]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    have hprim' : S.IsPrimitive x := (S.mem_primitives).1 hprim
    by_cases hxm : x = S.mult
    · exact Or.inl hxm
    · right
      exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 (primitive_isApery_of_ne_mult hprim' hxm), hlev⟩
  · intro hx
    rcases hx with rfl | hxX
    · refine ⟨S.mult_mem, ?_, (S.mem_primitives).2 (mult_isPrimitive S)⟩
      unfold NS.inLevel
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      constructor <;> omega
    · refine ⟨Xlevel_mem_S hxX, ((S.mem_Xlevel).1 hxX).2, ?_⟩
      refine (S.mem_primitives).2 ⟨Xlevel_mem_S hxX, Xlevel_pos (by norm_num) hxX, ?_⟩
      intro y z hy hz hypos hzpos hsum
      have hy' := S.mult_le hy hypos
      have hz' := S.mult_le hz hzpos
      have hup := Xlevel_lt_upper hxX
      have : 2 * S.mult ≤ x := by omega
      have hup' : x < 2 * S.mult := by
        have hr := S.rho_lt_mult
        omega
      omega

lemma Xlevel_one_card_eq_p_one_sub_one (S : NS) :
    (S.Xlevel 1).card = S.p 1 - 1 := by
  have h := Plevel_one_eq_firstLevelPrims S
  have hcard : (S.Plevel 1).card = (S.Xlevel 1).card + 1 := by
    rw [h, firstLevelPrims, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  have hp : S.p 1 = (S.Plevel 1).card := rfl
  omega


/-! ## 2. General-profile exact-length counts and `H₁` survivor formula -/

/-- `a = |X₂ ∩ 2A|`. -/
noncomputable def aCount (S : NS) (A : Finset ℕ) : ℕ :=
  (S.Xlevel 2 ∩ sumExact A 2).card

/-- `u = |X₃ ∩ 2A|`. -/
noncomputable def uCount (S : NS) (A : Finset ℕ) : ℕ :=
  (S.Xlevel 3 ∩ sumExact A 2).card

/-- `r = |X₃ ∩ (3A \ 2A)|`. -/
noncomputable def rCount (S : NS) (A : Finset ℕ) : ℕ :=
  (S.Xlevel 3 ∩ (sumExact A 3 \ sumExact A 2)).card

/-- `b₂ = |Y ∩ 2A|`, where `Y = X₄ ∩ D`. -/
noncomputable def b2Count (S : NS) (A : Finset ℕ) : ℕ :=
  (X4D S ∩ sumExact A 2).card

/-- `b₃ = |Y ∩ (3A \ 2A)|`. -/
noncomputable def b3Count (S : NS) (A : Finset ℕ) : ℕ :=
  (X4D S ∩ (sumExact A 3 \ sumExact A 2)).card

/-- `b₄ = |Y ∩ (4A \ 3A~)|`, where `3A~ = sumLe A 3`. -/
noncomputable def b4Count (S : NS) (A : Finset ℕ) : ℕ :=
  (X4D S ∩ (sumExact A 4 \ sumLe A 3)).card

/-- `v = |X₃ ∩ 3A|`. -/
noncomputable def vCount (S : NS) (A : Finset ℕ) : ℕ :=
  (S.Xlevel 3 ∩ sumExact A 3).card

/-- `w = |Y ∩ 3A|`. -/
noncomputable def wCount (S : NS) (A : Finset ℕ) : ℕ :=
  (X4D S ∩ sumExact A 3).card

/-- `z = |Y ∩ 4A|`. -/
noncomputable def zCount (S : NS) (A : Finset ℕ) : ℕ :=
  (X4D S ∩ sumExact A 4).card

lemma mem_ordinarySurvivors {S : NS} {A : Finset ℕ} {j ν : ℕ} :
    ν ∈ ordinarySurvivors S A j ↔ ν ∈ sumExact A j ∧ S.IsApery ν := by
  simp [ordinarySurvivors]

lemma ordinarySurvivors_one_eq_erase {S : NS} :
    ordinarySurvivors S S.Pleft 1 = S.Pleft.erase S.mult := by
  ext ν
  rw [mem_ordinarySurvivors, mem_sumExact_one, Finset.mem_erase]
  constructor
  · rintro ⟨hA, hAp⟩
    refine ⟨?_, hA⟩
    intro hνm
    subst hνm
    exact not_isApery_mult S hAp
  · rintro ⟨hne, hA⟩
    exact ⟨hA, primitive_isApery_of_ne_mult (Pleft_primitive hA) hne⟩

lemma H1Card_one_eq {S : NS} (hq : S.q = 4) :
    H1Card S S.Pleft 1 = S.Pleft.card - 1 := by
  rw [H1Card, ordinarySurvivors_one_eq_erase,
    Finset.card_erase_of_mem (mult_mem_Pleft hq)]

lemma ordinarySurvivors_two_eq {S : NS} (hq : S.q = 4) :
    ordinarySurvivors S S.Pleft 2 =
      ((S.Xlevel 2 ∩ sumExact S.Pleft 2) ∪ (S.Xlevel 3 ∩ sumExact S.Pleft 2)) ∪
        (X4D S ∩ sumExact S.Pleft 2) := by
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_ordinarySurvivors]
  simp only [Finset.mem_union, Finset.mem_inter, mem_X4D, S.mem_Xlevel]
  constructor
  · rintro ⟨hsum, hAp⟩
    have hge : 2 * S.mult ≤ ν := sumExact_ge hAge hsum
    have hlt := apery_lt_five_mul_sub_rho hq hAp
    obtain ⟨j, hlevel⟩ := exists_inLevel S ν
    have hjle : j ≤ 4 := level_le_four_of_apery hq hAp hlevel
    have hjge : 2 ≤ j := level_ge_two_of_two_mul_le hge hlevel
    have hnotprim : ν ∉ S.primitives := by
      intro hp
      exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 2) hsum
        ((S.mem_primitives).1 hp)
    unfold NS.inLevel at hlevel
    obtain ⟨hlow, hup⟩ := hlevel
    interval_cases j
    · left; left
      exact ⟨⟨(S.mem_apery).2 hAp, ⟨hlow, hup⟩⟩, hsum⟩
    · left; right
      exact ⟨⟨(S.mem_apery).2 hAp, ⟨hlow, hup⟩⟩, hsum⟩
    · right
      exact ⟨⟨⟨(S.mem_apery).2 hAp, ⟨hlow, hup⟩⟩, hnotprim⟩, hsum⟩
  · intro h
    rcases h with ((⟨⟨hAp, _⟩, hsum⟩ | ⟨⟨hAp, _⟩, hsum⟩) | ⟨⟨⟨hAp, _⟩, _⟩, hsum⟩)
    all_goals exact ⟨hsum, (S.mem_apery).1 hAp⟩

lemma ordinarySurvivors_three_eq {S : NS} (hq : S.q = 4) :
    ordinarySurvivors S S.Pleft 3 =
      (S.Xlevel 3 ∩ sumExact S.Pleft 3) ∪ (X4D S ∩ sumExact S.Pleft 3) := by
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_ordinarySurvivors]
  simp only [Finset.mem_union, Finset.mem_inter, mem_X4D, S.mem_Xlevel]
  constructor
  · rintro ⟨hsum, hAp⟩
    have hge : 3 * S.mult ≤ ν := sumExact_ge hAge hsum
    have hlt := apery_lt_five_mul_sub_rho hq hAp
    obtain ⟨j, hlevel⟩ := exists_inLevel S ν
    have hjle : j ≤ 4 := level_le_four_of_apery hq hAp hlevel
    have hjge : 3 ≤ j := level_ge_three_of_three_mul_le hge hlevel
    have hnotprim : ν ∉ S.primitives := by
      intro hp
      exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 3) hsum
        ((S.mem_primitives).1 hp)
    unfold NS.inLevel at hlevel
    obtain ⟨hlow, hup⟩ := hlevel
    interval_cases j
    · left
      exact ⟨⟨(S.mem_apery).2 hAp, ⟨hlow, hup⟩⟩, hsum⟩
    · right
      exact ⟨⟨⟨(S.mem_apery).2 hAp, ⟨hlow, hup⟩⟩, hnotprim⟩, hsum⟩
  · intro h
    rcases h with (⟨⟨hAp, _⟩, hsum⟩ | ⟨⟨⟨hAp, _⟩, _⟩, hsum⟩)
    all_goals exact ⟨hsum, (S.mem_apery).1 hAp⟩

lemma ordinarySurvivors_four_eq {S : NS} (hq : S.q = 4) :
    ordinarySurvivors S S.Pleft 4 = X4D S ∩ sumExact S.Pleft 4 := by
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_ordinarySurvivors]
  simp only [Finset.mem_inter, mem_X4D, S.mem_Xlevel]
  constructor
  · rintro ⟨hsum, hAp⟩
    have hge : 4 * S.mult ≤ ν := sumExact_ge hAge hsum
    have hlt := apery_lt_five_mul_sub_rho hq hAp
    obtain ⟨j, hlevel⟩ := exists_inLevel S ν
    have hjle : j ≤ 4 := level_le_four_of_apery hq hAp hlevel
    have hjge : 4 ≤ j := level_ge_four_of_four_mul_le hge hlevel
    have hj : j = 4 := by omega
    subst hj
    have hnotprim : ν ∉ S.primitives := by
      intro hp
      exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 4) hsum
        ((S.mem_primitives).1 hp)
    exact ⟨⟨⟨(S.mem_apery).2 hAp, hlevel⟩, hnotprim⟩, hsum⟩
  · rintro ⟨⟨⟨hAp, _⟩, _⟩, hsum⟩
    exact ⟨hsum, (S.mem_apery).1 hAp⟩

lemma H1Card_two_eq {S : NS} (hq : S.q = 4) :
    H1Card S S.Pleft 2 =
      aCount S S.Pleft + uCount S S.Pleft + b2Count S S.Pleft := by
  rw [H1Card, ordinarySurvivors_two_eq hq]
  have h23 : Disjoint (S.Xlevel 2 ∩ sumExact S.Pleft 2)
      (S.Xlevel 3 ∩ sumExact S.Pleft 2) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h2 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hx).1 |>.2
    have h3 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hy).1 |>.2
    have := inLevel_unique h2 h3
    omega
  have h4 : Disjoint
      ((S.Xlevel 2 ∩ sumExact S.Pleft 2) ∪ (S.Xlevel 3 ∩ sumExact S.Pleft 2))
      (X4D S ∩ sumExact S.Pleft 2) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h4x := (mem_X4D.mp (Finset.mem_inter.mp hy).1).1
    have h4lev := (S.mem_Xlevel).1 h4x |>.2
    rcases Finset.mem_union.mp hx with hx2 | hx3
    · have h2 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hx2).1 |>.2
      exact absurd (inLevel_unique h2 h4lev) (by norm_num)
    · have h3 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hx3).1 |>.2
      exact absurd (inLevel_unique h3 h4lev) (by norm_num)
  rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h23]
  simp [aCount, uCount, b2Count]

lemma H1Card_three_eq {S : NS} (hq : S.q = 4) :
    H1Card S S.Pleft 3 = vCount S S.Pleft + wCount S S.Pleft := by
  rw [H1Card, ordinarySurvivors_three_eq hq]
  have hdisj : Disjoint (S.Xlevel 3 ∩ sumExact S.Pleft 3)
      (X4D S ∩ sumExact S.Pleft 3) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h3 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hx).1 |>.2
    have h4x := (mem_X4D.mp (Finset.mem_inter.mp hy).1).1
    have h4 := (S.mem_Xlevel).1 h4x |>.2
    exact absurd (inLevel_unique h3 h4) (by norm_num)
  rw [Finset.card_union_of_disjoint hdisj]
  simp [vCount, wCount]

lemma H1Card_four_eq {S : NS} (hq : S.q = 4) :
    H1Card S S.Pleft 4 = zCount S S.Pleft := by
  rw [H1Card, ordinarySurvivors_four_eq hq]
  simp [zCount]

theorem H1Card_eq_H1Seq {S : NS} (hq : S.q = 4) (j : ℕ) :
    H1Card S S.Pleft j =
      H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) j := by
  by_cases hj : j < 5
  · interval_cases j
    · simp [H1Seq]
    · simp [H1Seq, H1Card_one_eq hq]
    · simp [H1Seq, H1Card_two_eq hq]
    · simp [H1Seq, H1Card_three_eq hq]
    · simp [H1Seq, H1Card_four_eq hq]
  · have hj5 : 5 ≤ j := by omega
    have h0 := H1Card_ge_five hq (A := S.Pleft) (fun a ha => Pleft_ge_mult ha) hj5
    have hseq : H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) j = 0 := by
      unfold H1Seq
      split <;> omega
    rw [h0, hseq]

/-! ## 3. The `H₁'` quotient (further high degree-two monomials) -/

lemma highTwoMultiple_two_of_mem_X4D {S : NS} (hq : S.q = 4) {ν : ℕ}
    (h : ν ∈ X4D S ∩ sumExact S.Pleft 2) :
    highTwoMultiple S S.Pleft 2 ν := by
  refine ⟨by norm_num, ν, (Finset.mem_inter.mp h).2, ?_, 0,
    mem_sumExact_zero.mpr rfl, by simp⟩
  have hlev := (S.mem_Xlevel).1 (mem_X4D.mp (Finset.mem_inter.mp h).1).1 |>.2
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  unfold NS.inLevel at hlev
  omega

lemma highTwoMultiple_two_mem_X4D {S : NS} (hq : S.q = 4) {ν : ℕ}
    (hAp : S.IsApery ν) (h : highTwoMultiple S S.Pleft 2 ν) :
    ν ∈ X4D S ∧ ν ∈ sumExact S.Pleft 2 := by
  rcases h with ⟨-, μ, hμ, hμc, γ, hγ, hsum⟩
  have hγ0 : γ = 0 := mem_sumExact_zero.mp hγ
  subst hγ0
  have hνeq : ν = μ := by omega
  subst hνeq
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  have hnotprim : ν ∉ S.primitives := by
    intro hp
    exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 2) hμ
      ((S.mem_primitives).1 hp)
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hup := apery_lt_five_mul_sub_rho hq hAp
  have hX : ν ∈ S.Xlevel 4 := by
    refine (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, ?_⟩
    unfold NS.inLevel
    omega
  exact ⟨(mem_X4D).2 ⟨hX, hnotprim⟩, hμ⟩

lemma highTwoMultiple_two_iff {S : NS} (hq : S.q = 4) {ν : ℕ}
    (hν : ν ∈ ordinarySurvivors S S.Pleft 2) :
    highTwoMultiple S S.Pleft 2 ν ↔ ν ∈ X4D S ∩ sumExact S.Pleft 2 := by
  constructor
  · intro h
    exact Finset.mem_inter.mpr (highTwoMultiple_two_mem_X4D hq ((mem_ordinarySurvivors).1 hν).2 h)
  · intro h
    exact highTwoMultiple_two_of_mem_X4D hq h

lemma H1'Card_one_eq {S : NS} (hq : S.q = 4) :
    H1'Card S S.Pleft 1 = S.Pleft.card - 1 := by
  classical
  have hf : ((ordinarySurvivors S S.Pleft 1).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 1 ν)) =
      ordinarySurvivors S S.Pleft 1 := by
    ext ν
    simp [highTwoMultiple]
  unfold H1'Card
  rw [hf]
  exact H1Card_one_eq hq

lemma H1'Card_two_eq {S : NS} (hq : S.q = 4) :
    H1'Card S S.Pleft 2 =
      aCount S S.Pleft + uCount S S.Pleft := by
  classical
  have hmem2 : ∀ ν, ν ∈ ordinarySurvivors S S.Pleft 2 ↔
      ν ∈ ((S.Xlevel 2 ∩ sumExact S.Pleft 2) ∪
        (S.Xlevel 3 ∩ sumExact S.Pleft 2)) ∪
        (X4D S ∩ sumExact S.Pleft 2) := by
    intro ν
    rw [ordinarySurvivors_two_eq hq]
  have hfilt : ((ordinarySurvivors S S.Pleft 2).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 2 ν)) =
      ((S.Xlevel 2 ∩ sumExact S.Pleft 2) ∪
        (S.Xlevel 3 ∩ sumExact S.Pleft 2)) := by
    ext ν
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hν, hnot⟩
      have hν' := (hmem2 ν).1 hν
      rcases Finset.mem_union.mp hν' with h123 | h4
      · rcases Finset.mem_union.mp h123 with h2 | h3
        · exact Finset.mem_union.mpr (Or.inl h2)
        · exact Finset.mem_union.mpr (Or.inr h3)
      · exact absurd ((highTwoMultiple_two_iff hq hν).2 h4) hnot
    · intro hν
      constructor
      · exact (hmem2 ν).2 (Finset.mem_union.mpr (Or.inl hν))
      · intro hht
        have hmem : ν ∈ ordinarySurvivors S S.Pleft 2 :=
          (hmem2 ν).2 (Finset.mem_union.mpr (Or.inl hν))
        have h4 := (highTwoMultiple_two_iff hq hmem).1 hht
        have hX4 := (mem_X4D.mp (Finset.mem_inter.mp h4).1).1
        have h4lev := (S.mem_Xlevel).1 hX4 |>.2
        rcases Finset.mem_union.mp hν with h2 | h3
        · have h2lev := (S.mem_Xlevel).1 (Finset.mem_inter.mp h2).1 |>.2
          exact absurd (inLevel_unique h2lev h4lev) (by norm_num)
        · have h3lev := (S.mem_Xlevel).1 (Finset.mem_inter.mp h3).1 |>.2
          exact absurd (inLevel_unique h3lev h4lev) (by norm_num)
  unfold H1'Card
  rw [hfilt]
  have hdisj : Disjoint (S.Xlevel 2 ∩ sumExact S.Pleft 2)
      (S.Xlevel 3 ∩ sumExact S.Pleft 2) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h2 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hx).1 |>.2
    have h3 := (S.mem_Xlevel).1 (Finset.mem_inter.mp hy).1 |>.2
    have := inLevel_unique h2 h3
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  simp [aCount, uCount]
lemma not_highTwoMultiple_of_apery {S : NS} (hq : S.q = 4) {j ν : ℕ}
    (hj : 3 ≤ j) (hAp : S.IsApery ν) :
    ¬ highTwoMultiple S S.Pleft j ν := by
  rintro ⟨hj2, μ, hμ, hμc, γ, hγ, hsum⟩
  have hγge : (j - 2) * S.mult ≤ γ :=
    sumExact_ge (fun a ha => Pleft_ge_mult ha) hγ
  have hj2' : 1 ≤ j - 2 := by omega
  have hγm : S.mult ≤ (j - 2) * S.mult := by
    calc S.mult = 1 * S.mult := (one_mul _).symm
      _ ≤ (j - 2) * S.mult := Nat.mul_le_mul_right S.mult hj2'
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hup := apery_lt_five_mul_sub_rho hq hAp
  omega

lemma H1'Card_three_eq {S : NS} (hq : S.q = 4) :
    H1'Card S S.Pleft 3 = vCount S S.Pleft + wCount S S.Pleft := by
  classical
  have hf : ((ordinarySurvivors S S.Pleft 3).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 3 ν)) =
      ordinarySurvivors S S.Pleft 3 := by
    ext ν
    rw [Finset.mem_filter]
    constructor
    · intro h; exact h.1
    · intro h
      exact ⟨h, not_highTwoMultiple_of_apery hq (by norm_num)
        ((mem_ordinarySurvivors).1 h).2⟩
  unfold H1'Card
  rw [hf]
  exact H1Card_three_eq hq

lemma H1'Card_four_eq {S : NS} (hq : S.q = 4) :
    H1'Card S S.Pleft 4 = zCount S S.Pleft := by
  classical
  have hf : ((ordinarySurvivors S S.Pleft 4).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 4 ν)) =
      ordinarySurvivors S S.Pleft 4 := by
    ext ν
    rw [Finset.mem_filter]
    constructor
    · intro h; exact h.1
    · intro h
      exact ⟨h, not_highTwoMultiple_of_apery hq (by norm_num)
        ((mem_ordinarySurvivors).1 h).2⟩
  unfold H1'Card
  rw [hf]
  exact H1Card_four_eq hq

theorem H1'Card_eq_H1'Seq {S : NS} (hq : S.q = 4) (j : ℕ) :
    H1'Card S S.Pleft j =
      H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j := by
  classical
  by_cases hj : j < 5
  · interval_cases j
    · simp [H1'Seq]
    · simp [H1'Seq, H1'Card_one_eq hq]
    · simp [H1'Seq, H1'Card_two_eq hq]
    · simp [H1'Seq, H1'Card_three_eq hq]
    · simp [H1'Seq, H1'Card_four_eq hq]
  · have hj5 : 5 ≤ j := by omega
    have h0 := H1'Card_ge_five hq (A := S.Pleft) (fun a ha => Pleft_ge_mult ha) hj5
    have hseq : H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j = 0 := by
      unfold H1'Seq
      split <;> omega
    rw [h0, hseq]

/-! ## 4. The cumulative quotient `H₂` for `A = Pleft` -/

lemma cumSurvivors_one_eq_Xlevel_one_general {S : NS} (hq : S.q = 4) :
    cumSurvivors S S.Pleft 1 = S.Xlevel 1 := by
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, hnotbad⟩
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr, hνr⟩
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl
    · rw [mem_sumExact_zero] at hνr
      subst hνr
      exact absurd (by
        left
        refine ⟨by norm_num, ?_⟩
        rw [mem_sumLe]
        exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩) hnotbad
    · rw [mem_sumExact_one] at hνr
      by_cases hxm : ν = S.mult
      · subst hxm
        exact absurd (by
          right; left
          exact ⟨le_rfl, by rw [Nat.sub_self]; exact S.zero_mem⟩) hnotbad
      · have hprim := Pleft_primitive hνr
        have hAp : S.IsApery ν := primitive_isApery_of_ne_mult hprim hxm
        obtain ⟨j, hlevel⟩ := exists_inLevel S ν
        have hc : S.conductor = 4 * S.mult - S.rho := by
          rw [S.conductor_eq_q_mul_sub_rho, hq]
        have hltc := Pleft_lt_conductor hνr
        have hjle : j ≤ 3 := by
          by_contra hgt
          have hj4 : 4 ≤ j := by omega
          have hlow : 4 * S.mult - S.rho ≤ j * S.mult - S.rho :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hj4) S.rho
          have hlevlow := hlevel.1
          omega
        have hjpos : 1 ≤ j := by
          by_contra hlt
          have hj0 : j = 0 := by omega
          subst hj0
          have hup := hlevel.2
          have hge := Pleft_ge_mult hνr
          unfold NS.inLevel at hup
          omega
        interval_cases j
        · exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlevel⟩
        · exfalso
          apply hnotbad
          right; right
          refine ⟨by norm_num, by rwa [mem_sumExact_one], ?_⟩
          have hlow := hlevel.1
          have heq : 1 * S.mult + (S.mult - S.rho) = 2 * S.mult - S.rho := by
            have := S.rho_lt_mult
            have := S.mult_pos
            omega
          omega
        · exfalso
          apply hnotbad
          right; right
          refine ⟨by norm_num, by rwa [mem_sumExact_one], ?_⟩
          have hlow := hlevel.1
          have heq : 1 * S.mult + (S.mult - S.rho) = 2 * S.mult - S.rho := by
            have := S.rho_lt_mult
            have := S.mult_pos
            omega
          omega
  · intro hν
    have hνA : ν ∈ S.Pleft := by
      have hprim : S.IsPrimitive ν := by
        refine ⟨Xlevel_mem_S hν, Xlevel_pos (by norm_num) hν, ?_⟩
        intro y z hy hz hypos hzpos hsum
        have hy' := S.mult_le hy hypos
        have hz' := S.mult_le hz hzpos
        have hup := Xlevel_lt_upper hν
        have h2m : 2 * S.mult ≤ ν := by omega
        have hup' : ν < 2 * S.mult := by
          have := S.rho_lt_mult
          omega
        omega
      have hc : ν < S.conductor := by
        have hc : S.conductor = 4 * S.mult - S.rho := by
          rw [S.conductor_eq_q_mul_sub_rho, hq]
        have hup := Xlevel_lt_upper hν
        omega
      exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, hc⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sumLe]
      exact ⟨1, le_rfl, by rw [mem_sumExact_one]; exact hνA⟩
    · rintro (⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, -, hcut⟩)
      · have h0 := mem_sumLe_zero.mp ha
        subst h0
        have := Xlevel_pos (by norm_num : 1 ≤ 1) hν
        omega
      · have hAp := Xlevel_isApery hν
        rcases hAp.2 with hlt | hnot
        · have hge := Xlevel_ge_mult (by norm_num : 1 ≤ 1) hν
          omega
        · exact hnot hsub
      · have hup := Xlevel_lt_upper hν
        have heq : 1 * S.mult + (S.mult - S.rho) = 2 * S.mult - S.rho := by
          have := S.rho_lt_mult
          have := S.mult_pos
          omega
        omega

lemma cumSurvivors_two_eq_general {S : NS} (hq : S.q = 4) :
    cumSurvivors S S.Pleft 2 = S.Xlevel 2 ∩ sumExact S.Pleft 2 := by
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, hnotbad⟩
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr, hνr⟩
    have hnota : ¬ (1 ≤ 2 ∧ ν ∈ sumLe S.Pleft (2 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hr2 : r = 2 := by
      by_contra hne
      have hrle1 : r ≤ 1 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle1, hνr⟩
    subst hr2
    have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 2 ∧ ν ∈ sumExact S.Pleft 2 ∧
        2 * S.mult + (S.mult - S.rho) ≤ ν) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    have hνS : ν ∈ S := sumExact_subset_of_subset hAS hνr
    have hAp : S.IsApery ν := by
      refine ⟨hνS, ?_⟩
      rcases lt_or_ge ν S.mult with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (fun hsub => hnotb ⟨hge, hsub⟩)
    have hcut : ν < 3 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hνr, ?_⟩
      have heq : 2 * S.mult + (S.mult - S.rho) = 3 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega
    have hge2m : 2 * S.mult ≤ ν := sumExact_ge hAge hνr
    have hlev : S.inLevel 2 ν := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      omega
    exact Finset.mem_inter.mpr ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlev⟩, hνr⟩
  · intro hν
    have hX := (Finset.mem_inter.mp hν).1
    have hsum := (Finset.mem_inter.mp hν).2
    have hAp := Xlevel_isApery hX
    have hlev := ((S.mem_Xlevel).1 hX).2
    refine ⟨?_, ?_⟩
    · rw [mem_sumLe]
      exact ⟨2, le_rfl, hsum⟩
    · intro hbad
      rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, -, hcut⟩
      · rw [mem_sumLe] at ha
        rcases ha with ⟨r, hr, hνr⟩
        have hr_cases : r = 0 ∨ r = 1 := by omega
        rcases hr_cases with rfl | rfl
        · rw [mem_sumExact_zero] at hνr
          have hge2m : 2 * S.mult ≤ ν := sumExact_ge hAge hsum
          have hm := S.mult_pos
          omega
        · rw [mem_sumExact_one] at hνr
          exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 2) hsum
            (Pleft_primitive hνr)
      · rcases hAp.2 with hlt | hnot
        · have hge := Xlevel_ge_mult (by norm_num : 1 ≤ 2) hX
          omega
        · exact hnot hsub
      · have hup := hlev.2
        have heq : 2 * S.mult + (S.mult - S.rho) = 3 * S.mult - S.rho := by
          have := S.rho_lt_mult
          have := S.mult_pos
          omega
        omega

lemma cumSurvivors_three_eq_general {S : NS} (hq : S.q = 4) :
    cumSurvivors S S.Pleft 3 =
      S.Xlevel 3 ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2) := by
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, hnotbad⟩
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr, hνr⟩
    have hnota : ¬ (1 ≤ 3 ∧ ν ∈ sumLe S.Pleft (3 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hr3 : r = 3 := by
      by_contra hne
      have hrle2 : r ≤ 2 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle2, hνr⟩
    subst hr3
    have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 3 ∧ ν ∈ sumExact S.Pleft 3 ∧
        3 * S.mult + (S.mult - S.rho) ≤ ν) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    have hνS : ν ∈ S := sumExact_subset_of_subset hAS hνr
    have hAp : S.IsApery ν := by
      refine ⟨hνS, ?_⟩
      rcases lt_or_ge ν S.mult with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (fun hsub => hnotb ⟨hge, hsub⟩)
    have hcut : ν < 4 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hνr, ?_⟩
      have heq : 3 * S.mult + (S.mult - S.rho) = 4 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega
    have hge3m : 3 * S.mult ≤ ν := sumExact_ge hAge hνr
    have hlev : S.inLevel 3 ν := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      omega
    have hnot2 : ν ∉ sumExact S.Pleft 2 := by
      intro h2
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨2, by norm_num, h2⟩
    exact Finset.mem_inter.mpr
      ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlev⟩,
        Finset.mem_sdiff.mpr ⟨hνr, hnot2⟩⟩
  · intro hν
    have hX := (Finset.mem_inter.mp hν).1
    have hsdiff := (Finset.mem_inter.mp hν).2
    have hsum3 := (Finset.mem_sdiff.mp hsdiff).1
    have hnot2 := (Finset.mem_sdiff.mp hsdiff).2
    have hAp := Xlevel_isApery hX
    have hlev := ((S.mem_Xlevel).1 hX).2
    refine ⟨?_, ?_⟩
    · rw [mem_sumLe]
      exact ⟨3, le_rfl, hsum3⟩
    · intro hbad
      rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, -, hcut⟩
      · rw [mem_sumLe] at ha
        rcases ha with ⟨r, hr, hνr⟩
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with rfl | rfl | rfl
        · rw [mem_sumExact_zero] at hνr
          have hge3m : 3 * S.mult ≤ ν := sumExact_ge hAge hsum3
          have hm := S.mult_pos
          omega
        · rw [mem_sumExact_one] at hνr
          exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 3) hsum3
            (Pleft_primitive hνr)
        · exact hnot2 hνr
      · rcases hAp.2 with hlt | hnot
        · have hge := Xlevel_ge_mult (by norm_num : 1 ≤ 3) hX
          omega
        · exact hnot hsub
      · have hup := hlev.2
        have heq : 3 * S.mult + (S.mult - S.rho) = 4 * S.mult - S.rho := by
          have := S.rho_lt_mult
          have := S.mult_pos
          omega
        omega

lemma cumSurvivors_four_eq_general {S : NS} (hq : S.q = 4) :
    cumSurvivors S S.Pleft 4 =
      X4D S ∩ (sumExact S.Pleft 4 \ sumLe S.Pleft 3) := by
  have hAS : ∀ a ∈ S.Pleft, a ∈ S := Pleft_subset_S S
  have hAge : ∀ a ∈ S.Pleft, S.mult ≤ a := fun a ha => Pleft_ge_mult ha
  have hApos : ∀ a ∈ S.Pleft, 0 < a := by
    intro a ha
    have h := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, hnotbad⟩
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr, hνr⟩
    have hnota : ¬ (1 ≤ 4 ∧ ν ∈ sumLe S.Pleft (4 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotle3 : ν ∉ sumLe S.Pleft 3 := by
      intro h
      exact hnota ⟨by norm_num, h⟩
    have hr4 : r = 4 := by
      by_contra hne
      have hrle3 : r ≤ 3 := by omega
      apply hnotle3
      rw [mem_sumLe]
      exact ⟨r, hrle3, hνr⟩
    subst hr4
    have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hνS : ν ∈ S := sumExact_subset_of_subset hAS hνr
    have hAp : S.IsApery ν := by
      refine ⟨hνS, ?_⟩
      rcases lt_or_ge ν S.mult with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (fun hsub => hnotb ⟨hge, hsub⟩)
    have hge4m : 4 * S.mult ≤ ν := sumExact_ge hAge hνr
    have hup := apery_lt_five_mul_sub_rho hq hAp
    have hc : S.conductor = 4 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hlev : S.inLevel 4 ν := by
      unfold NS.inLevel
      omega
    have hnotprim : ν ∉ S.primitives := by
      intro hp
      exact sumExact_not_primitive hApos hAS (by norm_num : 2 ≤ 4) hνr
        ((S.mem_primitives).1 hp)
    exact Finset.mem_inter.mpr
      ⟨(mem_X4D).2 ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlev⟩, hnotprim⟩,
        Finset.mem_sdiff.mpr ⟨hνr, hnotle3⟩⟩
  · intro hν
    have hX4D := (Finset.mem_inter.mp hν).1
    have hsdiff := (Finset.mem_inter.mp hν).2
    have hsum4 := (Finset.mem_sdiff.mp hsdiff).1
    have hnotle3 := (Finset.mem_sdiff.mp hsdiff).2
    have hX4 := (mem_X4D.mp hX4D).1
    have hAp := Xlevel_isApery hX4
    have hlev := ((S.mem_Xlevel).1 hX4).2
    refine ⟨?_, ?_⟩
    · rw [mem_sumLe]
      exact ⟨4, le_rfl, hsum4⟩
    · intro hbad
      rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, -, hcut⟩
      · exact hnotle3 ha
      · rcases hAp.2 with hlt | hnot
        · have hge := Xlevel_ge_mult (by norm_num : 1 ≤ 4) hX4
          omega
        · exact hnot hsub
      · have hup := hlev.2
        have heq : 4 * S.mult + (S.mult - S.rho) = 5 * S.mult - S.rho := by
          have := S.rho_lt_mult
          have := S.mult_pos
          omega
        omega

theorem H2Card_eq_H2Seq {S : NS} (hq : S.q = 4) (j : ℕ) :
    H2Card S S.Pleft j =
      H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) j := by
  by_cases hj : j < 5
  · interval_cases j
    · simp [H2Seq]
    · unfold H2Card
      rw [cumSurvivors_one_eq_Xlevel_one_general hq]
      simp [H2Seq, Xlevel_one_card_eq_p_one_sub_one]
    · unfold H2Card
      rw [cumSurvivors_two_eq_general hq]
      simp [H2Seq, aCount]
    · unfold H2Card
      rw [cumSurvivors_three_eq_general hq]
      simp [H2Seq, rCount]
    · unfold H2Card
      rw [cumSurvivors_four_eq_general hq]
      simp [H2Seq, b4Count]
  · have hj5 : 5 ≤ j := by omega
    have h0 := H2Card_ge_five hq (A := S.Pleft) (Pleft_subset_S S)
      (fun a ha => Pleft_ge_mult ha) hj5
    have hseq : H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) j = 0 := by
      unfold H2Seq
      split <;> omega
    rw [h0, hseq]

/-! ## 5. The general-profile standard graded quotient algebras `H₁`, `H₁'` -/

lemma exactSurvivors_apBad_eq_ordinary {S : NS} {A : Finset ℕ}
    (hAS : ∀ a ∈ A, a ∈ S) (j : ℕ) :
    exactSurvivors A (apBad S) j = ordinarySurvivors S A j := by
  ext ν
  rw [mem_exactSurvivors, mem_ordinarySurvivors]
  constructor
  · rintro ⟨hsum, hgood⟩
    have hνS := sumExact_subset_of_subset hAS hsum
    refine ⟨hsum, hνS, ?_⟩
    rcases lt_or_ge ν S.mult with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (fun hsub => hgood ⟨hge, hsub⟩)
  · rintro ⟨hsum, hAp⟩
    refine ⟨hsum, ?_⟩
    rintro ⟨hmle, hsub⟩
    rcases hAp.2 with hlt | hnot
    · omega
    · exact hnot hsub

/-- The `J_Ap` quotient attached to the general left-primitive set `A = Pleft`. -/
noncomputable abbrev GeneralJApAlgebra (K : Type*) [Field K] (S : NS) :=
  ExactMonomialQuotient K S.Pleft (apBad S)

/-- Canonical basis of the general `J_Ap` quotient. -/
noncomputable def generalJApBasis (K : Type*) [Field K] (S : NS) :
    Module.Basis (Σ j : ℕ, {ν : ℕ // ν ∈ exactSurvivors S.Pleft (apBad S) j}) K
      (GeneralJApAlgebra K S) :=
  exactQuotientBasis K S.Pleft (apBad S)
    (fun {_ _} hab => exactGood_factor (apBad_add (Pleft_subset_S S)) hab)

/-- The quotient is generated in degree one. -/
theorem generalJAp_generated_in_degree_one (K : Type*) [Field K] (S : NS) :
    Algebra.adjoin K (exactDegreeOneGenerators K S.Pleft (apBad S)) = ⊤ :=
  exactQuotient_generated_in_degree_one K S.Pleft (apBad S)

/-- Degreewise cardinality of the general `J_Ap` quotient basis `H₁`. -/
theorem generalJAp_survivor_card {S : NS} (hq : S.q = 4) (j : ℕ) :
    (exactSurvivors S.Pleft (apBad S) j).card =
      H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) j := by
  rw [exactSurvivors_apBad_eq_ordinary (Pleft_subset_S S) j]
  exact H1Card_eq_H1Seq hq j

/-- Badness predicate for the `H₁'` quotient: Apéry badness or a multiple of a
high degree-two monomial. -/
def highTwoBad (S : NS) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  apBad S j ν ∨ highTwoMultiple S A j ν

lemma highTwoMultiple_add {S : NS} {A : Finset ℕ} {p q : ℕ × ℕ}
    (hp : p.2 ∈ sumExact A p.1) (hq : q.2 ∈ sumExact A q.1)
    (hb : highTwoMultiple S A q.1 q.2) :
    highTwoMultiple S A (p + q).1 (p + q).2 := by
  rcases hb with ⟨hj, μ, hμ, hμc, γ, hγ, hsum⟩
  refine ⟨?_, μ, hμ, hμc, γ + p.2, ?_, ?_⟩
  · simp only [Prod.fst_add]
    omega
  · have hmem := sumExact_add_mem hγ hp
    have hdeg : (q.1 - 2) + p.1 = (p + q).1 - 2 := by
      simp only [Prod.fst_add]
      omega
    rwa [hdeg] at hmem
  · simp only [Prod.snd_add] at hsum ⊢
    omega

lemma highTwoBad_add {S : NS} {A : Finset ℕ} (hA : ∀ a ∈ A, a ∈ S)
    {p q : ℕ × ℕ} (hp : p.2 ∈ sumExact A p.1)
    (hq : q.2 ∈ sumExact A q.1) (hb : highTwoBad S A q.1 q.2) :
    highTwoBad S A (p + q).1 (p + q).2 := by
  rcases hb with h | h
  · exact Or.inl (apBad_add hA hp hq h)
  · exact Or.inr (highTwoMultiple_add hp hq h)

/-- The `H₁'` survivor finset: ordinary survivors excluding multiples of high
degree-two monomials. -/
noncomputable def highTwoSurvivors (S : NS) (A : Finset ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (ordinarySurvivors S A j).filter (fun ν => ¬ highTwoMultiple S A j ν)

lemma H1'Card_eq_highTwoSurvivors_card (S : NS) (A : Finset ℕ) (j : ℕ) :
    H1'Card S A j = (highTwoSurvivors S A j).card := by
  classical
  unfold H1'Card highTwoSurvivors
  rfl

lemma exactSurvivors_highTwoBad_eq {S : NS} {A : Finset ℕ}
    (hAS : ∀ a ∈ A, a ∈ S) (j : ℕ) :
    exactSurvivors A (highTwoBad S A) j = highTwoSurvivors S A j := by
  classical
  ext ν
  rw [mem_exactSurvivors, highTwoSurvivors]
  simp only [Finset.mem_filter]
  rw [mem_ordinarySurvivors]
  constructor
  · rintro ⟨hsum, hgood⟩
    have hnotap : ¬ apBad S j ν := fun h => hgood (Or.inl h)
    have hnothi : ¬ highTwoMultiple S A j ν := fun h => hgood (Or.inr h)
    refine ⟨⟨hsum, ?_⟩, hnothi⟩
    have hνS := sumExact_subset_of_subset hAS hsum
    refine ⟨hνS, ?_⟩
    rcases lt_or_ge ν S.mult with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (fun hsub => hnotap ⟨hge, hsub⟩)
  · rintro ⟨⟨hsum, hAp⟩, hnothi⟩
    refine ⟨hsum, ?_⟩
    rintro (h | h)
    · rcases h with ⟨hmle, hsub⟩
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    · exact hnothi h

/-- The `H₁'` quotient attached to `A = Pleft`. -/
noncomputable abbrev GeneralJApHiAlgebra (K : Type*) [Field K] (S : NS) :=
  ExactMonomialQuotient K S.Pleft (highTwoBad S S.Pleft)

/-- Canonical basis of the `H₁'` quotient. -/
noncomputable def generalJApHiBasis (K : Type*) [Field K] (S : NS) :
    Module.Basis (Σ j : ℕ, {ν : ℕ // ν ∈ exactSurvivors S.Pleft (highTwoBad S S.Pleft) j}) K
      (GeneralJApHiAlgebra K S) :=
  exactQuotientBasis K S.Pleft (highTwoBad S S.Pleft)
    (fun {_ _} hab => exactGood_factor (highTwoBad_add (Pleft_subset_S S)) hab)

/-- The `H₁'` quotient is generated in degree one. -/
theorem generalJApHi_generated_in_degree_one (K : Type*) [Field K] (S : NS) :
    Algebra.adjoin K (exactDegreeOneGenerators K S.Pleft (highTwoBad S S.Pleft)) = ⊤ :=
  exactQuotient_generated_in_degree_one K S.Pleft (highTwoBad S S.Pleft)

/-- Degreewise cardinality of the `H₁'` quotient basis. -/
theorem generalJApHi_survivor_card {S : NS} (hq : S.q = 4) (j : ℕ) :
    (exactSurvivors S.Pleft (highTwoBad S S.Pleft) j).card =
      H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j := by
  classical
  rw [exactSurvivors_highTwoBad_eq (Pleft_subset_S S) j, ← H1'Card_eq_highTwoSurvivors_card]
  exact H1'Card_eq_H1'Seq hq j

/-! ## 6. The general cumulative quotient `H₂` and its basis -/

/-- Good monomials of the cumulative quotient for a general `A ⊆ S`. -/
noncomputable def cumulativeGoodFor (S : NS) (A : Finset ℕ) : Set (monSubmonoid A) :=
  {p | ¬ cumBad S A p.1.1 p.1.2}

theorem cumulativeGoodFor_factor (S : NS) {A : Finset ℕ}
    (hAS : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    {a b : monSubmonoid A} (hab : a + b ∈ cumulativeGoodFor S A) :
    b ∈ cumulativeGoodFor S A := by
  intro hbad
  apply hab
  have hbIdeal : monIdeal A (IGen S A) b.1 :=
    (mem_cumulative_ideal_iff hAS hAge b.2).2 hbad
  have habIdeal : monIdeal A (IGen S A) (a + b).1 := by
    change monIdeal A (IGen S A) (a.1 + b.1)
    rw [add_comm]
    exact monIdeal_add hbIdeal a.2
  exact (mem_cumulative_ideal_iff hAS hAge (a + b).2).1 habIdeal

/-- Repackaging of cumulative survivors as a subtype of good monomials. -/
noncomputable def cumulativeGeneralEquiv (S : NS) (A : Finset ℕ) :
    (Σ j : ℕ, {ν : ℕ // ν ∈ cumSurvivors S A j}) ≃
      {p : monSubmonoid A // p ∈ cumulativeGoodFor S A} where
  toFun x :=
    let h := (mem_cumSurvivors).1 x.2.2
    ⟨⟨(x.1, x.2.1), h.1⟩, h.2⟩
  invFun p :=
    ⟨p.1.1.1, ⟨p.1.1.2, (mem_cumSurvivors).2 ⟨p.1.2, p.2⟩⟩⟩
  left_inv x := by
    cases x with | mk j ν =>
    cases ν with | mk ν hν =>
    rfl
  right_inv p := by
    cases p with | mk p hp =>
    cases p with | mk p hmon =>
    cases p
    rfl

/-- The general cumulative Apéry quotient algebra over `K`. -/
noncomputable abbrev CumulativeGeneralAlgebra (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) :=
  AddMonoidAlgebra K (monSubmonoid A) ⧸
    MonomialQuotient.badIdeal (K := K) (cumulativeGoodFor S A)

/-- Canonical basis of the general cumulative quotient, indexed by cumulative
survivors. -/
noncomputable def cumulativeGeneralBasis (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) (hAS : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    Module.Basis (Σ j : ℕ, {ν : ℕ // ν ∈ cumSurvivors S A j}) K
      (CumulativeGeneralAlgebra K S A) :=
  (MonomialQuotient.quotientBasis (cumulativeGoodFor S A)
    (fun {_ _} hab => cumulativeGoodFor_factor S hAS hAge hab)).reindex
      (cumulativeGeneralEquiv S A).symm

/-- Degree-one generators of the general cumulative quotient. -/
noncomputable def cumulativeDegreeOneGeneratorsFor (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) : Set (CumulativeGeneralAlgebra K S A) :=
  {x | ∃ p : monSubmonoid A, p.1.1 = 1 ∧
    x = Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))}

lemma cumulativeGeneral_zero_power_mem_adjoin (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) (j : ℕ) :
    Submodule.Quotient.mk (AddMonoidAlgebra.single
      (⟨(j, 0), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩ :
        monSubmonoid A) (1 : K)) ∈
      Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A) := by
  induction j with
  | zero =>
      have hs : AddMonoidAlgebra.single
          (⟨(0, 0), by
            change Mon A (0, 0)
            unfold Mon
            rw [mem_sumLe]
            exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩ :
            monSubmonoid A) (1 : K) =
          (1 : AddMonoidAlgebra K (monSubmonoid A)) := by
        change AddMonoidAlgebra.single (0 : monSubmonoid A) (1 : K) = 1
        exact AddMonoidAlgebra.one_def.symm
      rw [hs]
      exact (Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A)).one_mem
  | succ j ih =>
      let p : monSubmonoid A := ⟨(j, 0), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩
      let q : monSubmonoid A := ⟨(1, 0), by
        change Mon A (1, 0)
        unfold Mon
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩
      let cur : monSubmonoid A := ⟨(j + 1, 0), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩
      have hpq : p + q = cur := by
        apply Subtype.ext
        rfl
      change Submodule.Quotient.mk (AddMonoidAlgebra.single cur (1 : K)) ∈
        Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A)
      have hs : AddMonoidAlgebra.single cur (1 : K) =
          AddMonoidAlgebra.single p 1 * AddMonoidAlgebra.single q 1 := by
        rw [AddMonoidAlgebra.single_mul_single]
        simpa using congrArg (fun m : monSubmonoid A =>
          AddMonoidAlgebra.single m (1 : K)) hpq.symm
      rw [hs]
      change (Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))) *
        (Submodule.Quotient.mk (AddMonoidAlgebra.single q (1 : K))) ∈
          Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A)
      apply Subalgebra.mul_mem
      · exact ih
      · apply Algebra.subset_adjoin
        exact ⟨q, rfl, rfl⟩

lemma single_sumExact_cumulative_mem_adjoin (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) {r j ν : ℕ} (hr : r ≤ j)
    (hν : ν ∈ sumExact A r) :
    Submodule.Quotient.mk (AddMonoidAlgebra.single
      (⟨(j, ν), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨r, hr, hν⟩⟩ : monSubmonoid A) (1 : K)) ∈
      Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A) := by
  induction r generalizing j ν with
  | zero =>
      have hν0 : ν = 0 := mem_sumExact_zero.mp hν
      subst hν0
      exact cumulativeGeneral_zero_power_mem_adjoin K S A j
  | succ r ih =>
      rw [mem_sumExact_succ] at hν
      rcases hν with ⟨x, hx, a, ha, hsum⟩
      obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hpnew : ν ∈ sumExact A (r + 1) := by
        rw [mem_sumExact_succ]
        exact ⟨x, hx, a, ha, hsum⟩
      let cur : monSubmonoid A := ⟨(J + 1, ν), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨r + 1, by omega, hpnew⟩⟩
      let p : monSubmonoid A := ⟨(J, x), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨r, by omega, hx⟩⟩
      let q : monSubmonoid A := ⟨(1, a), by
        change Mon A (1, a)
        unfold Mon
        rw [mem_sumLe]
        exact ⟨1, le_rfl, mem_sumExact_one.mpr ha⟩⟩
      have hpq : p + q = cur := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact hsum
      change Submodule.Quotient.mk (AddMonoidAlgebra.single cur (1 : K)) ∈
        Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A)
      have hs : AddMonoidAlgebra.single cur (1 : K) =
          AddMonoidAlgebra.single p 1 * AddMonoidAlgebra.single q 1 := by
        rw [AddMonoidAlgebra.single_mul_single]
        simpa using congrArg (fun m : monSubmonoid A =>
          AddMonoidAlgebra.single m (1 : K)) hpq.symm
      rw [hs]
      change (Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))) *
        (Submodule.Quotient.mk (AddMonoidAlgebra.single q (1 : K))) ∈
          Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A)
      apply Subalgebra.mul_mem
      · exact ih (j := J) (ν := x) (by omega) hx
      · apply Algebra.subset_adjoin
        exact ⟨q, rfl, rfl⟩

lemma single_cumulative_mem_adjoin_general (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) (p : monSubmonoid A) :
    Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K)) ∈
      Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A) := by
  rcases p with ⟨⟨j, ν⟩, hp⟩
  change ν ∈ sumLe A j at hp
  rw [mem_sumLe] at hp
  rcases hp with ⟨r, hr, hν⟩
  exact single_sumExact_cumulative_mem_adjoin K S A hr hν

/-- The general cumulative quotient is generated in degree one. -/
theorem cumulativeGeneral_generated_in_degree_one (K : Type*) [Field K]
    (S : NS) (A : Finset ℕ) :
    Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S A) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
      induction f using AddMonoidAlgebra.induction_on with
      | of m =>
          rw [AddMonoidAlgebra.of_apply]
          exact single_cumulative_mem_adjoin_general K S A m
      | add f g hf hg =>
          rw [Submodule.Quotient.mk_add]
          exact Subalgebra.add_mem _ hf hg
      | smul c f hf =>
          rw [Submodule.Quotient.mk_smul]
          exact Subalgebra.smul_mem _ hf c

/-- Degreewise cardinality of the general cumulative quotient basis `H₂`. -/
theorem generalCumulative_survivor_card {S : NS} (hq : S.q = 4) (j : ℕ) :
    (cumSurvivors S S.Pleft j).card =
      H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) j := by
  change H2Card S S.Pleft j = _
  exact H2Card_eq_H2Seq hq j

/-! ## 7. The `p₁ = 1` quotient and its Hilbert function -/

lemma Xlevel_one_empty_of_p_one_eq_one {S : NS} (hp1 : S.p 1 = 1) :
    S.Xlevel 1 = ∅ := by
  have hcard := Xlevel_one_card_eq_p_one_sub_one S
  rw [hp1] at hcard
  exact Finset.card_eq_zero.mp (by simpa using hcard)

lemma cumSurvivors_one_empty_of_p_one_eq_one {S : NS} (hq : S.q = 4)
    (hp1 : S.p 1 = 1) :
    cumSurvivors S S.Pleft 1 = ∅ := by
  rw [cumSurvivors_one_eq_Xlevel_one_general hq, Xlevel_one_empty_of_p_one_eq_one hp1]

lemma cumSurvivors_empty_of_one_empty {S : NS} {A : Finset ℕ}
    (hAS : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (h1 : cumSurvivors S A 1 = ∅) {j : ℕ} (hj : 1 ≤ j) :
    cumSurvivors S A j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  rw [mem_cumSurvivors] at hν
  rcases hν with ⟨hle, hnotbad⟩
  have hnota : ¬ (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) := fun h => hnotbad (Or.inl h)
  have hνexact : ν ∈ sumExact A j := by
    rw [mem_sumLe] at hle
    rcases hle with ⟨r, hr, hνr⟩
    have hrj : r = j := by
      by_contra hne
      have hrle : r ≤ j - 1 := by omega
      apply hnota
      refine ⟨hj, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle, hνr⟩
    subst hrj
    exact hνr
  obtain ⟨y, hy, a, ha, hsum⟩ : ∃ y ∈ sumExact A (j - 1), ∃ a ∈ A, y + a = ν := by
    have hj' : j = (j - 1) + 1 := by omega
    rw [hj'] at hνexact
    exact (mem_sumExact_succ).1 hνexact
  have haSurv : a ∈ cumSurvivors S A 1 := by
    rw [mem_cumSurvivors]
    refine ⟨?_, ?_⟩
    · rw [mem_sumLe]
      exact ⟨1, le_rfl, (mem_sumExact_one).2 ha⟩
    · intro hbad
      rcases hbad with ⟨-, hzero⟩ | ⟨hmle, hsub⟩ | ⟨-, -, hcut⟩
      · have h0 : a = 0 := mem_sumLe_zero.mp hzero
        have h := hAge a ha
        have hm := S.mult_pos
        omega
      · apply hnotbad
        right; left
        refine ⟨?_, ?_⟩
        · have hyge := sumExact_ge hAge hy
          omega
        · have hyS := sumExact_subset_of_subset hAS hy
          have hνm : ν - S.mult = y + (a - S.mult) := by omega
          rw [hνm]
          exact S.add_mem hyS hsub
      · apply hnotbad
        right; right
        refine ⟨hj, hνexact, ?_⟩
        have hyge := sumExact_ge hAge hy
        have hcut' : S.mult + (S.mult - S.rho) ≤ a := by simpa using hcut
        have hmul : j * S.mult + (S.mult - S.rho) =
            (j - 1) * S.mult + (S.mult + (S.mult - S.rho)) := by
          have hj' : j = (j - 1) + 1 := by omega
          have h1 : j * S.mult = (j - 1) * S.mult + S.mult := by
            conv_lhs => rw [hj']
            rw [Nat.add_mul, one_mul]
          rw [h1]
          omega
        rw [hmul]
        exact le_trans (Nat.add_le_add hyge hcut') (le_of_eq hsum)
  rw [h1] at haSurv
  exact Finset.notMem_empty a haSurv

lemma Pleft_ge_two_mul_sub_rho_of_ne_mult {S : NS} (hq : S.q = 4)
    (hp1 : S.p 1 = 1) {a : ℕ} (ha : a ∈ S.Pleft) (hne : a ≠ S.mult) :
    2 * S.mult - S.rho ≤ a := by
  have hX1empty := Xlevel_one_empty_of_p_one_eq_one hp1
  obtain ⟨j, hlevel⟩ := exists_inLevel S a
  have hltc := Pleft_lt_conductor ha
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hge := Pleft_ge_mult ha
  have hjle : j ≤ 3 := by
    by_contra hgt
    have hj4 : 4 ≤ j := by omega
    have hlow : 4 * S.mult - S.rho ≤ j * S.mult - S.rho :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hj4) S.rho
    have := hlevel.1
    omega
  have hjge2 : 2 ≤ j := by
    by_contra hlt
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · have hup := hlevel.2
      unfold NS.inLevel at hup
      omega
    · have hAp := primitive_isApery_of_ne_mult (Pleft_primitive ha) hne
      have hmem : a ∈ S.Xlevel 1 := (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlevel⟩
      rw [hX1empty] at hmem
      exact absurd hmem (Finset.notMem_empty a)
  have htwo : 2 * S.mult - S.rho ≤ j * S.mult - S.rho :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hjge2) S.rho
  have := hlevel.1
  omega

lemma add_eq_apery_ne_mult {S : NS} {s a ν : ℕ} (hs : s ∈ S)
    (hAp : S.IsApery ν) (hsum : s + a = ν) : a ≠ S.mult := by
  intro h
  subst h
  have hνge : S.mult ≤ ν := by omega
  have hsub : ν - S.mult = s := by omega
  rcases hAp.2 with hlt | hnot
  · omega
  · exact hnot (by rw [hsub]; exact hs)

lemma vCount_eq_zero_of_p_one_eq_one {S : NS} (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    vCount S S.Pleft = 0 := by
  rw [vCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  rcases Finset.mem_inter.mp hν with ⟨hX3, hsum3⟩
  have hAp := Xlevel_isApery hX3
  have hAS := Pleft_subset_S S
  rw [show (3:ℕ) = 2 + 1 by norm_num, mem_sumExact_succ] at hsum3
  rcases hsum3 with ⟨y, hy, c, hc, hsum⟩
  have hy_mem : y ∈ sumExact S.Pleft 2 := hy
  rw [show (2:ℕ) = 1 + 1 by norm_num, mem_sumExact_succ] at hy
  rcases hy with ⟨z, hz, b, hb, hsumy⟩
  rw [mem_sumExact_one] at hz
  have hzne : z ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := b + c) (a := z) (ν := ν)
      (S.add_mem (hAS b hb) (hAS c hc)) hAp
    omega
  have hbne : b ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := z + c) (a := b) (ν := ν)
      (S.add_mem (hAS z hz) (hAS c hc)) hAp
    omega
  have hcne : c ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := y) (a := c) (ν := ν)
      (sumExact_subset_of_subset hAS hy_mem) hAp hsum
  have hzge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hz hzne
  have hbge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hb hbne
  have hcge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hc hcne
  have hsumge : 3 * (2 * S.mult - S.rho) ≤ ν := by omega
  have hup := ((S.mem_Xlevel).1 hX3).2.2
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma zCount_eq_zero_of_p_one_eq_one {S : NS} (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    zCount S S.Pleft = 0 := by
  rw [zCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  rcases Finset.mem_inter.mp hν with ⟨hX4D, hsum4⟩
  have hX4 := (mem_X4D.mp hX4D).1
  have hAp := Xlevel_isApery hX4
  have hAS := Pleft_subset_S S
  rw [show (4:ℕ) = 3 + 1 by norm_num, mem_sumExact_succ] at hsum4
  rcases hsum4 with ⟨y3, hy3, d, hd, hsumd⟩
  have hy3_mem : y3 ∈ sumExact S.Pleft 3 := hy3
  rw [show (3:ℕ) = 2 + 1 by norm_num, mem_sumExact_succ] at hy3
  rcases hy3 with ⟨y2, hy2, c, hc, hsumc⟩
  have hy2_mem : y2 ∈ sumExact S.Pleft 2 := hy2
  rw [show (2:ℕ) = 1 + 1 by norm_num, mem_sumExact_succ] at hy2
  rcases hy2 with ⟨z, hz, b, hb, hsumb⟩
  rw [mem_sumExact_one] at hz
  have hS_of : ∀ x ∈ S.Pleft, x ∈ S := hAS
  have hdne : d ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := y3) (a := d) (ν := ν)
      (sumExact_subset_of_subset hAS hy3_mem) hAp hsumd
  have hcne : c ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := y2 + d) (a := c) (ν := ν)
      (S.add_mem (sumExact_subset_of_subset hAS hy2_mem) (hAS d hd)) hAp
    omega
  have hbne : b ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := z + (c + d)) (a := b) (ν := ν)
      (S.add_mem (hAS z hz) (S.add_mem (hAS c hc) (hAS d hd))) hAp
    omega
  have hzne : z ≠ S.mult := by
    apply add_eq_apery_ne_mult (s := b + (c + d)) (a := z) (ν := ν)
      (S.add_mem (hAS b hb) (S.add_mem (hAS c hc) (hAS d hd))) hAp
    omega
  have hzge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hz hzne
  have hbge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hb hbne
  have hcge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hc hcne
  have hdge := Pleft_ge_two_mul_sub_rho_of_ne_mult hq hp1 hd hdne
  have hsumge : 4 * (2 * S.mult - S.rho) ≤ ν := by omega
  have hup := Xlevel_lt_upper hX4
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma aCount_eq_zero_of_p_one_eq_one {S : NS} (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    aCount S S.Pleft = 0 := by
  have hcum2 : cumSurvivors S S.Pleft 2 = ∅ :=
    cumSurvivors_empty_of_one_empty (Pleft_subset_S S) (fun a ha => Pleft_ge_mult ha)
      (cumSurvivors_one_empty_of_p_one_eq_one hq hp1) (by norm_num)
  rw [aCount, ← cumSurvivors_two_eq_general hq, hcum2]
  simp

theorem H1'Card_p1_eq_one {S : NS} (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    H1'Card S S.Pleft 0 = 1 ∧
    H1'Card S S.Pleft 1 = S.Pleft.card - 1 ∧
    H1'Card S S.Pleft 2 = uCount S S.Pleft ∧
    H1'Card S S.Pleft 3 = wCount S S.Pleft ∧
    H1'Card S S.Pleft 4 = 0 ∧
    (∀ j, 5 ≤ j → H1'Card S S.Pleft j = 0) := by
  have ha0 := aCount_eq_zero_of_p_one_eq_one hq hp1
  have hv0 := vCount_eq_zero_of_p_one_eq_one hq hp1
  have hz0 := zCount_eq_zero_of_p_one_eq_one hq hp1
  refine ⟨?_, H1'Card_one_eq hq, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [H1'Card_two_eq hq, ha0]; omega
  · rw [H1'Card_three_eq hq, hv0]; omega
  · rw [H1'Card_four_eq hq, hz0]
  · intro j hj
    exact H1'Card_ge_five hq (fun a ha => Pleft_ge_mult ha) hj

/-- Sequence form of the `p₁ = 1` quotient Hilbert function
`(1, n-1, u, w, 0, …)`. -/
theorem H1'Card_p1_eq_one_seq {S : NS} (hq : S.q = 4) (hp1 : S.p 1 = 1) (j : ℕ) :
    H1'Card S S.Pleft j =
      H1'Seq S.Pleft.card 0 (uCount S S.Pleft) 0 (wCount S S.Pleft) 0 j := by
  have h := H1'Card_p1_eq_one hq hp1
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hj : j < 5
  · interval_cases j
    · simp [H1'Seq, h0]
    · simp [H1'Seq, h1]
    · simp [H1'Seq, h2]
    · simp [H1'Seq, h3]
    · simp [H1'Seq, h4]
  · have hj5 : 5 ≤ j := by omega
    have hseq : H1'Seq S.Pleft.card 0 (uCount S S.Pleft) 0
        (wCount S S.Pleft) 0 j = 0 := by
      unfold H1'Seq
      split <;> omega
    rw [h5 j hj5, hseq]

/-- The `p₁ = 1` quotient (`H₁'` at `A = Pleft`) has survivor cardinality
`(1, n-1, u, w, 0, …)` in every degree. -/
theorem generalJApHi_p1_eq_one_survivor_card {S : NS} (hq : S.q = 4)
    (hp1 : S.p 1 = 1) (j : ℕ) :
    (exactSurvivors S.Pleft (highTwoBad S S.Pleft) j).card =
      H1'Seq S.Pleft.card 0 (uCount S S.Pleft) 0 (wCount S S.Pleft) 0 j := by
  rw [exactSurvivors_highTwoBad_eq (Pleft_subset_S S) j,
    ← H1'Card_eq_highTwoSurvivors_card]
  exact H1'Card_p1_eq_one_seq hq hp1 j

/-! ## 8. Survivor counts on the `NS` base: the exact-length identities (6.1) -/

lemma Plevel_eq_Xlevel_inter_primitives {S : NS} {j : ℕ} (hj : 2 ≤ j) :
    S.Plevel j = S.Xlevel j ∩ S.primitives := by
  ext x
  rw [S.mem_Plevel, Finset.mem_inter, S.mem_Xlevel, S.mem_primitives]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    refine ⟨⟨?_, hlev⟩, hprim⟩
    by_cases hxm : x = S.mult
    · subst hxm
      have hm1 : S.inLevel 1 S.mult := by
        unfold NS.inLevel
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        constructor <;> omega
      have := inLevel_unique hm1 hlev
      omega
    · exact (S.mem_apery).2 (primitive_isApery_of_ne_mult hprim hxm)
  · rintro ⟨⟨hAp, hlev⟩, hprim⟩
    exact ⟨(S.mem_apery).1 hAp |>.1, hlev, hprim⟩

lemma Xlevel_nonprim_mem_sumExact_Pleft {S : NS} (hq : S.q = 4)
    {j x : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (hx : x ∈ S.Xlevel j)
    (hnon : x ∉ S.primitives) :
    (j = 2 → x ∈ sumExact S.Pleft 2) ∧
    (j = 3 → x ∈ sumExact S.Pleft 2 ∨ x ∈ sumExact S.Pleft 3) ∧
    (j = 4 → x ∈ sumExact S.Pleft 2 ∨ x ∈ sumExact S.Pleft 3 ∨
      x ∈ sumExact S.Pleft 4) := by
  have hxS : x ∈ S := Xlevel_mem_S hx
  rcases exists_list_primitives S hxS with ⟨l, hprim, hsum⟩
  have hxpos : 0 < x := by
    have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
    exact Xlevel_pos hj1 hx
  have hlen_ge : 2 ≤ l.length := by
    by_contra hlt
    have hle1 : l.length ≤ 1 := by omega
    have hne : l ≠ [] := by
      intro hnil
      subst hnil
      simp at hsum
      omega
    have hlenpos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hlen1 : l.length = 1 := by omega
    rcases l with _ | ⟨a, t⟩
    · simp at hlen1
    · cases t with
      | nil =>
          have happrim : S.IsPrimitive a := hprim a (by simp)
          have hax : a = x := by simpa using hsum
          subst hax
          exact hnon ((S.mem_primitives).2 happrim)
      | cons b u => simp at hlen1
  have hmemA : ∀ p ∈ l, p ∈ S.Pleft := by
    intro p hp
    have herase_ne : l.erase p ≠ [] := by
      intro hnil
      have hlen0 : (l.erase p).length = 0 := by simp [hnil]
      have := length_erase_eq l p hp
      omega
    have hrestS : (l.erase p).sum ∈ S := by
      apply list_sum_mem_S
      intro q hq'
      exact (hprim q (List.mem_of_mem_erase hq')).1
    have hrest_pos : ∀ q ∈ l.erase p, 0 < q := by
      intro q hq'
      exact (hprim q (List.mem_of_mem_erase hq')).2.1
    have hrest_ge : S.mult ≤ (l.erase p).sum :=
      list_sum_ge_mult (hl := fun q hq' =>
        (hprim q (List.mem_of_mem_erase hq')).1) (hpos := hrest_pos) herase_ne
    have hpeq := sum_eq_add_sum_erase l p hp
    have hpc : p < S.conductor := by
      have hup := Xlevel_lt_upper hx
      have hc : S.conductor = 4 * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
      have hjle : j ≤ 4 := by rcases hj with rfl | rfl | rfl <;> norm_num
      have hup' : x < 5 * S.mult - S.rho := by
        have h : (j + 1) * S.mult - S.rho ≤ 5 * S.mult - S.rho :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by omega)) S.rho
        omega
      have hρ := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (hprim p hp), hpc⟩
  have hxmem : x ∈ sumExact S.Pleft l.length := by
    rw [← hsum]
    exact list_sum_mem_sumExact hmemA
  have hlen_le : l.length ≤ j := by
    have hge : l.length * S.mult ≤ x :=
      sumExact_ge (fun p hp => Pleft_ge_mult hp) hxmem
    have hup := Xlevel_lt_upper hx
    by_contra hgt
    have hstep : j + 1 ≤ l.length := by omega
    have hmul : (j + 1) * S.mult ≤ l.length * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    have hlt : x < (j + 1) * S.mult := lt_of_lt_of_le hup (Nat.sub_le _ _)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hj2
    subst hj2
    have heq : l.length = 2 := by omega
    rwa [heq] at hxmem
  · intro hj3
    subst hj3
    have hcases : l.length = 2 ∨ l.length = 3 := by omega
    rcases hcases with heq | heq
    · left; rwa [heq] at hxmem
    · right; rwa [heq] at hxmem
  · intro hj4
    subst hj4
    have hcases : l.length = 2 ∨ l.length = 3 ∨ l.length = 4 := by omega
    rcases hcases with heq | heq | heq
    · left; rwa [heq] at hxmem
    · right; left; rwa [heq] at hxmem
    · right; right; rwa [heq] at hxmem

lemma Xlevel_two_eq_union {S : NS} (hq : S.q = 4) :
    S.Xlevel 2 = S.Plevel 2 ∪ (S.Xlevel 2 ∩ sumExact S.Pleft 2) := by
  ext x
  rw [Finset.mem_union, Finset.mem_inter]
  constructor
  · intro hx
    by_cases hp : x ∈ S.primitives
    · left
      rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 2)]
      exact Finset.mem_inter.mpr ⟨hx, hp⟩
    · right
      exact ⟨hx, (Xlevel_nonprim_mem_sumExact_Pleft hq (by norm_num : (2:ℕ) = 2 ∨ 2 = 3 ∨ 2 = 4) hx hp).1 rfl⟩
  · rintro (h | ⟨hx, -⟩)
    · have h' := h
      rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 2)] at h'
      exact (Finset.mem_inter.mp h').1
    · exact hx

lemma Xlevel_three_eq_union {S : NS} (hq : S.q = 4) :
    S.Xlevel 3 = S.Plevel 3 ∪
      ((S.Xlevel 3 ∩ sumExact S.Pleft 2) ∪
        (S.Xlevel 3 ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2))) := by
  ext x
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter, Finset.mem_inter,
    Finset.mem_sdiff]
  constructor
  · intro hx
    by_cases hp : x ∈ S.primitives
    · left
      rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 3)]
      exact Finset.mem_inter.mpr ⟨hx, hp⟩
    · rcases (Xlevel_nonprim_mem_sumExact_Pleft hq
        (by norm_num : (3:ℕ) = 2 ∨ 3 = 3 ∨ 3 = 4) hx hp).2.1 rfl with h2 | h3
      · right; left; exact ⟨hx, h2⟩
      · by_cases hx2 : x ∈ sumExact S.Pleft 2
        · right; left; exact ⟨hx, hx2⟩
        · right; right; exact ⟨hx, h3, hx2⟩
  · rintro (h | ⟨hx, -⟩ | ⟨hx, -, -⟩)
    · exact (Finset.mem_inter.mp (by
        have h' := h
        rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 3)] at h'
        exact h')).1
    · exact hx
    · exact hx

lemma X4D_eq_union {S : NS} (hq : S.q = 4) :
    X4D S = (X4D S ∩ sumExact S.Pleft 2) ∪
      ((X4D S ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2)) ∪
       (X4D S ∩ (sumExact S.Pleft 4 \ sumLe S.Pleft 3))) := by
  ext x
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_inter, Finset.mem_inter,
    Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff]
  constructor
  · intro hx
    have hX4 : x ∈ S.Xlevel 4 := (mem_X4D.mp hx).1
    have hnon : x ∉ S.primitives := (mem_X4D.mp hx).2
    rcases (Xlevel_nonprim_mem_sumExact_Pleft hq
        (by norm_num : (4:ℕ) = 2 ∨ 4 = 3 ∨ 4 = 4) hX4 hnon).2.2 rfl with
      h2 | h3 | h4
    · left; exact ⟨hx, h2⟩
    · by_cases hx2 : x ∈ sumExact S.Pleft 2
      · left; exact ⟨hx, hx2⟩
      · right; left; exact ⟨hx, h3, hx2⟩
    · by_cases hx2 : x ∈ sumExact S.Pleft 2
      · left; exact ⟨hx, hx2⟩
      · by_cases hx3 : x ∈ sumExact S.Pleft 3
        · right; left; exact ⟨hx, hx3, hx2⟩
        · right; right
          refine ⟨hx, h4, ?_⟩
          intro hle
          rw [mem_sumLe] at hle
          rcases hle with ⟨r, hr, hxr⟩
          have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
          rcases hr_cases with rfl | rfl | rfl | rfl
          · rw [mem_sumExact_zero] at hxr
            have hge : 4 * S.mult ≤ x :=
              sumExact_ge (fun a ha => Pleft_ge_mult ha) h4
            have hm := S.mult_pos
            omega
          · rw [mem_sumExact_one] at hxr
            exact hnon ((S.mem_primitives).2 (Pleft_primitive hxr))
          · exact hx2 hxr
          · exact hx3 hxr
  · rintro (⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩)
    · exact hx
    · exact hx
    · exact hx

theorem alpha_two_eq_p_two_add_aCount {S : NS} (hq : S.q = 4) :
    S.alpha 2 = S.p 2 + aCount S S.Pleft := by
  have halpha : S.alpha 2 = (S.Xlevel 2).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  have hdisj : Disjoint (S.Plevel 2) (S.Xlevel 2 ∩ sumExact S.Pleft 2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hprim : x ∈ S.primitives := by
      have h' := hx1
      rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 2)] at h'
      exact (Finset.mem_inter.mp h').2
    have hsum : x ∈ sumExact S.Pleft 2 := (Finset.mem_inter.mp hx2).2
    exact sumExact_not_primitive (fun a ha => Pleft_pos ha) (Pleft_subset_S S)
      (by norm_num : 2 ≤ 2) hsum ((S.mem_primitives).1 hprim)
  rw [halpha, Xlevel_two_eq_union hq, Finset.card_union_of_disjoint hdisj]
  simp [aCount, NS.p]

theorem alpha_three_eq_p_three_add_uCount_add_rCount {S : NS} (hq : S.q = 4) :
    S.alpha 3 = S.p 3 + uCount S S.Pleft + rCount S S.Pleft := by
  have halpha : S.alpha 3 = (S.Xlevel 3).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  have hdisj1 : Disjoint (S.Plevel 3)
      ((S.Xlevel 3 ∩ sumExact S.Pleft 2) ∪
        (S.Xlevel 3 ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2))) := by
    rw [Finset.disjoint_union_right]
    constructor
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hprim : x ∈ S.primitives := by
        have h' := hx1
        rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 3)] at h'
        exact (Finset.mem_inter.mp h').2
      have hsum : x ∈ sumExact S.Pleft 2 := (Finset.mem_inter.mp hx2).2
      exact sumExact_not_primitive (fun a ha => Pleft_pos ha) (Pleft_subset_S S)
        (by norm_num : 2 ≤ 2) hsum ((S.mem_primitives).1 hprim)
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hprim : x ∈ S.primitives := by
        have h' := hx1
        rw [Plevel_eq_Xlevel_inter_primitives (by norm_num : 2 ≤ 3)] at h'
        exact (Finset.mem_inter.mp h').2
      have hsum : x ∈ sumExact S.Pleft 3 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).1
      exact sumExact_not_primitive (fun a ha => Pleft_pos ha) (Pleft_subset_S S)
        (by norm_num : 2 ≤ 3) hsum ((S.mem_primitives).1 hprim)
  have hdisj2 : Disjoint (S.Xlevel 3 ∩ sumExact S.Pleft 2)
      (S.Xlevel 3 ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
  rw [halpha, Xlevel_three_eq_union hq,
    Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2]
  simp [uCount, rCount, NS.p]
  omega

theorem alpha_four_eq_b2_add_b3_add_b4 {S : NS} (hq : S.q = 4) :
    S.alpha 4 = b2Count S S.Pleft + b3Count S S.Pleft + b4Count S S.Pleft := by
  have halpha : S.alpha 4 = (X4D S).card := by
    unfold NS.alpha
    rw [if_neg (by omega : ¬ (4 : ℕ) < S.q), if_pos (by omega : (4 : ℕ) = S.q)]
    congr 1
    unfold NS.XqMinusP X4D
    rw [hq]
  have hdisj1 : Disjoint (X4D S ∩ sumExact S.Pleft 2)
      ((X4D S ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2)) ∪
       (X4D S ∩ (sumExact S.Pleft 4 \ sumLe S.Pleft 3))) := by
    rw [Finset.disjoint_union_right]
    constructor
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      apply (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2
      rw [mem_sumLe]
      exact ⟨2, by norm_num, (Finset.mem_inter.mp hx1).2⟩
  have hdisj2 : Disjoint (X4D S ∩ (sumExact S.Pleft 3 \ sumExact S.Pleft 2))
      (X4D S ∩ (sumExact S.Pleft 4 \ sumLe S.Pleft 3)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2
    rw [mem_sumLe]
    exact ⟨3, by norm_num, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).1⟩
  rw [halpha, X4D_eq_union hq,
    Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2]
  simp [b2Count, b3Count, b4Count]
  omega

end GeneralQ4
end NumericalSemigroup
