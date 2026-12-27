import NumericalSemigroup.Paper10Core

/-!
# Paper 10, Theorem `thm:210`: primitive profile `(2,1,0)`

The proof follows the paper's candidate-sum argument.  Finsets of indices,
rather than finsets of sums, count candidates: this keeps the counting valid
when two normal forms happen to have the same numerical value.  Every
arithmetic exclusion is proved from the level intervals, not by a finite
parameter search.
-/

namespace NumericalSemigroup
namespace Paper10

open Section5

/-- The exact hypothesis of Paper 10, Theorem `thm:210`. -/
def Profile210 (S : NS) : Prop :=
  S.q = 4 ∧ S.p 1 = 2 ∧ S.p 2 = 1 ∧ S.p 3 = 0

/-- In profile `(2,1,0)`, the three left primitives have the form
`{m,a,b}`, with `a` in level one and `b` in level two. -/
lemma exists_generators_of_profile210 {S : NS} (h : Profile210 S) :
    ∃ a b : ℕ, S.Pleft = {S.mult, a, b} ∧
      a ≠ S.mult ∧ b ≠ S.mult ∧ a ≠ b ∧
      a ∈ S.Xlevel 1 ∧ b ∈ S.Xlevel 2 := by
  -- Unpack the four profile hypotheses.
  rcases h with ⟨hq, hp1, hp2, hp3⟩
  -- The first Apéry level has exactly one element.
  have hα1 : S.alpha 1 = 1 := by
    have ha := (Paper7.lem_alpha S (by omega : 2 ≤ S.q)).2.1
    rw [hp1] at ha
    norm_num at ha
    exact ha
  have hX1card : (S.Xlevel 1).card = 1 := by
    rwa [Paper9.alpha_below_four_eq_card hq (by norm_num)] at hα1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hX1card
  -- The second primitive level is a singleton.
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hp2
  have hbP : b ∈ S.Plevel 2 := by rw [hb]; simp
  have hbX : b ∈ S.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num) hbP
  have haX : a ∈ S.Xlevel 1 := by rw [ha]; simp
  -- Recover the first and third primitive levels.
  have hP1 : S.Plevel 1 = {S.mult, a} := by
    rw [GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one, ha]
  have hP3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
  -- The left primitives are the union of levels one, two and three.
  have hP : S.Pleft = {S.mult, a, b} := by
    rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq, hP1, hb, hP3]
    ext x
    simp only [Finset.union_empty, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  -- Distinct levels and Apéry minimality give the three distinctness facts.
  have ham : a ≠ S.mult := by
    intro h
    subst a
    exact Section5.mult_not_mem_Xlevel_one S haX
  have hm1 : S.inLevel 1 S.mult := (Depth5Gen.mult_inLevel_one (S := S))
  have hb2 : S.inLevel 2 b := (S.mem_Xlevel.mp hbX).2
  have hbm : b ≠ S.mult := by
    intro h
    subst b
    have : (2 : ℕ) = 1 := Section5.inLevel_unique hb2 hm1
    norm_num at this
  have hab : a ≠ b := by
    intro h
    subst b
    have : (1 : ℕ) = 2 := Section5.inLevel_unique (S.mem_Xlevel.mp haX).2 hb2
    norm_num at this
  exact ⟨a, b, hP, ham, hbm, hab, haX, hbX⟩

/-- The four normal forms which can contribute to level three:
`2a`, `a+b`, `2b`, and `3a`. -/
def normalForm3 (a b : ℕ) : Fin 4 → ℕ
  | 0 => a + a
  | 1 => a + b
  | 2 => b + b
  | 3 => a + a + a

/-- The seven normal forms which can contribute to level four:
`3a`, `a+b`, `2b`, `2a+b`, `a+2b`, `3b`, and `4a`. -/
def normalForm4 (a b : ℕ) : Fin 7 → ℕ
  | 0 => a + a + a
  | 1 => a + b
  | 2 => b + b
  | 3 => a + a + b
  | 4 => a + b + b
  | 5 => b + b + b
  | 6 => a + a + a + a

/-- Indices of the level-three candidates which actually lie in `I₃`. -/
noncomputable def candidate3 (S : NS) (a b : ℕ) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun i => S.inLevel 3 (normalForm3 a b i)

/-- Indices of the level-four candidates which actually lie in `I₄`. -/
noncomputable def candidate4 (S : NS) (a b : ℕ) : Finset (Fin 7) := by
  classical
  exact Finset.univ.filter fun i => S.inLevel 4 (normalForm4 a b i)

/-- Membership in `candidate3` is precisely the level-three condition. -/
lemma mem_candidate3 {S : NS} {a b : ℕ} {i : Fin 4} :
    i ∈ candidate3 S a b ↔ S.inLevel 3 (normalForm3 a b i) := by
  simp [candidate3]

/-- Membership in `candidate4` is precisely the level-four condition. -/
lemma mem_candidate4 {S : NS} {a b : ℕ} {i : Fin 7} :
    i ∈ candidate4 S a b ↔ S.inLevel 4 (normalForm4 a b i) := by
  simp [candidate4]

/-- Every level-three Apéry element is named by a candidate index.
Here `p₃ = 0` excludes an additional primitive summand. -/
lemma Xlevel3_subset_candidate3 {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hP3 : S.Plevel 3 = ∅)
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    S.Xlevel 3 ⊆ (candidate3 S a b).image (normalForm3 a b) := by
  -- Start with the primitive-multiset normal forms.
  intro x hx
  have hx3 := (S.mem_Xlevel.mp hx).2
  by_cases hp : x ∈ S.primitives
  · have hxP : x ∈ S.Plevel 3 :=
      (S.mem_Plevel).mpr ⟨Paper9.Xlevel_subset_S hx, hx3, hp⟩
    rw [hP3] at hxP
    exact (Finset.notMem_empty x hxP).elim
  · have hnform := (Paper9.nonprimitive_normal_forms hq hP
      (Or.inr (Or.inl rfl)) hx hp).2.1 rfl
    -- The level intervals rule out all but the four displayed forms.
    have ha1 := (S.mem_Xlevel.mp ha).2
    have hb2 := (S.mem_Xlevel.mp hb).2
    have hagt : S.mult < a := by
      have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
      have hne : a ≠ S.mult := by
        intro h
        subst a
        exact Section5.mult_not_mem_Xlevel_one S ha
      omega
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    unfold NS.inLevel at hx3 ha1 hb2
    have hi : ∃ i, normalForm3 a b i = x := by
      rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB)
      · exact ⟨0, by simpa [normalForm3] using hAA.symm⟩
      · exact ⟨1, by simpa [normalForm3] using hAB.symm⟩
      · exact ⟨2, by simpa [normalForm3] using hBB.symm⟩
      · exact ⟨3, by simpa [normalForm3] using hAAA.symm⟩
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

/-- Every decomposable top-level Apéry element is named by one of the seven
candidate indices. -/
lemma XqMinusP_subset_candidate4 {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    S.XqMinusP ⊆ (candidate4 S a b).image (normalForm4 a b) := by
  -- Start with the primitive-multiset normal forms in the top level.
  intro x hx0
  obtain ⟨hx, hp⟩ := Paper9.mem_top_level_of_mem_XqMinusP hq hx0
  have hx4 := (S.mem_Xlevel.mp hx).2
  have hnform := (Paper9.nonprimitive_normal_forms hq hP
    (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
  -- The level intervals rule out the other five normal forms.
  have ha1 := (S.mem_Xlevel.mp ha).2
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hagt : S.mult < a := by
    have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
    have hne : a ≠ S.mult := by
      intro h
      subst a
      exact Section5.mult_not_mem_Xlevel_one S ha
    omega
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hx4 ha1 hb2
  have hi : ∃ i, normalForm4 a b i = x := by
    rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
      (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
    · rw [hAA] at hx4
      exfalso
      omega
    · exact ⟨1, by simpa [normalForm4] using hAB.symm⟩
    · exact ⟨2, by simpa [normalForm4] using hBB.symm⟩
    · exact ⟨0, by simpa [normalForm4] using hAAA.symm⟩
    · exact ⟨3, by simpa [normalForm4] using hAAB.symm⟩
    · exact ⟨4, by simpa [normalForm4] using hABB.symm⟩
    · exact ⟨5, by simpa [normalForm4] using hBBB.symm⟩
    · exact ⟨6, by simpa [normalForm4] using hAAAA.symm⟩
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

/-- The paper's `c₃ ≤ 3`: conditions `A₂` and `A₃` are incompatible. -/
lemma candidate3_card_le_three {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    (candidate3 S a b).card ≤ 3 := by
  -- Split on the `2a` condition `A₂`.
  by_cases hA2 : S.inLevel 3 (a + a)
  · have hsub : candidate3 S a b ⊆ {0, 1, 2} := by
      intro i hi
      have hlev := mem_candidate3.mp hi
      have ha1 := (S.mem_Xlevel.mp ha).2
      have hb2 := (S.mem_Xlevel.mp hb).2
      have hagt : S.mult < a := by
        have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
        have hne : a ≠ S.mult := by
          intro h
          subst a
          exact Section5.mult_not_mem_Xlevel_one S ha
        omega
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      unfold NS.inLevel at hA2 ha1 hb2
      fin_cases i
      · simp
      · simp
      · simp
      · exfalso
        simp only [normalForm3] at hlev
        unfold NS.inLevel at hlev
        omega
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : candidate3 S a b ⊆ {1, 2, 3} := by
      intro i hi
      have hlev := mem_candidate3.mp hi
      fin_cases i
      · exact (hA2 (by simpa [normalForm3] using hlev)).elim
      · simp
      · simp
      · simp
    exact (Finset.card_le_card hsub).trans (by decide)

/-- Condition `P` excludes condition `S`: the sums `a+b` and `2a+b`
cannot both lie in level four. -/
lemma not_level4_aab_of_ab {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hP : S.inLevel 4 (a + b)) :
    ¬ S.inLevel 4 (a + a + b) := by
  -- Compare the lower endpoint for `a+b` with the upper endpoint for `2a+b`.
  intro hS
  have ha1 := (S.mem_Xlevel.mp ha).2
  have hagt : S.mult < a := by
    have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
    have hne : a ≠ S.mult := by
      intro h
      subst a
      exact Section5.mult_not_mem_Xlevel_one S ha
    omega
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hP hS ha1
  omega

/-- Conditions `P` and `T` are incompatible: `a+b` and `a+2b`
cannot both lie in level four. -/
lemma not_level4_abb_of_ab {S : NS} {a b : ℕ}
    (hb : b ∈ S.Xlevel 2) (hP : S.inLevel 4 (a + b)) :
    ¬ S.inLevel 4 (a + b + b) := by
  -- Subtracting the two interval inequalities would force `b < m`.
  intro hT
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hP hT hb2
  omega

/-- Condition `Q` excludes condition `T`: `2b` and `a+2b`
cannot both lie in level four. -/
lemma not_level4_abb_of_bb {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hQ : S.inLevel 4 (b + b)) :
    ¬ S.inLevel 4 (a + b + b) := by
  -- The extra summand `a` pushes `a+2b` above the level-four window.
  intro hT
  have ha1 := (S.mem_Xlevel.mp ha).2
  have hagt : S.mult < a := by
    have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
    have hne : a ≠ S.mult := by
      intro h
      subst a
      exact Section5.mult_not_mem_Xlevel_one S ha
    omega
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hQ hT ha1
  omega

/-- Condition `Q` excludes condition `U`: `2b` and `3b`
cannot both lie in level four. -/
lemma not_level4_bbb_of_bb {S : NS} {a b : ℕ}
    (hQ : S.inLevel 4 (b + b)) :
    ¬ S.inLevel 4 (b + b + b) := by
  -- Eliminating `b` between the inequalities would give `2m < ρ`.
  intro hU
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hQ hU
  omega

/-- Conditions `R` and `V` are incompatible: `3a` and `4a`
cannot both lie in level four. -/
lemma not_level4_aaaa_of_aaa {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hR : S.inLevel 4 (a + a + a)) :
    ¬ S.inLevel 4 (a + a + a + a) := by
  -- The additional `a > m` pushes `4a` beyond the upper endpoint.
  intro hV
  have ha1 := (S.mem_Xlevel.mp ha).2
  have hagt : S.mult < a := by
    have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
    have hne : a ≠ S.mult := by
      intro h
      subst a
      exact Section5.mult_not_mem_Xlevel_one S ha
    omega
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hR hV ha1
  omega

/-- If condition `P` holds, there are at most three level-four candidates. -/
lemma candidate4_card_le_three_of_ab {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2)
    (hP : S.inLevel 4 (a + b)) :
    (candidate4 S a b).card ≤ 3 := by
  -- `P` excludes both `S` and `T`.
  have h3 := not_level4_aab_of_ab ha hP
  have h4 := not_level4_abb_of_ab hb hP
  by_cases hQ : S.inLevel 4 (b + b)
  · have h5 := not_level4_bbb_of_bb (a := a) hQ
    by_cases hR : S.inLevel 4 (a + a + a)
    · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
      have hsub : candidate4 S a b ⊆ {0, 1, 2} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · simp
        · simp
        · simp
        · exact (h3 (by simpa [normalForm4] using hlev)).elim
        · exact (h4 (by simpa [normalForm4] using hlev)).elim
        · exact (h5 (by simpa [normalForm4] using hlev)).elim
        · exact (h6 (by simpa [normalForm4] using hlev)).elim
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : candidate4 S a b ⊆ {1, 2, 6} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · exact (hR (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
        · exact (h3 (by simpa [normalForm4] using hlev)).elim
        · exact (h4 (by simpa [normalForm4] using hlev)).elim
        · exact (h5 (by simpa [normalForm4] using hlev)).elim
        · simp
      exact (Finset.card_le_card hsub).trans (by decide)
  · by_cases hR : S.inLevel 4 (a + a + a)
    · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
      have hsub : candidate4 S a b ⊆ {0, 1, 5} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · simp
        · simp
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · exact (h3 (by simpa [normalForm4] using hlev)).elim
        · exact (h4 (by simpa [normalForm4] using hlev)).elim
        · simp
        · exact (h6 (by simpa [normalForm4] using hlev)).elim
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : candidate4 S a b ⊆ {1, 5, 6} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · exact (hR (by simpa [normalForm4] using hlev)).elim
        · simp
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · exact (h3 (by simpa [normalForm4] using hlev)).elim
        · exact (h4 (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
      exact (Finset.card_le_card hsub).trans (by decide)

/-- If `P` fails but condition `Q` holds, there are again at most three
level-four candidates. -/
lemma candidate4_card_le_three_of_bb {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2)
    (hP : ¬ S.inLevel 4 (a + b)) (hQ : S.inLevel 4 (b + b)) :
    (candidate4 S a b).card ≤ 3 := by
  -- `Q` excludes both `T` and `U`.
  have h4 := not_level4_abb_of_bb ha hQ
  have h5 := not_level4_bbb_of_bb (a := a) hQ
  by_cases hR : S.inLevel 4 (a + a + a)
  · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
    have hsub : candidate4 S a b ⊆ {0, 2, 3} := by
      intro i hi
      have hlev := mem_candidate4.mp hi
      fin_cases i
      · simp
      · exact (hP (by simpa [normalForm4] using hlev)).elim
      · simp
      · simp
      · exact (h4 (by simpa [normalForm4] using hlev)).elim
      · exact (h5 (by simpa [normalForm4] using hlev)).elim
      · exact (h6 (by simpa [normalForm4] using hlev)).elim
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : candidate4 S a b ⊆ {2, 3, 6} := by
      intro i hi
      have hlev := mem_candidate4.mp hi
      fin_cases i
      · exact (hR (by simpa [normalForm4] using hlev)).elim
      · exact (hP (by simpa [normalForm4] using hlev)).elim
      · simp
      · simp
      · exact (h4 (by simpa [normalForm4] using hlev)).elim
      · exact (h5 (by simpa [normalForm4] using hlev)).elim
      · simp
    exact (Finset.card_le_card hsub).trans (by decide)

/-- The paper's `c₄ ≤ 4`: at most one of `{P,S}`, at most two of
`{Q,T,U}`, and at most one of `{R,V}` can occur; `P` also excludes `T`. -/
lemma candidate4_card_le_four {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    (candidate4 S a b).card ≤ 4 := by
  -- The cases with `P` or `Q` have at most three candidates.
  by_cases hP : S.inLevel 4 (a + b)
  · exact (candidate4_card_le_three_of_ab ha hb hP).trans (by norm_num)
  by_cases hQ : S.inLevel 4 (b + b)
  · exact (candidate4_card_le_three_of_bb ha hb hP hQ).trans (by norm_num)
  -- Otherwise the candidates are `S,T,U` together with one of `R,V`.
  by_cases hR : S.inLevel 4 (a + a + a)
  · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
    have hsub : candidate4 S a b ⊆ {0, 3, 4, 5} := by
      intro i hi
      have hlev := mem_candidate4.mp hi
      fin_cases i
      · simp
      · exact (hP (by simpa [normalForm4] using hlev)).elim
      · exact (hQ (by simpa [normalForm4] using hlev)).elim
      · simp
      · simp
      · simp
      · exact (h6 (by simpa [normalForm4] using hlev)).elim
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : candidate4 S a b ⊆ {3, 4, 5, 6} := by
      intro i hi
      have hlev := mem_candidate4.mp hi
      fin_cases i
      · exact (hR (by simpa [normalForm4] using hlev)).elim
      · exact (hP (by simpa [normalForm4] using hlev)).elim
      · exact (hQ (by simpa [normalForm4] using hlev)).elim
      · simp
      · simp
      · simp
      · simp
    exact (Finset.card_le_card hsub).trans (by decide)

/-- Four level-four candidates force `S`, `T`, and `U` (indices `3,4,5`).
In particular condition `U` holds, which is the input to the exceptional
parameter calculation in the paper. -/
lemma candidate4_mem_STU_of_card_eq_four {S : NS} {a b : ℕ}
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2)
    (hcard : (candidate4 S a b).card = 4) :
    (3 : Fin 7) ∈ candidate4 S a b ∧
      (4 : Fin 7) ∈ candidate4 S a b ∧
      (5 : Fin 7) ∈ candidate4 S a b := by
  -- Equality rules out `P` and `Q`, since either would give at most three.
  have hP : ¬ S.inLevel 4 (a + b) := by
    intro h
    have hle := candidate4_card_le_three_of_ab ha hb h
    omega
  have hQ : ¬ S.inLevel 4 (b + b) := by
    intro h
    have hle := candidate4_card_le_three_of_bb ha hb hP h
    omega
  -- If any of `S,T,U` is absent, splitting on `R` leaves at most three.
  have hS : (3 : Fin 7) ∈ candidate4 S a b := by
    by_contra hn
    have h3 : ¬ S.inLevel 4 (a + a + b) := by
      intro h
      apply hn
      exact mem_candidate4.mpr (by simpa [normalForm4] using h)
    by_cases hR : S.inLevel 4 (a + a + a)
    · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
      have hsub : candidate4 S a b ⊆ {0, 4, 5} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · simp
        · exact (hP (by simpa [normalForm4] using hlev)).elim
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · exact (h3 (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
        · exact (h6 (by simpa [normalForm4] using hlev)).elim
      have hle := (Finset.card_le_card hsub).trans (by decide :
        ({0, 4, 5} : Finset (Fin 7)).card ≤ 3)
      omega
    · have hsub : candidate4 S a b ⊆ {4, 5, 6} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · exact (hR (by simpa [normalForm4] using hlev)).elim
        · exact (hP (by simpa [normalForm4] using hlev)).elim
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · exact (h3 (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
        · simp
      have hle := (Finset.card_le_card hsub).trans (by decide :
        ({4, 5, 6} : Finset (Fin 7)).card ≤ 3)
      omega
  have hT : (4 : Fin 7) ∈ candidate4 S a b := by
    by_contra hn
    have h4 : ¬ S.inLevel 4 (a + b + b) := by
      intro h
      apply hn
      exact mem_candidate4.mpr (by simpa [normalForm4] using h)
    by_cases hR : S.inLevel 4 (a + a + a)
    · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
      have hsub : candidate4 S a b ⊆ {0, 3, 5} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · simp
        · exact (hP (by simpa [normalForm4] using hlev)).elim
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · simp
        · exact (h4 (by simpa [normalForm4] using hlev)).elim
        · simp
        · exact (h6 (by simpa [normalForm4] using hlev)).elim
      have hle := (Finset.card_le_card hsub).trans (by decide :
        ({0, 3, 5} : Finset (Fin 7)).card ≤ 3)
      omega
    · have hsub : candidate4 S a b ⊆ {3, 5, 6} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · exact (hR (by simpa [normalForm4] using hlev)).elim
        · exact (hP (by simpa [normalForm4] using hlev)).elim
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · simp
        · exact (h4 (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
      have hle := (Finset.card_le_card hsub).trans (by decide :
        ({3, 5, 6} : Finset (Fin 7)).card ≤ 3)
      omega
  have hU : (5 : Fin 7) ∈ candidate4 S a b := by
    by_contra hn
    have h5 : ¬ S.inLevel 4 (b + b + b) := by
      intro h
      apply hn
      exact mem_candidate4.mpr (by simpa [normalForm4] using h)
    by_cases hR : S.inLevel 4 (a + a + a)
    · have h6 := not_level4_aaaa_of_aaa (b := b) ha hR
      have hsub : candidate4 S a b ⊆ {0, 3, 4} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · simp
        · exact (hP (by simpa [normalForm4] using hlev)).elim
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
        · exact (h5 (by simpa [normalForm4] using hlev)).elim
        · exact (h6 (by simpa [normalForm4] using hlev)).elim
      have hle := (Finset.card_le_card hsub).trans (by decide :
        ({0, 3, 4} : Finset (Fin 7)).card ≤ 3)
      omega
    · have hsub : candidate4 S a b ⊆ {3, 4, 6} := by
        intro i hi
        have hlev := mem_candidate4.mp hi
        fin_cases i
        · exact (hR (by simpa [normalForm4] using hlev)).elim
        · exact (hP (by simpa [normalForm4] using hlev)).elim
        · exact (hQ (by simpa [normalForm4] using hlev)).elim
        · simp
        · simp
        · exact (h5 (by simpa [normalForm4] using hlev)).elim
        · simp
      have hle := (Finset.card_le_card hsub).trans (by decide :
        ({3, 4, 6} : Finset (Fin 7)).card ≤ 3)
      omega
  exact ⟨hS, hT, hU⟩

/-- The displayed generators compute the primitive profile `(2,1,0)`. -/
lemma primitive_levels_210 {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    S.Plevel 1 = {S.mult, a} ∧ S.Plevel 2 = {b} ∧ S.Plevel 3 = ∅ := by
  -- Both generators are left primitives.
  have haP : a ∈ S.Pleft := by rw [hP]; simp
  have hbP : b ∈ S.Pleft := by rw [hP]; simp
  have hm1 : S.inLevel 1 S.mult := Depth5Gen.mult_inLevel_one
  have ha1 : S.inLevel 1 a := (S.mem_Xlevel.mp ha).2
  have hb2 : S.inLevel 2 b := (S.mem_Xlevel.mp hb).2
  -- Level uniqueness leaves exactly the displayed primitive in each level.
  have hP1 : S.Plevel 1 = {S.mult, a} := by
    ext x
    rw [Paper9.mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hb1 := Paper9.not_inLevel_of_inLevel_ne hb2 (by omega : 2 ≠ 1)
    simp only [hm1, ha1, hb1, and_true, and_false, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have hP2 : S.Plevel 2 = {b} := by
    ext x
    rw [Paper9.mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm2 := Paper9.not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 2)
    have ha2 := Paper9.not_inLevel_of_inLevel_ne ha1 (by omega : 1 ≠ 2)
    simp only [hm2, ha2, hb2, and_false, and_true, false_or, or_false,
      Finset.mem_singleton]
  have hP3 : S.Plevel 3 = ∅ := by
    ext x
    rw [Paper9.mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm3 := Paper9.not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 3)
    have ha3 := Paper9.not_inLevel_of_inLevel_ne ha1 (by omega : 1 ≠ 3)
    have hb3 := Paper9.not_inLevel_of_inLevel_ne hb2 (by omega : 2 ≠ 3)
    simp only [hm3, ha3, hb3, and_false, or_false, Finset.notMem_empty]
  exact ⟨hP1, hP2, hP3⟩

/-- The Apéry-count form of the candidate bounds, together with the
condition-`U` consequence when `α₄ = 4`. -/
lemma alpha_bounds_210 {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hP3 : S.Plevel 3 = ∅)
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    S.alpha 3 ≤ 3 ∧ S.alpha 4 ≤ 4 ∧
      (S.alpha 4 = 4 → S.mult < 2 * S.rho ∧ S.inLevel 4 (b + b + b)) := by
  -- Bound level three by the candidate indices and then by their image.
  have hsub3 := Xlevel3_subset_candidate3 hq hP hP3 ha hb
  have hX3 : (S.Xlevel 3).card ≤ 3 := by
    calc
      (S.Xlevel 3).card ≤ ((candidate3 S a b).image (normalForm3 a b)).card :=
        Finset.card_le_card hsub3
      _ ≤ (candidate3 S a b).card := Finset.card_image_le
      _ ≤ 3 := candidate3_card_le_three ha hb
  have hα3 : S.alpha 3 ≤ 3 := by
    rwa [Paper9.alpha_below_four_eq_card hq (by norm_num)]
  -- Apply exactly the same two cardinality estimates in level four.
  have hsub4 := XqMinusP_subset_candidate4 hq hP ha hb
  have hX4 : S.XqMinusP.card ≤ (candidate4 S a b).card := by
    calc
      S.XqMinusP.card ≤ ((candidate4 S a b).image (normalForm4 a b)).card :=
        Finset.card_le_card hsub4
      _ ≤ (candidate4 S a b).card := Finset.card_image_le
  have hα4 : S.alpha 4 ≤ 4 := by
    rw [Paper9.alpha_four_eq_card hq]
    exact hX4.trans (candidate4_card_le_four ha hb)
  refine ⟨hα3, hα4, ?_⟩
  intro h4
  -- If `α₄ = 4`, the candidate-index set itself has four elements.
  have hX4eq : S.XqMinusP.card = 4 := by
    rw [← Paper9.alpha_four_eq_card hq]
    exact h4
  have hC4 : (candidate4 S a b).card = 4 := by
    have hle := candidate4_card_le_four ha hb
    omega
  obtain ⟨hS, hT, hU⟩ := candidate4_mem_STU_of_card_eq_four ha hb hC4
  have hUlev : S.inLevel 4 (b + b + b) := by
    have h := mem_candidate4.mp hU
    simpa [normalForm4] using h
  -- Condition `U` and `b ∈ I₂` imply `m < 2ρ`.
  have hb2 := (S.mem_Xlevel.mp hb).2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hUlev hb2
  exact ⟨by omega, hUlev⟩

/-- Generator form of Paper 10, Theorem `thm:210`. -/
theorem thm_210_of_generators (S : NS) (a b : ℕ) (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 2) :
    0 ≤ S.W0 ∧ 0 ≤ S.W := by
  -- Compute the primitive levels and the three left primitives.
  obtain ⟨hP1, hP2, hP3⟩ := primitive_levels_210 hq hP ha hb
  have hp1 : S.p 1 = 2 := by simp [NS.p, hP1, ham.symm]
  have hp2 : S.p 2 = 1 := by simp [NS.p, hP2]
  have hn : S.Pleft.card = 3 := by
    simp [hP, ham, ham.symm, hbm, hbm.symm, hab, hab.symm]
  -- `lem:alpha` gives `α₁ = 1` and `α₂ ≥ p₂ = 1`.
  have hα1 : S.alpha 1 = 1 := by
    have h := Paper9.p_one_eq_alpha_one_add_one S (by omega)
    omega
  have hα2 : 1 ≤ S.alpha 2 := by
    have h := (Paper7.lem_alpha S (by omega : 2 ≤ S.q)).2.2 2
      (by norm_num) (by omega)
    rw [hp2] at h
    exact h
  obtain ⟨hα3, hα4, hexception⟩ := alpha_bounds_210 hq hP hP3 ha hb
  -- The depth-four slack identity reduces nonnegativity to
  -- `α₃ + 4α₄ ≤ 15 + ρ`, apart from the exceptional calculation.
  have hs4 := Paper9.q4_slack S hq
  rw [hn, hα1] at hs4
  norm_num at hs4
  have hα2Z : (1 : ℤ) ≤ (S.alpha 2 : ℤ) := by exact_mod_cast hα2
  have hα3Z : (S.alpha 3 : ℤ) ≤ 3 := by exact_mod_cast hα3
  have hρ0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hW0 : 0 ≤ S.W0 := by
    by_cases h4 : S.alpha 4 = 4
    · obtain ⟨hm2ρ, hU⟩ := hexception h4
      by_cases hρ4 : 4 ≤ S.rho
      · have hα4Z : (S.alpha 4 : ℤ) = 4 := by exact_mod_cast h4
        have hρ4Z : (4 : ℤ) ≤ (S.rho : ℤ) := by exact_mod_cast hρ4
        linarith
      · -- The inequalities `m < 2ρ`, `τ ≥ 2`, and `ρ < 4` force `m=5,ρ=3`.
        have htau := two_le_tau S hq
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        have hρ3 : S.rho = 3 := by
          unfold tau at htau
          omega
        have hm5 : S.mult = 5 := by
          unfold tau at htau
          omega
        -- The level-one window gives `a=6`; condition `U` then gives `b=7`.
        have ha1 := (S.mem_Xlevel.mp ha).2
        have hb2 := (S.mem_Xlevel.mp hb).2
        have hagt : S.mult < a := by
          have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) ha
          omega
        unfold NS.inLevel at ha1 hb2 hU
        rw [hm5, hρ3] at ha1 hb2 hU
        rw [hm5] at hagt
        have ha6 : a = 6 := by omega
        have hb7 : b = 7 := by omega
        -- But `16 = m+m+a ∈ S`, whereas the conductor would be `17`.
        have haS : a ∈ S := Paper9.Xlevel_subset_S ha
        have hsum : S.mult + S.mult + a ∈ S :=
          S.add_mem (S.add_mem S.mult_mem S.mult_mem) haS
        rw [hm5, ha6] at hsum
        norm_num at hsum
        have hc := S.conductor_eq_q_mul_sub_rho
        rw [hq, hm5, hρ3] at hc
        norm_num at hc
        have hfrob : S.frob = 16 := by
          unfold NS.conductor at hc
          omega
        have hnot : 16 ∉ S := by
          rw [← hfrob]
          exact S.frob_not_mem
        exact (hnot hsum).elim
    · have hα4le : S.alpha 4 ≤ 3 := by omega
      have hα4Z : (S.alpha 4 : ℤ) ≤ 3 := by exact_mod_cast hα4le
      linarith
  -- Finally `|L| ≥ 9`, so `W = W₀+p₄(|L|-4)` is nonnegative as well.
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have hL := h45.2.1
  have hα0 := h45.2.2
  rw [hq] at hL
  have hL4 : S.L.card = 4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
    rw [hL]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hα0]
    ring
  have hL9 : 9 ≤ S.L.card := by
    rw [hL4, hα1]
    omega
  refine ⟨hW0, ?_⟩
  rw [Paper9.prop_22]
  apply add_nonneg hW0
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  exact_mod_cast (show S.q ≤ S.L.card by omega)

/-- **Paper 10, Theorem `thm:210`.** Every depth-four numerical semigroup
with primitive profile `(2,1,0)` has `W₀ ≥ 0` and `W ≥ 0`. -/
theorem thm_210 (S : NS) (h : Profile210 S) : 0 ≤ S.W0 ∧ 0 ≤ S.W := by
  -- Choose the two non-multiplicity left primitives and apply the generator form.
  obtain ⟨a, b, hP, ham, hbm, hab, ha, hb⟩ := exists_generators_of_profile210 h
  exact thm_210_of_generators S a b h.1 hP ham hbm hab ha hb

end Paper10
end NumericalSemigroup
