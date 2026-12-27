import NumericalSemigroup.Paper9LevelPair2

/-!
# Paper 9, Proposition `prop:profiles`

The three depth-four profiles with three left primitives. Every
non-primitive Apéry element in levels two, three and four is first expressed
as a sum of left primitives other than the multiplicity. Since there are only
two such primitives, the level window reduces the sum to an explicit list of
at most five normal forms.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper9

open Section5

/-- Two summands drawn from `{a,b}` have three ordered-normal forms. -/
lemma normal_forms_two_of_multiset {m : Multiset ℕ} {x a b : ℕ}
    (hc : m.card = 2) (hp : ∀ p ∈ m, p = a ∨ p = b) (hs : m.sum = x) :
    x = a + a ∨ x = a + b ∨ x = b + b := by
  -- A card-two multiset is an unordered pair; inspect both entries.
  obtain ⟨y, z, rfl⟩ := Multiset.card_eq_two.mp hc
  have hy := hp y (by simp)
  have hz := hp z (by simp)
  change y + z = x at hs
  subst x
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp [add_comm]

/-- Three summands drawn from `{a,b}` have four ordered-normal forms. -/
lemma normal_forms_three_of_multiset {m : Multiset ℕ} {x a b : ℕ}
    (hc : m.card = 3) (hp : ∀ p ∈ m, p = a ∨ p = b) (hs : m.sum = x) :
    x = a + a + a ∨ x = a + a + b ∨ x = a + b + b ∨ x = b + b + b := by
  -- A card-three multiset is an unordered triple; inspect all entries.
  obtain ⟨y, z, w, rfl⟩ := Multiset.card_eq_three.mp hc
  have hy := hp y (by simp)
  have hz := hp z (by simp)
  have hw := hp w (by simp)
  change y + (z + w) = x at hs
  subst x
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    rcases hw with rfl | rfl <;>
    simp [add_comm, add_left_comm]

/-- Four summands drawn from `{a,b}` have five ordered-normal forms. -/
lemma normal_forms_four_of_multiset {m : Multiset ℕ} {x a b : ℕ}
    (hc : m.card = 4) (hp : ∀ p ∈ m, p = a ∨ p = b) (hs : m.sum = x) :
    x = a + a + a + a ∨ x = a + a + a + b ∨ x = a + a + b + b ∨
      x = a + b + b + b ∨ x = b + b + b + b := by
  -- A card-four multiset is an unordered quadruple; inspect all entries.
  obtain ⟨y, z, w, t, rfl⟩ := Multiset.card_eq_four.mp hc
  have hy := hp y (by simp)
  have hz := hp z (by simp)
  have hw := hp w (by simp)
  have ht := hp t (by simp)
  change y + (z + (w + t)) = x at hs
  subst x
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    rcases hw with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp [add_comm, add_left_comm]

/-- The level-window and primitive-multiset theorems give all normal forms
needed in levels `j = 2,3,4` when `Pleft = {m,a,b}`. -/
lemma nonprimitive_normal_forms {S : NS} {a b j x : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hx : x ∈ S.Xlevel j)
    (hnon : x ∉ S.primitives) :
    (j = 2 → x = a + a ∨ x = a + b ∨ x = b + b) ∧
    (j = 3 → (x = a + a ∨ x = a + b ∨ x = b + b) ∨
      (x = a + a + a ∨ x = a + a + b ∨ x = a + b + b ∨ x = b + b + b)) ∧
    (j = 4 → (x = a + a ∨ x = a + b ∨ x = b + b) ∨
      (x = a + a + a ∨ x = a + a + b ∨ x = a + b + b ∨ x = b + b + b) ∨
      (x = a + a + a + a ∨ x = a + a + a + b ∨ x = a + a + b + b ∨
        x = a + b + b + b ∨ x = b + b + b + b)) := by
  -- Non-primitivity of a positive Apéry element is precisely decomposability.
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> omega
  have hxA : x ∈ S.apery := Xlevel_subset_apery hx
  have hxS : x ∈ S := Xlevel_subset_S hx
  have hxpos : 0 < x := Xlevel_pos_of_one_le hj1 hx
  have hxD : x ∈ Paper7.Dset S :=
    (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mpr
      (fun hp => hnon ((S.mem_primitives).mpr hp))
  obtain ⟨m, hmP, hm2, hmsum⟩ := exists_left_primitive_multiset hxA hxD
  -- The window theorem bounds the number of summands by the target level.
  have hmj : m.card ≤ j :=
    (window_multiset (S := S) (x := x) (m := m) (by omega) hx hxD
      (fun p hp => (hmP p hp).1) hm2 hmsum).2.2
  -- Every summand is `a` or `b`: the remaining possibility `m` is excluded.
  have hp : ∀ p ∈ m, p = a ∨ p = b := by
    intro p hp
    have hp' := hmP p hp
    have hpP := hp'.1
    rw [hP] at hpP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
    rcases hpP with hpm | hpa | hpb
    · exact (hp'.2 hpm).elim
    · exact Or.inl hpa
    · exact Or.inr hpb
  -- Normalize a multiset according to its cardinality.
  have two (hc : m.card = 2) : x = a + a ∨ x = a + b ∨ x = b + b :=
    normal_forms_two_of_multiset hc hp hmsum
  have three (hc : m.card = 3) :
      x = a + a + a ∨ x = a + a + b ∨ x = a + b + b ∨ x = b + b + b :=
    normal_forms_three_of_multiset hc hp hmsum
  have four (hc : m.card = 4) :
      x = a + a + a + a ∨ x = a + a + a + b ∨ x = a + a + b + b ∨
        x = a + b + b + b ∨ x = b + b + b + b :=
    normal_forms_four_of_multiset hc hp hmsum
  refine ⟨?_, ?_, ?_⟩
  · intro hj2
    subst j
    exact two (by omega)
  · intro hj3
    subst j
    have hc : m.card = 2 ∨ m.card = 3 := by omega
    exact hc.imp two three
  · intro hj4
    subst j
    have hc : m.card = 2 ∨ m.card = 3 ∨ m.card = 4 := by omega
    rcases hc with hc | hc | hc
    · exact Or.inl (two hc)
    · exact Or.inr (Or.inl (three hc))
    · exact Or.inr (Or.inr (four hc))

/-- A primitive in a level below `q` is a left primitive. -/
lemma mem_Pleft_of_Plevel_below {S : NS} {j x : ℕ}
    (hj1 : 1 ≤ j) (hjq : j < S.q) (hx : x ∈ S.Plevel j) : x ∈ S.Pleft := by
  exact (S.mem_Pleft).mpr ⟨(S.mem_Plevel.mp hx).2.2,
    GeneralProfileBands.Plevel_lt_conductor_gen hj1 hjq hx⟩

/-- A two-element finset has at most two elements, even if its displayed
entries happen to coincide. -/
lemma card_pair_le (a b : ℕ) : ({a, b} : Finset ℕ).card ≤ 2 := by
  calc
    ({a, b} : Finset ℕ).card ≤ ({b} : Finset ℕ).card + 1 :=
      Finset.card_insert_le a {b}
    _ = 2 := by simp only [Finset.card_singleton]

/-- Below the top level, `alpha` is the full Apéry-level cardinality. -/
lemma alpha_below_four_eq_card {S : NS} (hq : S.q = 4) {j : ℕ}
    (hj : j < 4) : S.alpha j = (S.Xlevel j).card := by
  simp only [NS.alpha, ite_eq_left (by omega : j < S.q)]

/-- At depth four, `alpha 4` counts non-primitives in the top level. -/
lemma alpha_four_eq_card {S : NS} (hq : S.q = 4) :
    S.alpha 4 = S.XqMinusP.card := by
  simp only [NS.alpha, ite_eq_right (by omega : ¬ 4 < S.q), ite_eq_left hq.symm]

/-- Unpack a member of the top decomposable Apéry level at depth four. -/
lemma mem_top_level_of_mem_XqMinusP {S : NS} (hq : S.q = 4) {x : ℕ}
    (hx : x ∈ S.XqMinusP) : x ∈ S.Xlevel 4 ∧ x ∉ S.primitives := by
  unfold NS.XqMinusP at hx
  rw [Finset.mem_filter] at hx
  simpa only [hq] using hx

/-- A different level interval cannot contain the same integer. -/
lemma not_inLevel_of_inLevel_ne {S : NS} {i j x : ℕ}
    (hi : S.inLevel i x) (hij : i ≠ j) : ¬ S.inLevel j x := by
  intro hj
  exact hij (Section5.inLevel_unique hi hj)

/-- Membership in a primitive level of `{m,a,b}` is determined by the
ordinary level intervals of its three possible elements. -/
lemma mem_Plevel_three_iff {S : NS} {a b j x : ℕ}
    (hP : S.Pleft = {S.mult, a, b}) (hj1 : 1 ≤ j) (hjq : j < S.q)
    (haP : a ∈ S.Pleft) (hbP : b ∈ S.Pleft) :
    x ∈ S.Plevel j ↔
      (x = S.mult ∧ S.inLevel j S.mult) ∨
      (x = a ∧ S.inLevel j a) ∨ (x = b ∧ S.inLevel j b) := by
  constructor
  · intro hx
    have hxP := mem_Pleft_of_Plevel_below hj1 hjq hx
    have hxlev := (S.mem_Plevel.mp hx).2.1
    rw [hP] at hxP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with hxm | hxa | hxb
    · exact Or.inl ⟨hxm, by simpa only [hxm] using hxlev⟩
    · exact Or.inr (Or.inl ⟨hxa, by simpa only [hxa] using hxlev⟩)
    · exact Or.inr (Or.inr ⟨hxb, by simpa only [hxb] using hxlev⟩)
  · rintro (⟨rfl, hlev⟩ | ⟨rfl, hlev⟩ | ⟨rfl, hlev⟩)
    · exact (S.mem_Plevel).mpr ⟨S.mult_mem, hlev, mult_mem_primitives S⟩
    · exact (S.mem_Plevel).mpr ⟨(S.mem_primitives.mp
          (S.mem_Pleft.mp haP).1).1, hlev, (S.mem_Pleft.mp haP).1⟩
    · exact (S.mem_Plevel).mpr ⟨(S.mem_primitives.mp
          (S.mem_Pleft.mp hbP).1).1, hlev, (S.mem_Pleft.mp hbP).1⟩

/-- **Proposition `prop:profiles`, case (i).** If the two non-multiplicity
left primitives have levels one and three, the profile is `(2,0,1)`, the
Apéry counts satisfy `1, ≤1, ≤2, ≤2`, and `W₀ ≥ 3+ρ ≥ 3`. -/
theorem prop_profiles_i (S : NS) (a b : ℕ) (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 1) (hb : b ∈ S.Xlevel 3) :
    S.p 1 = 2 ∧ S.p 2 = 0 ∧ S.p 3 = 1 ∧
    S.alpha 1 = 1 ∧ S.alpha 2 ≤ 1 ∧ S.alpha 3 ≤ 2 ∧ S.alpha 4 ≤ 2 ∧
    3 + (S.rho : ℤ) ≤ S.W0 ∧ 3 ≤ S.W0 := by
  -- Both displayed generators are left primitives, and `a` is strictly above `m`.
  have haP : a ∈ S.Pleft := by rw [hP]; simp
  have hbP : b ∈ S.Pleft := by rw [hP]; simp
  have haPrim := (S.mem_primitives.mp (S.mem_Pleft.mp haP).1)
  have hamle : S.mult ≤ a := S.mult_le haPrim.1 haPrim.2.1
  have hagt : S.mult < a := lt_of_le_of_ne hamle (Ne.symm ham)
  have hm1 : S.inLevel 1 S.mult := mult_inLevel_one S
  have ha1 : S.inLevel 1 a := (S.mem_Xlevel.mp ha).2
  have hb3 : S.inLevel 3 b := (S.mem_Xlevel.mp hb).2
  -- Compute the three primitive levels from uniqueness of level intervals.
  have hP1 : S.Plevel 1 = {S.mult, a} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hb1 := not_inLevel_of_inLevel_ne hb3 (by omega : 3 ≠ 1)
    simp only [hm1, ha1, hb1, and_true, and_false, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have hP2 : S.Plevel 2 = ∅ := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm2 := not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 2)
    have ha2 := not_inLevel_of_inLevel_ne ha1 (by omega : 1 ≠ 2)
    have hb2 := not_inLevel_of_inLevel_ne hb3 (by omega : 3 ≠ 2)
    simp only [hm2, ha2, hb2, and_false, or_false, Finset.notMem_empty]
  have hP3 : S.Plevel 3 = {b} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm3 := not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 3)
    have ha3 := not_inLevel_of_inLevel_ne ha1 (by omega : 1 ≠ 3)
    simp only [hm3, ha3, hb3, and_false, and_true, false_or, or_false,
      Finset.mem_singleton]
  have hp1 : S.p 1 = 2 := by
    simp [NS.p, hP1, ham.symm]
  have hp2 : S.p 2 = 0 := by simp [NS.p, hP2]
  have hp3 : S.p 3 = 1 := by simp [NS.p, hP3]
  have hn : S.Pleft.card = 3 := by
    simp [hP, ham, ham.symm, hbm, hbm.symm, hab, hab.symm]
  have hα1 : S.alpha 1 = 1 := by
    have h := p_one_eq_alpha_one_add_one S (by omega)
    omega
  -- Level two has no primitive and only the decomposable candidate `a+a`.
  have hX2 : S.Xlevel 2 ⊆ {a + a} := by
    intro x hx
    by_cases hp : x ∈ S.primitives
    · have hxP : x ∈ S.Plevel 2 :=
        (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
      rw [hP2] at hxP
      exact (Finset.notMem_empty x hxP).elim
    · have hnform := (nonprimitive_normal_forms hq hP (Or.inl rfl) hx hp).1 rfl
      have hx2 := (S.mem_Xlevel.mp hx).2
      have ha1' := ha1
      have hb3' := hb3
      unfold NS.inLevel at hx2 ha1' hb3'
      have hr := S.rho_lt_mult
      simp only [Finset.mem_singleton]
      rcases hnform with hAA | hAB | hBB
      · exact hAA
      · rw [hAB] at hx2
        exfalso
        omega
      · rw [hBB] at hx2
        exfalso
        omega
  have hα2 : S.alpha 2 ≤ 1 := by
    rw [alpha_below_four_eq_card hq (by omega)]
    simpa only [Finset.card_singleton] using Finset.card_le_card hX2
  -- At level three, `2a` and `3a` cannot both occur: split at their common
  -- threshold `3m-ρ ≤ 2a`, leaving a two-element superset in either branch.
  have hα3 : S.alpha 3 ≤ 2 := by
    rw [alpha_below_four_eq_card hq (by omega)]
    by_cases hs : 3 * S.mult - S.rho ≤ a + a
    · have hsub : S.Xlevel 3 ⊆ {b, a + a} := by
        intro x hx
        by_cases hp : x ∈ S.primitives
        · have hxP : x ∈ S.Plevel 3 :=
            (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
          rw [hP3, Finset.mem_singleton] at hxP
          subst x
          simp only [Finset.mem_insert_self]
        · have hnform := (nonprimitive_normal_forms hq hP
            (Or.inr (Or.inl rfl)) hx hp).2.1 rfl
          have hx3 := (S.mem_Xlevel.mp hx).2
          have ha1' := ha1
          have hb3' := hb3
          unfold NS.inLevel at hx3 ha1' hb3'
          have hr := S.rho_lt_mult
          rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB)
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr hAA
          · rw [hAB] at hx3
            exfalso
            omega
          · rw [hBB] at hx3
            exfalso
            omega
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
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
    · have hsub : S.Xlevel 3 ⊆ {b, a + a + a} := by
        intro x hx
        by_cases hp : x ∈ S.primitives
        · have hxP : x ∈ S.Plevel 3 :=
            (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
          rw [hP3, Finset.mem_singleton] at hxP
          subst x
          simp only [Finset.mem_insert_self]
        · have hnform := (nonprimitive_normal_forms hq hP
            (Or.inr (Or.inl rfl)) hx hp).2.1 rfl
          have hx3 := (S.mem_Xlevel.mp hx).2
          have ha1' := ha1
          have hb3' := hb3
          unfold NS.inLevel at hx3 ha1' hb3'
          have hr := S.rho_lt_mult
          rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB)
          · rw [hAA] at hx3
            exfalso
            omega
          · rw [hAB] at hx3
            exfalso
            omega
          · rw [hBB] at hx3
            exfalso
            omega
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr hAAA
          · rw [hAAB] at hx3
            exfalso
            omega
          · rw [hABB] at hx3
            exfalso
            omega
          · rw [hBBB] at hx3
            exfalso
            omega
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
  -- At level four the only candidates are `a+b`, `3a`, and `4a`. The last
  -- two are exclusive, this time at the threshold `4m-ρ ≤ 3a`.
  have hα4 : S.alpha 4 ≤ 2 := by
    rw [alpha_four_eq_card hq]
    by_cases hs : 4 * S.mult - S.rho ≤ a + a + a
    · have hsub : S.XqMinusP ⊆ {a + b, a + a + a} := by
        intro x hx0
        obtain ⟨hx, hp⟩ := mem_top_level_of_mem_XqMinusP hq hx0
        have hnform := (nonprimitive_normal_forms hq hP
          (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
        have hx4 := (S.mem_Xlevel.mp hx).2
        have ha1' := ha1
        have hb3' := hb3
        unfold NS.inLevel at hx4 ha1' hb3'
        have hr := S.rho_lt_mult
        rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
          (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
        · rw [hAA] at hx4
          exfalso
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hAB
        · rw [hBB] at hx4
          exfalso
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hAAA
        · rw [hAAB] at hx4
          exfalso
          omega
        · rw [hABB] at hx4
          exfalso
          omega
        · rw [hBBB] at hx4
          exfalso
          omega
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
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
    · have hsub : S.XqMinusP ⊆ {a + b, a + a + a + a} := by
        intro x hx0
        obtain ⟨hx, hp⟩ := mem_top_level_of_mem_XqMinusP hq hx0
        have hnform := (nonprimitive_normal_forms hq hP
          (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
        have hx4 := (S.mem_Xlevel.mp hx).2
        have ha1' := ha1
        have hb3' := hb3
        unfold NS.inLevel at hx4 ha1' hb3'
        have hr := S.rho_lt_mult
        rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
          (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
        · rw [hAA] at hx4
          exfalso
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hAB
        · rw [hBB] at hx4
          exfalso
          omega
        · rw [hAAA] at hx4
          exfalso
          omega
        · rw [hAAB] at hx4
          exfalso
          omega
        · rw [hABB] at hx4
          exfalso
          omega
        · rw [hBBB] at hx4
          exfalso
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hAAAA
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
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
  -- Substitute the profile and bounds into `(eq:q4slack)` with `n = 3`.
  have hs4 := q4_slack S hq
  rw [hn, hα1] at hs4
  norm_num at hs4
  have hα2Z : (S.alpha 2 : ℤ) ≤ 1 := by exact_mod_cast hα2
  have hα3Z : (S.alpha 3 : ℤ) ≤ 2 := by exact_mod_cast hα3
  have hα4Z : (S.alpha 4 : ℤ) ≤ 2 := by exact_mod_cast hα4
  have hρ0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  exact ⟨hp1, hp2, hp3, hα1, hα2, hα3, hα4, by linarith, by linarith⟩

/-- **Proposition `prop:profiles`, case (ii).** If the two non-multiplicity
left primitives have levels two and three, the profile is `(1,1,1)`, the
Apéry counts satisfy `0, 1, ≤2, ≤2`, and `W₀ ≥ ρ ≥ 0`. -/
theorem prop_profiles_ii (S : NS) (a b : ℕ) (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 2) (hb : b ∈ S.Xlevel 3) :
    S.p 1 = 1 ∧ S.p 2 = 1 ∧ S.p 3 = 1 ∧
    S.alpha 1 = 0 ∧ S.alpha 2 = 1 ∧ S.alpha 3 ≤ 2 ∧ S.alpha 4 ≤ 2 ∧
    (S.rho : ℤ) ≤ S.W0 ∧ 0 ≤ S.W0 := by
  -- Identify the two left primitives and their ordinary level intervals.
  have haP : a ∈ S.Pleft := by rw [hP]; simp
  have hbP : b ∈ S.Pleft := by rw [hP]; simp
  have hm1 : S.inLevel 1 S.mult := mult_inLevel_one S
  have ha2 : S.inLevel 2 a := (S.mem_Xlevel.mp ha).2
  have hb3 : S.inLevel 3 b := (S.mem_Xlevel.mp hb).2
  -- The profile follows from uniqueness of the three level intervals.
  have hP1 : S.Plevel 1 = {S.mult} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have ha1 := not_inLevel_of_inLevel_ne ha2 (by omega : 2 ≠ 1)
    have hb1 := not_inLevel_of_inLevel_ne hb3 (by omega : 3 ≠ 1)
    simp only [hm1, ha1, hb1, and_true, and_false, or_false,
      Finset.mem_singleton]
  have hP2 : S.Plevel 2 = {a} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm2 := not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 2)
    have hb2 := not_inLevel_of_inLevel_ne hb3 (by omega : 3 ≠ 2)
    simp only [hm2, ha2, hb2, and_false, and_true, false_or, or_false,
      Finset.mem_singleton]
  have hP3 : S.Plevel 3 = {b} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm3 := not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 3)
    have ha3 := not_inLevel_of_inLevel_ne ha2 (by omega : 2 ≠ 3)
    simp only [hm3, ha3, hb3, and_false, and_true, false_or, or_false,
      Finset.mem_singleton]
  have hp1 : S.p 1 = 1 := by simp [NS.p, hP1]
  have hp2 : S.p 2 = 1 := by simp [NS.p, hP2]
  have hp3 : S.p 3 = 1 := by simp [NS.p, hP3]
  have hn : S.Pleft.card = 3 := by
    simp [hP, ham, ham.symm, hbm, hbm.symm, hab, hab.symm]
  have hα1 : S.alpha 1 = 0 := by
    have h := p_one_eq_alpha_one_add_one S (by omega)
    omega
  -- Every decomposable sum has level greater than two, hence `X₂ = {a}`.
  have hX2 : S.Xlevel 2 = {a} := by
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases hp : x ∈ S.primitives
      · have hxP : x ∈ S.Plevel 2 :=
          (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
        rw [hP2, Finset.mem_singleton] at hxP
        simpa only [Finset.mem_singleton] using hxP
      · have hnform := (nonprimitive_normal_forms hq hP (Or.inl rfl) hx hp).1 rfl
        have hx2 := (S.mem_Xlevel.mp hx).2
        have ha2' := ha2
        have hb3' := hb3
        unfold NS.inLevel at hx2 ha2' hb3'
        have hr := S.rho_lt_mult
        simp only [Finset.mem_singleton]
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
    · exact Finset.singleton_subset_iff.mpr ha
  have hα2 : S.alpha 2 = 1 := by
    rw [alpha_below_four_eq_card hq (by omega), hX2, Finset.card_singleton]
  -- Level three consists of the primitive `b` and possibly the sum `2a`.
  have hα3 : S.alpha 3 ≤ 2 := by
    rw [alpha_below_four_eq_card hq (by omega)]
    have hsub : S.Xlevel 3 ⊆ {b, a + a} := by
      intro x hx
      by_cases hp : x ∈ S.primitives
      · have hxP : x ∈ S.Plevel 3 :=
          (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
        rw [hP3, Finset.mem_singleton] at hxP
        subst x
        simp only [Finset.mem_insert_self]
      · have hnform := (nonprimitive_normal_forms hq hP
          (Or.inr (Or.inl rfl)) hx hp).2.1 rfl
        have hx3 := (S.mem_Xlevel.mp hx).2
        have ha2' := ha2
        have hb3' := hb3
        unfold NS.inLevel at hx3 ha2' hb3'
        have hr := S.rho_lt_mult
        rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hAA
        · rw [hAB] at hx3
          exfalso
          omega
        · rw [hBB] at hx3
          exfalso
          omega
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
    exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
  -- At level four only `2a`, `a+b`, and `3a` remain. The threshold
  -- `4m-ρ ≤ 2a` excludes `3a` in one branch and `2a` in the other.
  have hα4 : S.alpha 4 ≤ 2 := by
    rw [alpha_four_eq_card hq]
    by_cases hs : 4 * S.mult - S.rho ≤ a + a
    · have hsub : S.XqMinusP ⊆ {a + a, a + b} := by
        intro x hx0
        obtain ⟨hx, hp⟩ := mem_top_level_of_mem_XqMinusP hq hx0
        have hnform := (nonprimitive_normal_forms hq hP
          (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
        have hx4 := (S.mem_Xlevel.mp hx).2
        have ha2' := ha2
        have hb3' := hb3
        unfold NS.inLevel at hx4 ha2' hb3'
        have hr := S.rho_lt_mult
        rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
          (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hAA
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hAB
        · rw [hBB] at hx4
          exfalso
          omega
        · rw [hAAA] at hx4
          exfalso
          omega
        · rw [hAAB] at hx4
          exfalso
          omega
        · rw [hABB] at hx4
          exfalso
          omega
        · rw [hBBB] at hx4
          exfalso
          omega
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
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
    · have hsub : S.XqMinusP ⊆ {a + b, a + a + a} := by
        intro x hx0
        obtain ⟨hx, hp⟩ := mem_top_level_of_mem_XqMinusP hq hx0
        have hnform := (nonprimitive_normal_forms hq hP
          (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
        have hx4 := (S.mem_Xlevel.mp hx).2
        have ha2' := ha2
        have hb3' := hb3
        unfold NS.inLevel at hx4 ha2' hb3'
        have hr := S.rho_lt_mult
        rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
          (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
        · rw [hAA] at hx4
          exfalso
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hAB
        · rw [hBB] at hx4
          exfalso
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hAAA
        · rw [hAAB] at hx4
          exfalso
          omega
        · rw [hABB] at hx4
          exfalso
          omega
        · rw [hBBB] at hx4
          exfalso
          omega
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
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
  -- With `n=3`, `α₁=0`, and `α₂=1`, `(eq:q4slack)` is `W₀-ρ=10-α₃-4α₄`.
  have hs4 := q4_slack S hq
  rw [hn, hα1, hα2] at hs4
  norm_num at hs4
  have hα3Z : (S.alpha 3 : ℤ) ≤ 2 := by exact_mod_cast hα3
  have hα4Z : (S.alpha 4 : ℤ) ≤ 2 := by exact_mod_cast hα4
  have hρ0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  exact ⟨hp1, hp2, hp3, hα1, hα2, hα3, hα4, by linarith, by linarith⟩

/-- **Proposition `prop:profiles`, case (iii).** If both non-multiplicity
left primitives have level three, the profile is `(1,0,2)`, the Apéry counts
are `(0,0,2,0)` in levels one through four, and `W₀ = 6+ρ ≥ 6`. -/
theorem prop_profiles_iii (S : NS) (a b : ℕ) (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (ha : a ∈ S.Xlevel 3) (hb : b ∈ S.Xlevel 3) :
    S.p 1 = 1 ∧ S.p 2 = 0 ∧ S.p 3 = 2 ∧
    S.alpha 1 = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 4 = 0 ∧ S.alpha 3 = 2 ∧
    S.W0 = 6 + (S.rho : ℤ) ∧ 6 ≤ S.W0 := by
  -- Identify the two left primitives and their common level interval.
  have haP : a ∈ S.Pleft := by rw [hP]; simp
  have hbP : b ∈ S.Pleft := by rw [hP]; simp
  have hm1 : S.inLevel 1 S.mult := mult_inLevel_one S
  have ha3 : S.inLevel 3 a := (S.mem_Xlevel.mp ha).2
  have hb3 : S.inLevel 3 b := (S.mem_Xlevel.mp hb).2
  -- Compute the profile `(1,0,2)` using uniqueness of level intervals.
  have hP1 : S.Plevel 1 = {S.mult} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have ha1 := not_inLevel_of_inLevel_ne ha3 (by omega : 3 ≠ 1)
    have hb1 := not_inLevel_of_inLevel_ne hb3 (by omega : 3 ≠ 1)
    simp only [hm1, ha1, hb1, and_true, and_false, or_false,
      Finset.mem_singleton]
  have hP2 : S.Plevel 2 = ∅ := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm2 := not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 2)
    have ha2 := not_inLevel_of_inLevel_ne ha3 (by omega : 3 ≠ 2)
    have hb2 := not_inLevel_of_inLevel_ne hb3 (by omega : 3 ≠ 2)
    simp only [hm2, ha2, hb2, and_false, or_false, Finset.notMem_empty]
  have hP3 : S.Plevel 3 = {a, b} := by
    ext x
    rw [mem_Plevel_three_iff hP (by omega) (by omega) haP hbP]
    have hm3 := not_inLevel_of_inLevel_ne hm1 (by omega : 1 ≠ 3)
    simp only [hm3, ha3, hb3, and_false, and_true, false_or,
      Finset.mem_insert, Finset.mem_singleton]
  have hp1 : S.p 1 = 1 := by simp [NS.p, hP1]
  have hp2 : S.p 2 = 0 := by simp [NS.p, hP2]
  have hp3 : S.p 3 = 2 := by simp [NS.p, hP3, hab]
  have hn : S.Pleft.card = 3 := by
    simp [hP, ham, ham.symm, hbm, hbm.symm, hab, hab.symm]
  have hα1 : S.alpha 1 = 0 := by
    have h := p_one_eq_alpha_one_add_one S (by omega)
    omega
  -- Every sum of two level-three generators lies above level two.
  have hX2 : S.Xlevel 2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    by_cases hp : x ∈ S.primitives
    · have hxP : x ∈ S.Plevel 2 :=
        (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
      rw [hP2] at hxP
      exact Finset.notMem_empty x hxP
    · have hnform := (nonprimitive_normal_forms hq hP (Or.inl rfl) hx hp).1 rfl
      have hx2 := (S.mem_Xlevel.mp hx).2
      have ha3' := ha3
      have hb3' := hb3
      unfold NS.inLevel at hx2 ha3' hb3'
      have hr := S.rho_lt_mult
      rcases hnform with hAA | hAB | hBB
      · rw [hAA] at hx2
        omega
      · rw [hAB] at hx2
        omega
      · rw [hBB] at hx2
        omega
  have hα2 : S.alpha 2 = 0 := by
    rw [alpha_below_four_eq_card hq (by omega), hX2, Finset.card_empty]
  -- There are no decomposable elements in level three, while both primitives
  -- belong there; consequently `X₃ = {a,b}` and `α₃ = 2`.
  have hX3 : S.Xlevel 3 = {a, b} := by
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases hp : x ∈ S.primitives
      · have hxP : x ∈ S.Plevel 3 :=
          (S.mem_Plevel).mpr ⟨Xlevel_subset_S hx, (S.mem_Xlevel.mp hx).2, hp⟩
        rwa [hP3] at hxP
      · have hnform := (nonprimitive_normal_forms hq hP
          (Or.inr (Or.inl rfl)) hx hp).2.1 rfl
        have hx3 := (S.mem_Xlevel.mp hx).2
        have ha3' := ha3
        have hb3' := hb3
        unfold NS.inLevel at hx3 ha3' hb3'
        have hr := S.rho_lt_mult
        rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB)
        · rw [hAA] at hx3
          exfalso
          omega
        · rw [hAB] at hx3
          exfalso
          omega
        · rw [hBB] at hx3
          exfalso
          omega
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
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
  have hα3 : S.alpha 3 = 2 := by
    rw [alpha_below_four_eq_card hq (by omega), hX3]
    simp [hab]
  -- Every sum of at least two level-three generators lies above level four.
  have hX4 : S.XqMinusP = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx0
    obtain ⟨hx, hp⟩ := mem_top_level_of_mem_XqMinusP hq hx0
    have hnform := (nonprimitive_normal_forms hq hP
      (Or.inr (Or.inr rfl)) hx hp).2.2 rfl
    have hx4 := (S.mem_Xlevel.mp hx).2
    have ha3' := ha3
    have hb3' := hb3
    unfold NS.inLevel at hx4 ha3' hb3'
    have hr := S.rho_lt_mult
    rcases hnform with (hAA | hAB | hBB) | (hAAA | hAAB | hABB | hBBB) |
      (hAAAA | hAAAB | hAABB | hABBB | hBBBB)
    · rw [hAA] at hx4
      omega
    · rw [hAB] at hx4
      omega
    · rw [hBB] at hx4
      omega
    · rw [hAAA] at hx4
      omega
    · rw [hAAB] at hx4
      omega
    · rw [hABB] at hx4
      omega
    · rw [hBBB] at hx4
      omega
    · rw [hAAAA] at hx4
      omega
    · rw [hAAAB] at hx4
      omega
    · rw [hAABB] at hx4
      omega
    · rw [hABBB] at hx4
      omega
    · rw [hBBBB] at hx4
      omega
  have hα4 : S.alpha 4 = 0 := by
    rw [alpha_four_eq_card hq, hX4, Finset.card_empty]
  -- Substitution in `(eq:q4slack)` gives the exact identity `W₀ = 6+ρ`.
  have hs4 := q4_slack S hq
  rw [hn, hα1, hα2, hα3, hα4] at hs4
  norm_num at hs4
  have hρ0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  exact ⟨hp1, hp2, hp3, hα1, hα2, hα4, hα3, by linarith, by linarith⟩

/-- **Proposition `prop:profiles` (paper-level disjunction).** The common
hypothesis says precisely that `P ∩ L = {m,a,b}` has three distinct elements.
The disjunctive premise specifies the Apéry/primitive level of `a` and `b`;
equivalently, it fixes their integer residues modulo `m` in the corresponding
shifted intervals `I₁`, `I₂`, and `I₃`. The conclusion is the corresponding
one of the three full profile-and-`W₀` assertions in the paper. -/
theorem prop_profiles (S : NS) (a b : ℕ) (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (hcases : (a ∈ S.Xlevel 1 ∧ b ∈ S.Xlevel 3) ∨
      (a ∈ S.Xlevel 2 ∧ b ∈ S.Xlevel 3) ∨
      (a ∈ S.Xlevel 3 ∧ b ∈ S.Xlevel 3)) :
    (S.p 1 = 2 ∧ S.p 2 = 0 ∧ S.p 3 = 1 ∧
      S.alpha 1 = 1 ∧ S.alpha 2 ≤ 1 ∧ S.alpha 3 ≤ 2 ∧ S.alpha 4 ≤ 2 ∧
      3 + (S.rho : ℤ) ≤ S.W0 ∧ 3 ≤ S.W0) ∨
    (S.p 1 = 1 ∧ S.p 2 = 1 ∧ S.p 3 = 1 ∧
      S.alpha 1 = 0 ∧ S.alpha 2 = 1 ∧ S.alpha 3 ≤ 2 ∧ S.alpha 4 ≤ 2 ∧
      (S.rho : ℤ) ≤ S.W0 ∧ 0 ≤ S.W0) ∨
    (S.p 1 = 1 ∧ S.p 2 = 0 ∧ S.p 3 = 2 ∧
      S.alpha 1 = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 4 = 0 ∧ S.alpha 3 = 2 ∧
      S.W0 = 6 + (S.rho : ℤ) ∧ 6 ≤ S.W0) := by
  -- Select the applicable one of the three already-proved cases.
  rcases hcases with hi | hii | hiii
  · exact Or.inl (prop_profiles_i S a b hq hP ham hbm hab hi.1 hi.2)
  · exact Or.inr (Or.inl (prop_profiles_ii S a b hq hP ham hbm hab hii.1 hii.2))
  · exact Or.inr (Or.inr (prop_profiles_iii S a b hq hP ham hbm hab hiii.1 hiii.2))

end Paper9
end NumericalSemigroup
