import NumericalSemigroup.Paper28NSFacts

namespace Wilf28
open NumericalSemigroup

/-- The finite set of small elements of the fiber-product value semigroup
`S(T1,T2) = {(0,0)} ∪ (T1^+ × T2^+)` inside the conductor box. -/
noncomputable def fiberSmall (T1 T2 : NumericalSemigroup.NS) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (T1.conductor + 1)) ×ˢ (Finset.range (T2.conductor + 1))).filter
    (fun p => p = (0, 0) ∨ (0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ T1 ∧ p.2 ∈ T2))

lemma mem_fiberSmall_iff {T1 T2 : NumericalSemigroup.NS} {p : ℕ × ℕ} :
    p ∈ fiberSmall T1 T2 ↔
      p.1 ≤ T1.conductor ∧ p.2 ≤ T2.conductor ∧
        (p = (0, 0) ∨ (0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ T1 ∧ p.2 ∈ T2)) := by
  classical
  simp [fiberSmall, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]

lemma fiberSmall_of_pos {T1 T2 : NumericalSemigroup.NS} {a b : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (haT : a ∈ T1) (hbT : b ∈ T2)
    (ha : a ≤ T1.conductor) (hb : b ≤ T2.conductor) :
    (a, b) ∈ fiberSmall T1 T2 := by
  rw [mem_fiberSmall_iff]
  exact ⟨ha, hb, Or.inr ⟨ha0, hb0, haT, hbT⟩⟩

/-- The fiber-product value semigroup of two numerical semigroups. -/
noncomputable def fiberProduct (T1 T2 : NumericalSemigroup.NS) : GoodSemigroup where
  c1 := T1.conductor
  c2 := T2.conductor
  hc1 := T1.conductor_pos
  hc2 := T2.conductor_pos
  small := fiberSmall T1 T2
  small_bound := by
    intro p hp
    rw [mem_fiberSmall_iff] at hp
    exact ⟨hp.1, hp.2.1⟩
  zero_mem := by
    rw [mem_fiberSmall_iff]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Or.inl rfl⟩
  cond_mem := by
    rw [mem_fiberSmall_iff]
    exact ⟨le_refl _, le_refl _, Or.inr ⟨T1.conductor_pos, T2.conductor_pos,
      T1.conductor_mem, T2.conductor_mem⟩⟩
  add_closed := by
    intro p hp q hq
    rw [mem_fiberSmall_iff] at hp hq
    rcases hp with ⟨hp1, hp2, hpcase⟩
    rcases hq with ⟨hq1, hq2, hqcase⟩
    rcases hpcase with hp0 | ⟨hp10, hp20, hpT1, hpT2⟩
    · -- p = (0,0): clamp of q is q
      rw [hp0]
      have h1 : min (0 + q.1) T1.conductor = q.1 := by
        rw [zero_add, Nat.min_eq_left hq1]
      have h2 : min (0 + q.2) T2.conductor = q.2 := by
        rw [zero_add, Nat.min_eq_left hq2]
      rw [h1, h2]
      exact (mem_fiberSmall_iff).2 ⟨hq1, hq2, hqcase⟩
    · rcases hqcase with hq0 | ⟨hq10, hq20, hqT1, hqT2⟩
      · -- q = (0,0)
        rw [hq0]
        have h1 : min (p.1 + 0) T1.conductor = p.1 := by
          rw [add_zero, Nat.min_eq_left hp1]
        have h2 : min (p.2 + 0) T2.conductor = p.2 := by
          rw [add_zero, Nat.min_eq_left hp2]
        rw [h1, h2]
        exact (mem_fiberSmall_iff).2 ⟨hp1, hp2, Or.inr ⟨hp10, hp20, hpT1, hpT2⟩⟩
      · -- both positive
        rw [mem_fiberSmall_iff]
        refine ⟨min_le_right _ _, min_le_right _ _, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
        · omega
        · omega
        · by_cases hle : p.1 + q.1 ≤ T1.conductor
          · rw [Nat.min_eq_left hle]; exact T1.add_mem hpT1 hqT1
          · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact T1.conductor_mem
        · by_cases hle : p.2 + q.2 ≤ T2.conductor
          · rw [Nat.min_eq_left hle]; exact T2.add_mem hpT2 hqT2
          · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact T2.conductor_mem
  min_closed := by
    intro p hp q hq
    rw [mem_fiberSmall_iff] at hp hq
    rcases hp with ⟨hp1, hp2, hpcase⟩
    rcases hq with ⟨hq1, hq2, hqcase⟩
    rw [mem_fiberSmall_iff]
    refine ⟨le_trans (min_le_left _ _) hp1, le_trans (min_le_left _ _) hp2, ?_⟩
    rcases hpcase with hp0 | ⟨hp10, hp20, hpT1, hpT2⟩
    · left
      rw [hp0]
      simp [Nat.min_eq_left (Nat.zero_le q.1), Nat.min_eq_left (Nat.zero_le q.2)]
    · rcases hqcase with hq0 | ⟨hq10, hq20, hqT1, hqT2⟩
      · left
        rw [hq0]
        simp [Nat.min_eq_right (Nat.zero_le p.1), Nat.min_eq_right (Nat.zero_le p.2)]
      · right
        refine ⟨by omega, by omega, ?_, ?_⟩
        · by_cases hle : p.1 ≤ q.1
          · rw [Nat.min_eq_left hle]; exact hpT1
          · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hqT1
        · by_cases hle : p.2 ≤ q.2
          · rw [Nat.min_eq_left hle]; exact hpT2
          · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hqT2
  loc_only := by
    intro p hp hzero
    rw [mem_fiberSmall_iff] at hp
    rcases hp with ⟨_, _, hcase⟩
    rcases hcase with h0 | ⟨hp10, hp20, _, _⟩
    · exact h0
    · rcases hzero with h | h <;> omega
  g3_first := by
    intro p hp q hq hne hsame hlt
    rw [mem_fiberSmall_iff] at hp hq
    rcases hp with ⟨hp1, hp2, hpcase⟩
    rcases hq with ⟨hq1, hq2, hqcase⟩
    have hp_pos : 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ T1 ∧ p.2 ∈ T2 := by
      rcases hpcase with hp0 | h
      · rw [hp0] at hsame
        rcases hqcase with hq0 | hqpos
        · exact (hne (by rw [hp0, hq0])).elim
        · have : q.1 = 0 := hsame.symm; omega
      · exact h
    have hq_pos : 0 < q.1 ∧ 0 < q.2 ∧ q.1 ∈ T1 ∧ q.2 ∈ T2 := by
      rcases hqcase with hq0 | h
      · rw [hq0] at hsame
        rcases hpcase with hp0 | hppos
        · exact (hne (by rw [hp0, hq0])).elim
        · have : p.1 = 0 := hsame; omega
      · exact h
    refine ⟨T1.conductor, hlt, le_refl _, ?_⟩
    rw [mem_fiberSmall_iff]
    refine ⟨le_refl _, le_trans (min_le_left _ _) hp2, Or.inr ⟨T1.conductor_pos, ?_, T1.conductor_mem, ?_⟩⟩
    · exact lt_min hp_pos.2.1 hq_pos.2.1
    · by_cases hle : p.2 ≤ q.2
      · rw [Nat.min_eq_left hle]; exact hp_pos.2.2.2
      · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hq_pos.2.2.2
  g3_second := by
    intro p hp q hq hne hsame hlt
    rw [mem_fiberSmall_iff] at hp hq
    rcases hp with ⟨hp1, hp2, hpcase⟩
    rcases hq with ⟨hq1, hq2, hqcase⟩
    have hp_pos : 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ T1 ∧ p.2 ∈ T2 := by
      rcases hpcase with hp0 | h
      · rw [hp0] at hsame
        rcases hqcase with hq0 | hqpos
        · exact (hne (by rw [hp0, hq0])).elim
        · have : q.2 = 0 := hsame.symm; omega
      · exact h
    have hq_pos : 0 < q.1 ∧ 0 < q.2 ∧ q.1 ∈ T1 ∧ q.2 ∈ T2 := by
      rcases hqcase with hq0 | h
      · rw [hq0] at hsame
        rcases hpcase with hp0 | hppos
        · exact (hne (by rw [hp0, hq0])).elim
        · have : p.2 = 0 := hsame; omega
      · exact h
    refine ⟨T2.conductor, hlt, le_refl _, ?_⟩
    rw [mem_fiberSmall_iff]
    refine ⟨le_trans (min_le_left _ _) hp1, le_refl _, Or.inr ⟨?_, T2.conductor_pos, ?_, T2.conductor_mem⟩⟩
    · exact lt_min hp_pos.1 hq_pos.1
    · by_cases hle : p.1 ≤ q.1
      · rw [Nat.min_eq_left hle]; exact hp_pos.2.2.1
      · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hq_pos.2.2.1
  cond_min := by
    intro d1 d2 hd10 hd1le hd20 hd2le hne
    have hfrob1 : T1.frob = T1.conductor - 1 := by
      unfold NumericalSemigroup.NS.conductor; omega
    have hfrob2 : T2.frob = T2.conductor - 1 := by
      unfold NumericalSemigroup.NS.conductor; omega
    by_cases hlt : d1 < T1.conductor
    · refine ⟨T1.conductor - 1, d2, by omega, by omega, le_refl _, hd2le, ?_⟩
      intro hmem
      rw [mem_fiberSmall_iff] at hmem
      rcases hmem with ⟨_, _, hcase⟩
      rcases hcase with hzero | ⟨_, _, hT1, _⟩
      · have : d2 = 0 := by
          have hfirst : T1.conductor - 1 = 0 := congrArg Prod.fst hzero
          omega
        omega
      · apply T1.frob_not_mem
        rw [hfrob1]
        exact hT1
    · have hd1eq : d1 = T1.conductor := by omega
      have hd2lt : d2 < T2.conductor := by
        by_contra hnot
        have hd2eq : d2 = T2.conductor := by omega
        exact hne (Prod.ext hd1eq hd2eq)
      refine ⟨T1.conductor, T2.conductor - 1, by omega, by omega, by omega, by omega, ?_⟩
      intro hmem
      rw [mem_fiberSmall_iff] at hmem
      rcases hmem with ⟨_, _, hcase⟩
      rcases hcase with hzero | ⟨_, _, _, hT2⟩
      · have : d1 = 0 := by
          have hfirst : T1.conductor = 0 := congrArg Prod.fst hzero
          omega
        omega
      · apply T2.frob_not_mem
        rw [hfrob2]
        exact hT2

@[simp] lemma fiberProduct_c1 (T1 T2 : NumericalSemigroup.NS) :
    (fiberProduct T1 T2).c1 = T1.conductor := rfl
@[simp] lemma fiberProduct_c2 (T1 T2 : NumericalSemigroup.NS) :
    (fiberProduct T1 T2).c2 = T2.conductor := rfl

/-- Concrete membership in the fiber-product value semigroup. -/
lemma mem_fiberProduct_iff (T1 T2 : NumericalSemigroup.NS) (a b : ℕ) :
    (fiberProduct T1 T2).mem a b ↔
      (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b ∧ a ∈ T1 ∧ b ∈ T2) := by
  have hc1 := T1.conductor_pos
  have hc2 := T2.conductor_pos
  unfold GoodSemigroup.mem
  simp only [fiberProduct_c1, fiberProduct_c2]
  change (min a T1.conductor, min b T2.conductor) ∈ fiberSmall T1 T2 ↔ _
  rw [mem_fiberSmall_iff]
  have hmin1 : min a T1.conductor = 0 ↔ a = 0 := by omega
  have hmin2 : min b T2.conductor = 0 ↔ b = 0 := by omega
  have hpos1 : 0 < min a T1.conductor ↔ 0 < a := by omega
  have hpos2 : 0 < min b T2.conductor ↔ 0 < b := by omega
  have hT1 : min a T1.conductor ∈ T1 ↔ a ∈ T1 := by
    by_cases hle : a ≤ T1.conductor
    · simp [Nat.min_eq_left hle]
    · have hge : T1.conductor ≤ a := by omega
      have hmem : a ∈ T1 := T1.mem_of_conductor_le hge
      simp [Nat.min_eq_right (le_of_not_ge hle), hmem, T1.conductor_mem]
  have hT2 : min b T2.conductor ∈ T2 ↔ b ∈ T2 := by
    by_cases hle : b ≤ T2.conductor
    · simp [Nat.min_eq_left hle]
    · have hge : T2.conductor ≤ b := by omega
      have hmem : b ∈ T2 := T2.mem_of_conductor_le hge
      simp [Nat.min_eq_right (le_of_not_ge hle), hmem, T2.conductor_mem]
  constructor
  · rintro ⟨_, _, hcase⟩
    rcases hcase with hp | ⟨hp1, hp2, hT1m, hT2m⟩
    · left
      exact ⟨hmin1.mp (congrArg Prod.fst hp), hmin2.mp (congrArg Prod.snd hp)⟩
    · right
      exact ⟨hpos1.mp hp1, hpos2.mp hp2, hT1.mp hT1m, hT2.mp hT2m⟩
  · rintro (⟨rfl, rfl⟩ | ⟨ha0, hb0, haT, hbT⟩)
    · refine ⟨?_, ?_, Or.inl rfl⟩ <;> exact Nat.zero_le _
    · refine ⟨min_le_right _ _, min_le_right _ _, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · exact hpos1.mpr ha0
      · exact hpos2.mpr hb0
      · exact hT1.mpr haT
      · exact hT2.mpr hbT

/-- First projection count of the fiber product equals `|L(T1)|`. -/
lemma fiberProduct_l1 (T1 T2 : NumericalSemigroup.NS) :
    (fiberProduct T1 T2).l1 = T1.L.card := by
  classical
  unfold GoodSemigroup.l1
  simp only [fiberProduct_c1, fiberProduct_c2]
  change ((Finset.range T1.conductor).filter
      (fun a => ∃ b, b ≤ T2.conductor ∧ (a, b) ∈ fiberSmall T1 T2)).card = T1.L.card
  have hset : (Finset.range T1.conductor).filter
      (fun a => ∃ b, b ≤ T2.conductor ∧ (a, b) ∈ fiberSmall T1 T2) = T1.L := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, T1.mem_L]
    constructor
    · rintro ⟨halt, b, hble, hmem⟩
      rw [mem_fiberSmall_iff] at hmem
      rcases hmem with ⟨_, _, hcase⟩
      refine ⟨?_, halt⟩
      rcases hcase with h0 | ⟨ha0, _, haT, _⟩
      · have : a = 0 := congrArg Prod.fst h0
        rw [this]; exact T1.zero_mem
      · exact haT
    · rintro ⟨haT, halt⟩
      refine ⟨halt, ?_⟩
      by_cases ha0 : a = 0
      · refine ⟨0, Nat.zero_le _, ?_⟩
        rw [ha0]
        exact (mem_fiberSmall_iff).2 ⟨Nat.zero_le _, Nat.zero_le _, Or.inl rfl⟩
      · have hpos : 0 < a := Nat.pos_of_ne_zero ha0
        refine ⟨T2.conductor, le_refl _, ?_⟩
        exact fiberSmall_of_pos hpos T2.conductor_pos haT T2.conductor_mem
          (le_of_lt halt) (le_refl _)
  rw [hset]

/-- Second projection count of the fiber product equals `|L(T2)| - 1`. -/
lemma fiberProduct_l2 (T1 T2 : NumericalSemigroup.NS) :
    (fiberProduct T1 T2).l2 = T2.L.card - 1 := by
  classical
  unfold GoodSemigroup.l2
  simp only [fiberProduct_c1, fiberProduct_c2]
  change ((Finset.range T2.conductor).filter
      (fun b => (T1.conductor, b) ∈ fiberSmall T1 T2)).card = T2.L.card - 1
  have hset : (Finset.range T2.conductor).filter
      (fun b => (T1.conductor, b) ∈ fiberSmall T1 T2) = T2.L.erase 0 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, T2.mem_L]
    constructor
    · rintro ⟨hblt, hmem⟩
      rw [mem_fiberSmall_iff] at hmem
      rcases hmem with ⟨_, _, hcase⟩
      rcases hcase with h0 | ⟨_, hb0, _, hbT⟩
      · have hc1 : T1.conductor = 0 := congrArg Prod.fst h0
        have := T1.conductor_pos; omega
      · exact ⟨Nat.pos_iff_ne_zero.mp hb0, hbT, hblt⟩
    · rintro ⟨hbne, hbT, hblt⟩
      have hbpos : 0 < b := Nat.pos_of_ne_zero hbne
      refine ⟨hblt, ?_⟩
      exact fiberSmall_of_pos T1.conductor_pos hbpos T1.conductor_mem hbT
        (le_refl _) (le_of_lt hblt)
  rw [hset]
  have h0mem : (0 : ℕ) ∈ T2.L := NS_zero_mem_L T2
  rw [Finset.card_erase_of_mem h0mem]

/-- Length of the fiber-product value semigroup: `n₁ + n₂ - 1`. -/
lemma fiberProduct_length (T1 T2 : NumericalSemigroup.NS) :
    (fiberProduct T1 T2).length = T1.L.card + T2.L.card - 1 := by
  unfold GoodSemigroup.length
  rw [fiberProduct_l1, fiberProduct_l2]
  have h0 : (0 : ℕ) ∈ T2.L := NS_zero_mem_L T2
  have hpos : 0 < T2.L.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- Genus of the fiber-product value semigroup: `g₁ + g₂ + 1`. -/
lemma fiberProduct_genus (T1 T2 : NumericalSemigroup.NS) :
    (fiberProduct T1 T2).genus = T1.genus + T2.genus + 1 := by
  unfold GoodSemigroup.genus GoodSemigroup.cS
  simp only [fiberProduct_c1, fiberProduct_c2]
  rw [fiberProduct_length]
  have h1 := NS_genus_add_L_card T1
  have h2 := NS_genus_add_L_card T2
  have h0 : (0 : ℕ) ∈ T2.L := NS_zero_mem_L T2
  have hpos : 0 < T2.L.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

end Wilf28
