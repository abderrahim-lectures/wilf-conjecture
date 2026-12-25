import NumericalSemigroup.Paper28AmfRefute

/-!
# Paper 28, Theorem `thm:amfrefute`: concrete semigroups and final statement

Concrete finite semigroups `⟨3,4⟩`, `⟨4,7,9,10⟩` and the assembly of
`thm:amfrefute` from the general ordinary-semigroup lemmas in
`Paper28_AmfRefute.lean`.
-/

namespace Paper28
namespace AmfRefute

open NumericalSemigroup
attribute [local instance] Classical.propDecidable

lemma mem_gapModule {Γ : NS} {g x : ℕ} :
    x ∈ gapModule Γ g ↔ x ∈ Γ ∨ ∃ y : ℕ, y ∈ Γ ∧ x = g + y := by
  unfold gapModule
  rfl

/-- If `Δ = F ∪ [C,∞)` with `F ⊆ [0,C)`, then `c(Δ)=C`,
`δ(Δ)=|F|`, and `W(Δ)=2|F|-C`. -/
lemma Wgap_of_finset {Γ : NS} {g C : ℕ} {F : Finset ℕ}
    (hΔ : gapModule Γ g = {x : ℕ | x ∈ F ∨ C ≤ x})
    (hF : ∀ x ∈ F, x < C) (hprevF : C = 0 ∨ C - 1 ∉ F) :
    Wgap Γ g = 2 * (F.card : ℤ) - (C : ℤ) := by
  set Δ := gapModule Γ g
  have hc : smConductor Δ = C := by
    apply smConductor_eq
    · intro n hn
      rw [hΔ]
      exact Or.inr hn
    · by_cases h0 : C = 0
      · left; exact h0
      · right
        rw [hΔ]
        intro hmem
        rcases hmem with hFmem | htail
        · rcases hprevF with h0F | hnotF
          · omega
          · exact hnotF hFmem
        · omega
  have hδ : smDelta Δ = F.card := by
    unfold smDelta
    rw [hc]
    have hfilter : (Finset.range C).filter (fun n => n ∈ Δ) = F := by
      apply Finset.ext
      intro n
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [hΔ]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hlt, hFmem | htail⟩
        · exact hFmem
        · omega
      · intro hnF
        exact ⟨hF n hnF, Or.inl hnF⟩
    rw [hfilter]
  unfold Wgap
  rw [hc, hδ]

/-! ## `⟨3,4⟩ = {0,3,4} ∪ [6,∞)` -/

def ns34 : NS where
  carrier := {n : ℕ | n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n}
  zero_mem := Or.inl rfl
  add_mem := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · have ha3 : 3 ≤ a := by
          rcases ha with rfl | rfl | rfl | ha <;> omega
        have hb3 : 3 ≤ b := by
          rcases hb with rfl | rfl | rfl | hb <;> omega
        exact Or.inr (Or.inr (Or.inr (by omega)))
  finite_compl := by
    apply Set.Finite.subset (s := Set.Iio 6) (Set.finite_lt_nat 6)
    intro n hn
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hn ⊢
    have h6 : ¬ 6 ≤ n := fun h => hn (Or.inr (Or.inr (Or.inr h)))
    omega
  exists_gap := by
    refine ⟨1, ?_⟩
    simp only [Set.mem_ofPred_eq]
    omega

lemma mem_ns34 {n : ℕ} : n ∈ ns34 ↔ n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n := by
  change n ∈ ns34.carrier ↔ n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n
  rfl

lemma ns34_zero : (0 : ℕ) ∈ ns34 := by rw [mem_ns34]; exact Or.inl rfl
lemma ns34_three : (3 : ℕ) ∈ ns34 := by rw [mem_ns34]; exact Or.inr (Or.inl rfl)
lemma ns34_four : (4 : ℕ) ∈ ns34 := by rw [mem_ns34]; exact Or.inr (Or.inr (Or.inl rfl))

lemma ns34_mult : ns34.mult = 3 := by
  apply le_antisymm
  · refine NS.mult_le (S := ns34) ns34_three (by omega)
  · have hpos : 0 < ns34.mult := ns34.mult_pos
    have hmem : ns34.mult ∈ ns34 := ns34.mult_mem
    rw [mem_ns34] at hmem
    rcases hmem with h | h | h | h <;> omega

lemma ns34_conductor : ns34.conductor = 6 := by
  have hgap : 5 ∉ ns34 := by rw [mem_ns34]; omega
  have hle : 5 ≤ ns34.frob := ns34.le_frob hgap
  have hge : ns34.frob ≤ 5 := by
    unfold NS.frob
    apply Finset.max'_le
    intro n hn
    have hngap : n ∉ ns34 := (ns34.mem_gapsFinset).1 hn
    rw [mem_ns34] at hngap
    omega
  have hfrob : ns34.frob = 5 := le_antisymm hge hle
  unfold NS.conductor
  omega

lemma ns34_L : ns34.L = {0, 3, 4} := by
  apply Finset.ext
  intro n
  rw [NS.mem_L, ns34_conductor, mem_ns34]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma ns34_embeddingDim : ns34.embeddingDim = 2 := by
  unfold NS.embeddingDim
  have hprim : ns34.primitives = {3, 4} := by
    apply Finset.ext
    intro x
    rw [NS.mem_primitives]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hxS := hx.1
      have hxpos := hx.2.1
      rw [mem_ns34] at hxS
      rcases hxS with rfl | rfl | rfl | h6
      · omega
      · left; rfl
      · right; rfl
      · exfalso
        by_cases hx8 : x = 8
        · subst hx8
          exact hx.2.2 4 4 ns34_four ns34_four (by omega) (by omega) rfl
        · have hxmS : x - 3 ∈ ns34 := by rw [mem_ns34]; omega
          exact hx.2.2 3 (x - 3) ns34_three hxmS (by omega) (by omega) (by omega)
    · rintro (rfl | rfl)
      · refine ⟨ns34_three, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsum
        rw [mem_ns34] at hy hz
        rcases hy with rfl | rfl | rfl | hy6 <;> rcases hz with rfl | rfl | rfl | hz6 <;> omega
      · refine ⟨ns34_four, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsum
        rw [mem_ns34] at hy hz
        rcases hy with rfl | rfl | rfl | hy6 <;> rcases hz with rfl | rfl | rfl | hz6 <;> omega
  rw [hprim]
  decide

lemma ns34_WGamma : WGamma ns34 ns34.embeddingDim = 0 := by
  rw [ns34_embeddingDim]
  unfold WGamma
  rw [ns34_L, ns34_conductor]
  norm_num

lemma gapModule_ns34_five :
    gapModule ns34 5 = {x : ℕ | x = 0 ∨ 3 ≤ x} := by
  apply Set.ext
  intro x
  change (x ∈ gapModule ns34 5) ↔ (x = 0 ∨ 3 ≤ x)
  rw [mem_gapModule]
  constructor
  · rintro (hx | ⟨y, hy, hxy⟩)
    · rw [mem_ns34] at hx; omega
    · rw [mem_ns34] at hy
      rcases hy with rfl | rfl | rfl | hy6 <;> omega
  · intro hx
    rcases hx with rfl | h3
    · exact Or.inl ns34_zero
    · have hcases : x = 3 ∨ x = 4 ∨ x = 5 ∨ 6 ≤ x := by omega
      rcases hcases with rfl | rfl | rfl | h6
      · exact Or.inl ns34_three
      · exact Or.inl ns34_four
      · exact Or.inr ⟨0, ns34_zero, by omega⟩
      · exact Or.inl (by rw [mem_ns34]; right; right; right; exact h6)

lemma ns34_Wgap_five : Wgap ns34 5 = -1 := by
  have hΔ : gapModule ns34 5 = {x : ℕ | x ∈ ({0} : Finset ℕ) ∨ 3 ≤ x} := by
    apply Set.ext; intro x
    rw [gapModule_ns34_five]
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton]
  have h := Wgap_of_finset (Γ := ns34) (g := 5) (C := 3) (F := {0}) hΔ
    (by intro x hx; simp at hx; omega)
    (by right; simp)
  rw [h]
  decide

/-! ## `⟨4,7,9,10⟩ = {0,4} ∪ [7,∞)` -/

def ns47910 : NS where
  carrier := {n : ℕ | n = 0 ∨ n = 4 ∨ 7 ≤ n}
  zero_mem := Or.inl rfl
  add_mem := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · have ha4 : 4 ≤ a := by rcases ha with rfl | rfl | ha <;> omega
        have hb4 : 4 ≤ b := by rcases hb with rfl | rfl | hb <;> omega
        exact Or.inr (Or.inr (by omega))
  finite_compl := by
    apply Set.Finite.subset (s := Set.Iio 7) (Set.finite_lt_nat 7)
    intro n hn
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hn ⊢
    have h7 : ¬ 7 ≤ n := fun h => hn (Or.inr (Or.inr h))
    omega
  exists_gap := by
    refine ⟨1, ?_⟩
    simp only [Set.mem_ofPred_eq]
    omega

lemma mem_ns47910 {n : ℕ} :
    n ∈ ns47910 ↔ n = 0 ∨ n = 4 ∨ 7 ≤ n := by
  change n ∈ ns47910.carrier ↔ n = 0 ∨ n = 4 ∨ 7 ≤ n
  rfl

lemma ns47910_zero : (0 : ℕ) ∈ ns47910 := by rw [mem_ns47910]; exact Or.inl rfl
lemma ns47910_four : (4 : ℕ) ∈ ns47910 := by rw [mem_ns47910]; exact Or.inr (Or.inl rfl)

lemma ns47910_mult : ns47910.mult = 4 := by
  apply le_antisymm
  · refine NS.mult_le (S := ns47910) ns47910_four (by omega)
  · have hpos : 0 < ns47910.mult := ns47910.mult_pos
    have hmem : ns47910.mult ∈ ns47910 := ns47910.mult_mem
    rw [mem_ns47910] at hmem
    rcases hmem with h | h | h <;> omega

lemma ns47910_conductor : ns47910.conductor = 7 := by
  have hgap : 6 ∉ ns47910 := by rw [mem_ns47910]; omega
  have hle : 6 ≤ ns47910.frob := ns47910.le_frob hgap
  have hge : ns47910.frob ≤ 6 := by
    unfold NS.frob
    apply Finset.max'_le
    intro n hn
    have hngap : n ∉ ns47910 := (ns47910.mem_gapsFinset).1 hn
    rw [mem_ns47910] at hngap
    omega
  have hfrob : ns47910.frob = 6 := le_antisymm hge hle
  unfold NS.conductor
  omega

lemma ns47910_L : ns47910.L = {0, 4} := by
  apply Finset.ext
  intro n
  rw [NS.mem_L, ns47910_conductor, mem_ns47910]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma ns47910_embeddingDim : ns47910.embeddingDim = 4 := by
  unfold NS.embeddingDim
  have hprim : ns47910.primitives = {4, 7, 9, 10} := by
    apply Finset.ext
    intro x
    rw [NS.mem_primitives]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hxS := hx.1
      have hxpos := hx.2.1
      rw [mem_ns47910] at hxS
      rcases hxS with rfl | rfl | h7
      · omega
      · left; rfl
      · by_cases hx7 : x = 7
        · subst hx7; right; left; rfl
        · by_cases hx8 : x = 8
          · subst hx8
            exact (hx.2.2 4 4 ns47910_four ns47910_four (by omega) (by omega) rfl).elim
          · by_cases hx9 : x = 9
            · subst hx9; right; right; left; rfl
            · by_cases hx10 : x = 10
              · subst hx10; right; right; right; rfl
              · exfalso
                have hge11 : 11 ≤ x := by omega
                have hxmS : x - 4 ∈ ns47910 := by
                  rw [mem_ns47910]; right; right; omega
                have hdecomp : x = 4 + (x - 4) := by omega
                exact hx.2.2 4 (x - 4) ns47910_four hxmS (by omega) (by omega) hdecomp
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine ⟨ns47910_four, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsum
        rw [mem_ns47910] at hy hz
        rcases hy with rfl | rfl | hy7 <;> rcases hz with rfl | rfl | hz7 <;> omega
      · refine ⟨by rw [mem_ns47910]; right; right; omega, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsum
        rw [mem_ns47910] at hy hz
        rcases hy with rfl | rfl | hy7 <;> rcases hz with rfl | rfl | hz7 <;> omega
      · refine ⟨by rw [mem_ns47910]; right; right; omega, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsum
        rw [mem_ns47910] at hy hz
        rcases hy with rfl | rfl | hy7 <;> rcases hz with rfl | rfl | hz7 <;> omega
      · refine ⟨by rw [mem_ns47910]; right; right; omega, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsum
        rw [mem_ns47910] at hy hz
        rcases hy with rfl | rfl | hy7 <;> rcases hz with rfl | rfl | hz7 <;> omega
  rw [hprim]
  decide

lemma ns47910_WGamma : WGamma ns47910 ns47910.embeddingDim = 1 := by
  rw [ns47910_embeddingDim]
  unfold WGamma
  rw [ns47910_L, ns47910_conductor]
  norm_num

lemma gapModule_ns47910_mem (g x : ℕ) :
    x ∈ gapModule ns47910 g ↔ x ∈ ns47910 ∨ x = g ∨ x = g + 4 := by
  rw [mem_gapModule, mem_ns47910]
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact Or.inl hx
    · rcases hy with rfl | rfl | hy7
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · left; omega
  · rintro (hx | rfl | rfl)
    · exact Or.inl hx
    · exact Or.inr ⟨0, Or.inl rfl, by omega⟩
    · exact Or.inr ⟨4, Or.inr (Or.inl rfl), by omega⟩

/-- The exact `W(g)` value for every gap of `⟨4,7,9,10⟩`. -/
lemma ns47910_gap_Wgap :
    Wgap ns47910 1 = 1 ∧ Wgap ns47910 2 = 0 ∧
    Wgap ns47910 3 = -1 ∧ Wgap ns47910 5 = -1 ∧
    Wgap ns47910 6 = -2 := by
  have h1 : gapModule ns47910 1 =
      {x : ℕ | x ∈ ({0, 1, 4, 5} : Finset ℕ) ∨ 7 ≤ x} := by
    apply Set.ext; intro x
    rw [gapModule_ns47910_mem]
    simp only [Set.mem_ofPred_eq, mem_ns47910, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : gapModule ns47910 2 =
      {x : ℕ | x ∈ ({0, 2, 4} : Finset ℕ) ∨ 6 ≤ x} := by
    apply Set.ext; intro x
    rw [gapModule_ns47910_mem]
    simp only [Set.mem_ofPred_eq, mem_ns47910, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h3 : gapModule ns47910 3 =
      {x : ℕ | x ∈ ({0, 3, 4} : Finset ℕ) ∨ 7 ≤ x} := by
    apply Set.ext; intro x
    rw [gapModule_ns47910_mem]
    simp only [Set.mem_ofPred_eq, mem_ns47910, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h5 : gapModule ns47910 5 =
      {x : ℕ | x ∈ ({0, 4, 5} : Finset ℕ) ∨ 7 ≤ x} := by
    apply Set.ext; intro x
    rw [gapModule_ns47910_mem]
    simp only [Set.mem_ofPred_eq, mem_ns47910, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h6 : gapModule ns47910 6 =
      {x : ℕ | x ∈ ({0, 4} : Finset ℕ) ∨ 6 ≤ x} := by
    apply Set.ext; intro x
    rw [gapModule_ns47910_mem]
    simp only [Set.mem_ofPred_eq, mem_ns47910, Finset.mem_insert, Finset.mem_singleton]
    omega
  have v1 := Wgap_of_finset (Γ := ns47910) (g := 1) (C := 7) (F := {0, 1, 4, 5}) h1
    (by intro x hx; simp at hx; omega) (by right; decide)
  have v2 := Wgap_of_finset (Γ := ns47910) (g := 2) (C := 6) (F := {0, 2, 4}) h2
    (by intro x hx; simp at hx; omega) (by right; decide)
  have v3 := Wgap_of_finset (Γ := ns47910) (g := 3) (C := 7) (F := {0, 3, 4}) h3
    (by intro x hx; simp at hx; omega) (by right; decide)
  have v5 := Wgap_of_finset (Γ := ns47910) (g := 5) (C := 7) (F := {0, 4, 5}) h5
    (by intro x hx; simp at hx; omega) (by right; decide)
  have v6 := Wgap_of_finset (Γ := ns47910) (g := 6) (C := 6) (F := {0, 4}) h6
    (by intro x hx; simp at hx; omega) (by right; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [v1]; decide
  · rw [v2]; decide
  · rw [v3]; decide
  · rw [v5]; decide
  · rw [v6]; decide

/-- Every gap of `⟨4,7,9,10⟩` is one of `1,2,3,5,6`, so all `W(g)` are `≥ -2`. -/
lemma ns47910_gap_values :
    (∀ g, g ∉ ns47910 → -2 ≤ Wgap ns47910 g) ∧
    (∃ g, g ∉ ns47910 ∧ Wgap ns47910 g = -2) := by
  have hgap_iff : ∀ g : ℕ, g ∉ ns47910 ↔ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 := by
    intro g; rw [mem_ns47910]; omega
  constructor
  · intro g hg
    have h := (hgap_iff g).1 hg
    rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [ns47910_gap_Wgap.1]; norm_num
    · rw [ns47910_gap_Wgap.2.1]; norm_num
    · rw [ns47910_gap_Wgap.2.2.1]; norm_num
    · rw [ns47910_gap_Wgap.2.2.2.1]; norm_num
    · rw [ns47910_gap_Wgap.2.2.2.2]
  · refine ⟨6, ?_, ns47910_gap_Wgap.2.2.2.2⟩
    rw [mem_ns47910]; omega

/-! ## Final statement of Theorem `thm:amfrefute` -/

/-- **Theorem `thm:amfrefute`** (Paper 28).  Both formulations of the
Almirón–Moyano-Fernández bound conjecture are false:
`Γ = ⟨3,4⟩` has `e = 2`, `W_Γ(e) = 0` and gap `5` gives `W(5) = -1`;
`Γ = ⟨4,7,9,10⟩` has `W_Γ(e) = 1` and `min_g W(g) = -2` (at `g = 6`);
for every `m ≥ 5`, `Γ_m = {0} ∪ [m,∞)` has `W_Γ(e) = 0`,
`min_g W(g) = 3 - m` and `max_g W(g) = 4 - m`. -/
theorem amfRefute :
    (ns34.embeddingDim = 2 ∧ WGamma ns34 ns34.embeddingDim = 0 ∧
      5 ∉ ns34 ∧ Wgap ns34 5 = -1) ∧
    (ns47910.embeddingDim = 4 ∧ WGamma ns47910 ns47910.embeddingDim = 1 ∧
      6 ∉ ns47910 ∧ Wgap ns47910 6 = -2 ∧
      (∀ g, g ∉ ns47910 → -2 ≤ Wgap ns47910 g)) ∧
    (∀ m : ℕ, ∀ hm5 : 5 ≤ m,
      let G := ordinaryNS m (Nat.le_trans (by norm_num : 2 ≤ 5) hm5)
      G.embeddingDim = m ∧ WGamma G G.embeddingDim = 0 ∧
      (∀ g, g ∉ G → 3 - (m : ℤ) ≤ Wgap G g ∧ Wgap G g ≤ 4 - (m : ℤ)) ∧
      (∃ g, g ∉ G ∧ Wgap G g = 3 - (m : ℤ)) ∧
      (∃ g, g ∉ G ∧ Wgap G g = 4 - (m : ℤ))) := by
  have h34_5 : 5 ∉ ns34 := by rw [mem_ns34]; omega
  have h479_6 : 6 ∉ ns47910 := by rw [mem_ns47910]; omega
  refine ⟨⟨ns34_embeddingDim, ns34_WGamma, h34_5, ns34_Wgap_five⟩,
          ⟨ns47910_embeddingDim, ns47910_WGamma, h479_6,
           ns47910_gap_Wgap.2.2.2.2, ns47910_gap_values.1⟩, ?_⟩
  intro m hm5
  dsimp only
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  change (ordinaryNS m hm2).embeddingDim = m ∧
    WGamma (ordinaryNS m hm2) (ordinaryNS m hm2).embeddingDim = 0 ∧
    (∀ g, g ∉ ordinaryNS m hm2 →
      3 - (m : ℤ) ≤ Wgap (ordinaryNS m hm2) g ∧
        Wgap (ordinaryNS m hm2) g ≤ 4 - (m : ℤ)) ∧
    (∃ g, g ∉ ordinaryNS m hm2 ∧
      Wgap (ordinaryNS m hm2) g = 3 - (m : ℤ)) ∧
    (∃ g, g ∉ ordinaryNS m hm2 ∧
      Wgap (ordinaryNS m hm2) g = 4 - (m : ℤ))
  refine ⟨ordinaryNS_embeddingDim m hm2, ?_, ?_,
    (ordinaryNS_min_Wgap m hm3).2, (ordinaryNS_max_Wgap m hm3).2⟩
  · unfold WGamma
    rw [ordinaryNS_embeddingDim m hm2, ordinaryNS_L_card m hm2,
      ordinaryNS_conductor m hm2]
    norm_num
  · intro g hg
    exact ⟨(ordinaryNS_min_Wgap m hm3).1 g hg, (ordinaryNS_max_Wgap m hm3).1 g hg⟩

end AmfRefute
end Paper28
