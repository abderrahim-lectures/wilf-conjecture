import NumericalSemigroup.Basic

/-!
# Paper 28 (`papers/wilf-cross-domain-obstructions.tex`), Theorem `thm:amfrefute`

This module is member m6's kernel-checked formalization of the semimodule
counterexamples of Theorem `thm:amfrefute` (and the definitions needed to state
it faithfully).  We work over `NumericalSemigroup.NS` from
`lean/NumericalSemigroup/Basic.lean`.

Main notions introduced here:

* `smConductor Δ` and `smDelta Δ` for the conductor and length (number of
  elements below the conductor) of a Γ-semimodule `Δ ⊆ ℕ`.
* `gapModule Γ g = Γ ∪ (g + Γ)` for a gap `g` of `Γ`.
* `WGamma Γ k = k δ(Γ) - c(Γ)` and `Wgap Γ g = 2 δ(Δ_g) - c(Δ_g)`.

The theorem `amfRefute` records all assertions of `thm:amfrefute`:
`Γ = <3,4>`, `Γ = <4,7,9,10>`, and the infinite family
`Γ_m = {0} ∪ [m,∞)`, `m ≥ 5`.
-/

namespace Paper28
namespace AmfRefute

open NumericalSemigroup

attribute [local instance] Classical.propDecidable

/-! ## Semimodules over a numerical semigroup -/

/-- A `Γ`-semimodule in `ℕ` (the paper allows `Δ ⊆ ℤ` bounded below; all
semimodules used in Theorem `thm:amfrefute` are contained in `ℕ`). -/
def IsSemimodule (Γ : NS) (Δ : Set ℕ) : Prop :=
  Δ.Nonempty ∧ (∃ B : ℕ, ∀ x ∈ Δ, B ≤ x) ∧
    (∀ x ∈ Δ, ∀ g, g ∈ Γ → x + g ∈ Δ)

/-- The conductor `c(Δ)` of a set `Δ ⊆ ℕ`: the least `C` such that every
integer `≥ C` lies in `Δ` (defined as `0` if no such `C` exists). -/
noncomputable def smConductor (Δ : Set ℕ) : ℕ :=
  if h : ∃ C : ℕ, ∀ n : ℕ, C ≤ n → n ∈ Δ then Nat.find h else 0

lemma smConductor_eq {Δ : Set ℕ} {C : ℕ}
    (hC : ∀ n : ℕ, C ≤ n → n ∈ Δ)
    (hprev : C = 0 ∨ C - 1 ∉ Δ) :
    smConductor Δ = C := by
  have hex : ∃ C : ℕ, ∀ n : ℕ, C ≤ n → n ∈ Δ := ⟨C, hC⟩
  unfold smConductor
  rw [dif_pos hex]
  rw [Nat.find_eq_iff hex]
  refine ⟨hC, ?_⟩
  intro n hn hprop
  rcases hprev with h0 | hnot
  · omega
  · have hle : n ≤ C - 1 := by omega
    exact hnot (hprop (C - 1) hle)

lemma smConductor_le_of_mem {Δ : Set ℕ} {C : ℕ}
    (hex : ∃ C : ℕ, ∀ n : ℕ, C ≤ n → n ∈ Δ) :
    ∀ n : ℕ, smConductor Δ ≤ n → n ∈ Δ := by
  unfold smConductor
  rw [dif_pos hex]
  intro n hn
  exact Nat.find_spec hex n hn

/-- Length `δ(Δ) = |Δ ∩ [0,c(Δ))|` of a semimodule. -/
noncomputable def smDelta (Δ : Set ℕ) : ℕ :=
  ((Finset.range (smConductor Δ)).filter (fun n => n ∈ Δ)).card

/-- `W_Δ(k) = k δ(Δ) - c(Δ)` as an integer. -/
noncomputable def Wsemimod (Δ : Set ℕ) (k : ℕ) : ℤ :=
  (k : ℤ) * (smDelta Δ : ℤ) - (smConductor Δ : ℤ)

/-- The semigroup Wilf function `W_Γ(k) = k δ(Γ) - c(Γ)`, where
`δ(Γ) = |L(Γ)|`. -/
noncomputable def WGamma (Γ : NS) (k : ℕ) : ℤ :=
  (k : ℤ) * (Γ.L.card : ℤ) - (Γ.conductor : ℤ)

/-- The gap semimodule `Δ_g = Γ ∪ (g + Γ)`. -/
def gapModule (Γ : NS) (g : ℕ) : Set ℕ :=
  {x : ℕ | x ∈ Γ ∨ ∃ y ∈ Γ, x = g + y}

lemma gapModule_isSemimodule (Γ : NS) (g : ℕ) :
    IsSemimodule Γ (gapModule Γ g) := by
  refine ⟨⟨0, Or.inl Γ.zero_mem⟩, ⟨0, fun x _ => Nat.zero_le x⟩, ?_⟩
  intro x hx s hs
  rcases hx with hxΓ | ⟨y, hy, rfl⟩
  · exact Or.inl (Γ.add_mem hxΓ hs)
  · exact Or.inr ⟨y + s, Γ.add_mem hy hs, by omega⟩

/-- The paper's `W(g) = 2 δ(Δ_g) - c(Δ_g)`. -/
noncomputable def Wgap (Γ : NS) (g : ℕ) : ℤ :=
  2 * (smDelta (gapModule Γ g) : ℤ) - (smConductor (gapModule Γ g) : ℤ)

/-! ## The ordinary semigroup `Γ_m = {0} ∪ [m,∞)` -/

/-- Carrier of the ordinary semigroup `{0} ∪ [m,∞)`. -/
def ordinaryCarrier (m : ℕ) : Set ℕ := {n : ℕ | n = 0 ∨ m ≤ n}

lemma ordinaryCarrier_add {m a b : ℕ}
    (ha : a ∈ ordinaryCarrier m) (hb : b ∈ ordinaryCarrier m) :
    a + b ∈ ordinaryCarrier m := by
  rcases ha with rfl | ha
  · simpa using hb
  · exact Or.inr (by omega)

def ordinaryNS (m : ℕ) (hm : 2 ≤ m) : NS where
  carrier := ordinaryCarrier m
  zero_mem := Or.inl rfl
  add_mem := ordinaryCarrier_add
  finite_compl := by
    apply Set.Finite.subset (s := Set.Iio m) (Set.finite_lt_nat m)
    intro n hn
    simp only [ordinaryCarrier, Set.mem_setOf_eq, Set.mem_Iio] at hn ⊢
    by_contra h
    exact hn (Or.inr (Nat.le_of_not_gt h))
  exists_gap := by
    refine ⟨1, ?_⟩
    simp only [ordinaryCarrier, Set.mem_setOf_eq]
    omega

lemma mem_ordinaryNS {m : ℕ} {hm : 2 ≤ m} {n : ℕ} :
    n ∈ ordinaryNS m hm ↔ n = 0 ∨ m ≤ n := Iff.rfl

lemma ordinaryNS_mult (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).mult = m := by
  apply le_antisymm
  · apply NS.mult_le (S := ordinaryNS m hm)
    · exact Or.inr (le_refl m)
    · omega
  · have hpos : 0 < (ordinaryNS m hm).mult := (ordinaryNS m hm).mult_pos
    have hmem : (ordinaryNS m hm).mult ∈ ordinaryNS m hm :=
      (ordinaryNS m hm).mult_mem
    rw [mem_ordinaryNS] at hmem
    rcases hmem with h0 | hge
    · omega
    · exact hge

lemma ordinaryNS_conductor (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).conductor = m := by
  set S := ordinaryNS m hm
  have hgap : m - 1 ∉ S := by
    rw [mem_ordinaryNS]
    omega
  have hle : m - 1 ≤ S.frob := S.le_frob hgap
  have hge : S.frob ≤ m - 1 := by
    unfold NS.frob
    apply Finset.max'_le
    intro n hn
    have hngap : n ∉ S := (S.mem_gapsFinset).1 hn
    rw [mem_ordinaryNS] at hngap
    push_neg at hngap
    omega
  unfold NS.conductor
  have hfrob : S.frob = m - 1 := le_antisymm hge hle
  omega

lemma ordinaryNS_L (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).L = {0} := by
  set S := ordinaryNS m hm
  apply Finset.ext
  intro n
  rw [NS.mem_L, ordinaryNS_conductor]
  constructor
  · rintro ⟨hn, hlt⟩
    rw [mem_ordinaryNS] at hn
    rcases hn with h0 | hge
    · simp [h0]
    · omega
  · intro hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    exact ⟨Or.inl rfl, by omega⟩

lemma ordinaryNS_L_card (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).L.card = 1 := by
  rw [ordinaryNS_L]
  simp

lemma ordinaryNS_primitives (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).primitives = Finset.Ico m (2 * m) := by
  set S := ordinaryNS m hm
  apply Finset.ext
  intro x
  rw [NS.mem_primitives]
  constructor
  · intro hx
    have hxS : x ∈ S := hx.1
    have hxpos : 0 < x := hx.2.1
    rw [mem_ordinaryNS] at hxS
    rcases hxS with h0 | hge
    · omega
    · apply Finset.mem_Ico.mpr
      constructor
      · exact hge
      · by_contra hlt
        have h2m : 2 * m ≤ x := Nat.le_of_not_gt hlt
        have hxm : x - m ∈ S := by
          rw [mem_ordinaryNS]
          right
          omega
        have hdecomp : x = m + (x - m) := by omega
        exact hx.2.2 m (x - m) (Or.inr (le_refl m)) hxm (by omega) (by omega) hdecomp
  · intro hx
    rw [Finset.mem_Ico] at hx
    refine ⟨Or.inr hx.1, by omega, ?_⟩
    intro y z hyS hzS _ _ hsum
    rw [mem_ordinaryNS] at hyS hzS
    rcases hyS with rfl | hy
    · omega
    · rcases hzS with rfl | hz <;> omega

lemma ordinaryNS_embeddingDim (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryNS m hm).embeddingDim = m := by
  unfold NS.embeddingDim
  rw [ordinaryNS_primitives]
  rw [Nat.card_Ico]
  omega

/-! ## Gaps and gap modules of the ordinary semigroup -/

lemma ordinaryNS_gap_iff (m : ℕ) (hm : 2 ≤ m) {g : ℕ} :
    g ∉ ordinaryNS m hm ↔ 1 ≤ g ∧ g < m := by
  rw [mem_ordinaryNS]
  omega

/-- Membership in the gap semimodule of the ordinary semigroup. -/
lemma mem_gapModule_ordinary (m : ℕ) (hm : 2 ≤ m) {g x : ℕ}
    (hg1 : 1 ≤ g) (hgm : g < m) :
    x ∈ gapModule (ordinaryNS m hm) g ↔
      (x = 0 ∨ m ≤ x) ∨ (∃ y : ℕ, (y = 0 ∨ m ≤ y) ∧ x = g + y) := by
  rfl

lemma gapModule_ordinary_low (m : ℕ) (hm : 2 ≤ m) {g : ℕ}
    (hg1 : 1 ≤ g) (hgm : g ≤ m - 2) :
    gapModule (ordinaryNS m hm) g = {x : ℕ | x = 0 ∨ x = g ∨ m ≤ x} := by
  apply Set.ext
  intro x
  rw [mem_gapModule_ordinary m hm hg1 (by omega)]
  constructor
  · intro h
    rcases h with h | ⟨y, hy, rfl⟩
    · rcases h with rfl | hge; · exact Or.inl rfl
      · exact Or.inr (Or.inr hge)
    · rcases hy with rfl | hge
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by omega))
  · intro h
    rcases h with rfl | rfl | hge
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨0, Or.inl rfl, rfl⟩
    · exact Or.inl (Or.inr hge)

lemma gapModule_ordinary_top (m : ℕ) (hm : 2 ≤ m) (hg : 2 ≤ m) :
    gapModule (ordinaryNS m hm) (m - 1) = {x : ℕ | x = 0 ∨ m - 1 ≤ x} := by
  apply Set.ext
  intro x
  rw [mem_gapModule_ordinary m hm (by omega) (by omega)]
  constructor
  · intro h
    rcases h with h | ⟨y, hy, rfl⟩
    · rcases h with rfl | hge; · exact Or.inl rfl
      · exact Or.inr (by omega)
    · rcases hy with rfl | hge
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  · intro h
    rcases h with rfl | hge
    · exact Or.inl (Or.inl rfl)
    · by_cases hpos : 1 ≤ x - (m - 1)
      · by_cases hlt : x - (m - 1) < m
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr ⟨x - (m - 1), Or.inr (by omega), by omega⟩
      · have hxle : x ≤ m - 1 := by
          have hnotpos : ¬ 0 < x - (m - 1) := by omega
          exact Nat.le_of_sub_eq_zero (Nat.eq_zero_of_not_pos hnotpos)
        have hxeq : x = m - 1 := le_antisymm hxle hge
        exact Or.inr ⟨0, Or.inl rfl, by omega⟩

lemma ordinaryNS_gap_low_values (m : ℕ) (hm : 2 ≤ m) {g : ℕ}
    (hg1 : 1 ≤ g) (hgm : g ≤ m - 2) :
    smConductor (gapModule (ordinaryNS m hm) g) = m ∧
    smDelta (gapModule (ordinaryNS m hm) g) = 2 ∧
    Wgap (ordinaryNS m hm) g = 4 - (m : ℤ) := by
  set Δ := gapModule (ordinaryNS m hm) g
  have hΔ : Δ = {x : ℕ | x = 0 ∨ x = g ∨ m ≤ x} :=
    gapModule_ordinary_low m hm hg1 hgm
  have hc : smConductor Δ = m := by
    apply smConductor_eq
    · intro n hn
      rw [hΔ]
      right; right; exact hn
    · right
      have hnot : m - 1 ∉ Δ := by
        rw [hΔ]
        intro hmem
        rcases hmem with h | h | h
        · omega
        · have hg2 : g + 2 ≤ m := by omega
          omega
        · omega
      simpa using hnot
  have hδ : smDelta Δ = 2 := by
    unfold smDelta
    rw [hc]
    have hf : (Finset.range m).filter (fun n => n ∈ Δ) = {0, g} := by
      apply Finset.ext
      intro n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hΔ]
      constructor
      · rintro ⟨hnlt, rfl | rfl | hge⟩
        · left; rfl
        · right; rfl
        · omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
    rw [hf]
    have hne : (0 : ℕ) ≠ g := by omega
    simp [hne]
  refine ⟨hc, hδ, ?_⟩
  unfold Wgap
  rw [hc, hδ]
  ring

lemma ordinaryNS_gap_top_values (m : ℕ) (hm : 3 ≤ m) :
    smConductor (gapModule (ordinaryNS m (by omega : 2 ≤ m)) (m - 1)) = m - 1 ∧
    smDelta (gapModule (ordinaryNS m (by omega : 2 ≤ m)) (m - 1)) = 1 ∧
    Wgap (ordinaryNS m (by omega : 2 ≤ m)) (m - 1) = 3 - (m : ℤ) := by
  have hm2 : 2 ≤ m := by omega
  set Δ := gapModule (ordinaryNS m hm2) (m - 1)
  have hΔ : Δ = {x : ℕ | x = 0 ∨ m - 1 ≤ x} :=
    gapModule_ordinary_top m hm2 hm2
  have hc : smConductor Δ = m - 1 := by
    apply smConductor_eq
    · intro n hn
      rw [hΔ]
      exact Or.inr hn
    · right
      have hnot : m - 2 ∉ Δ := by
        rw [hΔ]
        intro hmem
        rcases hmem with h | h
        · omega
        · omega
      have hsub : (m - 1) - 1 = m - 2 := by omega
      rw [hsub]
      exact hnot
  have hδ : smDelta Δ = 1 := by
    unfold smDelta
    rw [hc]
    have hf : (Finset.range (m - 1)).filter (fun n => n ∈ Δ) = {0} := by
      apply Finset.ext
      intro n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      rw [hΔ]
      constructor
      · rintro ⟨hnlt, rfl | hge⟩
        · rfl
        · omega
      · rintro rfl
        exact ⟨by omega, Or.inl rfl⟩
    rw [hf]
    simp
  refine ⟨hc, hδ, ?_⟩
  unfold Wgap
  rw [hc, hδ]
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  ring

/-- All values of `W(g)` on gaps of the ordinary semigroup `{0} ∪ [m,∞)`
(for `m ≥ 3`; `m = 2` is the exceptional `Δ_1 = ℕ`). -/
lemma ordinaryNS_Wgap_values (m : ℕ) (hm : 3 ≤ m) {g : ℕ}
    (hg : g ∉ ordinaryNS m (by omega : 2 ≤ m)) :
    (Wgap (ordinaryNS m (by omega : 2 ≤ m)) g = 4 - (m : ℤ) ∧
      3 - (m : ℤ) ≤ Wgap (ordinaryNS m (by omega : 2 ≤ m)) g) ∨
    (Wgap (ordinaryNS m (by omega : 2 ≤ m)) g = 3 - (m : ℤ)) := by
  have hm2 : 2 ≤ m := by omega
  change g ∉ ordinaryNS m hm2 at hg
  change (Wgap (ordinaryNS m hm2) g = 4 - (m : ℤ) ∧
      3 - (m : ℤ) ≤ Wgap (ordinaryNS m hm2) g) ∨
    (Wgap (ordinaryNS m hm2) g = 3 - (m : ℤ))
  have hg' := (ordinaryNS_gap_iff m hm2).1 hg
  by_cases htop : g = m - 1
  · right
    rw [htop]
    exact (ordinaryNS_gap_top_values m hm).2.2
  · left
    have hlow : g ≤ m - 2 := by omega
    have hvals := ordinaryNS_gap_low_values m hm2 hg'.1 hlow
    refine ⟨hvals.2.2, ?_⟩
    rw [hvals.2.2]
    omega

/-- Existence of a gap with value `4 - m` (the gap `1`) for `m ≥ 3`. -/
lemma ordinaryNS_gap_low_witness (m : ℕ) (hm : 3 ≤ m) :
    1 ∉ ordinaryNS m (by omega : 2 ≤ m) ∧
      Wgap (ordinaryNS m (by omega : 2 ≤ m)) 1 = 4 - (m : ℤ) := by
  have hm2 : 2 ≤ m := by omega
  change 1 ∉ ordinaryNS m hm2 ∧ Wgap (ordinaryNS m hm2) 1 = 4 - (m : ℤ)
  constructor
  · rw [mem_ordinaryNS]; omega
  · exact (ordinaryNS_gap_low_values m hm2 (by omega) (by omega)).2.2

/-- The minimum over gaps of `W(g)` for the ordinary semigroup. -/
lemma ordinaryNS_min_Wgap (m : ℕ) (hm : 3 ≤ m) :
    (∀ g, g ∉ ordinaryNS m (by omega : 2 ≤ m) →
      3 - (m : ℤ) ≤ Wgap (ordinaryNS m (by omega : 2 ≤ m)) g) ∧
    (∃ g, g ∉ ordinaryNS m (by omega : 2 ≤ m) ∧
      Wgap (ordinaryNS m (by omega : 2 ≤ m)) g = 3 - (m : ℤ)) := by
  have hm2 : 2 ≤ m := by omega
  change (∀ g, g ∉ ordinaryNS m hm2 → 3 - (m : ℤ) ≤ Wgap (ordinaryNS m hm2) g) ∧
    (∃ g, g ∉ ordinaryNS m hm2 ∧ Wgap (ordinaryNS m hm2) g = 3 - (m : ℤ))
  constructor
  · intro g hg
    rcases ordinaryNS_Wgap_values m hm hg with ⟨_, hle⟩ | heq
    · exact hle
    · rw [heq]
  · refine ⟨m - 1, ?_, ?_⟩
    · rw [mem_ordinaryNS]; omega
    · have htop := (ordinaryNS_gap_top_values m hm).2.2
      change Wgap (ordinaryNS m hm2) (m - 1) = 3 - (m : ℤ)
      exact htop

/-- The maximum over gaps of `W(g)` for the ordinary semigroup `m ≥ 3`. -/
lemma ordinaryNS_max_Wgap (m : ℕ) (hm : 3 ≤ m) :
    (∀ g, g ∉ ordinaryNS m (by omega : 2 ≤ m) →
      Wgap (ordinaryNS m (by omega : 2 ≤ m)) g ≤ 4 - (m : ℤ)) ∧
    (∃ g, g ∉ ordinaryNS m (by omega : 2 ≤ m) ∧
      Wgap (ordinaryNS m (by omega : 2 ≤ m)) g = 4 - (m : ℤ)) := by
  have hm2 : 2 ≤ m := by omega
  change (∀ g, g ∉ ordinaryNS m hm2 → Wgap (ordinaryNS m hm2) g ≤ 4 - (m : ℤ)) ∧
    (∃ g, g ∉ ordinaryNS m hm2 ∧ Wgap (ordinaryNS m hm2) g = 4 - (m : ℤ))
  constructor
  · intro g hg
    rcases ordinaryNS_Wgap_values m hm hg with ⟨heq, _⟩ | heq
    · rw [heq]
    · rw [heq]; omega
  · rcases ordinaryNS_gap_low_witness m hm with ⟨hg, hw⟩
    exact ⟨1, hg, hw⟩

end AmfRefute
end Paper28
