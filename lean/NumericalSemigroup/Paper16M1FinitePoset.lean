import Mathlib

/-!
# Paper 16: finite-poset incidence-algebra core

This file is self-contained.  It uses the integer incidence algebra supplied by
Mathlib and finite sets of pairs/chains for all counting statements.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

/- Finite partial orders have locally finite intervals.  This is deliberately
not a global Mathlib instance, so we enable it locally. -/
attribute [local instance] Fintype.toLocallyFiniteOrder

namespace Paper16.FinitePoset

variable (α : Type*) [Fintype α] [PartialOrder α]

/-- All weakly comparable ordered pairs. -/
noncomputable def comparablePairs : Finset (α × α) := by
  classical
  exact univ.filter fun p => p.1 ≤ p.2

/-- All diagonal pairs. -/
noncomputable def diagonalPairs : Finset (α × α) := by
  classical
  exact univ.image fun x => (x, x)

/-- All strictly comparable ordered pairs. -/
noncomputable def strictComparablePairs : Finset (α × α) := by
  classical
  exact univ.filter fun p => p.1 < p.2

/-- All cover relations. -/
noncomputable def coverRelations : Finset (α × α) := by
  classical
  exact univ.filter fun p => p.1 ⋖ p.2

/-- Comparable pairs on which the integer Möbius function is nonzero. -/
noncomputable def muSupport : Finset (α × α) := by
  classical
  exact (comparablePairs α).filter fun p => IncidenceAlgebra.mu ℤ p.1 p.2 ≠ 0

/-- The paper's `N_μ(Q)`. -/
noncomputable def Nμ : ℕ := (muSupport α).card

/-- The paper's `c_2(Q)`. -/
noncomputable def c2 : ℕ := (strictComparablePairs α).card

/-- The paper's `cov(Q)`. -/
noncomputable def cov : ℕ := (coverRelations α).card

/-- The paper's `S_μ(Q)`, using natural absolute values. -/
noncomputable def Sμ : ℕ := by
  classical
  exact ∑ p ∈ comparablePairs α, (IncidenceAlgebra.mu ℤ p.1 p.2).natAbs

/-- The nonempty finite chains, regarded as faces of the order complex. -/
noncomputable def nonemptyChains : Finset (Finset α) := by
  classical
  exact univ.filter fun s => s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x

/-- The paper's `C(Q)`, the number of nonempty chains. -/
noncomputable def C : ℕ := (nonemptyChains α).card

/-- Minimal elements of the finite poset. -/
noncomputable def minimalElements : Finset α := by
  classical
  exact univ.filter fun x => IsMin x

/-- Maximal elements of the finite poset. -/
noncomputable def maximalElements : Finset α := by
  classical
  exact univ.filter fun x => IsMax x

/-- Elements having a strict upper element. -/
noncomputable def nonMaximalElements : Finset α := by
  classical
  exact univ.filter fun x => ¬IsMax x

/-- Elements having a strict lower element. -/
noncomputable def nonMinimalElements : Finset α := by
  classical
  exact univ.filter fun x => ¬IsMin x

/-- A chosen upper cover, when one exists. -/
noncomputable def upperCover (x : α) : α := by
  classical
  exact if h : ∃ y, x ⋖ y then h.choose else x

/-- A chosen lower cover, when one exists. -/
noncomputable def lowerCover (x : α) : α := by
  classical
  exact if h : ∃ y, y ⋖ x then h.choose else x

variable {α}

@[simp] lemma mem_comparablePairs (p : α × α) :
    p ∈ comparablePairs α ↔ p.1 ≤ p.2 := by
  classical simp [comparablePairs]

@[simp] lemma mem_diagonalPairs (p : α × α) :
    p ∈ diagonalPairs α ↔ p.1 = p.2 := by
  classical
  rcases p with ⟨a, b⟩
  simp [diagonalPairs, eq_comm]

@[simp] lemma mem_strictComparablePairs (p : α × α) :
    p ∈ strictComparablePairs α ↔ p.1 < p.2 := by
  classical simp [strictComparablePairs]

@[simp] lemma mem_coverRelations (p : α × α) :
    p ∈ coverRelations α ↔ p.1 ⋖ p.2 := by
  classical simp [coverRelations]

@[simp] lemma mem_muSupport (p : α × α) :
    p ∈ muSupport α ↔ p.1 ≤ p.2 ∧ IncidenceAlgebra.mu ℤ p.1 p.2 ≠ 0 := by
  classical simp [muSupport]

lemma diagonalPairs_subset_comparablePairs : diagonalPairs α ⊆ comparablePairs α := by
  intro p hp
  rw [mem_diagonalPairs] at hp
  rw [mem_comparablePairs, hp]

lemma strictComparablePairs_eq_sdiff :
    strictComparablePairs α = comparablePairs α \ diagonalPairs α := by
  classical
  ext ⟨a, b⟩
  simp [lt_iff_le_and_ne, and_assoc, and_comm, and_left_comm]

@[simp] lemma card_diagonalPairs : (diagonalPairs α).card = Fintype.card α := by
  classical
  unfold diagonalPairs
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro a b h
    exact congrArg Prod.fst h

/-- On a cover interval the Möbius value is `-1`. -/
lemma mu_covBy {a b : α} (h : a ⋖ b) : IncidenceAlgebra.mu ℤ a b = -1 := by
  classical
  have hIco : Finset.Ico a b = {a} := by
    apply Finset.coe_inj.mp
    simpa using h.Ico_eq
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h.ne, hIco]
  simp

lemma diagonalPairs_subset_muSupport : diagonalPairs α ⊆ muSupport α := by
  intro p hp
  rw [mem_diagonalPairs] at hp
  rcases p with ⟨a, b⟩
  simp only at hp
  subst b
  simp [mem_muSupport]

lemma coverRelations_subset_muSupport : coverRelations α ⊆ muSupport α := by
  intro p hp
  rw [mem_coverRelations] at hp
  rw [mem_muSupport]
  exact ⟨hp.le, by rw [mu_covBy hp]; norm_num⟩

lemma disjoint_diagonalPairs_coverRelations : Disjoint (diagonalPairs α) (coverRelations α) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpd hpc
  rw [mem_diagonalPairs] at hpd
  rw [mem_coverRelations] at hpc
  exact hpc.ne hpd

/-- Diagonal and cover intervals give the first part of `thm:mobiuscover`. -/
lemma card_add_cov_le_Nμ : Fintype.card α + cov α ≤ Nμ α := by
  classical
  have hsub : diagonalPairs α ∪ coverRelations α ⊆ muSupport α :=
    union_subset diagonalPairs_subset_muSupport coverRelations_subset_muSupport
  calc
    Fintype.card α + cov α = (diagonalPairs α ∪ coverRelations α).card := by
      rw [Finset.card_union_of_disjoint disjoint_diagonalPairs_coverRelations,
        card_diagonalPairs]
      rfl
    _ ≤ Nμ α := Finset.card_le_card hsub

lemma muSupport_subset_comparablePairs : muSupport α ⊆ comparablePairs α := by
  intro p hp
  exact (mem_comparablePairs p).2 ((mem_muSupport p).1 hp).1

lemma Nμ_le_card_comparablePairs : Nμ α ≤ (comparablePairs α).card :=
  Finset.card_le_card muSupport_subset_comparablePairs

lemma card_comparablePairs : (comparablePairs α).card = Fintype.card α + c2 α := by
  classical
  have hcard := Finset.card_sdiff_of_subset (s := diagonalPairs α)
    (t := comparablePairs α) diagonalPairs_subset_comparablePairs
  rw [← strictComparablePairs_eq_sdiff] at hcard
  rw [card_diagonalPairs] at hcard
  have hle : Fintype.card α ≤ (comparablePairs α).card := by
    simpa using Finset.card_le_card
      (diagonalPairs_subset_comparablePairs (α := α))
  unfold c2
  omega

/-- The upper bound `N_μ(Q) ≤ |Q| + c_2(Q)` in `lem:facecount`. -/
lemma Nμ_le_card_add_c2 : Nμ α ≤ Fintype.card α + c2 α := by
  rw [← card_comparablePairs]
  exact Nμ_le_card_comparablePairs

/-- The face of a comparable pair: a singleton on the diagonal and a two-element
chain off the diagonal. -/
def face (p : α × α) : Finset α := {p.1, p.2}

lemma face_mem_nonemptyChains {p : α × α} (hp : p ∈ comparablePairs α) :
    face p ∈ nonemptyChains α := by
  classical
  rw [mem_comparablePairs] at hp
  simp only [nonemptyChains, mem_filter, mem_univ, true_and]
  constructor
  · exact ⟨p.1, by simp [face]⟩
  · intro x hx y hy
    simp only [face, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl hp
    · exact Or.inr hp
    · exact Or.inl le_rfl

lemma face_injOn_comparablePairs : Set.InjOn face (comparablePairs α : Set (α × α)) := by
  intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  change (a, b) ∈ comparablePairs α at hab
  change (c, d) ∈ comparablePairs α at hcd
  rw [mem_comparablePairs] at hab hcd
  simp only at hab hcd
  have ha : a = c ∨ a = d := by
    have : a ∈ face (c, d) := heq ▸ (by simp [face] : a ∈ face (a, b))
    simpa [face] using this
  have hb : b = c ∨ b = d := by
    have : b ∈ face (c, d) := heq ▸ (by simp [face] : b ∈ face (a, b))
    simpa [face] using this
  have hc : c = a ∨ c = b := by
    have : c ∈ face (a, b) := heq ▸ (by simp [face] : c ∈ face (c, d))
    simpa [face] using this
  have hd : d = a ∨ d = b := by
    have : d ∈ face (a, b) := heq ▸ (by simp [face] : d ∈ face (c, d))
    simpa [face] using this
  have hac : a = c := by
    rcases ha with hac | rfl
    · exact hac
    rcases hc with hca | rfl
    · exact hca.symm
    exact le_antisymm hab hcd
  subst c
  have hbd' : b = d := by
    rcases hb with rfl | hbd
    · rcases hd with hda | hba
      · exact hda.symm
      · exact hba.symm
    · exact hbd
  exact Prod.ext rfl hbd'

/-- The second bound in `lem:facecount`, by the explicit face injection. -/
lemma card_add_c2_le_C : Fintype.card α + c2 α ≤ C α := by
  classical
  rw [← card_comparablePairs]
  exact Finset.card_le_card_of_injOn face
    (fun p hp => face_mem_nonemptyChains hp) face_injOn_comparablePairs

/-- Complete finite-poset form of `lem:facecount`. -/
lemma facecount : Nμ α ≤ Fintype.card α + c2 α ∧ Fintype.card α + c2 α ≤ C α :=
  ⟨Nμ_le_card_add_c2, card_add_c2_le_C⟩

lemma upperCover_covBy {x : α} (hx : ¬IsMax x) : x ⋖ upperCover α x := by
  classical
  have h : ∃ y, x ⋖ y := exists_covBy_of_wellFoundedLT hx
  rw [upperCover, dif_pos h]
  exact h.choose_spec

lemma lowerCover_covBy {x : α} (hx : ¬IsMin x) : lowerCover α x ⋖ x := by
  classical
  have h : ∃ y, y ⋖ x := exists_covBy_of_wellFoundedGT hx
  rw [lowerCover, dif_pos h]
  exact h.choose_spec

/-- Every non-maximal element is the lower endpoint of a chosen cover. -/
lemma card_nonMaximal_le_cov : (nonMaximalElements α).card ≤ cov α := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => (x, upperCover α x))
  · intro x hx
    change x ∈ nonMaximalElements α at hx
    have hx' : ¬IsMax x := by simpa [nonMaximalElements] using hx
    exact (mem_coverRelations _).2 (upperCover_covBy hx')
  · intro x _ y _ hxy
    exact congrArg Prod.fst hxy

/-- Every non-minimal element is the upper endpoint of a chosen cover. -/
lemma card_nonMinimal_le_cov : (nonMinimalElements α).card ≤ cov α := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => (lowerCover α x, x))
  · intro x hx
    change x ∈ nonMinimalElements α at hx
    have hx' : ¬IsMin x := by simpa [nonMinimalElements] using hx
    exact (mem_coverRelations _).2 (lowerCover_covBy hx')
  · intro x _ y _ hxy
    exact congrArg Prod.snd hxy

lemma card_nonMaximal : (nonMaximalElements α).card =
    Fintype.card α - (maximalElements α).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
    (fun x => IsMax x)
  have h' : (maximalElements α).card + (nonMaximalElements α).card = Fintype.card α := by
    simpa [maximalElements, nonMaximalElements] using h
  omega

lemma card_nonMinimal : (nonMinimalElements α).card =
    Fintype.card α - (minimalElements α).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
    (fun x => IsMin x)
  have h' : (minimalElements α).card + (nonMinimalElements α).card = Fintype.card α := by
    simpa [minimalElements, nonMinimalElements] using h
  omega

lemma card_sub_maximal_le_cov :
    Fintype.card α - (maximalElements α).card ≤ cov α := by
  rw [← card_nonMaximal]
  exact card_nonMaximal_le_cov

lemma card_sub_minimal_le_cov :
    Fintype.card α - (minimalElements α).card ≤ cov α := by
  rw [← card_nonMinimal]
  exact card_nonMinimal_le_cov

/-- Full general-poset inequality of `thm:mobiuscover`. -/
lemma mobiuscover :
    Fintype.card α + max (Fintype.card α - (minimalElements α).card)
      (Fintype.card α - (maximalElements α).card) ≤
    Fintype.card α + cov α ∧
    Fintype.card α + cov α ≤ Nμ α := by
  constructor
  · exact Nat.add_le_add_left (max_le card_sub_minimal_le_cov card_sub_maximal_le_cov) _
  · exact card_add_cov_le_Nμ

/-- The general-poset part of `prop:equality`: precisely the antichains have
only the diagonal Möbius support. -/
lemma Nμ_eq_card_iff_antichain :
    Nμ α = Fintype.card α ↔ IsAntichain (· ≤ ·) (Set.univ : Set α) := by
  classical
  constructor
  · intro hN
    rw [isAntichain_iff_forall_not_lt]
    intro a _ b _ hab
    obtain ⟨c, hac, _⟩ := exists_covBy_le_of_lt hab
    have heq : diagonalPairs α = muSupport α := by
      apply Finset.eq_of_subset_of_card_le diagonalPairs_subset_muSupport
      have hc : (muSupport α).card = (diagonalPairs α).card := by
        calc
          (muSupport α).card = Nμ α := rfl
          _ = Fintype.card α := hN
          _ = (diagonalPairs α).card := card_diagonalPairs.symm
      exact hc.le
    have hmem : (a, c) ∈ muSupport α := coverRelations_subset_muSupport
      ((mem_coverRelations _).2 hac)
    rw [← heq, mem_diagonalPairs] at hmem
    exact hac.ne hmem
  · intro hanti
    have heq : muSupport α = diagonalPairs α := by
      apply Finset.Subset.antisymm
      · intro p hp
        rw [mem_muSupport] at hp
        rw [mem_diagonalPairs]
        by_contra hne
        have hlt : p.1 < p.2 := lt_iff_le_and_ne.2 ⟨hp.1, hne⟩
        rw [isAntichain_iff_forall_not_lt] at hanti
        exact hanti (Set.mem_univ _) (Set.mem_univ _) hlt
      · exact diagonalPairs_subset_muSupport
    calc
      Nμ α = (diagonalPairs α).card := congrArg Finset.card heq
      _ = Fintype.card α := card_diagonalPairs

/-- The same antichain criterion in elementary strict-comparability form. -/
lemma Nμ_eq_card_iff_no_lt :
    Nμ α = Fintype.card α ↔ ∀ a b : α, ¬a < b := by
  rw [Nμ_eq_card_iff_antichain, isAntichain_iff_forall_not_lt]
  simp

/-- The comparison `N_μ(Q) ≤ S_μ(Q)` used in `thm:dbound`. -/
lemma Nμ_le_Sμ : Nμ α ≤ Sμ α := by
  classical
  unfold Nμ Sμ muSupport
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hμ : IncidenceAlgebra.mu ℤ p.1 p.2 = 0
  · simp [hμ]
  · rw [if_pos hμ]
    exact Int.natAbs_pos.2 hμ

end Paper16.FinitePoset
