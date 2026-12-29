import NumericalSemigroup.Paper16M1FinitePoset

open Finset
open scoped BigOperators Classical
noncomputable section
attribute [local instance] Fintype.toLocallyFiniteOrder

namespace Paper16.FinitePoset

abbrev Adjoined (α : Type*) [PartialOrder α] := WithTop (WithBot α)

noncomputable def originalEmbedding (α : Type*) [PartialOrder α] : α ↪o Adjoined α :=
  WithBot.coeOrderHom.comp WithTop.coeOrderHom

variable {α : Type*} [Fintype α] [PartialOrder α]

example (a b : α) : originalEmbedding α a ≤ originalEmbedding α b ↔ a ≤ b := by
  exact (originalEmbedding α).le_iff_le

example (a b : α) :
    Finset.Ico (originalEmbedding α a) (originalEmbedding α b) =
      (Finset.Ico a b).map (originalEmbedding α).toEmbedding := by
  ext z
  induction z using WithTop.recTopCoe with
  | top => simp [originalEmbedding]
  | coe z =>
    induction z using WithBot.recBotCoe with
    | bot => simp [originalEmbedding]
    | coe z => simp [originalEmbedding]

example (a : α) : originalEmbedding α a ≠ (⊤ : Adjoined α) := by
  simp [originalEmbedding]

example (a : α) : originalEmbedding α a ≠ (⊥ : Adjoined α) := by
  simp [originalEmbedding]

example [Nonempty α] : (⊥ : Adjoined α) ≠ ⊤ := by
  simp

lemma mu_original (a b : α) :
    IncidenceAlgebra.mu ℤ (originalEmbedding α a) (originalEmbedding α b) =
      IncidenceAlgebra.mu ℤ a b := by
  classical
  suffices H : ∀ n : ℕ, ∀ b : α, (Finset.Icc a b).card = n →
      IncidenceAlgebra.mu ℤ (originalEmbedding α a) (originalEmbedding α b) =
        IncidenceAlgebra.mu ℤ a b by
    exact H _ b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb
    rw [IncidenceAlgebra.mu_apply, IncidenceAlgebra.mu_apply]
    by_cases hab : a = b
    · subst b
      simp [originalEmbedding]
    · have heab : originalEmbedding α a ≠ originalEmbedding α b :=
        (originalEmbedding α).injective.ne hab
      simp only [hab, heab, ↓reduceIte]
      congr 1
      rw [show Finset.Ico (originalEmbedding α a) (originalEmbedding α b) =
        (Finset.Ico a b).map (originalEmbedding α).toEmbedding by
          ext z
          induction z using WithTop.recTopCoe with
          | top => simp [originalEmbedding]
          | coe z =>
            induction z using WithBot.recBotCoe with
            | bot => simp [originalEmbedding]
            | coe z => simp [originalEmbedding]]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x hx
      apply ih (Finset.Icc a x).card
      · rw [← hb]
        apply Finset.card_lt_card
        exact Finset.Icc_ssubset_Icc_right
          ((Finset.mem_Ico.mp hx).1.trans (Finset.mem_Ico.mp hx).2.le)
          le_rfl (Finset.mem_Ico.mp hx).2
      · rfl

/-- The finite upper row of an element, without assuming a global top. -/
noncomputable def upperSet (x : α) : Finset α := by
  classical
  exact Finset.univ.filter fun y => x ≤ y

@[simp] lemma mem_upperSet {x y : α} : y ∈ upperSet x ↔ x ≤ y := by
  simp [upperSet]

lemma icc_original_top (x : α) :
    Finset.Icc (originalEmbedding α x) (⊤ : Adjoined α) =
      insert ⊤ ((upperSet x).map (originalEmbedding α).toEmbedding) := by
  classical
  ext z
  induction z using WithTop.recTopCoe with
  | top => simp [originalEmbedding]
  | coe z =>
    induction z using WithBot.recBotCoe with
    | bot => simp [originalEmbedding]
    | coe z => simp [originalEmbedding]

lemma mu_original_top [Nonempty α] (x : α) :
    IncidenceAlgebra.mu ℤ (originalEmbedding α x) (⊤ : Adjoined α) =
      -∑ y ∈ upperSet x, IncidenceAlgebra.mu ℤ x y := by
  classical
  have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ)
    (originalEmbedding α x) (⊤ : Adjoined α)
  rw [if_neg (by simp [originalEmbedding] : originalEmbedding α x ≠ ⊤)] at h
  rw [icc_original_top, Finset.sum_insert] at h
  · rw [Finset.sum_map] at h
    change IncidenceAlgebra.mu ℤ (originalEmbedding α x) ⊤ +
      ∑ y ∈ upperSet x, IncidenceAlgebra.mu ℤ (originalEmbedding α x)
        (originalEmbedding α y) = 0 at h
    simp_rw [mu_original] at h
    linarith
  · simp [originalEmbedding]

/-- Total Möbius sum, with the rows indexed by their lower endpoint. -/
noncomputable def totalMu (α : Type*) [Fintype α] [PartialOrder α] : ℤ := by
  classical
  exact ∑ x : α, ∑ y ∈ upperSet x, IncidenceAlgebra.mu ℤ x y

lemma totalMu_eq_sum_comparablePairs :
    totalMu α = ∑ p ∈ comparablePairs α, IncidenceAlgebra.mu ℤ p.1 p.2 := by
  classical
  unfold totalMu
  calc
    (∑ x : α, ∑ y ∈ upperSet x, IncidenceAlgebra.mu ℤ x y) =
        ∑ x : α, ∑ y : α, if x ≤ y then IncidenceAlgebra.mu ℤ x y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [upperSet, Finset.sum_filter]
    _ = ∑ p : α × α, if p.1 ≤ p.2 then IncidenceAlgebra.mu ℤ p.1 p.2 else 0 :=
      (Fintype.sum_prod_type
        (fun p : α × α => if p.1 ≤ p.2 then IncidenceAlgebra.mu ℤ p.1 p.2 else 0)).symm
    _ = ∑ p ∈ comparablePairs α, IncidenceAlgebra.mu ℤ p.1 p.2 := by
      rw [comparablePairs, Finset.sum_filter]

lemma totalMu_eq_one_add_adjoined [Nonempty α] :
    totalMu α = 1 + IncidenceAlgebra.mu ℤ (⊥ : Adjoined α) ⊤ := by
  classical
  have hdecomp : (Finset.univ : Finset (Adjoined α)) =
      insert ⊥ (insert ⊤ (Finset.univ.map (originalEmbedding α).toEmbedding)) := by
    ext z
    induction z using WithTop.recTopCoe with
    | top => simp [originalEmbedding]
    | coe z =>
      induction z using WithBot.recBotCoe with
      | bot => simp [originalEmbedding]
      | coe z => simp [originalEmbedding]
  have h := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) (⊥ : Adjoined α) ⊤
  rw [if_neg (by simp : (⊥ : Adjoined α) ≠ ⊤)] at h
  rw [show Finset.Icc (⊥ : Adjoined α) ⊤ = Finset.univ by ext; simp,
    hdecomp, Finset.sum_insert, Finset.sum_insert, Finset.sum_map] at h
  change IncidenceAlgebra.mu ℤ (⊥ : Adjoined α) ⊤ +
    (IncidenceAlgebra.mu ℤ (⊤ : Adjoined α) ⊤ +
      ∑ x : α, IncidenceAlgebra.mu ℤ (originalEmbedding α x) ⊤) = 0 at h
  simp_rw [mu_original_top] at h
  rw [IncidenceAlgebra.mu_self, Finset.sum_neg_distrib] at h
  unfold totalMu
  linarith
  all_goals simp [originalEmbedding]

/-- The first equality of Paper 16, `lem:zeta0`, with the sum written over the
finite set of comparable ordered pairs. -/
lemma zeta0_adjoined [Nonempty α] :
    (∑ p ∈ comparablePairs α, IncidenceAlgebra.mu ℤ p.1 p.2) =
      1 + IncidenceAlgebra.mu ℤ (⊥ : Adjoined α) ⊤ := by
  rw [← totalMu_eq_sum_comparablePairs, totalMu_eq_one_add_adjoined]

end Paper16.FinitePoset
