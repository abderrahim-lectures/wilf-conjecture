import NumericalSemigroup.Paper16Bridge
import NumericalSemigroup.Paper16General
import NumericalSemigroup.Paper16M1FinitePoset
import NumericalSemigroup.Paper16Marashdeh

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder


lemma Nmu_eq_FP (P : Type*) [Fintype P] [PartialOrder P] :
    Nmu (P := P) = _root_.Paper16.FinitePoset.Nμ P := by
  classical
  unfold Nmu _root_.Paper16.FinitePoset.Nμ _root_.Paper16.FinitePoset.muSupport _root_.Paper16.FinitePoset.comparablePairs
  rw [Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, NonzeroMuPairType]
  constructor
  · rintro ⟨hp, hmu⟩
    exact ⟨hp, by simpa [muP] using hmu⟩
  · rintro ⟨hp, hmu⟩
    exact ⟨hp, by simpa [muP] using hmu⟩

lemma strictPairCount_eq_FPc2 (P : Type*) [Fintype P] [PartialOrder P] :
    strictPairCount (P := P) = _root_.Paper16.FinitePoset.c2 P := by
  classical
  unfold strictPairCount _root_.Paper16.FinitePoset.c2 _root_.Paper16.FinitePoset.strictComparablePairs StrictPairType
  rw [Fintype.card_subtype]

lemma chainCount_eq_FPC (P : Type*) [Fintype P] [PartialOrder P] :
    chainCount (P := P) = _root_.Paper16.FinitePoset.C P := by
  classical
  let e : ChainType P ≃ {s : Finset P // s.Nonempty ∧ IsChain s} :=
    { toFun := fun x => ⟨x.1, x.2.2, x.2.1⟩
      invFun := fun x => ⟨x.1, x.2.2, x.2.1⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  have h1 : chainCount (P := P) = Fintype.card {s : Finset P // s.Nonempty ∧ IsChain s} := by
    unfold chainCount
    exact Fintype.card_congr e
  unfold _root_.Paper16.FinitePoset.C _root_.Paper16.FinitePoset.nonemptyChains
  rw [h1]
  have h2 : Fintype.card {s : Finset P // s.Nonempty ∧ IsChain s} =
      (Finset.univ.filter (fun s : Finset P =>
        s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x)).card := by
    rw [Fintype.card_subtype]
    have hf : (Finset.univ.filter (fun s : Finset P => s.Nonempty ∧ IsChain s)) =
        (Finset.univ.filter (fun s : Finset P =>
          s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x)) := by
      apply Finset.filter_congr
      intro s _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
    rw [hf]
  exact h2

/-- **Paper 16, `thm:mobiuscover` (general part).** -/
theorem thm_mobiuscover_general (P : Type*) [Fintype P] [PartialOrder P] :
    Fintype.card P + _root_.Paper16.FinitePoset.cov P ≥
      Fintype.card P + max (Fintype.card P - (_root_.Paper16.FinitePoset.minimalElements P).card)
        (Fintype.card P - (_root_.Paper16.FinitePoset.maximalElements P).card) ∧
    _root_.Paper16.FinitePoset.Nμ P ≥ Fintype.card P + _root_.Paper16.FinitePoset.cov P := by
  have h := _root_.Paper16.FinitePoset.mobiuscover (α := P)
  exact ⟨h.1, h.2⟩

/-- **Paper 16, `thm:mobiuscover` (the Apéry-poset specialization).** -/
theorem thm_mobiuscover (S : NS) :
    S.mult - 1 + max (S.mult - S.embeddingDim) (S.mult - 1 - type S) ≤
      _root_.Paper16.FinitePoset.Nμ (QType S) := by
  classical
  have hrec : RecMarashdeh S := recMarashdeh S
  have hgen := thm_mobiuscover_general (QType S)
  have hN : Nmu (P := QType S) = _root_.Paper16.FinitePoset.Nμ (QType S) := Nmu_eq_FP _
  have hcard : Fintype.card (QType S) = S.mult - 1 := Q_card S
  have hmin : minCount (P := QType S) = S.embeddingDim - 1 := card_minType_QType S
  have hmax : maxCount (P := QType S) = type S := by
    change Fintype.card (MaxType (QType S)) = type S
    exact hrec.2.2.2
  have hpos := S.mult_ge_two
  have hembpos : 1 ≤ S.embeddingDim := by
    have hmem : S.mult ∈ S.primitives := (S.mem_primitives).mpr S.isPrimitive_mult
    have hne : S.primitives.Nonempty := ⟨S.mult, hmem⟩
    have := Finset.card_pos.mpr hne
    exact this
  have hmaxle : type S ≤ S.mult - 1 := by
    rw [← hmax, ← hcard]
    exact Fintype.card_le_of_injective (fun x : MaxType (QType S) => x.1)
      (fun a b h => Subtype.ext h)
  have hminle : S.embeddingDim - 1 ≤ S.mult - 1 := by
    rw [← hmin, ← hcard]
    exact Fintype.card_le_of_injective (fun x : MinType (QType S) => x.1)
      (fun a b h => Subtype.ext h)
  have hNge : Fintype.card (QType S) +
      max (Fintype.card (QType S) - minCount (P := QType S))
        (Fintype.card (QType S) - maxCount (P := QType S)) ≤
      _root_.Paper16.FinitePoset.Nμ (QType S) := by
    have h := Nmu_ge_card_add_max (P := QType S)
    rw [hN] at h
    exact h
  rw [hcard, hmin, hmax] at hNge
  have hcard' : Fintype.card (QType S) = S.mult - 1 := hcard
  rw [← hcard'] at hNge
  have hgoal : S.mult - 1 + max (S.mult - S.embeddingDim) (S.mult - 1 - type S) =
      Fintype.card (QType S) +
        max (Fintype.card (QType S) - (S.embeddingDim - 1))
          (Fintype.card (QType S) - type S) := by
    rw [hcard]
    have hsub : S.mult - S.embeddingDim = S.mult - 1 - (S.embeddingDim - 1) := by omega
    rw [hsub]
  rw [hgoal]
  exact hNge

/-- **Paper 16, `lem:facecount`.** -/
theorem lem_facecount (P : Type*) [Fintype P] [PartialOrder P] :
    _root_.Paper16.FinitePoset.Nμ P ≤ Fintype.card P + _root_.Paper16.FinitePoset.c2 P ∧
      Fintype.card P + _root_.Paper16.FinitePoset.c2 P ≤ _root_.Paper16.FinitePoset.C P := by
  exact _root_.Paper16.FinitePoset.facecount (α := P)

/-- **Paper 16, `cor:facebound`.** -/
theorem cor_facebound (S : NS) :
    S.dq ≤ _root_.Paper16.FinitePoset.Nμ (QType S) ∧
    _root_.Paper16.FinitePoset.Nμ (QType S) ≤ S.mult - 1 + _root_.Paper16.FinitePoset.c2 (QType S) ∧
    S.mult - 1 + _root_.Paper16.FinitePoset.c2 (QType S) ≤ _root_.Paper16.FinitePoset.C (QType S) := by
  have hdb := thm_dbound S
  have hcard := Q_card S
  have hface := _root_.Paper16.FinitePoset.facecount (α := QType S)
  refine ⟨hdb.1, ?_, ?_⟩
  · rw [← hcard]
    exact hface.1
  · rw [← hcard]
    exact hface.2

end

end Paper16
end NumericalSemigroup
