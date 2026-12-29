import NumericalSemigroup.Paper16GraphSimple
import NumericalSemigroup.Paper16GraphLabels
import NumericalSemigroup.Paper16Marashdeh
import NumericalSemigroup.Paper16HeightLabel

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

lemma eliahouComponents_le_minimalQ_card (S : NS) :
    S.eliahouComponents ≤ S.minimalQ.card := by
  classical
  let f : S.eliahouSimpleGraph.ConnectedComponent → {x // x ∈ S.minimalQ} := fun C =>
    let v : ↥S.eliahouVertices := Quot.out C
    let h := NS.exists_minimal_reachable S v
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hf : Function.Injective f := by
    intro C D hCD
    let vC : ↥S.eliahouVertices := Quot.out C
    let vD : ↥S.eliahouVertices := Quot.out D
    have hC := Classical.choose_spec (NS.exists_minimal_reachable S vC)
    have hD := Classical.choose_spec (NS.exists_minimal_reachable S vD)
    have hp : Classical.choose (NS.exists_minimal_reachable S vC) =
        Classical.choose (NS.exists_minimal_reachable S vD) := congrArg Subtype.val hCD
    have hpv : (⟨Classical.choose (NS.exists_minimal_reachable S vC), hC.2.1⟩ : ↥S.eliahouVertices) =
        ⟨Classical.choose (NS.exists_minimal_reachable S vD), hD.2.1⟩ := Subtype.ext hp
    have hCp : S.eliahouSimpleGraph.Reachable vC
        ⟨Classical.choose (NS.exists_minimal_reachable S vC), hC.2.1⟩ := hC.2.2.symm
    have hpD : S.eliahouSimpleGraph.Reachable
        ⟨Classical.choose (NS.exists_minimal_reachable S vC), hC.2.1⟩ vD := by
      rw [hpv]; exact hD.2.2
    have hreach : S.eliahouSimpleGraph.Reachable vC vD := hCp.trans hpD
    have h1 : C = Quot.mk S.eliahouSimpleGraph.Reachable vC := (Quot.out_eq C).symm
    have h2 : Quot.mk S.eliahouSimpleGraph.Reachable vC =
        Quot.mk S.eliahouSimpleGraph.Reachable vD :=
      SimpleGraph.ConnectedComponent.sound hreach
    have h3 : Quot.mk S.eliahouSimpleGraph.Reachable vD = D := Quot.out_eq D
    exact h1.trans (h2.trans h3)
  calc S.eliahouComponents
      = Nat.card S.eliahouSimpleGraph.ConnectedComponent := rfl
    _ ≤ Nat.card {x // x ∈ S.minimalQ} := Nat.card_le_card_of_injective f hf
    _ = Fintype.card {x // x ∈ S.minimalQ} := Nat.card_eq_fintype_card
    _ = S.minimalQ.card := Fintype.card_coe S.minimalQ

lemma eliahouComponents_le_vertices (S : NS) :
    S.eliahouComponents ≤ S.eliahouVertices.card := by
  classical
  have hinj : Function.Injective (fun C : S.eliahouSimpleGraph.ConnectedComponent =>
      (Quot.out C : ↥S.eliahouVertices)) := by
    intro C D h
    change (Quot.out C : ↥S.eliahouVertices) = Quot.out D at h
    have h1 : C = Quot.mk S.eliahouSimpleGraph.Reachable (Quot.out C) :=
      (Quot.out_eq C).symm
    have h2 : Quot.mk S.eliahouSimpleGraph.Reachable (Quot.out C) =
        Quot.mk S.eliahouSimpleGraph.Reachable (Quot.out D) := by rw [h]
    have h3 : Quot.mk S.eliahouSimpleGraph.Reachable (Quot.out D) = D :=
      Quot.out_eq D
    exact h1.trans (h2.trans h3)
  calc S.eliahouComponents
      = Nat.card S.eliahouSimpleGraph.ConnectedComponent := rfl
    _ ≤ Nat.card ↥S.eliahouVertices := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card ↥S.eliahouVertices := Nat.card_eq_fintype_card
    _ = S.eliahouVertices.card := Fintype.card_coe _

lemma card_trueEdges_le_choose (S : NS) :
    S.eliahouTrueEdges.card ≤ Nat.choose S.eliahouVertices.card 2 := by
  classical
  let V := ↥S.eliahouVertices
  have hmemV : ∀ {x y : ℕ}, (x, y) ∈ S.eliahouTrueEdges →
      x ∈ S.eliahouVertices ∧ y ∈ S.eliahouVertices := by
    intro x y hxy
    have hxy' := NS.mem_schurPairs.mp (Finset.mem_filter.mp hxy).1
    have hlt : x < y := (Finset.mem_filter.mp hxy).2
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨hxy'.1, hxy'.2.1, y, hxy'.2.2.1, hxy'.2.2.2.1, hxy'.2.2.2.2.2⟩
    · apply Finset.mem_filter.mpr
      exact ⟨hxy'.2.2.1, hxy'.2.2.2.1, x, hxy'.1, hxy'.2.1,
        by simpa [Nat.add_comm] using hxy'.2.2.2.2.2⟩
  let f : {p : ℕ × ℕ // p ∈ S.eliahouTrueEdges} → {q : V × V // q.1 < q.2} := fun p =>
    let h := hmemV p.2
    ⟨(⟨p.1.1, h.1⟩, ⟨p.1.2, h.2⟩), (Finset.mem_filter.mp p.2).2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have h1 := congrArg (fun z => z.1.1.1) hpq
    have h2 := congrArg (fun z => z.1.2.1) hpq
    exact Prod.ext h1 h2
  let P : Finset (V × V) := Finset.univ.filter fun q => q.1 < q.2
  have hPcard : P.card = Nat.choose S.eliahouVertices.card 2 := by
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset V))
    have hcardV : Fintype.card V = S.eliahouVertices.card := by
      change Fintype.card ↥S.eliahouVertices = S.eliahouVertices.card
      rw [Fintype.card_coe]
    rw [Finset.card_univ, hcardV] at h
    simpa [P] using h
  calc S.eliahouTrueEdges.card
      = Fintype.card {p : ℕ × ℕ // p ∈ S.eliahouTrueEdges} := by
        rw [Fintype.card_coe]
    _ ≤ Fintype.card {q : V × V // q.1 < q.2} := Fintype.card_le_of_injective f hf
    _ = P.card := by
        rw [Fintype.card_subtype]
    _ = Nat.choose S.eliahouVertices.card 2 := hPcard

/-- The integer cycle rank `|E|-|V|+components` of `G(S)`. -/
def graphCycleRank (S : NS) : ℤ :=
  (S.eliahouEdges.card : ℤ) - (S.eliahouVertices.card : ℤ) +
    (S.eliahouComponents : ℤ)

/-- **Paper 16, `thm:cyclerank`, cycle-rank inequality.** -/
theorem thm_cyclerank (S : NS) :
    S.eliahouEdges.card ≤ (S.mult - 1) ^ 2 / 4 ∧
    graphCycleRank S ≤
      (((S.mult - 1) ^ 2 / 4 : ℕ) : ℤ) - (S.mult : ℤ) +
        (S.embeddingDim : ℤ) + (type S : ℤ) := by
  have hE := NS.card_eliahouEdges_le S
  refine ⟨hE, ?_⟩
  have hV : S.eliahouVertices.card = S.mult - 1 - type S := (thm_vertices S).2
  have hc : S.eliahouComponents ≤ S.embeddingDim - 1 := by
    have h := eliahouComponents_le_minimalQ_card S
    rw [S.card_minimalQ] at h
    exact h
  have he := embeddingDim_pos_real S
  have hm := S.mult_ge_two
  have htyped : type S ≤ S.mult - 1 := by
    have := eliahouComponents_le_vertices S
    -- or maxType card
    have hmax := card_maxType_QType S
    have hmaxq := card_maximalQ_eq_type S
    have hle : Fintype.card (MaxType (QType S)) ≤ Fintype.card (QType S) :=
      Fintype.card_le_of_injective (fun x : MaxType (QType S) => x.1)
        (fun a b h => Subtype.ext h)
    rw [hmax, hmaxq] at hle
    rw [Q_card] at hle
    exact hle
  unfold graphCycleRank
  have hE' : (S.eliahouEdges.card : ℤ) ≤ (((S.mult - 1) ^ 2 / 4 : ℕ) : ℤ) := by
    exact_mod_cast hE
  have hV' : (S.eliahouVertices.card : ℤ) = (S.mult : ℤ) - 1 - (type S : ℤ) := by
    rw [hV]
    have h1 : 1 ≤ S.mult := by omega
    have h2 : type S ≤ S.mult - 1 := htyped
    rw [Nat.cast_sub (by omega : type S ≤ S.mult - 1)]
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hc' : (S.eliahouComponents : ℤ) ≤ (S.embeddingDim : ℤ) - 1 := by
    have := hc
    omega
  omega

/-- **Paper 16, `lem:cyclerank2`**: the bound using only true edges. -/
theorem lem_cyclerank2 (S : NS) :
    graphCycleRank S ≤
      ((Nat.choose (S.eliahouVertices.card) 2 +
          S.eliahouLambda + (min S.eliahouVertices.card (S.embeddingDim - 1)) : ℕ) : ℤ)
        - (S.eliahouVertices.card : ℤ) := by
  have hEt := card_trueEdges_le_choose S
  have hEeq := NS.card_trueEdges_add_lambda S
  have hc1 := eliahouComponents_le_minimalQ_card S
  rw [S.card_minimalQ] at hc1
  have hc2 := eliahouComponents_le_vertices S
  have hc : S.eliahouComponents ≤ min S.eliahouVertices.card (S.embeddingDim - 1) :=
    le_min hc2 hc1
  have he := embeddingDim_pos_real S
  unfold graphCycleRank
  have hEeqZ : (S.eliahouEdges.card : ℤ) =
      (S.eliahouTrueEdges.card : ℤ) + (S.eliahouLambda : ℤ) := by
    exact_mod_cast hEeq.symm
  have hEtZ : (S.eliahouTrueEdges.card : ℤ) ≤ (Nat.choose S.eliahouVertices.card 2 : ℤ) := by
    exact_mod_cast hEt
  have hcZ : (S.eliahouComponents : ℤ) ≤
      (min S.eliahouVertices.card (S.embeddingDim - 1) : ℤ) := by exact_mod_cast hc
  rw [hEeqZ]
  omega

end

end Paper16
end NumericalSemigroup
