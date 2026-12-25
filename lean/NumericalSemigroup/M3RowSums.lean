import NumericalSemigroup.M3CheckerFacts

/-!
# Sum decompositions over the semantic row/column types
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

lemma sum_subtype_univ {ι : Type*} {M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : {x // p x} → M) :
    (∑ x : {x // p x}, f x) = ∑ x : ι, if h : p x then f ⟨x, h⟩ else 0 := by
  letI : Fintype {x // p x} := Subtype.fintype p
  let g : ι → M := fun x => if h : p x then f ⟨x, h⟩ else 0
  have hsub := Finset.sum_subtype (p := p) (s := Finset.univ.filter p)
    (F := inferInstance) (fun x => by simp) g
  rw [Finset.sum_filter] at hsub
  calc (∑ x : {x // p x}, f x)
      = ∑ x : {x // p x}, g x.val := by
          apply Finset.sum_congr rfl
          intro x _
          have hxprop : p x.val := x.property
          simp [g, hxprop]
    _ = ∑ x : ι, if h : p x then f ⟨x, h⟩ else 0 := by
          rw [hsub.symm]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : p x <;> simp [g, h]

lemma sum_row0_decomp (p : List Nat) (c : Cell) (f : Row0 p c → ℚ) :
    (∑ i : Row0 p c, f i) =
      (∑ ti : Fin (numTypes p c), f ⟨Sum.inl ti, by simp [row0Active]⟩) +
      (∑ ri : Fin 6, if h : hasTypeR p c (ri.val + 2) = true then
        f ⟨Sum.inr (Sum.inl ri), h⟩ else 0) +
      (∑ wi : Fin 6, ∑ ri : Fin 6,
        if h : bandActive p c (wi.val + 1) (ri.val + 2) = true then
          f ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ else 0) := by
  rw [sum_subtype_univ (fun tag : Row0Tag p c => row0Active p c tag = true) f]
  change (∑ tag : Fin (numTypes p c) ⊕ (Fin 6 ⊕ (Fin 6 × Fin 6)),
      if h : row0Active p c tag = true then f ⟨tag, h⟩ else 0) = _
  rw [Fintype.sum_sum_type]
  have hleft : (∑ ti : Fin (numTypes p c),
      (if h : row0Active p c (Sum.inl ti) = true then f ⟨Sum.inl ti, h⟩ else 0)) =
      ∑ ti : Fin (numTypes p c), f ⟨Sum.inl ti, by simp [row0Active]⟩ := by
    apply Finset.sum_congr rfl
    intro ti _
    simp [row0Active]
  have hright : (∑ tag : Fin 6 ⊕ (Fin 6 × Fin 6),
      (if h : row0Active p c (Sum.inr tag) = true then f ⟨Sum.inr tag, h⟩ else 0)) =
      (∑ ri : Fin 6, if h : hasTypeR p c (ri.val + 2) = true then
        f ⟨Sum.inr (Sum.inl ri), h⟩ else 0) +
      (∑ wi : Fin 6, ∑ ri : Fin 6,
        if h : bandActive p c (wi.val + 1) (ri.val + 2) = true then
          f ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ else 0) := by
    rw [Fintype.sum_sum_type]
    have hA : (∑ ri : Fin 6,
        (if h : row0Active p c (Sum.inr (Sum.inl ri)) = true then
          f ⟨Sum.inr (Sum.inl ri), h⟩ else 0)) =
        ∑ ri : Fin 6, if h : hasTypeR p c (ri.val + 2) = true then
          f ⟨Sum.inr (Sum.inl ri), h⟩ else 0 := by
      apply Finset.sum_congr rfl
      intro ri _
      by_cases h : hasTypeR p c (ri.val + 2) = true <;>
        simp [row0Active, h]
    have hB : (∑ tag : Fin 6 × Fin 6,
        (if h : row0Active p c (Sum.inr (Sum.inr tag)) = true then
          f ⟨Sum.inr (Sum.inr tag), h⟩ else 0)) =
        ∑ wi : Fin 6, ∑ ri : Fin 6,
          if h : bandActive p c (wi.val + 1) (ri.val + 2) = true then
            f ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro wi _
      apply Finset.sum_congr rfl
      intro ri _
      by_cases h : bandActive p c (wi.val + 1) (ri.val + 2) = true <;>
        simp [row0Active, h]
    rw [hA, hB]
  rw [hleft, hright, add_assoc]

end

end Q7Small
end GeneralProfilesD7
