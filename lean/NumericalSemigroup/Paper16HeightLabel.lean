import NumericalSemigroup.Paper16General
import Mathlib.Order.KrullDimension

open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Every strict chain in `Q(S)` has at most `q` elements. -/
theorem ltSeries_length_add_one_le_q (S : NS) (p : LTSeries (QType S)) :
    p.length + 1 ≤ S.q := by
  let lev : QType S → ℕ := Qlevel S
  have hmono : StrictMono lev := fun _ _ hxy => prop_level S hxy
  let pN : LTSeries ℕ := p.map lev hmono
  have hb := pN.head_add_length_le_nat
  have hb' : lev p.head + p.length ≤ lev p.last := hb
  have hh : 1 ≤ lev p.head := Qlevel_ge_one S p.head
  have hl : lev p.last ≤ S.q := Qlevel_le_q S p.last
  omega

/-- **Paper 16, `thm:height` (combinatorial parts)**: the height of `Q(S)` is
at most `q`, every chain has at most `q` elements, and the order-complex
dimension is at most `q - 1`. -/
theorem thm_height (S : NS) :
    (∀ p : LTSeries (QType S), p.length + 1 ≤ S.q) ∧
    (∀ p : LTSeries (QType S), p.length ≤ S.q - 1) ∧
    Order.krullDim (QType S) ≤ ((S.q - 1 : ℕ) : WithBot ℕ∞) := by
  have hq := S.q_pos
  refine ⟨ltSeries_length_add_one_le_q S, ?_, ?_⟩
  · intro p
    have := ltSeries_length_add_one_le_q S p
    omega
  · unfold Order.krullDim
    apply iSup_le
    intro p
    have hp := ltSeries_length_add_one_le_q S p
    exact_mod_cast (show p.length ≤ S.q - 1 by omega)

/-- The embedding dimension is positive. -/
lemma embeddingDim_pos_real (S : NS) : 1 ≤ S.embeddingDim := by
  have hmem : S.mult ∈ S.primitives := (S.mem_primitives).mpr S.isPrimitive_mult
  exact Finset.card_pos.mpr ⟨S.mult, hmem⟩

/-- Antichain characterization part of `prop:chain`. -/
theorem prop_chain_antichain (S : NS) :
    (∀ a b : QType S, ¬ a < b) ↔ S.embeddingDim = S.mult := by
  classical
  constructor
  · intro hanti
    have h1 : Fintype.card (QType S) ≤ Fintype.card (MinType (QType S)) := by
      refine Fintype.card_le_of_injective
        (f := fun x : QType S =>
          (⟨x, fun y hy => by
            by_contra hne
            exact hanti y x (lt_of_le_of_ne hy hne)⟩ : MinType (QType S))) ?_
      intro a b h
      exact congrArg Subtype.val h
    have h2 : Fintype.card (MinType (QType S)) ≤ Fintype.card (QType S) :=
      Fintype.card_le_of_injective (fun x : MinType (QType S) => x.1)
        (fun a b h => Subtype.ext h)
    have hcardMin : Fintype.card (QType S) = Fintype.card (MinType (QType S)) :=
      le_antisymm h1 h2
    rw [card_minType_QType, Q_card] at hcardMin
    have hm := S.mult_ge_two
    have he := embeddingDim_pos_real S
    omega
  · intro hem a b hab
    have hcardMin : Fintype.card (QType S) = Fintype.card (MinType (QType S)) := by
      rw [Q_card, card_minType_QType, hem]
    have hsurj : Function.Surjective (fun x : MinType (QType S) => x.1) := by
      have hinj : Function.Injective (fun x : MinType (QType S) => x.1) :=
        fun x y h => Subtype.ext h
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩ |>.2
      exact hcardMin.symm
    rcases hsurj b with ⟨bm, hbm⟩
    have hle : a ≤ bm.1 := by
      rw [show bm.1 = b from hbm]
      exact le_of_lt hab
    have h_eq : a = bm.1 := bm.2 a hle
    have : a = b := h_eq.trans hbm
    exact (ne_of_lt hab) this

/-- If `Q(S)` is a chain, then `e(S)=2`. -/
theorem prop_chain_chain_to_two (S : NS)
    (hchain : ∀ a b : QType S, a ≤ b ∨ b ≤ a) : S.embeddingDim = 2 := by
  classical
  have hembpos := embeddingDim_pos_real S
  let Q := QType S
  have hnonempty : Nonempty Q := by
    have hm := S.mult_ge_two
    have hcard := Q_card S
    have : 0 < Fintype.card Q := by rw [hcard]; omega
    exact Fintype.card_pos_iff.mp this
  obtain ⟨x0⟩ := hnonempty
  obtain ⟨a, -, haMin⟩ :=
    Finite.exists_le_minimal (p := fun _ : Q => True) (a := x0) trivial
  have haPred : ∀ y : Q, y ≤ a → y = a := by
    intro y hy
    exact le_antisymm hy (haMin.2 trivial hy)
  have hsub : Subsingleton (MinType Q) := by
    constructor
    intro x y
    rcases hchain x.1 y.1 with hxy | hyx
    · have h1 : x.1 = y.1 := y.2 x.1 hxy
      exact Subtype.ext h1
    · have h1 : y.1 = x.1 := x.2 y.1 hyx
      exact Subtype.ext h1.symm
  let aMin : MinType Q := ⟨a, haPred⟩
  have hall : ∀ x : MinType Q, x = aMin := fun x => Subsingleton.elim x aMin
  have hcard1 : Fintype.card (MinType Q) = 1 := by
    have huniv : (Finset.univ : Finset (MinType Q)) = {aMin} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton]
      exact ⟨fun _ => hall x, fun _ => trivial⟩
    have := congrArg Finset.card huniv
    simpa using this
  rw [card_minType_QType] at hcard1
  omega

end

end Paper16
end NumericalSemigroup
