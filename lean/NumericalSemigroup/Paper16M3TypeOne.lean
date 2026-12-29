import Mathlib
import NumericalSemigroup.Paper16M3EliahouGraph

/-!
# Type one and the reduced Möbius value

The bounded extension is `WithBot (WithTop Q)`, with the new bottom outside the
new top adjoined to `Q`. -/

namespace Paper16.Graph

open Finset

/-- The poset with a new bottom and a new top. -/
abbrev Adjoined (α : Type*) := WithBot (WithTop α)

noncomputable local instance adjoinedLocallyFiniteOrder (α : Type*) [PartialOrder α] [Fintype α]
    [DecidableEq α] : LocallyFiniteOrder (Adjoined α) := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- The reduced Möbius value `\hat\mu(Q)`. -/
noncomputable def adjoinedMu (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] : ℤ :=
  IncidenceAlgebra.mu ℤ (⊥ : Adjoined α) ⊤

/-- If `Q` already has a top, its old top is a coatom of `Q^\wedge`, so the
reduced Möbius value vanishes. -/
theorem adjoinedMu_eq_zero_of_orderTop (α : Type*)
    [PartialOrder α] [OrderTop α] [Fintype α] [DecidableEq α] : adjoinedMu α = 0 := by
  let M : Adjoined α := (((⊤ : α) : WithTop α) : WithBot (WithTop α))
  have hbotM : (⊥ : Adjoined α) ≠ M := by simp [M]
  have hsum : ∑ z ∈ Icc (⊥ : Adjoined α) M, IncidenceAlgebra.mu ℤ ⊥ z = 0 := by
    rw [IncidenceAlgebra.sum_Icc_mu_right, if_neg hbotM]
  have hIco : Ico (⊥ : Adjoined α) ⊤ = Icc ⊥ M := by
    ext z
    induction z using WithBot.recBotCoe with
    | bot => simp [M]
    | coe w =>
      induction w using WithTop.recTopCoe with
      | top => simp [M]
      | coe a =>
        simp [M]
        exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top a)
  have hbotTop : (⊥ : Adjoined α) ≠ ⊤ := by simp
  unfold adjoinedMu
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hbotTop, hIco, hsum, neg_zero]

end Paper16.Graph

namespace NumericalSemigroup.NS

open Finset

/-- A unique maximal Apéry element is the maximum of the finite poset `Q(S)`. -/
noncomputable def orderTopQOfMaximalCardOne (S : NS) (h : S.maximalQ.card = 1) :
    OrderTop ↥S.Q := by
  classical
  let M := Classical.choose (Finset.card_eq_one.mp h)
  have hMset : S.maximalQ = {M} := Classical.choose_spec (Finset.card_eq_one.mp h)
  have hMQ : M ∈ S.Q := by
    have hMmem : M ∈ S.maximalQ := by rw [hMset]; simp
    exact (Finset.mem_filter.mp hMmem).1
  let Mq : ↥S.Q := ⟨M, hMQ⟩
  refine { top := Mq, le_top := ?_ }
  intro x
  letI : Preorder ↥S.Q := (inferInstance : PartialOrder ↥S.Q).toPreorder
  obtain ⟨b, hxb, hb⟩ := Finite.exists_le_maximal
    (p := fun _ : ↥S.Q => True) (a := x) trivial
  have hbmax : b.1 ∈ S.maximalQ := by
    change b.1 ∈ S.Q.filter (fun x => ¬S.IsNonMaximalQ x)
    apply Finset.mem_filter.mpr
    refine ⟨b.2, ?_⟩
    intro hnon
    rcases hnon with ⟨z, hzQ, hbz, hdiff⟩
    let zq : ↥S.Q := ⟨z, hzQ⟩
    have hle : b ≤ zq := ⟨hbz.le, hdiff⟩
    have hback := hb.2 trivial hle
    exact (Nat.not_le_of_lt hbz) hback.1
  have hb_eq : b.1 = M := by
    rw [hMset] at hbmax
    simpa using hbmax
  change S.QLe x.1 M
  rw [← hb_eq]
  exact hxb

/-- `thm:typeone` (order-top and reduced-Möbius parts): if the type is encoded
by the number of maximal Apéry elements and equals one, then `Q` has a maximum
and `\hat\mu(Q)=0`. -/
theorem adjoinedMu_eq_zero_of_maximalQ_card_one (S : NS)
    (h : S.maximalQ.card = 1) : Paper16.Graph.adjoinedMu ↥S.Q = 0 := by
  letI : OrderTop ↥S.Q := S.orderTopQOfMaximalCardOne h
  exact Paper16.Graph.adjoinedMu_eq_zero_of_orderTop ↥S.Q

end NumericalSemigroup.NS
