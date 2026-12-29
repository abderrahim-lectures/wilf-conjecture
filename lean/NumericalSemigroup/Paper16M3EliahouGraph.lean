import Mathlib
import NumericalSemigroup.Basic

/-!
# Eliahou's loopy graph on the Apéry set

Edges are represented by ordered pairs `x ≤ y`; this is a computable canonical
representation of unordered pairs with repetition.  Cycle rank is integer-valued
so that no natural-number subtraction is hidden.
-/

namespace NumericalSemigroup.NS

open Finset

/-- The nonzero Apéry elements, as a finset. -/
noncomputable def Q (S : NS) : Finset ℕ := S.apery.erase 0

@[simp] theorem mem_Q {S : NS} {x : ℕ} : x ∈ S.Q ↔ x ∈ S.apery ∧ x ≠ 0 := by
  simp [Q, and_comm]

/-- The semigroup order on `Q(S)`.  The explicit `x ≤ y` avoids the accidental
reflexivity of truncated subtraction when `y < x`. -/
def QLe (S : NS) (x y : ℕ) : Prop := x ≤ y ∧ y - x ∈ S

instance (priority := 10000) (S : NS) : LE ↥S.Q where
  le x y := S.QLe x.1 y.1

instance (priority := 10000) (S : NS) : LT ↥S.Q where
  lt x y := S.QLe x.1 y.1 ∧ ¬S.QLe y.1 x.1

instance (priority := 10000) (S : NS) : PartialOrder ↥S.Q where
  le x y := S.QLe x.1 y.1
  le_refl x := ⟨le_rfl, by
    change x.1 - x.1 ∈ S.carrier
    rw [Nat.sub_self]
    exact S.zero_mem⟩
  le_trans x y z hxy hyz := by
    have hxy' : x.1 ≤ y.1 := hxy.1
    have hyz' : y.1 ≤ z.1 := hyz.1
    refine ⟨hxy'.trans hyz', ?_⟩
    have heq : z.1 - x.1 = (z.1 - y.1) + (y.1 - x.1) := by omega
    rw [heq]
    exact S.add_mem hyz.2 hxy.2
  le_antisymm x y hxy hyx := by
    apply Subtype.ext
    exact Nat.le_antisymm hxy.1 hyx.1
  lt x y := S.QLe x.1 y.1 ∧ ¬S.QLe y.1 x.1
  lt_iff_le_not_ge x y := Iff.rfl

/-- Canonical unordered pairs with repetition from `A \ {0}` whose sum is in `A`. -/
def schurPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((A.erase 0) ×ˢ (A.erase 0)).filter fun p => p.1 ≤ p.2 ∧ p.1 + p.2 ∈ A

@[simp] theorem mem_schurPairs {A : Finset ℕ} {x y : ℕ} :
    (x, y) ∈ schurPairs A ↔
      x ∈ A ∧ x ≠ 0 ∧ y ∈ A ∧ y ≠ 0 ∧ x ≤ y ∧ x + y ∈ A := by
  simp [schurPairs]
  tauto

/-- The edge finset of Eliahou's loopy graph. -/
noncomputable def eliahouEdges (S : NS) : Finset (ℕ × ℕ) := schurPairs S.apery

/-- The non-loop edges. -/
noncomputable def eliahouTrueEdges (S : NS) : Finset (ℕ × ℕ) :=
  (S.eliahouEdges).filter fun p => p.1 < p.2

/-- The loops, represented by their diagonal pairs. -/
noncomputable def eliahouLoops (S : NS) : Finset (ℕ × ℕ) :=
  (S.eliahouEdges).filter fun p => p.1 = p.2

/-- `λ(G(S))`. -/
noncomputable def eliahouLambda (S : NS) : ℕ := S.eliahouLoops.card

/-- An endvertex of an edge. -/
noncomputable def eliahouVertices (S : NS) : Finset ℕ :=
  S.apery.filter fun x => x ≠ 0 ∧ ∃ y ∈ S.apery, y ≠ 0 ∧ x + y ∈ S.apery

/-- Decomposability by two positive semigroup elements. -/
def IsDecomposable (S : NS) (z : ℕ) : Prop :=
  ∃ x ∈ S, 0 < x ∧ ∃ y ∈ S, 0 < y ∧ z = x + y

/-- `X ∩ D` in the paper's notation. -/
noncomputable def decomposableApery (S : NS) : Finset ℕ := by
  classical
  exact S.apery.filter S.IsDecomposable

/-- Existence of a strictly larger element in the Apéry poset. -/
def IsNonMaximalQ (S : NS) (x : ℕ) : Prop :=
  ∃ z ∈ S.Q, x < z ∧ z - x ∈ S

/-- The non-maximal elements of `Q(S)`. -/
noncomputable def nonMaximalQ (S : NS) : Finset ℕ := by
  classical
  exact S.Q.filter S.IsNonMaximalQ

/-- The maximal elements of `Q(S)`. -/
noncomputable def maximalQ (S : NS) : Finset ℕ := by
  classical
  exact S.Q.filter fun x => ¬S.IsNonMaximalQ x

/-- Eliahou's Lemma 13 follows directly from minimality of each Apéry
representative: if `x-m ∈ S`, then `(x+y)-m = (x-m)+y ∈ S`. -/
theorem isApery_left_of_add {S : NS} {x y z : ℕ}
    (hz : S.IsApery z) (hx : x ∈ S) (hy : y ∈ S)
    (hxpos : 0 < x) (hypos : 0 < y) (hsum : z = x + y) : S.IsApery x := by
  subst z
  refine ⟨hx, ?_⟩
  by_cases hxm : x < S.mult
  · exact Or.inl hxm
  · apply Or.inr
    intro hxsub
    have hm : S.mult ≤ x := by omega
    rcases hz.2 with hlt | hnot
    · omega
    · apply hnot
      have heq : x + y - S.mult = (x - S.mult) + y := by omega
      rw [heq]
      exact S.add_mem hxsub hy

/-- The right-summand form of `isApery_left_of_add`. -/
theorem isApery_right_of_add {S : NS} {x y z : ℕ}
    (hz : S.IsApery z) (hx : x ∈ S) (hy : y ∈ S)
    (hxpos : 0 < x) (hypos : 0 < y) (hsum : z = x + y) : S.IsApery y := by
  apply isApery_left_of_add hz hy hx hypos hxpos
  omega

/-- The weight map `wt(x,y)=x+y` maps onto exactly `X ∩ D`. -/
theorem image_weight_eliahouEdges (S : NS) :
    S.eliahouEdges.image (fun p => p.1 + p.2) = S.decomposableApery := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hp' := mem_schurPairs.mp hp
    change p.1 + p.2 ∈ S.apery.filter S.IsDecomposable
    apply Finset.mem_filter.mpr
    refine ⟨hp'.2.2.2.2.2, ?_⟩
    exact ⟨p.1, ((S.mem_apery).1 hp'.1).1, Nat.pos_of_ne_zero hp'.2.1,
      p.2, ((S.mem_apery).1 hp'.2.2.1).1, Nat.pos_of_ne_zero hp'.2.2.2.1, rfl⟩
  · intro hz
    change z ∈ S.apery.filter S.IsDecomposable at hz
    rcases Finset.mem_filter.mp hz with ⟨hzap, x, hx, hxpos, y, hy, hypos, hsum⟩
    have hz' := (S.mem_apery).1 hzap
    have hxap : x ∈ S.apery := (S.mem_apery).2
      (isApery_left_of_add hz' hx hy hxpos hypos hsum)
    have hyap : y ∈ S.apery := (S.mem_apery).2
      (isApery_right_of_add hz' hx hy hxpos hypos hsum)
    rcases le_total x y with hxy | hyx
    · apply Finset.mem_image.mpr
      refine ⟨(x, y), mem_schurPairs.mpr
        ⟨hxap, Nat.ne_of_gt hxpos, hyap, Nat.ne_of_gt hypos, hxy, ?_⟩, hsum.symm⟩
      rw [← hsum]
      exact hzap
    · apply Finset.mem_image.mpr
      refine ⟨(y, x), mem_schurPairs.mpr
        ⟨hyap, Nat.ne_of_gt hypos, hxap, Nat.ne_of_gt hxpos, hyx, ?_⟩, ?_⟩
      · rw [Nat.add_comm, ← hsum]
        exact hzap
      · simpa [Nat.add_comm] using hsum.symm

/-- `prop:edges`: surjectivity of the weight map gives `|X ∩ D| ≤ |E|`. -/
theorem card_decomposableApery_le_card_edges (S : NS) :
    S.decomposableApery.card ≤ S.eliahouEdges.card := by
  calc
    S.decomposableApery.card =
        (S.eliahouEdges.image (fun p => p.1 + p.2)).card :=
      congrArg Finset.card (image_weight_eliahouEdges S).symm
    _ ≤ S.eliahouEdges.card := Finset.card_image_le

/-- The paper's edge/loop accounting identity. -/
theorem card_trueEdges_add_lambda (S : NS) :
    S.eliahouTrueEdges.card + S.eliahouLambda = S.eliahouEdges.card := by
  have hloops : S.eliahouLoops =
      (S.eliahouEdges).filter (fun p => ¬p.1 < p.2) := by
    ext p
    have hp := mem_schurPairs (A := S.apery) (x := p.1) (y := p.2)
    simp only [eliahouLoops, eliahouEdges, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1, by
        have hple := (mem_schurPairs.mp h.1).2.2.2.2.1
        omega⟩
    · intro h
      exact ⟨h.1, by
        have hple := (mem_schurPairs.mp h.1).2.2.2.2.1
        omega⟩
  unfold eliahouLambda eliahouTrueEdges
  rw [hloops]
  exact Finset.card_filter_add_card_filter_not _

/-- `thm:vertices`, set-theoretic form: the endvertices are precisely the
non-maximal elements of `Q(S)`. -/
theorem eliahouVertices_eq_nonMaximalQ (S : NS) :
    S.eliahouVertices = S.nonMaximalQ := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hxap, hx0, y, hyap, hy0, hxyap⟩
    change x ∈ S.Q.filter S.IsNonMaximalQ
    apply Finset.mem_filter.mpr
    refine ⟨mem_Q.mpr ⟨hxap, hx0⟩, x + y, mem_Q.mpr ⟨hxyap, by omega⟩, by omega, ?_⟩
    simpa using ((S.mem_apery).1 hyap).1
  · intro hx
    change x ∈ S.Q.filter S.IsNonMaximalQ at hx
    rcases Finset.mem_filter.mp hx with ⟨hxQ, z, hzQ, hxz, hdiff⟩
    have hxap := (mem_Q.mp hxQ).1
    have hx0 := (mem_Q.mp hxQ).2
    have hzap := (mem_Q.mp hzQ).1
    let y := z - x
    have hypos : 0 < y := by dsimp [y]; omega
    have hsum : z = x + y := by dsimp [y]; omega
    have hyap : y ∈ S.apery := (S.mem_apery).2
      (isApery_right_of_add ((S.mem_apery).1 hzap)
        ((S.mem_apery).1 hxap).1 hdiff (by omega) hypos hsum)
    apply Finset.mem_filter.mpr
    exact ⟨hxap, hx0, y, hyap, by omega, by simpa [hsum] using hzap⟩

/-- `Q(S)` has `m-1` elements. -/
theorem card_Q (S : NS) : S.Q.card = S.mult - 1 := by
  unfold Q
  rw [Finset.card_erase_of_mem ((S.mem_apery).2 S.isApery_zero), S.apery_card]

/-- Exact vertex count with the maximal-element count made explicit. -/
theorem card_eliahouVertices (S : NS) :
    S.eliahouVertices.card = S.mult - 1 - S.maximalQ.card := by
  classical
  have hcard := Finset.card_filter_add_card_filter_not
    (s := S.Q) S.IsNonMaximalQ
  rw [eliahouVertices_eq_nonMaximalQ]
  unfold nonMaximalQ maximalQ
  have hQ := card_Q S
  omega

/-- In particular, a unique maximal element gives `m-2` vertices. -/
theorem card_eliahouVertices_of_maximalQ_card_one (S : NS)
    (h : S.maximalQ.card = 1) : S.eliahouVertices.card = S.mult - 2 := by
  have hcard := card_eliahouVertices S
  have hm := S.mult_pos
  omega

end NumericalSemigroup.NS
