import NumericalSemigroup.Paper19Basic
import NumericalSemigroup.Paper32EasyCore

/-!
# Paper 19: core definitions and bridges

This module sets up the Paper 19 (`wilf-graph-type`) vocabulary on top of
`Paper19Basic` (the ported graph-type development) and `Paper32EasyCore`:

* Eliahou's graph edge pairs `edgePairs S`, decomposable Apéry set
  `decomposableApery19 S`, loops `loopPairs S`, degree `graphDegree S`;
* the vertex count `graphK S`, the matching invariant `vm S`, the normality
  number `nu S`, and the edge-count function `graphEdgeCount S`;
* the explicit recalled-source propositions `RecEliahou1`, `RecEliahouMatching`
  and `RecKliem` used as hypotheses for recalled results.

No new axiom is introduced; each `Rec*` is an ordinary `Prop`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace NS

noncomputable section

/-! ## Graph definitions -/

/-- Canonical unordered pairs `(x,y)` with `x ≤ y` of Eliahou's loopy graph:
both entries are nonzero Apéry elements and their sum is again Apéry. -/
def edgePairs (S : NS) : Finset (ℕ × ℕ) :=
  ((S.apery.erase 0) ×ˢ (S.apery.erase 0)).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 ∈ S.apery)

/-- `X ∩ D`: decomposable Apéry elements, i.e. Apéry elements expressible as a
sum of two positive elements of `S`. -/
def decomposableApery19 (S : NS) : Finset ℕ := by
  classical
  exact S.apery.filter (fun x =>
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ x = a + b)

/-- The loops of `G(S)`, represented by diagonal pairs `(x,x)`. -/
def loopPairs (S : NS) : Finset (ℕ × ℕ) :=
  S.edgePairs.filter (fun p => p.1 = p.2)

/-- The vertex set of `G(S)` (as a finset), identified with `graphVerts`. -/
def graphVertexSet (S : NS) : Finset ℕ := S.graphVerts

/-- The number `K = |V(G(S))|` of vertices of `G(S)`. -/
def graphK (S : NS) : ℕ := S.graphVertexSet.card

/-- The number of edges of `G(S)` (loops count once). -/
def graphEdgeCount (S : NS) : ℕ := S.edgePairs.card

/-- The number `λ(G(S))` of loops. -/
def graphLambda (S : NS) : ℕ := S.loopPairs.card

/-- The degree of `x` in `G(S)` (a loop is counted once). -/
def graphDegree (S : NS) (x : ℕ) : ℕ :=
  (S.edgePairs.filter (fun p => p.1 = x ∨ p.2 = x)).card

/-- `x` is a loopy vertex of `G(S)`. -/
def isLoopyVertex (S : NS) (x : ℕ) : Prop :=
  (x, x) ∈ S.edgePairs

/-! ## Bridge identifications with the Paper 32 graph API -/

/-- The Paper 19 edge-pair finset is exactly the Paper 32 `EdgeFinset`. -/
lemma edgePairs_eq_EdgeFinset (S : NS) :
    S.edgePairs = Paper28MatchingBound.EdgeFinset S := by
  rfl

/-- The Paper 19 decomposable Apéry set is exactly Paper 32's `X ∩ D`. -/
lemma decomposableApery1919_eq_XcapD (S : NS) :
    S.decomposableApery19 = Paper32.XcapD S := by
  classical
  ext x
  constructor
  · intro hx
    rw [decomposableApery19, Finset.mem_filter] at hx
    rcases hx with ⟨hxap, a, b, haS, hbS, hapos, hbpos, hxab⟩
    rw [Paper32.mem_XcapD]
    refine ⟨?_, ?_⟩
    · rw [Paper32.mem_Xap]
      refine ⟨hxap, ?_⟩
      intro hx0
      subst hx0
      omega
    · exact ⟨a, b, haS, hbS, hapos, hbpos, hxab⟩
  · intro hx
    rw [Paper32.mem_XcapD] at hx
    rcases hx with ⟨hxX, hxdec⟩
    rw [Paper32.mem_Xap] at hxX
    rcases hxdec with ⟨a, b, haS, hbS, hapos, hbpos, hxab⟩
    rw [decomposableApery19, Finset.mem_filter]
    exact ⟨hxX.1, a, b, haS, hbS, hapos, hbpos, hxab⟩

/-- The Paper 19 vertex set is exactly Paper 28's `Vfinset`. -/
lemma graphVertexSet_eq_Vfinset (S : NS) :
    S.graphVertexSet = Paper28MatchingBound.Vfinset S := by
  classical
  ext x
  constructor
  · intro hx
    unfold graphVertexSet at hx
    rw [mem_graphVerts] at hx
    rcases hx with ⟨hxap, hx0, y, hyap, hy0, hxyap, hxy0⟩
    rw [Paper28MatchingBound.mem_Vfinset]
    refine ⟨?_, ?_⟩
    · rw [Paper28MatchingBound.mem_Xstar]
      exact ⟨hxap, hx0⟩
    · refine ⟨y, ?_, hxyap⟩
      rw [Paper28MatchingBound.mem_Xstar]
      exact ⟨hyap, hy0⟩
  · intro hx
    rw [Paper28MatchingBound.mem_Vfinset] at hx
    rcases hx with ⟨hxX, y, hyX, hxyap⟩
    rw [Paper28MatchingBound.mem_Xstar] at hxX hyX
    unfold graphVertexSet
    rw [mem_graphVerts]
    exact ⟨hxX.1, hxX.2, y, hyX.1, hyX.2, hxyap, by omega⟩

/-- The Paper 19 vertex count equals the Paper 32 `Vfinset` cardinal. -/
lemma graphK_eq_Vfinset_card (S : NS) :
    S.graphK = (Paper28MatchingBound.Vfinset S).card := by
  rw [graphK, graphVertexSet_eq_Vfinset]

/-- Every edge pair has both endpoints in the vertex set. -/
lemma edgePairs_endpoints_mem_graphVertexSet (S : NS) {p : ℕ × ℕ}
    (hp : p ∈ S.edgePairs) : p.1 ∈ S.graphVertexSet ∧ p.2 ∈ S.graphVertexSet := by
  have hp' : p ∈ Paper28MatchingBound.EdgeFinset S := by
    rwa [← edgePairs_eq_EdgeFinset]
  have h := Paper28MatchingBound.edge_endpts_subset_V S hp'
  rw [graphVertexSet_eq_Vfinset]
  exact h

/-- The graph vertex count is `|V(G(S))|`. -/
lemma graphK_card_eq (S : NS) : S.graphK = S.graphVerts.card := rfl

/-! ## Matching and normality invariants -/

/-- `vm(G(S))`: maximum number of vertices covered by a loopy matching. -/
def vm (S : NS) : ℕ := Paper32.vm S

/-- An edge is normal if `δ(x)+δ(y) ≥ q`. -/
def normalEdge (S : NS) (p : ℕ × ℕ) : Prop :=
  S.q ≤ Paper28MatchingBound.depth S p.1 + Paper28MatchingBound.depth S p.2

/-- `ν(G(S))`: maximum number of vertices touched by normal edges among
vertex-maximal matchings. -/
def nu (S : NS) : ℕ := by
  classical
  exact (Paper28MatchingBound.EdgeFinset S).powerset.sup
    (fun M => if Paper32.IsMatching S M ∧
        Paper32.covered M = Paper32.vm S then
      ((M.filter (normalEdge S)).biUnion Paper28MatchingBound.endpts).card
    else 0)

/-- `vm(G(S)) ≤ |V(G(S))|`. -/
lemma vm_le_graphK (S : NS) : S.vm ≤ S.graphK := by
  rw [graphK_eq_Vfinset_card]
  exact Paper32.vm_le_Vcard S

end

end NS

namespace Paper19

/-! ## Recalled source results as explicit propositions -/

/-- Eliahou 2020, Theorem 1: `|P| ≥ m/3` implies `W(S) ≥ 0`. -/
def RecEliahou1 : Prop :=
  ∀ S : NS, S.mult ≤ 3 * S.embeddingDim → 0 ≤ S.W

/-- Eliahou 2020, Theorem 37: the matching lower bound for `τ(X)`. -/
def RecEliahouMatching (S : NS) : Prop :=
  (2 : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≥
    (S.vm : ℤ) * ((S.q : ℤ) - 1) + (S.nu : ℤ) +
      2 * ((S.graphK : ℤ) - (S.vm : ℤ))

/-- The five small-multiplicity conditions of Delgado–Eliahou–Fromentin 2025,
Theorem 1.1. -/
def KliemCondition (S : NS) : Prop :=
  S.embeddingDim ≤ 3 ∨ S.conductor ≤ 3 * S.mult ∨
    S.mult ≤ 3 * S.embeddingDim ∨ S.L.card ≤ 12 ∨ S.mult ≤ 19

/-- Recalled Delgado–Eliahou–Fromentin 2025, Theorem 1.1. -/
def RecKliem : Prop :=
  ∀ S : NS, KliemCondition S → 0 ≤ S.W

end Paper19
end NumericalSemigroup
