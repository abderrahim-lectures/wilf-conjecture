import NumericalSemigroup.Paper16FamilyLabels2
import NumericalSemigroup.Paper16GraphBounds
import NumericalSemigroup.Paper16M3IndexCounting

/-!
# The quadratic Eliahou family

For `familyNS a a`, the multiplicity is `m = 2*a+1`.  We identify the
Eliahou edges with `Paper16.Graph.quadraticEdges a`.  All the graph invariants
in `prop:quadraticrank`, including connectivity, are then proved for the actual
numerical semigroup rather than only for the index model.
-/

open scoped BigOperators
open Finset
open _root_.Paper16

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A displayed first-level element belongs to the Apéry set. -/
lemma quadratic_first_mem_apery {a i : ℕ} (ha : 0 < a)
    (hi : i ∈ Finset.Icc 1 a) :
    (a + a + 1) + i ∈ (familyNS a a ha).apery := by
  -- Rewrite the Apéry set using the depth-two family description.
  rw [familyNS_apery a a ha ha]
  -- The element is in the first displayed image, hence in the union.
  simp only [familyApery, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨i, hi, rfl⟩)

/-- Every Apéry element of the diagonal family is at most `3*m-1`. -/
lemma quadratic_mem_apery_le {a x : ℕ} (ha : 0 < a)
    (hx : x ∈ (familyNS a a ha).apery) : x ≤ 3 * (a + a + 1) - 1 := by
  -- Expand the three possible kinds of displayed Apéry elements.
  rw [familyNS_apery a a ha ha] at hx
  simp only [familyApery, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_Icc] at hx
  -- In each case the claimed bound is linear arithmetic.
  rcases hx with rfl | ⟨i, ⟨hi1, hia⟩, rfl⟩ | ⟨j, ⟨hj1, hja⟩, rfl⟩ <;>
    omega

/-- A sum of two first-level elements is Apéry exactly when its index sum is
at least `a+1`.  The upper bound `i+j ≤ 2*a` is automatic. -/
lemma quadratic_first_add_mem_apery_iff {a i j : ℕ} (ha : 0 < a)
    (hi : i ∈ Finset.Icc 1 a) (hj : j ∈ Finset.Icc 1 a) :
    ((a + a + 1) + i) + ((a + a + 1) + j) ∈ (familyNS a a ha).apery ↔
      a + 1 ≤ i + j := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  -- Expand the target Apéry set into its displayed elements.
  rw [familyNS_apery a a ha ha]
  simp only [familyApery, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hsum
    -- Zero and the first level are too small to equal the displayed sum.
    rcases hsum with hzero | ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
    · omega
    · omega
    -- On the second level, equality is equivalent to `i+j=a+k`.
    · omega
  · intro hij
    -- Use the second-level index `k=i+j-a`, which lies in `[1,a]`.
    apply Or.inr
    apply Or.inr
    refine ⟨i + j - a, ⟨by omega, by omega⟩, ?_⟩
    omega

/-- The actual Eliahou edge finset is the image of the quadratic index-model
edge finset under `(i,j) ↦ (m+i,m+j)`. -/
lemma quadratic_eliahouEdges_eq (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouEdges =
      (Graph.quadraticEdges a).image
        (fun p => ((a + a + 1) + p.1, (a + a + 1) + p.2)) := by
  classical
  ext p
  rcases p with ⟨x, y⟩
  constructor
  · intro hxy
    -- Unpack the canonical Schur-pair membership conditions.
    have h := NS.mem_schurPairs.mp hxy
    have hsumle := quadratic_mem_apery_le ha h.2.2.2.2.2
    have hx := h.1
    have hy := h.2.2.1
    rw [familyNS_apery a a ha ha] at hx hy
    simp only [familyApery, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc] at hx hy
    -- Nonzero rules out the inserted zero; sums involving level two are too
    -- large to be Apéry, leaving only a pair of first-level elements.
    rcases hx with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hy with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    all_goals try omega
    -- For two first-level elements, translate every condition to indices.
    apply Finset.mem_image.mpr
    refine ⟨(i, j), ?_, rfl⟩
    apply Graph.mem_quadraticEdges.mpr
    have hsum := h.2.2.2.2.2
    have hcond := (quadratic_first_add_mem_apery_iff ha
      (Finset.mem_Icc.mpr hi) (Finset.mem_Icc.mpr hj)).mp hsum
    have hxy' := h.2.2.2.2.1
    exact ⟨by omega, by omega, by omega, hcond⟩
  · intro hxy
    -- An index-model edge has all the bounds needed for a Schur pair.
    rcases Finset.mem_image.mp hxy with ⟨⟨i, j⟩, hij, hp⟩
    have hp' := Prod.mk_inj.mp hp
    dsimp at hp'
    rcases hp' with ⟨rfl, rfl⟩
    have hij' := Graph.mem_quadraticEdges.mp hij
    apply NS.mem_schurPairs.mpr
    refine ⟨quadratic_first_mem_apery ha (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      by omega,
      quadratic_first_mem_apery ha (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      by omega, by omega, ?_⟩
    exact (quadratic_first_add_mem_apery_iff ha
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hij'.2.2.2

/-- The edge cardinality agrees with the quadratic index model. -/
lemma quadratic_eliahouEdges_card (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouEdges.card = (Graph.quadraticEdges a).card := by
  classical
  rw [quadratic_eliahouEdges_eq]
  -- Addition of the same multiplicity is injective in each coordinate.
  apply Finset.card_image_of_injective
  intro p q hpq
  apply Prod.ext
  · have h := congrArg Prod.fst hpq
    dsimp at h
    omega
  · have h := congrArg Prod.snd hpq
    dsimp at h
    omega

/-- The actual loop finset is the diagonal image of the index-model loops. -/
lemma quadratic_eliahouLoops_eq (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouLoops =
      (Graph.quadraticLoopIndices a).image
        (fun i => ((a + a + 1) + i, (a + a + 1) + i)) := by
  classical
  ext p
  rcases p with ⟨x, y⟩
  constructor
  · intro hxy
    -- A loop is first of all an edge, so use the edge identification.
    have hedge := (Finset.mem_filter.mp hxy).1
    have heq := (Finset.mem_filter.mp hxy).2
    rw [quadratic_eliahouEdges_eq] at hedge
    rcases Finset.mem_image.mp hedge with ⟨⟨i, j⟩, hij, hp⟩
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    dsimp at hp1 hp2
    have hij' := Graph.mem_quadraticEdges.mp hij
    have hji : i = j := by omega
    subst j
    -- Diagonality and the edge inequality are precisely the loop predicate.
    apply Finset.mem_image.mpr
    refine ⟨i, Graph.mem_quadraticLoopIndices.mpr ⟨by omega, by omega, by omega⟩, ?_⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro hxy
    -- Conversely, every index-model loop gives an actual diagonal edge.
    rcases Finset.mem_image.mp hxy with ⟨i, hi, hp⟩
    have hp' := Prod.mk_inj.mp hp
    rcases hp' with ⟨rfl, rfl⟩
    have hi' := Graph.mem_quadraticLoopIndices.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨?_, rfl⟩
    rw [quadratic_eliahouEdges_eq]
    apply Finset.mem_image.mpr
    refine ⟨(i, i), Graph.mem_quadraticEdges.mpr
      ⟨by omega, by omega, by omega, by omega⟩, rfl⟩

/-- `λ(G(S_a)) = ⌈a/2⌉`, written with natural division as `(a+1)/2`. -/
lemma quadratic_eliahouLambda (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouLambda = (a + 1) / 2 := by
  classical
  unfold NS.eliahouLambda
  rw [quadratic_eliahouLoops_eq]
  rw [Finset.card_image_of_injective]
  · exact Graph.card_quadraticLoopIndices a
  -- The diagonal map is injective because its first coordinate is injective.
  · intro i j hij
    have h := congrArg Prod.fst hij
    dsimp at h
    omega

/-- The endvertices are exactly the displayed first Apéry level. -/
lemma quadratic_eliahouVertices_eq (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouVertices =
      (Finset.Icc 1 a).image (fun i => (a + a + 1) + i) := by
  classical
  ext x
  constructor
  · intro hx
    -- Choose a second nonzero Apéry element making an Apéry sum with `x`.
    rcases Finset.mem_filter.mp hx with ⟨hxap, hx0, y, hyap, hy0, hxyap⟩
    -- Order the pair either way and apply the edge identification.
    rcases le_total x y with hxy | hyx
    · have hedge : (x, y) ∈ (familyNS a a ha).eliahouEdges :=
        NS.mem_schurPairs.mpr ⟨hxap, hx0, hyap, hy0, hxy, hxyap⟩
      rw [quadratic_eliahouEdges_eq] at hedge
      rcases Finset.mem_image.mp hedge with ⟨⟨i, j⟩, hij, hp⟩
      have hp1 := congrArg Prod.fst hp
      dsimp at hp1
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_Icc.mpr ⟨(Graph.mem_quadraticEdges.mp hij).1, by
        have h := Graph.mem_quadraticEdges.mp hij
        omega⟩, hp1⟩
    · have hedge : (y, x) ∈ (familyNS a a ha).eliahouEdges :=
        NS.mem_schurPairs.mpr ⟨hyap, hy0, hxap, hx0, hyx, by
          simpa only [Nat.add_comm] using hxyap⟩
      rw [quadratic_eliahouEdges_eq] at hedge
      rcases Finset.mem_image.mp hedge with ⟨⟨i, j⟩, hij, hp⟩
      have hp2 := congrArg Prod.snd hp
      dsimp at hp2
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_Icc.mpr ⟨by
        have h := Graph.mem_quadraticEdges.mp hij
        omega, (Graph.mem_quadraticEdges.mp hij).2.2.1⟩, hp2⟩
  · intro hx
    -- For `x=m+i`, the vertex `m+a` is always a valid edge partner.
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    have haIcc : a ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    refine ⟨quadratic_first_mem_apery ha hi, by omega,
      (a + a + 1) + a, quadratic_first_mem_apery ha haIcc, by omega, ?_⟩
    exact (quadratic_first_add_mem_apery_iff ha hi haIcc).mpr (by omega)

/-- The quadratic family has exactly `a` Eliahou vertices. -/
lemma quadratic_eliahouVertices_card (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouVertices.card = a := by
  classical
  rw [quadratic_eliahouVertices_eq]
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    dsimp at hij
    omega

/-- The simple graph underlying the quadratic loopy graph is connected:
the last first-level vertex is adjacent to every other vertex. -/
lemma quadratic_eliahouComponents (a : ℕ) (ha : 0 < a) :
    (familyNS a a ha).eliahouComponents = 1 := by
  classical
  let S := familyNS a a ha
  -- The last displayed first-level element is indeed an endvertex.
  have haIcc : a ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hcenter : (a + a + 1) + a ∈ S.eliahouVertices := by
    rw [quadratic_eliahouVertices_eq]
    exact Finset.mem_image.mpr ⟨a, haIcc, rfl⟩
  let center : ↥S.eliahouVertices := ⟨(a + a + 1) + a, hcenter⟩
  have hconnected : S.eliahouSimpleGraph.Connected := by
    -- It suffices to reach every vertex from this chosen center.
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨center, ?_⟩
    intro x
    have hx : x.1 ∈ (Finset.Icc 1 a).image (fun i => (a + a + 1) + i) := by
      rw [← quadratic_eliahouVertices_eq a ha]
      exact x.2
    rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
    have hi' := Finset.mem_Icc.mp hi
    by_cases hia : i = a
    · -- At the center itself, reachability is reflexive.
      have hcx : center = x := by
        apply Subtype.ext
        dsimp [center]
        omega
      rw [hcx]
    · -- Otherwise the center and `m+i` are distinct and adjacent.
      apply SimpleGraph.Adj.reachable
      change center ≠ x ∧ center.1 + x.1 ∈ S.apery
      refine ⟨?_, ?_⟩
      · intro hcx
        have hval := congrArg Subtype.val hcx
        dsimp [center] at hval
        omega
      · dsimp [center]
        rw [← hix]
        exact (quadratic_first_add_mem_apery_iff ha haIcc hi).mpr (by omega)
  -- Mathlib identifies a one-component simple graph with a connected graph.
  unfold NS.eliahouComponents
  exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconnected

/-- The actual graph cycle rank is exactly the quadratic index-model beta. -/
lemma quadratic_graphCycleRank (a : ℕ) (ha : 0 < a) :
    graphCycleRank (familyNS a a ha) = Graph.quadraticBeta a := by
  -- Substitute the three proved graph-invariant identities.
  unfold graphCycleRank Graph.quadraticBeta Graph.cycleRank
  rw [quadratic_eliahouEdges_card, quadratic_eliahouVertices_card,
    quadratic_eliahouComponents]

/-- **Paper 16, `prop:quadraticrank`**.  For `S_a=familyNS a a`, all displayed
Eliahou invariants have the stated values, and the cycle rank has the stated
even and odd formulas. -/
theorem prop_quadraticrank (a : ℕ) (ha : 2 ≤ a) :
    let S := familyNS a a (show 0 < a by omega)
    S.embeddingDim = a + 1 ∧ type S = a ∧
    S.eliahouLambda = (a + 1) / 2 ∧
    S.eliahouVertices.card = a ∧ S.eliahouComponents = 1 ∧
    (∀ k : ℕ, a = 2 * k →
      graphCycleRank S = (k : ℤ) ^ 2 - (k : ℤ) + 1) ∧
    (∀ k : ℕ, a = 2 * k + 1 →
      graphCycleRank S = (k : ℤ) ^ 2 + 1) := by
  intro S
  have ha0 : 0 < a := by omega
  -- Proposition `prop:depth2` specializes with `max 0 (a-a)=0`.
  rcases prop_depth2 a a ha0 ha0 with
    ⟨hq, hrho, hc, hap, hX1, hX2, hL, hP, hp, he, hdq⟩
  have he' : S.embeddingDim = a + 1 := by
    simpa only [Nat.sub_self, max_self, Nat.add_zero] using he
  -- The general vertex/type formula and `|V|=a` force `type S=a`.
  have hvt := (thm_vertices S).2
  rw [quadratic_eliahouVertices_card, familyNS_mult] at hvt
  have ht : type S = a := by omega
  -- The even and odd assertions follow from the already-proved arithmetic.
  have hbeta : graphCycleRank S = Graph.quadraticBeta a :=
    quadratic_graphCycleRank a ha0
  refine ⟨he', ht, quadratic_eliahouLambda a ha0,
    quadratic_eliahouVertices_card a ha0, quadratic_eliahouComponents a ha0,
    ?_, ?_⟩
  · intro k hak
    rw [hbeta, hak]
    exact Graph.quadraticBeta_two_mul k
  · intro k hak
    rw [hbeta, hak]
    exact Graph.quadraticBeta_two_mul_add_one k

end

end Paper16
end NumericalSemigroup
