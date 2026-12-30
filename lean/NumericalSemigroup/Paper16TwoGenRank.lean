import NumericalSemigroup.Paper16GraphBounds
import NumericalSemigroup.Paper16M3IndexCounting
import NumericalSemigroup.Paper32FamiliesTwoGen

/-!
# Exact Eliahou graphs for geometric Apéry sets

This file identifies the Eliahou graph of a numerical semigroup whose Apéry
set is `{0,b,...,(m-1)b}` with the finite index model `Paper16.Graph.indexPairs`.
All numerical statements are proved over the actual semigroup graph, not merely
in the index model.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- `S` has multiplicity `m` and geometric Apéry table `i ↦ i*b`. -/
def HasGeometricApery (S : NS) (m b : ℕ) : Prop :=
  S.mult = m ∧ ∀ x : ℕ, x ∈ S.apery ↔ ∃ i : ℕ, i < m ∧ x = i * b

/-- Multiplication by a positive natural number is injective on indices. -/
lemma index_mul_inj {b i j : ℕ} (hb : 0 < b) (h : i * b = j * b) : i = j := by
  -- Cancel the common positive right factor.
  exact Nat.eq_of_mul_eq_mul_right hb h

/-- The canonical scaled-pair map is injective when `b` is positive. -/
lemma scaledPair_injective {b : ℕ} (hb : 0 < b) :
    Function.Injective (fun p : ℕ × ℕ => (p.1 * b, p.2 * b)) := by
  -- Prove equality in each coordinate after cancelling `b`.
  intro p q h
  apply Prod.ext
  · exact index_mul_inj hb (congrArg Prod.fst h)
  · exact index_mul_inj hb (congrArg Prod.snd h)

/-- The actual Eliahou edge finset is the scaled two-generated index model. -/
theorem eliahouEdges_eq_image_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.eliahouEdges = (_root_.Paper16.Graph.indexPairs (m - 1)).image
      (fun p => (p.1 * b, p.2 * b)) := by
  -- Extensionality reduces to the membership description of Schur pairs.
  classical
  ext p
  rcases p with ⟨x, y⟩
  simp only [NS.eliahouEdges, NS.mem_schurPairs, Finset.mem_image]
  constructor
  · -- Read the three Apéry elements as scaled indices and add their indices.
    rintro ⟨hx, hx0, hy, hy0, hxy, hsum⟩
    rcases (hS.2 x).mp hx with ⟨i, hi, rfl⟩
    rcases (hS.2 y).mp hy with ⟨j, hj, rfl⟩
    rcases (hS.2 (i * b + j * b)).mp hsum with ⟨k, hk, hik⟩
    have hsum' : (i + j) * b = k * b := by
      rw [Nat.add_mul]
      exact hik
    have hijk : i + j = k := index_mul_inj hb hsum'
    have hij : i ≤ j := Nat.le_of_mul_le_mul_right hxy hb
    have hi0 : i ≠ 0 := by
      intro hi0
      exact hx0 (by simp [hi0])
    have hj0 : j ≠ 0 := by
      intro hj0
      exact hy0 (by simp [hj0])
    refine ⟨(i, j), ?_, rfl⟩
    exact _root_.Paper16.Graph.mem_indexPairs.mpr ⟨by omega, hij, by omega⟩
  · -- Conversely, every admissible index pair gives an actual Schur pair.
    rintro ⟨⟨i, j⟩, hp, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have ⟨hi, hij, hsum⟩ := _root_.Paper16.Graph.mem_indexPairs.mp hp
    have hiAp : i * b ∈ S.apery := (hS.2 _).mpr ⟨i, by omega, rfl⟩
    have hjAp : j * b ∈ S.apery := (hS.2 _).mpr ⟨j, by omega, rfl⟩
    have hsumAp : i * b + j * b ∈ S.apery := by
      rw [show i * b + j * b = (i + j) * b by ring]
      exact (hS.2 _).mpr ⟨i + j, by omega, rfl⟩
    exact ⟨hiAp, Nat.mul_ne_zero (by omega) (by omega), hjAp,
      Nat.mul_ne_zero (by omega) (by omega), Nat.mul_le_mul_right b hij, hsumAp⟩

/-- Exact edge cardinality for a geometric Apéry table. -/
theorem card_eliahouEdges_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.eliahouEdges.card = (m - 1) ^ 2 / 4 := by
  -- Rewrite by the index model and use injectivity of scaling.
  classical
  rw [eliahouEdges_eq_image_of_geometric hS hm hb]
  rw [Finset.card_image_of_injective _ (scaledPair_injective hb)]
  exact _root_.Paper16.Graph.card_indexPairs (m - 1)

/-- The actual endvertices are the scaled indices `1,...,m-2`. -/
theorem eliahouVertices_eq_image_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.eliahouVertices = (Finset.Icc 1 (m - 2)).image (fun i => i * b) := by
  -- Extensionality uses only the definition of an endvertex.
  classical
  ext x
  simp only [NS.eliahouVertices, Finset.mem_filter, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · -- A witnessing nonzero summand forces the first index below `m-1`.
    rintro ⟨hx, hx0, y, hy, hy0, hsum⟩
    rcases (hS.2 x).mp hx with ⟨i, hi, rfl⟩
    rcases (hS.2 y).mp hy with ⟨j, hj, rfl⟩
    rcases (hS.2 (i * b + j * b)).mp hsum with ⟨k, hk, hik⟩
    have hsum' : (i + j) * b = k * b := by
      rw [Nat.add_mul]
      exact hik
    have hijk : i + j = k := index_mul_inj hb hsum'
    have hi0 : i ≠ 0 := by
      intro hi0
      exact hx0 (by simp [hi0])
    have hj0 : j ≠ 0 := by
      intro hj0
      exact hy0 (by simp [hj0])
    exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
  · -- Every index `i ≤ m-2` has the witness `j=1`.
    rintro ⟨i, ⟨hi1, hi⟩, rfl⟩
    have hiAp : i * b ∈ S.apery := (hS.2 _).mpr ⟨i, by omega, rfl⟩
    have hbAp : b ∈ S.apery := by
      have h := (hS.2 (1 * b)).mpr ⟨1, by omega, rfl⟩
      simpa only [Nat.one_mul] using h
    have hsumAp : i * b + b ∈ S.apery := by
      rw [show i * b + b = (i + 1) * b by ring]
      exact (hS.2 _).mpr ⟨i + 1, by omega, rfl⟩
    exact ⟨hiAp, Nat.mul_ne_zero (by omega) (by omega), b, hbAp,
      by omega, hsumAp⟩

/-- Exact vertex cardinality for a geometric Apéry table. -/
theorem card_eliahouVertices_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.eliahouVertices.card = m - 2 := by
  -- Scaling is injective on the vertex interval.
  classical
  rw [eliahouVertices_eq_image_of_geometric hS hm hb]
  rw [Finset.card_image_of_injective]
  · simp only [Nat.card_Icc]
    omega
  · intro i j h
    exact index_mul_inj hb h

/-- A geometric Apéry table forces type one, via the vertex formula. -/
theorem type_eq_one_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    type S = 1 := by
  -- Compare the general `m-1-t` formula with the exact `m-2` count.
  have hV := (thm_vertices S).2
  rw [hS.1, card_eliahouVertices_of_geometric hS hm hb] at hV
  omega

/-- The actual loop finset is the scaled diagonal index model. -/
theorem eliahouLoops_eq_image_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.eliahouLoops = (_root_.Paper16.Graph.twoGenLoopIndices (m - 1)).image
      (fun i => (i * b, i * b)) := by
  -- A loop is just a Schur pair whose two coordinates coincide.
  classical
  ext p
  rcases p with ⟨x, y⟩
  simp only [NS.eliahouLoops, Finset.mem_filter, NS.eliahouEdges,
    NS.mem_schurPairs, Finset.mem_image,
    _root_.Paper16.Graph.mem_twoGenLoopIndices, Prod.mk.injEq]
  constructor
  · -- Read the diagonal element and its doubled sum in the Apéry table.
    rintro ⟨⟨hx, hx0, hy, hy0, hxy, hsum⟩, heq⟩
    subst y
    rcases (hS.2 x).mp hx with ⟨i, hi, rfl⟩
    rcases (hS.2 (i * b + i * b)).mp hsum with ⟨k, hk, hik⟩
    have hsum' : (2 * i) * b = k * b := by
      calc
        (2 * i) * b = i * b + i * b := by ring
        _ = k * b := hik
    have h2ik : 2 * i = k := index_mul_inj hb hsum'
    have hi0 : i ≠ 0 := by
      intro hi0
      exact hx0 (by simp [hi0])
    refine ⟨i, ?_, ⟨rfl, rfl⟩⟩
    exact ⟨Nat.one_le_iff_ne_zero.mpr hi0, Nat.le_sub_one_of_lt hi,
      Nat.le_sub_one_of_lt (show 2 * i < m by omega)⟩
  · -- Every admissible diagonal index gives a loop.
    rintro ⟨i, ⟨hi1, hi, h2i⟩, ⟨rfl, rfl⟩⟩
    have hiAp : i * b ∈ S.apery := (hS.2 _).mpr ⟨i, by omega, rfl⟩
    have hsumAp : i * b + i * b ∈ S.apery := by
      rw [show i * b + i * b = (2 * i) * b by ring]
      exact (hS.2 _).mpr ⟨2 * i, by omega, rfl⟩
    exact ⟨⟨hiAp, Nat.mul_ne_zero (by omega) (by omega), hiAp,
      Nat.mul_ne_zero (by omega) (by omega), le_rfl, hsumAp⟩, rfl⟩

/-- Exact number of loops for a geometric Apéry table. -/
theorem eliahouLambda_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.eliahouLambda = (m - 1) / 2 := by
  -- Rewrite loops as an injective image of the diagonal indices.
  classical
  unfold NS.eliahouLambda
  rw [eliahouLoops_eq_image_of_geometric hS hm hb]
  rw [Finset.card_image_of_injective]
  · exact _root_.Paper16.Graph.card_twoGenLoopIndices (m - 1)
  · intro i j h
    have hij : i * b = j * b := congrArg Prod.fst h
    exact index_mul_inj hb hij

/-- Embedding dimension two and a geometric Apéry table give one component. -/
theorem eliahouComponents_eq_one_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b)
    (he : S.embeddingDim = 2) : S.eliahouComponents = 1 := by
  -- The general component bound gives the upper bound `c ≤ e-1 = 1`.
  have hupper := eliahouComponents_le_minimalQ_card S
  rw [S.card_minimalQ, he] at hupper
  -- The scaled index-one vertex makes the component type nonempty.
  have hbV : b ∈ S.eliahouVertices := by
    rw [eliahouVertices_eq_image_of_geometric hS hm hb]
    apply Finset.mem_image.mpr
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.one_mul b⟩
  let v : ↥S.eliahouVertices := ⟨b, hbV⟩
  let _ : Nonempty ↥S.eliahouVertices := ⟨v⟩
  let _ : Nonempty S.eliahouSimpleGraph.ConnectedComponent :=
    SimpleGraph.nonempty_connectedComponent_iff.mpr inferInstance
  have hpos : 0 < S.eliahouComponents := by
    unfold NS.eliahouComponents
    exact Nat.card_pos
  omega

/-- Exact cycle rank for a geometric Apéry table and embedding dimension two. -/
theorem graphCycleRank_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b)
    (he : S.embeddingDim = 2) :
    graphCycleRank S = ((m - 1) ^ 2 / 4 : ℕ) - (m : ℤ) + 3 := by
  -- Identify the actual graph rank with the already evaluated index model.
  have hbeta : graphCycleRank S = _root_.Paper16.Graph.twoGenBeta m := by
    unfold graphCycleRank _root_.Paper16.Graph.twoGenBeta
      _root_.Paper16.Graph.cycleRank
    rw [card_eliahouEdges_of_geometric hS hm hb,
      card_eliahouVertices_of_geometric hS hm hb,
      eliahouComponents_eq_one_of_geometric hS hm hb he,
      _root_.Paper16.Graph.card_indexPairs]
  rw [hbeta]
  exact _root_.Paper16.Graph.twoGenBeta_eq m hm

/-- All conclusions of `thm:twogenrank`, given the Apéry-table interface. -/
theorem thm_twogenrank_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b)
    (he : S.embeddingDim = 2) :
    S.embeddingDim = 2 ∧ type S = 1 ∧
    S.eliahouEdges.card = (m - 1) ^ 2 / 4 ∧
    S.eliahouVertices.card = m - 2 ∧ S.eliahouComponents = 1 ∧
    graphCycleRank S = ((m - 1) ^ 2 / 4 : ℕ) - (m : ℤ) + 3 := by
  -- Assemble the individual transfer theorems without changing any statement.
  exact ⟨he, type_eq_one_of_geometric hS hm hb,
    card_eliahouEdges_of_geometric hS hm hb,
    card_eliahouVertices_of_geometric hS hm hb,
    eliahouComponents_eq_one_of_geometric hS hm hb he,
    graphCycleRank_of_geometric hS hm hb he⟩

/-- The existing `Paper32` two-generated table is geometric with `b=m+1`. -/
theorem hasGeometricApery_paper32_twoGen_succ (m : ℕ) (hm : 2 ≤ m) :
    HasGeometricApery (Paper32Families.twoGenNS m 1 hm (by omega)) m (m + 1) := by
  -- Start with the established Apéry-table theorem from `Paper32`.
  let S := Paper32Families.twoGenNS m 1 hm (by omega)
  have htable := Paper32Families.twoGen_isAperyTable m 1 hm (by omega)
  have hmult : S.mult = m := Paper32Families.twoGen_mult m 1 hm (by omega)
  refine ⟨hmult, ?_⟩
  intro x
  rw [AperyCertificate.apery_eq_image htable, hmult]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · -- On `range m`, the table reduces to `r*(m+1)`.
    rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    simp [Paper32Families.w2, Nat.mod_eq_of_lt hr]
  · -- The converse is the same computation in reverse.
    rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    simp [Paper32Families.w2, Nat.mod_eq_of_lt hr]

/-- `thm:twogenrank` for the actual semigroup `⟨m,m+1⟩`. -/
theorem thm_twogenrank_succ (m : ℕ) (hm : 3 ≤ m) :
    let S := Paper32Families.twoGenNS m 1 (by omega) (by omega)
    S.embeddingDim = 2 ∧ type S = 1 ∧
    S.eliahouEdges.card = (m - 1) ^ 2 / 4 ∧
    S.eliahouVertices.card = m - 2 ∧ S.eliahouComponents = 1 ∧
    graphCycleRank S = ((m - 1) ^ 2 / 4 : ℕ) - (m : ℤ) + 3 := by
  -- Use the geometric transfer theorem and the established embedding dimension.
  intro S
  have hS : HasGeometricApery S m (m + 1) :=
    hasGeometricApery_paper32_twoGen_succ m (by omega)
  have he : S.embeddingDim = 2 :=
    (Paper32Families.thm_two_generated m 1 (by omega) (by omega)).2.2.1
  exact thm_twogenrank_of_geometric hS hm (by omega) he

end
end Paper16
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A geometric Apéry poset has exactly one minimal element, namely `b`. -/
theorem minimalQ_eq_singleton_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.minimalQ = {b} := by
  -- Unfold the finite minimal-element filter and prove both inclusions.
  classical
  ext x
  simp only [NS.minimalQ, Finset.mem_filter, Finset.mem_singleton]
  have hbAp : b ∈ S.apery := by
    have h := (hS.2 (1 * b)).mpr ⟨1, by omega, rfl⟩
    simpa only [Nat.one_mul] using h
  have hbQ : b ∈ S.Q := NS.mem_Q.mpr ⟨hbAp, by omega⟩
  constructor
  · -- Any index above one admits the strictly smaller Apéry element `b`.
    rintro ⟨hxQ, hmin⟩
    rcases (hS.2 x).mp (NS.mem_Q.mp hxQ).1 with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := by
      intro hi0
      exact (NS.mem_Q.mp hxQ).2 (by simp [hi0])
    have hi1 : i = 1 := by
      by_contra hne
      have hi2 : 2 ≤ i := by omega
      apply hmin
      refine ⟨b, hbQ, ?_, ?_⟩
      · calc
          b = 1 * b := (Nat.one_mul b).symm
          _ < i * b := (Nat.mul_lt_mul_right hb).mpr (by omega)
      · have heq : i * b - b = (i - 1) * b := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [heq]
        exact (S.mem_apery.mp ((hS.2 _).mpr ⟨i - 1, by omega, rfl⟩)).1
    rw [hi1, Nat.one_mul]
  · -- No positive scaled index is strictly below the index one.
    intro hx
    subst x
    refine ⟨hbQ, ?_⟩
    rintro ⟨z, hzQ, hzlt, hzS⟩
    rcases (hS.2 z).mp (NS.mem_Q.mp hzQ).1 with ⟨j, hj, rfl⟩
    have hj0 : j ≠ 0 := by
      intro hj0
      exact (NS.mem_Q.mp hzQ).2 (by simp [hj0])
    have hjlt : j < 1 := by
      have hlt : j * b < 1 * b := by simpa only [Nat.one_mul] using hzlt
      exact (Nat.mul_lt_mul_right hb).mp hlt
    omega

/-- A geometric Apéry table forces embedding dimension two. -/
theorem embeddingDim_eq_two_of_geometric {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.embeddingDim = 2 := by
  -- Convert the singleton minimum count through `card_minimalQ = e-1`.
  have hcard := S.card_minimalQ
  rw [minimalQ_eq_singleton_of_geometric hS hm hb, Finset.card_singleton] at hcard
  have hepos := embeddingDim_pos_real S
  omega

/-- `thm:twogenrank` with no separate embedding-dimension hypothesis. -/
theorem thm_twogenrank_of_geometric_auto {S : NS} {m b : ℕ}
    (hS : HasGeometricApery S m b) (hm : 3 ≤ m) (hb : 0 < b) :
    S.embeddingDim = 2 ∧ type S = 1 ∧
    S.eliahouEdges.card = (m - 1) ^ 2 / 4 ∧
    S.eliahouVertices.card = m - 2 ∧ S.eliahouComponents = 1 ∧
    graphCycleRank S = ((m - 1) ^ 2 / 4 : ℕ) - (m : ℤ) + 3 := by
  -- The geometric table itself supplies the missing embedding-dimension fact.
  exact thm_twogenrank_of_geometric hS hm hb
    (embeddingDim_eq_two_of_geometric hS hm hb)

end
end Paper16
end NumericalSemigroup
