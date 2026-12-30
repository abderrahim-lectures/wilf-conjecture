import NumericalSemigroup.Paper16TwoGenRankGeneral
import NumericalSemigroup.Paper16M4Family
import NumericalSemigroup.Paper30KunzInvariants

/-!
# The `m=17` counterexample to the four-term linear cycle-rank bound

The Kunz vector is `(1^12,2^4)`, represented by `depthTwoNS 16 0 U` with
`U={1,...,12}`.  After proving its Apéry set equals a computable finite image,
all edge, vertex, and loop computations are checked by `decide` on explicit
finsets.  Connectedness is certified by a Hamiltonian path.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup.Paper30Census
open NumericalSemigroup.Paper30Walls

namespace NumericalSemigroup
namespace Paper16

noncomputable section

/-- The twelve residues having Kunz coordinate one. -/
def linearBoundU : Finset ℕ := Finset.Icc 1 12

/-- The depth-two side condition is valid for `N=16`, `rho=0`. -/
lemma linearBound_hm : 2 ≤ 16 + 0 + 1 := by norm_num

/-- The actual numerical semigroup with Kunz vector `(1^12,2^4)`. -/
noncomputable def linearBoundNS : NS :=
  _root_.Paper16.depthTwoNS 16 0 linearBoundU linearBound_hm

/-- Its multiplicity is `N+rho+1=17`. -/
lemma linearBoundNS_mult : linearBoundNS.mult = 17 := by
  exact _root_.Paper16.depthTwoNS_mult 16 0 linearBoundU linearBound_hm

/-- The explicit Apéry value in residue `r<17`. -/
def linearBoundW (r : ℕ) : ℕ :=
  if r = 0 then 0 else r + 17 * (if r ≤ 12 then 1 else 2)

/-- The dictionary Apéry representative equals the explicit value. -/
lemma linearBound_aperyRep_of_lt {r : ℕ} (hr : r < 17) :
    linearBoundNS.aperyRep ⟨r, by rw [linearBoundNS_mult]; exact hr⟩ =
      linearBoundW r := by
  -- Specialize the general depth-two representative formula.
  have h := _root_.Paper16.depthTwoNS_aperyRep_of_lt 16 0 linearBoundU
    linearBound_hm (by omega : r < 16 + 0 + 1)
  by_cases hr0 : r = 0
  · -- Residue zero has Apéry value zero.
    subst r
    simpa [linearBoundNS, linearBoundW, _root_.Paper16.depthTwoX] using h
  · by_cases hr12 : r ≤ 12
    · -- Nonzero residues at most twelve belong to `U` and have coordinate one.
      have hr1 : 1 ≤ r := by omega
      have hrU : r ∈ linearBoundU := by
        simp [linearBoundU, hr1, hr12]
      simpa [linearBoundNS, linearBoundW, _root_.Paper16.depthTwoX,
        hr0, hr12, hrU] using h
    · -- Residues thirteen through sixteen have coordinate two.
      have hrU : r ∉ linearBoundU := by
        simp [linearBoundU, hr12]
      have hrN : ¬16 < r := by omega
      simpa [linearBoundNS, linearBoundW, _root_.Paper16.depthTwoX,
        hr0, hr12, hrU, hrN] using h

/-- The Apéry set is a computable image of the seventeen residues. -/
lemma linearBoundNS_apery :
    linearBoundNS.apery = (Finset.range 17).image linearBoundW := by
  -- Reindex the canonical Apéry representatives by their residue.
  classical
  ext x
  rw [_root_.Paper16.mem_apery_iff_exists_rep]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hrep⟩
    have hr : r.1 < 17 := lt_of_lt_of_eq r.2 linearBoundNS_mult
    refine ⟨r.1, hr, ?_⟩
    have hval := linearBound_aperyRep_of_lt hr
    have hfin : (⟨r.1, lt_of_lt_of_eq hr linearBoundNS_mult.symm⟩ :
        Fin linearBoundNS.mult) = r := Fin.ext rfl
    rw [hfin] at hval
    exact hval.symm.trans hrep
  · rintro ⟨r, hr, rfl⟩
    let rf : Fin linearBoundNS.mult := ⟨r, lt_of_lt_of_eq hr linearBoundNS_mult.symm⟩
    exact ⟨rf, linearBound_aperyRep_of_lt hr⟩

/-- The twenty-two edges in the explicit index model. -/
def linearBoundIndexEdges : Finset (ℕ × ℕ) :=
  {(1,12), (2,11), (2,12), (3,10), (3,11), (3,12),
   (4,9), (4,10), (4,11), (4,12), (5,8), (5,9), (5,10), (5,11),
   (6,7), (6,8), (6,9), (6,10), (7,7), (7,8), (7,9), (8,8)}

/-- The actual numeric edges, obtained from indices by `i ↦ 17+i`. -/
def linearBoundEdges : Finset (ℕ × ℕ) :=
  linearBoundIndexEdges.image (fun p => (17 + p.1, 17 + p.2))

/-- The actual Eliahou edges are exactly the certified twenty-two pairs. -/
lemma linearBoundNS_edges : linearBoundNS.eliahouEdges = linearBoundEdges := by
  -- This is a finite computation after replacing the Apéry set by its image.
  unfold NS.eliahouEdges
  rw [linearBoundNS_apery]
  decide

/-- There are exactly twenty-two edges. -/
lemma linearBoundNS_edges_card : linearBoundNS.eliahouEdges.card = 22 := by
  rw [linearBoundNS_edges]
  decide

/-- The twelve actual endvertices. -/
def linearBoundVertices : Finset ℕ :=
  (Finset.Icc 1 12).image (fun i => 17 + i)

/-- The actual Eliahou vertices are exactly the certified twelve values. -/
lemma linearBoundNS_vertices : linearBoundNS.eliahouVertices = linearBoundVertices := by
  -- This is another finite computation over the explicit Apéry image.
  unfold NS.eliahouVertices
  rw [linearBoundNS_apery]
  decide

/-- There are exactly twelve endvertices. -/
lemma linearBoundNS_vertices_card : linearBoundNS.eliahouVertices.card = 12 := by
  rw [linearBoundNS_vertices]
  decide

/-- The two loops, at indices seven and eight. -/
def linearBoundLoops : Finset (ℕ × ℕ) := {(24,24), (25,25)}

/-- The actual loop finset is the certified diagonal pair set. -/
lemma linearBoundNS_loops : linearBoundNS.eliahouLoops = linearBoundLoops := by
  -- Filter the already identified edge set by equality of coordinates.
  unfold NS.eliahouLoops
  rw [linearBoundNS_edges]
  decide

/-- The loop number is two. -/
lemma linearBoundNS_lambda : linearBoundNS.eliahouLambda = 2 := by
  unfold NS.eliahouLambda
  rw [linearBoundNS_loops]
  decide

/-- The row checker computes embedding dimension thirteen. -/
lemma linearBoundNS_embeddingDim : linearBoundNS.embeddingDim = 13 := by
  -- Use the semantic correctness theorem for the computable Kunz row.
  have he := rowOf_e_eq 17 (_root_.Paper16.kunzList 16 0 linearBoundU)
    (_root_.Paper16.isKunzList_depthTwo 16 0 linearBoundU linearBound_hm)
  have hrow : (rowOf 17 (_root_.Paper16.kunzList 16 0 linearBoundU)).e = 13 := by
    decide
  rw [hrow] at he
  exact he.symm

/-- The vertex formula gives type four. -/
lemma linearBoundNS_type : type linearBoundNS = 4 := by
  -- Compare `|V|=m-1-t` with the computed values `|V|=12` and `m=17`.
  have hV := (thm_vertices linearBoundNS).2
  rw [linearBoundNS_mult, linearBoundNS_vertices_card] at hV
  omega

end
end Paper16
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper16

noncomputable section

/-- Package an admissible index as a vertex of the actual Eliahou graph. -/
def linearBoundVertex (i : ℕ) (hi : i ∈ Finset.Icc 1 12) :
    ↥linearBoundNS.eliahouVertices :=
  ⟨17 + i, by
    rw [linearBoundNS_vertices, linearBoundVertices]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

/-- Any distinct indices with sum in `[13,16]` give an actual graph adjacency. -/
lemma linearBound_adj (i j : ℕ) (hi : i ∈ Finset.Icc 1 12)
    (hj : j ∈ Finset.Icc 1 12) (hne : i ≠ j)
    (hsum : 13 ≤ i + j ∧ i + j ≤ 16) :
    linearBoundNS.eliahouSimpleGraph.Adj (linearBoundVertex i hi)
      (linearBoundVertex j hj) := by
  -- The two numeric vertices are distinct because their indices are distinct.
  constructor
  · intro heq
    have hval := congrArg Subtype.val heq
    dsimp [linearBoundVertex] at hval
    omega
  · -- Their sum is the second-level Apéry value in residue `i+j`.
    change 17 + i + (17 + j) ∈ linearBoundNS.apery
    rw [linearBoundNS_apery]
    apply Finset.mem_image.mpr
    refine ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
    have hgt : ¬i + j ≤ 12 := by omega
    have h00 : ¬(i = 0 ∧ j = 0) := by omega
    calc
      linearBoundW (i + j) = (i + j) + 17 * 2 := by
        simp [linearBoundW, hgt, h00]
      _ = 17 + i + (17 + j) := by ring

/-- The Hamiltonian path proves that the actual simple graph is connected. -/
lemma linearBoundNS_connected : linearBoundNS.eliahouSimpleGraph.Connected := by
  -- Name the twelve vertices in the path `1-12-2-11-3-10-4-9-5-8-6-7`.
  let v1 := linearBoundVertex 1 (by decide)
  let v2 := linearBoundVertex 2 (by decide)
  let v3 := linearBoundVertex 3 (by decide)
  let v4 := linearBoundVertex 4 (by decide)
  let v5 := linearBoundVertex 5 (by decide)
  let v6 := linearBoundVertex 6 (by decide)
  let v7 := linearBoundVertex 7 (by decide)
  let v8 := linearBoundVertex 8 (by decide)
  let v9 := linearBoundVertex 9 (by decide)
  let v10 := linearBoundVertex 10 (by decide)
  let v11 := linearBoundVertex 11 (by decide)
  let v12 := linearBoundVertex 12 (by decide)
  -- Certify the eleven consecutive adjacencies in that path.
  have a1 : linearBoundNS.eliahouSimpleGraph.Adj v1 v12 :=
    linearBound_adj 1 12 (by decide) (by decide) (by norm_num) (by norm_num)
  have a2 : linearBoundNS.eliahouSimpleGraph.Adj v12 v2 :=
    linearBound_adj 12 2 (by decide) (by decide) (by norm_num) (by norm_num)
  have a3 : linearBoundNS.eliahouSimpleGraph.Adj v2 v11 :=
    linearBound_adj 2 11 (by decide) (by decide) (by norm_num) (by norm_num)
  have a4 : linearBoundNS.eliahouSimpleGraph.Adj v11 v3 :=
    linearBound_adj 11 3 (by decide) (by decide) (by norm_num) (by norm_num)
  have a5 : linearBoundNS.eliahouSimpleGraph.Adj v3 v10 :=
    linearBound_adj 3 10 (by decide) (by decide) (by norm_num) (by norm_num)
  have a6 : linearBoundNS.eliahouSimpleGraph.Adj v10 v4 :=
    linearBound_adj 10 4 (by decide) (by decide) (by norm_num) (by norm_num)
  have a7 : linearBoundNS.eliahouSimpleGraph.Adj v4 v9 :=
    linearBound_adj 4 9 (by decide) (by decide) (by norm_num) (by norm_num)
  have a8 : linearBoundNS.eliahouSimpleGraph.Adj v9 v5 :=
    linearBound_adj 9 5 (by decide) (by decide) (by norm_num) (by norm_num)
  have a9 : linearBoundNS.eliahouSimpleGraph.Adj v5 v8 :=
    linearBound_adj 5 8 (by decide) (by decide) (by norm_num) (by norm_num)
  have a10 : linearBoundNS.eliahouSimpleGraph.Adj v8 v6 :=
    linearBound_adj 8 6 (by decide) (by decide) (by norm_num) (by norm_num)
  have a11 : linearBoundNS.eliahouSimpleGraph.Adj v6 v7 :=
    linearBound_adj 6 7 (by decide) (by decide) (by norm_num) (by norm_num)
  -- Build reachability from the first vertex to every vertex along the path.
  have r12 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v12 := a1.reachable
  have r2 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v2 := r12.trans a2.reachable
  have r11 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v11 := r2.trans a3.reachable
  have r3 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v3 := r11.trans a4.reachable
  have r10 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v10 := r3.trans a5.reachable
  have r4 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v4 := r10.trans a6.reachable
  have r9 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v9 := r4.trans a7.reachable
  have r5 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v5 := r9.trans a8.reachable
  have r8 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v8 := r5.trans a9.reachable
  have r6 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v6 := r8.trans a10.reachable
  have r7 : linearBoundNS.eliahouSimpleGraph.Reachable v1 v7 := r6.trans a11.reachable
  -- Every vertex is reachable back to the first vertex, by symmetry.
  have hback : ∀ x : ↥linearBoundNS.eliahouVertices,
      linearBoundNS.eliahouSimpleGraph.Reachable x v1 := by
    intro x
    rcases x with ⟨x, hx⟩
    rw [linearBoundNS_vertices, linearBoundVertices] at hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_Icc] at hi
    have hc : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact r2.symm
    · exact r3.symm
    · exact r4.symm
    · exact r5.symm
    · exact r6.symm
    · exact r7.symm
    · exact r8.symm
    · exact r9.symm
    · exact r10.symm
    · exact r11.symm
    · exact r12.symm
  -- Any two vertices connect through the first vertex.
  apply (SimpleGraph.connected_iff _).mpr
  refine ⟨?_, ⟨v1⟩⟩
  intro x y
  exact (hback x).trans (hback y).symm

/-- The graph has exactly one connected component. -/
lemma linearBoundNS_components : linearBoundNS.eliahouComponents = 1 := by
  -- Apply the standard component-count characterization of connectedness.
  unfold NS.eliahouComponents
  exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr linearBoundNS_connected

/-- The actual cycle rank is `22-12+1=11`. -/
lemma linearBoundNS_cycleRank : graphCycleRank linearBoundNS = 11 := by
  -- Substitute the three computed finite graph invariants.
  unfold graphCycleRank
  rw [linearBoundNS_edges_card, linearBoundNS_vertices_card, linearBoundNS_components]
  norm_num

/-- The fourth counterexample in `prop:linearbounds`: `11>10`. -/
lemma linearBoundNS_counterexample :
    (17 : ℤ) - linearBoundNS.embeddingDim + linearBoundNS.eliahouLambda +
      type linearBoundNS < graphCycleRank linearBoundNS := by
  -- The left side is `17-13+2+4=10`; the right side is eleven.
  rw [linearBoundNS_embeddingDim, linearBoundNS_lambda, linearBoundNS_type,
    linearBoundNS_cycleRank]
  norm_num

/-- **Paper 16, `prop:linearbounds`**: all four proposed bounds are false. -/
theorem prop_linearbounds :
    (∃ S : NS, (S.mult : ℤ) - (S.embeddingDim : ℤ) < graphCycleRank S) ∧
    (∃ S : NS, (S.mult : ℤ) - (S.embeddingDim : ℤ) +
      (S.eliahouLambda : ℤ) < graphCycleRank S) ∧
    (∃ S : NS, (S.mult : ℤ) - (S.embeddingDim : ℤ) +
      (type S : ℤ) < graphCycleRank S) ∧
    (∃ S : NS, (S.mult : ℤ) - (S.embeddingDim : ℤ) +
      (S.eliahouLambda : ℤ) + (type S : ℤ) < graphCycleRank S) := by
  -- Use the three actual two-generated witnesses and the depth-two witness.
  refine ⟨⟨twoGenNS 8 9 (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ⟨twoGenNS 10 11 (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ⟨twoGenNS 9 10 (by norm_num) (by norm_num) (by norm_num), ?_⟩,
    ⟨linearBoundNS, ?_⟩⟩
  · have h := prop_linearbounds_twoGen.1
    norm_num only [twoGenNS_mult, Nat.cast_ofNat] at h ⊢
    exact h
  · have h := prop_linearbounds_twoGen.2.1
    norm_num only [twoGenNS_mult, Nat.cast_ofNat] at h ⊢
    exact h
  · have h := prop_linearbounds_twoGen.2.2
    norm_num only [twoGenNS_mult, Nat.cast_ofNat] at h ⊢
    exact h
  · norm_num only [linearBoundNS_mult, Nat.cast_ofNat]
    exact linearBoundNS_counterexample

end
end Paper16
end NumericalSemigroup
