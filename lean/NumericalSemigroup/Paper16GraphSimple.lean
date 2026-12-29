import NumericalSemigroup.Paper16GraphLabels

namespace NumericalSemigroup.NS

open Finset

/-- The simple graph obtained by deleting all loops from Eliahou's loopy graph. -/
def eliahouSimpleGraph (S : NS) : SimpleGraph ↥S.eliahouVertices where
  Adj x y := x ≠ y ∧ x.1 + y.1 ∈ S.apery
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by simpa [Nat.add_comm] using h.2⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

/-- The number of connected components after deleting loops. -/
noncomputable def eliahouComponents (S : NS) : ℕ := Nat.card S.eliahouSimpleGraph.ConnectedComponent

/-- Every vertex lies below a minimal element in the semigroup order and is
connected to it in the simple graph. -/
theorem exists_minimal_reachable (S : NS) (x : ↥S.eliahouVertices) :
    ∃ p : ℕ, ∃ hpQ : p ∈ S.minimalQ, ∃ hpV : p ∈ S.eliahouVertices,
      S.eliahouSimpleGraph.Reachable ⟨p, hpV⟩ x := by
  classical
  let xq : ↥S.Q := by
    have hx := (Finset.mem_filter.mp x.2).1
    exact ⟨x.1, mem_Q.mpr ⟨hx, (Finset.mem_filter.mp x.2).2.1⟩⟩
  letI : Preorder ↥S.Q := (inferInstance : PartialOrder ↥S.Q).toPreorder
  obtain ⟨b, hbx, hb⟩ := Finite.exists_le_minimal
    (p := fun _ : ↥S.Q => True) (a := xq) trivial
  have hbmin : b.1 ∈ S.minimalQ := by
    change b.1 ∈ S.Q.filter S.IsMinimalQ
    apply Finset.mem_filter.mpr
    refine ⟨b.2, ?_⟩
    intro hnon
    rcases hnon with ⟨z, hzQ, hzb, hdiff⟩
    let zq : ↥S.Q := ⟨z, hzQ⟩
    have hle : zq ≤ b := ⟨hzb.le, hdiff⟩
    have hback := hb.2 trivial hle
    exact (Nat.not_le_of_lt hzb) hback.1
  have hxmem := Finset.mem_filter.mp x.2
  rcases hxmem.2.2 with ⟨y, hyap, hy0, hxyap⟩
  have hbV : b.1 ∈ S.eliahouVertices := by
    rw [eliahouVertices_eq_nonMaximalQ]
    change b.1 ∈ S.Q.filter S.IsNonMaximalQ
    apply Finset.mem_filter.mpr
    refine ⟨b.2, ?_⟩
    by_cases hbeq : b = xq
    · have hval : b.1 = x.1 := congrArg Subtype.val hbeq
      refine ⟨x.1 + y, mem_Q.mpr ⟨hxyap, by omega⟩, by omega, ?_⟩
      have heq : x.1 + y - b.1 = y := by omega
      rw [heq]
      exact ((S.mem_apery).1 hyap).1
    · have hne : b.1 ≠ xq.1 := fun h => hbeq (Subtype.ext h)
      exact ⟨xq.1, xq.2, by
        have hle : b.1 ≤ xq.1 := hbx.1
        omega, hbx.2⟩
  let bv : ↥S.eliahouVertices := ⟨b.1, hbV⟩
  refine ⟨b.1, hbmin, hbV, ?_⟩
  change S.eliahouSimpleGraph.Reachable bv x
  have hbpy : S.IsApery (b.1 + y) := by
    have hbS : b.1 ∈ S := ((S.mem_apery).1 (mem_Q.mp b.2).1).1
    have hyS : y ∈ S := ((S.mem_apery).1 hyap).1
    apply isApery_of_le ((S.mem_apery).1 hxyap) (S.add_mem hbS hyS)
    · have hle : b.1 ≤ x.1 := hbx.1
      omega
    · have heq : x.1 + y - (b.1 + y) = x.1 - b.1 := by omega
      rw [heq]
      exact hbx.2
  have hbadj : ∀ {u v : ↥S.eliahouVertices}, u ≠ v → u.1 + v.1 ∈ S.apery →
      S.eliahouSimpleGraph.Adj u v := fun hne hsum => ⟨hne, hsum⟩
  by_cases hbeq : b.1 = x.1
  · have hbv : bv = x := by apply Subtype.ext; exact hbeq
    rw [hbv]
  · by_cases hxy : x.1 = y
    · apply SimpleGraph.Adj.reachable
      apply hbadj
      · intro heq
        apply hbeq
        exact congrArg Subtype.val heq
      · dsimp [bv]
        rw [hxy]
        exact (S.mem_apery).2 hbpy
    · by_cases hby : b.1 = y
      · apply SimpleGraph.Adj.reachable
        apply hbadj
        · intro heq
          apply hbeq
          exact congrArg Subtype.val heq
        · dsimp [bv]
          rw [Nat.add_comm, hby]
          exact hxyap
      · let yv : ↥S.eliahouVertices := by
          have hyV : y ∈ S.eliahouVertices := by
            apply Finset.mem_filter.mpr
            exact ⟨hyap, hy0, x.1, hxmem.1, hxmem.2.1, by
              rw [Nat.add_comm]
              exact hxyap⟩
          exact ⟨y, hyV⟩
        apply SimpleGraph.Reachable.trans (u := bv) (v := yv) (w := x)
          (SimpleGraph.Adj.reachable (hbadj (by
            intro heq
            exact hby (congrArg Subtype.val heq)) ((S.mem_apery).2 hbpy)))
        apply SimpleGraph.Adj.reachable
        apply hbadj
        · intro heq
          exact hxy (congrArg Subtype.val heq).symm
        · dsimp [yv]
          rwa [Nat.add_comm]

end NumericalSemigroup.NS
