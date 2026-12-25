import NumericalSemigroup.M4LeafValid

/-!
# `checkTree = true` implies semantic `TreeValid` / `SupportTreeOK`

Maps the checker's binary support-branch tree to the semantic `CertTree`
and proves validity by induction, using `checkLeaf_leafValid` at leaves.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section
open GeneralProfilesQ7Small

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Semantic certificate tree attached to a checker tree.  Branch indices
that are out of range (which `checkTree` rejects) fall back to a dummy leaf. -/
noncomputable def treeToCertTree
    (p1 p2 p3 p4 p5 ic : Nat) :
    GeneralProfilesQ7Small.Tree →
      CertTree [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))
  | GeneralProfilesQ7Small.Tree.leaf lf =>
      CertTree.leaf (leafY p1 p2 p3 p4 p5 ic
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5))) lf)
  | GeneralProfilesQ7Small.Tree.branch z l r =>
      if hz : z < numPairs [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) then
        CertTree.branch ⟨z, hz⟩
          (treeToCertTree p1 p2 p3 p4 p5 ic l)
          (treeToCertTree p1 p2 p3 p4 p5 ic r)
      else
        CertTree.leaf (fun _ => 0)

theorem checkTree_treeValid
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (M : Nat) (hM : M = Mbig (nOf [p1,p2,p3,p4,p5]))
    (t : GeneralProfilesQ7Small.Tree) :
    ∀ (fixed : List (Nat × Nat)), FixedSpec fixed →
      GeneralProfilesQ7Small.checkTree p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.cellAt ic)
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
        (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
          (GeneralProfilesQ7Small.pairsOf
            (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
              (rawStates p1 p2 p3 p4 p5))))
        M t fixed = true →
      TreeValid [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))
        (fixedOf (p := [p1,p2,p3,p4,p5])
          (c := toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed)
        (treeToCertTree p1 p2 p3 p4 p5 ic t) := by
  classical
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strataCheck : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  have hlen : pairsCheck.length = numPairs P c :=
    pairsOf_length_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  induction t with
  | leaf lf =>
      intro fixed hvals hchk
      simp only [GeneralProfilesQ7Small.checkTree] at hchk
      simp only [treeToCertTree]
      exact checkLeaf_leafValid p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5 hn3 hn5
        ic hic24 fixed hvals M hM lf hchk
  | branch z l r ihl ihr =>
      intro fixed hvals hchk
      simp only [GeneralProfilesQ7Small.checkTree, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hnf, hzlt⟩, hl⟩, hr⟩
      have hnf' : GeneralProfilesQ7Small.isFixed fixed z = false := by
        simpa using hnf
      have hzlt' : z < pairsCheck.length := by
        simpa using hzlt
      have hzN : z < numPairs P c := by
        rw [← hlen]; exact hzlt'
      have htree : treeToCertTree p1 p2 p3 p4 p5 ic
          (GeneralProfilesQ7Small.Tree.branch z l r) =
          CertTree.branch ⟨z, hzN⟩
            (treeToCertTree p1 p2 p3 p4 p5 ic l)
            (treeToCertTree p1 p2 p3 p4 p5 ic r) := by
        simp only [treeToCertTree]
        exact dite_eq_left hzN
      rw [htree]
      unfold TreeValid
      refine ⟨?_, ?_, ?_⟩
      · -- the branched support was not fixed yet
        exact (fixedOf_eq_none_iff (p := P) (c := c) (fixed := fixed)
          (k := ⟨z, hzN⟩)).mpr (by simpa using hnf')
      · -- false branch
        have hcons : fixedOf (p := P) (c := c) ((z, 0) :: fixed) =
            Function.update (fixedOf (p := P) (c := c) fixed) ⟨z, hzN⟩ (some false) :=
          fixedOf_cons_zero fixed z hzN
        rw [← hcons]
        exact ihl ((z, 0) :: fixed) (fixedSpec_cons_zero hvals z) hl
      · -- true branch
        have hcons : fixedOf (p := P) (c := c) ((z, 1) :: fixed) =
            Function.update (fixedOf (p := P) (c := c) fixed) ⟨z, hzN⟩ (some true) :=
          fixedOf_cons_one fixed z hzN
        rw [← hcons]
        exact ihr ((z, 1) :: fixed) (fixedSpec_cons_one hvals z) hr

theorem checkTree_supportTreeOK
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (M : Nat) (hM : M = Mbig (nOf [p1,p2,p3,p4,p5]))
    (t : GeneralProfilesQ7Small.Tree)
    (hchk : GeneralProfilesQ7Small.checkTree p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.cellAt ic)
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5))))
      M t [] = true) :
    SupportTreeOK [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  refine ⟨treeToCertTree p1 p2 p3 p4 p5 ic t, ?_⟩
  have h := checkTree_treeValid p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5 hn3 hn5
    ic hic24 M hM t [] fixedSpec_nil hchk
  simpa [fixedOf_nil] using h

end

end Q7Small
end GeneralProfilesD7
