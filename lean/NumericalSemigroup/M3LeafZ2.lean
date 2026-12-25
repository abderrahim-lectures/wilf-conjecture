import NumericalSemigroup.M3LeafZ

/-!
# `z`-column dual feasibility: assembling the row sums
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma betaAt_pairAt_eq_getD
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (k : Fin (numPairs [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))))
    (hnod : (GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
        (rawStates p1 p2 p3 p4 p5))).Nodup)
    (hlenBeta : lf.betaW.length =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).length) :
    GeneralProfilesQ7Small.betaAt
        (pairAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).1
        (pairAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).2
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5))) lf.betaW =
      lf.betaW.getD k.val 0 := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  have hpairEq : pairsCheck = pairsOf P c := by
    dsimp only [pairsCheck, types, P, c]
    exact pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hlenPairs : pairsCheck.length = numPairs P c := by
    rw [hpairEq]; rfl
  have hk : k.val < pairsCheck.length := by
    rw [hlenPairs]; exact k.isLt
  have hpairAt : pairAt P c k = pairsCheck.get ⟨k.val, hk⟩ :=
    pairAt_eq_get_of_eq P c pairsCheck hpairEq k
  have hpairAt' : pairAt P c k = pairsCheck[k.val]'hk := by
    rw [hpairAt, List.get_eq_getElem]
  rw [hpairAt']
  exact betaAt_eq_getD_of_nodup pairsCheck lf.betaW hnod hlenBeta.symm k.val hk

set_option maxHeartbeats 2000000 in
lemma sum_rowC_leafY_coef_z
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (k : Fin (numPairs [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))))
    (hL : 0 < lf.L)
    (hlenBeta : lf.betaW.length =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).length)
    (hvalidPairW : GeneralProfilesQ7Small.validPairW
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length lf.pairW = true) :
    (∑ row : RowC [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        leafY p1 p2 p3 p4 p5 ic
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf row *
          coefC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row (Sum.inr k)) =
      (((GeneralProfilesQ7Small.betaAt
          (pairAt [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).1
          (pairAt [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).2
          (GeneralProfilesQ7Small.pairsOf
            (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
              (rawStates p1 p2 p3 p4 p5))) lf.betaW : Nat) : ℚ) *
        ((Br [p1,p2,p3,p4,p5]
          (pairAt [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).1 : Nat) : ℚ) -
        ((lf.zW.getD k.val 0 : Nat) : ℚ) -
        ((Mbig (nOf [p1,p2,p3,p4,p5]) : Nat) : ℚ) *
          ((GeneralProfilesQ7Small.pairOccSum
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))))
            lf.pairW k.val : Nat) : ℚ)) /
        (lf.L : ℚ) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let cc : GeneralProfilesQ7Small.Cell := GeneralProfilesQ7Small.cellAt ic
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strataCheck : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  have hLne : (lf.L : ℚ) ≠ 0 := by
    have h1' : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt h1'
  have hsplit :
      (∑ row : RowC [p1,p2,p3,p4,p5] c,
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf row *
          coefC [p1,p2,p3,p4,p5] c row (Sum.inr k)) =
        (∑ r0 : Row0 [p1,p2,p3,p4,p5] c,
          lpRowY [p1,p2,p3,p4,p5] c lf.typeW lf.rsumW lf.hW lf.L r0 *
            coefC [p1,p2,p3,p4,p5] c (Sum.inl r0) (Sum.inr k)) +
          (∑ re : RowExtra [p1,p2,p3,p4,p5] c,
            leafY p1 p2 p3 p4 p5 ic pairsCheck lf (Sum.inr re) *
              coefC [p1,p2,p3,p4,p5] c (Sum.inr re) (Sum.inr k)) := by
    rw [Fintype.sum_sum_type]
    rfl
  have hrow0 : (∑ r0 : Row0 [p1,p2,p3,p4,p5] c,
      lpRowY [p1,p2,p3,p4,p5] c lf.typeW lf.rsumW lf.hW lf.L r0 *
        coefC [p1,p2,p3,p4,p5] c (Sum.inl r0) (Sum.inr k)) = 0 := by
    apply Finset.sum_eq_zero
    intro r0 _
    simp only [coefC]
    ring
  have hExtraDecomp := sum_rowextra_decomp [p1,p2,p3,p4,p5] c
    (fun re => leafY p1 p2 p3 p4 p5 ic pairsCheck lf (Sum.inr re) *
      coefC [p1,p2,p3,p4,p5] c (Sum.inr re) (Sum.inr k))
  have hBetaSum :
      (∑ j : Fin (numPairs [p1,p2,p3,p4,p5] c),
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf
            (Sum.inr ⟨Sum.inl j, by simp [extraActive]⟩) *
          coefC [p1,p2,p3,p4,p5] c
            (Sum.inr ⟨Sum.inl j, by simp [extraActive]⟩) (Sum.inr k)) =
        ((GeneralProfilesQ7Small.betaAt
            (pairAt P c k).1 (pairAt P c k).2 pairsCheck lf.betaW : Nat) : ℚ) *
          ((Br P (pairAt P c k).1 : Nat) : ℚ) / (lf.L : ℚ) := by
    rw [Finset.sum_eq_single k]
    · dsimp only [leafY, coefC, coefExtra]
      simp only [if_true]
      field_simp [hLne]
      ring
    · intro j _ hne
      dsimp only [leafY, coefC, coefExtra]
      have hjk : j ≠ k := hne
      simp [hjk]
      intro hkj
      exact absurd hkj.symm hjk
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hZSum :
      (∑ j : Fin (numPairs [p1,p2,p3,p4,p5] c),
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf
            (Sum.inr ⟨Sum.inr (Sum.inl j), by simp [extraActive]⟩) *
          coefC [p1,p2,p3,p4,p5] c
            (Sum.inr ⟨Sum.inr (Sum.inl j), by simp [extraActive]⟩) (Sum.inr k)) =
        - ((lf.zW.getD k.val 0 : Nat) : ℚ) / (lf.L : ℚ) := by
    rw [Finset.sum_eq_single k]
    · dsimp only [leafY, coefC, coefExtra]
      simp
    · intro j _ hne
      dsimp only [leafY, coefC, coefExtra]
      have hjk : j ≠ k := hne
      simp [hjk]
      intro hkj
      exact absurd hkj.symm hjk
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hPairSum :
      (∑ ia : Fin (strataOf P c).length, ∑ ib : Fin (strataOf P c).length,
        if h : capRowNonempty P c ia ib = true then
          leafY p1 p2 p3 p4 p5 ic pairsCheck lf
              (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
                simpa [extraActive] using h⟩) *
            coefC [p1,p2,p3,p4,p5] c
              (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
                simpa [extraActive] using h⟩) (Sum.inr k)
        else 0) =
      - ((Mbig (nOf P) : Nat) : ℚ) *
          ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ) /
        (lf.L : ℚ) := by
    rw [← sum_pairRows_z p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 lf k hL hvalidPairW]
    apply Finset.sum_congr rfl
    intro ia _
    apply Finset.sum_congr rfl
    intro ib _
    by_cases h : capRowNonempty P c ia ib = true
    · rw [dif_pos h, dif_pos h]
      simp only [leafY, coefC, coefExtra]
      rfl
    · rw [dif_neg h, dif_neg h]
  rw [hsplit, hrow0, hExtraDecomp, hBetaSum, hZSum, hPairSum]
  push_cast
  field_simp [hLne]
  ring

end

end Q7Small
end GeneralProfilesD7
