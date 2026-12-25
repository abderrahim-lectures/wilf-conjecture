import NumericalSemigroup.M4Margin
import NumericalSemigroup.M4RowBound
import NumericalSemigroup.M4PairSum

/-!
# Leaf margin and component bound for the q=7 small-n bridge
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

lemma sum_rowC_split_leafY_rhsC (p1 p2 p3 p4 p5 : Nat) (ic : Nat)
    (pairs : List (Nat × Nat)) (lf : Leaf) :
    (∑ row : RowC [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        leafY p1 p2 p3 p4 p5 ic pairs lf row *
          rhsC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row) =
      (∑ r0 : Row0 [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
          lpRowY [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              lf.typeW lf.rsumW lf.hW lf.L r0 *
            rhs0 [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) r0) +
      (∑ re : RowExtra [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
          leafY p1 p2 p3 p4 p5 ic pairs lf (Sum.inr re) *
            rhsC [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) (Sum.inr re)) := by
  change (∑ row : (Row0 [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))) ⊕
      (RowExtra [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
      leafY p1 p2 p3 p4 p5 ic pairs lf row *
        rhsC [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row) = _
  rw [Fintype.sum_sum_type]
  rfl

lemma sum_rowExtra_leafY_rhsC_eq (p1 p2 p3 p4 p5 : Nat) (ic : Nat)
    (lf : Leaf) (hL : 0 < lf.L) :
    (∑ re : RowExtra [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        leafY p1 p2 p3 p4 p5 ic
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf (Sum.inr re) *
          rhsC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) (Sum.inr re)) =
      - ((∑ k : Fin (numPairs [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
            (lf.zW.getD k.val 0 : ℚ)) / (lf.L : ℚ)) -
      ((∑ ia : Fin (strataOf [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
          ∑ ib : Fin (strataOf [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
            if h : capRowNonempty [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia ib = true then
              (pairWAt lf.pairW ia.val ib.val : ℚ) *
                capRhs [p1,p2,p3,p4,p5]
                  (toModelCell (GeneralProfilesQ7Small.cellAt ic))
                  (strataAt [p1,p2,p3,p4,p5]
                    (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).1
                  (strataAt [p1,p2,p3,p4,p5]
                    (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).2
                  (strataAt [p1,p2,p3,p4,p5]
                    (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).1
                  (strataAt [p1,p2,p3,p4,p5]
                    (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).2
            else 0) / (lf.L : ℚ)) := by
  -- decompose RowExtra
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let pairs := GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
  have h := sum_rowextra_decomp P c (fun re : RowExtra P c =>
    leafY p1 p2 p3 p4 p5 ic pairs lf (Sum.inr re) * rhsC P c (Sum.inr re))
  -- simplify the three pieces
  have h0 : (∑ k : Fin (numPairs P c),
      leafY p1 p2 p3 p4 p5 ic pairs lf
          (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) *
        rhsC P c (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [leafY, rhsC, rhsExtra]
  have h1 : (∑ k : Fin (numPairs P c),
      leafY p1 p2 p3 p4 p5 ic pairs lf
          (Sum.inr ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) *
        rhsC P c (Sum.inr ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩)) =
      - ((∑ k : Fin (numPairs P c), (lf.zW.getD k.val 0 : ℚ)) / (lf.L : ℚ)) := by
    have hterm : ∀ k : Fin (numPairs P c),
        leafY p1 p2 p3 p4 p5 ic pairs lf
            (Sum.inr ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) *
          rhsC P c (Sum.inr ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) =
        - ((((lf.zW.getD k.val 0 : Nat) : ℚ) / (lf.L : ℚ))) := by
      intro k
      simp [leafY, rhsC, rhsExtra, P, c, pairs]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  have h2 : (∑ ia : Fin (strataOf P c).length,
      ∑ ib : Fin (strataOf P c).length,
        if h : capRowNonempty P c ia ib = true then
          leafY p1 p2 p3 p4 p5 ic pairs lf
              (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
                simpa [extraActive] using h⟩) *
            rhsC P c (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
              simpa [extraActive] using h⟩)
        else 0) =
      - ((∑ ia : Fin (strataOf P c).length,
          ∑ ib : Fin (strataOf P c).length,
            if h : capRowNonempty P c ia ib = true then
              (pairWAt lf.pairW ia.val ib.val : ℚ) *
                capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
                  (strataAt P c ib).1 (strataAt P c ib).2
            else 0) / (lf.L : ℚ)) := by
    have hterm : ∀ ia ib,
        (if h : capRowNonempty P c ia ib = true then
          leafY p1 p2 p3 p4 p5 ic pairs lf
              (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
                simpa [extraActive] using h⟩) *
            rhsC P c (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
              simpa [extraActive] using h⟩)
        else 0) =
        - ((if h : capRowNonempty P c ia ib = true then
              (pairWAt lf.pairW ia.val ib.val : ℚ) *
                capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
                  (strataAt P c ib).1 (strataAt P c ib).2
            else 0) / (lf.L : ℚ)) := by
      intro ia ib
      by_cases h : capRowNonempty P c ia ib = true
      · rw [dif_pos h, dif_pos h]
        simp [leafY, rhsC, rhsExtra, P, c, pairs]
        ring
      · rw [dif_neg h, dif_neg h]
        simp
    simp_rw [hterm]
    simp_rw [Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_div]
  rw [h, h0, h1, h2]
  ring

end
end Q7Small
end GeneralProfilesD7

namespace GeneralProfilesD7
namespace Q7Small

open GeneralProfilesQ7Small
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

lemma leaf_fixedRhs_ge
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (fixed : List (Nat × Nat)) (hvals : FixedSpec fixed)
    (lf : GeneralProfilesQ7Small.Leaf)
    (hL : 0 < lf.L)
    (hlenT : lf.typeW.length = (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).length)
    (hlenR : lf.rsumW.length = 6)
    (hlenH : lf.hW.length = 6)
    (hvH : validHList lf.hW = true)
    (hlenBeta : lf.betaW.length =
      (GeneralProfilesQ7Small.pairsOf (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
        (rawStates p1 p2 p3 p4 p5))).length)
    (hlenZ : lf.zW.length =
      (GeneralProfilesQ7Small.pairsOf (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
        (rawStates p1 p2 p3 p4 p5))).length)
    (hvalidPairW : GeneralProfilesQ7Small.validPairW
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length lf.pairW = true) :
    - (((GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)) lf (nOf5 p1 p2 p3 p4 p5) : Nat)) : ℚ) /
        (lf.L : ℚ) -
      (((GeneralProfilesQ7Small.betaZObj (nOf5 p1 p2 p3 p4 p5) fixed 0
          (GeneralProfilesQ7Small.pairsOf
            (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
              (rawStates p1 p2 p3 p4 p5))) lf.betaW lf.zW : Nat)) : ℚ) /
        (lf.L : ℚ) -
      (((GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
          (Mbig (nOf [p1,p2,p3,p4,p5]))
          (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))))
          fixed lf.pairW : Nat)) : ℚ) / (lf.L : ℚ) ≤
      ∑ row : RowC [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        leafY p1 p2 p3 p4 p5 ic
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf row *
          fixedRhsC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic))
            (fixedOf (p := [p1,p2,p3,p4,p5])
              (c := toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) row := by
  classical
  let P : List Nat := [p1,p2,p3,p4,p5]
  let cc := GeneralProfilesQ7Small.cellAt ic
  let c : Cell := toModelCell cc
  let types := typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck := GeneralProfilesQ7Small.pairsOf types
  let strataCheck := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  let n := nOf5 p1 p2 p3 p4 p5
  have hnEq : n = nOf P := by dsimp [n, P]; rw [nOf_cons5]; rfl
  have hLq : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
  have hLne : (lf.L : ℚ) ≠ 0 := ne_of_gt hLq
  have hrowsplit := sum_rowC_split_leafY_rhsC p1 p2 p3 p4 p5 ic pairsCheck lf
  have hextra := sum_rowExtra_leafY_rhsC_eq p1 p2 p3 p4 p5 ic lf hL
  have hrow0 := sum_row0_lpY_rhs0_ge p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5 hn3 hn5
    ic hic24 lf.L lf.typeW lf.rsumW lf.hW hL hlenT hlenR hlenH hvH
  have hsplit := sum_mul_fixedRhsC P c (fixedOf (p:=P) (c:=c) fixed)
    (leafY p1 p2 p3 p4 p5 ic pairsCheck lf)
  -- coefficient sums for z columns
  have hcoef : ∀ k : Fin (numPairs P c),
      (∑ i : RowC P c, leafY p1 p2 p3 p4 p5 ic pairsCheck lf i *
        coefC P c i (Sum.inr k)) =
      (((GeneralProfilesQ7Small.betaAt
          (pairAt P c k).1 (pairAt P c k).2 pairsCheck lf.betaW : Nat) : ℚ) *
          ((Br P (pairAt P c k).1 : Nat) : ℚ) -
        ((lf.zW.getD k.val 0 : Nat) : ℚ) -
        ((Mbig (nOf P) : Nat) : ℚ) *
          ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) /
        (lf.L : ℚ) := by
    intro k
    have h := sum_rowC_leafY_coef_z p1 p2 p3 p4 p5 h1 h2 h3 h4 h5
      ic hic24 lf k hL hlenBeta hvalidPairW
    simpa [P, c, cc, types, pairsCheck, strataCheck, nOf_cons5] using h
  have hnod : pairsCheck.Nodup := by
    dsimp [pairsCheck, types, cc]
    exact pairsOf_nodup _
  have hbetaAt_eq : ∀ k : Fin (numPairs P c),
      (GeneralProfilesQ7Small.betaAt (pairAt P c k).1 (pairAt P c k).2
          pairsCheck lf.betaW : Nat) = lf.betaW.getD k.val 0 := by
    intro k
    have h := betaAt_pairAt_eq_getD p1 p2 p3 p4 p5 h1 h2 h3 h4 h5
      ic hic24 lf k hnod hlenBeta
    simpa [P, c, cc, types, pairsCheck] using h
  -- fixed-subtraction sum expression
  have hFixSub :
      (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
          (∑ i : RowC P c, leafY p1 p2 p3 p4 p5 ic pairsCheck lf i *
            coefC P c i (Sum.inr k))) =
      ( (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            (lf.betaW.getD k.val 0 : ℚ) * (Br P (pairAt P c k).1 : ℚ)) -
        (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            (lf.zW.getD k.val 0 : ℚ)) -
        (Mbig (nOf P) : ℚ) *
          (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) )
        / (lf.L : ℚ) := by
    have hterm : ∀ k : Fin (numPairs P c),
        fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            (∑ i : RowC P c, leafY p1 p2 p3 p4 p5 ic pairsCheck lf i *
              coefC P c i (Sum.inr k)) =
          fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            ((((lf.betaW.getD k.val 0 : Nat) : ℚ) * ((Br P (pairAt P c k).1 : Nat) : ℚ) -
              ((lf.zW.getD k.val 0 : Nat) : ℚ) -
              ((Mbig (nOf P) : Nat) : ℚ) *
                ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) /
              (lf.L : ℚ)) := by
      intro k
      rw [hcoef k, hbetaAt_eq k]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    -- pull out the common denominator
    have h1 : (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
        ((((lf.betaW.getD k.val 0 : Nat) : ℚ) * ((Br P (pairAt P c k).1 : Nat) : ℚ) -
          ((lf.zW.getD k.val 0 : Nat) : ℚ) -
          ((Mbig (nOf P) : Nat) : ℚ) *
            ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) /
          (lf.L : ℚ))) =
        (∑ k : Fin (numPairs P c), (fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
          (((lf.betaW.getD k.val 0 : Nat) : ℚ) * ((Br P (pairAt P c k).1 : Nat) : ℚ) -
            ((lf.zW.getD k.val 0 : Nat) : ℚ) -
            ((Mbig (nOf P) : Nat) : ℚ) *
              ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)))) /
          (lf.L : ℚ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      field_simp [hLne]
      try ring
    rw [h1]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  -- betaZObj identity from M4Margin
  have hBZ := betaZObj_cast_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 hn3 hn5 ic hic24
    fixed hvals lf hlenBeta hlenZ
  -- pair bound from M4PairSum
  have hPair := pair_sum_bound p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 hn3 hn5
    ic hic24 fixed hvals lf hvalidPairW
  -- combine
  have hR0cast : - (((GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf n : Nat)) : ℚ) /
      (lf.L : ℚ) ≤
      ∑ r0 : Row0 P c, lpRowY P c lf.typeW lf.rsumW lf.hW lf.L r0 * rhs0 P c r0 := by
    simpa only [P, c, cc, types, n, GeneralProfilesQ7Small.leafBaseObj] using hrow0
  have hPairDiv : - (((GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf P)) strataCheck fixed lf.pairW : Nat)) : ℚ) / (lf.L : ℚ) ≤
      - ((∑ ia : Fin (strataOf P c).length, ∑ ib : Fin (strataOf P c).length,
          if h : capRowNonempty P c ia ib = true then
            (pairWAt lf.pairW ia.val ib.val : ℚ) *
              capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
                (strataAt P c ib).1 (strataAt P c ib).2
          else 0) : ℚ) / (lf.L : ℚ) +
        (Mbig (nOf P) : ℚ) / (lf.L : ℚ) *
          (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) := by
    let PR : ℚ := (∑ ia : Fin (strataOf P c).length, ∑ ib : Fin (strataOf P c).length,
      if h : capRowNonempty P c ia ib = true then
        (pairWAt lf.pairW ia.val ib.val : ℚ) *
          capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
            (strataAt P c ib).1 (strataAt P c ib).2
      else 0)
    let FS : ℚ := (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
      ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ))
    have hp : PR - (Mbig (nOf P) : ℚ) * FS ≤
        (((GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
          (Mbig (nOf P)) strataCheck fixed lf.pairW : Nat)) : ℚ) := by
      simpa [PR, FS, P, c, cc, types, pairsCheck, strataCheck] using hPair
    have hdiv := div_le_div_of_nonneg_right hp (le_of_lt hLq)
    have hneg : - ((((GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
          (Mbig (nOf P)) strataCheck fixed lf.pairW : Nat)) : ℚ) / (lf.L : ℚ)) ≤
        - ((PR - (Mbig (nOf P) : ℚ) * FS) / (lf.L : ℚ)) := by
      linarith
    have heq : - ((PR - (Mbig (nOf P) : ℚ) * FS) / (lf.L : ℚ)) =
        - (PR / (lf.L : ℚ)) + (Mbig (nOf P) : ℚ) / (lf.L : ℚ) * FS := by
      field_simp [hLne]
      ring
    rw [heq] at hneg
    rw [← neg_div, ← neg_div] at hneg
    dsimp only [PR, FS] at hneg
    exact hneg
  -- finish: assemble hsplit with rowsplit, extra, hcoef, hBZ, hR0cast, hPairDiv
  -- goal lower bound
  have hBZq : (((GeneralProfilesQ7Small.betaZObj n fixed 0 pairsCheck lf.betaW lf.zW : Nat)) : ℚ) =
      (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
          (lf.betaW.getD k.val 0 : ℚ) * (Br P (pairAt P c k).1 : ℚ)) +
        (∑ k : Fin (numPairs P c), (lf.zW.getD k.val 0 : ℚ)) -
        (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
          (lf.zW.getD k.val 0 : ℚ)) := by
    simpa only [mul_assoc, add_sub_assoc] using hBZ
  rw [hsplit]
  rw [hrowsplit]
  rw [hextra]
  rw [hFixSub]
  rw [hBZq]
  have hR0m : - (((GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf n : Nat)) : ℚ) ≤
      (∑ r0 : Row0 P c, lpRowY P c lf.typeW lf.rsumW lf.hW lf.L r0 * rhs0 P c r0) * (lf.L : ℚ) := by
    have h := mul_le_mul_of_nonneg_right hR0cast (le_of_lt hLq)
    field_simp [hLne] at h
    simpa [mul_comm] using h
  have hPairm : - (((GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf P)) strataCheck fixed lf.pairW : Nat)) : ℚ) ≤
      - ((∑ ia : Fin (strataOf P c).length, ∑ ib : Fin (strataOf P c).length,
          if h : capRowNonempty P c ia ib = true then
            (pairWAt lf.pairW ia.val ib.val : ℚ) *
              capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
                (strataAt P c ib).1 (strataAt P c ib).2
          else 0) : ℚ) +
        (Mbig (nOf P) : ℚ) *
          (∑ k : Fin (numPairs P c), fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) := by
    have h := mul_le_mul_of_nonneg_right hPairDiv (le_of_lt hLq)
    field_simp [hLne] at h
    linarith
  field_simp [hLne]
  linarith [hR0m, hPairm]

end
end Q7Small
end GeneralProfilesD7

namespace GeneralProfilesD7
namespace Q7Small

open GeneralProfilesQ7Small
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkLeaf_margin
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (fixed : List (Nat × Nat)) (hvals : FixedSpec fixed)
    (M : Nat) (hM : M = Mbig (nOf [p1,p2,p3,p4,p5]))
    (lf : GeneralProfilesQ7Small.Leaf)
    (hleaf : GeneralProfilesQ7Small.checkLeaf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.cellAt ic)
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
      M fixed lf = true) :
    (-1 : ℚ) <
      constQ [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) +
        ∑ row : RowC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
          leafY p1 p2 p3 p4 p5 ic
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))) lf row *
            fixedRhsC [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (fixedOf (p := [p1,p2,p3,p4,p5])
                (c := toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) row := by
  classical
  let P : List Nat := [p1,p2,p3,p4,p5]
  let cc := GeneralProfilesQ7Small.cellAt ic
  let c : Cell := toModelCell cc
  let types := typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck := GeneralProfilesQ7Small.pairsOf types
  let strataCheck := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  let n := nOf5 p1 p2 p3 p4 p5
  have hprops := checkLeaf_props p1 p2 p3 p4 p5 cc types pairsCheck strataCheck M fixed lf hleaf
  rcases hprops with
    ⟨hL, hlenT, hlenR, hlenH, hvH, hlenBeta, hlenZ, hvalidPairW, hTypes, hLeafZ, hmargin⟩
  have hMq : M = Mbig (nOf P) := by simpa [P] using hM
  have hfixed := leaf_fixedRhs_ge p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5 hn3 hn5
    ic hic24 fixed hvals lf hL hlenT hlenR hlenH hvH hlenBeta hlenZ hvalidPairW
  -- marginOK inequality
  have hleafObjM : GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
      M strataCheck fixed lf.pairW =
      GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf P)) strataCheck fixed lf.pairW := by rw [hMq]
  have hmEq : GeneralProfilesQ7Small.marginOK p1 p2 p3 p4 p5 n cc lf.L
      (GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf n +
        GeneralProfilesQ7Small.betaZObj n fixed 0 pairsCheck lf.betaW lf.zW +
        GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
          (Mbig (nOf P)) strataCheck fixed lf.pairW) = true := by
    simpa [hleafObjM, n, P, cc, types, pairsCheck, strataCheck] using hmargin
  have hmProp := marginOK_prop p1 p2 p3 p4 p5 n lf.L
    (GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf n +
      GeneralProfilesQ7Small.betaZObj n fixed 0 pairsCheck lf.betaW lf.zW +
      GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf P)) strataCheck fixed lf.pairW) cc hmEq
  -- positivity
  have hLpos : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
  have hldn : 0 < cc.ld := cell_ld_pos_model ic hic24
  have hldq : (0 : ℚ) < (cc.ld : ℚ) := by exact_mod_cast hldn
  have hedn : 0 < cc.ed := by
    unfold cc
    interval_cases ic <;> decide
  have hedq : (0 : ℚ) < (cc.ed : ℚ) := by exact_mod_cast hedn
  have hcln : c.ln = cc.ln := by simp [c, toModelCell]
  have hcld : c.ld = cc.ld := by simp [c, toModelCell]
  have hcen : c.en = cc.en := by simp [c, toModelCell]
  have hced : c.ed = cc.ed := by simp [c, toModelCell]
  have hKfun : Kfun (nOf P) = (GeneralProfilesQ7Small.Kfun n : ℤ) := by
    simpa [n, P] using Kfun_cons5_eq p1 p2 p3 p4 p5 hn3 hn5
  have hLp : LpFun P = GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 :=
    LpFun_cons5 p1 p2 p3 p4 p5
  have hconstQ : constQ P c =
      (GeneralProfilesQ7Small.Kfun n : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
        ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
        ((cc.en : ℚ) / (cc.ed : ℚ)) := by
    unfold constQ
    rw [hKfun, hLp, show nOf P = n from by dsimp [n, P]; rw [nOf_cons5]; rfl]
    unfold Cell.lam Cell.extra
    rw [hcln, hcld, hcen, hced]
    push_cast
    ring
  -- derive 0 < constQ + 1 - leafObj/L from hmProp
  set Dabs : Nat := GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf n +
      GeneralProfilesQ7Small.betaZObj n fixed 0 pairsCheck lf.betaW lf.zW +
      GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf P)) strataCheck fixed lf.pairW
  have hmQ : (Dabs : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
      (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
        (cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ) <
      ((GeneralProfilesQ7Small.Kfun n + 1 : Nat) : ℚ) *
          (cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ) +
        (cc.en : ℚ) * (cc.ld : ℚ) * (lf.L : ℚ) +
        (cc.ln : ℚ) * (n : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ) := by
    have h := hmProp
    exact_mod_cast h
  -- compute (constQ + 1 - Dabs/L) * (ld*L*ed)
  have hEq : (constQ P c + 1 - (Dabs : ℚ) / (lf.L : ℚ)) *
      ((cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ)) =
      (GeneralProfilesQ7Small.Kfun n : ℚ) * ((cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ)) +
        ((cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ)) +
        (cc.en : ℚ) * (cc.ld : ℚ) * (lf.L : ℚ) +
        (cc.ln : ℚ) * (n : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
          (cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ) -
        (Dabs : ℚ) * ((cc.ld : ℚ) * (cc.ed : ℚ)) := by
    rw [hconstQ]
    have hldne : (cc.ld : ℚ) ≠ 0 := ne_of_gt hldq
    have hedne : (cc.ed : ℚ) ≠ 0 := ne_of_gt hedq
    have hLne : (lf.L : ℚ) ≠ 0 := ne_of_gt hLpos
    field_simp [hldne, hedne, hLne]
    ring
  have hpos : 0 < constQ P c + 1 - (Dabs : ℚ) / (lf.L : ℚ) := by
    have hDpos : 0 < ((cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ)) := by positivity
    have hE := hEq
    have hmQ' := hmQ
    push_cast at hmQ'
    -- from hmQ and hE
    have : 0 < (constQ P c + 1 - (Dabs : ℚ) / (lf.L : ℚ)) *
        ((cc.ld : ℚ) * (lf.L : ℚ) * (cc.ed : ℚ)) := by
      rw [hE]; linarith [hmQ']
    rcases (mul_pos_iff.mp this) with ⟨hpos, _⟩ | ⟨hneg, hneg2⟩
    · exact hpos
    · linarith
  -- combine with lower bound
  have hsumge : - (Dabs : ℚ) / (lf.L : ℚ) ≤
      ∑ row : RowC P c, leafY p1 p2 p3 p4 p5 ic pairsCheck lf row *
        fixedRhsC P c (fixedOf (p:=P) (c:=c) fixed) row := by
    set A : Nat := GeneralProfilesQ7Small.leafBaseObj p1 p2 p3 p4 p5 types lf n
    set B : Nat := GeneralProfilesQ7Small.betaZObj n fixed 0 pairsCheck lf.betaW lf.zW
    set C : Nat := GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
      (Mbig (nOf P)) strataCheck fixed lf.pairW
    have hh : - (A : ℚ) / (lf.L : ℚ) - (B : ℚ) / (lf.L : ℚ) - (C : ℚ) / (lf.L : ℚ) ≤
        ∑ row : RowC P c, leafY p1 p2 p3 p4 p5 ic pairsCheck lf row *
          fixedRhsC P c (fixedOf (p:=P) (c:=c) fixed) row := by
      have h := hfixed
      simpa [A, B, C, P, c, cc, types, pairsCheck, strataCheck, n] using h
    have hcast : ((A + B + C : Nat) : ℚ) = (A : ℚ) + (B : ℚ) + (C : ℚ) := by
      push_cast; ring
    have hD : Dabs = A + B + C := rfl
    rw [hD]
    change - ((A + B + C : Nat) : ℚ) / (lf.L : ℚ) ≤ _
    rw [hcast]
    have hh' := hh
    field_simp [ne_of_gt hLpos] at hh' ⊢
    linarith [hh']
  have hpos' := hpos
  have hsumge' := hsumge
  simp only [P, c, cc, types, pairsCheck] at hpos' hsumge' ⊢
  have step1 : (-1 : ℚ) < constQ [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)) - (Dabs : ℚ) / (lf.L : ℚ) := by
    linarith [hpos']
  have step2 : constQ [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) - (Dabs : ℚ) / (lf.L : ℚ) ≤
      constQ [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) +
        ∑ row : RowC [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
          leafY p1 p2 p3 p4 p5 ic
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))) lf row *
            fixedRhsC [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (fixedOf (p := [p1,p2,p3,p4,p5])
                (c := toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) row := by
    have hsum' : - (Dabs : ℚ) / (lf.L : ℚ) ≤
        ∑ row : RowC [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
          leafY p1 p2 p3 p4 p5 ic
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))) lf row *
            fixedRhsC [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (fixedOf (p := [p1,p2,p3,p4,p5])
                (c := toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) row := by
      simpa [P, c, cc, types, pairsCheck] using hsumge'
    have hle := add_le_add_left hsum' (constQ [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
    simpa only [sub_eq_add_neg, add_comm, neg_div] using hle
  exact lt_of_lt_of_le step1 step2

end
end Q7Small
end GeneralProfilesD7
