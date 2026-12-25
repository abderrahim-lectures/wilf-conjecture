import NumericalSemigroup.M3TreeDual

/-!
# `x`-column dual feasibility for a checker leaf
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

set_option maxHeartbeats 2000000 in
lemma checkLeafVar_model_ineq
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (x : XVar [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
    (hTypes : GeneralProfilesQ7Small.checkLeafTypes p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
      (GeneralProfilesQ7Small.cellAt ic) lf.L
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      lf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      lf.typeW = true) :
    (GeneralProfilesQ7Small.cellAt ic).ld *
      (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
        (xType [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
        (xLevel [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)
        (lf.hW.getD ((xType [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r - 1) []) + 7 * lf.L) ≤
      (GeneralProfilesQ7Small.cellAt ic).ld *
        (GeneralProfilesQ7Small.hPosSum
          (xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
          (xLevel [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)
          (lf.hW.getD ((xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r - 2) []) +
          lf.typeW.getD x.val.1.val 0 +
          lf.rsumW.getD ((xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r - 2) 0 +
          GeneralProfilesQ7Small.betaAt
            (xType [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
            (xLevel [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf.betaW +
          GeneralProfilesQ7Small.pairXSum
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))))
            lf.pairW
            (xType [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
            (xLevel [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x) +
          lf.L * GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 *
            (7 - xLevel [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)) +
        lf.L * (GeneralProfilesQ7Small.cellAt ic).ln := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let cc : GeneralProfilesQ7Small.Cell := GeneralProfilesQ7Small.cellAt ic
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strataCheck : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  have hlevels := checkLeafLevels_model_point p1 p2 p3 p4 p5 h1 h2 h3 h4 h5
    ic hic24 lf hTypes x.val.1
  let t := toCoreType (typeAt [p1,p2,p3,p4,p5] c x.val.1)
  have hkspec := checkLeafLevels_spec p1 p2 p3 p4 p5
    (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) cc lf.L
    strataCheck pairsCheck lf t.r (lf.typeW.getD x.val.1.val 0)
    (lf.rsumW.getD (t.r - 2) 0) t.lo (t.hi + 1 - t.lo) hlevels
  have hlo : t.lo ≤ xLevel P c x := x.property.1
  have hhi : xLevel P c x ≤ t.hi := x.property.2
  have hk : xLevel P c x - t.lo < t.hi + 1 - t.lo := by omega
  have hvar := hkspec (xLevel P c x - t.lo) hk
  have hjeq : t.lo + (xLevel P c x - t.lo) = xLevel P c x := by omega
  have hvar' : GeneralProfilesQ7Small.checkLeafVar p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) cc lf.L
      strataCheck pairsCheck lf t.r (lf.typeW.getD x.val.1.val 0)
      (lf.rsumW.getD (t.r - 2) 0) (xLevel P c x) = true := by
    rw [← hjeq]
    exact hvar
  have hineq := checkLeafVar_ineq p1 p2 p3 p4 p5
    (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) cc lf.L
    strataCheck pairsCheck lf t.r (lf.typeW.getD x.val.1.val 0)
    (lf.rsumW.getD (t.r - 2) 0) (xLevel P c x) hvar'
  simpa [xType, xLevel, toCoreType, P, c, cc, t, types, pairsCheck, strataCheck] using hineq

set_option maxHeartbeats 2000000 in
lemma leaf_x_dual
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (x : XVar [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
    (hL : 0 < lf.L)
    (hlenH : lf.hW.length = 6)
    (hvH : GeneralProfilesQ7Small.validHList lf.hW = true)
    (hlenBeta : lf.betaW.length =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).length)
    (hvalidPairW : GeneralProfilesQ7Small.validPairW
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length lf.pairW = true)
    (hTypes : GeneralProfilesQ7Small.checkLeafTypes p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
      (GeneralProfilesQ7Small.cellAt ic) lf.L
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      lf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      lf.typeW = true) :
    (∑ row : RowC [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        leafY p1 p2 p3 p4 p5 ic
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf row *
          coefC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row (Sum.inl x)) ≤
      objX [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let cc : GeneralProfilesQ7Small.Cell := GeneralProfilesQ7Small.cellAt ic
  have hsum := sum_rowC_leafY_coef_x p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5
    ic hic24 lf x hL hlenH hvH hlenBeta hvalidPairW
  rw [hsum]
  have hineq := checkLeafVar_model_ineq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5
    ic hic24 lf x hTypes
  have hld : 0 < cc.ld := cell_ld_pos_model ic hic24
  have hj7 : xLevel P c x ≤ 7 := by
    have h1' := typeAt_hi_le_seven P c x.val.1
    have h2' : xLevel P c x ≤ (typeAt P c x.val.1).hi := x.property.2
    exact le_trans h2' h1'
  have hineq' : cc.ld *
        (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
          (xType P c x).r (xLevel P c x)
          (lf.hW.getD ((xType P c x).r - 1) []) + 7 * lf.L) ≤
      cc.ld * (GeneralProfilesQ7Small.hPosSum (xType P c x).r (xLevel P c x)
          (lf.hW.getD ((xType P c x).r - 2) []) +
        (lf.typeW.getD x.val.1.val 0 +
          lf.rsumW.getD ((xType P c x).r - 2) 0 +
          GeneralProfilesQ7Small.betaAt (xType P c x).r (xLevel P c x)
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw cc (rawStates p1 p2 p3 p4 p5))) lf.betaW +
          GeneralProfilesQ7Small.pairXSum
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw cc (rawStates p1 p2 p3 p4 p5))))
            lf.pairW (xType P c x).r (xLevel P c x)) +
        lf.L * GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 *
          (7 - xLevel P c x)) +
      lf.L * cc.ln := by
    simpa only [Nat.add_assoc] using hineq
  have hobjineq := checker_ineq_to_obj p1 p2 p3 p4 p5
    (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) cc lf.L
    (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
      (xType P c x).r (xLevel P c x)
      (lf.hW.getD ((xType P c x).r - 1) []))
    (GeneralProfilesQ7Small.hPosSum (xType P c x).r (xLevel P c x)
      (lf.hW.getD ((xType P c x).r - 2) []))
    (lf.typeW.getD x.val.1.val 0 +
      lf.rsumW.getD ((xType P c x).r - 2) 0 +
      GeneralProfilesQ7Small.betaAt (xType P c x).r (xLevel P c x)
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw cc (rawStates p1 p2 p3 p4 p5))) lf.betaW +
      GeneralProfilesQ7Small.pairXSum
        (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
          (GeneralProfilesQ7Small.pairsOf
            (typesFromRaw cc (rawStates p1 p2 p3 p4 p5))))
        lf.pairW (xType P c x).r (xLevel P c x))
    (xLevel P c x) hld hL hj7 hineq' 
  have hobj : (((GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 : Nat) : ℚ) *
        ((7 : ℚ) - (xLevel P c x : ℚ)) - 7) +
      ((cc.ln : ℚ) / (cc.ld : ℚ)) = objX P c x := by
    have hnOf : nOf P = GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 := by
      rw [nOf_cons5]; rfl
    have hsub7 : ((7 - xLevel P c x : Nat) : ℚ) =
        (7 : ℚ) - (xLevel P c x : ℚ) := by
      rw [Nat.cast_sub hj7]; norm_num
    have hcln : c.ln = cc.ln := by simp [c, cc, toModelCell]
    have hcld : c.ld = cc.ld := by simp [c, cc, toModelCell]
    unfold objX Cell.lam
    rw [← hnOf, ← hsub7]
    push_cast
    rw [hcln, hcld]
  change _ ≤ objX P c x
  rw [← hobj]
  push_cast at hobjineq ⊢
  convert hobjineq using 2 <;> ring

end

end Q7Small
end GeneralProfilesD7
