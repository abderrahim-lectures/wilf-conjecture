import NumericalSemigroup.M3MarginProof

/-!
# `checkLP = true` implies semantic `DirectOK`
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

theorem checkLP_directOK (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (L : Nat) (typeW rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (hchk : GeneralProfilesQ7Small.checkLP p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.cellAt ic)
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      L typeW rsumW hW = true) :
    DirectOK [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  set c := toModelCell (GeneralProfilesQ7Small.cellAt ic) with hcdef
  have hprops := checkLP_props p1 p2 p3 p4 p5
    (GeneralProfilesQ7Small.cellAt ic)
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
    L typeW rsumW hW hchk
  rcases hprops with ⟨hL, hlenT, hlenR, hlenH, hvH, hcheck, hmargin⟩
  let y : Row0 [p1,p2,p3,p4,p5] c → ℚ :=
    lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
  refine ⟨y, ?_, ?_, ?_⟩
  · intro row
    exact lpRowY_nonpos [p1,p2,p3,p4,p5] c typeW rsumW hW L hL row
  · intro x
    have hsum := sum_row0_lpY_coef0 p1 p2 p3 p4 p5 hp1 c x hW L typeW rsumW
      hL hlenH hvH
    -- checker block at the type of x
    have hblock := checkTypes_model_point p1 p2 p3 p4 p5 h1 h2 h3 h4 h5
      ic hic24 (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) L rsumW hW typeW hcheck
      x.val.1
    have hjlo : (toCoreType (typeAt [p1,p2,p3,p4,p5] c x.val.1)).lo ≤
        xLevel [p1,p2,p3,p4,p5] c x := by
      simpa [toCoreType, xLevel] using x.property.1
    have hjhi : xLevel [p1,p2,p3,p4,p5] c x ≤
        (toCoreType (typeAt [p1,p2,p3,p4,p5] c x.val.1)).hi := by
      simpa [toCoreType, xLevel] using x.property.2
    have hineq := checkTypeBlock_ineq p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
      (GeneralProfilesQ7Small.cellAt ic) L rsumW hW
      (toCoreType (typeAt [p1,p2,p3,p4,p5] c x.val.1))
      (typeW.getD x.val.1.val 0) hblock
      (xLevel [p1,p2,p3,p4,p5] c x) hjlo hjhi
    have hj7 : xLevel [p1,p2,p3,p4,p5] c x ≤ 7 := by
      have hlt := typeAt_hi_le_seven [p1,p2,p3,p4,p5] c x.val.1
      have hx := x.property.2
      change xLevel [p1,p2,p3,p4,p5] c x ≤ (typeAt [p1,p2,p3,p4,p5] c x.val.1).hi at hx
      change xLevel [p1,p2,p3,p4,p5] c x ≤ 7
      omega
    have hobj := checker_ineq_to_obj p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
      (GeneralProfilesQ7Small.cellAt ic) L
      (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
        (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
        (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 1) []))
      (GeneralProfilesQ7Small.hPosSum
        (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
        (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) []))
      (typeW.getD x.val.1.val 0 +
        rsumW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) 0)
      (xLevel [p1,p2,p3,p4,p5] c x)
      (cell_ld_pos_model ic hic24) hL hj7 hineq
    -- convert to objX
    have hbase : ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 1) []) : Nat) : ℚ) / (L : ℚ) -
        ((GeneralProfilesQ7Small.hPosSum
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) []) : Nat) : ℚ) / (L : ℚ) -
        (((typeW.getD x.val.1.val 0 +
          rsumW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) 0 : Nat)) : ℚ) / (L : ℚ) ≤
          objX [p1,p2,p3,p4,p5] c x := by
      have hcomb : (((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 1) []) : Nat) : ℚ) -
        ((GeneralProfilesQ7Small.hPosSum
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) []) : Nat) : ℚ) -
        (((typeW.getD x.val.1.val 0 +
          rsumW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) 0 : Nat)) : ℚ)) / (L : ℚ) ≤
          objX [p1,p2,p3,p4,p5] c x := by
        have hR : ((GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 : Nat) : ℚ) *
              ((7 : ℚ) - (xLevel [p1,p2,p3,p4,p5] c x : ℚ)) - 7 +
              ((GeneralProfilesQ7Small.cellAt ic).ln : ℚ) /
                ((GeneralProfilesQ7Small.cellAt ic).ld : ℚ) =
            objX [p1,p2,p3,p4,p5] c x := by
          unfold objX Cell.lam
          have hn : GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 =
              nOf [p1,p2,p3,p4,p5] := by
            rw [nOf_cons5]; rfl
          rw [hn]
          push_cast
          have hsub7 : ((7 - xLevel [p1,p2,p3,p4,p5] c x : Nat) : ℚ) =
              (7 : ℚ) - (xLevel [p1,p2,p3,p4,p5] c x : ℚ) := by
            rw [Nat.cast_sub hj7]; norm_num
          rw [hsub7]
          simp [c, toModelCell]
        rw [← hR]
        exact hobj
      convert hcomb using 1 <;> ring_nf
    rw [hsum]
    exact hbase
  · -- margin
    have hm := checkLP_margin_lower_bound p1 p2 p3 p4 p5 hp1 h1 h2 h3 h4 h5
      hn3 hn5 ic hic24 L typeW rsumW hW hchk
    simpa [y] using hm

end

end Q7Small
end GeneralProfilesD7
