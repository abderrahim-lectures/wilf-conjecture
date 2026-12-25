import NumericalSemigroup.M3MarginProof

/-!
# Generic margin consequence of `marginOK`

For an arbitrary integer dual weight total `dualAbs`, `marginOK` gives the
strict bound `-1 < constQ - dualAbs / L`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma marginOK_constQ_gt (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (n L dualAbs : Nat) (hL : 0 < L) (hnEq : n = nOf5 p1 p2 p3 p4 p5)
    (hmargin : GeneralProfilesQ7Small.marginOK p1 p2 p3 p4 p5 n
      (GeneralProfilesQ7Small.cellAt ic) L dualAbs = true) :
    (-1 : ℚ) < constQ [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) -
      ((dualAbs : Nat) : ℚ) / (L : ℚ) := by
  set cc := GeneralProfilesQ7Small.cellAt ic with hccdef
  set c := toModelCell cc with hcdef
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLq
  have hld : 0 < cc.ld := cell_ld_pos_model ic hic24
  have hldq : (0 : ℚ) < (cc.ld : ℚ) := by exact_mod_cast hld
  have hldne : (cc.ld : ℚ) ≠ 0 := ne_of_gt hldq
  have hed : 0 < cc.ed := by
    unfold cc
    interval_cases ic <;> decide
  have hedq : (0 : ℚ) < (cc.ed : ℚ) := by exact_mod_cast hed
  have hedne : (cc.ed : ℚ) ≠ 0 := ne_of_gt hedq
  have hcln : c.ln = cc.ln := by simp [c, toModelCell]
  have hcld : c.ld = cc.ld := by simp [c, toModelCell]
  have hcen : c.en = cc.en := by simp [c, toModelCell]
  have hced : c.ed = cc.ed := by simp [c, toModelCell]
  have hmProp := marginOK_prop p1 p2 p3 p4 p5 n L dualAbs cc hmargin
  have hmQ : ((dualAbs : Nat) : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
      (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
        (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) <
      ((GeneralProfilesQ7Small.Kfun n : ℚ) + 1) * (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) +
        (cc.en : ℚ) * (cc.ld : ℚ) * (L : ℚ) +
        (cc.ln : ℚ) * (n : ℚ) * (L : ℚ) * (cc.ed : ℚ) := by
    exact_mod_cast hmProp
  have hN : nOf [p1,p2,p3,p4,p5] = n := by
    rw [nOf_cons5]
    simp only [GeneralProfilesQ7Small.nOf5] at hnEq
    omega
  have hK : Kfun (nOf [p1,p2,p3,p4,p5]) =
      (GeneralProfilesQ7Small.Kfun n : Int) := by
    rw [Kfun_cons5_eq p1 p2 p3 p4 p5 hn3 hn5]
    congr 1
    rw [show nOf5 p1 p2 p3 p4 p5 = n from hnEq.symm]
  have hLp := LpFun_cons5 p1 p2 p3 p4 p5
  have hnQ : (nOf [p1,p2,p3,p4,p5] : ℚ) = (n : ℚ) := by
    rw [hN]
  have hconstQ : constQ [p1,p2,p3,p4,p5] c =
      (GeneralProfilesQ7Small.Kfun n : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
        ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
        ((cc.en : ℚ) / (cc.ed : ℚ)) := by
    unfold constQ Cell.lam Cell.extra
    rw [hK, hLp]
    rw [hnQ, hcln, hcld, hcen, hced]
    push_cast
    ring
  have hcore : (-1 : ℚ) <
      (GeneralProfilesQ7Small.Kfun n : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
        ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
        ((cc.en : ℚ) / (cc.ed : ℚ)) -
        ((dualAbs : Nat) : ℚ) / (L : ℚ) := by
    have hprod : (0 : ℚ) < (L : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) := by positivity
    have hdiff : 0 <
        ((GeneralProfilesQ7Small.Kfun n : ℚ) + 1) * (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) +
          (cc.en : ℚ) * (cc.ld : ℚ) * (L : ℚ) +
          (cc.ln : ℚ) * (n : ℚ) * (L : ℚ) * (cc.ed : ℚ) -
        (((dualAbs : Nat) : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
            (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ)) := by linarith [hmQ]
    have hEq : ((GeneralProfilesQ7Small.Kfun n : ℚ) + 1) * (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) +
          (cc.en : ℚ) * (cc.ld : ℚ) * (L : ℚ) +
          (cc.ln : ℚ) * (n : ℚ) * (L : ℚ) * (cc.ed : ℚ) -
        (((dualAbs : Nat) : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
            (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ)) =
        (1 + ((GeneralProfilesQ7Small.Kfun n : ℚ) -
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
          ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
          ((cc.en : ℚ) / (cc.ed : ℚ)) -
          ((dualAbs : Nat) : ℚ) / (L : ℚ))) *
          ((L : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ)) := by
      field_simp [hLne, hldne, hedne]
      ring_nf
    have hposA : 0 < 1 + ((GeneralProfilesQ7Small.Kfun n : ℚ) -
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
          ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
          ((cc.en : ℚ) / (cc.ed : ℚ)) -
          ((dualAbs : Nat) : ℚ) / (L : ℚ)) := by
      have hdiff' : 0 < (1 + ((GeneralProfilesQ7Small.Kfun n : ℚ) -
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
          ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
          ((cc.en : ℚ) / (cc.ed : ℚ)) -
          ((dualAbs : Nat) : ℚ) / (L : ℚ))) *
          ((L : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ)) := by
        rw [← hEq]
        exact hdiff
      rw [mul_comm] at hdiff'
      exact pos_of_mul_pos_right hdiff' (le_of_lt hprod)
    linarith
  rw [hconstQ]
  exact hcore

end

end Q7Small
end GeneralProfilesD7
