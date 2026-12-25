import NumericalSemigroup.M3DirectSum

/-!
# From checker `checkTypes` to semantic dual feasibility
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma checkTypeBlock_ineq (p1 p2 p3 p4 p5 n : Nat)
    (cc : GeneralProfilesQ7Small.Cell) (L : Nat)
    (rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (t : GeneralProfilesQ7Small.TypeInfo) (tw : Nat)
    (h : GeneralProfilesQ7Small.checkTypeBlock p1 p2 p3 p4 p5 n cc L rsumW hW t tw = true)
    (j : Nat) (hjlo : t.lo ≤ j) (hjhi : j ≤ t.hi) :
    cc.ld * (GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 t.r j
        (hW.getD (t.r - 1) []) + 7 * L) ≤
      cc.ld * (GeneralProfilesQ7Small.hPosSum t.r j (hW.getD (t.r - 2) []) +
          (tw + rsumW.getD (t.r - 2) 0) + L * n * (7 - j)) + L * cc.ln := by
  unfold GeneralProfilesQ7Small.checkTypeBlock at h
  dsimp only at h
  have hlt : t.hi + 1 - t.lo = (t.hi + 1 - t.lo) := rfl
  have hkpos : j - t.lo < t.hi + 1 - t.lo := by omega
  have hstep := checkLevels_spec p1 p2 p3 p4 p5 n cc L t.r
    (tw + rsumW.getD (t.r - 2) 0) (hW.getD (t.r - 2) []) (hW.getD (t.r - 1) [])
    (t.hi + 1 - t.lo) t.lo h (j - t.lo) hkpos
  have hjeq : t.lo + (j - t.lo) = j := by omega
  simpa [hjeq] using hstep

lemma checkTypes_model_point (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (n L : Nat) (rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (typeW : List Nat)
    (hchk : GeneralProfilesQ7Small.checkTypes p1 p2 p3 p4 p5 n
      (GeneralProfilesQ7Small.cellAt ic) L rsumW hW
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      typeW = true)
    (ti : Fin (numTypes [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))) :
    GeneralProfilesQ7Small.checkTypeBlock p1 p2 p3 p4 p5 n
      (GeneralProfilesQ7Small.cellAt ic) L rsumW hW
      (toCoreType (typeAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti))
      (typeW.getD ti.val 0) = true := by
  have hEq := typesFromRaw_eq_typesOf p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hspec := checkTypes_spec p1 p2 p3 p4 p5 n
    (GeneralProfilesQ7Small.cellAt ic) L rsumW hW
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)) typeW hchk
  have hlen : (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).length = (typesOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
    rw [hEq]
    simp only [List.length_map]
  have hk : ti.val < (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).length := by
    rw [hlen]; exact ti.isLt
  have hpoint := hspec.2 ti.val hk
  have hk2 : ti.val < (typesOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := ti.isLt
  have hsome : some ((typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).get ⟨ti.val, hk⟩) =
      some (toCoreType (typeAt [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)) := by
    change some ((typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5))[ti.val]'hk) = _
    rw [← List.getElem?_eq_getElem hk]
    rw [hEq, List.getElem?_map]
    rw [List.getElem?_eq_getElem hk2]
    simp only [Option.map_some, Option.some.injEq]
    unfold typeAt
    simpa using congrArg toCoreType (List.get_eq_getElem
      (l := typesOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
      (i := ti)).symm
  have hget := Option.some.inj hsome
  rw [hget] at hpoint
  exact hpoint

lemma checker_ineq_to_obj (p1 p2 p3 p4 p5 n : Nat)
    (cc : GeneralProfilesQ7Small.Cell) (L : Nat)
    (neg pos base : Nat) (j : Nat)
    (hld : 0 < cc.ld) (hL : 0 < L) (hj7 : j ≤ 7)
    (hineq : cc.ld * (neg + 7 * L) ≤ cc.ld * (pos + base + L * n * (7 - j)) + L * cc.ln) :
    (((neg : Nat) : ℚ) - ((pos : Nat) : ℚ) - ((base : Nat) : ℚ)) / (L : ℚ) ≤
      ((n : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + ((cc.ln : ℚ) / (cc.ld : ℚ)) := by
  have hldq : (0 : ℚ) < (cc.ld : ℚ) := by exact_mod_cast hld
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hldne : (cc.ld : ℚ) ≠ 0 := ne_of_gt hldq
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLq
  have hineqQ : (cc.ld : ℚ) * (((neg : Nat) : ℚ) + 7 * (L : ℚ)) ≤
      (cc.ld : ℚ) * (((pos : Nat) : ℚ) + ((base : Nat) : ℚ) +
        (L : ℚ) * (n : ℚ) * (7 - (j : ℚ))) + (L : ℚ) * (cc.ln : ℚ) := by
    have hcast : ((cc.ld * (neg + 7 * L) : Nat) : ℚ) ≤
        ((cc.ld * (pos + base + L * n * (7 - j)) + L * cc.ln : Nat) : ℚ) := by
      exact_mod_cast hineq
    have h7j : ((7 - j : Nat) : ℚ) = (7 : ℚ) - (j : ℚ) := by
      rw [Nat.cast_sub hj7]; norm_num
    push_cast at hcast
    rw [h7j] at hcast
    convert hcast using 2 <;> ring
  rw [div_le_iff₀ hLq]
  have h1 : (cc.ld : ℚ) *
      (((neg : Nat) : ℚ) - ((pos : Nat) : ℚ) - ((base : Nat) : ℚ)) ≤
      (cc.ld : ℚ) * ((L : ℚ) * ((n : ℚ) * (7 - (j : ℚ)) - 7)) +
        (L : ℚ) * (cc.ln : ℚ) := by
    nlinarith [hineqQ]
  have h2 : ((neg : Nat) : ℚ) - ((pos : Nat) : ℚ) - ((base : Nat) : ℚ) ≤
      (((cc.ld : ℚ) * ((L : ℚ) * ((n : ℚ) * (7 - (j : ℚ)) - 7)) +
        (L : ℚ) * (cc.ln : ℚ)) / (cc.ld : ℚ)) := by
    rw [le_div_iff₀ hldq]
    nlinarith [h1]
  have h3 : (((cc.ld : ℚ) * ((L : ℚ) * ((n : ℚ) * (7 - (j : ℚ)) - 7)) +
        (L : ℚ) * (cc.ln : ℚ)) / (cc.ld : ℚ)) =
      (L : ℚ) * (((n : ℚ) * (7 - (j : ℚ)) - 7) + ((cc.ln : ℚ) / (cc.ld : ℚ))) := by
    field_simp [hldne]
  rw [h3] at h2
  simpa [mul_comm] using h2

end

end Q7Small
end GeneralProfilesD7
