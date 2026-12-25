import NumericalSemigroup.Paper30CensusData

/-!
# Paper 30: exact genus-≤-13 census tally

Kernel-checked evaluation of the packed Kunz-vector census: the tally of all
2,413 semigroups of genus at most 13 (excluding the additive monoid `ℕ`).
-/

namespace NumericalSemigroup.Paper30.CensusData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def e2 : Tally := { cnt := 13, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 13, wNeg := 0, wZero := 13, failA := 0, failB := 0, failC := 0, failD := 0 }
private theorem tallyM_2 : tallyM 2 = e2 := by decide
private def e3 : Tally := { cnt := 38, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 30, wNeg := 0, wZero := 14, failA := 8, failB := 0, failC := 0, failD := 0 }
private theorem tallyM_3 : tallyM 3 = e3 := by decide
private def e4 : Tally := { cnt := 107, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 67, wNeg := 0, wZero := 7, failA := 56, failB := 0, failC := 0, failD := 0 }
private theorem tallyM_4 : tallyM 4 = e4 := by decide
private def e5 : Tally := { cnt := 164, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 62, wNeg := 0, wZero := 5, failA := 121, failB := 2, failC := 2, failD := 0 }
private theorem tallyM_5 : tallyM 5 = e5 := by decide
private def e6 : Tally := { cnt := 298, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 81, wNeg := 0, wZero := 2, failA := 224, failB := 0, failC := 3, failD := 0 }
private theorem tallyM_6 : tallyM 6 = e6 := by decide
private def e7 : Tally := { cnt := 356, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 49, wNeg := 0, wZero := 2, failA := 307, failB := 5, failC := 16, failD := 5 }
private theorem tallyM_7 : tallyM 7 = e7 := by decide
private def e8 : Tally := { cnt := 434, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 42, wNeg := 0, wZero := 1, failA := 394, failB := 0, failC := 41, failD := 11 }
private theorem tallyM_8 : tallyM 8 = e8 := by decide
private def e9 : Tally := { cnt := 408, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 24, wNeg := 0, wZero := 1, failA := 371, failB := 1, failC := 90, failD := 38 }
private theorem tallyM_9 : tallyM 9 = e9 := by decide
private def e10 : Tally := { cnt := 324, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 15, wNeg := 0, wZero := 1, failA := 300, failB := 0, failC := 116, failD := 48 }
private theorem tallyM_10 : tallyM 10 = e10 := by decide
private def e11 : Tally := { cnt := 189, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 8, wNeg := 0, wZero := 1, failA := 175, failB := 0, failC := 55, failD := 27 }
private theorem tallyM_11 : tallyM 11 = e11 := by decide
private def e12 : Tally := { cnt := 68, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 4, wNeg := 0, wZero := 1, failA := 58, failB := 0, failC := 9, failD := 0 }
private theorem tallyM_12 : tallyM 12 = e12 := by decide
private def e13 : Tally := { cnt := 13, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 2, wNeg := 0, wZero := 1, failA := 9, failB := 0, failC := 0, failD := 0 }
private theorem tallyM_13 : tallyM 13 = e13 := by decide
private def e14 : Tally := { cnt := 1, ell1 := 1, cEqM := 1, smooth := 1, eEqM := 1, wNeg := 0, wZero := 1, failA := 0, failB := 0, failC := 0, failD := 0 }
private theorem tallyM_14 : tallyM 14 = e14 := by decide

/-- The exact total tally of all census rows of genus at most 13. -/
theorem totalTally13_eq_expected : totalTally13 = expectedTotal13 := by
  unfold totalTally13
  rw [tallyM_2, tallyM_3, tallyM_4, tallyM_5, tallyM_6, tallyM_7,
    tallyM_8, tallyM_9, tallyM_10, tallyM_11, tallyM_12, tallyM_13, tallyM_14]
  rfl

end NumericalSemigroup.Paper30.CensusData
