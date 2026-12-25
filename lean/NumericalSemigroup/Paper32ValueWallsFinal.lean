import NumericalSemigroup.Paper32ValueCerts

/-!
# Paper 32: unconditional `prop:value-walls`

`Paper32ValueCerts.prop_value_walls` kept the three persistent-core inputs
(`TotalSourceBound`, `BipMinCut`, `PersistentTrafficEquiv`) as explicit
`ValueWallHypReduced` hypotheses.  Those three inputs are now proved in
`Paper32ValueDefs`, `Paper32BipFlow` and `Paper32Persistent`; this module
discharges them and states the proposition without hypotheses.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

/-- The three persistent-core inputs hold for every value-wall family at
every depth `q` past its threshold. -/
lemma valueWallHypReduced_of (F : ValueWallData) (hF : IsValueWallData F)
    (q : ℕ) (hq : F.qfail ≤ q) : ValueWallHypReduced F q := by
  obtain ⟨hA, hpos, hb_mem, hb_max, hm0, hB0le, hqcond, hthresh, hsparse⟩ := hF
  refine ⟨totalSourceBound_proved ((q - F.A) :: F.mu),
    fun z => bipMinCut_proved _ _ _, ?_⟩
  exact persistTrafficEquiv_proved F.A hA F.mu hpos (muMax F.mu) hb_mem hb_max
    q (hqcond q hq).1 (hqcond q hq).2.1 (hqcond q hq).2.2

/-- Paper 32, Proposition `prop:value-walls`, unconditional form: all five
families have the exact table data and thresholds, F1/F2 fail from `q = 26`,
and the new families G1, G2, G3 fail from `q = 34, 58, 109`. -/
theorem prop_value_walls_unconditional :
    IsValueWallData famF1 ∧ IsValueWallData famF2 ∧ IsValueWallData famG1 ∧
    IsValueWallData famG2 ∧ IsValueWallData famG3 ∧
    (∀ q : ℕ, 26 ≤ q →
      Wbound q 20 (f1List q) < 0 ∧ Wbound q 21 (f2List q) < 0) ∧
    (∀ q : ℕ, 34 ≤ q →
      Wbound q famG1.m0 ((q - famG1.A) :: famG1.mu) < 0) ∧
    (∀ q : ℕ, 58 ≤ q →
      Wbound q famG2.m0 ((q - famG2.A) :: famG2.mu) < 0) ∧
    (∀ q : ℕ, 109 ≤ q →
      Wbound q famG3.m0 ((q - famG3.A) :: famG3.mu) < 0) := by
  obtain ⟨hF1, hF2, hG1, hG2, hG3, hF12, hG1c, hG2c, hG3c⟩ := prop_value_walls
  refine ⟨hF1, hF2, hG1, hG2, hG3, hF12, ?_, ?_, ?_⟩
  · intro q hq
    exact hG1c q hq (valueWallHypReduced_of famG1 hG1 q (by simpa [famG1] using hq))
  · intro q hq
    exact hG2c q hq (valueWallHypReduced_of famG2 hG2 q (by simpa [famG2] using hq))
  · intro q hq
    exact hG3c q hq (valueWallHypReduced_of famG3 hG3 q (by simpa [famG3] using hq))

end Paper32
end NumericalSemigroup
