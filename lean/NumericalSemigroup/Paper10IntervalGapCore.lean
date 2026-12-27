import NumericalSemigroup.Paper10IntervalGapZero
import NumericalSemigroup.Paper10Core

namespace NumericalSemigroup
namespace Paper10

/-- The standalone Region B predicate is definitionally the coordinator's
`Paper10.RegionBQ4` predicate. -/
theorem intervalGapRegionBQ4_iff (S : NS) :
    intervalGapRegionBQ4 S ↔ RegionBQ4 S := by
  rfl

/-- **Proposition `prop:intervalgap`, using the project core predicate.**
No fixed positive real constant gives `p₄ ≥ c m` throughout Region B. -/
theorem prop_intervalgap_core :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ S : NS, RegionBQ4 S →
      c * (S.mult : ℝ) ≤ (S.p 4 : ℝ) := by
  simpa only [intervalGapRegionBQ4_iff] using prop_intervalgap

/-- The explicit zero-`p₄` witness, repackaged with `Paper10.RegionBQ4`. -/
theorem regionBZero_regionB_core : RegionBQ4 regionBZeroNS :=
  (intervalGapRegionBQ4_iff regionBZeroNS).1 regionBZero_regionB


end Paper10
end NumericalSemigroup
