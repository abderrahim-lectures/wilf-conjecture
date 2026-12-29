import NumericalSemigroup.Paper15Additive
import NumericalSemigroup.Paper15Formal
/-!
# The additive exclusion stated directly on `sigma5` and `sigma6`
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The exact rational additive gap of a formal signature. -/
def Sig.additiveGap (s : Sig) : ℚ := additiveGapQ (s.a 1) (s.a 2) (s.a 3)

/-- Corollary `cor:additiveexclude`, using the actual signature declarations
from the formal-family direction. -/
theorem cor_additiveexclude_sigma (t : ℕ) (ht : 1 ≤ t) :
    0 < (sigma5 t).additiveGap ∧ 0 < (sigma6 t).additiveGap := by
  have h := cor_additiveexclude t ht
  simpa [Sig.additiveGap, sigma5, sigma6, formal5A, formal5B, formal5C,
    formal6A, formal6B, formal6C, A5, B5, C5, A6, B6, C6] using h

end

end Paper15
end NumericalSemigroup
