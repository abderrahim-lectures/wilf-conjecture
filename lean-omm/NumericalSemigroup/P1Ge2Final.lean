import NumericalSemigroup.P1Ge2HighMain
import NumericalSemigroup.Q5Bands

/-!
# Depth-five `p_1 ≥ 2` case: assembled theorem
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2
open Section5

noncomputable section

variable {S : NS}

/-- **Depth-five general bound in the `p_1 ≥ 2, p_4 = 0` case.** -/
theorem depth5_general_p1ge2 (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  by_cases hconc : S.Pleft = firstLevelPrims S
  · have h := Q5Bands.depth5_concentrated_NS (S := S) hq hconc
    have hρ : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
    linarith
  · have hst : 1 ≤ S.p 2 + S.p 3 := by
      by_contra hnot
      push Not at hnot
      have h2 : S.p 2 = 0 := by omega
      have h3 : S.p 3 = 0 := by omega
      have hP2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp h2
      have hP3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp h3
      apply hconc
      calc S.Pleft = S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3 :=
            Pleft_eq_levels_123 hq hp4
        _ = S.Plevel 1 := by rw [hP2, hP3]; simp
        _ = insert S.mult (S.Xlevel 1) := Plevel_one_eq (by omega : 2 ≤ S.q)
        _ = firstLevelPrims S := rfl
    by_cases hlow : 2 * S.rho ≤ S.mult
    · exact depth5_general_p1ge2_low hq hp4 hp1 hst hlow
    · have hhigh : S.mult < 2 * S.rho := by omega
      exact depth5_general_p1ge2_high hq hp4 hp1 hst hhigh

#print axioms depth5_general_p1ge2
#print axioms depth5_general_p1ge2_low
#print axioms depth5_general_p1ge2_high

end

end Depth5Gen
end NumericalSemigroup
