import NumericalSemigroup.Depth5N2
import NumericalSemigroup.TauCetiDepth5

/-!
# Depth-five all-profile assembly, `p_4 = 0`
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2
open Section5

noncomputable section

variable {S : NS}

/-- All depth-five profiles with `p_4 = 0` satisfy `W₀(S) ≥ Φ₅(n)` on `NS`. -/
theorem depth5_p4zero_NS (hq : S.q = 5) (hp4 : S.p 4 = 0) :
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
    have hpos1 : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    by_cases hp1one : S.p 1 = 1
    · by_cases hn2 : S.Pleft.card = 2
      · exact depth5_general_p1one_n2 hq hp1one hp4 hn2
      · have hn3 : 3 ≤ S.Pleft.card := by
          have h := Pleft_card_eq_profile hq hp4
          omega
        exact depth5_general_p1one hq hp1one hp4 hn3
    · have hp1ge2 : 2 ≤ S.p 1 := by omega
      exact depth5_general_p1ge2 hq hp4 hp1ge2

#print axioms depth5_p4zero_NS
#print axioms depth5_general_p1ge2
#print axioms depth5_general_p1one_n2

end

end Depth5Gen
end NumericalSemigroup
