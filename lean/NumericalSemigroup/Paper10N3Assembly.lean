import NumericalSemigroup.Paper10Profile210
import NumericalSemigroup.Paper10Profile120
import NumericalSemigroup.Paper10N3Complete

/-!
# Unconditional corrected `cor:n3complete`

Connects the compiled Paper 10 profile theorems `thm:210` and `thm:120` to the
six-profile assembly.  The statement is corrected to `-1 ≤ W₀ ∧ 0 ≤ W`, since
the `(3,0,0)` near case has `W₀ = -1` (paper erratum).
-/

namespace NumericalSemigroup.Paper10

/-- Discharge the A4 input predicate using the compiled `thm:210`. -/
theorem thm210W0Nonneg_of_thm_210 : Thm210W0Nonneg := by
  intro S hq hp1 hp2 hp3
  exact (thm_210 S ⟨hq, hp1, hp2, hp3⟩).1

/-- Discharge the A4 input predicate using the compiled `thm:120`. -/
theorem thm120W0Nonneg_of_thm_120 : Thm120W0Nonneg := by
  intro S hq hp1 hp2 hp3
  exact (thm_120 S ⟨hq, hp1, hp2, hp3⟩).1

/-- Unconditional corrected `cor:n3complete`: all three-left-primitive
semigroups at depth four satisfy `W₀ ≥ -1` and `W ≥ 0`. -/
theorem cor_n3complete_unconditional (S : NS) (hq : S.q = 4)
    (hn : S.Pleft.card = 3) : -1 ≤ S.W0 ∧ 0 ≤ S.W :=
  cor_n3complete_corrected thm210W0Nonneg_of_thm_210 thm120W0Nonneg_of_thm_120 S hq hn

end NumericalSemigroup.Paper10
