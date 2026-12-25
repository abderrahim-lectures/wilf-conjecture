import NumericalSemigroup.Q7SmallMainB
import NumericalSemigroup.M4Coverage
import NumericalSemigroup.Q6Depth6
import NumericalSemigroup.Q7BridgeConcl
import NumericalSemigroup.Paper5Assembly

/-!
# Depth-seven theorem: unconditional assembly

Closes the q=7 small-`n` certificate bridge: `M4Coverage.q7_small_coverage_proved`
discharges the `Q7SmallCoverage` hypothesis of `Q7SmallMainB.lem_d7n345_of_coverage`,
giving `lem:d7n345`, the unconditional `thm:depth7`, and `cor:largen` at depth 8.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Paper5Done

/-- Semantic certificate coverage for all `n ∈ {3,4,5}` q=7 profiles and cells. -/
theorem q7_small_coverage_proved :
    GeneralProfilesD7.Q7Small.Q7SmallCoverage :=
  GeneralProfilesD7.Q7Small.q7_small_coverage_proved

/-- `lem:d7n345`: q=7, p_6=0, 3≤n≤5 ⇒ Φ_7(n) ≤ W_0(S). -/
theorem lem_d7n345 :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 3 ≤ S.Pleft.card →
      S.Pleft.card ≤ 5 →
        FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  GeneralProfilesD7.Q7Small.lem_d7n345_of_coverage
    GeneralProfilesD7.Q7Small.q7_small_coverage_proved

/-- `thm:depth7`: every depth-seven numerical semigroup satisfies
`W_0(S) ≥ Φ_7(|P ∩ L|)` (unconditional). -/
theorem thm_depth7 :
    ∀ S : NS, S.q = 7 → FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.thm_depth7_of_small Q6Bridge.thm_depth6
    Q7Bridge.lem_d7n267_n67 lem_d7n345

/-- `cor:largen` at depth eight (unconditional, from `thm:depth7`). -/
theorem cor_largen_q8 :
    ∀ S : NS, S.q = 8 → S.p 7 = 0 → 9 ≤ S.Pleft.card →
      FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.cor_largen_q8_of_depth7 thm_depth7

end Paper5Done
