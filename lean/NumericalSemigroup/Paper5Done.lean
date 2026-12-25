import NumericalSemigroup.Q6Depth6
import NumericalSemigroup.Paper5Assembly
import NumericalSemigroup.Paper5Q7Sound
import NumericalSemigroup.Q7BridgeConcl
import NumericalSemigroup.Paper5Q7SmallBridge

/-!
# Paper 5: assembled paper-facing theorems

This module collects the unconditional depth-six theorem, the depth-seven
large-`n` corollaries obtained from the verified `q = 6` LP certificates, and
the depth-seven small-`n` theorems from the `q = 7` certificate bridges.
`Paper5Q7SmallBridge` supplies `q7_small_coverage_proved`, `lem_d7n345`,
the unconditional `thm_depth7`, and the unconditional `cor_largen_q8` in
this same namespace.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Paper5Done

/-- `lem:d6lp`: q=6, p_5=0, 3≤n≤6 ⇒ Φ_6(n) ≤ W_0(S). -/
theorem lem_d6lp :
    ∀ S : NS, S.q = 6 → S.p 5 = 0 → 3 ≤ S.Pleft.card →
      S.Pleft.card ≤ 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 :=
  Q6Bridge.lem_d6lp

/-- `thm:depth6`: every depth-six numerical semigroup satisfies
`W_0(S) ≥ Φ_6(|P ∩ L|)`. -/
theorem thm_depth6 :
    ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 :=
  Q6Bridge.thm_depth6

/-- `cor:d7large`: the large-`n` depth-seven bound from `lem:d7bool` and
`thm:depth6`. -/
theorem cor_d7large :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.cor_d7large_of_depth6 Q6Bridge.thm_depth6

/-- `cor:largen` at depth seven (unconditional, from `thm:depth6`). -/
theorem cor_largen_q7 :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.cor_largen_q7_of_depth6 Q6Bridge.thm_depth6

/-- `lem:d7n267` (n = 2 clause from `Paper5Assembly`, n = 6,7 from the
verified `q = 7` `n = 6,7` certificate bridge). -/
theorem lem_d7n267 :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 2 ∨ S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  intro S hq hp6 hn
  rcases hn with h2 | h67
  · exact Paper5Assembly.lem_d7n267_n2 S hq h2
  · exact Q7Bridge.lem_d7n267_n67 S hq hp6 h67

/-- `lem:d7n267` restricted to `n = 6,7`. -/
theorem lem_d7n267_n67 :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  Q7Bridge.lem_d7n267_n67

/-- `cor:largen` at depth eight, conditional on the all-profile depth-seven
bound (kept for compatibility; the unconditional `cor_largen_q8` is
provided by the imported `Paper5Q7SmallBridge`). -/
theorem cor_largen_q8_of_depth7
    (h7 : ∀ S : NS, S.q = 7 → FinalConditional.Phi 7 S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = 8 → S.p 7 = 0 → 9 ≤ S.Pleft.card →
      FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.cor_largen_q8_of_depth7 h7

end Paper5Done
