import NumericalSemigroup.Paper12BoolSmallN4
import NumericalSemigroup.Paper12BoolTableFinal
import NumericalSemigroup.Paper12BoolAsymptotics

/-!
Checked Paper 12 Boolean small-`n`/table package and the precise asymptotic
reduction. The two leading `IsEquivalent` formulas remain explicitly named
arguments; no unproved finite or analytic claim is asserted.
-/

namespace Paper12Boolean

open Filter Asymptotics Topology

/-- Final asymptotic interface: `thm:boolasymp` follows as soon as its two
leading asymptotic equivalences are supplied. -/
theorem thm_boolasymp_of_two_estimates {n : ℕ} (hn : 3 ≤ n)
    (hS : (fun q : ℕ => (Slack q n : ℝ)) ~[Filter.atTop]
      (fun q : ℕ => boolSlackCoefficient n * (q : ℝ) ^ (n - 1)))
    (hM : (fun q : ℕ => (maxF q n : ℝ)) ~[Filter.atTop]
      (fun q : ℕ => boolMaxFCoefficient n * (q : ℝ) ^ (n - 1))) :
    BoolAsympStatement n :=
  boolAsympStatement_of_isEquivalent hn hS hM

#print axioms Paper12Boolean.thm_boolasymp_of_two_estimates
#print axioms Paper12Boolean.prop_booltable_of_small_n_check
#print axioms Paper12Boolean.generated_boolTableStatement
#print axioms NumericalSemigroup.Paper12.SmallN.thm_boolsmalln

end Paper12Boolean
