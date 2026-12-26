import NumericalSemigroup.Paper6Audit
import NumericalSemigroup.Paper6Corrected
import NumericalSemigroup.Paper5StrongFail
import NumericalSemigroup.Paper6StrongFail14

/-!
# Paper 6: `prop:strongfail`

The `(12,5)` and `(20,3)` strong failures are the witnesses already
formalized in `Paper5StrongFail`.  The `(14,4)` witness is proved
structurally in `Paper6StrongFail14`.  This module packages all three
components and proves the unconditional statement.
-/

open NumericalSemigroup

namespace Paper6StrongFail

/-- Paper 5's concentrated predicate is Paper 6's concentrated predicate. -/
lemma concentrated_of_paper5 {S : NS} (hq : 2 ≤ S.q)
    (h : Paper5StrongFail.IsConcentrated S) : Paper6Audit.Concentrated S :=
  (Paper6Corrected.isConcentrated_iff_profile S hq).2 h

/-- Strong failure at `(12,5)` from Paper 5's witness family. -/
lemma strongfail12 : Paper6Audit.StrongFailConcentratedAt 12 5 := by
  obtain ⟨S, hq, hP, hconc, hlt⟩ := Paper5StrongFail.witness12_strongfail
  exact ⟨S, hq, hP, concentrated_of_paper5 (by omega) hconc, hlt⟩

/-- Strong failure at `(20,3)` from Paper 5's depth-20 witness. -/
lemma strongfail20 : Paper6Audit.StrongFailConcentratedAt 20 3 := by
  obtain ⟨S, hq, hP, hconc, hlt⟩ := Paper5StrongFail.prop_strongfail.2.2
  exact ⟨S, hq, hP, concentrated_of_paper5 (by omega) hconc, hlt⟩

/-- Assembly of `prop:strongfail` from the three components. -/
theorem paper6_prop_strongfail_of_14 (h14 : Paper6Audit.StrongFailConcentratedAt 14 4) :
    Paper6Audit.Statement_prop_strongfail :=
  ⟨strongfail12, h14, strongfail20⟩

/-- **Proposition `prop:strongfail`** unconditional: concentrated strong
failures at `(12,5)`, `(14,4)` and `(20,3)`. -/
theorem paper6_prop_strongfail : Paper6Audit.Statement_prop_strongfail :=
  -- Feed the structural `(14,4)` witness into the three-component assembly.
  paper6_prop_strongfail_of_14 Paper6StrongFail14.strongFailConcentratedAt_14_4

end Paper6StrongFail
