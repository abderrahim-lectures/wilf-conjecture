import NumericalSemigroup.Paper6Audit
import NumericalSemigroup.Paper6Q8Bridge
import NumericalSemigroup.Paper6Q8BigM3

/-!
# Paper 6: final assembly of `lem:q8lp` and `thm:depth8`

The semantic reduction `Paper6Q8.q8SemanticReduction` is proved
unconditionally in `Paper6Q8BigM2.lean`.  The finite LP certificate enters
as the explicit predicate `Paper6Q8.Q8LPCertificate` (checked by
`research/formalization-paper6/verify_q8lp.py`); the theorems below state
the paper labels under that explicit bridge predicate, with no new axiom.
-/

open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper6Q8Final

/-- **Lemma `lem:q8lp`** from the explicit finite certificate. -/
theorem lem_q8lp_of_certificate (hcert : Paper6Q8.Q8LPCertificate) :
    Paper6Audit.Q8LP :=
  Paper6Q8.lem_q8lp_of_semantic Paper6Q8.q8SemanticReduction hcert

/-- **Theorem `thm:depth8`** from `lem:q8lp`. -/
theorem thm_depth8_of_certificate (hcert : Paper6Q8.Q8LPCertificate) :
    Paper6Audit.Statement_thm_depth8 :=
  Paper6Audit.thm_depth8 (lem_q8lp_of_certificate hcert)

end Paper6Q8Final
end NumericalSemigroup
