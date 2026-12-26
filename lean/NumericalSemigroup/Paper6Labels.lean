import NumericalSemigroup.Paper6Corrected
import NumericalSemigroup.Paper6Constraints
import NumericalSemigroup.Paper6ConstraintsS1
import NumericalSemigroup.Paper6ConstraintsRS
import NumericalSemigroup.Paper6ConstraintsRSG
import NumericalSemigroup.Paper6ConstraintsSC
import NumericalSemigroup.Paper6Q8Final
import NumericalSemigroup.Paper6BacherWitnesses
import NumericalSemigroup.Paper6StrongFail

/-!
# Paper 6 labels

Stable aliases for the twelve labelled results of
`papers/wilf-corrected-concentrated-bound.tex` (v3).  The aliases keep the
original definitions of the modules where the proofs live and record the
paper label for the audit script.
-/

namespace Paper6Labels

def lem_concentrated := NumericalSemigroup.Paper6Corrected.lem_concentrated
def lem_gap := NumericalSemigroup.Paper6Corrected.lem_gap
def thm_corrected := NumericalSemigroup.Paper6Corrected.thm_corrected

def lem_ckpm := NumericalSemigroup.Paper6Constraints.lem_ckpm
def lem_s1 := NumericalSemigroup.Paper6Constraints.lem_s1
def lem_rs := NumericalSemigroup.Paper6Constraints.lem_rs
def lem_rsg := NumericalSemigroup.Paper6Constraints.lem_rsg
def lem_sc := NumericalSemigroup.Paper6Constraints.lem_sc

def prop_ordinaryfail := BacherOrdinaryFail.Paper6Bacher.paper6_prop_ordinaryfail
-- Unconditional `prop:strongfail` (all three witnesses, including `(14,4)`).
def prop_strongfail := Paper6StrongFail.paper6_prop_strongfail
-- Kept for compatibility: the `(14,4)`-conditional assembly.
def prop_strongfail_of_14 := Paper6StrongFail.paper6_prop_strongfail_of_14

def lem_q8lp := NumericalSemigroup.Paper6Q8Final.lem_q8lp_of_certificate
def thm_depth8 := NumericalSemigroup.Paper6Q8Final.thm_depth8_of_certificate

end Paper6Labels
