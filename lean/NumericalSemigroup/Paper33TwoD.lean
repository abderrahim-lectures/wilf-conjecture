import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper33TwoDBase
import NumericalSemigroup.Paper33TwoDArith
import NumericalSemigroup.Paper33TwoDL2
import NumericalSemigroup.Paper33TwoDDilation
import NumericalSemigroup.Paper33TwoDRowMatch
import NumericalSemigroup.Paper33TwoDMatchingPrep
import NumericalSemigroup.Paper33TwoDMatching
import NumericalSemigroup.Paper33TwoDStrong
import NumericalSemigroup.Paper33TwoDCor

/-!
# Paper 33, Wave-1 workstream `twod`: root module

This module collects the formalization of the five labelled results assigned
to the `twod` workstream:

* `lem:dilationlift`   — `lem_dilationlift` (`Paper33TwoDDilation`)
* `thm:2dmatching`     — `thm_2dmatching` (`Paper33TwoDMatching`)
* `cor:ritm2d`         — `cor_ritm2d` (`Paper33TwoDCor`)
* `thm:strongL2`       — `thm_strongL2` (`Paper33TwoDStrong`)
* `lem:L2row`          — `lem_L2row` (`Paper33TwoDL2`)

All theorem statements are over concrete `ℕ × ℕ` downsets with exact
`Nat`/`Int` arithmetic. No `sorry`, `admit`, `native_decide`, new axioms or
nonstandard constants are used; the `#print axioms` commands below display
the standard Lean/Mathlib axiom footprint.
-/

namespace NumericalSemigroup.Paper33

#print axioms lem_L2row
#print axioms lem_L2row_div
#print axioms lem_dilationlift
#print axioms thm_2dmatching
#print axioms thm_2dmatching_int
#print axioms cor_ritm2d
#print axioms cor_ritm2d_three
#print axioms thm_strongL2

/-- Root-module re-export of the 2D matching theorem `thm:2dmatching`
(needed so the root module itself declares a constant for the mechanical
module-enumeration check). -/
theorem thm_2dmatching_root (X : Finset P2) (hX : IsDown2 X) (hne : X.Nonempty) :
    vmG X ≥ X.card / 2 - 1 :=
  thm_2dmatching X hX hne

end NumericalSemigroup.Paper33
