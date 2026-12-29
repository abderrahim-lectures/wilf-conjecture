import NumericalSemigroup.Paper16General
import NumericalSemigroup.Paper16M4AperyPoset
import NumericalSemigroup.Paper16HeightTwoGeneral

open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- `QType S` and the `Paper16.Q S` wrapper are order-isomorphic. -/
def qTypeIsoQ (S : NS) : QType S ≃o _root_.Paper16.Q S where
  toFun x :=
    { val := x.1
      mem := Finset.mem_erase.mpr ⟨x.2.2, x.2.1⟩ }
  invFun q := by
    have hq := Finset.mem_erase.mp q.mem
    exact ⟨q.val, hq.2, hq.1⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv q := by apply _root_.Paper16.Q.ext; rfl
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      change SLe S a.1 b.1
      exact h
    · intro h
      change SLe S a.1 b.1
      exact h

end

end Paper16
end NumericalSemigroup
