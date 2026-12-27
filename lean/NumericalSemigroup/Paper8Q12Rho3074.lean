import NumericalSemigroup.Paper8Q12Dq
import NumericalSemigroup.Paper8Q12L
import NumericalSemigroup.GeneralProfileBands

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

open NumericalSemigroup

namespace Paper8Witnesses.Q12Rho3074

lemma W0 : data.NS.W0 = 1727 := by
  unfold NumericalSemigroup.NS.W0
  rw [Pleft_card, L_card, q, dq_card, rho]
  norm_num

lemma Phi : FinalConditional.Phi 12 5 = -1340 := by
  rw [GeneralProfileBands.Phi_closed_form 12 5 (by norm_num)]
  decide

lemma strong_defect : data.NS.W0 - (data.NS.rho : ℤ) -
    FinalConditional.Phi 12 5 = -7 := by
  rw [W0, rho, Phi]
  norm_num

lemma strong_only : FinalConditional.Phi 12 5 ≤ data.NS.W0 ∧
    data.NS.W0 - (data.NS.rho : ℤ) < FinalConditional.Phi 12 5 := by
  rw [W0, rho, Phi]
  norm_num

end Paper8Witnesses.Q12Rho3074
