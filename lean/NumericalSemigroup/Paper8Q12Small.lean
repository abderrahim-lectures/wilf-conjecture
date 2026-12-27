import NumericalSemigroup.Paper8Q12Data
import NumericalSemigroup.GeneralProfileBands

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

open NumericalSemigroup

namespace Paper8Witnesses.Q12Rho3074

lemma mult : data.NS.mult = 4153 := data.mult
lemma conductor : data.NS.conductor = 46762 := data.conductor
lemma q : data.NS.q = 12 := by rw [data.q]; decide
lemma rho : data.NS.rho = 3074 := by rw [data.rho]; decide

lemma Pleft : data.NS.Pleft = {4153, 5025, 5028, 5083, 5091} := by
  rw [data.Pleft_eq (by decide) (by decide)]
  decide

lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide

lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  rw [rho]
  decide

end Paper8Witnesses.Q12Rho3074
