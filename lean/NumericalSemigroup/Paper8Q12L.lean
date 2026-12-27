import NumericalSemigroup.Paper8Q12Small

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

open scoped BigOperators
open NumericalSemigroup
namespace Paper8Witnesses.Q12Rho3074

lemma L_card : data.NS.L.card = 2133 := by
  rw [data.L_card]
  decide

end Paper8Witnesses.Q12Rho3074
