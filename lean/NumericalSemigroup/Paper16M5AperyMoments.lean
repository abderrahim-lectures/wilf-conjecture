import NumericalSemigroup.Paper16M5Moments
import NumericalSemigroup.Basic

open scoped BigOperators
open NumericalSemigroup
open PowerSeries

namespace Paper16.Moments
namespace NumericalSemigroup.NS

/-- Project-API specialization of `lem:momentrecur`, with
`s_j = Σ w∈Ap(S,m), choose w j` and `s₀ = m` proved by `apery_card`. -/
theorem specialized_apery_moment_recurrence (S : NS) (c : ℕ → ℤ) (k : ℕ)
    (hAM : coeffSeries (binomialMoment S.apery) * momentSeries c =
      1 - (1 + PowerSeries.X : ℤ⟦X⟧) ^ S.mult)
    (hk : 1 ≤ k) :
    S.mult * tau c k +
        ∑ j ∈ Finset.Ico 1 k, binomialMoment S.apery j * tau c (k - j) =
      -(S.mult.choose k : ℤ) := by
  apply apery_moment_recurrence c (binomialMoment S.apery) S.mult k hAM ?_ hk
  rw [binomialMoment_zero, S.apery_card]

end NumericalSemigroup.NS
end Paper16.Moments
