import NumericalSemigroup.Paper12Cap

/-!
# Paper 12: the combined diagonal-chain lemma (`lem:chain`)

This module combines the chain order/caps of `Paper12Cap.lem_chain_order_and_caps`
with the affine objective identity of `Paper12Cap.defectF_eq_capObjective`.
The paper's convention is `lambda_{r,0}=0`; the hypothesis `lam q 0 = 0` makes
the existing `Paper11.LP.defectF` agree with the staircase objective.
-/

open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 400000

namespace NumericalSemigroup
namespace Paper12

/-- **Lemma `lem:chain`**, with the paper's `lambda_{q,0}=0` convention. -/
theorem lem_chain {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hJ2 : 2 ≤ J) (hJq : J ≤ q - 1) {lam : ℕ → ℕ → ℚ}
    (hlam : CapArray q n J lam) (hzero : lam q 0 = 0) :
    (∀ r, 2 ≤ r → r ≤ q - 1 → chainA lam q r ≤ chainB lam q r) ∧
    (∀ r, 2 ≤ r → r ≤ q - 1 → chainB lam q (r + 1) ≤ chainA lam q r) ∧
    (∀ r, 2 ≤ r → r ≤ q → 0 ≤ chainB lam q r) ∧
    (∀ r, 2 ≤ r → r ≤ q →
      chainB lam q r ≤ if r ≤ q + 1 - J then 1 else ((n : ℚ) - 2) / (n + r - 2)) ∧
    (∀ r, 2 ≤ r → r ≤ q - 1 →
      chainA lam q r ≤ if r ≤ q - J then 1 else ((n : ℚ) - 2) / (n + r - 2)) ∧
    Paper11.LP.defectF q n lam = capObjective q n lam := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    lem_chain_order_and_caps hq hn hJ2 hJq hlam
  exact ⟨h1, h2, h3, h4, h5, defectF_eq_capObjective hq hzero⟩

#print axioms NumericalSemigroup.Paper12.lem_chain

end Paper12
end NumericalSemigroup
