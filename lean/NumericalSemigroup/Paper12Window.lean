import NumericalSemigroup.Paper12Core

/-!
# Paper 12: the multiset level window (`lem:window`)

This module gives the exact Paper-12 form of the level window used by the
type-window relaxations at depths 11 and 12, reusing the refined multiset
window `Paper11.window_multiset_refined`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- **Lemma `lem:window`**: if `x ∈ X_j` is represented by a multiset `m`
of `r ≥ 2` left primitives different from `m`, and `τ` is its level
multiset, then its level `j` lies in
`[max(r, S_τ + min(0,c_1), 2), min(q, S_τ + r - 1)]`. -/
theorem lem_window (S : NS) (hq : 4 ≤ S.q) {j x r : ℕ} {τ : Multiset ℕ}
    (hr : 2 ≤ r) (hjq : j ≤ S.q) (hx : x ∈ S.Xlevel j)
    (hrep : ∃ m : Multiset ℕ, m.card = r ∧ m.sum = x ∧
      τ = m.map (fun p => Paper28Section2.levelOf S p) ∧
      ∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult) :
    max (max (r : ℤ)
        (Paper11.typeLevelSum τ + min 0 (Paper11.typeC1 τ r))) 2 ≤ (j : ℤ) ∧
      (j : ℤ) ≤ min (S.q : ℤ)
        (Paper11.typeLevelSum τ + (r : ℤ) - 1) := by
  -- Extract a representing multiset and identify `τ` with its level map.
  obtain ⟨m, hmcard, hmsum, rfl, hm⟩ := hrep
  -- Apply the existing refined multiset window.
  have hcard2 : 2 ≤ m.card := by omega
  have hw := Paper11.window_multiset_refined (S := S) hjq hx hm hcard2 hmsum
  -- Rewrite the multiset invariants into the level-multiset invariants.
  simpa [Paper11.typeLevelSum, Paper11.typeC1, Paper11.levelSum,
    Paper11.levelOneCount_eq_count_map, Multiset.map_map, Function.comp_def,
    hmcard] using hw

end

end Paper12
end NumericalSemigroup
