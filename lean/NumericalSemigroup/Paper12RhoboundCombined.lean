import NumericalSemigroup.Paper12Rhobound
import NumericalSemigroup.Paper12RhoboundII

/-!
# Paper 12: combined `lem:rhobound`

Combines part (i) (`Paper12Rhobound.lem_rhobound_i`) and part (ii)
(`Paper12RhoboundII.lem_rhobound_ii`) into the single statement of the paper.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

namespace NumericalSemigroup
namespace Paper12

/-- **Lemma `lem:rhobound`** (both parts). -/
theorem lem_rhobound (S : NS) (hq : 4 ≤ S.q)
    (hqlast : S.p (S.q - 1) = 0) :
    (S.p 1 + S.p 2 + S.p 3 < S.Pleft.card →
      gLam S (S.q - 2) 3 ≤
        ((S.Pleft.card : ℚ) - 2) / ((S.Pleft.card : ℚ) + (S.q : ℚ) - 4)) ∧
    ((hP3 : S.p 1 + S.p 2 + S.p 3 = S.Pleft.card) →
      (hp3 : 1 ≤ S.p 3) →
      gLam S (S.q - 2) 3 ≤
        rhoIIMax S.Pleft.card (S.q - 2) (by
          have hp1 : 1 ≤ S.p 1 := p_one_pos (S := S)
          omega)) := by
  refine ⟨fun hlt => lem_rhobound_i S hq hlt, ?_⟩
  intro heq hp3
  exact lem_rhobound_ii S hq hqlast heq hp3

#print axioms NumericalSemigroup.Paper12.lem_rhobound

end Paper12
end NumericalSemigroup
