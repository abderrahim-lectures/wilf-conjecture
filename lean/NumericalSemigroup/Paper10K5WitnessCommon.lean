import NumericalSemigroup.Paper10Core
import NumericalSemigroup.Paper8Generated
import NumericalSemigroup.Paper10K5Arithmetic

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Common semantic interface for the six K=5 Apéry-table certificates. -/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10
namespace K5

open Section5

/-- At depth four, vanishing p2 and p3 gives Pleft={m}∪X1. -/
lemma Pleft_eq_firstLevelPrims_of_q4 {S : NS} (hq : S.q = 4)
    (hc : Paper5StrongFail.IsConcentrated S) :
    S.Pleft = firstLevelPrims S := by
  have hp2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp (hc 2 (by omega) (by omega))
  have hp3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp (hc 3 (by omega) (by omega))
  have hPleft : S.Pleft = S.Plevel 1 := by
    rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq, hp2, hp3]
    simp
  rw [hPleft, firstLevelPrims,
    ← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one S]

/-- Cancel the multiplicity from Pleft={m}∪X1. -/
lemma Xlevel_one_eq_erase_of_Pleft_eq {S : NS} {G : Finset ℕ}
    (hP : S.Pleft = G) (hfirst : S.Pleft = firstLevelPrims S) :
    S.Xlevel 1 = G.erase S.mult := by
  ext x
  by_cases hx : x = S.mult
  · subst x
    simp [Section5.mult_not_mem_Xlevel_one]
  · have hxP : x ∈ S.Pleft ↔ x ∈ S.Xlevel 1 := by
      rw [hfirst, firstLevelPrims, Finset.mem_insert]
      simp [hx]
    rw [← hxP, hP, Finset.mem_erase]
    simp [hx]

/-- A certified realization of one of the six exceptional alpha/rho data. -/
def AlphaWitness (a3 a4 rho : ℕ) (w0 : ℤ) : Prop :=
  ∃ S : NS, CleanQ4 S ∧ S.Pleft.card = 6 ∧ S.rho = rho ∧
    S.alpha 3 = a3 ∧ S.alpha 4 = a4 ∧ S.W0 = w0

end K5
end Paper10
end NumericalSemigroup
