import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.P1Case
import NumericalSemigroup.CentralQ4
import NumericalSemigroup.NSBridge

/-!
# Assembly of the all-profile depth-four theorem

Combines the three unconditional branches now available in the project:

* `GeneralQ4Reductions.concentrated_all_k` and the `p₂ = 0` / `P₃`-elimination
  reductions (m2),
* `GeneralQ4P1.p1_eq_one_branch_unconditional` (m5) for the `p₁ = 1` branch,
* `GeneralQ4Central.central_case_bound_unconditional` (m4) for the central
  `p₁ ≥ 2, p₂ ≥ 1, p₃ = 0` branch,

to obtain `GeneralQ4.GeneralQ4Statement` and its TauCeti corollary without
remaining profile hypotheses.
-/

namespace NumericalSemigroup
namespace GeneralQ4Assembly

open Section5 GeneralQ4 GeneralQ4Reductions GeneralQ4Central GeneralQ4P1

/-- Unfolding `W₀` at depth four. -/
lemma W0_eq_q4 (S : NS) (hq : S.q = 4) :
    S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) - 4 * (S.dq : ℤ) +
      (S.rho : ℤ) := by
  unfold NS.W0
  rw [hq]
  push_cast
  ring

/-- The `p₁ = 1` branch predicate of `GeneralQ4Reductions`. -/
theorem p1Eq1Branch_holds : P1Eq1Branch := by
  intro S hq hp1
  have hp1' : S.p 1 = 1 := by simpa [NS.p] using hp1
  exact p1_eq_one_branch_unconditional S hq hp1'

/-- The central `p₃ = 0` branch predicate of `GeneralQ4Reductions`. -/
theorem centralBranch_holds : CentralBranch := by
  intro S hq hp1 hp2 hp3
  have hp3z : S.p 3 = 0 := by simp [NS.p, hp3]
  have hp1' : 2 ≤ S.p 1 := by simpa [NS.p] using hp1
  have hp2' : 1 ≤ S.p 2 := by simpa [NS.p] using hp2
  have h := central_case_bound_unconditional S hq hp3z hp1' hp2'
  rw [W0_eq_q4 S hq]
  exact h

/-- **All-profile depth-four theorem** (Eliahou–Fromentin Conjecture 4.2) on
the project `NS` base, with no remaining profile hypothesis. -/
theorem generalQ4Statement_holds : GeneralQ4.GeneralQ4Statement :=
  generalQ4_of_branches p1Eq1Branch_holds centralBranch_holds

/-- The same theorem in `W₀` form. -/
theorem generalQ4_W0_NS (S : NS) (hq : S.q = 4) :
    -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) ≤ S.W0 := by
  have h : (S.Pleft.card : ℤ) * (S.L.card : ℤ) - 4 * (S.dq : ℤ) +
      (S.rho : ℤ) ≥ -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
    simpa [GeneralQ4.GeneralQ4Statement] using generalQ4Statement_holds S hq
  rw [W0_eq_q4 S hq]
  exact h

/-- **All-profile depth-four theorem on the axioms-first TauCeti base.** -/
theorem generalQ4_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 4) :
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    rw [TauCetiPath.q_toNS S hS hproper]
    exact hq
  have h := generalQ4_W0_NS T hqT
  have hP : T.Pleft.card = (TauCetiPath.Pleft S).card := by
    rw [TauCetiPath.Pleft_toNS S hS hproper]
  have hW0 : T.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  rw [hP, hW0] at h
  exact h

#print axioms p1Eq1Branch_holds
#print axioms centralBranch_holds
#print axioms generalQ4Statement_holds
#print axioms generalQ4_W0_NS
#print axioms generalQ4_tauCeti

end GeneralQ4Assembly
end NumericalSemigroup
