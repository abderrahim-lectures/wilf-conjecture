import NumericalSemigroup.Paper12SupportWitnesses
import NumericalSemigroup.Paper28Witnesses

/-! # Existing Paper 28 witnesses reused for Paper 12 -/

open NumericalSemigroup
open NumericalSemigroup.Paper12

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup.Paper12.Support.Witnesses

namespace q9_p30

open Paper28.Saturation

def G₁ : Finset ℕ := {61, 86, 87}
def G₂ : Finset ℕ := ∅

lemma Pleft : S61.Pleft = G₁ ∪ G₂ := by
  have hP := Pleft_eq_filter S61 w61 aperyTable61 61 mult61 wL (fun r => rfl)
  rw [hP, conductor61]
  decide

lemma level_one : ∀ x ∈ G₁, S61.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl | rfl
  all_goals
    unfold NS.inLevel
    rw [mult61, rho61]
    decide

lemma level_two : ∀ x ∈ G₂, S61.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx

lemma profile_and_n :
    Support.Profile S61 9 3 0 ∧ S61.Pleft.card = 3 := by
  have h := Support.profile_of_Pleft_levels_one_two_card q61 Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

/-- The existing Paper 28 saturation witness is the `q=9`, `(3,0^6)`
minimum witness of Paper 12. -/
theorem witness : Support.Witness 9 3 3 0 (-9) :=
  ⟨S61, profile_and_n.1, profile_and_n.2, W0_61⟩

end q9_p30

namespace q4_p40

open NumericalSemigroup.Sumsets

def G₁ : Finset ℕ := {32, 49, 52, 53}
def G₂ : Finset ℕ := ∅

lemma Pleft : S2.Pleft = G₁ ∪ G₂ := by
  have hP := Paper28.Saturation.Pleft_eq_filter S2
    (fun r => wS2.getD r 0) ht2 32 S2_mult wS2 (fun r => rfl)
  rw [hP, S2_conductor]
  decide

lemma level_one : ∀ x ∈ G₁, S2.inLevel 1 x := by
  intro x hx
  simp [G₁] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals
    unfold NS.inLevel
    rw [S2_mult, S2_rho]
    decide

lemma level_two : ∀ x ∈ G₂, S2.inLevel 2 x := by
  intro x hx
  simp [G₂] at hx

lemma profile_and_n :
    Support.Profile S2 4 4 0 ∧ S2.Pleft.card = 4 := by
  have h := Support.profile_of_Pleft_levels_one_two_card S2_q Pleft
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma W0 : S2.W0 = -4 := by
  unfold NS.W0
  rw [profile_and_n.2, S2_Lcard, S2_q, S2_dq, S2_rho]
  norm_num

/-- The existing Paper 28 sumset witness is also the concentrated `q=4`,
`n=4` minimum witness of Paper 12. -/
theorem witness : Support.Witness 4 4 4 0 (-4) :=
  ⟨S2, profile_and_n.1, profile_and_n.2, W0⟩

end q4_p40

/-- All six global-minimum witnesses in `thm:supportmin810`. -/
theorem supportmin810_witnesses :
    Support.Witness 8 3 3 0 (-6) ∧
    Support.Witness 8 3 2 1 1 ∧
    Support.Witness 8 3 1 2 (-3) ∧
    Support.Witness 10 3 3 0 (-10) ∧
    Support.Witness 10 3 2 1 (-1) ∧
    Support.Witness 10 3 1 2 (-6) :=
  ⟨q8_p30.witness, q8_p21.witness, q8_p12.witness,
    q10_p30.witness, q10_p21.witness, q10_p12.witness⟩

/-- All four global-minimum witnesses in `thm:supportn4q4`, in the paper's
order `(2,2)`, `(1,3)`, `(4,0)`, `(3,1)`. -/
theorem supportn4q4_witnesses :
    Support.Witness 4 4 2 2 4 ∧
    Support.Witness 4 4 1 3 0 ∧
    Support.Witness 4 4 4 0 (-4) ∧
    Support.Witness 4 4 3 1 4 :=
  ⟨q4_p22.witness, q4_p13.witness, q4_p40.witness, q4_p31.witness⟩

/-- The three all-multiplicity witnesses at depth nine. -/
theorem supportmin89_witnesses :
    Support.Witness 9 3 3 0 (-9) ∧
    Support.Witness 9 3 2 1 0 ∧
    Support.Witness 9 3 1 2 (-1) :=
  ⟨q9_p30.witness, q9_p21.witness, q9_p12.witness⟩

end NumericalSemigroup.Paper12.Support.Witnesses

#print axioms NumericalSemigroup.Paper12.Support.Witnesses.q9_p30.witness
#print axioms NumericalSemigroup.Paper12.Support.Witnesses.q4_p40.witness
#print axioms NumericalSemigroup.Paper12.Support.Witnesses.supportmin810_witnesses
#print axioms NumericalSemigroup.Paper12.Support.Witnesses.supportn4q4_witnesses
