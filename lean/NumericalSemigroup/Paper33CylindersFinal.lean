import NumericalSemigroup.Paper33Cylinders
import NumericalSemigroup.Paper33TwoD

/-!
# Paper 33 — `StrongL2Input` discharged and `thm:evencylinders` unconditional

The wave-2 cylinder module `Paper33Cylinders` exposed the middle-layer bound
`thm:strongL2` as the explicit bridge `StrongL2Input` (because the wave-1
`twod` module was not yet integrated at the time).  Here `StrongL2Input` is
proved from the wave-1 unconditional theorem `Paper33TwoD.thm_strongL2`
(after identifying the two definitions of 2D downsets and of the 2D loopy
matching number).  Consequently `thm:evencylinders` is unconditional.
-/

namespace NumericalSemigroup.Paper33

open scoped BigOperators
open FiniteClaims2 Cyl

noncomputable section

/-- The two definitions of a 2D downset agree. -/
lemma isDivset2_iff_isDown2 (Y : Finset FCP2) : IsDivset2 Y ↔ IsDown2 Y := Iff.rfl

/-- Convert a `FiniteClaims2.LoopyMatching2` to a `TwoDBase.LoopyMatch`. -/
def loopyMatching2ToLoopyMatch {Y : Finset FCP2} (M : LoopyMatching2 Y) : LoopyMatch Y where
  S := M.S
  partner := M.partner
  hS := M.hS
  hpartner := M.hpartner
  hinvol := M.hinvol
  hsum := by
    intro u hu
    have h := M.hsum u hu
    change (u + M.partner u : Cyl.P2) ∈ (Y : Finset Cyl.P2)
    rw [Prod.mk_add_mk]
    exact h

/-- Convert a `TwoDBase.LoopyMatch` to a `FiniteClaims2.LoopyMatching2`. -/
def loopyMatchToLoopyMatching2 {Y : Finset FCP2} (M : LoopyMatch Y) : LoopyMatching2 Y where
  S := M.S
  partner := M.partner
  hS := M.hS
  hpartner := M.hpartner
  hinvol := M.hinvol
  hsum := by
    intro u hu
    have h := M.hsum u hu
    change ((u.1 + (M.partner u).1, u.2 + (M.partner u).2) : FCP2) ∈ (Y : Finset FCP2)
    exact h

/-- The two definitions of the 2D loopy matching number agree. -/
lemma gamma2_eq_gamma (Y : Finset FCP2) : gamma2 Y = γ Y := by
  classical
  apply le_antisymm
  · obtain ⟨M, hM⟩ := Cyl.exists_gamma2_matching Y
    let M' : LoopyMatch Y := loopyMatching2ToLoopyMatch M
    have hle := le_γ M'
    have hcard : M'.S.card = gamma2 Y := hM
    rw [hcard] at hle
    exact hle
  · obtain ⟨M, hM⟩ := exists_γ_matching Y
    let M' : LoopyMatching2 Y := loopyMatchToLoopyMatching2 M
    have hle := Cyl.le_gamma2 M'
    have hcard : M'.S.card = γ Y := hM
    rw [hcard] at hle
    exact hle

/-- The bridge `StrongL2Input` of `Paper33Cylinders` is proved from the
unconditional wave-1 theorem `Paper33TwoD.thm_strongL2`. -/
theorem strongL2Input_proved : StrongL2Input := by
  intro Y hY
  have hY2 : IsDown2 Y := (isDivset2_iff_isDown2 Y).mp hY
  have h := thm_strongL2 Y hY2 (isDown2_nonempty hY2)
  rw [gamma2_eq_gamma Y]
  exact h

/-- Paper 33 v4, Theorem `thm:evencylinders`, unconditional: the
middle-layer bridge is discharged by `strongL2Input_proved`. -/
theorem thm_evencylinders_unconditional
    (Y : Finset FCP2) (hY : IsDivset2 Y) (h : ℕ) (hh : 1 ≤ h)
    (hn1 : n1 (cyl Y (2 * h)) = 3) :
    faRITHolds (cyl Y (2 * h)) ∧
    (Y.card % 2 = 0 →
      (4 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin (cyl Y (2 * h))) ∧
    (Y.card % 2 = 1 →
      (2 : ℤ) * (2 * (h : ℤ) + 1) ≤ margin (cyl Y (2 * h))) :=
  thm_evencylinders strongL2Input_proved Y hY h hh hn1

#print axioms NumericalSemigroup.Paper33.gamma2_eq_gamma
#print axioms NumericalSemigroup.Paper33.strongL2Input_proved
#print axioms NumericalSemigroup.Paper33.thm_evencylinders_unconditional

end

end NumericalSemigroup.Paper33
