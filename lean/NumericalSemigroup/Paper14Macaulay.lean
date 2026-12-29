import NumericalSemigroup.MacaulayReal.StandardGradedMacaulay
import NumericalSemigroup.MacaulayReal.Instantiate

/-!
# Paper 14: condensed Macaulay and Lemma `lem:macaulay`

This module gives paper-facing wrappers around the proved standard-graded
Macaulay formalization in `MacaulayReal`.  The predicate
`IsStandardGradedHilbertFunction` presents a standard graded algebra as a
quotient of a polynomial ring by homogeneous subspaces closed under
multiplication by the variables.  No numerical Macaulay inequality is assumed.
-/

namespace NumericalSemigroup.Paper14

open GeneralQ4Infrastructure

/-- Paper 14's notation for the Hilbert function of a standard graded algebra
generated in degree one over a field. -/
abbrev StandardGradedHilbertFunction (h : ℕ → ℕ) : Prop :=
  NumericalSemigroup.Macaulay.IsStandardGradedHilbertFunction h

/-- Recalled `thm:macaulay` (Eliahou 2018, Theorem 5.10), in its condensed
lower/upper form.  The real normal form is an explicit premise, exactly as in
the paper; existence and uniqueness are provided by
`realChoose_existsUnique`. -/
theorem thm_macaulay {h : ℕ → ℕ} (hh : StandardGradedHilbertFunction h)
    {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : ((r - 1 : ℕ) : ℝ) ≤ x)
    (hhr : (h r : ℝ) = realChoose x r) :
    realChoose (x - 1) (r - 1) ≤ (h (r - 1) : ℝ) ∧
      (h (r + 1) : ℝ) ≤ realChoose (x + 1) (r + 1) := by
  have hM := NumericalSemigroup.Macaulay.condensedMacaulay_of_standardGraded hh
  exact ⟨hM.lower hr hx hhr, hM.upper hr hx hhr⟩

/-- The unique real binomial normal form used in the statement of recalled
`thm:macaulay`, specialized to a natural-valued Hilbert function. -/
theorem existsUnique_realChoose {h : ℕ → ℕ} {r : ℕ} (hr : 1 ≤ r) :
    ∃! x : ℝ, ((r - 1 : ℕ) : ℝ) ≤ x ∧ (h r : ℝ) = realChoose x r := by
  obtain ⟨x, ⟨hx, hfx⟩, hunique⟩ :=
    MacaulayReal.realChoose_existsUnique hr (by positivity : (0 : ℝ) ≤ (h r : ℝ))
  refine ⟨x, ⟨?_, hfx.symm⟩, ?_⟩
  · have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]
      norm_num
    rw [hcast]
    exact hx
  · intro y hy
    apply hunique y
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]
      norm_num
    rw [hcast] at hy
    exact ⟨hy.1, hy.2.symm⟩

/-- Equation (2.1) of Lemma `lem:macaulay`. -/
theorem lem_macaulay_2_1 {h : ℕ → ℕ} (hh : StandardGradedHilbertFunction h) :
    h 2 ≤ Nat.choose (h 1 + 1) 2 :=
  MacaulayReal.consequence_2_1
    (NumericalSemigroup.Macaulay.integerMacaulay_of_standardGraded hh)

/-- Equation (2.2) of Lemma `lem:macaulay`.  As in the paper, the implication
is stated under `h 3 > 0`; the underlying theorem also covers `h 3 = 0`. -/
theorem lem_macaulay_2_2 {h : ℕ → ℕ} (hh : StandardGradedHilbertFunction h)
    (_hh3 : 0 < h 3) :
    3 * h 3 ≤ (h 1 + 2) * h 2 :=
  MacaulayReal.consequence_2_2
    (NumericalSemigroup.Macaulay.integerMacaulay_of_standardGraded hh)

/-- Equation (2.3) of Lemma `lem:macaulay`. -/
theorem lem_macaulay_2_3 {h : ℕ → ℕ} (hh : StandardGradedHilbertFunction h)
    (_hh4 : 0 < h 4) (hh1 : 1 ≤ h 1) :
    4 * h 4 ≤ (h 1 + 1) * (h 2 + h 3) :=
  MacaulayReal.consequence_2_3
    (NumericalSemigroup.Macaulay.integerMacaulay_of_standardGraded hh) hh1

/-- **Lemma `lem:macaulay`**, with all three equations and exactly the side
conditions displayed in Paper 14. -/
theorem lem_macaulay {h : ℕ → ℕ} (hh : StandardGradedHilbertFunction h) :
    h 2 ≤ Nat.choose (h 1 + 1) 2 ∧
      (0 < h 3 → 3 * h 3 ≤ (h 1 + 2) * h 2) ∧
      (0 < h 4 → 1 ≤ h 1 → 4 * h 4 ≤ (h 1 + 1) * (h 2 + h 3)) :=
  ⟨lem_macaulay_2_1 hh, lem_macaulay_2_2 hh, lem_macaulay_2_3 hh⟩

end NumericalSemigroup.Paper14

