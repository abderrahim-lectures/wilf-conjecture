import NumericalSemigroup.Paper14Core
import NumericalSemigroup.Paper14Macaulay
import NumericalSemigroup.Paper14Hilbert
import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.CentralQ4
import NumericalSemigroup.P1Case
import NumericalSemigroup.MacaulayReal.GeneralQuotientInstantiation

/-!
# Paper 14 (`wilf-general-q4`, v2): the paper's proof route

This module records the exact route of the proof of Paper 14 through the
formalized Hilbert-function lemma (`lem:hilbert`) and condensed Macaulay
(`thm:macaulay`):

* `condensedMacaulay_of_standardGraded_paper`: condenses the recalled
  `thm:macaulay` into the `CondensedMacaulay` interface for any standard
  graded Hilbert function.
* `central_case_bound_of_hilbert_macaulay`: the central case `p₁ ≥ 2`,
  `p₂ ≥ 1`, `p₃ = 0` from `lem:hilbert` and `thm:macaulay` (via
  `GeneralQ4Central.central_case_W0_bound`).
* `p1_eq_one_branch_of_hilbert_macaulay`: the `p₁ = 1` branch from
  `lem:hilbert` and `thm:macaulay` (via `GeneralQ4P1.p1_eq_one_branch`).
* `thm_q4all_paper_route`: the all-profile depth-four theorem assembled
  through `GeneralQ4Reductions.generalQ4_of_branches` with the two branches
  supplied by the paper's Hilbert/Macaulay route (the concentrated, `p₂ = 0`
  and `P₃`-elimination reductions are the existing reductions).

All declarations are unconditional and use only standard axioms.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper14

open GeneralQ4 Section5

/-- Condensed Macaulay for a standard graded Hilbert function, derived from
the recalled `thm:macaulay` (`Paper14.thm_macaulay`). -/
lemma condensedMacaulay_of_standardGraded_paper {h : ℕ → ℕ}
    (hh : StandardGradedHilbertFunction h) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun r => (h r : ℝ)) :=
  ⟨fun {_r} hr {_x} hx hxr => (thm_macaulay hh hr hx hxr).1,
   fun {_r} hr {_x} hx hxr => (thm_macaulay hh hr hx hxr).2⟩

/-- Transport of `CondensedMacaulay` along an equality of integer-valued
sequences. -/
lemma condensedMacaulay_congr {f g : ℕ → ℝ} (hfun : f = g)
    (hM : GeneralQ4Infrastructure.CondensedMacaulay g) :
    GeneralQ4Infrastructure.CondensedMacaulay f := by
  rwa [hfun]

/-- Binomial normal forms for a nonnegative integer-valued sequence (Lemma
5.6 of Eliahou 2018 as formalized in `MacaulayReal`). -/
lemma binomialNormalForms_of_nat (h : ℕ → ℕ) :
    GeneralQ4Infrastructure.BinomialNormalForms (fun r => (h r : ℝ)) :=
  MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity)

/-- **Central case via the paper's route**: for `q = 4`, `p₃ = 0`,
`p₁ ≥ 2`, `p₂ ≥ 1`, the bound `W₀(S) + C(|P ∩ L|, 3) ≥ 0` follows from
`lem:hilbert` and recalled `thm:macaulay` only. -/
theorem central_case_W0_bound_of_hilbert_macaulay (S : NS) (hq : S.q = 4)
    (hp3 : S.p 3 = 0) (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2) :
    (0 : ℤ) ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
  -- Extract the three standard graded Hilbert functions from `lem:hilbert`.
  obtain ⟨⟨-, -, hstd1⟩, ⟨-, -, hstd2⟩, ⟨-, -, hstd3⟩⟩ :=
    lem_hilbert_graded (K := ℚ) (S := S) hq
  -- Convert them to the condensed Macaulay interface.
  have hM1 : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1Card S S.Pleft r : ℝ)) := by
    have hfun : (fun r => (H1Card S S.Pleft r : ℝ)) =
        (fun r => (H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
          (zCount S S.Pleft) r : ℝ)) := by
      funext r
      rw [H1Card_eq_H1Seq hq r]
    exact condensedMacaulay_congr (f := fun r => (H1Card S S.Pleft r : ℝ))
      (g := fun r => (H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) r : ℝ)) hfun
      (condensedMacaulay_of_standardGraded_paper hstd1)
  have hM2 : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card S S.Pleft r : ℝ)) := by
    have hfun : (fun r => (H1'Card S S.Pleft r : ℝ)) =
        (fun r => (H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) r : ℝ)) := by
      funext r
      rw [H1'Card_eq_H1'Seq hq r]
    exact condensedMacaulay_congr (f := fun r => (H1'Card S S.Pleft r : ℝ))
      (g := fun r => (H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) r : ℝ)) hfun
      (condensedMacaulay_of_standardGraded_paper hstd2)
  have hM3 : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H2Card S S.Pleft r : ℝ)) := by
    have hfun : (fun r => (H2Card S S.Pleft r : ℝ)) =
        (fun r => (H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
          (b4Count S S.Pleft) r : ℝ)) := by
      funext r
      rw [H2Card_eq_H2Seq hq r]
    exact condensedMacaulay_congr (f := fun r => (H2Card S S.Pleft r : ℝ))
      (g := fun r => (H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) r : ℝ)) hfun
      (condensedMacaulay_of_standardGraded_paper hstd3)
  exact GeneralQ4Central.central_case_W0_bound S hq hp3 hp1 hp2
    hM1 (binomialNormalForms_of_nat _)
    hM2 (binomialNormalForms_of_nat _)
    hM3 (binomialNormalForms_of_nat _)

/-- **`p₁ = 1` branch via the paper's route**: from `lem:hilbert` and recalled
`thm:macaulay` only. -/
theorem p1_eq_one_branch_of_hilbert_macaulay (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) :
    S.W0 ≥ -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
  obtain ⟨⟨-, -, -⟩, ⟨-, -, hstd2⟩, ⟨-, -, -⟩⟩ :=
    lem_hilbert_graded (K := ℚ) (S := S) hq
  have hM : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card S S.Pleft r : ℝ)) := by
    have hfun : (fun r => (H1'Card S S.Pleft r : ℝ)) =
        (fun r => (H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) r : ℝ)) := by
      funext r
      rw [H1'Card_eq_H1'Seq hq r]
    exact condensedMacaulay_congr (f := fun r => (H1'Card S S.Pleft r : ℝ))
      (g := fun r => (H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) r : ℝ)) hfun
      (condensedMacaulay_of_standardGraded_paper hstd2)
  exact GeneralQ4P1.p1_eq_one_branch S hq hp1 hM (binomialNormalForms_of_nat _)

/-- **All-profile depth-four theorem through the paper's route**: the five-case
assembly `GeneralQ4Reductions.generalQ4_of_branches`, with the `p₁ = 1` and
central branches proved from `lem:hilbert` + `thm:macaulay`. -/
theorem thm_q4all_paper_route (S : NS) (hq : S.q = 4) :
    -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) ≤ S.W0 := by
  have hP1 : GeneralQ4Reductions.P1Eq1Branch := by
    intro T hT hp1card
    have hp1 : T.p 1 = 1 := by simpa [NS.p] using hp1card
    exact p1_eq_one_branch_of_hilbert_macaulay T hT hp1
  have hCentral : GeneralQ4Reductions.CentralBranch := by
    intro T hT hp1card hp2card hp3empty
    have hp1 : 2 ≤ T.p 1 := by simpa [NS.p] using hp1card
    have hp2 : 1 ≤ T.p 2 := by simpa [NS.p] using hp2card
    have hp3 : T.p 3 = 0 := by
      unfold NS.p
      rw [hp3empty]
      rfl
    have h := central_case_W0_bound_of_hilbert_macaulay T hT hp3 hp1 hp2
    linarith [h]
  have hstmt : GeneralQ4.GeneralQ4Statement :=
    GeneralQ4Reductions.generalQ4_of_branches hP1 hCentral
  have h := hstmt S hq
  -- Convert the literal statement to `W₀` form.
  have hW : S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ) := rfl
  rw [hW, hq]
  norm_num at h ⊢
  linarith

end Paper14
end NumericalSemigroup
