import NumericalSemigroup.Paper11FullMacBounds
import NumericalSemigroup.Paper11FullMacLayerCake

/-!
# Paper 11: final assembly of `thm:fullmac`

The layer-cake file supplies the exact threshold decomposition.  This module
compares its summands using the all-row Macaulay bound and casts the result back
to the Wilf number through the general-profile band expansion.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11.FullMac

noncomputable section

/-- Pointwise comparison of summands gives comparison of weighted sums,
provided the list is sorted and all interval lengths are nonnegative. -/
lemma weightedSumFrom_mono {a : ℚ} :
    ∀ (xs : List ℚ) (f g : ℚ → ℚ), xs.SortedLT →
      (∀ x ∈ xs, a ≤ x) → (∀ x ∈ xs, f x ≤ g x) →
        weightedSumFrom a xs f ≤ weightedSumFrom a xs g := by
  intro xs
  induction xs generalizing a with
  | nil =>
      intro f g _hs _ha _hfg
      rfl
  | cons x xs ih =>
      intro f g hs ha hfg
      have hs' := List.sortedLT_cons.mp hs
      have hax : a ≤ x := ha x (by simp)
      have htail : ∀ y ∈ xs, x ≤ y := by
        intro y hy
        exact le_of_lt (hs'.1 y hy)
      have hrec := ih (a := x) f g hs'.2 htail (fun y hy => hfg y (by simp [hy]))
      -- The first weight `x-a` is nonnegative; recurse at its right endpoint.
      simp only [weightedSumFrom]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfg x (by simp)) (sub_nonneg.mpr hax)) hrec

/-- Zero-initialized weighted sums are monotone in their summand. -/
lemma weightedSum_mono {xs : List ℚ} {f g : ℚ → ℚ}
    (hs : xs.SortedLT) (hpos : ∀ x ∈ xs, 0 < x)
    (hfg : ∀ x ∈ xs, f x ≤ g x) : weightedSum xs f ≤ weightedSum xs g := by
  -- Positivity supplies the initial nonnegativity condition for every weight.
  exact weightedSumFrom_mono xs f g hs (fun x hx => le_of_lt (hpos x hx)) hfg

/-- On any admissible breakpoint list containing every positive `gLam` value,
the weighted profile minima are a lower bound for `Fval(gLam S)`. -/
theorem weighted_thresholdMin_le_Fval (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (xs : List ℚ)
    (hs : xs.SortedLT) (hpos : ∀ x ∈ xs, 0 < x)
    (hle : ∀ x ∈ xs, x ≤ 1) (hone : 1 ∈ xs)
    (hmem : ∀ r w, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        gLam S r w = 0 ∨ gLam S r w ∈ xs) :
    weightedSum xs (fun θ => (Paper11.thresholdMin S θ : ℚ)) ≤
      Fval S.q S.Pleft.card (gLam S) := by
  -- Compare the profile minimum with the exact Boolean threshold value.
  have hpoint : ∀ θ ∈ xs, (Paper11.thresholdMin S θ : ℚ) ≤
      Fval S.q S.Pleft.card (thresh (gLam S) θ) := by
    intro θ hθ
    exact Fval_thresh_ge_thresholdMin S hq hn (hpos θ hθ)
  have hmono := weightedSum_mono hs hpos hpoint
  -- Replace the threshold weighted sum by `Fval` using exact layer cake.
  have hstair : IsStairTable S.q (gLam S) := Paper8.isStairTable_gLam S hq hn
  have hnonneg : ∀ r w, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r → 0 ≤ gLam S r w := by
    intro r w hr2 hrq hw1 hwW
    exact hstair.nonneg r w hr2 hrq hw1 hwW
  have hcake := Fval_layerCake (q := S.q) (n := S.Pleft.card) xs (gLam S) hs hpos hle hone hnonneg hmem
  rw [hcake]
  exact hmono

/-- The weighted profile minimum over any admissible breakpoint list is at
least `Bq`; the interval weights are nonnegative and have total mass one. -/
theorem Bq_cast_le_weighted_thresholdMin (S : NS) (xs : List ℚ)
    (hs : xs.SortedLT) (hpos : ∀ x ∈ xs, 0 < x)
    (hle : ∀ x ∈ xs, x ≤ 1) (hone : 1 ∈ xs) :
    (Paper11.Bq S.q S.Pleft.card : ℚ) ≤
      weightedSum xs (fun θ => (Paper11.thresholdMin S θ : ℚ)) := by
  -- Compare with the constant summand `Bq` at every breakpoint.
  have hpoint : ∀ θ ∈ xs,
      (Paper11.Bq S.q S.Pleft.card : ℚ) ≤ (Paper11.thresholdMin S θ : ℚ) := by
    intro θ _hθ
    exact_mod_cast Bq_le_thresholdMin S θ
  have hmono := weightedSum_mono hs hpos hpoint
  -- The constant weighted sum is `Bq` times the total interval length.
  have hweights := weightsFrom_eq_one_sub xs hs hpos hle hone
  have hconst : weightedSum xs
      (fun _ => (Paper11.Bq S.q S.Pleft.card : ℚ)) =
        (Paper11.Bq S.q S.Pleft.card : ℚ) := by
    unfold weightedSum
    rw [weightedSumFrom_const, hweights]
    ring
  rwa [hconst] at hmono

/-- **`thm:fullmac` on an exact breakpoint list.**  Both inequalities of the
paper hold for the weighted sum defined by that list. -/
theorem thm_fullMac_on_breakpoints (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (xs : List ℚ)
    (hs : xs.SortedLT) (hpos : ∀ x ∈ xs, 0 < x)
    (hle : ∀ x ∈ xs, x ≤ 1) (hone : 1 ∈ xs)
    (hmem : ∀ r w, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        gLam S r w = 0 ∨ gLam S r w ∈ xs) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) ≥
        weightedSum xs (fun θ => (Paper11.thresholdMin S θ : ℚ)) -
          (S.Pleft.card : ℚ) * (Lp S : ℚ) ∧
      (Paper11.Bq S.q S.Pleft.card : ℚ) ≤
        weightedSum xs (fun θ => (Paper11.thresholdMin S θ : ℚ)) := by
  -- The first clause is the Paper 8 cast of the threshold lower bound.
  refine ⟨W0_sub_rho_ge_of_Fval_lower S hq hn
    (weighted_thresholdMin_le_Fval S hq hn xs hs hpos hle hone hmem), ?_⟩
  -- The second clause is the constant-minimum comparison.
  exact Bq_cast_le_weighted_thresholdMin S xs hs hpos hle hone


/-- **`thm:fullmac` with its profile integral identified by a breakpoint sum.**
This wrapper is directly applicable with `I = I_full S` and the refinement
invariance theorem for the eta breakpoints. -/
theorem thm_fullMac_of_breakpoints_eq (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (xs : List ℚ) (I : ℚ)
    (hI : I = weightedSum xs (fun θ => (Paper11.thresholdMin S θ : ℚ)))
    (hs : xs.SortedLT) (hpos : ∀ x ∈ xs, 0 < x)
    (hle : ∀ x ∈ xs, x ≤ 1) (hone : 1 ∈ xs)
    (hmem : ∀ r w, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        gLam S r w = 0 ∨ gLam S r w ∈ xs) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) ≥
        I - (S.Pleft.card : ℚ) * (Lp S : ℚ) ∧
      (Paper11.Bq S.q S.Pleft.card : ℚ) ≤ I := by
  -- Rewrite `I` to the compiled breakpoint formulation.
  subst I
  exact thm_fullMac_on_breakpoints S hq hn xs hs hpos hle hone hmem

end
end NumericalSemigroup.Paper11.FullMac

#print axioms NumericalSemigroup.Paper11.FullMac.weightedSumFrom_mono
#print axioms NumericalSemigroup.Paper11.FullMac.weightedSum_mono
#print axioms NumericalSemigroup.Paper11.FullMac.weighted_thresholdMin_le_Fval
#print axioms NumericalSemigroup.Paper11.FullMac.Bq_cast_le_weighted_thresholdMin
#print axioms NumericalSemigroup.Paper11.FullMac.thm_fullMac_on_breakpoints
#print axioms NumericalSemigroup.Paper11.FullMac.thm_fullMac_of_breakpoints_eq
