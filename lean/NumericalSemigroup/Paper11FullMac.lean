import NumericalSemigroup.Paper11FullMacLayerCake
import NumericalSemigroup.Paper11FullMacBounds

/-!
# Paper 11, `thm:fullmac`: profile breakpoints and final assembly

`I_full` is the exact finite rational sum over the sorted positive values of
the Macaulay table, with zero supplied as the initial endpoint. A second list
also contains the positive normalized-band values; it gives the exact layer
cake and is then collapsed back to the eta-only list by gap invariance.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper11.FullMac

open GeneralProfileBands
open Paper6Corrected

noncomputable section

/-- The finite rectangle of admissible row-width indices. -/
def fullMacIndices (S : NS) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 S.q) ×ˢ (Finset.Icc 1 S.q)).filter
    (fun p => p.2 ≤ Paper11.rowW S.q p.1)

/-- Membership in the admissible index rectangle, in coordinates. -/
lemma mem_fullMacIndices_iff {S : NS} {p : ℕ × ℕ} :
    p ∈ fullMacIndices S ↔
      2 ≤ p.1 ∧ p.1 ≤ S.q ∧ 1 ≤ p.2 ∧ p.2 ≤ Paper11.rowW S.q p.1 := by
  simp only [fullMacIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hr2, hrq⟩, ⟨hw1, hwq⟩⟩, hwW⟩
    exact ⟨hr2, hrq, hw1, hwW⟩
  · rintro ⟨hr2, hrq, hw1, hwW⟩
    refine ⟨⟨⟨hr2, hrq⟩, ⟨hw1, ?_⟩⟩, hwW⟩
    have hrow : Paper11.rowW S.q p.1 ≤ S.q := by
      unfold Paper11.rowW Paper6Corrected.rowW
      omega
    exact hwW.trans hrow

/-- All eta values on the staircase, as a finite set. -/
def etaValues (S : NS) : Finset ℚ :=
  (fullMacIndices S).image (fun p => Paper11.eta S p.1 p.2)

/-- All normalized-band values on the same staircase. -/
def lambdaValues (S : NS) : Finset ℚ :=
  (fullMacIndices S).image (fun p => gLam S p.1 p.2)

/-- Add the mandatory endpoint one and discard the zero endpoint. -/
def positiveBreakpoints (values : Finset ℚ) : Finset ℚ :=
  (insert 1 values).filter (fun θ => 0 < θ)

/-- The finite set behind the paper's `θ₁ < ... < θ_M = 1`. -/
def etaBreakpointFinset (S : NS) : Finset ℚ :=
  positiveBreakpoints (etaValues S)

/-- The exact layer-cake set, containing eta and positive lambda values. -/
def refinedBreakpointFinset (S : NS) : Finset ℚ :=
  positiveBreakpoints (etaValues S ∪ lambdaValues S)

/-- Strictly increasing positive eta breakpoints. -/
noncomputable def etaBreakpoints (S : NS) : List ℚ :=
  (etaBreakpointFinset S).sort (· ≤ ·)

/-- Strictly increasing positive eta/lambda breakpoints. -/
noncomputable def refinedBreakpoints (S : NS) : List ℚ :=
  (refinedBreakpointFinset S).sort (· ≤ ·)

/-- The profile threshold minimum, cast to the rationals. -/
noncomputable def thresholdValue (S : NS) (θ : ℚ) : ℚ :=
  (Paper11.thresholdMin S θ : ℚ)

/-- **`I_full(S)`**, exactly the finite sum in Section 5. -/
noncomputable def I_full (S : NS) : ℚ :=
  weightedSum (etaBreakpoints S) (thresholdValue S)

/-- The same weighted minimum on the refined eta/lambda breakpoints. -/
noncomputable def refinedThresholdSum (S : NS) : ℚ :=
  weightedSum (refinedBreakpoints S) (thresholdValue S)

/-- A finset sorted in non-strict order has strictly increasing elements. -/
lemma sortedLT_sort (s : Finset ℚ) : (s.sort (· ≤ ·)).SortedLT := by
  apply List.sortedLT_iff_nodup_and_sortedLE.mpr
  refine ⟨s.sort_nodup _, ?_⟩
  exact List.sortedLE_iff_pairwise.mpr (s.pairwise_sort _)

/-- Eta breakpoints are strictly increasing. -/
lemma etaBreakpoints_sorted (S : NS) : (etaBreakpoints S).SortedLT := by
  exact sortedLT_sort (etaBreakpointFinset S)

/-- Refined breakpoints are strictly increasing. -/
lemma refinedBreakpoints_sorted (S : NS) : (refinedBreakpoints S).SortedLT := by
  exact sortedLT_sort (refinedBreakpointFinset S)

/-- Membership in a sorted breakpoint list is membership in its finset. -/
lemma mem_etaBreakpoints_iff {S : NS} {θ : ℚ} :
    θ ∈ etaBreakpoints S ↔ θ ∈ etaBreakpointFinset S := by
  simp [etaBreakpoints]

/-- Membership in the refined sorted list. -/
lemma mem_refinedBreakpoints_iff {S : NS} {θ : ℚ} :
    θ ∈ refinedBreakpoints S ↔ θ ∈ refinedBreakpointFinset S := by
  simp [refinedBreakpoints]

/-- Every eta breakpoint is positive. -/
lemma etaBreakpoints_pos {S : NS} {θ : ℚ} (hθ : θ ∈ etaBreakpoints S) : 0 < θ := by
  have h := mem_etaBreakpoints_iff.mp hθ
  exact (Finset.mem_filter.mp h).2

/-- Every refined breakpoint is positive. -/
lemma refinedBreakpoints_pos {S : NS} {θ : ℚ}
    (hθ : θ ∈ refinedBreakpoints S) : 0 < θ := by
  have h := mem_refinedBreakpoints_iff.mp hθ
  exact (Finset.mem_filter.mp h).2

/-- The mandatory right endpoint occurs in the eta list. -/
lemma one_mem_etaBreakpoints (S : NS) : 1 ∈ etaBreakpoints S := by
  apply mem_etaBreakpoints_iff.mpr
  simp [etaBreakpointFinset, positiveBreakpoints]

/-- The mandatory right endpoint occurs in the refined list. -/
lemma one_mem_refinedBreakpoints (S : NS) : 1 ∈ refinedBreakpoints S := by
  apply mem_refinedBreakpoints_iff.mpr
  simp [refinedBreakpointFinset, positiveBreakpoints]

/-! Positive eta values are included by the following membership lemmas;
the bounds `0 ≤ eta ≤ 1` are supplied by `Paper11FullMacBounds`. -/

/-- Any positive eta value on the staircase is an eta breakpoint. -/
lemma eta_mem_etaBreakpoints (S : NS) {r w : ℕ}
    (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hw1 : 1 ≤ w)
    (hwW : w ≤ Paper11.rowW S.q r) (hpos : 0 < Paper11.eta S r w) :
    Paper11.eta S r w ∈ etaBreakpoints S := by
  apply mem_etaBreakpoints_iff.mpr
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpos⟩
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨(r, w), mem_fullMacIndices_iff.mpr ⟨hr2, hrq, hw1, hwW⟩, rfl⟩

/-- Any positive eta value on the staircase is a refined breakpoint. -/
lemma eta_mem_refinedBreakpoints (S : NS) {r w : ℕ}
    (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hw1 : 1 ≤ w)
    (hwW : w ≤ Paper11.rowW S.q r) (hpos : 0 < Paper11.eta S r w) :
    Paper11.eta S r w ∈ refinedBreakpoints S := by
  apply mem_refinedBreakpoints_iff.mpr
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpos⟩
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  exact ⟨(r, w), mem_fullMacIndices_iff.mpr ⟨hr2, hrq, hw1, hwW⟩, rfl⟩

/-- Any positive normalized-band value on the staircase is refined. -/
lemma gLam_mem_refinedBreakpoints (S : NS) {r w : ℕ}
    (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hw1 : 1 ≤ w)
    (hwW : w ≤ Paper11.rowW S.q r) (hpos : 0 < gLam S r w) :
    gLam S r w ∈ refinedBreakpoints S := by
  apply mem_refinedBreakpoints_iff.mpr
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpos⟩
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨(r, w), mem_fullMacIndices_iff.mpr ⟨hr2, hrq, hw1, hwW⟩, rfl⟩

/-- Every eta breakpoint is at most one. -/
lemma etaBreakpoints_le_one (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {θ : ℚ} (hθ : θ ∈ etaBreakpoints S) : θ ≤ 1 := by
  have h := (Finset.mem_filter.mp (mem_etaBreakpoints_iff.mp hθ)).1
  rcases Finset.mem_insert.mp h with rfl | hη
  · exact le_rfl
  · obtain ⟨⟨r, w⟩, hp, heq⟩ := Finset.mem_image.mp hη
    rw [mem_fullMacIndices_iff] at hp
    dsimp at heq
    rw [← heq]
    exact eta_le_one S hq hn r w

/-- Every refined breakpoint is at most one. -/
lemma refinedBreakpoints_le_one (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {θ : ℚ} (hθ : θ ∈ refinedBreakpoints S) : θ ≤ 1 := by
  have h := (Finset.mem_filter.mp (mem_refinedBreakpoints_iff.mp hθ)).1
  rcases Finset.mem_insert.mp h with rfl | hvalues
  · exact le_rfl
  · rcases Finset.mem_union.mp hvalues with hη | hlam
    · obtain ⟨⟨r, w⟩, hp, heq⟩ := Finset.mem_image.mp hη
      rw [mem_fullMacIndices_iff] at hp
      dsimp at heq
      rw [← heq]
      exact eta_le_one S (by omega) hn r w
    · obtain ⟨⟨r, w⟩, hp, heq⟩ := Finset.mem_image.mp hlam
      rw [mem_fullMacIndices_iff] at hp
      dsimp at heq
      rw [← heq]
      exact (Paper8.isStairTable_gLam S hq hn).le_one r w hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- Every staircase lambda entry is zero or a refined breakpoint. -/
lemma gLam_eq_zero_or_mem_refinedBreakpoints (S : NS) (hn : 2 ≤ S.Pleft.card)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hw1 : 1 ≤ w)
    (hwW : w ≤ Paper11.rowW S.q r) :
    gLam S r w = 0 ∨ gLam S r w ∈ refinedBreakpoints S := by
  by_cases hz : gLam S r w = 0
  · exact Or.inl hz
  · apply Or.inr
    apply gLam_mem_refinedBreakpoints S hr2 hrq hw1 hwW
    exact lt_of_le_of_ne (gLam_nonneg S hn r w) (Ne.symm hz)

/-- Exact finite layer cake on the refined profile breakpoints. -/
theorem Fval_gLam_eq_refined_thresholds (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) :
    Fval S.q S.Pleft.card (gLam S) =
      weightedSum (refinedBreakpoints S)
        (fun θ => Fval S.q S.Pleft.card (thresh (gLam S) θ)) := by
  apply Fval_layerCake (refinedBreakpoints S) (gLam S)
    (refinedBreakpoints_sorted S) (fun _ h => refinedBreakpoints_pos h)
    (fun _ h => refinedBreakpoints_le_one S hq hn h) (one_mem_refinedBreakpoints S)
  · intro r w hr2 hrq hw1 hwW
    exact (Paper8.isStairTable_gLam S hq hn).nonneg r w hr2 hrq hw1 hwW
  · intro r w hr2 hrq hw1 hwW
    exact gLam_eq_zero_or_mem_refinedBreakpoints S hn hr2 hrq hw1 hwW

/-- The eta breakpoint finset is contained in the refined breakpoint finset. -/
lemma etaBreakpointFinset_subset (S : NS) :
    etaBreakpointFinset S ⊆ refinedBreakpointFinset S := by
  intro θ hθ
  rw [etaBreakpointFinset, positiveBreakpoints] at hθ
  rw [refinedBreakpointFinset, positiveBreakpoints]
  apply Finset.mem_filter.mpr
  refine ⟨?_, (Finset.mem_filter.mp hθ).2⟩
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hθ).1 with h1 | hη
  · subst θ
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hη)

/-- Eta breakpoints form a subcollection of refined breakpoints. -/
lemma etaBreakpoints_sub_refined (S : NS) :
    ∀ θ ∈ etaBreakpoints S, θ ∈ refinedBreakpoints S := by
  intro θ hθ
  apply mem_refinedBreakpoints_iff.mpr
  exact etaBreakpointFinset_subset S (mem_etaBreakpoints_iff.mp hθ)

/-- Every refined breakpoint is bounded by the retained endpoint one. -/
lemma refinedBreakpoints_bounded (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    ∀ θ ∈ refinedBreakpoints S, ∃ b ∈ etaBreakpoints S, θ ≤ b := by
  intro θ hθ
  exact ⟨1, one_mem_etaBreakpoints S, refinedBreakpoints_le_one S hq hn hθ⟩

/-- Inserting lambda-only breakpoints leaves the weighted profile minimum
unchanged. This is the finite refinement-invariance step of `thm:fullmac`. -/
theorem refinedThresholdSum_eq_I_full (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) : refinedThresholdSum S = I_full S := by
  apply Eq.symm
  apply weightedSum_eq_of_refineOK
  apply refineOK_of_sorted_gaps (etaBreakpoints S) (refinedBreakpoints S)
    (etaBreakpoints_sorted S) (refinedBreakpoints_sorted S)
    (fun _ h => etaBreakpoints_pos h) (fun _ h => refinedBreakpoints_pos h)
    (etaBreakpoints_sub_refined S) (refinedBreakpoints_bounded S hq hn)
  intro a θ b ha0 haθ hθb hnone
  have hgap : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬(a < Paper11.eta S r w ∧ Paper11.eta S r w < b) := by
    intro r w hr2 hrq hw1 hwW hbetween
    have hpos : 0 < Paper11.eta S r w := lt_of_le_of_lt ha0 hbetween.1
    exact hnone (Paper11.eta S r w)
      (eta_mem_etaBreakpoints S hr2 hrq hw1 hwW hpos) hbetween
  have heq := thresholdMin_eq_of_no_eta_between S haθ hθb hgap
  unfold thresholdValue
  exact_mod_cast heq

/-- The eta-only profile sum is a lower bound for `Fval(gLam S)`. -/
theorem I_full_le_Fval_gLam (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) : I_full S ≤ Fval S.q S.Pleft.card (gLam S) := by
  rw [← refinedThresholdSum_eq_I_full S hq hn, Fval_gLam_eq_refined_thresholds S hq hn]
  apply weightedSumFrom_le (refinedBreakpoints S) (refinedBreakpoints_sorted S)
  · intro θ hθ
    exact le_of_lt (refinedBreakpoints_pos hθ)
  · intro θ hθ
    exact Fval_thresh_ge_thresholdMin S hq hn (refinedBreakpoints_pos hθ)

/-- The total eta interval weight is one. -/
lemma eta_weights_eq_one (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    weightsFrom 0 (etaBreakpoints S) = 1 := by
  have h := weightsFrom_eq_one_sub (etaBreakpoints S) (etaBreakpoints_sorted S)
    (fun _ h => etaBreakpoints_pos h)
    (fun _ h => etaBreakpoints_le_one S hq hn h)
    (one_mem_etaBreakpoints S)
  linarith

/-- The profile full-Macaulay integral dominates the original band minimum. -/
theorem Bq_le_I_full (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (Paper11.Bq S.q S.Pleft.card : ℚ) ≤ I_full S := by
  have hle := weightedSumFrom_le (a := (0 : ℚ))
    (f := fun _ => (Paper11.Bq S.q S.Pleft.card : ℚ)) (g := thresholdValue S)
    (etaBreakpoints S) (etaBreakpoints_sorted S)
    (fun _ h => le_of_lt (etaBreakpoints_pos h))
    (fun θ _ => by
      unfold thresholdValue
      exact_mod_cast Bq_le_thresholdMin S θ)
  rw [weightedSumFrom_const, eta_weights_eq_one S (by omega) hn] at hle
  simpa [I_full, weightedSum, thresholdValue] using hle

/-- **Paper 11, Theorem `thm:fullmac`.** Both inequalities use the exact
rational finite sum `I_full`; no concentrated-profile hypothesis is needed. -/
theorem thm_fullmac (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) ≥
        I_full S - (S.Pleft.card : ℚ) * (Lp S : ℚ) ∧
      (Paper11.Bq S.q S.Pleft.card : ℚ) ≤ I_full S := by
  constructor
  · exact W0_sub_rho_ge_of_Fval_lower S hq hn (I_full_le_Fval_gLam S hq hn)
  · exact Bq_le_I_full S hq hn

#print axioms I_full
#print axioms refinedThresholdSum_eq_I_full
#print axioms Fval_gLam_eq_refined_thresholds
#print axioms I_full_le_Fval_gLam
#print axioms Bq_le_I_full
#print axioms thm_fullmac

end

end NumericalSemigroup.Paper11.FullMac
