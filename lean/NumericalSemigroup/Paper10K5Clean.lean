import NumericalSemigroup.Paper10Boxes
import NumericalSemigroup.Paper10K5Region
import NumericalSemigroup.Paper10K5Sem_m98_14_30
import NumericalSemigroup.Paper10K5Sem_m89_15_31
import NumericalSemigroup.Paper10K5Sem_m98_15_32
import NumericalSemigroup.Paper10K5Sem_m108_15_33
import NumericalSemigroup.Paper10K5Sem_m116_15_34
import NumericalSemigroup.Paper10K5Sem_m144_15_35

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# Paper 10: K=5 clean theorem, near-misses, and Wilf assembly

`CleanRegionReduction` is exactly the K=5 output of `prop:cleanregion`.
`K5CleanBoxCheck` is exactly the finite assertion for m≤56.  They are inputs,
not axioms; all remaining steps, and all six realizations, are proved here.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10
namespace K5

open Section5
open Depth4Concentrated

/-- Convert the library Macaulay bound to the computable raise used in the table. -/
lemma raise2_bound_of_macaulay {S : NS}
    (hu : u S ≤ 15) (hw : w S ≤ Macaulay.macaulayRaise 2 (u S)) :
    w S ≤ raise2 (u S) := by
  rw [raise2_eq_macRaise2 (by omega : u S ≤ 78), macRaise2_eq_macaulayRaise]
  exact hw

/-- `thm:K5clean`, after the general clean-region reduction. -/
theorem thm_K5clean_of_reduction (hR : CleanRegionReduction)
    (S : NS) (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    S.alpha 2 = 0 ∧ S.alpha 3 = u S ∧ u S ≤ 15 ∧
      S.alpha 4 = w S ∧ w S ≤ Macaulay.macaulayRaise 2 (u S) ∧
      S.W0 = 90 + 2 * (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) := by
  obtain ⟨hinv, hu, hw⟩ := hR S hclean hn
  exact ⟨hinv.2.2.2.1, hinv.2.2.2.2.1, hu,
    hinv.2.2.2.2.2, hw, W0_eq_clean S hinv⟩

/-- `cor:K5near`, classification part, after the clean-region reduction. -/
theorem cor_K5near_of_reduction (hR : CleanRegionReduction)
    (S : NS) (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    S.W0 < 0 ↔ NearPair (u S) (w S) ∧
      (S.rho : ℤ) < 4 * (w S : ℤ) - 90 - 2 * (u S : ℤ) := by
  obtain ⟨hinv, hu, hw⟩ := hR S hclean hn
  exact W0_lt_zero_iff S hinv hu (raise2_bound_of_macaulay hu hw)

/-- The coordinator's valid-data box implies the semantic small-m input. -/
theorem smallCleanCheck_of_box (hbox : K5CleanBoxCheck) : SmallCleanCheck := by
  intro S hclean hinv hm
  have hconc : ConcentratedQ4 S := hclean.1
  have hvalid : ValidConcentrated S.mult S.rho (Delta S) :=
    concentratedQ4_validData S hconc.1 hconc.2
  let T : NS := cleanNSOfData S.mult S.rho (Delta S) hvalid
  have hcard : (Delta S).card = 5 := by
    have hc := Pleft_card_eq_one_add_Delta S hconc.2
    rw [hinv.2.1] at hc
    omega
  have hdata : DataClean S.mult S.rho (Delta S) :=
    (cleanQ4_iff_dataClean hconc).1 hclean
  have hW0T : 0 ≤ T.W0 := hbox S.mult S.rho (Delta S) hvalid hcard hdata hm
  have hEq : S = T := by
    simpa [T, cleanNSOfData] using
      (concentratedQ4_eq_cleanNS S hconc.1 hconc.2)
  have hW0 : 0 ≤ S.W0 := by rw [hEq]; exact hW0T
  have hW := W_eq_expanded S hinv
  rw [W0_eq_clean S hinv] at hW0
  have hprod : (0 : ℤ) ≤ (S.p 4 : ℤ) * (15 + (u S : ℤ)) := by positivity
  linarith

/-- `cor:K5cleanWilf`, with only the clean-region and finite-box inputs exposed. -/
theorem cor_K5cleanWilf_of_inputs (hR : CleanRegionReduction)
    (hbox : K5CleanBoxCheck) (S : NS) (hclean : CleanQ4 S)
    (hn : S.Pleft.card = 6) :
    (57 ≤ S.mult → 0 < S.W) ∧ 0 ≤ S.W := by
  obtain ⟨hinv, hu, hw⟩ := hR S hclean hn
  have hw' : w S ≤ raise2 (u S) := raise2_bound_of_macaulay hu hw
  exact ⟨W_pos_of_57_le S hinv hu hw',
    W_nonneg_of_smallCheck S hclean hinv hu hw' (smallCleanCheck_of_box hbox)⟩

/-- Realization of a specified exceptional pair by an actual clean semigroup. -/
def RealizesNearPair (a b rho : ℕ) : Prop :=
  ∃ S : NS, CleanQ4 S ∧ S.Pleft.card = 6 ∧
    u S = a ∧ w S = b ∧ S.rho = rho ∧ S.W0 < 0

/-- Upgrade an alpha-table certificate using the clean-region identities. -/
theorem realizesNearPair_of_alphaWitness (hR : CleanRegionReduction)
    {a b rho : ℕ} {w0 : ℤ} (hw0 : w0 < 0)
    (h : AlphaWitness a b rho w0) : RealizesNearPair a b rho := by
  rcases h with ⟨S, hclean, hn, hrho, ha3, ha4, hW0⟩
  obtain ⟨hinv, hu, hw⟩ := hR S hclean hn
  rcases hinv with ⟨hq, hn', ha1, ha2, hau, haw⟩
  refine ⟨S, hclean, hn, ?_, ?_, hrho, ?_⟩
  · exact hau.symm.trans ha3
  · exact haw.symm.trans ha4
  · rwa [hW0]

/-- All six near-miss cases are realized by kernel-certified semigroups. -/
theorem cor_K5near_all_realized (hR : CleanRegionReduction) :
    RealizesNearPair 14 30 0 ∧ RealizesNearPair 15 31 0 ∧
      RealizesNearPair 15 32 6 ∧ RealizesNearPair 15 33 8 ∧
      RealizesNearPair 15 34 12 ∧ RealizesNearPair 15 35 2 := by
  exact ⟨
    realizesNearPair_of_alphaWitness hR (by norm_num) M98_14_30.realized,
    realizesNearPair_of_alphaWitness hR (by norm_num) M89_15_31.realized,
    realizesNearPair_of_alphaWitness hR (by norm_num) M98_15_32.realized,
    realizesNearPair_of_alphaWitness hR (by norm_num) M108_15_33.realized,
    realizesNearPair_of_alphaWitness hR (by norm_num) M116_15_34.realized,
    realizesNearPair_of_alphaWitness hR (by norm_num) M144_15_35.realized⟩

/-- The six semantic certificates, without any clean-region input. -/
theorem six_alphaWitnesses :
    AlphaWitness 14 30 0 (-2) ∧ AlphaWitness 15 31 0 (-4) ∧
      AlphaWitness 15 32 6 (-2) ∧ AlphaWitness 15 33 8 (-4) ∧
      AlphaWitness 15 34 12 (-4) ∧ AlphaWitness 15 35 2 (-18) :=
  ⟨M98_14_30.realized, M89_15_31.realized, M98_15_32.realized,
    M108_15_33.realized, M116_15_34.realized, M144_15_35.realized⟩

/-- **Theorem `thm:K5clean`**, with the clean-region argument discharged. -/
theorem thm_K5clean (S : NS) (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    S.alpha 2 = 0 ∧ S.alpha 3 = u S ∧ u S ≤ 15 ∧
      S.alpha 4 = w S ∧ w S ≤ Macaulay.macaulayRaise 2 (u S) ∧
      S.W0 = 90 + 2 * (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) :=
  thm_K5clean_of_reduction cleanRegionReduction S hclean hn

/-- **Corollary `cor:K5near`**, classification and realization. -/
theorem cor_K5near (S : NS) (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    (S.W0 < 0 ↔ NearPair (u S) (w S) ∧
      (S.rho : ℤ) < 4 * (w S : ℤ) - 90 - 2 * (u S : ℤ)) ∧
      RealizesNearPair 14 30 0 ∧ RealizesNearPair 15 31 0 ∧
      RealizesNearPair 15 32 6 ∧ RealizesNearPair 15 33 8 ∧
      RealizesNearPair 15 34 12 ∧ RealizesNearPair 15 35 2 := by
  refine ⟨cor_K5near_of_reduction cleanRegionReduction S hclean hn, ?_⟩
  exact cor_K5near_all_realized cleanRegionReduction

/-- Strict Wilf inequality for every clean K=5 semigroup with m≥57. -/
theorem cor_K5cleanWilf_large (S : NS) (hclean : CleanQ4 S)
    (hn : S.Pleft.card = 6) (hm : 57 ≤ S.mult) : 0 < S.W := by
  obtain ⟨hinv, hu, hw⟩ := cleanRegionReduction S hclean hn
  exact W_pos_of_57_le S hinv hu (raise2_bound_of_macaulay hu hw) hm

/-- **Corollary `cor:K5cleanWilf`**, conditional only on the explicit finite box. -/
theorem cor_K5cleanWilf (hbox : K5CleanBoxCheck)
    (S : NS) (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    (57 ≤ S.mult → 0 < S.W) ∧ 0 ≤ S.W :=
  cor_K5cleanWilf_of_inputs cleanRegionReduction hbox S hclean hn

/-- The same corollary packaged under the coordinator's combined box predicate. -/
theorem cor_K5cleanWilf_of_allBoxes (hboxes : AllBoxesCheck)
    (S : NS) (hclean : CleanQ4 S) (hn : S.Pleft.card = 6) :
    (57 ≤ S.mult → 0 < S.W) ∧ 0 ≤ S.W :=
  cor_K5cleanWilf hboxes.2.2.2 S hclean hn

end K5
end Paper10
end NumericalSemigroup
