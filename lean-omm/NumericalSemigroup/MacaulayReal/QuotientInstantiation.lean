import NumericalSemigroup.MacaulayReal.StandardGradedMacaulay
import NumericalSemigroup.Q4Bands
import NumericalSemigroup.MacaulayReal.Instantiate

/-!
# Integer Macaulay and condensed Macaulay for concrete quotient Hilbert functions

We instantiate `integerMacaulay_of_gradedQuotient` using the value-evaluation
quotients of `ValueBand.lean`:

* generic statement for any `Good : ℕ → Finset ℕ` coming from a value
  evaluation with `hsurj` and `hclosed`;
* the three concentrated depth-four quotients `R/J_Ap`, `R/J_0`, `R/I` from
  `Q4Bands.lean`, whose Hilbert functions are `lemmaTwoH`, `lemmaOneH`,
  `lemmaThreeH`.
-/

namespace NumericalSemigroup.Macaulay

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.HilbertBand
open NumericalSemigroup.ValueBand

/-- Integer Macaulay for the cardinality sequence of a value-evaluation family
of good values. -/
theorem integerMacaulay_of_good_values {s : ℕ} (gen : Fin s → ℕ)
    (Good : ℕ → Finset ℕ)
    (hsurj : ∀ d ν, ν ∈ Good d → ∃ a : MonD s d, monValue gen a = ν)
    (hclosed : ∀ d (a : MonD s d) (i : Fin s),
      monValue gen a + gen i ∈ Good (d + 1) → monValue gen a ∈ Good d)
    (h0 : 1 ≤ (Good 0).card) :
    MacaulayReal.IntegerMacaulay (fun d => (Good d).card) := by
  classical
  let I : ∀ d, Submodule ℚ (HilbertBand.V ℚ s d) := fun d =>
    LinearMap.ker (evalGood (K := ℚ) gen Good d)
  have hI : ∀ d (i : Fin s) (f : HilbertBand.V ℚ s d),
      f ∈ I d → HilbertBand.mulVar ℚ s d i f ∈ I (d + 1) := by
    intro d i f hf
    exact evalGood_ker_mulVar gen Good hclosed d i hf
  have h0q : 1 ≤ Module.finrank ℚ (HilbertBand.V ℚ s 0 ⧸ I 0) := by
    rw [finrank_quotient_evalGood gen Good hsurj 0]
    exact h0
  have hM := integerMacaulay_of_gradedQuotient (K := ℚ) I hI h0q
  -- rewrite the Hilbert function to the cardinality form
  refine ⟨h0, ?_⟩
  intro i hi
  have hMi := hM.macaulay i hi
  rwa [finrank_quotient_evalGood gen Good hsurj i,
    finrank_quotient_evalGood gen Good hsurj (i + 1)] at hMi

/-- Condensed Macaulay for a value-evaluation family. -/
theorem condensedMacaulay_of_good_values {s : ℕ} (gen : Fin s → ℕ)
    (Good : ℕ → Finset ℕ)
    (hsurj : ∀ d ν, ν ∈ Good d → ∃ a : MonD s d, monValue gen a = ν)
    (hclosed : ∀ d (a : MonD s d) (i : Fin s),
      monValue gen a + gen i ∈ Good (d + 1) → monValue gen a ∈ Good d)
    (h0 : 1 ≤ (Good 0).card) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun d => ((Good d).card : ℝ)) :=
  MacaulayReal.condensedMacaulay_of_integerMacaulay
    (integerMacaulay_of_good_values gen Good hsurj hclosed h0)

end NumericalSemigroup.Macaulay

namespace NumericalSemigroup.Q4Bands

open NumericalSemigroup
open NumericalSemigroup.Section5
open NumericalSemigroup.ValueBand
open NumericalSemigroup.Macaulay

/-- `|Pleft| - 1 = |X_1|` in a concentrated profile. -/
lemma pleat_card_sub_one {S : NS} (hconc : S.Pleft = firstLevelPrims S) :
    S.Pleft.card - 1 = (S.Xlevel 1).card := by
  have hm : S.mult ∉ S.Xlevel 1 := by
    intro hm
    exact Section5.not_isApery_mult S (Xlevel_isApery hm)
  have hP := congrArg Finset.card hconc
  rw [firstLevelPrims, Finset.card_insert_of_notMem hm] at hP
  omega

lemma lemmaOneH_eq_goodJ0 (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (fun d => (goodJ0 S d).card) = GeneralQ4Infrastructure.lemmaOneH S := by
  funext d
  have h := j0QuotientHilbert_formula hq hconc
  have hc : S.Pleft.card - 1 = (S.Xlevel 1).card := pleat_card_sub_one hconc
  have hgood : ∀ d, (goodJ0 S d).card = j0QuotientHilbert S d := fun d => rfl
  rw [hgood]
  rcases d with _ | _ | _ | _ | _ | d
  · simp [GeneralQ4Infrastructure.lemmaOneH, h.1]
  · simp [GeneralQ4Infrastructure.lemmaOneH, h.2.1, hc]
  · simp [GeneralQ4Infrastructure.lemmaOneH, h.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaOneH, h.2.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaOneH, h.2.2.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaOneH,
      h.2.2.2.2.2 (d + 1 + 1 + 1 + 1 + 1) (by omega)]

lemma lemmaTwoH_eq_goodJAp (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (fun d => (goodJAp S d).card) = GeneralQ4Infrastructure.lemmaTwoH S := by
  funext d
  have h := jApQuotientHilbert_formula hq hconc
  have hc : S.Pleft.card - 1 = (S.Xlevel 1).card := pleat_card_sub_one hconc
  have hgood : ∀ d, (goodJAp S d).card = jApQuotientHilbert S d := fun d => rfl
  rw [hgood]
  rcases d with _ | _ | _ | _ | _ | d
  · simp [GeneralQ4Infrastructure.lemmaTwoH, h.1]
  · simp [GeneralQ4Infrastructure.lemmaTwoH, h.2.1, hc]
  · simp [GeneralQ4Infrastructure.lemmaTwoH, h.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaTwoH, h.2.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaTwoH, h.2.2.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaTwoH,
      h.2.2.2.2.2 (d + 1 + 1 + 1 + 1 + 1) (by omega)]

lemma lemmaThreeH_eq_goodCum (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (fun d => (goodCum S d).card) = GeneralQ4Infrastructure.lemmaThreeH S := by
  funext d
  have h := hilbert_cumulative_formula hq hconc
  have hc : S.Pleft.card - 1 = (S.Xlevel 1).card := pleat_card_sub_one hconc
  have hgood : ∀ d, (goodCum S d).card = (cumSurvivors S (firstLevelPrims S) d).card :=
    fun d => rfl
  rw [hgood]
  rcases d with _ | _ | _ | _ | _ | d
  · simp [GeneralQ4Infrastructure.lemmaThreeH, h.1]
  · simp [GeneralQ4Infrastructure.lemmaThreeH, h.2.1, hc]
  · simp [GeneralQ4Infrastructure.lemmaThreeH, h.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaThreeH, h.2.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaThreeH, h.2.2.2.2.1]
  · simp [GeneralQ4Infrastructure.lemmaThreeH,
      h.2.2.2.2.2 (d + 1 + 1 + 1 + 1 + 1) (by omega)]

/-- Integer Macaulay for the three concentrated quotient Hilbert functions. -/
theorem integerMacaulay_lemmaOneH (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    MacaulayReal.IntegerMacaulay (GeneralQ4Infrastructure.lemmaOneH S) := by
  rw [← lemmaOneH_eq_goodJ0 S hq hconc]
  refine integerMacaulay_of_good_values (genX1 S) (goodJ0 S)
    (goodJ0_hsurj S) (goodJ0_hclosed S hq hconc) ?_
  have h0 := (j0QuotientHilbert_formula hq hconc).1
  change 1 ≤ (goodJ0 S 0).card
  rw [show (goodJ0 S 0).card = j0QuotientHilbert S 0 from rfl, h0]

theorem integerMacaulay_lemmaTwoH (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    MacaulayReal.IntegerMacaulay (GeneralQ4Infrastructure.lemmaTwoH S) := by
  rw [← lemmaTwoH_eq_goodJAp S hq hconc]
  refine integerMacaulay_of_good_values (genX1 S) (goodJAp S)
    (goodJAp_hsurj S) (goodJAp_hclosed S hq hconc) ?_
  have h0 := (jApQuotientHilbert_formula hq hconc).1
  change 1 ≤ (goodJAp S 0).card
  rw [show (goodJAp S 0).card = jApQuotientHilbert S 0 from rfl, h0]

theorem integerMacaulay_lemmaThreeH (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    MacaulayReal.IntegerMacaulay (GeneralQ4Infrastructure.lemmaThreeH S) := by
  rw [← lemmaThreeH_eq_goodCum S hq hconc]
  refine integerMacaulay_of_good_values (genX1 S) (goodCum S)
    (goodCum_hsurj S hq hconc) (goodCum_hclosed S hq hconc) ?_
  have h0 := (hilbert_cumulative_formula hq hconc).1
  change 1 ≤ (goodCum S 0).card
  rw [show (goodCum S 0).card = (cumSurvivors S (firstLevelPrims S) 0).card from rfl, h0]

/-- Full condensed package for the three concentrated quotient Hilbert functions. -/
theorem condensed_package_concentrated (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (GeneralQ4Infrastructure.lemmaOneH S r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (GeneralQ4Infrastructure.lemmaOneH S r : ℝ))) ∧
    (GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (GeneralQ4Infrastructure.lemmaTwoH S r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (GeneralQ4Infrastructure.lemmaTwoH S r : ℝ))) ∧
    (GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (GeneralQ4Infrastructure.lemmaThreeH S r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (GeneralQ4Infrastructure.lemmaThreeH S r : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact MacaulayReal.condensed_package_of_integerMacaulay
      (integerMacaulay_lemmaOneH S hq hconc)
  · exact MacaulayReal.condensed_package_of_integerMacaulay
      (integerMacaulay_lemmaTwoH S hq hconc)
  · exact MacaulayReal.condensed_package_of_integerMacaulay
      (integerMacaulay_lemmaThreeH S hq hconc)

/-- Re-derivation of the concentrated Theorem C through the real-binomial
condensed Macaulay interface with no external hypotheses. -/
theorem theorem_C_of_condensed_unconditional (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (NumericalSemigroup.Section5.R S.Pleft.card : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) :=
  GeneralQ4Infrastructure.theorem_C_of_integerMacaulay S hq hconc hk
    (integerMacaulay_lemmaOneH S hq hconc)
    (integerMacaulay_lemmaTwoH S hq hconc)
    (integerMacaulay_lemmaThreeH S hq hconc)

end NumericalSemigroup.Q4Bands
