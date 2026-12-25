import NumericalSemigroup.Paper30CensusNS
import NumericalSemigroup.Paper30CensusSemantics
import NumericalSemigroup.Paper30OneVar

/-!
# Paper 30: `prop:d1-census` and `prop:census-walls`

Assembles the one-variable analytic statements and the exact Kunz-vector
census counts (with the audit corrections: the literal `n(S)=ell` is
impossible since `n < ell`, and the source condition is `ell = 1`,
equivalently `S` ordinary).
-/

open NumericalSemigroup
open NumericalSemigroup.Paper30.CensusData
open NumericalSemigroup.Paper30OneVar
open NumericalSemigroup.Paper30Walls

namespace NumericalSemigroup.Paper30.CensusData

lemma census_W_nonneg (S : NS) (hg : S.genus ≤ 13) : 0 ≤ S.W := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hnot := List.countP_eq_zero.mp census_wNeg S hmem
  have hfalse : decide (S.embeddingDim * S.L.card < S.conductor) = false := by
    cases h : decide (S.embeddingDim * S.L.card < S.conductor) with
    | false => rfl
    | true => exact absurd h hnot
  have hle : S.conductor ≤ S.embeddingDim * S.L.card := by
    exact Nat.le_of_not_gt (of_decide_eq_false hfalse)
  unfold NS.W
  have hZ : (S.conductor : ℤ) ≤ (S.embeddingDim : ℤ) * (S.L.card : ℤ) := by
    exact_mod_cast hle
  linarith

lemma census_W_zero_count :
    censusNSList.countP (fun S => decide (S.W = 0)) = 50 := by
  rw [← census_wZero]
  apply List.countP_congr
  intro S hS
  have hiff : S.W = 0 ↔ S.embeddingDim * S.L.card = S.conductor := by
    unfold NS.W
    constructor
    · intro h
      have h' : (S.embeddingDim : ℤ) * (S.L.card : ℤ) = (S.conductor : ℤ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (S.embeddingDim : ℤ) * (S.L.card : ℤ) = (S.conductor : ℤ) := by
        exact_mod_cast h
      linarith
  simp only [decide_eq_true_eq, hiff]

lemma census_both_eq :
    censusNSList.countP
      (fun S => decide (S.embeddingDim = S.mult ∧ S.conductor = S.mult)) = 13 := by
  rw [← census_cEqM]
  apply List.countP_congr
  intro S hS
  have hiff : (S.embeddingDim = S.mult ∧ S.conductor = S.mult) ↔
      S.conductor = S.mult := by
    constructor
    · intro h; exact h.2
    · intro hc
      have hord : IsOrdinary S := (S.conductor_eq_mult_iff_isOrdinary).mp hc
      exact ⟨S.embeddingDim_eq_mult_of_isOrdinary hord, hc⟩
  simp only [decide_eq_true_eq, hiff]

theorem prop_d1_census (K : Type*) [Field K] :
    (∀ S : NS,
      oneVarIdeal K S = Ideal.span {(Polynomial.X : Polynomial K) ^ S.mult} ∧
      Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.mult ∧
      Module.finrank K (oneVarIdeal K S).Cotangent = S.mult ∧
      S.Pleft.card < S.L.card ∧
      (S.L.card = 1 ↔ IsOrdinary S) ∧
      ((Module.finrank K (oneVarIdeal K S).Cotangent = S.embeddingDim ∧
        Module.finrank K (Polynomial K ⧸ oneVarIdeal K S) = S.conductor) ↔
        IsOrdinary S) ∧
      (S.Pleft.card = 0 ↔ IsOrdinary S) ∧
      (CompletionInequality S ↔ 0 ≤ S.W)) ∧
    censusNSList.length = 2413 ∧
    censusNSList.countP (fun S => decide (S.L.card = 1)) = 13 ∧
    censusNSList.countP (fun S => decide (S.embeddingDim = S.mult)) = 398 ∧
    censusNSList.countP (fun S => decide (S.conductor = S.mult)) = 13 ∧
    censusNSList.countP
      (fun S => decide (S.embeddingDim = S.mult ∧ S.conductor = S.mult)) = 13 ∧
    (∀ S : NS, S.genus ≤ 13 →
      S.conductor ≤ S.embeddingDim * S.L.card ∧ CompletionInequality S) ∧
    (∀ S : NS, S.genus ≤ 13 → 0 ≤ S.W) ∧
    censusNSList.countP (fun S => decide (S.W = 0)) = 50 := by
  refine ⟨?_, censusNSList_length, census_ell1, census_eEqM, census_cEqM,
    census_both_eq, ?_, census_W_nonneg, census_W_zero_count⟩
  · intro S
    refine ⟨oneVarIdeal_eq_span_X_pow K S, finrank_quotient_oneVarIdeal K S,
      finrank_cotangent_oneVarIdeal K S, S.card_Pleft_lt_card_L, ?_, ?_, ?_, ?_⟩
    · exact S.card_L_eq_one_iff_isOrdinary
    · exact source_length_equalities_iff_isOrdinary K S
    · exact S.card_Pleft_eq_zero_iff_isOrdinary
    · exact S.completionInequality_iff_W_nonneg
  · intro S hg
    refine ⟨?_, ?_⟩
    · have hW := census_W_nonneg S hg
      unfold NS.W at hW
      have hZ : (S.conductor : ℤ) ≤ (S.embeddingDim : ℤ) * (S.L.card : ℤ) := by linarith
      exact_mod_cast hZ
    · exact (S.completionInequality_iff_W_nonneg).mpr (census_W_nonneg S hg)

theorem prop_census_walls :
    censusNSList.countP
        (fun S => decide (S.embeddingDim < (S.Pleft.card - 1) * S.dq)) = 2023 ∧
    censusNSList.countP (fun S => decide (2 * S.embeddingDim < S.dq)) = 8 ∧
    censusNSList.countP
        (fun S => decide (S.embeddingDim * S.L.card < S.Pleft.card * S.dq)) = 332 ∧
    censusNSList.countP
        (fun S => decide (S.embeddingDim * S.L.card <
          (S.Pleft.card - 1) * S.dq)) = 129 ∧
    (q2PassAll 3 = true ∧ q2PassAll 4 = true ∧ q2PassAll 5 = true ∧
      q2PassAll 6 = true ∧ q2PassAll 7 = true ∧ q2PassAll 8 = true ∧
      q2PassAll 9 = true ∧ q2PassAll 10 = true ∧ q2PassAll 11 = true ∧
      q2PassAll 12 = true ∧
      (List.range 10).map (fun i => (q2Masks (i + 3)).length) =
        [1, 3, 7, 15, 31, 63, 127, 255, 511, 1023] ∧
      ((q2Masks 13).take 52).all (fun mask => q2Pass 13 mask) = true ∧
      q2Pass 13 53 = false ∧ q2FirstFail 13 = 53 ∧
      ((q2Masks 13).take 53).all (fun mask => q2Counted 13 mask) = true ∧
      ((q2Masks 13).take 53).length = 53 ∧
      2036 + 53 = 2089 ∧ 2036 + 52 = 2088) := by
  refine ⟨census_failA, census_failB, census_failC, census_failD, ?_⟩
  exact q2_restricted_scan

end NumericalSemigroup.Paper30.CensusData
