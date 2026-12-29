import NumericalSemigroup.Paper12Margin

/-!
# Paper 12: boundary arithmetic components and conditional assembly
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup.Paper12

noncomputable section

/-- The table-level content of `lem:boundaryclose` in closed-slack form. -/
def BoundaryCloseStatement (q n : ℕ) : Prop :=
  ∀ lam : ℕ → ℕ → ℚ, Paper6Corrected.IsStairTable q lam →
    Paper11.LP.defectF q n lam ≤ (profileSlackClosed q n : ℚ)

/-- Propagation from a previous-depth bound and a defect bound, without any
cap-polytope hypothesis. -/
theorem correctedBound_of_defectClosed (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) (hn : 2 ≤ S.Pleft.card)
    (hprev : Bq (S.q - 1) S.Pleft.card ≤
      (GeneralTruncation.truncNS S hq).W0)
    (hdef : Paper11.LP.defectF S.q S.Pleft.card (gLam S) ≤
      (profileSlackClosed S.q S.Pleft.card : ℚ)) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  let T := GeneralTruncation.truncNS S hq
  have hR : -profileSlackClosed S.q S.Pleft.card ≤ GeneralTruncation.truncDefect S :=
    Paper11.LP.truncDefect_ge_neg_of_defectF_le S (profileSlackClosed S.q S.Pleft.card)
      hq hn hdef
  have hrec := (Paper12Recalled.lem_gaprec_closed S hq hplast).2
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTP : T.Pleft = S.Pleft := GeneralTruncation.truncNS_Pleft S hq hplast
  unfold Paper12Recalled.gapClosed at hrec
  change S.W0 - Paper12Recalled.PhiClosed S.q S.Pleft.card =
    T.W0 - Paper12Recalled.PhiClosed T.q T.Pleft.card +
      GeneralTruncation.truncDefect S at hrec
  rw [hTq, hTP] at hrec
  have hprev' : Bq (S.q - 1) S.Pleft.card ≤ T.W0 := hprev
  unfold profileSlackClosed at hR
  linarith

/-- Support in levels one and two. -/
def Support12Profile (S : NS) : Prop :=
  ∀ j, 3 ≤ j → j < S.q → S.p j = 0

/-- **Theorem `thm:qboundary`**, conditional precisely on the uniform
boundary-close table statement. -/
theorem thm_qboundary
    (hclose : ∀ q n : ℕ, 11 ≤ q → (n = q - 1 ∨ n = q) →
      BoundaryCloseStatement q n)
    (S : NS) (hq : 11 ≤ S.q) (hplast : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q)
    (_hexcluded : ¬ (Support12Profile S ∧ 0 < S.p 2))
    (hprev : ∀ T : NS, T.q = S.q - 1 → T.Pleft.card = S.Pleft.card →
      Bq (S.q - 1) S.Pleft.card ≤ T.W0) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  by_cases hconc : Paper6Corrected.IsConcentrated S
  · have h := Paper12.thm_concband S (by omega) hconc (by omega)
    linarith
  · have hn2 : 2 ≤ S.Pleft.card := by omega
    have hcloseS : BoundaryCloseStatement S.q S.Pleft.card := by
      apply hclose S.q S.Pleft.card hq
      rcases hn with hn | hn
      · exact Or.inl hn
      · exact Or.inr hn
    apply correctedBound_of_defectClosed S (by omega) hplast hn2
    · apply hprev (GeneralTruncation.truncNS S (by omega))
      · exact GeneralTruncation.truncNS_q S (by omega)
      · rw [GeneralTruncation.truncNS_Pleft S (by omega) hplast]
    · apply hcloseS (gLam S)
      exact Paper8.isStairTable_gLam S (by omega) hn2

/-- `Slack_q(q)=0`, one of the arithmetic components of
`lem:boundaryvalues`. -/
theorem boundary_slack_self (q : ℕ) (hq : 5 ≤ q) :
    profileSlackClosed q q = 0 := by
  have hBq : Bq q q = Paper12Recalled.PhiClosed q q := by
    rw [Paper12Recalled.PhiClosed_eq_Phi q q (by omega)]
    exact (Paper12.lem_criterion q q (by omega) (by omega)).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))
  have hqm4 : 4 ≤ q - 1 := by omega
  have hq1 : 1 ≤ q := by omega
  have hBqm : Bq (q - 1) q = Paper12Recalled.PhiClosed (q - 1) q := by
    rw [Paper12Recalled.PhiClosed_eq_Phi (q - 1) q hqm4]
    exact (Paper12.lem_criterion (q - 1) q hqm4 hq1).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  unfold profileSlackClosed
  rw [hBq, hBqm]
  ring

/-- `F_q^(q-1)(n)=0`, another arithmetic component of
`lem:boundaryvalues`. -/
theorem boundary_Fq_pred_zero (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    Fq q n (q - 1) = 0 := by
  have h := Nat.choose_succ_right_eq (n + q - 3) (q - 2)
  have hk : q - 2 + 1 = q - 1 := by omega
  have hN : n + q - 3 - (q - 2) = n - 1 := by omega
  rw [hk, hN] at h
  have hZ : (Nat.choose (n + q - 3) (q - 1) : ℤ) * ((q : ℤ) - 1) =
      (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((n : ℤ) - 1) := by
    have hsub1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hsub2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← hsub1, ← hsub2]
    exact_mod_cast h
  unfold Fq Paper11.booleanDefectTerm
  have hkZ : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  simp only [show n + (q - 1) - 2 = n + q - 3 by omega,
    show q - 1 - 1 = q - 2 by omega]
  linarith

end

end NumericalSemigroup.Paper12

#print axioms NumericalSemigroup.Paper12.correctedBound_of_defectClosed
#print axioms NumericalSemigroup.Paper12.thm_qboundary
#print axioms NumericalSemigroup.Paper12.boundary_slack_self
#print axioms NumericalSemigroup.Paper12.boundary_Fq_pred_zero
