import NumericalSemigroup.Paper12Core
import NumericalSemigroup.Paper11TopLayer

/-!
# Paper 12: profile constants and depths 13--15

Candidate module for `thm:threshold`, `cor:typewindowfull`,
`lem:boolval`, and the analytic propagation used at depths 13--15.
Finite Boolean checks are propositions over bounded integer ranges, not
axioms. Dual-certificate packages are kept separate from the arithmetic.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-! ## The strong-only-failure threshold -/

/-- A strong-only failure: the unshifted bound holds, while the shifted
bound fails strictly. As in the paper, `n = |P ∩ L|`. -/
def StrongOnlyFailure (S : NS) : Prop :=
  Phi S.q S.Pleft.card ≤ S.W0 ∧
    S.W0 - (S.rho : ℤ) < Phi S.q S.Pleft.card

/-- The analytic half of `thm:threshold`: every strong-only failure has
positive integral `rho`, hence `rho ≥ 1`. -/
theorem threshold_rho_ge_one {S : NS} (h : StrongOnlyFailure S) : 1 ≤ S.rho := by
  have hZ : (0 : ℤ) < (S.rho : ℤ) := by
    rcases h with ⟨hstrong, hfail⟩
    linarith
  exact_mod_cast hZ

/-- The exact numerical data of the depth-25, `n = 8` attaining example.
The list is the paper's seven generators other than the multiplicity.
The realization fields connect this finite record to an actual `NS`; no
semigroup existence is asserted by the arithmetic predicate itself. -/
structure ThresholdWitnessData where
  S : NS
  generators : List ℕ
  multVal : ℕ
  conductorVal : ℕ
  LcardVal : ℕ
  dqVal : ℕ
  p25Val : ℕ
  W0Val : ℤ

/-- Exact finite arithmetic and realization predicate for the threshold
witness. The external checker can recompute all fields from `generators`;
the `NS` field is what makes the attainment statement non-vacuous. -/
def ThresholdWitnessCertificate : Prop :=
  ∃ d : ThresholdWitnessData,
    d.multVal = 1461141688539 ∧
    d.conductorVal = 36528542213474 ∧
    d.generators = [1643762763044, 1643762764044, 1643762787044,
      1643763339044, 1643776587044, 1644094539044, 1651725387044] ∧
    d.LcardVal = 6033186 ∧ d.dqVal = 2035800 ∧
    d.p25Val = 1461139652739 ∧ d.W0Val = -2629511 ∧
    d.S.mult = d.multVal ∧ d.S.conductor = d.conductorVal ∧
    d.S.q = 25 ∧ d.S.rho = 1 ∧ d.S.Pleft.card = 8 ∧
    d.S.L.card = d.LcardVal ∧ d.S.dq = d.dqVal ∧
    d.S.p 25 = d.p25Val ∧ d.S.W0 = d.W0Val ∧
    Paper6Corrected.IsConcentrated d.S

/-- The displayed value `Phi_25(8) = -2629511`. -/
theorem Phi_25_8 : Phi 25 8 = -2629511 := by
  change FinalConditional.Phi 25 8 = -2629511
  rw [GeneralProfileBands.Phi_closed_form 25 8 (by norm_num)]
  norm_num [Nat.choose]

/-- `thm:threshold`, with attainment conditional only on the explicit
realized witness record. The lower bound is unconditional above. -/
theorem thm_threshold (hwitness : ThresholdWitnessCertificate) :
    IsLeast {r : ℕ | ∃ S : NS, StrongOnlyFailure S ∧ S.rho = r} 1 := by
  rcases hwitness with ⟨d, hm, hc, hG, hL, hdq, hp25, hWval,
    hSm, hSc, hSq, hSrho, hSn, hSL, hSdq, hSp, hSW, hconc⟩
  constructor
  · refine ⟨d.S, ?_, hSrho⟩
    unfold StrongOnlyFailure
    rw [hSq, hSn, hSW, hWval, hSrho, Phi_25_8]
    exact ⟨by norm_num, by norm_num⟩
  · intro r hr
    rcases hr with ⟨S, hS, rfl⟩
    exact threshold_rho_ge_one hS

/-! ## Full-Macaulay profile constant -/

/-- `cor:typewindowfull` is already a consequence of the existing exact
finite full-Macaulay sum. This is the intended inequality, without any
additional cell-certificate hypothesis. -/
theorem cor_typewindowfull (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) ≥
      Paper11.FullMac.I_full S -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) :=
  (Paper11.FullMac.thm_fullmac S hq hn).1

/-! ## Boolean valuation -/

/-- `lem:boolval` in the real-table form used by the existing project:
threshold integration and the exact no-B/unique-B alternative. -/
theorem lem_boolval {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℝ} (hlam : Paper5RealBoolean.IsNormTable q lam) :
    Paper5RealBoolean.FqR n q lam =
        (∫ θ in (0 : ℝ)..1, Paper5RealBoolean.FqR n q
          (Paper5RealBoolean.threshR lam θ)) ∧
      ∀ θ : ℝ,
        BooleanAllQ.Fval n q (Paper5RealBoolean.threshInt lam θ) ≤
            -((n : ℤ) - 1) * (n : ℤ) -
              (Nat.choose (n + q - 3) (q - 1) : ℤ) ∨
          ∃ k : ℕ, 2 ≤ k ∧ k ≤ q ∧
            BooleanAllQ.Fval n q (Paper5RealBoolean.threshInt lam θ) =
              Paper11.booleanDefectTerm q n k :=
  Paper11.lem_booleandefect hq hn hlam

/-- The exact finite Boolean check at one `(q,n)`: every B-row value and
the no-B-row upper bound are at most `Slack_q(n)`. Bounded `k` makes this
a finite integer proposition. -/
def BooleanSlackCheck (q n : ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 2 q, Fq q n k ≤ Slack q n) ∧
    MnegNoB q n ≤ Slack q n

/-- Uniform lift of a `BooleanSlackCheck` to every rational staircase.
This is the non-integral, affine part of `lem:boolval` needed by the
truncation recurrence. -/
theorem defectF_le_of_booleanSlackCheck {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hcheck : BooleanSlackCheck q n)
    (lam : ℕ → ℕ → ℚ) (hlam : Paper6Corrected.IsStairTable q lam) :
    defectF q n lam ≤ (Slack q n : ℚ) := by
  apply Paper11.LP.defectF_le_of_boolean q n (Slack q n : ℚ) _ lam hlam
  intro b hb
  rcases Paper11.LP.defectF_bool_cases hq hn b hb with hnoB | ⟨k, hk, heq, -, -⟩
  · exact hnoB.trans (by exact_mod_cast hcheck.2)
  · rw [heq]
    exact_mod_cast hcheck.1 k hk

/-! ## One-depth truncation bridge -/

/-- The bound at depth `q`, specialized to an actual semigroup. -/
def CorrectedBoundAt (q : ℕ) : Prop :=
  ∀ S : NS, S.q = q → 1 ≤ S.Pleft.card → Bq q S.Pleft.card ≤ S.W0

/-- Exact propagation through `lem:gaprec`: a depth-`(q-1)` bound on the
truncation plus `F_q(n;lambda) ≤ Slack_q(n)` proves the depth-`q` bound.
This isolates all finite checks from the analytic semigroup argument. -/
theorem correctedBound_of_truncation {q : ℕ} (hq : 5 ≤ q)
    (S : NS) (hqS : S.q = q) (hp : S.p (S.q - 1) = 0)
    (hn : 2 ≤ S.Pleft.card)
    (hprev : Bq (q - 1) S.Pleft.card ≤
      (GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)).W0)
    (hdef : defectF q S.Pleft.card (GeneralProfileBands.gLam S) ≤
      (Slack q S.Pleft.card : ℚ)) :
    Bq q S.Pleft.card ≤ S.W0 := by
  let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
  have hq4 : 4 ≤ S.q := by omega
  have hTq : T.q = q - 1 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hqS]
  have hTn : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hp]
  have hrec := GeneralTruncation.truncNS_gap_rec S (by simpa [hqS] using hq) hp
  have hR : -Slack q S.Pleft.card ≤ GeneralTruncation.truncDefect S := by
    apply Paper11.LP.truncDefect_ge_neg_of_defectF_le S
      (Slack q S.Pleft.card) hq4 hn
    simpa [hqS] using hdef
  have hprev' : Bq (q - 1) S.Pleft.card ≤ T.W0 := hprev
  have hrec' : S.W0 - Phi q S.Pleft.card =
      (T.W0 - Phi (q - 1) S.Pleft.card) + GeneralTruncation.truncDefect S := by
    unfold GeneralTruncation.gapG at hrec
    simp only [Paper11.LP.truncPhi_eq_final] at hrec
    change S.W0 - FinalConditional.Phi S.q S.Pleft.card =
      (T.W0 - FinalConditional.Phi T.q T.Pleft.card) +
        GeneralTruncation.truncDefect S at hrec
    rw [hTq, hTn, hqS] at hrec
    exact hrec
  unfold Slack Delta at hR
  linarith

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.threshold_rho_ge_one
#print axioms NumericalSemigroup.Paper12.Phi_25_8
#print axioms NumericalSemigroup.Paper12.thm_threshold
#print axioms NumericalSemigroup.Paper12.cor_typewindowfull
#print axioms NumericalSemigroup.Paper12.lem_boolval
#print axioms NumericalSemigroup.Paper12.defectF_le_of_booleanSlackCheck
#print axioms NumericalSemigroup.Paper12.correctedBound_of_truncation
