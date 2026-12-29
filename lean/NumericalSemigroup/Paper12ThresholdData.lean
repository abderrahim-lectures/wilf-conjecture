import NumericalSemigroup.Paper12Core

/-!
# Raw finite data schema for Paper 12's rho-one threshold witness

`ThresholdFiniteRecordOK` is a purely arithmetic `Prop` on finite lists and
vectors.  It describes the data emitted and checked by
`research/corrected-general-q10/rho/scripts/verify_rho1.py` and the independent
C++ checker.  The very large `sums` list is data, not a Lean axiom: one must
supply both the list and a proof of this predicate to use the record in a
semantic bridge.  No inhabitant of the predicate is claimed here.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper12ThresholdData

/-- One weighted seven-generator multiset sum. -/
structure ThresholdSumRecord where
  weights : Fin 7 → ℕ
  total : ℕ
  deriving DecidableEq

/-- Raw finite data behind the concentrated strong-only-failure witness. -/
structure ThresholdFiniteRecord where
  mult : ℕ
  conductor : ℕ
  leastResidue : ℕ
  gamma : List ℕ
  levelCounts : Fin 26 → ℕ
  sums : List ThresholdSumRecord

def thresholdGammaVec : Fin 7 → ℕ :=
  ![1643762763044, 1643762764044, 1643762787044, 1643763339044,
    1643776587044, 1644094539044, 1651725387044]

def thresholdGammaList : List ℕ :=
  [1643762763044, 1643762764044, 1643762787044, 1643763339044,
    1643776587044, 1644094539044, 1651725387044]

/-- Apéry level counts `alpha_0,...,alpha_25` displayed in the paper. -/
def thresholdLevelCounts : Fin 26 → ℕ :=
  ![1, 7, 28, 84, 210, 462, 924, 1716, 495, 2508, 5005, 8008, 12376,
    18564, 27132, 38760, 54264, 5790, 68823, 100947, 134596, 177100,
    230230, 296010, 376740, 475020]

def degree (r : ThresholdSumRecord) : ℕ := ∑ i, r.weights i

def weightedTotal (r : ThresholdSumRecord) : ℕ :=
  ∑ i, r.weights i * thresholdGammaVec i

def LCount (levelCounts : Fin 26 → ℕ) : ℕ :=
  ∑ i : Fin 25, (25 - i.1) * levelCounts i.castSucc

def W0Of (L dq : ℕ) : ℤ := 8 * (L : ℤ) - 25 * (dq : ℤ) + 1

/-- Exact finite conditions checked by the standalone witness scripts.

The degree-count and nodup clauses ensure that `sums` is the complete list of
seven-coordinate multisets of degree at most 23, with distinct totals and
residues.  The last two sum clauses are the displayed Apéry invariants. -/
def ThresholdFiniteRecordOK (d : ThresholdFiniteRecord) : Prop :=
  d.mult = 1461141688539 ∧
  d.conductor = 25 * d.mult - 1 ∧
  d.gamma = thresholdGammaList ∧
  d.leastResidue = 37989683902012 ∧
  d.levelCounts = thresholdLevelCounts ∧
  d.sums.length = 2035800 ∧
  (∀ r ∈ d.sums, degree r ≤ 23 ∧ r.total = weightedTotal r) ∧
  (∀ k ≤ 23,
    (d.sums.filter (fun r => degree r = k)).length = Nat.choose (7 + k - 1) k) ∧
  (d.sums.map (fun r => r.total)).Nodup ∧
  (d.sums.map (fun r => r.total % d.mult)).Nodup ∧
  (∀ r ∈ d.sums, degree r = 23 →
    d.conductor ≤ r.total ∧ r.total < d.conductor + d.mult) ∧
  (∃ r ∈ d.sums, r.total = d.leastResidue ∧
    r.total % d.mult = (d.conductor - 1) % d.mult) ∧
  (∀ r ∈ d.sums, r.total % d.mult = (d.conductor - 1) % d.mult →
    d.leastResidue ≤ r.total) ∧
  (∑ i, d.levelCounts i) = 2035800 ∧
  LCount d.levelCounts = 6033186

lemma thresholdGammaVec_list : List.ofFn thresholdGammaVec = thresholdGammaList := by
  decide

lemma thresholdGamma_seven : thresholdGammaList.length = 7 := by
  decide

lemma threshold_conductor : 25 * 1461141688539 - 1 = 36528542213474 := by
  norm_num

lemma threshold_h_regular_min : 36528542213474 ≤ 23 * 1643762763044 := by
  norm_num

lemma threshold_h_regular_max :
    23 * 1651725387044 < 36528542213474 + 1461141688539 := by
  norm_num

lemma threshold_leastResidue_bound : 36528542213474 - 1 < 37989683902012 := by
  norm_num

lemma thresholdLevelCount_sum : (∑ i, thresholdLevelCounts i) = 2035800 := by
  norm_num [thresholdLevelCounts, Fin.sum_univ_succ]

lemma thresholdLevelCount_L : LCount thresholdLevelCounts = 6033186 := by
  norm_num [LCount, thresholdLevelCounts, Fin.sum_univ_succ]

lemma threshold_W0 : W0Of 6033186 2035800 = -2629511 := by
  norm_num [W0Of]

lemma threshold_W :
    (8 + 1461139652739 : ℤ) * 6033186 - 36528542213474 =
      8815290768455848468 := by
  norm_num

lemma threshold_Phi : (8 : ℤ) ^ 2 - (Nat.choose 31 24 : ℤ) = -2629511 := by
  norm_num [Nat.choose]

lemma threshold_invariants_of_record {d : ThresholdFiniteRecord}
    (h : ThresholdFiniteRecordOK d) :
    d.mult = 1461141688539 ∧ d.conductor = 36528542213474 ∧
      d.sums.length = 2035800 ∧ (∑ i, d.levelCounts i) = 2035800 ∧
      LCount d.levelCounts = 6033186 := by
  obtain ⟨hm, hc, _hgamma, _hleast, _hlevels, hlen, _hweights, _hdegrees,
    _hnodup, _hresidues, _hregular, _hwit, _hmin, hsum, hL⟩ := h
  exact ⟨hm, by omega, hlen, hsum, hL⟩

end Paper12ThresholdData
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12ThresholdData.thresholdGammaVec_list
#print axioms NumericalSemigroup.Paper12ThresholdData.thresholdGamma_seven
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_conductor
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_h_regular_min
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_h_regular_max
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_leastResidue_bound
#print axioms NumericalSemigroup.Paper12ThresholdData.thresholdLevelCount_sum
#print axioms NumericalSemigroup.Paper12ThresholdData.thresholdLevelCount_L
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_W0
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_W
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_Phi
#print axioms NumericalSemigroup.Paper12ThresholdData.threshold_invariants_of_record
