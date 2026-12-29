import NumericalSemigroup.Paper13Families

/-!
# Paper 13, finite failure-table bridge (`prop:q26`, `prop:failuretable`)

This module defines the explicit finite predicates behind Section 3 of
`papers/wilf-sparse-q40.tex`:

* `Q26FiniteCheck` records the exact `q = 26` enumeration output: no failure
  partition except `(Δ,m) = (48,20)` and `(51,21)`, with the two unique
  (up to permutation) failing partitions `famLambda1 26` and `famLambda2 26`,
  and matching bounds `13` and `14`.
* `FailureStructuralCheck` records the structural conclusions for all failure
  partitions in the range `26 ≤ q ≤ 40`, `20 ≤ m`, `1 ≤ Δ ≤ 2q-1`.
* `FailureTableCounts` records the exact per-depth failure counts of
  Proposition `prop:failuretable` (total `29 959`).

The exact external checker is `.ultramath/smxwhtr8z/m3/sweep3.cpp` (with the
saved certificate files `fp26.txt` … `fp40.txt`), together with
`q26_certificate.py` and the structural audit in `residue_verify.cpp` /
`verify_paper13_certificates.py`.  These predicates are never axioms: they
appear as explicit hypotheses of the theorems.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Explicit generation of partitions and failure counts -/

/-- All nonincreasing partitions of `n` with parts at most `k`. -/
def partitionsAux : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => [[]]
  | k + 1, n + 1 =>
      partitionsAux k (n + 1) ++
        (partitionsAux (k + 1) n).map (fun l => (k + 1) :: l)
termination_by k n => k + n
decreasing_by all_goals omega

/-- All nonincreasing partitions of `Delta` with parts at most `q - 1`. -/
def partitions (q Delta : ℕ) : List (List ℕ) := partitionsAux (q - 1) Delta

/-- Number of failure partitions at depth `q`, summed over
`1 ≤ Δ ≤ 2q-1` and `20 ≤ m ≤ 4759` (the explicit bound beyond which
`not_failure_of_m_ge_4760` shows no failure occurs). -/
noncomputable def failureCountAt (q : ℕ) : ℕ := by
  classical
  exact ∑ Delta ∈ Finset.Icc 1 (2 * q - 1), ∑ m ∈ Finset.Icc 20 4759,
    (partitions q Delta).countP (fun lam =>
      decide (lam.length ≤ m - 2 ∧ IsFailurePartition q m Delta lam))

/-- Expected failure counts of Proposition `prop:failuretable`, indexed by
depth (`0` outside `26 ≤ q ≤ 40`). -/
def failureTableExpected : ℕ → ℕ
  | 26 => 2
  | 27 => 8
  | 28 => 14
  | 29 => 36
  | 30 => 79
  | 31 => 159
  | 32 => 279
  | 33 => 502
  | 34 => 860
  | 35 => 1293
  | 36 => 2000
  | 37 => 3134
  | 38 => 4744
  | 39 => 7057
  | 40 => 9792
  | _ => 0

/-- No failure partition exists at `q ≤ 40` once `m ≥ 4760`: `Pany` is at
most `Δ(Δ+1)/2`, and the floor `⌊mΔ/(q+Δ)⌋` dominates it. -/
lemma not_failure_of_m_ge_4760 {q m Delta : ℕ} {lam : List ℕ}
    (hq : q ≤ 40) (hDelta1 : 1 ≤ Delta) (hDelta2 : Delta ≤ 2 * q - 1)
    (hm : 4760 ≤ m)
    (hpart : Paper9.IsDeficitPartition q Delta lam)
    (hlen : lam.length ≤ m - 2) :
    ¬ IsFailurePartition q m Delta lam := by
  intro hfail
  have hPle : Paper9.Pany q lam ≤ pairBound Delta := by
    have hP := Pany_le_pairCount q lam
    have hlenDelta := length_le_of_isDeficitPartition hpart
    have hmono := pairCount_mono hlenDelta
    exact le_trans hP (by simpa [pairBound] using hmono)
  have hbdd : pairBound Delta ≤ m * Delta / (q + Delta) := by
    have hden : 0 < q + Delta := by omega
    rw [Nat.le_div_iff_mul_le hden]
    -- Bound `(Delta+1)(q+Delta) ≤ 9520 ≤ 2m` and clear the factor 2.
    have hqle : q + Delta ≤ 119 := by omega
    have hDle : Delta + 1 ≤ 80 := by omega
    have hprod : (Delta + 1) * (q + Delta) ≤ 9520 := by nlinarith
    have h2m : 9520 ≤ 2 * m := by omega
    have hprod2 : (Delta + 1) * (q + Delta) ≤ 2 * m := le_trans hprod h2m
    have heven : 2 * pairBound Delta = Delta * (Delta + 1) := by
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self Delta
      have hkk : k + k = 2 * k := by omega
      unfold pairBound
      rw [hk, hkk, show (2 * k) / 2 = k from Nat.mul_div_right k (by norm_num)]
    have hmul' : 2 * (pairBound Delta * (q + Delta)) ≤ 2 * (m * Delta) := by
      calc
        2 * (pairBound Delta * (q + Delta))
            = (2 * pairBound Delta) * (q + Delta) := by ring
        _ = Delta * (Delta + 1) * (q + Delta) := by rw [heven]
        _ = Delta * ((Delta + 1) * (q + Delta)) := by ring
        _ ≤ Delta * (2 * m) := Nat.mul_le_mul_left Delta hprod2
        _ = 2 * (m * Delta) := by ring
    exact Nat.le_of_mul_le_mul_left hmul' (by norm_num)
  have hle : Paper9.SparseMatchingLe q m lam (m * Delta / (q + Delta)) :=
    sparseMatchingLe_of_Pany_le (le_trans hPle hbdd)
  rcases hfail with ⟨_, _, hnot⟩
  exact hnot hle

/-- The exact structural conclusion for failure partitions in the finite
range. -/
def FailureStructuralCheck : Prop :=
  ∀ (q Delta m : ℕ) (lam : List ℕ), 26 ≤ q → q ≤ 40 → 1 ≤ Delta →
    Delta ≤ 2 * q - 1 → 20 ≤ m → Paper9.IsDeficitPartition q Delta lam →
    lam.length ≤ m - 2 → IsFailurePartition q m Delta lam →
    IsStructuralFailure q lam

/-- The exact per-depth failure counts of Proposition `prop:failuretable`. -/
def FailureTableCountCheck : Prop :=
  ∀ q : ℕ, 26 ≤ q → q ≤ 40 → failureCountAt q = failureTableExpected q

/-- Combined finite input for `prop:failuretable`. -/
def FailureTableFiniteCheck : Prop :=
  FailureStructuralCheck ∧ FailureTableCountCheck

/-! ## The `q = 26` finite check and `prop:q26` -/

/-- Explicit finite input for Proposition `prop:q26`: only the two displayed
exceptional parameter pairs can fail, with upper bounds `13` and `14`, and
their failing partitions are unique up to permutation. -/
def Q26FiniteCheck : Prop :=
  (∀ Delta m : ℕ, 1 ≤ Delta → Delta ≤ 51 → 20 ≤ m →
      (Delta = 48 ∧ m = 20) ∨ (Delta = 51 ∧ m = 21) ∨
        BmatchLe 26 Delta m (26 * Delta / (26 + Delta))) ∧
  BmatchLe 26 48 20 13 ∧
  BmatchLe 26 51 21 14 ∧
  (∀ lam : List ℕ, Paper9.IsDeficitPartition 26 48 lam → lam.length ≤ 20 - 2 →
      IsFailurePartition 26 20 48 lam → lam.Perm (famLambda1 26)) ∧
  (∀ lam : List ℕ, Paper9.IsDeficitPartition 26 51 lam → lam.length ≤ 21 - 2 →
      IsFailurePartition 26 21 51 lam → lam.Perm (famLambda2 26))

/-- **Proposition `prop:q26`.**  At `q = 26`, no parameter pair fails except
`(48,20)` and `(51,21)`; at those pairs the matching values are exactly `13`
and `14` and the failing partition is unique up to permutation. -/
theorem prop_q26 (hcheck : Q26FiniteCheck) :
    (∀ Delta m : ℕ, 1 ≤ Delta → Delta ≤ 51 → 20 ≤ m →
      (Delta ≠ 48 ∨ m ≠ 20) → (Delta ≠ 51 ∨ m ≠ 21) →
      BmatchValue 26 Delta m ≤ 26 * Delta / (26 + Delta)) ∧
    BmatchValue 26 48 20 = 13 ∧
    BmatchValue 26 51 21 = 14 ∧
    (∀ lam : List ℕ, Paper9.IsDeficitPartition 26 48 lam → lam.length ≤ 20 - 2 →
      IsFailurePartition 26 20 48 lam → lam.Perm (famLambda1 26)) ∧
    (∀ lam : List ℕ, Paper9.IsDeficitPartition 26 51 lam → lam.length ≤ 21 - 2 →
      IsFailurePartition 26 21 51 lam → lam.Perm (famLambda2 26)) := by
  classical
  have h18 : BmatchValue 26 48 20 = 13 := by
    apply le_antisymm
    · exact BmatchValue_le hcheck.2.1
    · by_contra hlt
      have hle12 : BmatchValue 26 48 20 ≤ 12 := by omega
      have hbl12 : BmatchLe 26 48 20 12 := (BmatchLe_iff 26 48 20 12).mpr hle12
      obtain ⟨hf, hflow, hval⟩ := (thm_families 26 (by norm_num)).1.2
      have hbound := hbl12 (famLambda1 26)
        (famLambda1_isDeficitPartition 26 (by norm_num)) famLambda1_length_le
      have hle := hbound _ hflow
      rw [hval] at hle
      omega
  have h19 : BmatchValue 26 51 21 = 14 := by
    apply le_antisymm
    · exact BmatchValue_le hcheck.2.2.1
    · by_contra hlt
      have hle13 : BmatchValue 26 51 21 ≤ 13 := by omega
      have hbl13 : BmatchLe 26 51 21 13 := (BmatchLe_iff 26 51 21 13).mpr hle13
      obtain ⟨hf, hflow, hval⟩ := (thm_families 26 (by norm_num)).2.1.2
      have hbound := hbl13 (famLambda2 26)
        (famLambda2_isDeficitPartition 26 (by norm_num)) famLambda2_length_le
      have hle := hbound _ hflow
      rw [hval] at hle
      omega
  refine ⟨?_, h18, h19, hcheck.2.2.2.1, hcheck.2.2.2.2⟩
  intro Delta m hD1 hD51 hm hnot1 hnot2
  rcases hcheck.1 Delta m hD1 hD51 hm with ⟨hD, hM⟩ | ⟨hD, hM⟩ | hb
  · exfalso
    rcases hnot1 with h | h
    · exact h hD
    · exact h hM
  · exfalso
    rcases hnot2 with h | h
    · exact h hD
    · exact h hM
  · exact BmatchValue_le hb

/-- **Proposition `prop:failuretable`.**  The failure counts per depth and
the structural properties of every failure partition in `26 ≤ q ≤ 40`. -/
theorem prop_failuretable (hcheck : FailureTableFiniteCheck) :
    (∀ q : ℕ, 26 ≤ q → q ≤ 40 → failureCountAt q = failureTableExpected q) ∧
    (∑ q ∈ Finset.Icc 26 40, failureCountAt q) = 29959 ∧
    (∀ (q Delta m : ℕ) (lam : List ℕ), 26 ≤ q → q ≤ 40 → 1 ≤ Delta →
      Delta ≤ 2 * q - 1 → 20 ≤ m → Paper9.IsDeficitPartition q Delta lam →
      lam.length ≤ m - 2 → IsFailurePartition q m Delta lam →
      IsStructuralFailure q lam) := by
  classical
  refine ⟨hcheck.2, ?_, hcheck.1⟩
  rw [Finset.sum_congr rfl (fun q hq => by
    have hq' := Finset.mem_Icc.mp hq
    exact hcheck.2 q hq'.1 hq'.2)]
  decide

end

end Paper13
end NumericalSemigroup
