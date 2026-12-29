import NumericalSemigroup.Paper12BoolClass
import NumericalSemigroup.Paper12BoolMaxM

/-!
# Paper 12: the threshold theorem `thm:boolthreshold`

This derives the threshold q = T := (n-1)(n-2) from the Boolean classification
(`Paper12BoolClass.thm_boolclass_full`) and the exact maximum formula of
`lem:boolmaxM` (`Paper12BoolMaxM.lem_boolmaxM`).
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper12
open NumericalSemigroup.Paper12BoolClass
open NumericalSemigroup.Paper12BoolClassM

namespace NumericalSemigroup
namespace Paper12BoolThreshold

private lemma twelve_le_threshold {n : ℕ} (hn : 5 ≤ n) :
    12 ≤ (n - 1) * (n - 2) := by
  have h : 4 * 3 ≤ (n - 1) * (n - 2) :=
    Nat.mul_le_mul (show 4 ≤ n - 1 by omega) (show 3 ≤ n - 2 by omega)
  omega

private lemma threshold_family {n : ℕ} (hn : 5 ≤ n) :
    BoolClassFamily ((n - 1) * (n - 2)) n := by
  by_cases hn5 : n = 5
  · subst n
    norm_num [BoolClassFamily]
  · refine Or.inr (Or.inr ?_)
    have hn6 : 6 ≤ n := by omega
    refine ⟨hn6, n - 3, 1, by omega, by omega, by omega, by omega, ?_⟩
    have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hcast : (((n - 3) * n + 1 + 1 : ℕ) : ℤ) =
        (((n - 1) * (n - 2) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h3, h1, h2]
      ring
    exact (Nat.cast_injective hcast).symm

private lemma threshold_ceil {n : ℕ} (hn : 5 ≤ n) :
    natCeilDiv ((n - 1) * (n - 2)) (n - 1) = n - 2 := by
  have hb : 0 < n - 1 := by omega
  have ha : 0 < (n - 1) * (n - 2) := Nat.mul_pos (by omega) (by omega)
  rw [natCeilDiv_eq_iff hb ha]
  constructor
  · have h3 : n - 2 - 1 = n - 3 := by omega
    rw [h3]
    exact Nat.mul_lt_mul_of_pos_left (by omega : n - 3 < n - 2) (by omega : 0 < n - 1)
  · exact le_rfl

/-- **Theorem `thm:boolthreshold`**: for `n ≥ 5` and `q ≥ T=(n-1)(n-2)`,
(BT) holds exactly at `q = T`; at `q=T` the common value is
`(n-2) C(T,n-2) - C(T+n-3,n-2)`. -/
theorem thm_boolthreshold {n q : ℕ} (hn : 5 ≤ n)
    (hqT : (n - 1) * (n - 2) ≤ q) :
    (BoolCondition q n ↔ q = (n - 1) * (n - 2)) ∧
    (q = (n - 1) * (n - 2) →
      maxBoolF q n = slack q n ∧
      maxBoolF q n =
        ((n : ℤ) - 2) * (Nat.choose ((n - 1) * (n - 2)) (n - 2) : ℤ) -
          (Nat.choose ((n - 1) * (n - 2) + n - 3) (n - 2) : ℤ)) := by
  have hT12 : 12 ≤ (n - 1) * (n - 2) := twelve_le_threshold hn
  have hq4 : 4 ≤ q := by omega
  constructor
  · constructor
    · intro hbc
      have hfam := (thm_boolclass hn hq4).mp hbc
      have hle := family_le_threshold hn hfam
      omega
    · intro hq
      subst q
      exact (thm_boolclass hn (by omega)).mpr (threshold_family hn)
  · intro hq
    subst q
    set T := (n - 1) * (n - 2) with hT
    have hT12' : 12 ≤ T := by rwa [hT]
    have hbc : BoolCondition T n :=
      (thm_boolclass hn (by omega)).mpr (threshold_family hn)
    have hms : maxBoolF T n = slack T n :=
      maxBoolF_eq_slack_of_hold hn (by omega) hbc
    refine ⟨hms, ?_⟩
    have hmax := (lem_boolmaxM (q := T) (n := n) (by omega) (by omega)).2
    rw [threshold_ceil hn] at hmax
    rw [hmax]
    unfold boolAS
    have hTsub : n - 2 ≤ T := by
      rw [hT]
      simpa using Nat.mul_le_mul_right (n - 2) (show 1 ≤ n - 1 by omega)
    have hsub : T - (n - 2) + n - 2 = T := by omega
    have harg : n + T - 3 = T + n - 3 := by omega
    have hT1 : 1 ≤ T := by omega
    have hsymm : Nat.choose (T + n - 3) (T - 1) =
        Nat.choose (T + n - 3) (n - 2) := by
      have hle : n - 2 ≤ T + n - 3 := by omega
      rw [← Nat.choose_symm hle]
      congr 1
      omega
    rw [hsub, harg, hsymm]
    have hnZ : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hnZ]

#print axioms NumericalSemigroup.Paper12BoolThreshold.thm_boolthreshold

end Paper12BoolThreshold
end NumericalSemigroup
