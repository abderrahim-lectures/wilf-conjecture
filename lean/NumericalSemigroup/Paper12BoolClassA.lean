import NumericalSemigroup.Paper12BoolBridge

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12BoolClassA

open Paper12 Paper6Corrected

/-- The common value in `thm:boolinterval`. -/
def boolIntervalValue (q n : ℕ) : ℤ :=
  2 * (Nat.choose (n + q - 4) (q - 2) : ℤ) -
    (Nat.choose (n + q - 3) (q - 1) : ℤ)

lemma boolF_qsub2_eq_boolIntervalValue {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    boolF q n (q - 2) = boolIntervalValue q n := by
  rw [(lem_boolident hq hn).1 (q - 2) (by omega) (by omega)]
  unfold boolIntervalValue
  have hqc : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hqc, show n + (q - 2) - 2 = n + q - 4 by omega]
  ring

lemma slack_eq_boolIntervalValue {q n : ℕ} (hq : 17 ≤ q)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) :
    slack q n = boolIntervalValue q n := by
  have hn10 : 10 ≤ n := by omega
  have hBq : Paper6Corrected.Bq q n =
      2 * ((n : ℤ) ^ 2 - (Nat.choose (n + q - 3) (q - 2) : ℤ)) :=
    (lem_boolminB (Q := q) (n := n) (by omega) (by apply max_le <;> omega)
      (by omega)).2
  have hBqm1 : Paper6Corrected.Bq (q - 1) n =
      2 * ((n : ℤ) ^ 2 - (Nat.choose (n + q - 4) (q - 3) : ℤ)) := by
    have h := (lem_boolminB (Q := q - 1) (n := n) (by omega)
      (by apply max_le <;> omega) (by omega)).2
    simpa [show n + (q - 1) - 3 = n + q - 4 by omega,
      show q - 1 - 2 = q - 3 by omega] using h
  have hp1 : Nat.choose (n + q - 2) (q - 1) =
      Nat.choose (n + q - 3) (q - 2) + Nat.choose (n + q - 3) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 3) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    rw [show n + q - 3 + 1 = n + q - 2 by omega,
      show q - 2 + 1 = q - 1 by omega] at h
    exact h
  have hp2 : Nat.choose (n + q - 3) (q - 2) =
      Nat.choose (n + q - 4) (q - 3) + Nat.choose (n + q - 4) (q - 2) := by
    have h := Nat.choose_succ_succ (n + q - 4) (q - 3)
    simp only [Nat.succ_eq_add_one] at h
    rw [show n + q - 4 + 1 = n + q - 3 by omega,
      show q - 3 + 1 = q - 2 by omega] at h
    exact h
  have hp3 : Nat.choose (n + q - 3) (q - 1) =
      Nat.choose (n + q - 4) (q - 2) + Nat.choose (n + q - 4) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 4) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    rw [show n + q - 4 + 1 = n + q - 3 by omega,
      show q - 2 + 1 = q - 1 by omega] at h
    exact h
  have hp1Z : (Nat.choose (n + q - 2) (q - 1) : ℤ) =
      (Nat.choose (n + q - 3) (q - 2) : ℤ) +
        (Nat.choose (n + q - 3) (q - 1) : ℤ) := by exact_mod_cast hp1
  have hp2Z : (Nat.choose (n + q - 3) (q - 2) : ℤ) =
      (Nat.choose (n + q - 4) (q - 3) : ℤ) +
        (Nat.choose (n + q - 4) (q - 2) : ℤ) := by exact_mod_cast hp2
  have hp3Z : (Nat.choose (n + q - 3) (q - 1) : ℤ) =
      (Nat.choose (n + q - 4) (q - 2) : ℤ) +
        (Nat.choose (n + q - 4) (q - 1) : ℤ) := by exact_mod_cast hp3
  unfold slack delta phi boolIntervalValue
  rw [hBq, hBqm1]
  simp only [show n + (q - 1) - 2 = n + q - 3 by omega,
    show q - 1 - 1 = q - 2 by omega]
  linarith

/-- **Theorem `thm:boolinterval`**, with `(q+3)/2 = ceil((q+2)/2)`. -/
theorem thm_boolinterval {q n : ℕ} (hq : 17 ≤ q)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) :
    maxBoolF q n = slack q n ∧
      slack q n = boolIntervalValue q n ∧
      boolIntervalValue q n = boolF q n (q - 2) ∧
      maxBoolF q n = boolF q n (q - 2) ∧ BoolCondition q n := by
  have hn2 : 2 ≤ n := by omega
  have hmax : maxBoolF q n = boolF q n (q - 2) :=
    lem_boolmaxF (by omega) hn2 hnlo (by omega)
  have hslack : slack q n = boolIntervalValue q n :=
    slack_eq_boolIntervalValue hq hnlo hnhi
  have hvalue : boolIntervalValue q n = boolF q n (q - 2) :=
    (boolF_qsub2_eq_boolIntervalValue (by omega) hn2).symm
  have hnoF : noBNeg q n < maxBoolF q n :=
    (lem_boolident (by omega) hn2).2.2.2.trans_le
      (le_maxBoolF (by omega) (by omega) le_rfl)
  have hmaxslack : maxBoolF q n = slack q n := by
    rw [hmax, ← hvalue, ← hslack]
  refine ⟨hmaxslack, hslack, hvalue, hmax, ?_⟩
  unfold BoolCondition
  rw [max_eq_left (le_of_lt hnoF)]
  exact le_of_eq hmaxslack

/-- The exact integer value in `thm:boolnq1`; the denominator divides the numerator. -/
def boolPredValue (q : ℕ) : ℤ :=
  2 * (Nat.choose (2 * q - 5) (q - 3) : ℤ) / ((q : ℤ) - 1)

lemma choose_pred_symm {q : ℕ} (hq : 5 ≤ q) :
    Nat.choose (2 * q - 5) (q - 2) = Nat.choose (2 * q - 5) (q - 3) := by
  have h := Nat.choose_symm (n := 2 * q - 5) (k := q - 3) (by omega)
  rw [show 2 * q - 5 - (q - 3) = q - 2 by omega] at h
  exact h

lemma choose_pred_middle {q : ℕ} (hq : 5 ≤ q) :
    Nat.choose (2 * q - 4) (q - 2) = 2 * Nat.choose (2 * q - 5) (q - 2) := by
  have h := Nat.choose_succ_succ (2 * q - 5) (q - 3)
  simp only [Nat.succ_eq_add_one] at h
  rw [show 2 * q - 5 + 1 = 2 * q - 4 by omega,
    show q - 3 + 1 = q - 2 by omega] at h
  calc
    Nat.choose (2 * q - 4) (q - 2) =
        Nat.choose (2 * q - 5) (q - 3) + Nat.choose (2 * q - 5) (q - 2) := h
    _ = 2 * Nat.choose (2 * q - 5) (q - 2) := by
      rw [← choose_pred_symm hq]
      ring

lemma choose_pred_outer_one {q : ℕ} (hq : 5 ≤ q) :
    Nat.choose (2 * q - 3) (q - 1) =
      Nat.choose (2 * q - 4) (q - 2) + Nat.choose (2 * q - 4) (q - 1) := by
  have h := Nat.choose_succ_succ (2 * q - 4) (q - 2)
  simp only [Nat.succ_eq_add_one] at h
  rw [show 2 * q - 4 + 1 = 2 * q - 3 by omega,
    show q - 2 + 1 = q - 1 by omega] at h
  exact h

lemma choose_pred_outer_two {q : ℕ} (hq : 5 ≤ q) :
    Nat.choose (2 * q - 4) (q - 1) =
      Nat.choose (2 * q - 5) (q - 2) + Nat.choose (2 * q - 5) (q - 1) := by
  have h := Nat.choose_succ_succ (2 * q - 5) (q - 2)
  simp only [Nat.succ_eq_add_one] at h
  rw [show 2 * q - 5 + 1 = 2 * q - 4 by omega,
    show q - 2 + 1 = q - 1 by omega] at h
  exact h

lemma boolF_pred_qsub2_formula {q : ℕ} (hq : 5 ≤ q) :
    boolF q (q - 1) (q - 2) =
      2 * (Nat.choose (2 * q - 5) (q - 2) : ℤ) -
        (Nat.choose (2 * q - 4) (q - 1) : ℤ) := by
  rw [(lem_boolident (q := q) (n := q - 1) (by omega) (by omega)).1
    (q - 2) (by omega) (by omega)]
  have hqc : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hqc, show q - 1 + (q - 2) - 2 = 2 * q - 5 by omega,
    show q - 1 + q - 3 = 2 * q - 4 by omega]
  ring

lemma boolF_pred_qsub2_eq_boolPredValue {q : ℕ} (hq : 5 ≤ q) :
    boolF q (q - 1) (q - 2) = boolPredValue q := by
  rw [boolF_pred_qsub2_formula hq]
  unfold boolPredValue
  symm
  apply Int.ediv_eq_of_eq_mul_left (by
    have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    linarith)
  have hp2Z : (Nat.choose (2 * q - 4) (q - 1) : ℤ) =
      (Nat.choose (2 * q - 5) (q - 2) : ℤ) +
        (Nat.choose (2 * q - 5) (q - 1) : ℤ) := by
    exact_mod_cast choose_pred_outer_two hq
  have hsymZ : (Nat.choose (2 * q - 5) (q - 2) : ℤ) =
      (Nat.choose (2 * q - 5) (q - 3) : ℤ) := by
    exact_mod_cast choose_pred_symm hq
  have hrel := Nat.choose_succ_right_eq (2 * q - 5) (q - 2)
  rw [show q - 2 + 1 = q - 1 by omega,
    show 2 * q - 5 - (q - 2) = q - 3 by omega] at hrel
  have hrelZ : (Nat.choose (2 * q - 5) (q - 1) : ℤ) * ((q : ℤ) - 1) =
      (Nat.choose (2 * q - 5) (q - 2) : ℤ) * ((q : ℤ) - 3) := by
    have h0 : (Nat.choose (2 * q - 5) (q - 1) : ℤ) * ((q - 1 : ℕ) : ℤ) =
        (Nat.choose (2 * q - 5) (q - 2) : ℤ) * ((q - 3 : ℕ) : ℤ) := by
      exact_mod_cast hrel
    have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc3 : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rwa [hc1, hc3] at h0
  rw [hp2Z, hsymZ]
  rw [hsymZ] at hrelZ
  nlinarith

lemma maxBoolF_pred {q : ℕ} (hq : 5 ≤ q) :
    maxBoolF q (q - 1) = boolPredValue q := by
  rw [lem_boolmaxF (q := q) (n := q - 1) (by omega) (by omega) (by omega) (by omega)]
  exact boolF_pred_qsub2_eq_boolPredValue hq

lemma slack_pred_of_small {q : ℕ} (hq5 : 5 ≤ q) (hq6 : q ≤ 6) :
    slack q (q - 1) = 0 := by
  have h1 : delta q (q - 1) = 0 := by
    apply delta_eq_zero_of_criterion (by omega) (by omega)
    have hqo : q = 5 ∨ q = 6 := by omega
    rcases hqo with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h2 : delta (q - 1) (q - 1) = 0 :=
    delta_eq_zero_of_criterion (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))
  unfold slack
  rw [h1, h2]
  ring

lemma slack_pred_eq_max_sub_sq_of_seven_to_nine {q : ℕ}
    (hq7 : 7 ≤ q) (hq9 : q ≤ 9) :
    slack q (q - 1) = maxBoolF q (q - 1) - (((q - 1 : ℕ) : ℤ) ^ 2) := by
  have hs := Paper12Boolean.project_slack_eq_Slack (q := q) (n := q - 1) (by omega)
  have hm := Paper12Boolean.project_maxBoolF_eq_maxF (q := q) (n := q - 1) (by omega)
  rw [hs, hm]
  have hqo : q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases hqo with rfl | rfl | rfl <;>
    norm_num [Paper12Boolean.Slack, Paper12Boolean.Delta, Paper12Boolean.Phi,
      Paper12Boolean.Bq, Paper12Boolean.bterm, Paper12Boolean.maxF,
      Paper12Boolean.Fk, List.range_succ, Nat.choose]

lemma slack_pred_eq_max_sub_sq_of_ten {q : ℕ} (hq : 10 ≤ q) :
    slack q (q - 1) = maxBoolF q (q - 1) - (((q - 1 : ℕ) : ℤ) ^ 2) := by
  have hBq : Paper6Corrected.Bq q (q - 1) =
      2 * ((((q - 1 : ℕ) : ℤ) ^ 2) -
        (Nat.choose ((q - 1) + q - 3) (q - 2) : ℤ)) :=
    (lem_boolminB (Q := q) (n := q - 1) hq (by apply max_le <;> omega)
      (by omega)).2
  have hD : delta (q - 1) (q - 1) = 0 :=
    delta_eq_zero_of_criterion (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))
  have hp1Z : (Nat.choose (2 * q - 3) (q - 1) : ℤ) =
      (Nat.choose (2 * q - 4) (q - 2) : ℤ) +
        (Nat.choose (2 * q - 4) (q - 1) : ℤ) := by
    exact_mod_cast choose_pred_outer_one (by omega)
  have hmiddleZ : (Nat.choose (2 * q - 4) (q - 2) : ℤ) =
      2 * (Nat.choose (2 * q - 5) (q - 2) : ℤ) := by
    exact_mod_cast choose_pred_middle (by omega)
  rw [lem_boolmaxF (q := q) (n := q - 1) (by omega) (by omega) (by omega) (by omega),
    boolF_pred_qsub2_formula (by omega)]
  unfold slack
  rw [hD]
  unfold delta phi
  rw [hBq]
  simp only [show q - 1 + q - 2 = 2 * q - 3 by omega,
    show q - 1 + q - 3 = 2 * q - 4 by omega]
  linarith

lemma slack_pred_eq_max_sub_sq {q : ℕ} (hq : 7 ≤ q) :
    slack q (q - 1) = maxBoolF q (q - 1) - (((q - 1 : ℕ) : ℤ) ^ 2) := by
  by_cases hq10 : 10 ≤ q
  · exact slack_pred_eq_max_sub_sq_of_ten hq10
  · exact slack_pred_eq_max_sub_sq_of_seven_to_nine hq (by omega)

lemma thm_boolnq1_large {q : ℕ} (hq : 7 ≤ q) :
    maxBoolF q (q - 1) = boolPredValue q ∧
      slack q (q - 1) = boolPredValue q - (((q - 1 : ℕ) : ℤ) ^ 2) ∧
      maxBoolF q (q - 1) > slack q (q - 1) ∧ ¬ BoolCondition q (q - 1) := by
  have hmax : maxBoolF q (q - 1) = boolPredValue q := maxBoolF_pred (by omega)
  have hs := slack_pred_eq_max_sub_sq hq
  have hnpos : 0 < (((q - 1 : ℕ) : ℤ) ^ 2) := by
    apply pow_pos
    exact_mod_cast (show 0 < q - 1 by omega)
  have hgap : maxBoolF q (q - 1) > slack q (q - 1) := by
    rw [hs]
    linarith
  refine ⟨hmax, ?_, hgap, ?_⟩
  · rw [hs, hmax]
  · unfold BoolCondition
    exact not_le_of_gt (hgap.trans_le (le_max_left _ _))

lemma maxBoolF_five_pred : maxBoolF 5 4 = 5 := by
  have h := maxBoolF_pred (q := 5) le_rfl
  norm_num [boolPredValue] at h
  exact h

lemma maxBoolF_six_pred : maxBoolF 6 5 = 14 := by
  have h := maxBoolF_pred (q := 6) (by omega)
  norm_num [boolPredValue] at h
  exact h

/-- **Theorem `thm:boolnq1`**. The quotient is integer division, exact by
`boolF_pred_qsub2_eq_boolPredValue`. -/
theorem thm_boolnq1 :
    (∀ q : ℕ, 7 ≤ q →
      maxBoolF q (q - 1) = boolPredValue q ∧
      slack q (q - 1) = boolPredValue q - (((q - 1 : ℕ) : ℤ) ^ 2) ∧
      ¬ BoolCondition q (q - 1)) ∧
    (maxBoolF 5 4 = 5 ∧ slack 5 4 = 0 ∧ ¬ BoolCondition 5 4) ∧
    (maxBoolF 6 5 = 14 ∧ slack 6 5 = 0 ∧ ¬ BoolCondition 6 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have h := thm_boolnq1_large hq
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · have hs : slack 5 4 = 0 := by
      simpa using slack_pred_of_small (q := 5) le_rfl (by omega)
    refine ⟨maxBoolF_five_pred, hs, ?_⟩
    have hgap : maxBoolF 5 4 > slack 5 4 := by
      rw [maxBoolF_five_pred, hs]
      norm_num
    unfold BoolCondition
    exact not_le_of_gt (hgap.trans_le (le_max_left _ _))
  · have hs : slack 6 5 = 0 := by
      simpa using slack_pred_of_small (q := 6) (by omega) le_rfl
    refine ⟨maxBoolF_six_pred, hs, ?_⟩
    have hgap : maxBoolF 6 5 > slack 6 5 := by
      rw [maxBoolF_six_pred, hs]
      norm_num
    unfold BoolCondition
    exact not_le_of_gt (hgap.trans_le (le_max_left _ _))

#print axioms NumericalSemigroup.Paper12BoolClassA.thm_boolinterval
#print axioms NumericalSemigroup.Paper12BoolClassA.maxBoolF_pred
#print axioms NumericalSemigroup.Paper12BoolClassA.slack_pred_eq_max_sub_sq
#print axioms NumericalSemigroup.Paper12BoolClassA.thm_boolnq1

end NumericalSemigroup.Paper12BoolClassA
