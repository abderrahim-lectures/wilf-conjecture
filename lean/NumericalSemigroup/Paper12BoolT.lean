import NumericalSemigroup.Paper12Boolean

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12BoolClassA

open Paper12

noncomputable section

/-- Rational form of the summand maximized by `boolW`. -/
def boolWQ (q n k : ℕ) : ℚ :=
  ((q : ℚ) - (k : ℚ)) * ((boolC n k : ℚ) - (n : ℚ) ^ 2)

/-- The threshold `T_k = k + h_{k+1}/d_{k+1}` from `lem:boolT`. -/
def boolTQ (n k : ℕ) : ℚ :=
  (k : ℚ) + ((boolC n (k + 1) : ℚ) - (n : ℚ) ^ 2) / (boolD n (k + 1) : ℚ)

lemma boolWQ_cast (q n k : ℕ) :
    boolWQ q n k = (boolWTerm q n k : ℚ) := by
  simp [boolWQ, boolWTerm]

lemma boolD_pos {n k : ℕ} (hn : 2 ≤ n) : 0 < boolD n k := by
  unfold boolD
  exact_mod_cast Nat.choose_pos (show k ≤ n + k - 2 by omega)

lemma boolD_ne_zeroQ {n k : ℕ} (hn : 2 ≤ n) : (boolD n k : ℚ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (boolD_pos (n := n) (k := k) hn))

/-- The exact recurrence relating `c_{k+1}` and `d_{k+1}`. -/
lemma boolC_boolD_relQ {n k : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1) * (boolC n (k + 1) : ℚ) =
      ((n : ℚ) + (k : ℚ)) * (boolD n (k + 1) : ℚ) := by
  have h := Nat.choose_mul_succ_eq (n + k - 1) (k + 1)
  have hN : n + k - 1 + 1 = n + k := by omega
  have hsub : n + k - (k + 1) = n - 1 := by omega
  rw [hN, hsub] at h
  have hC : boolC n (k + 1) = (Nat.choose (n + k) (k + 1) : ℤ) := by
    unfold boolC
    congr 2
  have hD : boolD n (k + 1) = (Nat.choose (n + k - 1) (k + 1) : ℤ) := by
    unfold boolD
    congr 2
  rw [hC, hD]
  have hZ : (Nat.choose (n + k - 1) (k + 1) : ℤ) * ((n + k : ℕ) : ℤ) =
      (Nat.choose (n + k) (k + 1) : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  have hnZ : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hnZ] at hZ
  exact_mod_cast (show ((n : ℤ) - 1) * (Nat.choose (n + k) (k + 1) : ℤ) =
      ((n : ℤ) + (k : ℤ)) * (Nat.choose (n + k - 1) (k + 1) : ℤ) by
    push_cast
    push_cast at hZ
    linear_combination -hZ)

/-- Equivalent closed formula `T_k = n(k+1)/(n-1) - n^2/d_{k+1}`. -/
lemma boolTQ_eq_closed {n k : ℕ} (hn : 2 ≤ n) :
    boolTQ n k = (n : ℚ) * ((k : ℚ) + 1) / ((n : ℚ) - 1) -
      (n : ℚ) ^ 2 / (boolD n (k + 1) : ℚ) := by
  have hm : (n : ℚ) - 1 ≠ 0 := by
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hd := boolD_ne_zeroQ (n := n) (k := k + 1) hn
  have hrel := boolC_boolD_relQ (n := n) (k := k) hn
  unfold boolTQ
  field_simp
  linear_combination hrel

/-- The one-step identity for the `W` summands. -/
lemma boolWQ_step {q n k : ℕ} (hn : 2 ≤ n) :
    boolWQ q n (k + 1) - boolWQ q n k =
      (boolD n (k + 1) : ℚ) * ((q : ℚ) - boolTQ n k) := by
  have hC := boolC_sub_pred (n := n) (k := k + 1) hn (by omega)
  rw [show k + 1 - 1 = k by omega] at hC
  have hCQ : (boolC n (k + 1) : ℚ) - (boolC n k : ℚ) = (boolD n (k + 1) : ℚ) := by
    exact_mod_cast hC
  have hd := boolD_ne_zeroQ (n := n) (k := k + 1) hn
  unfold boolWQ boolTQ
  field_simp [hd]
  push_cast
  push_cast at hCQ
  linear_combination ((q : ℚ) - (k : ℚ)) * hCQ

/-- Consecutive thresholds differ by more than one. -/
lemma boolTQ_step_gt_one {n k : ℕ} (hn : 5 ≤ n) :
    1 < boolTQ n (k + 1) - boolTQ n k := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hDpos1 : (0 : ℚ) < (boolD n (k + 1) : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := k + 1) hn2
  have hDpos2 : (0 : ℚ) < (boolD n (k + 2) : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := k + 2) hn2
  have hDlt : (boolD n (k + 1) : ℚ) < (boolD n (k + 2) : ℚ) := by
    have h := boolD_diff_posQ (n := n) (j := k + 1) hn3
    change (0 : ℚ) <
      (Nat.choose (n + (k + 2) - 2) (k + 2) : ℚ) -
        (Nat.choose (n + (k + 1) - 2) (k + 1) : ℚ) at h
    simpa [boolD] using (sub_pos.mp h)
  have hrecip : 0 < 1 / (boolD n (k + 1) : ℚ) - 1 / (boolD n (k + 2) : ℚ) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hDpos1 hDlt)
  have hdiff : boolTQ n (k + 1) - boolTQ n k =
      (n : ℚ) / ((n : ℚ) - 1) +
        (n : ℚ) ^ 2 * (1 / (boolD n (k + 1) : ℚ) - 1 / (boolD n (k + 2) : ℚ)) := by
    rw [boolTQ_eq_closed hn2, boolTQ_eq_closed hn2]
    have hm : (n : ℚ) - 1 ≠ 0 := by
      have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    have hd1 := boolD_ne_zeroQ (n := n) (k := k + 1) hn2
    have hd2 := boolD_ne_zeroQ (n := n) (k := k + 2) hn2
    push_cast
    field_simp [hm, hd1, hd2]
    ring
  have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hmpos : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have hnover : 1 < (n : ℚ) / ((n : ℚ) - 1) :=
    (lt_div_iff₀ hmpos).mpr (by linarith)
  have hprod : 0 < (n : ℚ) ^ 2 *
      (1 / (boolD n (k + 1) : ℚ) - 1 / (boolD n (k + 2) : ℚ)) :=
    mul_pos (by positivity) hrecip
  rw [hdiff]
  linarith

/-- Exact numerator identity for `d_3 = C(n+1,3)`. -/
lemma boolD_three_mul_six_Q {n : ℕ} (hn : 2 ≤ n) :
    6 * (boolD n 3 : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
  have hp := Nat.choose_succ_right_eq (n + 1) 2
  have hsub : n + 1 - 2 = n - 1 := by omega
  norm_num only [Nat.reduceAdd] at hp
  rw [hsub] at hp
  have hpQ : (Nat.choose (n + 1) 3 : ℚ) * 3 =
      (Nat.choose (n + 1) 2 : ℚ) * ((n : ℚ) - 1) := by
    have hpQ0 : (Nat.choose (n + 1) 3 : ℚ) * 3 =
        (Nat.choose (n + 1) 2 : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hpQ0
    exact hpQ0
  have ht := Nat.two_mul_choose_two (n + 1)
  have htQ : 2 * (Nat.choose (n + 1) 2 : ℚ) = ((n : ℚ) + 1) * (n : ℚ) := by
    have htQ0 : 2 * (Nat.choose (n + 1) 2 : ℚ) =
        ((n + 1 : ℕ) : ℚ) * (n : ℚ) := by exact_mod_cast ht
    push_cast at htQ0
    exact htQ0
  have hD : (boolD n 3 : ℚ) = (Nat.choose (n + 1) 3 : ℚ) := by
    unfold boolD
    norm_num
  rw [hD]
  calc
    6 * (Nat.choose (n + 1) 3 : ℚ) = 2 * ((Nat.choose (n + 1) 3 : ℚ) * 3) := by ring
    _ = 2 * ((Nat.choose (n + 1) 2 : ℚ) * ((n : ℚ) - 1)) := by rw [hpQ]
    _ = (2 * (Nat.choose (n + 1) 2 : ℚ)) * ((n : ℚ) - 1) := by ring
    _ = ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) := by rw [htQ]
    _ = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by ring

/-- The first threshold is `T_2 = 3n/(n+1)`, strictly between 2 and 3. -/
lemma boolTQ_two {n : ℕ} (hn : 5 ≤ n) :
    boolTQ n 2 = 3 * (n : ℚ) / ((n : ℚ) + 1) ∧
      2 < boolTQ n 2 ∧ boolTQ n 2 < 3 := by
  have hn2 : 2 ≤ n := by omega
  have hD6 := boolD_three_mul_six_Q (n := n) hn2
  have hDpos : (0 : ℚ) < (boolD n 3 : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := 3) hn2
  have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hformula : boolTQ n 2 = 3 * (n : ℚ) / ((n : ℚ) + 1) := by
    rw [boolTQ_eq_closed hn2]
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    have hm : (n : ℚ) - 1 ≠ 0 := by linarith
    have hp : (n : ℚ) + 1 ≠ 0 := by linarith
    have hd : (boolD n 3 : ℚ) ≠ 0 := ne_of_gt hDpos
    field_simp [hm, hp, hd]
    nlinarith [hD6]
  refine ⟨hformula, ?_, ?_⟩ <;> rw [hformula]
  · apply (lt_div_iff₀ (by linarith : (0 : ℚ) < (n : ℚ) + 1)).mpr
    linarith
  · apply (div_lt_iff₀ (by linarith : (0 : ℚ) < (n : ℚ) + 1)).mpr
    linarith

lemma boolD_step_relQ {n j : ℕ} (hn : 2 ≤ n) :
    ((j : ℚ) + 1) * (boolD n (j + 1) : ℚ) =
      ((n : ℚ) + (j : ℚ) - 1) * (boolD n j : ℚ) := by
  simpa [boolD] using boolD_relQ (n := n) (j := j) hn

lemma boolD_monoQ {n k l : ℕ} (hn : 3 ≤ n) (hkl : k ≤ l) :
    (boolD n k : ℚ) ≤ (boolD n l : ℚ) := by
  refine Nat.le_induction (m := k)
    (motive := fun t _ => (boolD n k : ℚ) ≤ (boolD n t : ℚ))
    le_rfl ?_ l hkl
  intro t hkt ih
  have h := boolD_diff_posQ (n := n) (j := t) hn
  have hstep : (boolD n t : ℚ) < (boolD n (t + 1) : ℚ) := by
    have h' : (0 : ℚ) < (boolD n (t + 1) : ℚ) - (boolD n t : ℚ) := by
      simpa [boolD] using h
    linarith
  linarith

/-- Exact product formula for `d_4`. -/
lemma boolD_four_mul_24_Q {n : ℕ} (hn : 2 ≤ n) :
    24 * (boolD n 4 : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) - 1) := by
  have hrel := boolD_step_relQ (n := n) (j := 3) hn
  have hD6 := boolD_three_mul_six_Q (n := n) hn
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hrel
  calc
    24 * (boolD n 4 : ℚ) = 6 * (4 * (boolD n 4 : ℚ)) := by ring
    _ = 6 * (((n : ℚ) + 2) * (boolD n 3 : ℚ)) := by
      convert congrArg (fun x : ℚ => 6 * x) hrel using 1 <;> ring
    _ = ((n : ℚ) + 2) * (6 * (boolD n 3 : ℚ)) := by ring
    _ = ((n : ℚ) + 2) * ((n : ℚ) * ((n : ℚ) ^ 2 - 1)) := by rw [hD6]
    _ = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) - 1) := by ring

/-- Exact product formula for `d_5`. -/
lemma boolD_five_mul_120_Q {n : ℕ} (hn : 2 ≤ n) :
    120 * (boolD n 5 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) *
      (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3)) := by
  have hrel := boolD_step_relQ (n := n) (j := 4) hn
  have hD24 := boolD_four_mul_24_Q (n := n) hn
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hrel
  calc
    120 * (boolD n 5 : ℚ) = 24 * (5 * (boolD n 5 : ℚ)) := by ring
    _ = 24 * (((n : ℚ) + 3) * (boolD n 4 : ℚ)) := by
      convert congrArg (fun x : ℚ => 24 * x) hrel using 1 <;> ring
    _ = ((n : ℚ) + 3) * (24 * (boolD n 4 : ℚ)) := by ring
    _ = ((n : ℚ) + 3) *
        ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) - 1)) := by rw [hD24]
    _ = (n : ℚ) * ((n : ℚ) - 1) *
        (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3)) := by ring

lemma boolD_four_gt_sq {n : ℕ} (hn : 5 ≤ n) : (n : ℚ) ^ 2 < (boolD n 4 : ℚ) := by
  have hD := boolD_four_mul_24_Q (n := n) (by omega)
  have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 0 ≤ ((n : ℚ) - 5) * (n : ℚ) ^ 3 :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ ((n : ℚ) - 5) * (n : ℚ) ^ 2 :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma boolD_five_gt {n : ℕ} (hn : 8 ≤ n) :
    ((n : ℚ) - 1) * (n : ℚ) ^ 2 < (boolD n 5 : ℚ) := by
  have hD := boolD_five_mul_120_Q (n := n) (by omega)
  have hnQ : (8 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 0 ≤ ((n : ℚ) - 8) * (n : ℚ) ^ 2 :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ ((n : ℚ) - 8) * (n : ℚ) :=
    mul_nonneg (by linarith) (by linarith)
  have hp : 120 * (n : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) := by
    nlinarith
  have hfac : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := mul_pos (by linarith) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hp hfac
  nlinarith

/-- The Diophantine equation arising if `T_{k-1}` were integral is impossible. -/
lemma boolT_diophantine_impossible {n k b : ℕ} (hn : 5 ≤ n) (hk : 4 ≤ k)
    (hb : b < n - 1) (hb1 : 1 ≤ b)
    (hEq : Nat.choose (n + k - 2) k * b = (n - 1) * n ^ 2) : False := by
  by_cases hk4 : k = 4
  · subst k
    have harg : n + 4 - 2 = n + 2 := by omega
    rw [harg] at hEq
    have hCQ := boolD_four_mul_24_Q (n := n) (by omega)
    have hncast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hCQ' : 24 * (Nat.choose (n + 2) 4 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) *
        ((n : ℚ) + 2) * ((n - 1 : ℕ) : ℚ) := by
      rw [hncast]
      simpa [boolD, show n + 4 - 2 = n + 2 by omega] using hCQ
    have hCN : 24 * Nat.choose (n + 2) 4 =
        n * (n + 1) * (n + 2) * (n - 1) := by exact_mod_cast hCQ'
    have hfac : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hbig : n * (n - 1) * (b * (n + 1) * (n + 2)) =
        n * (n - 1) * (24 * n) := by
      calc
        n * (n - 1) * (b * (n + 1) * (n + 2)) =
            (24 * Nat.choose (n + 2) 4) * b := by rw [hCN]; ring
        _ = 24 * (Nat.choose (n + 2) 4 * b) := by ring
        _ = 24 * ((n - 1) * n ^ 2) := by rw [hEq]
        _ = n * (n - 1) * (24 * n) := by ring
    have hEq4 : b * (n + 1) * (n + 2) = 24 * n :=
      Nat.eq_of_mul_eq_mul_left hfac hbig
    have hd1 : n + 1 ∣ 24 * n := by
      have hd : n + 1 ∣ b * (n + 1) * (n + 2) := by
        refine ⟨b * (n + 2), ?_⟩
        ring
      rwa [hEq4] at hd
    have hd2 : n + 1 ∣ 24 * (n + 1) := Nat.dvd_mul_left _ _
    have hd24 : n + 1 ∣ 24 := by
      have hd := Nat.dvd_sub hd2 hd1
      have hdiff : 24 * (n + 1) - 24 * n = 24 := by omega
      rwa [hdiff] at hd
    have hn24 : n + 1 ≤ 24 := Nat.le_of_dvd (by norm_num) hd24
    have hn23 : n ≤ 23 := by omega
    interval_cases n <;> norm_num at hEq4 <;> omega
  · have hk5 : 5 ≤ k := by omega
    by_cases hn8 : 8 ≤ n
    · have hmono := boolD_monoQ (n := n) (k := 5) (l := k) (by omega) hk5
      have hgt := boolD_five_gt (n := n) hn8
      have hbQ : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb1
      have hDnonneg : (0 : ℚ) ≤ (boolD n k : ℚ) := by
        exact le_of_lt (by exact_mod_cast boolD_pos (n := n) (k := k) (by omega))
      have hCb : (boolD n k : ℚ) ≤ (boolD n k : ℚ) * (b : ℚ) := by
        have h := mul_le_mul_of_nonneg_left hbQ hDnonneg
        simpa using h
      have hEqQ0 : (Nat.choose (n + k - 2) k : ℚ) * (b : ℚ) =
          ((n - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 := by exact_mod_cast hEq
      have hEqQ : (boolD n k : ℚ) * (b : ℚ) = ((n - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 := by
        simpa [boolD] using hEqQ0
      rw [show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by
        rw [Nat.cast_sub (by omega), Nat.cast_one]] at hEqQ
      linarith
    · have hn7 : n ≤ 7 := by omega
      interval_cases n
      · by_cases hk5' : k = 5
        · subst k
          norm_num [Nat.choose] at hEq
          omega
        · by_cases hk6 : k = 6
          · subst k
            norm_num [Nat.choose] at hEq
            omega
          · have hk7 : 7 ≤ k := by omega
            have hmono := boolD_monoQ (n := 5) (k := 7) (l := k) (by omega) hk7
            have hmonoN : Nat.choose (5 + 7 - 2) 7 ≤ Nat.choose (5 + k - 2) k := by
              change (Nat.choose (5 + 7 - 2) 7 : ℚ) ≤ (Nat.choose (5 + k - 2) k : ℚ) at hmono
              exact_mod_cast hmono
            have hCb : Nat.choose (5 + k - 2) k ≤ Nat.choose (5 + k - 2) k * b :=
              Nat.le_mul_of_pos_right _ (by omega)
            rw [hEq] at hCb
            norm_num [Nat.choose] at hmonoN hCb
            omega
      · by_cases hk5' : k = 5
        · subst k
          norm_num [Nat.choose] at hEq
          omega
        · have hk6 : 6 ≤ k := by omega
          have hmono := boolD_monoQ (n := 6) (k := 6) (l := k) (by omega) hk6
          have hmonoN : Nat.choose (6 + 6 - 2) 6 ≤ Nat.choose (6 + k - 2) k := by
            change (Nat.choose (6 + 6 - 2) 6 : ℚ) ≤ (Nat.choose (6 + k - 2) k : ℚ) at hmono
            exact_mod_cast hmono
          have hCb : Nat.choose (6 + k - 2) k ≤ Nat.choose (6 + k - 2) k * b :=
            Nat.le_mul_of_pos_right _ (by omega)
          rw [hEq] at hCb
          norm_num [Nat.choose] at hmonoN hCb
          omega
      · by_cases hk5' : k = 5
        · subst k
          norm_num [Nat.choose] at hEq
          omega
        · have hk6 : 6 ≤ k := by omega
          have hmono := boolD_monoQ (n := 7) (k := 6) (l := k) (by omega) hk6
          have hmonoN : Nat.choose (7 + 6 - 2) 6 ≤ Nat.choose (7 + k - 2) k := by
            change (Nat.choose (7 + 6 - 2) 6 : ℚ) ≤ (Nat.choose (7 + k - 2) k : ℚ) at hmono
            exact_mod_cast hmono
          have hCb : Nat.choose (7 + k - 2) k ≤ Nat.choose (7 + k - 2) k * b :=
            Nat.le_mul_of_pos_right _ (by omega)
          rw [hEq] at hCb
          norm_num [Nat.choose] at hmonoN hCb
          omega

/-- Non-integrality of every threshold `T_{k-1}`, `k ≥ 3`. -/
lemma boolTQ_pred_ne_int {n k : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k) (z : ℤ) :
    boolTQ n (k - 1) ≠ (z : ℚ) := by
  intro hz
  by_cases hk3 : k = 3
  · subst k
    norm_num only [Nat.reduceSub] at hz
    have hlo := (boolTQ_two (n := n) hn).2.1
    have hhi := (boolTQ_two (n := n) hn).2.2
    rw [hz] at hlo hhi
    have hloZ : (2 : ℤ) < z := by exact_mod_cast hlo
    have hhiZ : z < (3 : ℤ) := by exact_mod_cast hhi
    omega
  · have hk4 : 4 ≤ k := by omega
    let m := n - 1
    let a := k / m
    let b := k % m
    have hm : 0 < m := by dsimp [m]; omega
    have hnM : n = m + 1 := by dsimp [m]; omega
    have hb : b < m := by dsimp [b]; exact Nat.mod_lt _ hm
    have hkrep : a * m + b = k := by
      simpa [a, b, Nat.mul_comm] using Nat.div_add_mod k m
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hnMQ : (n : ℚ) = (m : ℚ) + 1 := by exact_mod_cast hnM
    have hkrepQ : (k : ℚ) = (a : ℚ) * (m : ℚ) + (b : ℚ) := by
      exact_mod_cast hkrep.symm
    have hclosed := boolTQ_eq_closed (n := n) (k := k - 1) (by omega)
    have hkpred : k - 1 + 1 = k := by omega
    rw [hkpred] at hclosed
    have hkpredcast : (((k - 1 : ℕ) : ℚ) + 1) = (k : ℚ) := by
      exact_mod_cast hkpred
    rw [hkpredcast] at hclosed
    have hmQdef : (m : ℚ) = (n : ℚ) - 1 := by
      dsimp [m]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hmQdef] at hclosed
    have hfrac : (n : ℚ) * (k : ℚ) / (m : ℚ) =
        (k : ℚ) + (a : ℚ) + (b : ℚ) / (m : ℚ) := by
      calc
        (n : ℚ) * (k : ℚ) / (m : ℚ) =
            (((m : ℚ) + 1) * ((a : ℚ) * (m : ℚ) + (b : ℚ))) / (m : ℚ) := by
              rw [← hnMQ, ← hkrepQ]
        _ = ((a : ℚ) * (m : ℚ) + (b : ℚ)) + (a : ℚ) + (b : ℚ) / (m : ℚ) := by
              field_simp [ne_of_gt hmQ]
              ring
        _ = (k : ℚ) + (a : ℚ) + (b : ℚ) / (m : ℚ) := by rw [hkrepQ]
    rw [hfrac] at hclosed
    have hDgt : (n : ℚ) ^ 2 < (boolD n k : ℚ) :=
      (boolD_four_gt_sq hn).trans_le (boolD_monoQ (n := n) (by omega) hk4)
    have hDpos : (0 : ℚ) < (boolD n k : ℚ) := by
      have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      nlinarith [sq_nonneg (n : ℚ)]
    have hnfrac0 : 0 < (n : ℚ) ^ 2 / (boolD n k : ℚ) := by
      apply div_pos _ hDpos
      have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      positivity
    have hnfrac1 : (n : ℚ) ^ 2 / (boolD n k : ℚ) < 1 :=
      (div_lt_one hDpos).mpr hDgt
    have hbfrac0 : 0 ≤ (b : ℚ) / (m : ℚ) := by positivity
    have hbfrac1 : (b : ℚ) / (m : ℚ) < 1 := by
      apply (div_lt_one hmQ).mpr
      exact_mod_cast hb
    have he : (b : ℚ) / (m : ℚ) - (n : ℚ) ^ 2 / (boolD n k : ℚ) =
        (z : ℚ) - (k : ℚ) - (a : ℚ) := by
      rw [hclosed] at hz
      linarith
    let e : ℤ := z - (k : ℤ) - (a : ℤ)
    have hee : (b : ℚ) / (m : ℚ) - (n : ℚ) ^ 2 / (boolD n k : ℚ) = (e : ℚ) := by
      dsimp [e]
      push_cast
      exact he
    have helo : (-1 : ℚ) < (e : ℚ) := by rw [← hee]; linarith
    have hehi : (e : ℚ) < 1 := by rw [← hee]; linarith
    have he0 : e = 0 := by
      have heloZ : (-1 : ℤ) < e := by exact_mod_cast helo
      have hehiZ : e < (1 : ℤ) := by exact_mod_cast hehi
      omega
    have hfracEq : (b : ℚ) / (m : ℚ) = (n : ℚ) ^ 2 / (boolD n k : ℚ) := by
      rw [he0] at hee
      norm_num at hee
      linarith
    have hEqQ1 : (b : ℚ) * (boolD n k : ℚ) = (n : ℚ) ^ 2 * (m : ℚ) :=
      (div_eq_div_iff (ne_of_gt hmQ) (ne_of_gt hDpos)).mp hfracEq
    have hEqQ : (Nat.choose (n + k - 2) k : ℚ) * (b : ℚ) = (m : ℚ) * (n : ℚ) ^ 2 := by
      calc
        (Nat.choose (n + k - 2) k : ℚ) * (b : ℚ) = (b : ℚ) * (boolD n k : ℚ) := by
          simp [boolD, mul_comm]
        _ = (n : ℚ) ^ 2 * (m : ℚ) := hEqQ1
        _ = (m : ℚ) * (n : ℚ) ^ 2 := by ring
    have hEqN : Nat.choose (n + k - 2) k * b = m * n ^ 2 := by exact_mod_cast hEqQ
    have hb1 : 1 ≤ b := by
      by_contra hnot
      have hb0 : b = 0 := by omega
      have hpos : 0 < m * n ^ 2 := Nat.mul_pos hm (Nat.pow_pos (by omega))
      have hzero : m * n ^ 2 = 0 := by rw [← hEqN, hb0, mul_zero]
      omega
    exact boolT_diophantine_impossible hn hk4 (by simpa [m] using hb) hb1
      (by simpa [m] using hEqN)

lemma boolC_monoQ {n k l : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkl : k ≤ l) :
    (boolC n k : ℚ) ≤ (boolC n l : ℚ) := by
  refine Nat.le_induction (m := k)
    (motive := fun t _ => (boolC n k : ℚ) ≤ (boolC n t : ℚ))
    le_rfl ?_ l hkl
  intro t hkt ih
  have hC := boolC_sub_pred (n := n) (k := t + 1) hn (by omega)
  rw [show t + 1 - 1 = t by omega] at hC
  have hD : (0 : ℚ) < (boolD n (t + 1) : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := t + 1) hn
  have hCQ : (boolC n (t + 1) : ℚ) - (boolC n t : ℚ) = (boolD n (t + 1) : ℚ) := by
    exact_mod_cast hC
  linarith

lemma boolC_three_sub_sq {n : ℕ} (hn : 5 ≤ n) :
    6 * ((boolC n 3 : ℚ) - (n : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) ∧
      (n : ℚ) ^ 2 < (boolC n 3 : ℚ) := by
  have hn2 : 2 ≤ n := by omega
  have hrel := boolC_boolD_relQ (n := n) (k := 2) hn2
  have hD6 := boolD_three_mul_six_Q (n := n) hn2
  norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hrel
  have hm : (n : ℚ) - 1 ≠ 0 := by
    have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hform : 6 * ((boolC n 3 : ℚ) - (n : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
    apply mul_left_cancel₀ hm
    linear_combination 6 * hrel + ((n : ℚ) + 2) * hD6
  refine ⟨hform, ?_⟩
  have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hp : 0 < (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  nlinarith

lemma boolC_gt_sq_of_three_le {n k : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k) :
    (n : ℚ) ^ 2 < (boolC n k : ℚ) :=
  (boolC_three_sub_sq hn).2.trans_le (boolC_monoQ (n := n) (by omega) (by omega) hk)

lemma boolTQ_pred_self_gt {n q : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q) :
    (q : ℚ) < boolTQ n (q - 1) := by
  have hn2 : 2 ≤ n := by omega
  have hC := boolC_sub_pred (n := n) (k := q) hn2 (by omega)
  have hC3 := boolC_gt_sq_of_three_le (n := n) (k := q - 1) hn (by omega)
  have hDpos : (0 : ℚ) < (boolD n q : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := q) hn2
  have hCQ : (boolC n q : ℚ) - (boolC n (q - 1) : ℚ) = (boolD n q : ℚ) := by
    exact_mod_cast hC
  have hratio : 1 < ((boolC n q : ℚ) - (n : ℚ) ^ 2) / (boolD n q : ℚ) := by
    apply (lt_div_iff₀ hDpos).mpr
    nlinarith
  have hdef : boolTQ n (q - 1) = ((q - 1 : ℕ) : ℚ) +
      ((boolC n q : ℚ) - (n : ℚ) ^ 2) / (boolD n q : ℚ) := by
    unfold boolTQ
    rw [show q - 1 + 1 = q by omega]
  rw [hdef]
  have hqcast : (((q - 1 : ℕ) : ℚ) + 1) = (q : ℚ) := by
    exact_mod_cast (show q - 1 + 1 = q by omega)
  linarith

lemma boolTQ_mono {n k l : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (hkl : k ≤ l) :
    boolTQ n k ≤ boolTQ n l := by
  refine Nat.le_induction (m := k)
    (motive := fun t _ => boolTQ n k ≤ boolTQ n t) le_rfl ?_ l hkl
  intro t hkt ih
  have hstep := boolTQ_step_gt_one (n := n) (k := t) hn
  linarith

/-- Every integer `q ≥ 4` lies in a unique threshold window. -/
lemma exists_unique_boolTQ_window {n q : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q) :
    ∃! k : ℕ, 3 ≤ k ∧ k ≤ q - 1 ∧
      boolTQ n (k - 1) < (q : ℚ) ∧ (q : ℚ) < boolTQ n k := by
  let P : ℕ → Prop := fun j => 3 ≤ j ∧ (q : ℚ) ≤ boolTQ n (j - 1)
  have hPq : P q := by
    refine ⟨by omega, ?_⟩
    exact le_of_lt (boolTQ_pred_self_gt hn hq)
  have hex : ∃ j, P j := ⟨q, hPq⟩
  let j := Nat.find hex
  have hjP : P j := Nat.find_spec hex
  have hjle : j ≤ q := Nat.find_le hPq
  have hj3 : 3 ≤ j := hjP.1
  have hjne3 : j ≠ 3 := by
    intro hj
    have hjP' := hjP.2
    rw [hj] at hjP'
    norm_num only [Nat.reduceSub] at hjP'
    have hT2 := (boolTQ_two hn).2.2
    have hqQ : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hj4 : 4 ≤ j := by omega
  have hjlt : j - 1 < j := by omega
  have hnot := Nat.find_min hex hjlt
  have hprev : boolTQ n (j - 1 - 1) < (q : ℚ) := by
    have hprevnot : ¬ ((q : ℚ) ≤ boolTQ n (j - 1 - 1)) := by
      intro hle
      exact hnot ⟨by omega, hle⟩
    exact lt_of_not_ge hprevnot
  have hne := boolTQ_pred_ne_int (n := n) (k := j) hn hj3 (q : ℤ)
  have hneQ : boolTQ n (j - 1) ≠ (q : ℚ) := by
    simpa using hne
  have hnext : (q : ℚ) < boolTQ n (j - 1) :=
    lt_of_le_of_ne hjP.2 (Ne.symm hneQ)
  refine ⟨j - 1, ⟨by omega, by omega, ?_, ?_⟩, ?_⟩
  · convert hprev using 2 <;> omega
  · exact hnext
  · intro y hy
    rcases lt_trichotomy y (j - 1) with hylt | hyeq | hylt
    · exfalso
      have hle : y ≤ j - 2 := by omega
      have hylast := boolTQ_mono (n := n) (k := y) (l := j - 2) hn (by omega) hle
      have hprev' : boolTQ n (j - 2) < (q : ℚ) := by
        convert hprev using 2 <;> omega
      linarith [hy.2.2.2]
    · exact hyeq
    · exfalso
      have hfirst := boolTQ_mono (n := n) (k := j - 1) (l := y - 1) hn (by omega) (by omega)
      linarith [hy.2.2.1]

lemma boolC_one_Q (n : ℕ) : (boolC n 1 : ℚ) = (n : ℚ) := by
  simp [boolC, Nat.choose_one_right]

lemma boolC_two_mul_Q {n : ℕ} (hn : 2 ≤ n) :
    2 * (boolC n 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
  have ht := Nat.two_mul_choose_two (n + 1)
  have htQ : 2 * (Nat.choose (n + 1) 2 : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
    have htQ0 : 2 * (Nat.choose (n + 1) 2 : ℚ) =
        ((n + 1 : ℕ) : ℚ) * ((n + 1 - 1 : ℕ) : ℚ) := by exact_mod_cast ht
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at htQ0
    push_cast at htQ0
    nlinarith
  simpa [boolC, show n + 2 - 1 = n + 1 by omega, mul_comm] using htQ

lemma boolWQ_step_pos {q n j : ℕ} (hn : 2 ≤ n) (hT : boolTQ n j < (q : ℚ)) :
    boolWQ q n j < boolWQ q n (j + 1) := by
  have hstep := boolWQ_step (q := q) (n := n) (k := j) hn
  have hD : (0 : ℚ) < (boolD n (j + 1) : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := j + 1) hn
  have hp : 0 < (boolD n (j + 1) : ℚ) * ((q : ℚ) - boolTQ n j) :=
    mul_pos hD (sub_pos.mpr hT)
  linarith

lemma boolWQ_step_neg {q n j : ℕ} (hn : 2 ≤ n) (hT : (q : ℚ) < boolTQ n j) :
    boolWQ q n (j + 1) < boolWQ q n j := by
  have hstep := boolWQ_step (q := q) (n := n) (k := j) hn
  have hD : (0 : ℚ) < (boolD n (j + 1) : ℚ) := by
    exact_mod_cast boolD_pos (n := n) (k := j + 1) hn
  have hp : (boolD n (j + 1) : ℚ) * ((q : ℚ) - boolTQ n j) < 0 :=
    mul_neg_of_pos_of_neg hD (sub_neg.mpr hT)
  linarith

/-- The window index is the unique maximizer of the integer finite maximum `boolW`. -/
theorem boolW_eq_term_of_window {n q k : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q)
    (hk3 : 3 ≤ k) (hkq : k ≤ q - 1)
    (hlo : boolTQ n (k - 1) < (q : ℚ)) (hhi : (q : ℚ) < boolTQ n k) :
    boolW q n = boolWTerm q n k ∧
      ∀ j ∈ Finset.Icc 1 q, boolWTerm q n j = boolW q n → j = k := by
  have hn2 : 2 ≤ n := by omega
  have hklt : k < q := by omega
  have hprefix : ∀ j, 3 ≤ j → j ≤ k → boolWQ q n j ≤ boolWQ q n k := by
    intro j hj3 hjk
    refine Nat.le_induction (m := j)
      (motive := fun t _ => t ≤ k → boolWQ q n j ≤ boolWQ q n t)
      (fun _ => le_rfl) ?_ k hjk le_rfl
    intro t ht ih htk
    have hT : boolTQ n t < (q : ℚ) :=
      (boolTQ_mono (n := n) (k := t) (l := k - 1) hn (by omega) (by omega)).trans_lt hlo
    exact (ih (by omega)).trans (le_of_lt (boolWQ_step_pos hn2 hT))
  have hsuffix : ∀ j, k ≤ j → j ≤ q - 1 → boolWQ q n j ≤ boolWQ q n k := by
    intro j hkj hjq
    refine Nat.le_induction (m := k)
      (motive := fun t _ => t ≤ j → boolWQ q n t ≤ boolWQ q n k)
      (fun _ => le_rfl) ?_ j hkj le_rfl
    intro t ht ih htj
    have hT : (q : ℚ) < boolTQ n t :=
      hhi.trans_le (boolTQ_mono (n := n) (k := k) (l := t) hn (by omega) ht)
    exact (le_of_lt (boolWQ_step_neg hn2 hT)).trans (ih (by omega))
  have hposk : 0 < boolWQ q n k := by
    have hCk := boolC_gt_sq_of_three_le (n := n) (k := k) hn hk3
    have hkQ : (k : ℚ) < (q : ℚ) := by exact_mod_cast hklt
    exact mul_pos (sub_pos.mpr hkQ) (sub_pos.mpr hCk)
  have hnQ : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hqQ : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hnprod : 0 < (n : ℚ) * ((n : ℚ) - 1) := mul_pos (by linarith) (by linarith)
  have hone : boolWQ q n 1 < 0 := by
    unfold boolWQ
    rw [boolC_one_Q]
    norm_num only [Nat.cast_one]
    exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  have htwo : boolWQ q n 2 < 0 := by
    have hC2 := boolC_two_mul_Q (n := n) hn2
    have hneg : (boolC n 2 : ℚ) - (n : ℚ) ^ 2 < 0 := by nlinarith
    unfold boolWQ
    norm_num only [Nat.cast_ofNat]
    exact mul_neg_of_pos_of_neg (by linarith) hneg
  have hWqq : boolWQ q n q = 0 := by simp [boolWQ]
  have hle : ∀ j, 1 ≤ j → j ≤ q → boolWQ q n j ≤ boolWQ q n k := by
    intro j hj1 hjq
    by_cases hj2 : j ≤ 2
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact le_of_lt (hone.trans hposk)
      · exact le_of_lt (htwo.trans hposk)
    · by_cases hjq1 : j ≤ q - 1
      · have hj3 : 3 ≤ j := by omega
        by_cases hjk : j ≤ k
        · exact hprefix j hj3 hjk
        · exact hsuffix j (by omega) hjq1
      · have hjeq : j = q := by omega
        subst j
        rw [hWqq]
        exact le_of_lt hposk
  have hlt : ∀ j, 1 ≤ j → j ≤ q → j ≠ k → boolWQ q n j < boolWQ q n k := by
    intro j hj1 hjq hjne
    by_cases hj2 : j ≤ 2
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact hone.trans hposk
      · exact htwo.trans hposk
    · by_cases hjq1 : j ≤ q - 1
      · have hj3 : 3 ≤ j := by omega
        rcases lt_trichotomy j k with hjk | hjk | hjk
        · have hT : boolTQ n j < (q : ℚ) :=
            (boolTQ_mono (n := n) (k := j) (l := k - 1) hn (by omega) (by omega)).trans_lt hlo
          exact (boolWQ_step_pos hn2 hT).trans_le (hprefix (j + 1) (by omega) (by omega))
        · exact (hjne hjk).elim
        · have hT : (q : ℚ) < boolTQ n (j - 1) :=
            hhi.trans_le (boolTQ_mono (n := n) (k := k) (l := j - 1) hn (by omega) (by omega))
          have hstep := boolWQ_step_neg (q := q) (n := n) (j := j - 1) hn2 hT
          rw [show j - 1 + 1 = j by omega] at hstep
          exact hstep.trans_le (hsuffix (j - 1) (by omega) (by omega))
      · have hjeq : j = q := by omega
        subst j
        rw [hWqq]
        exact hposk
  have hleZ : ∀ j, 1 ≤ j → j ≤ q → boolWTerm q n j ≤ boolWTerm q n k := by
    intro j hj1 hjq
    have h := hle j hj1 hjq
    rw [boolWQ_cast, boolWQ_cast] at h
    exact_mod_cast h
  have hW : boolW q n = boolWTerm q n k := by
    apply le_antisymm
    · obtain ⟨j, hj, hval⟩ := exists_boolWTerm_eq (q := q) (n := n) (by omega)
      have hj' := Finset.mem_Icc.mp hj
      rw [← hval]
      exact hleZ j hj'.1 hj'.2
    · exact le_boolW (q := q) (n := n) (k := k) (by omega) (by omega) (by omega)
  refine ⟨hW, ?_⟩
  intro j hj heq
  by_contra hjne
  have hj' := Finset.mem_Icc.mp hj
  have h := hlt j hj'.1 hj'.2 hjne
  rw [boolWQ_cast, boolWQ_cast] at h
  have hEqZ : boolWTerm q n j = boolWTerm q n k := heq.trans hW
  have hEqQ : (boolWTerm q n j : ℚ) = (boolWTerm q n k : ℚ) := by exact_mod_cast hEqZ
  linarith

/-- **Lemma `lem:boolT`**: thresholds and the unique exact `W(q)` maximizer. -/
theorem lem_boolT {n q : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q) :
    (∀ k : ℕ, 1 < boolTQ n (k + 1) - boolTQ n k) ∧
    boolTQ n 2 = 3 * (n : ℚ) / ((n : ℚ) + 1) ∧
      2 < boolTQ n 2 ∧ boolTQ n 2 < 3 ∧
    (∀ k : ℕ, 3 ≤ k → ∀ z : ℤ, boolTQ n (k - 1) ≠ (z : ℚ)) ∧
    (∃! k : ℕ, 3 ≤ k ∧ k ≤ q - 1 ∧
      boolTQ n (k - 1) < (q : ℚ) ∧ (q : ℚ) < boolTQ n k) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ q - 1 →
      boolTQ n (k - 1) < (q : ℚ) → (q : ℚ) < boolTQ n k →
      boolW q n = boolWTerm q n k ∧
        ∀ j ∈ Finset.Icc 1 q, boolWTerm q n j = boolW q n → j = k) := by
  refine ⟨fun k => boolTQ_step_gt_one hn, (boolTQ_two hn).1,
    (boolTQ_two hn).2.1, (boolTQ_two hn).2.2, ?_, exists_unique_boolTQ_window hn hq, ?_⟩
  · intro k hk z
    exact boolTQ_pred_ne_int hn hk z
  · intro k hk3 hkq hlo hhi
    exact boolW_eq_term_of_window hn hq hk3 hkq hlo hhi

end
end NumericalSemigroup.Paper12BoolClassA
