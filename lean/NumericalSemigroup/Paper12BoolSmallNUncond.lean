import NumericalSemigroup.Paper12Boolean

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace NumericalSemigroup.Paper12BoolSmallN

open Paper12

/-- A kernel-computable maximum, with zero adjoined, of a list of integers. -/
def listMaxZero (f : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | k :: l => max (f k) (listMaxZero f l)

lemma term_le_listMaxZero {f : ℕ → ℤ} {l : List ℕ} {k : ℕ} (hk : k ∈ l) :
    f k ≤ listMaxZero f l := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · exact le_max_left _ _
    · exact (ih hk).trans (le_max_right _ _)

lemma listMaxZero_le {f : ℕ → ℤ} {l : List ℕ} {a : ℤ} (ha : 0 ≤ a)
    (h : ∀ k ∈ l, f k ≤ a) : listMaxZero f l ≤ a := by
  induction l with
  | nil => exact ha
  | cons k l ih =>
    exact max_le (h k (by simp)) (ih (fun j hj => h j (by simp [hj])))

/-- Computable form of `boolW`. -/
def boolWComp (q n : ℕ) : ℤ :=
  listMaxZero (boolWTerm q n) (List.range' 1 q)

/-- Computable form of `boolM`. -/
def boolMComp (q n : ℕ) : ℤ :=
  listMaxZero (boolMTerm q n) (List.range' 2 (q - 1))

lemma boolW_eq_comp {q n : ℕ} (hq : 1 ≤ q) : boolW q n = boolWComp q n := by
  apply le_antisymm
  · rw [boolW, dif_pos hq]
    apply Finset.sup'_le
    intro k hk
    apply term_le_listMaxZero
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hk
    apply List.mem_range'.mpr
    exact ⟨k - 1, by omega, by omega⟩
  · apply listMaxZero_le
    · rw [← show boolWTerm q n q = 0 by simp [boolWTerm]]
      exact le_boolW hq (by omega) le_rfl
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
      exact le_boolW hq (by omega) (by omega)

lemma boolM_eq_comp {q n : ℕ} (hq : 2 ≤ q) : boolM q n = boolMComp q n := by
  apply le_antisymm
  · rw [boolM, dif_pos hq]
    apply Finset.sup'_le
    intro k hk
    apply term_le_listMaxZero
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hk
    apply List.mem_range'.mpr
    exact ⟨k - 2, by omega, by omega⟩
  · apply listMaxZero_le
    · rw [← show boolMTerm q n q = 0 by simp [boolMTerm]]
      exact le_boolM (by omega) (by omega) le_rfl
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
      exact le_boolM (by omega) (by omega) (by omega)


lemma two_mul_boolC_three (k : ℕ) :
    2 * boolC 3 k = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
  unfold boolC
  rw [show 3 + k - 1 = k + 2 by omega, Nat.choose_symm_add (a := k) (b := 2)]
  have h := Nat.two_mul_choose_two (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega] at h
  have hZ : (2 : ℤ) * (Nat.choose (k + 2) 2 : ℤ) =
      ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at hZ ⊢
  linarith

lemma boolD_three (k : ℕ) : boolD 3 k = (k : ℤ) + 1 := by
  unfold boolD
  rw [show 3 + k - 2 = k + 1 by omega, Nat.choose_succ_self_right]
  norm_num

lemma two_mul_boolD_four (k : ℕ) :
    2 * boolD 4 k = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
  unfold boolD
  rw [show 4 + k - 2 = k + 2 by omega, Nat.choose_symm_add (a := k) (b := 2)]
  have h := Nat.two_mul_choose_two (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega] at h
  have hZ : (2 : ℤ) * (Nat.choose (k + 2) 2 : ℤ) =
      ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at hZ ⊢
  linarith

lemma six_mul_boolC_four (k : ℕ) :
    6 * boolC 4 k = ((k : ℤ) + 3) * ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
  unfold boolC
  rw [show 4 + k - 1 = k + 3 by omega, Nat.choose_symm_add (a := k) (b := 3)]
  have hrec := Nat.add_one_mul_choose_eq (k + 2) 2
  rw [show k + 2 + 1 = k + 3 by omega, show 2 + 1 = 3 by rfl] at hrec
  have hrec' : 3 * Nat.choose (k + 3) 3 = (k + 3) * Nat.choose (k + 2) 2 := by
    simpa [Nat.mul_comm] using hrec.symm
  have htwo := Nat.two_mul_choose_two (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega] at htwo
  have hrecZ : (3 : ℤ) * (Nat.choose (k + 3) 3 : ℤ) =
      ((k : ℤ) + 3) * (Nat.choose (k + 2) 2 : ℤ) := by
    exact_mod_cast hrec'
  have htwoZ : (2 : ℤ) * (Nat.choose (k + 2) 2 : ℤ) =
      ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
    have hZ : (2 : ℤ) * (Nat.choose (k + 2) 2 : ℤ) =
        ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast htwo
    push_cast at hZ ⊢
    linarith
  nlinarith

lemma seq_le_of_step_down {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → f (i + 1) ≤ f i) : f b ≤ f a := by
  refine Nat.le_induction (m := a) (motive := fun j _ => f j ≤ f a)
    le_rfl ?_ b hab
  intro j hj ih
  exact (h j hj).trans ih

lemma seq_lt_of_step_down {f : ℕ → ℤ} {a b : ℕ} (hab : a < b)
    (h : ∀ i, a ≤ i → f (i + 1) < f i) : f b < f a := by
  calc
    f b ≤ f (a + 1) := seq_le_of_step_down (by omega)
      (fun i hi => (h i (by omega)).le)
    _ < f a := h a le_rfl

lemma boolW_sub_prev_le_of_max {q n k : ℕ} (hq : 4 ≤ q) (hk1 : 1 ≤ k)
    (hkq : k ≤ q - 1) (hmax : boolWTerm q n k = boolW q n) :
    boolW q n - boolW (q - 1) n ≤ boolC n k - (n : ℤ) ^ 2 := by
  have hw := le_boolW (q := q - 1) (n := n) (k := k) (by omega) hk1 hkq
  have hterm : boolWTerm (q - 1) n k =
      boolWTerm q n k - (boolC n k - (n : ℤ) ^ 2) := by
    unfold boolWTerm
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hterm, hmax] at hw
  linarith

lemma maximizer_mem_three_to_pred {q n k : ℕ} (hq : 4 ≤ q)
    (h1 : boolC n 1 - (n : ℤ) ^ 2 < 0)
    (h2 : boolC n 2 - (n : ℤ) ^ 2 < 0)
    (h3 : 0 < boolC n 3 - (n : ℤ) ^ 2)
    (hk : k ∈ Finset.Icc 1 q) (hmax : boolWTerm q n k = boolW q n) :
    3 ≤ k ∧ k ≤ q - 1 := by
  have hk' := Finset.mem_Icc.mp hk
  have hWterm : 0 < boolWTerm q n 3 := by
    apply mul_pos
    · have : (3 : ℤ) < (q : ℤ) := by exact_mod_cast (show 3 < q by omega)
      simp only [Nat.cast_ofNat]
      linarith
    · exact h3
  have hWpos : 0 < boolW q n :=
    hWterm.trans_le (le_boolW (q := q) (n := n) (k := 3) (by omega) (by omega) (by omega))
  constructor
  · by_contra hnot
    have hkcase : k = 1 ∨ k = 2 := by omega
    rcases hkcase with rfl | rfl
    · have hneg : boolWTerm q n 1 < 0 := by
        apply mul_neg_of_pos_of_neg
        · have : (1 : ℤ) < (q : ℤ) := by exact_mod_cast (show 1 < q by omega)
          simp only [Nat.cast_one]
          linarith
        · exact h1
      rw [hmax] at hneg
      linarith
    · have hneg : boolWTerm q n 2 < 0 := by
        apply mul_neg_of_pos_of_neg
        · have : (2 : ℤ) < (q : ℤ) := by exact_mod_cast (show 2 < q by omega)
          simp only [Nat.cast_ofNat]
          linarith
        · exact h2
      rw [hmax] at hneg
      linarith
  · by_contra hnot
    have hkq : k = q := by omega
    subst k
    have hzero : boolWTerm q n q = 0 := by simp [boolWTerm]
    rw [hzero] at hmax
    linarith

lemma two_mul_boolWTerm_three (q k : ℕ) :
    2 * boolWTerm q 3 k = ((q : ℤ) - (k : ℤ)) *
      ((k : ℤ) ^ 2 + 3 * (k : ℤ) - 16) := by
  have hC := two_mul_boolC_three k
  unfold boolWTerm
  linear_combination ((q : ℤ) - (k : ℤ)) * hC

lemma six_mul_boolWTerm_four (q k : ℕ) :
    6 * boolWTerm q 4 k = ((q : ℤ) - (k : ℤ)) *
      ((k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 + 11 * (k : ℤ) - 90) := by
  have hC := six_mul_boolC_four k
  unfold boolWTerm
  linear_combination ((q : ℤ) - (k : ℤ)) * hC

lemma boolMTerm_three (q k : ℕ) :
    boolMTerm q 3 k = ((q : ℤ) - (k : ℤ)) * ((k : ℤ) + 1) := by
  unfold boolMTerm
  rw [boolD_three]

lemma two_mul_boolMTerm_four (q k : ℕ) :
    2 * boolMTerm q 4 k = ((q : ℤ) - (k : ℤ)) *
      (((k : ℤ) + 2) * ((k : ℤ) + 1)) := by
  have hD := two_mul_boolD_four k
  unfold boolMTerm
  linear_combination ((q : ℤ) - (k : ℤ)) * hD

lemma boolWTerm_three_step_down {q i : ℕ} (hi : 2 * q ≤ 3 * i) (hi5 : 5 ≤ i) :
    boolWTerm q 3 (i + 1) < boolWTerm q 3 i := by
  have h0 := two_mul_boolWTerm_three q i
  have h1 := two_mul_boolWTerm_three q (i + 1)
  push_cast at h1
  have hiZ : 2 * (q : ℤ) ≤ 3 * (i : ℤ) := by exact_mod_cast hi
  have hi5Z : (5 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi5
  have hprod : (i : ℤ) * (2 * (q : ℤ) - 3 * (i : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  nlinarith

lemma boolWTerm_four_step_down {q i : ℕ} (hi : 3 * q ≤ 4 * i) (hi4 : 4 ≤ i) :
    boolWTerm q 4 (i + 1) < boolWTerm q 4 i := by
  have h0 := six_mul_boolWTerm_four q i
  have h1 := six_mul_boolWTerm_four q (i + 1)
  push_cast at h1
  have hiZ : 3 * (q : ℤ) ≤ 4 * (i : ℤ) := by exact_mod_cast hi
  have hi4Z : (4 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi4
  have hprod1 : (i : ℤ) ^ 2 * (3 * (q : ℤ) - 4 * (i : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have hprod2 : 0 ≤ (i : ℤ) * (4 * (i : ℤ) - 3 * (q : ℤ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hprod3 : 0 ≤ (i : ℤ) * ((i : ℤ) - 4) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

lemma three_key_inequality {q : ℕ} (hq : 36 ≤ q) :
    let a := (2 * q + 2) / 3
    let j := q / 2
    boolC 3 a - (3 : ℤ) ^ 2 < boolMTerm q 3 j := by
  dsimp only
  set a := (2 * q + 2) / 3
  set j := q / 2
  have ha : 3 * a ≤ 2 * q + 2 := by
    dsimp [a]
    omega
  have hjlo : 2 * j ≤ q := by dsimp [j]; omega
  have hjhi : q ≤ 2 * j + 1 := by dsimp [j]; omega
  have hC := two_mul_boolC_three a
  have hM := boolMTerm_three q j
  have haQ : 3 * (a : ℚ) ≤ 2 * (q : ℚ) + 2 := by exact_mod_cast ha
  have hjloQ : 2 * (j : ℚ) ≤ (q : ℚ) := by exact_mod_cast hjlo
  have hjhiQ : (q : ℚ) ≤ 2 * (j : ℚ) + 1 := by exact_mod_cast hjhi
  have hqQ : (36 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hCQ : 2 * ((boolC 3 a : ℤ) : ℚ) =
      ((a : ℚ) + 2) * ((a : ℚ) + 1) := by exact_mod_cast hC
  have hMQ : ((boolMTerm q 3 j : ℤ) : ℚ) =
      ((q : ℚ) - (j : ℚ)) * ((j : ℚ) + 1) := by exact_mod_cast hM
  have hxB : (a : ℚ) ≤ (2 * (q : ℚ) + 2) / 3 := by linarith
  have hmono : 0 ≤ ((2 * (q : ℚ) + 2) / 3 - (a : ℚ)) *
      ((2 * (q : ℚ) + 2) / 3 + (a : ℚ) + 3) :=
    mul_nonneg (sub_nonneg.mpr hxB) (by positivity)
  have hfloor : (2 * (j : ℚ) - (q : ℚ)) *
      (2 * (j : ℚ) - (q : ℚ) + 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hqprod : 0 ≤ ((q : ℚ) - 36) * ((q : ℚ) + 70) :=
    mul_nonneg (by linarith) (by positivity)
  have hfinal : ((boolC 3 a - (3 : ℤ) ^ 2 : ℤ) : ℚ) <
      ((boolMTerm q 3 j : ℤ) : ℚ) := by
    push_cast
    nlinarith
  exact_mod_cast hfinal

lemma boolC_three_mono {k a : ℕ} (hka : k ≤ a) : boolC 3 k ≤ boolC 3 a := by
  have hk := two_mul_boolC_three k
  have ha := two_mul_boolC_three a
  have hkaZ : (k : ℤ) ≤ (a : ℤ) := by exact_mod_cast hka
  have hprod : 0 ≤ ((a : ℤ) - (k : ℤ)) * ((a : ℤ) + (k : ℤ) + 3) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma not_boolCondition_three_of_large {q : ℕ} (hq : 36 ≤ q) :
    ¬ BoolCondition q 3 := by
  let a := (2 * q + 2) / 3
  let j := q / 2
  obtain ⟨k, hk, hmax⟩ := exists_boolWTerm_eq (q := q) (n := 3) (by omega)
  have h1 : boolC 3 1 - (3 : ℤ) ^ 2 < 0 := by norm_num [boolC, Nat.choose]
  have h2 : boolC 3 2 - (3 : ℤ) ^ 2 < 0 := by norm_num [boolC, Nat.choose]
  have h3 : 0 < boolC 3 3 - (3 : ℤ) ^ 2 := by norm_num [boolC, Nat.choose]
  obtain ⟨hk3, hkq⟩ := maximizer_mem_three_to_pred (by omega) h1 h2 h3 hk hmax
  have ha5 : 5 ≤ a := by dsimp [a]; omega
  have ha2q : 2 * q ≤ 3 * a := by dsimp [a]; omega
  have ha1 : 1 ≤ a := by omega
  have haq : a ≤ q := by dsimp [a]; omega
  have hka : k ≤ a := by
    by_contra hnot
    have hlt : a < k := by omega
    have hseq : boolWTerm q 3 k < boolWTerm q 3 a :=
      seq_lt_of_step_down hlt (fun i hi =>
        boolWTerm_three_step_down (q := q) (i := i) (by omega) (by omega))
    have hle := le_boolW (q := q) (n := 3) (k := a) (by omega) ha1 haq
    rw [← hmax] at hle
    linarith
  have hW := boolW_sub_prev_le_of_max (by omega) (by omega) hkq hmax
  have hCmono : boolC 3 k ≤ boolC 3 a := boolC_three_mono hka
  have hj2 : 2 ≤ j := by dsimp [j]; omega
  have hjq : j ≤ q := by dsimp [j]; omega
  have hM := le_boolM (q := q) (n := 3) (k := j) (by omega) hj2 hjq
  have hkey : boolC 3 a - (3 : ℤ) ^ 2 < boolMTerm q 3 j := by
    simpa only [a, j] using (three_key_inequality hq)
  have hgap : boolW q 3 - boolW (q - 1) 3 < boolM q 3 := calc
    boolW q 3 - boolW (q - 1) 3 ≤ boolC 3 k - (3 : ℤ) ^ 2 := hW
    _ ≤ boolC 3 a - (3 : ℤ) ^ 2 := sub_le_sub_right hCmono _
    _ < boolMTerm q 3 j := hkey
    _ ≤ boolM q 3 := hM
  intro hcond
  have hBT := (lem_boolreduce (q := q) (n := 3) (by omega) (by omega)).2.2.mp hcond
  exact (not_lt_of_ge hBT) hgap

lemma four_key_inequality {q : ℕ} (hq : 181 ≤ q) :
    let a := (3 * q + 3) / 4
    let j := (2 * q) / 3
    boolC 4 a - (4 : ℤ) ^ 2 < boolMTerm q 4 j := by
  dsimp only
  set a := (3 * q + 3) / 4
  set j := (2 * q) / 3
  have ha : 4 * a ≤ 3 * q + 3 := by dsimp [a]; omega
  have hjlo : 3 * j ≤ 2 * q := by dsimp [j]; omega
  have hjhi : 2 * q ≤ 3 * j + 2 := by dsimp [j]; omega
  have hC := six_mul_boolC_four a
  have hM := two_mul_boolMTerm_four q j
  have haQ : 4 * (a : ℚ) ≤ 3 * (q : ℚ) + 3 := by exact_mod_cast ha
  have hjloQ : 3 * (j : ℚ) ≤ 2 * (q : ℚ) := by exact_mod_cast hjlo
  have hjhiQ : 2 * (q : ℚ) ≤ 3 * (j : ℚ) + 2 := by exact_mod_cast hjhi
  have hqQ : (181 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hCQ : 6 * ((boolC 4 a : ℤ) : ℚ) =
      ((a : ℚ) + 3) * ((a : ℚ) + 2) * ((a : ℚ) + 1) := by exact_mod_cast hC
  have hMQ : 2 * ((boolMTerm q 4 j : ℤ) : ℚ) = ((q : ℚ) - (j : ℚ)) *
      (((j : ℚ) + 2) * ((j : ℚ) + 1)) := by exact_mod_cast hM
  let U : ℚ := (3 * (q : ℚ) + 3) / 4
  let r : ℚ := 2 * (q : ℚ) - 3 * (j : ℚ)
  have hr : r = 2 * (q : ℚ) - 3 * (j : ℚ) := rfl
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr2 : r ≤ 2 := by rw [hr]; linarith
  have haU : (a : ℚ) ≤ U := by dsimp [U]; linarith
  have hmono : 0 ≤ (U - (a : ℚ)) *
      (U ^ 2 + U * (a : ℚ) + (a : ℚ) ^ 2 + 6 * (U + (a : ℚ)) + 11) :=
    mul_nonneg (sub_nonneg.mpr haU) (by positivity)
  have hPupper : (a : ℚ) ^ 3 + 6 * (a : ℚ) ^ 2 + 11 * (a : ℚ) - 90 ≤
      U ^ 3 + 6 * U ^ 2 + 11 * U - 90 := by
    nlinarith
  have hqr : 0 ≤ (q : ℚ) * (2 - r) := mul_nonneg (by positivity) (by linarith)
  have hrr : 0 ≤ r * (2 - r) := mul_nonneg hr0 (by linarith)
  have hqr2 : 0 ≤ (q : ℚ) * r * (2 - r) :=
    mul_nonneg (mul_nonneg (by positivity) hr0) (by linarith)
  have hMlower : 4 * (q : ℚ) ^ 3 / 27 + 2 * (q : ℚ) ^ 2 / 9 ≤
      2 * ((boolMTerm q 4 j : ℤ) : ℚ) := by
    rw [hMQ]
    nlinarith [sq_nonneg (q : ℚ)]
  have hqprod1 : 0 ≤ (q : ℚ) ^ 2 * ((q : ℚ) - 181) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hqprod2 : 0 ≤ ((q : ℚ) - 181) * (64 * (q : ℚ) + 2215) :=
    mul_nonneg (by linarith) (by linarith)
  have hpoly : U ^ 3 + 6 * U ^ 2 + 11 * U - 90 <
      3 * (4 * (q : ℚ) ^ 3 / 27 + 2 * (q : ℚ) ^ 2 / 9) := by
    dsimp [U]
    nlinarith
  have hfinal : ((boolC 4 a - (4 : ℤ) ^ 2 : ℤ) : ℚ) <
      ((boolMTerm q 4 j : ℤ) : ℚ) := by
    push_cast
    nlinarith
  exact_mod_cast hfinal

lemma boolC_four_mono {k a : ℕ} (hka : k ≤ a) : boolC 4 k ≤ boolC 4 a := by
  have hk := six_mul_boolC_four k
  have ha := six_mul_boolC_four a
  have hkaZ : (k : ℤ) ≤ (a : ℤ) := by exact_mod_cast hka
  have hprod : 0 ≤ ((a : ℤ) - (k : ℤ)) *
      ((a : ℤ) ^ 2 + (a : ℤ) * (k : ℤ) + (k : ℤ) ^ 2 +
        6 * ((a : ℤ) + (k : ℤ)) + 11) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma not_boolCondition_four_of_large {q : ℕ} (hq : 181 ≤ q) :
    ¬ BoolCondition q 4 := by
  let a := (3 * q + 3) / 4
  let j := (2 * q) / 3
  obtain ⟨k, hk, hmax⟩ := exists_boolWTerm_eq (q := q) (n := 4) (by omega)
  have h1 : boolC 4 1 - (4 : ℤ) ^ 2 < 0 := by norm_num [boolC, Nat.choose]
  have h2 : boolC 4 2 - (4 : ℤ) ^ 2 < 0 := by norm_num [boolC, Nat.choose]
  have h3 : 0 < boolC 4 3 - (4 : ℤ) ^ 2 := by norm_num [boolC, Nat.choose]
  obtain ⟨hk3, hkq⟩ := maximizer_mem_three_to_pred (by omega) h1 h2 h3 hk hmax
  have ha4 : 4 ≤ a := by dsimp [a]; omega
  have ha3q : 3 * q ≤ 4 * a := by dsimp [a]; omega
  have ha1 : 1 ≤ a := by omega
  have haq : a ≤ q := by dsimp [a]; omega
  have hka : k ≤ a := by
    by_contra hnot
    have hlt : a < k := by omega
    have hseq : boolWTerm q 4 k < boolWTerm q 4 a :=
      seq_lt_of_step_down hlt (fun i hi =>
        boolWTerm_four_step_down (q := q) (i := i) (by omega) (by omega))
    have hle := le_boolW (q := q) (n := 4) (k := a) (by omega) ha1 haq
    rw [← hmax] at hle
    linarith
  have hW := boolW_sub_prev_le_of_max (by omega) (by omega) hkq hmax
  have hCmono : boolC 4 k ≤ boolC 4 a := boolC_four_mono hka
  have hj2 : 2 ≤ j := by dsimp [j]; omega
  have hjq : j ≤ q := by dsimp [j]; omega
  have hM := le_boolM (q := q) (n := 4) (k := j) (by omega) hj2 hjq
  have hkey : boolC 4 a - (4 : ℤ) ^ 2 < boolMTerm q 4 j := by
    simpa only [a, j] using (four_key_inequality hq)
  have hgap : boolW q 4 - boolW (q - 1) 4 < boolM q 4 := calc
    boolW q 4 - boolW (q - 1) 4 ≤ boolC 4 k - (4 : ℤ) ^ 2 := hW
    _ ≤ boolC 4 a - (4 : ℤ) ^ 2 := sub_le_sub_right hCmono _
    _ < boolMTerm q 4 j := hkey
    _ ≤ boolM q 4 := hM
  intro hcond
  have hBT := (lem_boolreduce (q := q) (n := 4) (by omega) (by omega)).2.2.mp hcond
  exact (not_lt_of_ge hBT) hgap


/-- Exact kernel computation of all small-depth-three cases left by the tail proof. -/
theorem boolSmallThree_finite : ∀ q ∈ Finset.Icc 4 35,
    ¬ (boolMComp q 3 ≤ boolWComp q 3 - boolWComp (q - 1) 3) := by
  decide

/-- Exact kernel computation of all small-depth-four cases left by the tail proof. -/
theorem boolSmallFour_finite : ∀ q ∈ Finset.Icc 4 180,
    ¬ (boolMComp q 4 ≤ boolWComp q 4 - boolWComp (q - 1) 4) := by
  decide

lemma not_boolCondition_three_of_le_35 {q : ℕ} (hq : 4 ≤ q) (hq35 : q ≤ 35) :
    ¬ BoolCondition q 3 := by
  have hcomp := boolSmallThree_finite q (Finset.mem_Icc.mpr ⟨hq, hq35⟩)
  intro hcond
  have hBT := (lem_boolreduce (q := q) (n := 3) hq (by omega)).2.2.mp hcond
  rw [boolM_eq_comp (q := q) (n := 3) (by omega),
    boolW_eq_comp (q := q) (n := 3) (by omega),
    boolW_eq_comp (q := q - 1) (n := 3) (by omega)] at hBT
  exact hcomp hBT

lemma not_boolCondition_four_of_le_180 {q : ℕ} (hq : 4 ≤ q) (hq180 : q ≤ 180) :
    ¬ BoolCondition q 4 := by
  have hcomp := boolSmallFour_finite q (Finset.mem_Icc.mpr ⟨hq, hq180⟩)
  intro hcond
  have hBT := (lem_boolreduce (q := q) (n := 4) hq (by omega)).2.2.mp hcond
  rw [boolM_eq_comp (q := q) (n := 4) (by omega),
    boolW_eq_comp (q := q) (n := 4) (by omega),
    boolW_eq_comp (q := q - 1) (n := 4) (by omega)] at hBT
  exact hcomp hBT

/-- **Theorem `thm:boolsmalln`**.  The Boolean truncation test fails at
`n = 3` and `n = 4` for every depth `q ≥ 4`. -/
theorem thm_boolsmalln {q n : ℕ} (hq : 4 ≤ q) (hn : n = 3 ∨ n = 4) :
    ¬ BoolCondition q n := by
  rcases hn with rfl | rfl
  · by_cases htail : 36 ≤ q
    · exact not_boolCondition_three_of_large htail
    · exact not_boolCondition_three_of_le_35 hq (by omega)
  · by_cases htail : 181 ≤ q
    · exact not_boolCondition_four_of_large htail
    · exact not_boolCondition_four_of_le_180 hq (by omega)

#print axioms thm_boolsmalln

end NumericalSemigroup.Paper12BoolSmallN
