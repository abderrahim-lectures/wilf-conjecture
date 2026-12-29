import NumericalSemigroup.Paper12Boolean
import NumericalSemigroup.Paper12BoolT
import NumericalSemigroup.Paper12BoolSmallNUncond

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12BoolClass

open NumericalSemigroup.Paper12

noncomputable section

lemma six_mul_choose_three (N : ℕ) :
    6 * Nat.choose N 3 = N * (N - 1) * (N - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 3
  norm_num [Nat.descFactorial, Nat.factorial] at h ⊢
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.symm



lemma twentyFour_mul_choose_four (N : ℕ) :
    24 * Nat.choose N 4 = N * (N - 1) * (N - 2) * (N - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 4
  norm_num [Nat.descFactorial, Nat.factorial] at h ⊢
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.symm

lemma choose_mono_upto_half {N r s : ℕ} (hrs : r ≤ s) (hs : s ≤ N / 2) :
    Nat.choose N r ≤ Nat.choose N s := by
  refine Nat.le_induction (m := r)
    (motive := fun t _ => t ≤ N / 2 → Nat.choose N r ≤ Nat.choose N t)
    (fun _ => le_rfl) ?_ s hrs hs
  intro t hrt ih ht
  exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma boolD_mono {n j l : ℕ} (hn : 3 ≤ n) (hjl : j ≤ l) :
    boolD n j ≤ boolD n l := by
  refine Nat.le_induction (m := j)
    (motive := fun t _ => boolD n j ≤ boolD n t)
    le_rfl ?_ l hjl
  intro t ht ih
  have hQ := boolD_diff_posQ (n := n) (j := t) hn
  have hQ' : (Nat.choose (n + t - 2) t : ℚ) <
      (Nat.choose (n + (t + 1) - 2) (t + 1) : ℚ) := by linarith
  have hN : Nat.choose (n + t - 2) t < Nat.choose (n + (t + 1) - 2) (t + 1) := by
    exact_mod_cast hQ'
  have hZ : boolD n t < boolD n (t + 1) := by
    unfold boolD
    exact_mod_cast hN
  exact ih.trans hZ.le

lemma four_mul_boolD_four_gt {m : ℕ} (hm : 4 ≤ m) :
    (m : ℤ) * ((m : ℤ) + 1) ^ 2 < 4 * boolD (m + 1) 4 := by
  have h := twentyFour_mul_choose_four (m + 3)
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega] at h
  have hZ : 24 * boolD (m + 1) 4 =
      ((m : ℤ) + 3) * ((m : ℤ) + 2) * ((m : ℤ) + 1) * (m : ℤ) := by
    unfold boolD
    rw [show m + 1 + 4 - 2 = m + 3 by omega]
    exact_mod_cast h
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfac : 0 < (m : ℤ) * ((m : ℤ) + 1) *
      (((m : ℤ) + 2) * ((m : ℤ) + 3) - 6 * ((m : ℤ) + 1)) := by
    have hlast : 0 < ((m : ℤ) + 2) * ((m : ℤ) + 3) - 6 * ((m : ℤ) + 1) := by
      nlinarith
    positivity
  nlinarith

lemma boolD_four_le {n k : ℕ} (hn : 3 ≤ n) (hk : 4 ≤ k) :
    boolD n 4 ≤ boolD n k := boolD_mono hn hk

lemma large_boolD_gt {m : ℕ} (hm : 5 ≤ m) :
    (m : ℤ) * ((m : ℤ) + 1) ^ 2 < boolD (m + 1) (m + 1) := by
  have hmono : Nat.choose (2 * m) 4 ≤ Nat.choose (2 * m) (m + 1) := by
    have hsymm : Nat.choose (2 * m) (m - 1) = Nat.choose (2 * m) (m + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [← hsymm]
    apply choose_mono_upto_half (by omega)
    omega
  have hD : boolD (m + 1) (m + 1) = (Nat.choose (2 * m) (m + 1) : ℤ) := by
    unfold boolD
    congr 2
    omega
  have hmonoZ : (Nat.choose (2 * m) 4 : ℤ) ≤ boolD (m + 1) (m + 1) := by
    rw [hD]
    exact_mod_cast hmono
  have h := twentyFour_mul_choose_four (2 * m)
  rw [show 2 * m - 1 = 2 * m - 1 by rfl] at h
  have hZ : 24 * (Nat.choose (2 * m) 4 : ℤ) =
      (2 * (m : ℤ)) * (2 * (m : ℤ) - 1) * (2 * (m : ℤ) - 2) *
        (2 * (m : ℤ) - 3) := by
    have hnat : 24 * Nat.choose (2 * m) 4 =
        (2 * m) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) := h
    have hZ0 := congrArg (fun N : ℕ => (N : ℤ)) hnat
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hZ0
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub (by omega : 2 ≤ 2 * m),
      Nat.cast_sub (by omega : 3 ≤ 2 * m)] at hZ0
    convert hZ0 using 1 <;> push_cast <;> ring
  have hmZ : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hp : 0 ≤ ((m : ℤ) - 5) * (4 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 39) := by
    apply mul_nonneg (by linarith)
    positivity
  have hpoly : 24 * (m : ℤ) * ((m : ℤ) + 1) ^ 2 <
      24 * (Nat.choose (2 * m) 4 : ℤ) := by
    rw [hZ]
    nlinarith
  have hmain : (m : ℤ) * ((m : ℤ) + 1) ^ 2 < (Nat.choose (2 * m) 4 : ℤ) := by
    nlinarith
  exact hmain.trans_le hmonoZ


lemma boolD_one {n : ℕ} (hn : 2 ≤ n) : boolD n 1 = (n : ℤ) - 1 := by
  unfold boolD
  rw [show n + 1 - 2 = n - 1 by omega, Nat.choose_one_right,
    Nat.cast_sub (by omega), Nat.cast_one]

lemma two_mul_boolD_two {n : ℕ} (hn : 2 ≤ n) :
    2 * boolD n 2 = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := Nat.two_mul_choose_two n
  have hZ := congrArg (fun N : ℕ => (N : ℤ)) h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hZ
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hZ
  unfold boolD
  rw [show n + 2 - 2 = n by omega]
  convert hZ using 1 <;> ring

lemma six_mul_boolD_three {n : ℕ} (hn : 2 ≤ n) :
    6 * boolD n 3 = ((n : ℤ) + 1) * (n : ℤ) * ((n : ℤ) - 1) := by
  have h := six_mul_choose_three (n + 1)
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at h
  have hZ := congrArg (fun N : ℕ => (N : ℤ)) h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hZ
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hZ
  unfold boolD
  rw [show n + 3 - 2 = n + 1 by omega]
  convert hZ using 1 <;> push_cast <;> ring

lemma good_cond_a_zero {m b : ℕ} (hm : 4 ≤ m) (hb : 4 ≤ b) :
    (m : ℤ) * ((m : ℤ) + 1) ^ 2 < boolD (m + 1) b * (b : ℤ) := by
  have h4 := four_mul_boolD_four_gt hm
  have hd := boolD_four_le (n := m + 1) (k := b) (by omega) hb
  have hbZ : (4 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hd0 : (0 : ℤ) ≤ boolD (m + 1) b := by
    unfold boolD
    positivity
  have hchain : 4 * boolD (m + 1) 4 ≤ boolD (m + 1) b * (b : ℤ) := by
    calc
      4 * boolD (m + 1) 4 ≤ 4 * boolD (m + 1) b :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
      _ ≤ (b : ℤ) * boolD (m + 1) b :=
        mul_le_mul_of_nonneg_right hbZ hd0
      _ = boolD (m + 1) b * (b : ℤ) := by ring
  exact h4.trans_le hchain

lemma good_cond_a_pos {m a b : ℕ} (hm : 5 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (m : ℤ) * ((m : ℤ) + 1) ^ 2 <
      boolD (m + 1) (a * m + b) * (b : ℤ) := by
  have hbase := large_boolD_gt hm
  have ham : m ≤ a * m := by simpa using Nat.mul_le_mul_right m ha
  have hd : boolD (m + 1) (m + 1) ≤ boolD (m + 1) (a * m + b) :=
    boolD_mono (by omega) (by omega)
  have hd0 : (0 : ℤ) ≤ boolD (m + 1) (a * m + b) := by
    unfold boolD
    positivity
  have hbZ : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hmul : boolD (m + 1) (a * m + b) ≤
      boolD (m + 1) (a * m + b) * (b : ℤ) := by
    have hp := mul_nonneg hd0 (show (0 : ℤ) ≤ (b : ℤ) - 1 by linarith)
    nlinarith
  exact hbase.trans_le (hd.trans hmul)

lemma not_good_cond_b_le_three {m b : ℕ} (hm : 4 ≤ m) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    ¬ (m : ℤ) * ((m : ℤ) + 1) ^ 2 < boolD (m + 1) b * (b : ℤ) := by
  have h1 := boolD_one (n := m + 1) (by omega)
  have h2 := two_mul_boolD_two (n := m + 1) (by omega)
  have h3 := six_mul_boolD_three (n := m + 1) (by omega)
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  interval_cases b <;> simp only [Nat.cast_one, Nat.cast_ofNat, mul_one] at * <;>
    norm_num at * <;> nlinarith



/-- Closed rational form of the threshold `T_k` from `lem:boolT`. -/
def classTQ (n k : ℕ) : ℚ :=
  (n : ℚ) * ((k : ℚ) + 1) / ((n : ℚ) - 1) -
    (n : ℚ) ^ 2 / (boolD n (k + 1) : ℚ)

lemma boolD_posQ (n k : ℕ) (hn : 2 ≤ n) : (0 : ℚ) < (boolD n k : ℚ) := by
  have h : 0 < Nat.choose (n + k - 2) k := Nat.choose_pos (by omega)
  have hZ : (0 : ℤ) < boolD n k := by
    unfold boolD
    exact_mod_cast h
  exact_mod_cast hZ

lemma boolD_four_gt_sq {m : ℕ} (hm : 4 ≤ m) :
    ((m : ℤ) + 1) ^ 2 < boolD (m + 1) 4 := by
  have h := four_mul_boolD_four_gt hm
  have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hs : (0 : ℤ) ≤ ((m : ℤ) + 1) ^ 2 := sq_nonneg _
  have hp := mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) - 4 by linarith) hs
  nlinarith

lemma boolD_gt_sq {m k : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k) :
    ((m : ℤ) + 1) ^ 2 < boolD (m + 1) k :=
  (boolD_four_gt_sq hm).trans_le (boolD_four_le (by omega) hk)

lemma classTQ_pred_eq {m k a b : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k)
    (hkab : k = a * m + b) :
    classTQ (m + 1) (k - 1) =
      (k : ℚ) + (a : ℚ) + (b : ℚ) / (m : ℚ) -
        (((m : ℚ) + 1) ^ 2) / (boolD (m + 1) k : ℚ) := by
  have hmQ : (m : ℚ) ≠ 0 := by
    have : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hkc : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  unfold classTQ
  rw [show k - 1 + 1 = k by omega, hkc]
  have hn : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by norm_num
  have hden : (m : ℚ) + 1 - 1 = (m : ℚ) := by ring
  rw [hn, hden]
  have hkQ : (k : ℚ) = (a : ℚ) * (m : ℚ) + (b : ℚ) := by exact_mod_cast hkab
  field_simp [hmQ]
  rw [hkQ]
  ring

lemma boolSQ_pred_eq {m k : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) :
    boolSQ (m + 1) (k - 1) = (m : ℚ) * (k : ℚ) / ((m : ℚ) - 1) := by
  unfold boolSQ
  have hkc : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hkc]
  norm_num
  ring

lemma boolSQ_eq {m k : ℕ} :
    boolSQ (m + 1) k = (m : ℚ) * ((k : ℚ) + 1) / ((m : ℚ) - 1) := by
  unfold boolSQ
  norm_num
  ring

/-- The three explicit hold families in `thm:boolclass`. -/
def BoolClassFamily (q n : ℕ) : Prop :=
  (n = 5 ∧ (q = 8 ∨ q = 12)) ∨
  (6 ≤ n ∧ 5 ≤ q ∧ q ≤ n - 1) ∨
  (6 ≤ n ∧ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n - 3 ∧ 1 ≤ b ∧ b ≤ n - 2 - a ∧
    q = a * n + b + 1)

/-- The arithmetic form of a dropping maximizer in the classification proof. -/
def GoodIndex (q n k : ℕ) : Prop :=
  ∃ a b : ℕ, k = a * (n - 1) + b ∧ 1 ≤ b ∧
    ((n : ℤ) - 1) * (n : ℤ) ^ 2 < boolD n k * (b : ℤ) ∧
    a + b ≤ n - 2 ∧ q = k + a + 1

lemma family_of_goodIndex {q n k : ℕ} (hn : 5 ≤ n) (hg : GoodIndex q n k) :
    BoolClassFamily q n := by
  rcases hg with ⟨a, b, hk, hb, hcond, hsum, hq⟩
  by_cases hn5 : n = 5
  · subst n
    have ha : a ≤ 2 := by omega
    have hb3 : b ≤ 3 := by omega
    subst k
    subst q
    interval_cases a <;> interval_cases b <;>
      norm_num [BoolClassFamily, boolD, Nat.choose] at *
  · have hn6 : 6 ≤ n := by omega
    by_cases ha : a = 0
    · subst a
      have hkb : k = b := by omega
      have hb4 : 4 ≤ b := by
        by_contra hnot
        have hb3 : b ≤ 3 := by omega
        have hbad := not_good_cond_b_le_three (m := n - 1) (b := b)
          (by omega) hb hb3
        apply hbad
        rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega), Nat.cast_one]
        rw [hkb] at hcond
        convert hcond using 1 <;> ring
      refine Or.inr (Or.inl ⟨hn6, by omega, by omega⟩)
    · have ha1 : 1 ≤ a := by omega
      refine Or.inr (Or.inr ⟨hn6, a, b, ha1, by omega, hb, by omega, ?_⟩)
      have hmul : a * (n - 1) + a = a * n := by
        calc
          a * (n - 1) + a = a * ((n - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = a * n := by rw [show n - 1 + 1 = n by omega]
      omega

lemma exists_goodIndex_of_family {q n : ℕ} (hn : 5 ≤ n) (hf : BoolClassFamily q n) :
    ∃ k : ℕ, GoodIndex q n k ∧ 4 ≤ k ∧ k ≤ q - 1 := by
  rcases hf with h5 | hstrip | hab
  · rcases h5 with ⟨rfl, hq⟩
    rcases hq with rfl | rfl
    · refine ⟨6, ⟨1, 2, by norm_num, by omega, ?_, by omega, by norm_num⟩,
        by omega, by omega⟩
      norm_num [boolD, Nat.choose]
    · refine ⟨9, ⟨2, 1, by norm_num, by omega, ?_, by omega, by norm_num⟩,
        by omega, by omega⟩
      norm_num [boolD, Nat.choose]
  · rcases hstrip with ⟨hn6, hq5, hqn⟩
    refine ⟨q - 1, ⟨0, q - 1, by simp, by omega, ?_, by omega, by omega⟩,
      by omega, by omega⟩
    have h := good_cond_a_zero (m := n - 1) (b := q - 1) (by omega) (by omega)
    rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega), Nat.cast_one] at h
    convert h using 1 <;> ring
  · rcases hab with ⟨hn6, a, b, ha, haN, hb, hbN, hq⟩
    have hmul : a * (n - 1) + a = a * n := by
      calc
        a * (n - 1) + a = a * ((n - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = a * n := by rw [show n - 1 + 1 = n by omega]
    have ham : n - 1 ≤ a * (n - 1) := by
      simpa using Nat.mul_le_mul_right (n - 1) ha
    refine ⟨a * (n - 1) + b,
      ⟨a, b, rfl, hb, ?_, by omega, by omega⟩, by omega, by omega⟩
    have h := good_cond_a_pos (m := n - 1) (a := a) (b := b) (by omega) ha hb
    rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega), Nat.cast_one] at h
    convert h using 1 <;> ring



lemma classTQ_eq_boolTQ {n k : ℕ} (hn : 2 ≤ n) :
    classTQ n k = Paper12BoolClassA.boolTQ n k := by
  rw [Paper12BoolClassA.boolTQ_eq_closed hn]
  rfl

lemma boolMTerm_gt_of_boolTQ_lt {q n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hT : Paper12BoolClassA.boolTQ n (k - 1) < (q : ℚ) - 1) :
    boolC n k - (n : ℤ) ^ 2 < boolMTerm q n k := by
  have hkc : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  unfold Paper12BoolClassA.boolTQ at hT
  rw [show k - 1 + 1 = k by omega, hkc] at hT
  have hfrac : ((boolC n k : ℚ) - (n : ℚ) ^ 2) / (boolD n k : ℚ) <
      (q : ℚ) - (k : ℚ) := by linarith
  have hdpos := boolD_posQ n k hn
  have hmul := (div_lt_iff₀ hdpos).mp hfrac
  have hZ : boolC n k - (n : ℤ) ^ 2 <
      ((q : ℤ) - (k : ℤ)) * boolD n k := by exact_mod_cast hmul
  exact hZ

lemma goodIndex_of_thresholds {m q k a b : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k)
    (hkab : k = a * m + b) (hbLt : b < m)
    (hTlo : (q : ℚ) - 1 < classTQ (m + 1) (k - 1))
    (hThi : classTQ (m + 1) (k - 1) < (q : ℚ))
    (hS : boolSQ (m + 1) (k - 1) ≤ (q : ℚ)) :
    GoodIndex q (m + 1) k := by
  have hm4Q : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hmpos : (0 : ℚ) < (m : ℚ) := by linarith
  have hm1pos : (0 : ℚ) < (m : ℚ) - 1 := by linarith
  have hdpos := boolD_posQ (m + 1) k (by omega)
  have hdgtZ := boolD_gt_sq (m := m) (k := k) hm hk
  have hdgt : (((m : ℚ) + 1) ^ 2) < (boolD (m + 1) k : ℚ) := by
    exact_mod_cast hdgtZ
  have hbfrac : (b : ℚ) / (m : ℚ) < 1 := by
    apply (div_lt_one hmpos).mpr
    exact_mod_cast hbLt
  have hbfrac0 : (0 : ℚ) ≤ (b : ℚ) / (m : ℚ) := by positivity
  have hNfrac : 0 < (((m : ℚ) + 1) ^ 2) / (boolD (m + 1) k : ℚ) :=
    div_pos (by positivity) hdpos
  have hNfrac1 : (((m : ℚ) + 1) ^ 2) / (boolD (m + 1) k : ℚ) < 1 :=
    (div_lt_one hdpos).mpr hdgt
  have hT := classTQ_pred_eq hm (by omega) hkab
  rw [hT] at hTlo hThi
  have hqlo : (k : ℚ) + (a : ℚ) < (q : ℚ) + 1 := by linarith
  have hqhi : (q : ℚ) < (k : ℚ) + (a : ℚ) + 2 := by linarith
  have hqloN : k + a < q + 1 := by exact_mod_cast hqlo
  have hqhiN : q < k + a + 2 := by exact_mod_cast hqhi
  have hqcases : q = k + a ∨ q = k + a + 1 := by omega
  rw [boolSQ_pred_eq hm (by omega)] at hS
  have hmul : (m : ℚ) * (k : ℚ) ≤ (q : ℚ) * ((m : ℚ) - 1) :=
    (div_le_iff₀ hm1pos).mp hS
  have hkQ : (k : ℚ) = (a : ℚ) * (m : ℚ) + (b : ℚ) := by exact_mod_cast hkab
  rw [hkQ] at hmul
  have hq : q = k + a + 1 := by
    rcases hqcases with hq0 | hq1
    · have hq0Q : (q : ℚ) = (k : ℚ) + (a : ℚ) := by exact_mod_cast hq0
      rw [hq0Q, hkQ] at hmul
      have habposN : 0 < a + b := by
        by_contra hnot
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst a
        subst b
        norm_num at hkab
        omega
      have habpos : (0 : ℚ) < (a : ℚ) + (b : ℚ) := by exact_mod_cast habposN
      exfalso
      nlinarith
    · exact hq1
  have hqQ : (q : ℚ) = (k : ℚ) + (a : ℚ) + 1 := by exact_mod_cast hq
  have hsumQ : (a : ℚ) + (b : ℚ) ≤ (m : ℚ) - 1 := by
    rw [hqQ, hkQ] at hmul
    nlinarith
  have hsumQ' : ((a + b : ℕ) : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    exact hsumQ
  have hsum : a + b ≤ m - 1 := by exact_mod_cast hsumQ'
  have hfrac : (((m : ℚ) + 1) ^ 2) / (boolD (m + 1) k : ℚ) <
      (b : ℚ) / (m : ℚ) := by
    rw [hqQ] at hTlo
    linarith
  have hcross := (div_lt_div_iff₀ hdpos hmpos).mp hfrac
  have hcondQ : ((m : ℚ) + 1 - 1) * ((m : ℚ) + 1) ^ 2 <
      (boolD (m + 1) k : ℚ) * (b : ℚ) := by
    convert hcross using 1 <;> ring
  have hcondZ : (((m + 1 : ℕ) : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) ^ 2) <
      boolD (m + 1) k * (b : ℤ) := by exact_mod_cast hcondQ
  refine ⟨a, b, by simpa using hkab, ?_, hcondZ, by omega, hq⟩
  have hbpos : 0 < b := by
    by_contra hnot
    have hb0 : b = 0 := by omega
    subst b
    norm_num at hfrac
    linarith
  exact hbpos

lemma thresholds_of_goodIndex {m q k a b : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k)
    (hkab : k = a * m + b) (hbLt : b < m)
    (hcond : (((m + 1 : ℕ) : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) ^ 2) <
      boolD (m + 1) k * (b : ℤ))
    (hsum : a + b ≤ m - 1) (hq : q = k + a + 1) :
    ((q : ℚ) - 1 < classTQ (m + 1) (k - 1) ∧
      classTQ (m + 1) (k - 1) < (q : ℚ)) ∧
      boolSQ (m + 1) (k - 1) ≤ (q : ℚ) ∧
      (q : ℚ) ≤ boolSQ (m + 1) k := by
  have hm4Q : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hmpos : (0 : ℚ) < (m : ℚ) := by linarith
  have hm1pos : (0 : ℚ) < (m : ℚ) - 1 := by linarith
  have hdpos := boolD_posQ (m + 1) k (by omega)
  have hbfrac : (b : ℚ) / (m : ℚ) < 1 := by
    apply (div_lt_one hmpos).mpr
    exact_mod_cast hbLt
  have hbfrac0 : (0 : ℚ) ≤ (b : ℚ) / (m : ℚ) := by positivity
  have hNfrac : 0 < (((m : ℚ) + 1) ^ 2) / (boolD (m + 1) k : ℚ) :=
    div_pos (by positivity) hdpos
  have hcondQ : ((m : ℚ) + 1 - 1) * ((m : ℚ) + 1) ^ 2 <
      (boolD (m + 1) k : ℚ) * (b : ℚ) := by exact_mod_cast hcond
  have hcross : (((m : ℚ) + 1) ^ 2) * (m : ℚ) <
      (b : ℚ) * (boolD (m + 1) k : ℚ) := by
    convert hcondQ using 1 <;> ring
  have hfrac : (((m : ℚ) + 1) ^ 2) / (boolD (m + 1) k : ℚ) <
      (b : ℚ) / (m : ℚ) := (div_lt_div_iff₀ hdpos hmpos).mpr hcross
  have hT := classTQ_pred_eq hm (by omega) hkab
  have hqQ : (q : ℚ) = (k : ℚ) + (a : ℚ) + 1 := by exact_mod_cast hq
  have hTpair : (q : ℚ) - 1 < classTQ (m + 1) (k - 1) ∧
      classTQ (m + 1) (k - 1) < (q : ℚ) := by
    rw [hT, hqQ]
    constructor <;> linarith
  refine ⟨hTpair, ?_, ?_⟩
  · rw [boolSQ_pred_eq hm (by omega)]
    apply (div_le_iff₀ hm1pos).mpr
    have hkQ : (k : ℚ) = (a : ℚ) * (m : ℚ) + (b : ℚ) := by exact_mod_cast hkab
    have hsumQ' : ((a + b : ℕ) : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := by exact_mod_cast hsum
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at hsumQ'
    rw [hqQ, hkQ]
    nlinarith
  · rw [boolSQ_eq]
    apply (le_div_iff₀ hm1pos).mpr
    have hkQ : (k : ℚ) = (a : ℚ) * (m : ℚ) + (b : ℚ) := by exact_mod_cast hkab
    rw [hqQ, hkQ]
    have ha0 : (0 : ℚ) ≤ (a : ℚ) := by positivity
    have hb0 : (0 : ℚ) ≤ (b : ℚ) := by positivity
    nlinarith

lemma boolW_le {q n : ℕ} {v : ℤ} (hq : 1 ≤ q)
    (h : ∀ k ∈ Finset.Icc 1 q, boolWTerm q n k ≤ v) : boolW q n ≤ v := by
  rw [boolW, dif_pos hq]
  exact Finset.sup'_le _ _ h

lemma boolC_one (n : ℕ) : boolC n 1 = (n : ℤ) := by
  unfold boolC
  rw [show n + 1 - 1 = n by omega, Nat.choose_one_right]

lemma two_mul_boolC_two (n : ℕ) :
    2 * boolC n 2 = (n : ℤ) * ((n : ℤ) + 1) := by
  have h := Nat.two_mul_choose_two (n + 1)
  have h' : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
    simpa [Nat.add_sub_cancel, Nat.mul_comm] using h
  unfold boolC
  rw [show n + 2 - 1 = n + 1 by omega]
  exact_mod_cast h'

lemma six_mul_boolC_three_sub_sq {n : ℕ} (hn : 2 ≤ n) :
    6 * (boolC n 3 - (n : ℤ) ^ 2) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  have h := six_mul_choose_three (n + 2)
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h
  have hnat : 6 * Nat.choose (n + 2) 3 = (n + 2) * (n + 1) * n := h
  have hz : 6 * (boolC n 3 : ℤ) =
      ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) := by
    unfold boolC
    rw [show n + 3 - 1 = n + 2 by omega]
    exact_mod_cast hnat
  nlinarith

lemma boolC_two_lt_sq {n : ℕ} (hn : 2 ≤ n) :
    boolC n 2 < (n : ℤ) ^ 2 := by
  have h := two_mul_boolC_two n
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  nlinarith

lemma boolC_three_sub_sq_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < boolC n 3 - (n : ℤ) ^ 2 := by
  have h := six_mul_boolC_three_sub_sq (by omega : 2 ≤ n)
  have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by linarith
  have hn2 : (0 : ℤ) < (n : ℤ) - 2 := by linarith
  have hn0 : (0 : ℤ) < (n : ℤ) := by linarith
  have hp : 0 < (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) :=
    mul_pos (mul_pos hn0 hn1) hn2
  nlinarith

lemma boolW_three_eq_zero {n : ℕ} (hn : 5 ≤ n) : boolW 3 n = 0 := by
  apply le_antisymm
  · apply boolW_le (by omega)
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
    interval_cases k
    · norm_num [boolWTerm]
      rw [boolC_one]
      have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      simp [boolWTerm]
      nlinarith
    · have h2 := boolC_two_lt_sq (n := n) (by omega)
      norm_num [boolWTerm]
      nlinarith
    · norm_num [boolWTerm]
  · have h := le_boolW (q := 3) (n := n) (k := 3) (by omega) (by omega) (by omega)
    simpa [boolWTerm] using h

lemma boolW_four_eq {n : ℕ} (hn : 5 ≤ n) :
    boolW 4 n = boolC n 3 - (n : ℤ) ^ 2 := by
  have h3 := boolC_three_sub_sq_pos hn
  apply le_antisymm
  · apply boolW_le (by omega)
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
    interval_cases k
    · norm_num [boolWTerm]
      rw [boolC_one]
      have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      simp [boolWTerm]
      nlinarith
    · have h2 := boolC_two_lt_sq (n := n) (by omega)
      norm_num [boolWTerm]
      nlinarith
    · norm_num [boolWTerm]
    · norm_num [boolWTerm]
      linarith
  · have h := le_boolW (q := 4) (n := n) (k := 3) (by omega) (by omega) (by omega)
    simpa [boolWTerm] using h


lemma boolW_eq_of_window {q n k : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q)
    (hk3 : 3 ≤ k) (hkq : k ≤ q - 1)
    (hlo : Paper12BoolClassA.boolTQ n (k - 1) < (q : ℚ))
    (hhi : (q : ℚ) < Paper12BoolClassA.boolTQ n k) :
    boolW q n = boolWTerm q n k := by
  have hkpos : 0 < boolWTerm q n k := by
    unfold boolWTerm
    have hklt : k < q := by omega
    have hkltZ : (k : ℤ) < (q : ℤ) := by exact_mod_cast hklt
    have hcoef : (0 : ℤ) < (q : ℤ) - (k : ℤ) := by linarith
    have hCQ := Paper12BoolClassA.boolC_gt_sq_of_three_le (n := n) (k := k) hn hk3
    have hCZ : (n : ℤ) ^ 2 < boolC n k := by exact_mod_cast hCQ
    exact mul_pos hcoef (sub_pos.mpr hCZ)
  have hprefix : ∀ j, 3 ≤ j → j ≤ k →
      Paper12BoolClassA.boolWQ q n j ≤ Paper12BoolClassA.boolWQ q n k := by
    intro j hj3 hjk
    refine Nat.le_induction (m := j)
      (motive := fun t _ => t ≤ k → Paper12BoolClassA.boolWQ q n j ≤
        Paper12BoolClassA.boolWQ q n t)
      (fun _ => le_rfl) ?_ k hjk le_rfl
    intro t ht ih htle
    have hmono := Paper12BoolClassA.boolTQ_mono (n := n) (k := t) (l := k - 1)
      hn (by omega) (by omega)
    have hstep := Paper12BoolClassA.boolWQ_step (q := q) (n := n) (k := t) (by omega)
    have hdpos := Paper12BoolClassA.boolD_pos (n := n) (k := t + 1) (by omega)
    have hdposQ : (0 : ℚ) < (boolD n (t + 1) : ℚ) := by exact_mod_cast hdpos
    have hsign : 0 ≤ (q : ℚ) - Paper12BoolClassA.boolTQ n t := by linarith
    have hp := mul_nonneg (le_of_lt hdposQ) hsign
    exact (ih (by omega)).trans (by linarith)
  have hsuffix : ∀ j, k ≤ j → j ≤ q - 1 →
      Paper12BoolClassA.boolWQ q n j ≤ Paper12BoolClassA.boolWQ q n k := by
    intro j hkj hjq
    refine Nat.le_induction (m := k)
      (motive := fun t _ => t ≤ q - 1 → Paper12BoolClassA.boolWQ q n t ≤
        Paper12BoolClassA.boolWQ q n k)
      (fun _ => le_rfl) ?_ j hkj hjq
    intro t ht ih htq
    have hmono := Paper12BoolClassA.boolTQ_mono (n := n) (k := k) (l := t)
      hn (by omega) (by omega)
    have hstep := Paper12BoolClassA.boolWQ_step (q := q) (n := n) (k := t) (by omega)
    have hdpos := Paper12BoolClassA.boolD_pos (n := n) (k := t + 1) (by omega)
    have hdposQ : (0 : ℚ) < (boolD n (t + 1) : ℚ) := by exact_mod_cast hdpos
    have hsign : (q : ℚ) - Paper12BoolClassA.boolTQ n t ≤ 0 := by linarith
    have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdposQ) hsign
    exact (show Paper12BoolClassA.boolWQ q n (t + 1) ≤
      Paper12BoolClassA.boolWQ q n t by linarith).trans (ih (by omega))
  apply le_antisymm
  · apply boolW_le (by omega)
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    by_cases hj3 : 3 ≤ j
    · by_cases hjq1 : j ≤ q - 1
      · have hleQ : Paper12BoolClassA.boolWQ q n j ≤
            Paper12BoolClassA.boolWQ q n k := by
          by_cases hjk : j ≤ k
          · exact hprefix j hj3 hjk
          · exact hsuffix j (by omega) hjq1
        rw [Paper12BoolClassA.boolWQ_cast, Paper12BoolClassA.boolWQ_cast] at hleQ
        exact_mod_cast hleQ
      · have hjeq : j = q := by omega
        subst j
        simpa [boolWTerm] using hkpos.le
    · have hj12 : j = 1 ∨ j = 2 := by omega
      rcases hj12 with rfl | rfl
      · have hneg : boolC n 1 - (n : ℤ) ^ 2 ≤ 0 := by
          rw [boolC_one]
          have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
          nlinarith
        have hcoef : (0 : ℤ) ≤ (q : ℤ) - 1 := by
          have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
          linarith
        have hp := mul_nonpos_of_nonneg_of_nonpos hcoef hneg
        have hle : boolWTerm q n 1 ≤ 0 := by simpa [boolWTerm] using hp
        exact hle.trans hkpos.le
      · have hneg : boolC n 2 - (n : ℤ) ^ 2 ≤ 0 :=
          le_of_lt (sub_neg.mpr (boolC_two_lt_sq (n := n) (by omega)))
        have hcoef : (0 : ℤ) ≤ (q : ℤ) - 2 := by
          have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
          linarith
        have hp := mul_nonpos_of_nonneg_of_nonpos hcoef hneg
        have hle : boolWTerm q n 2 ≤ 0 := by simpa [boolWTerm] using hp
        exact hle.trans hkpos.le
  · exact le_boolW (by omega) (by omega) (by omega)


lemma boolW_prev_same_or_drop {q n k : ℕ} (hn : 5 ≤ n) (hq : 5 ≤ q)
    (hk3 : 3 ≤ k) (hkq : k ≤ q - 1)
    (hlo : Paper12BoolClassA.boolTQ n (k - 1) < (q : ℚ))
    (hhi : (q : ℚ) < Paper12BoolClassA.boolTQ n k) :
    (boolW (q - 1) n = boolWTerm (q - 1) n k ∧
        Paper12BoolClassA.boolTQ n (k - 1) < (q : ℚ) - 1) ∨
      (boolW (q - 1) n = boolWTerm (q - 1) n (k - 1) ∧
        (q : ℚ) - 1 < Paper12BoolClassA.boolTQ n (k - 1) ∧ 4 ≤ k) := by
  have hqcast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  by_cases hprev : Paper12BoolClassA.boolTQ n (k - 1) < (q : ℚ) - 1
  · have hkq2 : k ≤ q - 2 := by
      by_contra hnot
      have hk : k = q - 1 := by omega
      subst k
      have hself := Paper12BoolClassA.boolTQ_pred_self_gt (n := n) (q := q - 1)
        hn (by omega)
      rw [hqcast] at hself
      linarith
    have hW := boolW_eq_of_window (q := q - 1) (n := n) (k := k) hn (by omega)
      hk3 (by omega) (by rwa [hqcast]) (by rw [hqcast]; linarith)
    exact Or.inl ⟨hW, hprev⟩
  · have hge : (q : ℚ) - 1 ≤ Paper12BoolClassA.boolTQ n (k - 1) :=
      le_of_not_gt hprev
    have hne := Paper12BoolClassA.boolTQ_pred_ne_int (n := n) (k := k) hn hk3
      ((q : ℤ) - 1)
    have hne' : Paper12BoolClassA.boolTQ n (k - 1) ≠ (q : ℚ) - 1 := by
      convert hne using 1 <;> push_cast <;> ring
    have hgt : (q : ℚ) - 1 < Paper12BoolClassA.boolTQ n (k - 1) :=
      lt_of_le_of_ne hge (Ne.symm hne')
    have hk4 : 4 ≤ k := by
      by_contra hnot
      have hk : k = 3 := by omega
      subst k
      have hT2 := (Paper12BoolClassA.boolTQ_two (n := n) hn).2.2
      norm_num only [Nat.reduceSub] at hge hT2
      have hqQ : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      linarith
    have hstep := Paper12BoolClassA.boolTQ_step_gt_one (n := n) (k := k - 2) hn
    rw [show k - 2 + 1 = k - 1 by omega] at hstep
    have hlower : Paper12BoolClassA.boolTQ n ((k - 1) - 1) < (q : ℚ) - 1 := by
      rw [show k - 1 - 1 = k - 2 by omega]
      linarith
    have hW := boolW_eq_of_window (q := q - 1) (n := n) (k := k - 1) hn (by omega)
      (by omega) (by omega) (by rwa [hqcast]) (by rwa [hqcast])
    exact Or.inr ⟨hW, hgt, hk4⟩

lemma boolC_three_sub_sq_lt_boolD {n : ℕ} (hn : 5 ≤ n) :
    boolC n 3 - (n : ℤ) ^ 2 < boolD n 3 := by
  have hc := boolC_sub_pred (n := n) (k := 3) (by omega) (by omega)
  norm_num at hc
  have h2 := boolC_two_lt_sq (n := n) (by omega)
  linarith


lemma boolAQ_eq_cast_boolMTerm (q n j : ℕ) :
    boolAQ q n j = (boolMTerm q n j : ℚ) := by
  unfold boolAQ boolMTerm boolD
  push_cast
  rfl

lemma boolM_eq_term_iff {q n k : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q)
    (hk3 : 3 ≤ k) (hkq : k ≤ q - 1) :
    boolM q n = boolMTerm q n k ↔
      boolSQ n (k - 1) ≤ (q : ℚ) ∧ (q : ℚ) ≤ boolSQ n k := by
  constructor
  · intro hEq
    apply ((lem_boolS hn hq).2 k hk3 hkq).mp
    intro j hj2 hjq
    rw [boolAQ_eq_cast_boolMTerm, boolAQ_eq_cast_boolMTerm]
    have hle := le_boolM (q := q) (n := n) (k := j) (by omega) hj2 hjq
    rw [hEq] at hle
    exact_mod_cast hle
  · intro hS
    have hmax := ((lem_boolS hn hq).2 k hk3 hkq).mpr hS
    apply le_antisymm
    · obtain ⟨j, hj, hval⟩ := exists_boolMTerm_eq (q := q) (n := n) (by omega)
      have hj' := Finset.mem_Icc.mp hj
      have hleQ := hmax j hj'.1 hj'.2
      rw [boolAQ_eq_cast_boolMTerm, boolAQ_eq_cast_boolMTerm] at hleQ
      have hle : boolMTerm q n j ≤ boolMTerm q n k := by exact_mod_cast hleQ
      rw [hval] at hle
      exact hle
    · exact le_boolM (by omega) (by omega) (by omega)

lemma boolW_same_max_gap {q n k : ℕ} (hq : 4 ≤ q) (hk : k ≤ q - 1)
    (hWq : boolW q n = boolWTerm q n k)
    (hWprev : boolW (q - 1) n = boolWTerm (q - 1) n k) :
    boolW q n - boolW (q - 1) n = boolC n k - (n : ℤ) ^ 2 := by
  rw [hWq, hWprev]
  unfold boolWTerm
  have hqc : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hqc]
  ring

lemma boolW_drop_max_gap {q n k : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q)
    (hk1 : 1 ≤ k) (hkq : k ≤ q)
    (hWq : boolW q n = boolWTerm q n k)
    (hWprev : boolW (q - 1) n = boolWTerm (q - 1) n (k - 1)) :
    boolW q n - boolW (q - 1) n = boolMTerm q n k := by
  rw [hWq, hWprev]
  have hC := boolC_sub_pred (n := n) (k := k) hn hk1
  unfold boolWTerm boolMTerm
  have hqc : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hqc, hkc]
  linear_combination ((q : ℤ) - (k : ℤ)) * hC

lemma not_boolCondition_of_same_max {q n k : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 1)
    (hWq : boolW q n = boolWTerm q n k)
    (hWprev : boolW (q - 1) n = boolWTerm (q - 1) n k)
    (hgt : boolC n k - (n : ℤ) ^ 2 < boolMTerm q n k) : ¬ BoolCondition q n := by
  rw [(lem_boolreduce hq hn).2.2]
  rw [boolW_same_max_gap hq hkq hWq hWprev]
  have hM := le_boolM (q := q) (n := n) (k := k) (by omega) hk2 (by omega)
  linarith

lemma boolCondition_iff_boolM_eq_of_drop_max {q n k : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q)
    (hk2 : 2 ≤ k) (hkq : k ≤ q)
    (hWq : boolW q n = boolWTerm q n k)
    (hWprev : boolW (q - 1) n = boolWTerm (q - 1) n (k - 1)) :
    BoolCondition q n ↔ boolM q n = boolMTerm q n k := by
  rw [(lem_boolreduce hq hn).2.2, boolW_drop_max_gap hn hq (by omega) hkq hWq hWprev]
  have hM := le_boolM (q := q) (n := n) (k := k) (by omega) hk2 hkq
  constructor <;> intro h <;> linarith


theorem boolCondition_iff_family_of_q_ge_five {q n : ℕ} (hn : 5 ≤ n) (hq : 5 ≤ q) :
    BoolCondition q n ↔ BoolClassFamily q n := by
  constructor
  · intro hbc
    obtain ⟨k, hk, _⟩ := Paper12BoolClassA.exists_unique_boolTQ_window (q := q) (n := n) hn (by omega)
    rcases hk with ⟨hk3, hkq, hlo, hhi⟩
    have hWq := boolW_eq_of_window hn (by omega) hk3 hkq hlo hhi
    rcases boolW_prev_same_or_drop hn hq hk3 hkq hlo hhi with
      ⟨hWprev, hTprev⟩ | ⟨hWprev, hTprev, hk4⟩
    · have hgt := boolMTerm_gt_of_boolTQ_lt (q := q) (n := n) (k := k)
        (by omega) (by omega) hTprev
      exact (not_boolCondition_of_same_max (q := q) (n := n) (k := k)
        (by omega) (by omega) (by omega) hkq hWq hWprev hgt hbc).elim
    · have hMeq := (boolCondition_iff_boolM_eq_of_drop_max (q := q) (n := n) (k := k)
        (by omega) (by omega) (by omega) (by omega) hWq hWprev).mp hbc
      have hS := (boolM_eq_term_iff hn (by omega) hk3 hkq).mp hMeq
      let m := n - 1
      let a := k / m
      let b := k % m
      have hm : 4 ≤ m := by dsimp [m]; omega
      have hnM : n = m + 1 := by dsimp [m]; omega
      have hbLt : b < m := by dsimp [b]; exact Nat.mod_lt _ (by omega)
      have hkab0 : a * m + b = k := by
        simpa [a, b, Nat.mul_comm] using Nat.div_add_mod k m
      have hkab : k = a * m + b := hkab0.symm
      have hg : GoodIndex q (m + 1) k := by
        apply goodIndex_of_thresholds hm hk4 hkab hbLt
        · rw [← hnM, classTQ_eq_boolTQ (by omega)]
          exact hTprev
        · rw [← hnM, classTQ_eq_boolTQ (by omega)]
          exact hlo
        · rw [← hnM]
          exact hS.1
      apply family_of_goodIndex hn
      rw [hnM]
      exact hg
  · intro hf
    obtain ⟨k, hg, hk4, hkq⟩ := exists_goodIndex_of_family hn hf
    rcases hg with ⟨a, b, hkab0, hb, hcond, hsum, hq⟩
    let m := n - 1
    have hm : 4 ≤ m := by dsimp [m]; omega
    have hnM : n = m + 1 := by dsimp [m]; omega
    have hkab : k = a * m + b := by simpa [m] using hkab0
    have hbLt : b < m := by dsimp [m]; omega
    have hcondM : (((m + 1 : ℕ) : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) ^ 2) <
        boolD (m + 1) k * (b : ℤ) := by rw [← hnM]; exact hcond
    have hsumM : a + b ≤ m - 1 := by simpa [m, Nat.sub_sub] using hsum
    have hthr := thresholds_of_goodIndex hm hk4 hkab hbLt hcondM hsumM hq
    have hTlo : (q : ℚ) - 1 < Paper12BoolClassA.boolTQ n (k - 1) := by
      have h := hthr.1.1
      rw [← hnM, classTQ_eq_boolTQ (by omega)] at h
      exact h
    have hThi : Paper12BoolClassA.boolTQ n (k - 1) < (q : ℚ) := by
      have h := hthr.1.2
      rw [← hnM, classTQ_eq_boolTQ (by omega)] at h
      exact h
    have hS : boolSQ n (k - 1) ≤ (q : ℚ) ∧ (q : ℚ) ≤ boolSQ n k := by
      rw [hnM]
      exact hthr.2
    have hstep := Paper12BoolClassA.boolTQ_step_gt_one (n := n) (k := k - 1) hn
    rw [show k - 1 + 1 = k by omega] at hstep
    have hhi : (q : ℚ) < Paper12BoolClassA.boolTQ n k := by linarith
    have hWq := boolW_eq_of_window hn (by omega) (by omega) hkq hThi hhi
    have hstepPrev := Paper12BoolClassA.boolTQ_step_gt_one (n := n) (k := k - 2) hn
    rw [show k - 2 + 1 = k - 1 by omega] at hstepPrev
    have hqcast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hprevlo : Paper12BoolClassA.boolTQ n ((k - 1) - 1) < ((q - 1 : ℕ) : ℚ) := by
      rw [hqcast, show k - 1 - 1 = k - 2 by omega]
      linarith
    have hprevhi : ((q - 1 : ℕ) : ℚ) < Paper12BoolClassA.boolTQ n (k - 1) := by
      rw [hqcast]
      exact hTlo
    have hWprev := boolW_eq_of_window (q := q - 1) (n := n) (k := k - 1)
      hn (by omega) (by omega) (by omega) hprevlo hprevhi
    apply (boolCondition_iff_boolM_eq_of_drop_max (q := q) (n := n) (k := k)
      (by omega) (by omega) (by omega) (by omega) hWq hWprev).mpr
    exact (boolM_eq_term_iff hn (by omega) (by omega) hkq).mpr hS


lemma five_le_of_family {q n : ℕ} (hf : BoolClassFamily q n) : 5 ≤ q := by
  rcases hf with h5 | hstrip | hab
  · rcases h5 with ⟨hn, hq⟩
    omega
  · exact hstrip.2.1
  · rcases hab with ⟨hn, a, b, ha, haN, hb, hbN, hq⟩
    have han : n ≤ a * n := by simpa using Nat.mul_le_mul_right n ha
    omega

/-- The `q = 4` clause of `thm:boolclass`. -/
theorem not_boolCondition_four {n : ℕ} (hn : 5 ≤ n) : ¬ BoolCondition 4 n := by
  rw [lem_boolreduce (by omega) (by omega) |>.2.2]
  have hM : boolD n 3 ≤ boolM 4 n := by
    have h := le_boolM (q := 4) (n := n) (k := 3) (by omega) (by omega) (by omega)
    simpa [boolMTerm] using h
  rw [boolW_four_eq hn, boolW_three_eq_zero hn]
  have hlt := boolC_three_sub_sq_lt_boolD hn
  linarith


/-- **Theorem `thm:boolclass`**: the complete hold-set classification. -/
theorem thm_boolclass {q n : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q) :
    BoolCondition q n ↔ BoolClassFamily q n := by
  by_cases hq5 : 5 ≤ q
  · exact boolCondition_iff_family_of_q_ge_five hn hq5
  · have hq4 : q = 4 := by omega
    subst q
    constructor
    · intro hbc
      exact (not_boolCondition_four hn hbc).elim
    · intro hf
      have h := five_le_of_family hf
      omega

lemma maxBoolF_eq_slack_of_hold {q n : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q)
    (hbc : BoolCondition q n) : maxBoolF q n = slack q n := by
  by_cases hq5 : 5 ≤ q
  · obtain ⟨k, hk, _⟩ := Paper12BoolClassA.exists_unique_boolTQ_window
      (q := q) (n := n) hn (by omega)
    rcases hk with ⟨hk3, hkq, hlo, hhi⟩
    have hWq := boolW_eq_of_window hn (by omega) hk3 hkq hlo hhi
    rcases boolW_prev_same_or_drop hn hq5 hk3 hkq hlo hhi with
      ⟨hWprev, hTprev⟩ | ⟨hWprev, hTprev, hk4⟩
    · have hgt := boolMTerm_gt_of_boolTQ_lt (q := q) (n := n) (k := k)
        (by omega) (by omega) hTprev
      exact (not_boolCondition_of_same_max (q := q) (n := n) (k := k)
        (by omega) (by omega) (by omega) hkq hWq hWprev hgt hbc).elim
    · have hMeq := (boolCondition_iff_boolM_eq_of_drop_max (q := q) (n := n) (k := k)
        (by omega) (by omega) (by omega) (by omega) hWq hWprev).mp hbc
      rw [maxBoolF_eq_boolM_sub (by omega) (by omega),
        slack_eq_boolW_sub (by omega) (by omega),
        boolW_drop_max_gap (by omega) (by omega) (by omega) (by omega) hWq hWprev,
        hMeq]
  · have hq4 : q = 4 := by omega
    subst q
    exact (not_boolCondition_four hn hbc).elim

lemma family_le_threshold {q n : ℕ} (hn : 5 ≤ n) (hf : BoolClassFamily q n) :
    q ≤ (n - 1) * (n - 2) := by
  by_cases hn5 : n = 5
  · subst n
    rcases hf with h5 | hstrip | hab
    · rcases h5 with ⟨hn, hq⟩
      norm_num at hq ⊢
      omega
    · norm_num at hstrip
    · norm_num at hab
  · have hn6 : 6 ≤ n := by omega
    obtain ⟨k, hg, hk4, hkq⟩ := exists_goodIndex_of_family hn hf
    rcases hg with ⟨a, b, hkab, hb, hcond, hsum, hq⟩
    let m := n - 1
    have hm : 5 ≤ m := by dsimp [m]; omega
    have hkab' : k = a * m + b := by simpa [m] using hkab
    have hsum' : a + b ≤ m - 1 := by simpa [m, Nat.sub_sub] using hsum
    have ha : a + 1 ≤ m - 1 := by omega
    have hqle : q ≤ m * (a + 1) := by
      rw [hq, hkab']
      have hma : m * (a + 1) = a * m + m := by ring
      rw [hma]
      omega
    have hmul : m * (a + 1) ≤ m * (m - 1) := Nat.mul_le_mul_left m ha
    have hfinal : q ≤ m * (m - 1) := hqle.trans hmul
    simpa [m, Nat.sub_sub] using hfinal

lemma boolclass_families_disjoint {q n : ℕ} (hn : 6 ≤ n) :
    ¬ ((5 ≤ q ∧ q ≤ n - 1) ∧
      (∃ a b : ℕ, 1 ≤ a ∧ a ≤ n - 3 ∧ 1 ≤ b ∧ b ≤ n - 2 - a ∧
        q = a * n + b + 1)) := by
  rintro ⟨hstrip, a, b, ha, haN, hb, hbN, hq⟩
  have han : n ≤ a * n := by simpa using Nat.mul_le_mul_right n ha
  omega




lemma two_mul_sum_Icc_sub (N : ℕ) :
    2 * (∑ a ∈ Finset.Icc 1 N, (N + 1 - a)) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hrew : (∑ a ∈ Finset.Icc 1 N, (N + 1 + 1 - a)) =
          (∑ a ∈ Finset.Icc 1 N, (N + 1 - a)) + N := by
        calc
          (∑ a ∈ Finset.Icc 1 N, (N + 1 + 1 - a)) =
              ∑ a ∈ Finset.Icc 1 N, ((N + 1 - a) + 1) := by
            apply Finset.sum_congr rfl
            intro a ha
            have ha' := Finset.mem_Icc.mp ha
            omega
          _ = (∑ a ∈ Finset.Icc 1 N, (N + 1 - a)) +
              ∑ a ∈ Finset.Icc 1 N, 1 := Finset.sum_add_distrib
          _ = (∑ a ∈ Finset.Icc 1 N, (N + 1 - a)) + N := by
            simp [Nat.card_Icc]
      rw [hrew, show N + 1 + 1 - (N + 1) = 1 by omega]
      nlinarith

lemma sum_Icc_sub (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, (N + 1 - a)) = N * (N + 1) / 2 := by
  exact Nat.eq_div_of_mul_eq_right (by norm_num) (two_mul_sum_Icc_sub N)


def abSigma (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 (n - 3)).sigma (fun a => Finset.Icc 1 (n - 2 - a))

noncomputable def abSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 ((n - 1) * (n - 2))).filter (fun q =>
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n - 3 ∧ 1 ≤ b ∧ b ≤ n - 2 - a ∧ q = a * n + b + 1)

noncomputable def holdSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 ((n - 1) * (n - 2))).filter (fun q => BoolCondition q n)

def stripSet (n : ℕ) : Finset ℕ := Finset.Icc 5 (n - 1)

lemma card_abSigma {n : ℕ} (hn : 6 ≤ n) :
    (abSigma n).card = (n - 3) * (n - 2) / 2 := by
  simp only [abSigma, Finset.card_sigma, Nat.card_Icc]
  have hcongr : (∑ a ∈ Finset.Icc 1 (n - 3), (n - 2 - a + 1 - 1)) =
      ∑ a ∈ Finset.Icc 1 (n - 3), (n - 3 + 1 - a) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    omega
  rw [hcongr, sum_Icc_sub, show n - 3 + 1 = n - 2 by omega]

lemma card_abSet {n : ℕ} (hn : 6 ≤ n) :
    (abSet n).card = (n - 3) * (n - 2) / 2 := by
  classical
  rw [← card_abSigma hn]
  symm
  apply Finset.card_bij (fun x _ => x.1 * n + x.2 + 1)
  · intro x hx
    rcases x with ⟨a, b⟩
    simp only [abSigma, Finset.mem_sigma, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩
    simp only [abSet, Finset.mem_filter, Finset.mem_Icc]
    have hq5 : 5 ≤ a * n + b + 1 := by
      have han : n ≤ a * n := by simpa using Nat.mul_le_mul_right n ha
      omega
    have hqT : a * n + b + 1 ≤ (n - 1) * (n - 2) :=
      family_le_threshold (by omega) (Or.inr (Or.inr
        ⟨hn, a, b, ha, haN, hb, hbN, rfl⟩))
    exact ⟨⟨by omega, hqT⟩, a, b, ha, haN, hb, hbN, rfl⟩
  · intro x hx y hy heq
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    simp only [abSigma, Finset.mem_sigma, Finset.mem_Icc] at hx hy
    rcases hx with ⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩
    rcases hy with ⟨⟨ha', haN'⟩, ⟨hb', hbN'⟩⟩
    dsimp at heq
    have hbn : b < n := by omega
    have hbn' : b' < n := by omega
    have hmod : (a * n + b) % n = b := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hbn]
    have hmod' : (a' * n + b') % n = b' := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hbn']
    have heq' : a * n + b = a' * n + b' := by omega
    have hmods := congrArg (fun z => z % n) heq'
    rw [hmod, hmod'] at hmods
    cases hmods
    have hmul : a * n = a' * n := by omega
    have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) hmul
    cases haa
    rfl
  · intro q hq
    simp only [abSet, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq.2 with ⟨a, b, ha, haN, hb, hbN, rfl⟩
    refine ⟨⟨a, b⟩, ?_, rfl⟩
    simp only [abSigma, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩


lemma top_ab_value {n : ℕ} (hn : 6 ≤ n) :
    (n - 3) * n + 1 + 1 = (n - 1) * (n - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 6 := ⟨n - 6, by omega⟩
  rw [show r + 6 - 3 = r + 3 by omega, show r + 6 - 1 = r + 5 by omega,
    show r + 6 - 2 = r + 4 by omega]
  ring

lemma holdSet_eq_union {n : ℕ} (hn : 6 ≤ n) :
    holdSet n = stripSet n ∪ abSet n := by
  classical
  ext q
  simp only [holdSet, stripSet, abSet, Finset.mem_union, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hq4, hqT⟩, hbc⟩
    have hf := (thm_boolclass (by omega) hq4).mp hbc
    rcases hf with h5 | hlow | hab
    · omega
    · exact Or.inl ⟨hlow.2.1, hlow.2.2⟩
    · rcases hab with ⟨hn, a, b, ha, haN, hb, hbN, hq⟩
      exact Or.inr ⟨⟨hq4, hqT⟩, a, b, ha, haN, hb, hbN, hq⟩
  · intro h
    rcases h with hs | ha
    · have hbc := (thm_boolclass (q := q) (n := n) (by omega) (by omega)).mpr
        (Or.inr (Or.inl ⟨hn, hs.1, hs.2⟩))
      have hqT := family_le_threshold (q := q) (n := n) (by omega)
        (Or.inr (Or.inl ⟨hn, hs.1, hs.2⟩))
      exact ⟨⟨by omega, hqT⟩, hbc⟩
    · rcases ha with ⟨⟨hq4, hqT⟩, a, b, ha1, haN, hb, hbN, hq⟩
      refine ⟨⟨hq4, hqT⟩, ?_⟩
      exact (thm_boolclass (by omega) hq4).mpr
        (Or.inr (Or.inr ⟨hn, a, b, ha1, haN, hb, hbN, hq⟩))

lemma disjoint_strip_ab {n : ℕ} (hn : 6 ≤ n) :
    Disjoint (stripSet n) (abSet n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hqs hqa
  simp only [stripSet, Finset.mem_Icc] at hqs
  simp only [abSet, Finset.mem_filter] at hqa
  exact boolclass_families_disjoint hn ⟨hqs, hqa.2⟩

lemma card_holdSet {n : ℕ} (hn : 6 ≤ n) :
    (holdSet n).card = (n - 5) + (n - 3) * (n - 2) / 2 := by
  classical
  rw [holdSet_eq_union hn, Finset.card_union_of_disjoint (disjoint_strip_ab hn),
    card_abSet hn]
  have hcard : (stripSet n).card = n - 5 := by
    simp only [stripSet, Nat.card_Icc]
    omega
  rw [hcard]

noncomputable def belowSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 ((n - 1) * (n - 2) - 1)).filter (fun q => BoolCondition q n)

lemma top_mem_holdSet {n : ℕ} (hn : 6 ≤ n) :
    (n - 1) * (n - 2) ∈ holdSet n := by
  classical
  have hq4 : 4 ≤ (n - 1) * (n - 2) := by
    have h1 : 5 ≤ n - 1 := by omega
    have h2 : 4 ≤ n - 2 := by omega
    nlinarith [Nat.mul_le_mul h1 h2]
  have hf : BoolClassFamily ((n - 1) * (n - 2)) n :=
    Or.inr (Or.inr ⟨hn, n - 3, 1, by omega, le_rfl, by omega, by omega,
      (top_ab_value hn).symm⟩)
  simp only [holdSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hq4, le_rfl⟩, (thm_boolclass (by omega) hq4).mpr hf⟩

lemma belowSet_eq_erase {n : ℕ} (hn : 6 ≤ n) :
    belowSet n = (holdSet n).erase ((n - 1) * (n - 2)) := by
  classical
  ext q
  simp only [belowSet, holdSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hq4, hqT⟩, hbc⟩
    exact ⟨by omega, ⟨hq4, by omega⟩, hbc⟩
  · rintro ⟨hne, ⟨hq4, hqT⟩, hbc⟩
    exact ⟨⟨hq4, by omega⟩, hbc⟩

lemma card_belowSet {n : ℕ} (hn : 6 ≤ n) :
    (belowSet n).card = (n - 5) + (n - 3) * (n - 2) / 2 - 1 := by
  classical
  rw [belowSet_eq_erase hn, Finset.card_erase_of_mem (top_mem_holdSet hn), card_holdSet hn]

/-- The classification clauses of **Corollary `cor:boolsporadic`**. -/
theorem cor_boolsporadic_classification {q n : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q)
    (hqT : q < (n - 1) * (n - 2)) :
    BoolCondition q n ↔
      (n = 5 ∧ q = 8) ∨
      (6 ≤ n ∧ ((5 ≤ q ∧ q ≤ n - 1) ∨
        (∃ a b : ℕ, 1 ≤ a ∧ a ≤ n - 3 ∧ 1 ≤ b ∧ b ≤ n - 2 - a ∧
          (a ≠ n - 3 ∨ b ≠ 1) ∧ q = a * n + b + 1))) := by
  rw [thm_boolclass hn hq]
  by_cases hn5 : n = 5
  · subst n
    norm_num at hqT
    constructor
    · intro hf
      refine Or.inl ⟨rfl, ?_⟩
      rcases hf with h5 | hlow | hab
      · rcases h5 with ⟨hn, hq8 | hq12⟩
        · exact hq8
        · omega
      · norm_num at hlow
      · norm_num at hab
    · intro h
      rcases h with ⟨hn, hq⟩ | hrest
      · subst q
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      · norm_num at hrest
  · have hn6 : 6 ≤ n := by omega
    constructor
    · intro hf
      refine Or.inr ⟨hn6, ?_⟩
      rcases hf with h5 | hlow | hab
      · omega
      · exact Or.inl ⟨hlow.2.1, hlow.2.2⟩
      · refine Or.inr ?_
        rcases hab with ⟨hn, a, b, ha, haN, hb, hbN, hq⟩
        refine ⟨a, b, ha, haN, hb, hbN, ?_, hq⟩
        by_contra hnot
        push_neg at hnot
        rcases hnot with ⟨rfl, rfl⟩
        rw [top_ab_value hn6] at hq
        omega
    · intro h
      rcases h with h5 | hrest
      · omega
      · rcases hrest with ⟨hn, hlow | hab⟩
        · exact Or.inr (Or.inl ⟨hn, hlow.1, hlow.2⟩)
        · rcases hab with ⟨a, b, ha, haN, hb, hbN, hne, hq⟩
          exact Or.inr (Or.inr ⟨hn, a, b, ha, haN, hb, hbN, hq⟩)


/-- Consolidated form of `thm:boolclass`, including equality and the threshold bound. -/
theorem thm_boolclass_full {q n : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q) :
    (BoolCondition q n ↔ BoolClassFamily q n) ∧
    (BoolCondition q n → maxBoolF q n = slack q n) ∧
    (BoolClassFamily q n → q ≤ (n - 1) * (n - 2)) := by
  exact ⟨thm_boolclass hn hq, maxBoolF_eq_slack_of_hold hn hq,
    family_le_threshold hn⟩

/-- The two counting clauses of `cor:boolsporadic` for `n ≥ 6`. -/
theorem cor_boolsporadic_counts {n : ℕ} (hn : 6 ≤ n) :
    (holdSet n).card = (n - 5) + (n - 3) * (n - 2) / 2 ∧
      (belowSet n).card = (n - 5) + (n - 3) * (n - 2) / 2 - 1 := by
  exact ⟨card_holdSet hn, card_belowSet hn⟩

/-- **Corollary `cor:boolstrip`**. -/
theorem cor_boolstrip {q n : ℕ} (hq : 200 < q) (hn : 2 ≤ n)
    (hstrip : n < (q + 3) / 2) :
    BoolCondition q n ↔
      (6 ≤ n ∧ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n - 3 ∧ 1 ≤ b ∧ b ≤ n - 2 - a ∧
        q = a * n + b + 1) := by
  have hq4 : 4 ≤ q := by omega
  have hqn : n - 1 < q := by omega
  by_cases hn6 : 6 ≤ n
  · rw [thm_boolclass (by omega) hq4]
    constructor
    · intro hf
      rcases hf with h5 | hlow | hab
      · omega
      · omega
      · exact hab
    · intro hab
      exact Or.inr (Or.inr hab)
  · have hnle : n ≤ 5 := by omega
    have hfalseRHS : ¬ (6 ≤ n ∧ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n - 3 ∧ 1 ≤ b ∧
        b ≤ n - 2 - a ∧ q = a * n + b + 1) := by
      intro h
      exact hn6 h.1
    apply iff_of_false _ hfalseRHS
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl
    · exact (thm_booln2 hq4).2.2.2
    · exact Paper12BoolSmallN.thm_boolsmalln hq4 (Or.inl rfl)
    · exact Paper12BoolSmallN.thm_boolsmalln hq4 (Or.inr rfl)
    · intro hbc
      have hf := (thm_boolclass (q := q) (n := 5) (by omega) hq4).mp hbc
      rcases hf with h5 | hlow | hab
      · rcases h5 with ⟨hn, hq⟩
        omega
      · omega
      · omega

#check thm_boolclass

end
end NumericalSemigroup.Paper12BoolClass
