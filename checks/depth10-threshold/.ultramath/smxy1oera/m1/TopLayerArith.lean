import Mathlib

/-!
# Analytic top-layer arithmetic for all depths `q ≥ 10`

This file formalizes the scalar core of the all-depth top-layer theorem
(`.ultramath/smxwy35aq/m6/proof.md`): the Key Lemma comparing the two
endpoint lower bounds `LB2`, `LBtop` with `Phi_q(k+s)`, and the profile
linear minimization `LB(p) ≥ min(LB2, LBtop)`.

No `sorry`, `admit`, `native_decide`, or added axioms.
-/

namespace TopLayerAnalytic

open scoped BigOperators
open Finset

/-- `Phi_q(n) = n^2 - C(n+q-2, q-1)`. -/
def Phi (q n : ℕ) : ℤ :=
  (n : ℤ) * (n : ℤ) - (Nat.choose (n + q - 2) (q - 1) : ℤ)

/-- The `k`-th term `(q-k)(n^2 - C(n+k-1,k))` of `B_q(n)`. -/
def Bterm (q n k : ℕ) : ℤ :=
  ((q - k : ℕ) : ℤ) * ((n : ℤ) * (n : ℤ) - (Nat.choose (n + k - 1) k : ℤ))

/-- `B_q(n) = min_{1≤k≤q} B_q^{(k)}(n)`. -/
def Bq (q n : ℕ) : ℤ :=
  if h : (Finset.Icc 1 q).Nonempty then
    Finset.inf' (Finset.Icc 1 q) h (fun k => Bterm q n k)
  else 0

lemma Bq_eq_inf' (q n : ℕ) (h : (Finset.Icc 1 q).Nonempty) :
    Bq q n = Finset.inf' (Finset.Icc 1 q) h (fun k => Bterm q n k) := by
  unfold Bq
  rw [dif_pos h]

lemma Bq_le_term {q n k : ℕ} (hk : k ∈ Finset.Icc 1 q) : Bq q n ≤ Bterm q n k := by
  have hne : (Finset.Icc 1 q).Nonempty := ⟨k, hk⟩
  rw [Bq_eq_inf' q n hne]
  exact Finset.inf'_le (f := fun j => Bterm q n j) hk

lemma Bq_le_Phi (q n : ℕ) (hq : 2 ≤ q) : Bq q n ≤ Phi q n := by
  have hk : q - 1 ∈ Finset.Icc 1 q := by
    simp only [Finset.mem_Icc]
    omega
  have h := Bq_le_term (q := q) (n := n) (k := q - 1) hk
  have hq1 : q - (q - 1) = 1 := by omega
  have harg : n + (q - 1) - 1 = n + q - 2 := by omega
  simp only [Bterm, Phi] at h ⊢
  rw [hq1, harg] at h
  simpa using h

/-- The `t`-th binomial column `U_t = C(k+t-1,t)` (for `k ≥ 1`). -/
def U (k t : ℕ) : ℕ := Nat.choose (k + t - 1) t

lemma U_succ_le (k t : ℕ) (hk : 1 ≤ k) : U k t ≤ U k (t + 1) := by
  unfold U
  have h1 : k + t - 1 = (k - 1) + t := by omega
  have h2 : k + (t + 1) - 1 = (k - 1) + (t + 1) := by omega
  rw [h1, h2]
  have hsym1 : Nat.choose ((k - 1) + t) t = Nat.choose ((k - 1) + t) (k - 1) := by
    rw [Nat.add_comm (k - 1) t]
    exact Nat.choose_symm_add
  have hsym2 : Nat.choose ((k - 1) + (t + 1)) (t + 1) =
      Nat.choose ((k - 1) + (t + 1)) (k - 1) := by
    rw [Nat.add_comm (k - 1) (t + 1)]
    exact Nat.choose_symm_add
  rw [hsym1, hsym2]
  exact Nat.choose_le_choose (k - 1) (by omega)

lemma U_mono (k : ℕ) (hk : 1 ≤ k) {a b : ℕ} (hab : a ≤ b) : U k a ≤ U k b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (U_succ_le k _ hk)


lemma U_succ_mul (k t : ℕ) (hk : 1 ≤ k) :
    (k + t) * U k t = (t + 1) * U k (t + 1) := by
  unfold U
  have h := Nat.choose_mul_succ_eq (n := k + t - 1) (k := k - 1)
  have hn : k + t - 1 + 1 = k + t := by omega
  have hsub : k + t - (k - 1) = t + 1 := by omega
  rw [hn, hsub] at h
  have hsym1 : Nat.choose (k + t - 1) (k - 1) = Nat.choose (k + t - 1) t := by
    have h1 := Nat.choose_symm (n := k + t - 1) (k := t) (by omega)
    have hsub2 : k + t - 1 - t = k - 1 := by omega
    rw [hsub2] at h1
    exact h1
  have hsym2 : Nat.choose (k + t) (k - 1) = Nat.choose (k + t) (t + 1) := by
    have h1 := Nat.choose_symm (n := k + t) (k := k - 1) (by omega)
    have hsub2 : k + t - (k - 1) = t + 1 := by omega
    rw [hsub2] at h1
    exact h1.symm
  rw [hsym1, hsym2] at h
  simpa [show k + (t + 1) - 1 = k + t by omega, Nat.mul_comm] using h

lemma T_mono (q k t : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (ht : t < q / 2) :
    (q - t) * U k t ≤ (q - (t + 1)) * U k (t + 1) := by
  have ht1 : t + 1 ≤ q / 2 := by omega
  have h2q : 2 * (t + 1) ≤ q := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp ht1
    omega
  have hq_eq : q = (q - t - 1) + t + 1 := by omega
  have hcoef : (t + 1) * (q - t) ≤ (q - t - 1) * (k + t) := by
    set a := q - t - 1 with ha_def
    have hqeq : q = a + t + 1 := by omega
    have hage : t + 1 ≤ a := by omega
    rw [hqeq]
    have hsub : a + t + 1 - t = a + 1 := by omega
    rw [hsub]
    have hkt : a * (k + t) = a * (k - 1) + a * (t + 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk']
      ring
    rw [hkt]
    have hmul : (t + 1) * (a + 1) = a * (t + 1) + (t + 1) := by ring
    rw [hmul]
    have h1 : t + 1 ≤ a * (k - 1) := by
      have hk1 : 1 ≤ k - 1 := by omega
      calc t + 1 ≤ a := hage
        _ = a * 1 := by rw [mul_one]
        _ ≤ a * (k - 1) := Nat.mul_le_mul_left a hk1
    omega
  have hqsub : q - (t + 1) = q - t - 1 := by omega
  rw [hqsub]
  have hstep : (t + 1) * ((q - t - 1) * U k (t + 1)) =
      (q - t - 1) * ((k + t) * U k t) := by
    have hU := U_succ_mul k t (by omega)
    calc (t + 1) * ((q - t - 1) * U k (t + 1))
        = (q - t - 1) * ((t + 1) * U k (t + 1)) := by ring
      _ = (q - t - 1) * ((k + t) * U k t) := by rw [hU.symm]
  have hmul : (t + 1) * ((q - t - 1) * U k (t + 1)) ≥
      (t + 1) * ((q - t) * U k t) := by
    rw [hstep]
    calc (t + 1) * ((q - t) * U k t)
        = ((t + 1) * (q - t)) * U k t := by ring
      _ ≤ ((q - t - 1) * (k + t)) * U k t := Nat.mul_le_mul_right (U k t) hcoef
      _ = (q - t - 1) * ((k + t) * U k t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos t)


lemma choose_shift_mul (M k : ℕ) (hM : 2 ≤ M) :
    Nat.choose (k + M - 1) (k + 1) * (k + M) =
      Nat.choose (k + M) (k + 2) * (k + 2) := by
  have h1 := Nat.choose_mul_succ_eq (n := k + M - 1) (k := k + 1)
  have hn : k + M - 1 + 1 = k + M := by omega
  have hsub : k + M - (k + 1) = M - 1 := by omega
  rw [hn, hsub] at h1
  have h2 := Nat.choose_succ_right_eq (k + M) (k + 1)
  have h2sub : k + M - (k + 1) = M - 1 := by omega
  rw [h2sub] at h2
  rw [h2]
  exact h1

lemma gbinom_mono_nat (M k : ℕ) (hM : 5 ≤ M) (hk : 2 ≤ k) :
    (k + 1) * Nat.choose (k + M - 1) (k + 1) ≤
      k * Nat.choose (k + M) (k + 2) := by
  set A := Nat.choose (k + M - 1) (k + 1) with hA
  set B := Nat.choose (k + M) (k + 2) with hB
  have hmul : A * (k + M) = B * (k + 2) := choose_shift_mul M k (by omega)
  have hcoef : (k + 1) * (k + 2) ≤ k * (k + M) := by
    have hM3 : 2 ≤ M - 3 := by omega
    have hkM : 2 ≤ k * (M - 3) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ k * (M - 3) := Nat.mul_le_mul (by omega : 1 ≤ k) hM3
    have hkM' : 2 + 3 * k ≤ k * M := by
      have hsum : k * (M - 3) + 3 * k = k * M := by
        calc k * (M - 3) + 3 * k = k * (M - 3) + k * 3 := by ring
          _ = k * (M - 3 + 3) := by rw [Nat.mul_add]
          _ = k * M := by rw [show M - 3 + 3 = M by omega]
      omega
    nlinarith
  have hmul2 : (k + 1) * A * (k + 2) ≤ k * B * (k + 2) := by
    calc (k + 1) * A * (k + 2) = A * ((k + 1) * (k + 2)) := by ring
      _ ≤ A * (k * (k + M)) := Nat.mul_le_mul_left A hcoef
      _ = k * (A * (k + M)) := by ring
      _ = k * (B * (k + 2)) := by rw [hmul]
      _ = k * B * (k + 2) := by ring
  exact Nat.le_of_mul_le_mul_right hmul2 (by omega : 0 < k + 2)

lemma Inc_ratio_le (M a b : ℕ) (hM : 5 ≤ M) (ha : 2 ≤ a) (hab : a ≤ b) :
    b * Nat.choose (a + M - 1) (a + 1) ≤
      a * Nat.choose (b + M - 1) (b + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := gbinom_mono_nat M (a + d) hM (by omega)
      have hprev : (a + d) * Nat.choose (a + M - 1) (a + 1) ≤
          a * Nat.choose (a + d + M - 1) (a + d + 1) := ih (by omega)
      have hA : (a + d + 1) * ((a + d) * Nat.choose (a + M - 1) (a + 1)) ≤
          (a + d + 1) * (a * Nat.choose (a + d + M - 1) (a + d + 1)) :=
        Nat.mul_le_mul_left (a + d + 1) hprev
      have hB : (a + d + 1) * (a * Nat.choose (a + d + M - 1) (a + d + 1)) ≤
          a * ((a + d) * Nat.choose (a + d + M) (a + d + 2)) := by
        have h := Nat.mul_le_mul_left a hstep
        calc (a + d + 1) * (a * Nat.choose (a + d + M - 1) (a + d + 1))
            = a * ((a + d + 1) * Nat.choose (a + d + M - 1) (a + d + 1)) := by ring
          _ ≤ a * ((a + d) * Nat.choose (a + d + M) (a + d + 2)) := h
      have hchain : (a + d + 1) * (a + d) * Nat.choose (a + M - 1) (a + 1) ≤
          a * (a + d) * Nat.choose (a + d + M) (a + d + 2) := by
        calc (a + d + 1) * (a + d) * Nat.choose (a + M - 1) (a + 1)
            = (a + d + 1) * ((a + d) * Nat.choose (a + M - 1) (a + 1)) := by ring
          _ ≤ (a + d + 1) * (a * Nat.choose (a + d + M - 1) (a + d + 1)) := hA
          _ ≤ a * ((a + d) * Nat.choose (a + d + M) (a + d + 2)) := hB
          _ = a * (a + d) * Nat.choose (a + d + M) (a + d + 2) := by ring
      have hchain' : ((a + d + 1) * Nat.choose (a + M - 1) (a + 1)) * (a + d) ≤
          (a * Nat.choose (a + d + M) (a + d + 2)) * (a + d) := by
        calc ((a + d + 1) * Nat.choose (a + M - 1) (a + 1)) * (a + d)
            = (a + d + 1) * (a + d) * Nat.choose (a + M - 1) (a + 1) := by ring
          _ ≤ a * (a + d) * Nat.choose (a + d + M) (a + d + 2) := hchain
          _ = (a * Nat.choose (a + d + M) (a + d + 2)) * (a + d) := by ring
      have hcancel := Nat.le_of_mul_le_mul_right hchain' (by omega : 0 < a + d)
      have harg : a + (d + 1) = a + d + 1 := by omega
      rw [harg, show a + d + 1 + M - 1 = a + d + M by omega,
        show a + d + 1 + 1 = a + d + 2 by omega]
      exact hcancel

lemma choose2_ge (M : ℕ) (hM : 7 ≤ M) : 4 * M ≤ Nat.choose (M + 1) 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => decide
  | succ d ih =>
      have hd : 7 + (d + 1) + 1 = 7 + d + 1 + 1 := by omega
      rw [hd]
      have hp := Nat.choose_succ_succ (7 + d + 1) 1
      have hp2 : Nat.choose (7 + d + 1 + 1) 2 =
          Nat.choose (7 + d + 1) 1 + Nat.choose (7 + d + 1) 2 := by
        simpa using hp
      rw [hp2]
      have hone : Nat.choose (7 + d + 1) 1 = 7 + d + 1 := by simp
      rw [hone]
      have hd' : 7 + (d + 1) = 7 + d + 1 := by omega
      rw [hd']
      omega

lemma choose3_ge (M : ℕ) (hM : 9 ≤ M) : 8 * M - 4 ≤ Nat.choose (M + 1) 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => decide
  | succ d ih =>
      have hd : 9 + (d + 1) + 1 = 9 + d + 1 + 1 := by omega
      rw [hd]
      have hp := Nat.choose_succ_succ (9 + d + 1) 2
      have hp3 : Nat.choose (9 + d + 1 + 1) 3 =
          Nat.choose (9 + d + 1) 2 + Nat.choose (9 + d + 1) 3 := by
        simpa using hp
      rw [hp3]
      have h102 : Nat.choose 10 2 = 45 := by decide
      have h45 : 45 ≤ Nat.choose (9 + d + 1) 2 := by
        have h := Nat.choose_le_choose 2 (show 10 ≤ 9 + d + 1 by omega)
        omega
      have hd' : 9 + (d + 1) = 9 + d + 1 := by omega
      rw [hd']
      omega

lemma sum_U_range (k M : ℕ) (hk : 1 ≤ k) :
    (∑ t ∈ Finset.range M, U k t) = Nat.choose (k + M - 1) k := by
  induction M with
  | zero =>
      simp only [Finset.sum_range_zero]
      symm
      apply Nat.choose_eq_zero_of_lt
      omega
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hlast : U k M = Nat.choose (k + M - 1) (k - 1) := by
        unfold U
        have hsym := Nat.choose_symm (n := k + M - 1) (k := M) (by omega)
        have hsub : k + M - 1 - M = k - 1 := by omega
        rw [hsub] at hsym
        exact hsym.symm
      rw [hlast]
      have hp0 := Nat.choose_succ_succ (k + M - 1) (k - 1)
      have hp : Nat.choose (k + M) k =
          Nat.choose (k + M - 1) (k - 1) + Nat.choose (k + M - 1) k := by
        simpa [show k - 1 + 1 = k by omega, show k + M - 1 + 1 = k + M by omega] using hp0
      have hnk : k + (M + 1) - 1 = k + M := by omega
      rw [hnk, hp]
      ring

lemma choose_split_sum (k q : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (Nat.choose (k + q - 1) (q - 1) : ℕ) =
      (∑ t ∈ Finset.range (q / 2), U k t) +
        (∑ t ∈ Finset.Icc (q / 2) (q - 1), U k t) := by
  have htotal : Nat.choose (k + q - 1) (q - 1) = ∑ t ∈ Finset.range q, U k t := by
    have h := sum_U_range k q hk
    rw [h]
    have hsym := Nat.choose_symm (n := k + q - 1) (k := q - 1) (by omega)
    have hsub : k + q - 1 - (q - 1) = k := by omega
    rw [hsub] at hsym
    exact hsym.symm
  rw [htotal]
  have hsplit := Finset.sum_range_add_sum_Ico (f := U k) (m := q / 2) (n := q) (by omega : q / 2 ≤ q)
  have hIco : Finset.Ico (q / 2) q = Finset.Icc (q / 2) (q - 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco] at hsplit
  exact hsplit.symm

lemma Bq_ge_neg_sum (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    -((∑ t ∈ Finset.Icc (q / 2) (q - 1), U k t : ℕ) : ℤ) ≤ Bq q k := by
  have hne : (Finset.Icc 1 q).Nonempty := by
    rw [Finset.nonempty_Icc]; omega
  by_cases hk1 : k = 1
  · subst k
    have hBq0 : Bq q 1 = 0 := by
      apply le_antisymm
      · have h := Bq_le_term (q := q) (n := 1) (k := 1) (by simp only [Finset.mem_Icc]; omega)
        have harg : 1 + 1 - 1 = 1 := by omega
        simpa [Bterm, harg] using h
      · rw [Bq_eq_inf' q 1 hne]
        apply Finset.le_inf'
        intro j hj
        unfold Bterm
        have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
        have harg : 1 + j - 1 = j := by omega
        rw [harg, Nat.choose_self]
        norm_num
    rw [hBq0]
    exact neg_nonpos.mpr (by positivity)
  have hk2 : 2 ≤ k := by omega
  set M := q / 2 with hMdef
  have hMle : M ≤ q := by rw [hMdef]; exact Nat.div_le_self q 2
  set S : ℕ := ∑ t ∈ Finset.Icc M (q - 1), U k t with hSdef
  have hSnon : (0 : ℤ) ≤ (S : ℤ) := by positivity
  have hle : ∀ j ∈ Finset.Icc 1 q, -((S : ℕ) : ℤ) ≤ Bterm q k j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    by_cases hjtop : j = q
    · subst hjtop
      unfold Bterm
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
      exact neg_nonpos.mpr hSnon
    · have hjq' : j ≤ q - 1 := by omega
      have hjmem : j ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨hj1, hjq'⟩
      have hTle : (q - j) * U k j ≤ S := by
        by_cases hjM : j ≤ M
        · -- T_j ≤ T_M ≤ sum_{t=M}^{q-1} U_t
          have hTM : (q - j) * U k j ≤ (q - M) * U k M := by
            have hmono : ∀ d, j + d ≤ M →
                (q - j) * U k j ≤ (q - (j + d)) * U k (j + d) := by
              intro d
              induction d with
              | zero => intro _; simp
              | succ d ih =>
                  intro hle
                  have hd : j + d < q / 2 := by
                    have hje : j + (d + 1) ≤ M := by simpa [Nat.add_assoc] using hle
                    rw [hMdef] at hje
                    omega
                  have hstep := T_mono q k (j + d) hq hk2 hd
                  have hprev := ih (by omega)
                  have heq : j + (d + 1) = j + d + 1 := by ring
                  rw [heq]
                  exact le_trans hprev hstep
            have hMJ : j + (M - j) = M := by omega
            have := hmono (M - j) (by omega)
            simpa [hMJ] using this
          have h2 : (q - M) * U k M ≤ S := by
            rw [hSdef]
            have hcard : (Finset.Icc M (q - 1)).card = q - M := by
              rw [Nat.card_Icc]
              omega
            calc (q - M) * U k M = (Finset.Icc M (q - 1)).card * U k M := by rw [hcard]
              _ = ∑ t ∈ Finset.Icc M (q - 1), U k M := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ t ∈ Finset.Icc M (q - 1), U k t := by
                  apply Finset.sum_le_sum
                  intro t ht
                  exact U_mono k hk (Finset.mem_Icc.mp ht).1
          exact le_trans hTM h2
        · have hMj : M ≤ j := by omega
          have hcardj : (Finset.Icc j (q - 1)).card = q - j := by
            rw [Nat.card_Icc]
            omega
          have h1 : (q - j) * U k j = ∑ t ∈ Finset.Icc j (q - 1), U k j := by
            rw [Finset.sum_const, hcardj, smul_eq_mul]
          have h2 : (∑ t ∈ Finset.Icc j (q - 1), U k j) ≤
              ∑ t ∈ Finset.Icc j (q - 1), U k t := by
            apply Finset.sum_le_sum
            intro t ht
            exact U_mono k hk (Finset.mem_Icc.mp ht).1
          have h3 : (∑ t ∈ Finset.Icc j (q - 1), U k t) ≤ S := by
            rw [hSdef]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t ht
              exact Finset.mem_Icc.mpr ⟨by
                have := (Finset.mem_Icc.mp ht).1; omega,
                (Finset.mem_Icc.mp ht).2⟩
            · intro t ht htnot
              exact Nat.zero_le _
          exact le_trans (le_of_eq h1) (le_trans h2 h3)
      have hB : Bterm q k j =
          ((q - j : ℕ) : ℤ) * ((k : ℤ) * (k : ℤ) - (U k j : ℤ)) := by
        unfold Bterm U
        rfl
      have hqj : (0 : ℤ) ≤ ((q - j : ℕ) : ℤ) := by positivity
      have hk2 : (0 : ℤ) ≤ (k : ℤ) * (k : ℤ) := by positivity
      have hUj : (0 : ℤ) ≤ (U k j : ℤ) := by positivity
      have hS' : ((q - j) * U k j : ℕ) ≤ S := hTle
      have hSZ : (((q - j) * U k j : ℕ) : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS'
      have hcast : (((q - j) * U k j : ℕ) : ℤ) =
          ((q - j : ℕ) : ℤ) * (U k j : ℤ) := by push_cast; ring
      rw [hB]
      nlinarith [mul_nonneg hqj hk2, hSZ, hcast]
  rw [Bq_eq_inf' q k hne]
  exact Finset.le_inf' (s := Finset.Icc 1 q) (f := fun j => Bterm q k j) hne hle

lemma choose_add_Bq_ge_prefix (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (Nat.choose (k + q / 2 - 1) k : ℤ) ≤
      (Nat.choose (k + q - 1) (q - 1) : ℤ) + Bq q k := by
  have hsplit := choose_split_sum k q hq hk
  have hsplitZ : (Nat.choose (k + q - 1) (q - 1) : ℤ) =
      (∑ t ∈ Finset.range (q / 2), U k t : ℕ) +
        (∑ t ∈ Finset.Icc (q / 2) (q - 1), U k t : ℕ) := by
    exact_mod_cast hsplit
  have hpre : (∑ t ∈ Finset.range (q / 2), U k t) = Nat.choose (k + q / 2 - 1) k := by
    have h := sum_U_range k (q / 2) hk
    have hM : 1 ≤ q / 2 := by omega
    have harg : k + q / 2 - 1 = k + q / 2 - 1 := rfl
    exact h
  have hB := Bq_ge_neg_sum q k hq hk
  have hpreZ : (∑ t ∈ Finset.range (q / 2), U k t : ℕ) =
      Nat.choose (k + q / 2 - 1) k := hpre
  rw [hsplitZ, hpreZ]
  have hsum_nonneg : (0 : ℤ) ≤ ((∑ t ∈ Finset.Icc (q / 2) (q - 1), U k t : ℕ) : ℤ) := by positivity
  linarith

/-- `R_1(k) = 2k^2 + 2k - 2`. -/
def R1 (k : ℕ) : ℤ := 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2

/-- `R_2(q,k) = k(q-3)(k-1) + k^2 - k + 2`. -/
def R2 (q k : ℕ) : ℤ :=
  (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) + (k : ℤ) ^ 2 - (k : ℤ) + 2

/-- The starting vertex bound `LB_2(k,s)`. -/
def LB2 (q k s : ℕ) : ℤ :=
  Bq q k - (k : ℤ) * ((k : ℤ) - 1) + (s : ℤ) * ((s : ℤ) + 2 - (k : ℤ))

/-- The top vertex bound `LB_{q-2}(k,s)`. -/
def LBtop (q k s : ℕ) : ℤ :=
  Bq q k - (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) +
    (s : ℤ) * (3 * (k : ℤ) - 2 + (s : ℤ))

lemma choose8_ge (k : ℕ) (hk : 2 ≤ k) : 3 * k - 2 ≤ Nat.choose (k + 9) 8 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
      have hd : 2 + (d + 1) + 9 = 2 + d + 9 + 1 := by omega
      rw [hd]
      have hp := Nat.choose_succ_succ (2 + d + 9) 7
      have hp8 : Nat.choose (2 + d + 9 + 1) 8 =
          Nat.choose (2 + d + 9) 7 + Nat.choose (2 + d + 9) 8 := by
        simpa using hp
      rw [hp8]
      have h117 : Nat.choose 11 7 = 330 := by decide
      have h330 : 330 ≤ Nat.choose (2 + d + 9) 7 := by
        have h := Nat.choose_le_choose 7 (show 11 ≤ 2 + d + 9 by omega)
        omega
      have hd' : 2 + (d + 1) = 2 + d + 1 := by omega
      rw [hd']
      omega

lemma choose_ge_3k_sub_2 (q k s : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    3 * k - 2 ≤ Nat.choose (k + s + q - 2) (q - 2) := by
  have h1 : Nat.choose (k + q - 1) (q - 2) ≤ Nat.choose (k + s + q - 2) (q - 2) :=
    Nat.choose_le_choose (q - 2) (by omega)
  have hsym1 : Nat.choose (k + q - 1) (q - 2) = Nat.choose (k + q - 1) (k + 1) := by
    have h := Nat.choose_symm (n := k + q - 1) (k := q - 2) (by omega)
    have hsub : k + q - 1 - (q - 2) = k + 1 := by omega
    have h' : Nat.choose (k + q - 1) (k + 1) = Nat.choose (k + q - 1) (q - 2) := by
      simpa [hsub] using h
    exact h'.symm
  have h2 : Nat.choose (k + 9) (k + 1) ≤ Nat.choose (k + q - 1) (k + 1) :=
    Nat.choose_le_choose (k + 1) (by omega)
  have hsym2 : Nat.choose (k + 9) (k + 1) = Nat.choose (k + 9) 8 := by
    have h := Nat.choose_symm (n := k + 9) (k := k + 1) (by omega)
    have hsub : k + 9 - (k + 1) = 8 := by omega
    have h' : Nat.choose (k + 9) 8 = Nat.choose (k + 9) (k + 1) := by
      simpa [hsub] using h
    exact h'.symm
  have h3 := choose8_ge k hk
  calc 3 * k - 2 ≤ Nat.choose (k + 9) 8 := h3
    _ = Nat.choose (k + 9) (k + 1) := hsym2.symm
    _ ≤ Nat.choose (k + q - 1) (k + 1) := h2
    _ = Nat.choose (k + q - 1) (q - 2) := hsym1.symm
    _ ≤ Nat.choose (k + s + q - 2) (q - 2) := h1

lemma F_succ (q k s : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (LB2 q k (s + 1) - Phi q (k + s + 1)) -
        (LB2 q k s - Phi q (k + s)) =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + 2 - 3 * (k : ℤ) := by
  unfold LB2 Phi
  have hp := Nat.choose_succ_succ (k + s + q - 2) (q - 2)
  have hp' : (Nat.choose (k + s + 1 + q - 2) (q - 1) : ℤ) =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) +
        (Nat.choose (k + s + q - 2) (q - 1) : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hp
    simp only [Nat.succ_eq_add_one] at h
    push_cast at h
    have h1 : k + s + q - 2 + 1 = k + s + 1 + q - 2 := by omega
    have h2 : q - 2 + 1 = q - 1 := by omega
    rw [h1, h2] at h
    exact h
  rw [hp']
  push_cast
  ring

lemma H_succ (q k s : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (LBtop q k (s + 1) - Phi q (k + s + 1)) -
        (LBtop q k s - Phi q (k + s)) =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + (k : ℤ) - 2 := by
  unfold LBtop Phi
  have hp := Nat.choose_succ_succ (k + s + q - 2) (q - 2)
  have hp' : (Nat.choose (k + s + 1 + q - 2) (q - 1) : ℤ) =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) +
        (Nat.choose (k + s + q - 2) (q - 1) : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hp
    simp only [Nat.succ_eq_add_one] at h
    push_cast at h
    have h1 : k + s + q - 2 + 1 = k + s + 1 + q - 2 := by omega
    have h2 : q - 2 + 1 = q - 1 := by omega
    rw [h1, h2] at h
    exact h
  rw [hp']
  push_cast
  ring

lemma Bq_one_eq_zero (q : ℕ) (hq : 2 ≤ q) : Bq q 1 = 0 := by
  have hne : (Finset.Icc 1 q).Nonempty := by
    rw [Finset.nonempty_Icc]; omega
  apply le_antisymm
  · have h := Bq_le_term (q := q) (n := 1) (k := 1) (by simp only [Finset.mem_Icc]; omega)
    have harg : 1 + 1 - 1 = 1 := by omega
    simpa [Bterm, harg] using h
  · rw [Bq_eq_inf' q 1 hne]
    apply Finset.le_inf'
    intro j hj
    unfold Bterm
    have harg : 1 + j - 1 = j := by omega
    rw [harg, Nat.choose_self]
    norm_num

lemma inc_ge_linear (M k : ℕ) (hM : 9 ≤ M) (hk : 2 ≤ k) :
    k * (4 * M - 2) ≤ Nat.choose (k + M - 1) (k + 1) := by
  have hM5 : 5 ≤ M := by omega
  have hratio := Inc_ratio_le M 2 k hM5 (by norm_num) hk
  have hc3 := choose3_ge M hM
  have h2 : k * (8 * M - 4) ≤ 2 * Nat.choose (k + M - 1) (k + 1) := by
    have h1 : k * (8 * M - 4) ≤ k * Nat.choose (M + 1) 3 :=
      Nat.mul_le_mul_left k hc3
    have hrad : Nat.choose (2 + M - 1) (2 + 1) = Nat.choose (M + 1) 3 := by
      congr 2 <;> omega
    rw [hrad] at hratio
    exact le_trans h1 hratio
  have h2' : 2 * (k * (4 * M - 2)) ≤ 2 * Nat.choose (k + M - 1) (k + 1) := by
    have h8 : 8 * M - 4 = 2 * (4 * M - 2) := by omega
    have heq : 2 * (k * (4 * M - 2)) = k * (8 * M - 4) := by
      rw [h8]; ring
    rw [heq]
    exact h2
  exact Nat.le_of_mul_le_mul_left h2' (by norm_num : 0 < 2)

lemma prefix_ge_R1_R2_ge18 (q k : ℕ) (hq : 18 ≤ q) (hk : 2 ≤ k) :
    R1 k ≤ (Nat.choose (k + q / 2 - 1) k : ℤ) ∧
      R2 q k ≤ (Nat.choose (k + q / 2 - 1) k : ℤ) := by
  set M := q / 2 with hMdef
  have hM : 9 ≤ M := by
    rw [hMdef]; omega
  have hM7 : 7 ≤ M := by omega
  have hqM : q ≤ 2 * M + 1 := by
    rw [hMdef]; omega
  -- key predicates
  have hbase : R1 2 ≤ (Nat.choose (2 + M - 1) 2 : ℤ) ∧
      R2 q 2 ≤ (Nat.choose (2 + M - 1) 2 : ℤ) := by
    have hP2 : 4 * M ≤ Nat.choose (M + 1) 2 := choose2_ge M hM7
    have harg : 2 + M - 1 = M + 1 := by omega
    rw [harg]
    constructor
    · have h10 : (10 : ℤ) ≤ (4 * M : ℕ) := by
        have : (10 : ℕ) ≤ 4 * M := by omega
        exact_mod_cast this
      have hR1 : R1 2 = 10 := by unfold R1; norm_num
      have hP2Z : (4 * M : ℕ) ≤ Nat.choose (M + 1) 2 := hP2
      have hP2Z' : ((4 * M : ℕ) : ℤ) ≤ (Nat.choose (M + 1) 2 : ℤ) := by exact_mod_cast hP2
      rw [hR1]
      exact le_trans h10 hP2Z'
    · have hR2 : R2 q 2 = 2 * (q : ℤ) - 2 := by unfold R2; push_cast; ring
      have hle : 2 * (q : ℤ) - 2 ≤ (4 * M : ℕ) := by
        have : 2 * q - 2 ≤ 4 * M := by omega
        have hcast : ((2 * q - 2 : ℕ) : ℤ) = 2 * (q : ℤ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * q)]; push_cast; ring
        rw [← hcast]
        exact_mod_cast this
      have hP2Z' : ((4 * M : ℕ) : ℤ) ≤ (Nat.choose (M + 1) 2 : ℤ) := by exact_mod_cast hP2
      rw [hR2]
      exact le_trans hle hP2Z'
  -- increment bounds
  have hinc : ∀ t : ℕ, 2 ≤ t →
      4 * (t : ℤ) + 4 ≤ (Nat.choose (t + M - 1) (t + 1) : ℤ) ∧
        2 * (t : ℤ) * ((q : ℤ) - 2) ≤ (Nat.choose (t + M - 1) (t + 1) : ℤ) := by
    intro t ht
    have hlin := inc_ge_linear M t hM ht
    have hlinZ : (t * (4 * M - 2) : ℕ) ≤ Nat.choose (t + M - 1) (t + 1) := hlin
    have hlinZ' : ((t * (4 * M - 2) : ℕ) : ℤ) ≤
        (Nat.choose (t + M - 1) (t + 1) : ℤ) := by exact_mod_cast hlinZ
    have hlinCast : ((t * (4 * M - 2) : ℕ) : ℤ) = (t : ℤ) * (4 * (M : ℤ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 4 * M)]
      push_cast; ring
    constructor
    · have hcoef : 4 * (t : ℤ) + 4 ≤ (t : ℤ) * (4 * (M : ℤ) - 2) := by
        have hM9 : (9 : ℤ) ≤ M := by exact_mod_cast hM
        have ht2 : (2 : ℤ) ≤ t := by exact_mod_cast ht
        nlinarith
      exact le_trans hcoef (le_trans (le_of_eq hlinCast.symm) hlinZ')
    · have hcoef : 2 * (t : ℤ) * ((q : ℤ) - 2) ≤ (t : ℤ) * (4 * (M : ℤ) - 2) := by
        have ht0 : (0 : ℤ) ≤ t := by positivity
        have hq' : (q : ℤ) ≤ 2 * (M : ℤ) + 1 := by exact_mod_cast hqM
        nlinarith
      exact le_trans hcoef (le_trans (le_of_eq hlinCast.symm) hlinZ')
  -- induction on k
  have hmain : ∀ d, R1 (2 + d) ≤ (Nat.choose (2 + d + M - 1) (2 + d) : ℤ) ∧
      R2 q (2 + d) ≤ (Nat.choose (2 + d + M - 1) (2 + d) : ℤ) := by
    intro d
    induction d with
    | zero =>
        simpa using hbase
    | succ d ih =>
        have ht2 : 2 ≤ 2 + d := by omega
        have hstep := hinc (2 + d) ht2
        have hPsucc : Nat.choose (2 + (d + 1) + M - 1) (2 + (d + 1)) =
            Nat.choose (2 + d + M - 1) (2 + d) +
              Nat.choose (2 + d + M - 1) (2 + d + 1) := by
          have hp := Nat.choose_succ_succ (2 + d + M - 1) (2 + d)
          have h1 : 2 + (d + 1) + M - 1 = 2 + d + M := by omega
          have h2 : 2 + (d + 1) = 2 + d + 1 := by omega
          rw [h1, h2]
          simpa [show 2 + d + M - 1 + 1 = 2 + d + M by omega] using hp
        have hPsuccZ : (Nat.choose (2 + (d + 1) + M - 1) (2 + (d + 1)) : ℤ) =
            (Nat.choose (2 + d + M - 1) (2 + d) : ℤ) +
              (Nat.choose (2 + d + M - 1) (2 + d + 1) : ℤ) := by
          exact_mod_cast hPsucc
        have hR1step : R1 (2 + d + 1) - R1 (2 + d) =
            4 * ((2 + d : ℕ) : ℤ) + 4 := by unfold R1; push_cast; ring
        have hR2step : R2 q (2 + d + 1) - R2 q (2 + d) =
            2 * ((2 + d : ℕ) : ℤ) * ((q : ℤ) - 2) := by
          unfold R2; push_cast; ring
        constructor
        · have h1 := ih.1
          have h2 := hstep.1
          have hR1' : R1 (2 + (d + 1)) = R1 (2 + d) + (4 * ((2 + d : ℕ) : ℤ) + 4) := by
            have : 2 + (d + 1) = 2 + d + 1 := by omega
            rw [this]
            linarith
          rw [hR1', hPsuccZ]
          linarith
        · have h1 := ih.2
          have h2 := hstep.2
          have hR2' : R2 q (2 + (d + 1)) =
              R2 q (2 + d) + 2 * ((2 + d : ℕ) : ℤ) * ((q : ℤ) - 2) := by
            have : 2 + (d + 1) = 2 + d + 1 := by omega
            rw [this]
            linarith
          rw [hR2', hPsuccZ]
          linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := hmain d
  have e1 : 2 + d + M - 1 = 2 + d + q / 2 - 1 := by rw [hMdef]
  simpa [e1] using this

/-- `M_q(k) = max_{1≤j≤q-1} (q-j) C(k+j-1,j)`. -/
def Mq (q k : ℕ) : ℤ :=
  if h : (Finset.Icc 1 (q - 1)).Nonempty then
    Finset.sup' (Finset.Icc 1 (q - 1)) h
      (fun j => ((q - j : ℕ) : ℤ) * (Nat.choose (k + j - 1) j : ℤ))
  else 0

lemma Mq_eq_sup (q k : ℕ) (h : (Finset.Icc 1 (q - 1)).Nonempty) :
    Mq q k = Finset.sup' (Finset.Icc 1 (q - 1)) h
      (fun j => ((q - j : ℕ) : ℤ) * (Nat.choose (k + j - 1) j : ℤ)) := by
  unfold Mq
  rw [dif_pos h]

lemma Bq_ge_neg_Mq (q k : ℕ) (hq : 2 ≤ q) : -Mq q k ≤ Bq q k := by
  have hne : (Finset.Icc 1 (q - 1)).Nonempty := by
    rw [Finset.nonempty_Icc]; omega
  have hMq_nonneg : 0 ≤ Mq q k := by
    rw [Mq_eq_sup q k hne]
    have h1 : 1 ∈ Finset.Icc 1 (q - 1) := by simp only [Finset.mem_Icc]; omega
    have hle : ((q - 1 : ℕ) : ℤ) * (Nat.choose (k + 1 - 1) 1 : ℤ) ≤
        Finset.sup' (Finset.Icc 1 (q - 1)) hne
          (fun j => ((q - j : ℕ) : ℤ) * (Nat.choose (k + j - 1) j : ℤ)) := by
      rw [Finset.le_sup'_iff]
      exact ⟨1, h1, le_rfl⟩
    have hterm : (0 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) * (Nat.choose (k + 1 - 1) 1 : ℤ) := by
      positivity
    exact le_trans hterm hle
  have hle : ∀ j ∈ Finset.Icc 1 q, -Mq q k ≤ Bterm q k j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    by_cases hjtop : j = q
    · subst hjtop
      unfold Bterm
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
      exact neg_nonpos.mpr hMq_nonneg
    · have hjmem : j ∈ Finset.Icc 1 (q - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hTle : ((q - j : ℕ) : ℤ) * (Nat.choose (k + j - 1) j : ℤ) ≤ Mq q k := by
        rw [Mq_eq_sup q k hne]
        rw [Finset.le_sup'_iff]
        exact ⟨j, hjmem, le_rfl⟩
      have hB : Bterm q k j =
          ((q - j : ℕ) : ℤ) * ((k : ℤ) * (k : ℤ) - (Nat.choose (k + j - 1) j : ℤ)) := by
        unfold Bterm
        rfl
      have hqj : (0 : ℤ) ≤ ((q - j : ℕ) : ℤ) := by positivity
      have hk2 : (0 : ℤ) ≤ (k : ℤ) * (k : ℤ) := by positivity
      have hCnon : (0 : ℤ) ≤ (Nat.choose (k + j - 1) j : ℤ) := by positivity
      have hBge : -(((q - j : ℕ) : ℤ) * (Nat.choose (k + j - 1) j : ℤ)) ≤ Bterm q k j := by
        rw [hB]
        nlinarith [mul_nonneg hqj hCnon]
      linarith
  have hne2 : (Finset.Icc 1 q).Nonempty := by
    rw [Finset.nonempty_Icc]; omega
  rw [Bq_eq_inf' q k hne2]
  exact Finset.le_inf' (s := Finset.Icc 1 q) (f := fun j => Bterm q k j) hne2 hle

lemma choose_add_Bq_ge_Mq (q k : ℕ) (hq : 2 ≤ q) :
    (Nat.choose (k + q - 1) (q - 1) : ℤ) - Mq q k ≤
      (Nat.choose (k + q - 1) (q - 1) : ℤ) + Bq q k := by
  have h := Bq_ge_neg_Mq q k hq
  linarith

def smallOK2 (q : ℕ) : Bool :=
  (List.range 49).all fun i =>
    let k := i + 2
    let C : ℤ := (Nat.choose (k + q - 1) (q - 1) : ℤ)
    let M := Mq q k
    decide (R1 k ≤ C - M) && decide (R2 q k ≤ C - M)

def check51 (q : ℕ) : Bool :=
  let M := q / 2
  let P : ℤ := (Nat.choose (51 + M - 1) 51 : ℤ)
  let I : ℕ := Nat.choose (51 + M - 1) (51 + 1)
  decide (R1 51 ≤ P) && decide (R2 q 51 ≤ P) &&
    decide (4 * 51 + 4 ≤ I) && decide (2 * 51 * (q - 2) ≤ I)

lemma fin_check2 : ∀ q, 10 ≤ q → q ≤ 17 → smallOK2 q = true ∧ check51 q = true := by
  intro q h1 h2
  interval_cases q <;> decide

lemma smallOK2_spec (q k : ℕ) (hq : smallOK2 q = true) (hk2 : 2 ≤ k) (hk50 : k ≤ 50) :
    R1 k ≤ (Nat.choose (k + q - 1) (q - 1) : ℤ) - Mq q k ∧
      R2 q k ≤ (Nat.choose (k + q - 1) (q - 1) : ℤ) - Mq q k := by
  unfold smallOK2 at hq
  have hmem : k - 2 ∈ List.range 49 := by
    rw [List.mem_range]; omega
  have hall := List.all_eq_true.mp hq (k - 2) hmem
  have hk : (k - 2) + 2 = k := by omega
  simpa [hk] using hall

lemma check51_spec (q : ℕ) (hq : check51 q = true) :
    R1 51 ≤ (Nat.choose (51 + q / 2 - 1) 51 : ℤ) ∧
      R2 q 51 ≤ (Nat.choose (51 + q / 2 - 1) 51 : ℤ) ∧
      4 * 51 + 4 ≤ Nat.choose (51 + q / 2 - 1) (51 + 1) ∧
      2 * 51 * (q - 2) ≤ Nat.choose (51 + q / 2 - 1) (51 + 1) := by
  unfold check51 at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

lemma prefix_ge_from_51 (q k : ℕ) (hq10 : 10 ≤ q) (hq17 : q ≤ 17)
    (hcheck : check51 q = true) (hk : 51 ≤ k) :
    R1 k ≤ (Nat.choose (k + q / 2 - 1) k : ℤ) ∧
      R2 q k ≤ (Nat.choose (k + q / 2 - 1) k : ℤ) := by
  set M := q / 2 with hMdef
  have hM5 : 5 ≤ M := by rw [hMdef]; omega
  have hqM : q ≤ 2 * M + 1 := by rw [hMdef]; omega
  have hspec := check51_spec q hcheck
  -- convert increment base to Nat
  have hI1 : 4 * 51 + 4 ≤ Nat.choose (51 + M - 1) (51 + 1) := by
    simpa [hMdef] using hspec.2.2.1
  have hI2 : 2 * 51 * (q - 2) ≤ Nat.choose (51 + M - 1) (51 + 1) := by
    simpa [hMdef] using hspec.2.2.2
  have hP51a : R1 51 ≤ (Nat.choose (51 + M - 1) 51 : ℤ) := by
    simpa [hMdef] using hspec.1
  have hP51b : R2 q 51 ≤ (Nat.choose (51 + M - 1) 51 : ℤ) := by
    simpa [hMdef] using hspec.2.1
  have hinc : ∀ t : ℕ, 51 ≤ t →
      4 * (t : ℤ) + 4 ≤ (Nat.choose (t + M - 1) (t + 1) : ℤ) ∧
        2 * (t : ℤ) * ((q : ℤ) - 2) ≤ (Nat.choose (t + M - 1) (t + 1) : ℤ) := by
    intro t ht
    have hratio := Inc_ratio_le M 51 t hM5 (by norm_num) (by omega)
    have hInc51 : Nat.choose (51 + M - 1) (51 + 1) = Nat.choose (51 + M - 1) (51 + 1) := rfl
    -- from hratio: t * Inc(51) ≤ 51 * Inc(t)
    have hleft1 : t * (4 * 51 + 4) ≤ t * Nat.choose (51 + M - 1) (51 + 1) :=
      Nat.mul_le_mul_left t hI1
    have hchain1 : 51 * (4 * t + 4) ≤ t * (4 * 51 + 4) := by
      nlinarith
    have hcancel1 : 51 * (4 * t + 4) ≤ 51 * Nat.choose (t + M - 1) (t + 1) := by
      exact le_trans hchain1 (le_trans hleft1 hratio)
    have hinc1 : 4 * t + 4 ≤ Nat.choose (t + M - 1) (t + 1) :=
      Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hcancel1) (by norm_num : 0 < 51)
    have hleft2 : t * (2 * 51 * (q - 2)) ≤ t * Nat.choose (51 + M - 1) (51 + 1) :=
      Nat.mul_le_mul_left t hI2
    have hchain2 : 51 * (2 * t * (q - 2)) = t * (2 * 51 * (q - 2)) := by ring
    have hcancel2 : 51 * (2 * t * (q - 2)) ≤ 51 * Nat.choose (t + M - 1) (t + 1) := by
      rw [hchain2]
      exact le_trans hleft2 hratio
    have hinc2 : 2 * t * (q - 2) ≤ Nat.choose (t + M - 1) (t + 1) :=
      Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hcancel2) (by norm_num : 0 < 51)
    constructor
    · have hcast : ((4 * t + 4 : ℕ) : ℤ) = 4 * (t : ℤ) + 4 := by push_cast; ring
      rw [← hcast]
      exact_mod_cast hinc1
    · have hcast : ((2 * t * (q - 2) : ℕ) : ℤ) = 2 * (t : ℤ) * ((q : ℤ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)]
        push_cast; ring
      rw [← hcast]
      exact_mod_cast hinc2
  have hmain : ∀ d, R1 (51 + d) ≤ (Nat.choose (51 + d + M - 1) (51 + d) : ℤ) ∧
      R2 q (51 + d) ≤ (Nat.choose (51 + d + M - 1) (51 + d) : ℤ) := by
    intro d
    induction d with
    | zero => exact ⟨by simpa using hP51a, by simpa using hP51b⟩
    | succ d ih =>
        have ht : 51 ≤ 51 + d := by omega
        have hstep := hinc (51 + d) ht
        have hPsucc : Nat.choose (51 + (d + 1) + M - 1) (51 + (d + 1)) =
            Nat.choose (51 + d + M - 1) (51 + d) +
              Nat.choose (51 + d + M - 1) (51 + d + 1) := by
          have hp := Nat.choose_succ_succ (51 + d + M - 1) (51 + d)
          have h1 : 51 + (d + 1) + M - 1 = 51 + d + M := by omega
          have h2 : 51 + (d + 1) = 51 + d + 1 := by omega
          rw [h1, h2]
          simpa [show 51 + d + M - 1 + 1 = 51 + d + M by omega] using hp
        have hPsuccZ : (Nat.choose (51 + (d + 1) + M - 1) (51 + (d + 1)) : ℤ) =
            (Nat.choose (51 + d + M - 1) (51 + d) : ℤ) +
              (Nat.choose (51 + d + M - 1) (51 + d + 1) : ℤ) := by
          exact_mod_cast hPsucc
        have hR1step : R1 (51 + d + 1) - R1 (51 + d) =
            4 * ((51 + d : ℕ) : ℤ) + 4 := by unfold R1; push_cast; ring
        have hR2step : R2 q (51 + d + 1) - R2 q (51 + d) =
            2 * ((51 + d : ℕ) : ℤ) * ((q : ℤ) - 2) := by unfold R2; push_cast; ring
        constructor
        · have hR1' : R1 (51 + (d + 1)) =
              R1 (51 + d) + (4 * ((51 + d : ℕ) : ℤ) + 4) := by
            have : 51 + (d + 1) = 51 + d + 1 := by omega
            rw [this]; linarith
          rw [hR1', hPsuccZ]
          linarith [ih.1, hstep.1]
        · have hR2' : R2 q (51 + (d + 1)) =
              R2 q (51 + d) + 2 * ((51 + d : ℕ) : ℤ) * ((q : ℤ) - 2) := by
            have : 51 + (d + 1) = 51 + d + 1 := by omega
            rw [this]; linarith
          rw [hR2', hPsuccZ]
          linarith [ih.2, hstep.2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := hmain d
  have e1 : 51 + d + M - 1 = 51 + d + q / 2 - 1 := by rw [hMdef]
  simpa [e1] using this

lemma R_le_choose_add_Bq (q k : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) :
    R1 k ≤ (Nat.choose (k + q - 1) (q - 1) : ℤ) + Bq q k ∧
      R2 q k ≤ (Nat.choose (k + q - 1) (q - 1) : ℤ) + Bq q k := by
  have hP := choose_add_Bq_ge_prefix q k (by omega) (by omega)
  by_cases hq18 : 18 ≤ q
  · have hge := prefix_ge_R1_R2_ge18 q k hq18 hk
    exact ⟨le_trans hge.1 hP, le_trans hge.2 hP⟩
  · have hq17 : q ≤ 17 := by omega
    have hfin := fin_check2 q hq hq17
    by_cases hk50 : k ≤ 50
    · have hspec := smallOK2_spec q k hfin.1 hk hk50
      have hM := choose_add_Bq_ge_Mq q k (by omega)
      exact ⟨le_trans hspec.1 hM, le_trans hspec.2 hM⟩
    · have hk51 : 51 ≤ k := by omega
      have hpre := prefix_ge_from_51 q k hq hq17 hfin.2 hk51
      exact ⟨le_trans hpre.1 hP, le_trans hpre.2 hP⟩

def Fval (q k s : ℕ) : ℤ := LB2 q k s - Phi q (k + s)

def Hval (q k s : ℕ) : ℤ := LBtop q k s - Phi q (k + s)

lemma F_one_nonneg (q k : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) : 0 ≤ Fval q k 1 := by
  have hR := (R_le_choose_add_Bq q k hq hk).1
  have hEq : Fval q k 1 =
      (Nat.choose (k + q - 1) (q - 1) : ℤ) + Bq q k - R1 k := by
    unfold Fval LB2 Phi R1
    have harg : k + 1 + q - 2 = k + q - 1 := by omega
    rw [harg]
    push_cast
    ring
  rw [hEq]
  linarith

lemma H_one_nonneg (q k : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) : 0 ≤ Hval q k 1 := by
  have hR := (R_le_choose_add_Bq q k hq hk).2
  have hEq : Hval q k 1 =
      (Nat.choose (k + q - 1) (q - 1) : ℤ) + Bq q k - R2 q k := by
    unfold Hval LBtop Phi R2
    have harg : k + 1 + q - 2 = k + q - 1 := by omega
    rw [harg]
    push_cast
    ring
  rw [hEq]
  linarith

lemma F_succ_le (q k s : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Fval q k s ≤ Fval q k (s + 1) := by
  have h := F_succ q k s (by omega) (by omega)
  have hc := choose_ge_3k_sub_2 q k s hq hk hs
  have hcZ : (3 * (k : ℤ) - 2) ≤
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) := by
    have hcast : ((3 * k - 2 : ℕ) : ℤ) = 3 * (k : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * k)]
      push_cast; ring
    rw [← hcast]
    exact_mod_cast hc
  have hval : Fval q k (s + 1) - Fval q k s =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + 2 - 3 * (k : ℤ) := h
  linarith

lemma H_succ_le (q k s : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Hval q k s ≤ Hval q k (s + 1) := by
  have h := H_succ q k s (by omega) (by omega)
  have hkZ : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hCnon : (0 : ℤ) ≤ (Nat.choose (k + s + q - 2) (q - 2) : ℤ) := by positivity
  have hval : Hval q k (s + 1) - Hval q k s =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + (k : ℤ) - 2 := h
  linarith

lemma F_ge_one (q k s : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Fval q k 1 ≤ Fval q k s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = 1 + d := ⟨s - 1, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := F_succ_le q k (1 + d) hq hk (by omega)
      have harg : 1 + (d + 1) = 1 + d + 1 := by omega
      rw [harg]
      exact le_trans (ih (by omega)) hstep

lemma H_ge_one (q k s : ℕ) (hq : 10 ≤ q) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Hval q k 1 ≤ Hval q k s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = 1 + d := ⟨s - 1, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := H_succ_le q k (1 + d) hq hk (by omega)
      have harg : 1 + (d + 1) = 1 + d + 1 := by omega
      rw [harg]
      exact le_trans (ih (by omega)) hstep

lemma Phi_le_LB2_k1 (q s : ℕ) (hq : 2 ≤ q) (hs : 1 ≤ s) :
    Phi q (1 + s) ≤ s * (s + 1) := by
  unfold Phi
  have hC : s + 1 ≤ Nat.choose (1 + s + q - 2) (q - 1) := by
    have hsym : Nat.choose (1 + s + q - 2) (q - 1) =
        Nat.choose (s + q - 1) s := by
      have h := Nat.choose_symm (n := s + q - 1) (k := q - 1) (by omega)
      have hsub : s + q - 1 - (q - 1) = s := by omega
      rw [hsub] at h
      have he : 1 + s + q - 2 = s + q - 1 := by omega
      rw [he]
      exact h.symm
    rw [hsym]
    have hle := Nat.choose_le_choose s (show s + 1 ≤ s + q - 1 by omega)
    have hbase : Nat.choose (s + 1) s = s + 1 := by simp
    omega
  have hCZ : ((s + 1 : ℕ) : ℤ) ≤ (Nat.choose (1 + s + q - 2) (q - 1) : ℤ) := by
    exact_mod_cast hC
  push_cast
  nlinarith

theorem key_lemma_LB2 (q k s : ℕ) (hq : 10 ≤ q) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Phi q (k + s) ≤ LB2 q k s := by
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · subst k
    have hBq0 := Bq_one_eq_zero q (by omega)
    have h1 : Phi q (s + 1) ≤ s * (s + 1) := by
      simpa [Nat.add_comm] using Phi_le_LB2_k1 q s (by omega) hs
    have h2 : LB2 q 1 s = s * (s + 1) := by
      unfold LB2
      rw [hBq0]
      push_cast
      ring
    have harg : 1 + s = s + 1 := by omega
    rw [harg, h2]
    exact h1
  · have hk2' : 2 ≤ k := by omega
    have hbase := F_one_nonneg q k hq hk2'
    have hge := F_ge_one q k s hq hk2' hs
    unfold Fval at hbase hge
    linarith

theorem key_lemma_LBtop (q k s : ℕ) (hq : 10 ≤ q) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Phi q (k + s) ≤ LBtop q k s := by
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · subst k
    have hBq0 := Bq_one_eq_zero q (by omega)
    have h1 : Phi q (s + 1) ≤ s * (s + 1) := by
      simpa [Nat.add_comm] using Phi_le_LB2_k1 q s (by omega) hs
    have h2 : LBtop q 1 s = s * (s + 1) := by
      unfold LBtop
      rw [hBq0]
      push_cast
      ring
    have harg : 1 + s = s + 1 := by omega
    rw [harg, h2]
    exact h1
  · have hk2' : 2 ≤ k := by omega
    have hbase := H_one_nonneg q k hq hk2'
    have hge := H_ge_one q k s hq hk2' hs
    unfold Hval at hbase hge
    linarith

end TopLayerAnalytic







