import Mathlib

/-!
# Boolean truncation-defect archive

Exact-arithmetic definitions and machine-checked results for the Boolean
truncation-defect inequality

    max (max_{2 <= k <= q} F_q^(k)(n), M_noB_q(n)) <= Slack_q(n).

All functions below are computable Python-style integer functions; the
finite table is checked by kernel `native_decide` and the analytic
theorems are proved without `native_decide`, `sorry` or extra axioms.

The companion document `proof_truncation_theorem.md` contains the full
human-readable proof of the analytic statements.
-/

namespace BoolTruncationArchive

open scoped BigOperators

/-! ## Core definitions (computable, exact integers) -/

/-- `B_q^(k)(n) = (q-k) * (n^2 - C(n+k-1,k))`. -/
def bterm (q n k : ℕ) : ℤ :=
  ((q : ℤ) - (k : ℤ)) *
    (((n : ℤ) ^ 2) - (Nat.choose (n + k - 1) k : ℤ))

/-- `B_q(n) = min_{1<=k<=q} B_q^(k)(n)` (foldl over k=2..q, starting at k=1). -/
def Bq (q n : ℕ) : ℤ :=
  (List.range (q - 1)).foldl
    (fun acc i => min acc (bterm q n (i + 2))) (bterm q n 1)

/-- `Phi_q(n) = n^2 - C(n+q-2,q-1)`. -/
def Phi (q n : ℕ) : ℤ :=
  ((n : ℤ) ^ 2) - (Nat.choose (n + q - 2) (q - 1) : ℤ)

/-- `Delta_q(n) = Phi_q(n) - B_q(n)`. -/
def Delta (q n : ℕ) : ℤ := Phi q n - Bq q n

/-- `Slack_q(n) = Delta_q(n) - Delta_{q-1}(n)`. -/
def Slack (q n : ℕ) : ℤ := Delta q n - Delta (q - 1) n

/-- `F_q^(k)(n)` in its original factorial/binomial form. -/
def Fk (q n k : ℕ) : ℤ :=
  (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ)
    - ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ)
    - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- `F_q^(k)(n)` in simplified form `(q-k) C(n+k-2,k) - C(n+q-3,q-1)`. -/
def FkS (q n k : ℕ) : ℤ :=
  ((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 2) k : ℤ)
    - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- `max_{2<=k<=q} F_q^(k)(n)` as a foldl maximum. -/
def maxF (q n : ℕ) : ℤ :=
  (List.range (q - 1)).foldl
    (fun acc i => max acc (Fk q n (i + 2))) (Fk q n 2)

/-- `M_noB_q(n) = -(n-1)n - C(n+q-3,q-1)`. -/
def noB (q n : ℕ) : ℤ :=
  -(((n : ℤ) - 1) * (n : ℤ)) - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- Boolean evaluation of the target inequality (0.1). -/
def holdsBool (q n : ℕ) : Bool :=
  decide (max (maxF q n) (noB q n) ≤ Slack q n)

/-! ## Foldl min/max lemmas -/

lemma foldl_min_le_start (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) :
    l.foldl (fun acc i => min acc (f i)) a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons i t ih =>
      simp only [List.foldl_cons]
      exact le_trans (ih (min a (f i))) (min_le_left _ _)

lemma foldl_min_le_of_mem (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) {i : ℕ}
    (hi : i ∈ l) :
    l.foldl (fun acc j => min acc (f j)) a ≤ f i := by
  induction l generalizing a with
  | nil => cases hi
  | cons j t ih =>
      simp only [List.foldl_cons]
      rw [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_trans (foldl_min_le_start t (min a (f i)) f) (min_le_right _ _)
      · exact ih (min a (f j)) hi

lemma foldl_min_ge (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) (P : ℤ)
    (ha : P ≤ a) (hf : ∀ i ∈ l, P ≤ f i) :
    P ≤ l.foldl (fun acc i => min acc (f i)) a := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons i t ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact le_min ha (hf i (by simp))
      · intro j hj
        exact hf j (by simp [hj])

lemma foldl_max_le_start (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) :
    a ≤ l.foldl (fun acc i => max acc (f i)) a := by
  induction l generalizing a with
  | nil => simp
  | cons i t ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih (max a (f i)))

lemma foldl_max_le_of_mem (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) {i : ℕ}
    (hi : i ∈ l) :
    f i ≤ l.foldl (fun acc j => max acc (f j)) a := by
  induction l generalizing a with
  | nil => cases hi
  | cons j t ih =>
      simp only [List.foldl_cons]
      rw [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_trans (le_max_right _ _) (foldl_max_le_start t (max a (f i)) f)
      · exact ih (max a (f j)) hi

lemma foldl_max_le (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) (M : ℤ)
    (ha : a ≤ M) (hf : ∀ i ∈ l, f i ≤ M) :
    l.foldl (fun acc i => max acc (f i)) a ≤ M := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons i t ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le ha (hf i (by simp))
      · intro j hj
        exact hf j (by simp [hj])


/-! ## Simplication of `F` -/

lemma choose_mul_sub_one (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ)
      = (k : ℤ) * (Nat.choose (n + k - 2) k : ℤ) := by
  have h := Nat.choose_succ_right_eq (n + k - 2) (k - 1)
  have hk1 : (k - 1) + 1 = k := by omega
  have hsub : (n + k - 2) - (k - 1) = n - 1 := by omega
  rw [hk1, hsub] at h
  have hZ : (Nat.choose (n + k - 2) k : ℤ) * (k : ℤ)
      = (Nat.choose (n + k - 2) (k - 1) : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  have hncast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [hncast] at hZ
  rw [mul_comm] at hZ
  linarith

lemma Fk_eq_FkS (q n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    Fk q n k = FkS q n k := by
  unfold Fk FkS
  have hrel := choose_mul_sub_one n k hn (by omega : 1 ≤ k)
  have hq : (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ)
        - ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ)
      = ((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 2) k : ℤ) := by
    rw [hrel]; ring
  linarith


/-! ## Binomial ratio inequality (Lemma 3 ingredient) -/

lemma choose_succ_mul_nat (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    Nat.choose (n + j - 1) j * j
      = Nat.choose (n + j - 2) (j - 1) * (n + j - 1) := by
  have hN : n + j - 2 + 1 = n + j - 1 := by omega
  have hj' : j - 1 + 1 = j := by omega
  have hp := Nat.choose_succ_succ (n + j - 2) (j - 1)
  simp only [Nat.succ_eq_add_one] at hp
  rw [hN, hj'] at hp
  have hr := Nat.choose_succ_right_eq (n + j - 2) (j - 1)
  rw [hj'] at hr
  have hsub : n + j - 2 - (j - 1) = n - 1 := by omega
  rw [hsub] at hr
  rw [hp, Nat.add_mul, hr, ← Nat.mul_add]
  congr 1
  omega

lemma binom_ratio_nat (q n : ℕ) (hq : 2 ≤ q) (hn : q ≤ n) :
    ∀ k, 1 ≤ k → k ≤ q - 1 →
      (q - k) * Nat.choose (n + k - 1) k ≤ Nat.choose (n + q - 2) (q - 1) := by
  have hmain : ∀ d k, q - 1 = k + d → 1 ≤ k → k ≤ q - 1 →
      (q - k) * Nat.choose (n + k - 1) k ≤ Nat.choose (n + q - 2) (q - 1) := by
    intro d
    induction d with
    | zero =>
        intro k hk hk1 hkq
        have hk' : k = q - 1 := by omega
        rw [hk']
        have hsub : q - (q - 1) = 1 := by omega
        rw [hsub, one_mul]
        congr 1
        have harg : n + (q - 1) - 1 = n + q - 2 := by omega
        rw [harg]
    | succ d ih =>
        intro k hk hk1 hkq
        have hk1' : q - 1 = (k + 1) + d := by omega
        have hP := ih (k + 1) hk1' (by omega) (by omega)
        have hcho := choose_succ_mul_nat n (k + 1) (by omega) (by omega)
        have e1 : n + (k + 1) - 1 = n + k := by omega
        have e2 : n + (k + 1) - 2 = n + k - 1 := by omega
        have e3 : (k + 1) - 1 = k := by omega
        rw [e1, e2, e3] at hcho
        have hPmul := Nat.mul_le_mul_right (k + 1) hP
        have hPmul' : (q - (k + 1)) * (Nat.choose (n + k - 1) k * (n + k))
            ≤ Nat.choose (n + q - 2) (q - 1) * (k + 1) := by
          rw [← hcho]
          rwa [mul_assoc] at hPmul
        have hkey : (k + 1) * (q - k) ≤ (q - (k + 1)) * (n + k) := by
          zify
          have h1 : ((q - (k + 1) : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have h2 : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
            rw [Nat.cast_sub (by omega)]
          rw [h1, h2]
          have h4 : (q : ℤ) ≤ n := by exact_mod_cast hn
          have h5 : (0 : ℤ) ≤ (q : ℤ) - (k : ℤ) - 2 := by omega
          nlinarith [mul_nonneg h5 (show (0 : ℤ) ≤ (q : ℤ) by positivity)]
        have hstep : (k + 1) * (q - k) * Nat.choose (n + k - 1) k
            ≤ (q - (k + 1)) * (n + k) * Nat.choose (n + k - 1) k :=
          Nat.mul_le_mul_right _ hkey
        have hstep2 : (q - (k + 1)) * (n + k) * Nat.choose (n + k - 1) k
            = (q - (k + 1)) * (Nat.choose (n + k - 1) k * (n + k)) := by ring
        have hmul : (k + 1) * (q - k) * Nat.choose (n + k - 1) k
            ≤ Nat.choose (n + q - 2) (q - 1) * (k + 1) := by
          rw [hstep2] at hstep
          exact le_trans hstep hPmul'
        have hmul' : (k + 1) * ((q - k) * Nat.choose (n + k - 1) k)
            ≤ (k + 1) * Nat.choose (n + q - 2) (q - 1) := by
          calc (k + 1) * ((q - k) * Nat.choose (n + k - 1) k)
              = (k + 1) * (q - k) * Nat.choose (n + k - 1) k := by rw [mul_assoc]
            _ ≤ Nat.choose (n + q - 2) (q - 1) * (k + 1) := hmul
            _ = (k + 1) * Nat.choose (n + q - 2) (q - 1) := Nat.mul_comm _ _
        exact Nat.le_of_mul_le_mul_left hmul' (by omega)
  intro k hk1 hkq
  exact hmain (q - 1 - k) k (by omega) hk1 hkq

lemma binom_ratio_le (q n k : ℕ) (hq : 2 ≤ q) (hn : q ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q - 1) :
    ((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 1) k : ℤ)
      ≤ (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
  have h := binom_ratio_nat q n hq hn k hk1 hkq
  have hZ : ((q - k : ℕ) : ℤ) * (Nat.choose (n + k - 1) k : ℤ)
      ≤ (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
    exact_mod_cast h
  rwa [Nat.cast_sub (by omega : k ≤ q)] at hZ


/-! ## Membership helpers -/

lemma mem_range_sub {q k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    k - 2 ∈ List.range (q - 1) :=
  List.mem_range.mpr (by omega)

lemma Bq_le_bterm (q n k : ℕ) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    Bq q n ≤ bterm q n k := by
  unfold Bq
  rcases eq_or_lt_of_le hk1 with hk | hk
  · rw [← hk]; exact foldl_min_le_start _ _ _
  · have hk2 : 2 ≤ k := by omega
    have hi : k - 2 ∈ List.range (q - 1) := mem_range_sub hk2 hkq
    have h := foldl_min_le_of_mem (List.range (q - 1)) (bterm q n 1)
      (fun i => bterm q n (i + 2)) hi
    have hk' : k - 2 + 2 = k := by omega
    simpa [hk'] using h

lemma Bq_ge_of_all (q n : ℕ) (P : ℤ) (hq : 1 ≤ q) :
    (∀ k, 1 ≤ k → k ≤ q → P ≤ bterm q n k) → P ≤ Bq q n := by
  intro h
  unfold Bq
  apply foldl_min_ge
  · exact h 1 (by omega) (by omega)
  · intro i hi
    have hi' : i < q - 1 := List.mem_range.mp hi
    exact h (i + 2) (by omega) (by omega)

/-! ## Binomial monotonicity and `B_q = Phi_q` for `n >= q` -/

lemma choose_le_choose_of_le_half (N : ℕ) :
    ∀ s r, r ≤ s → s ≤ N / 2 → Nat.choose N r ≤ Nat.choose N s := by
  intro s
  induction s with
  | zero =>
      intro r hr hs
      have : r = 0 := by omega
      subst this; rfl
  | succ s ih =>
      intro r hr hs
      by_cases hrs : r ≤ s
      · have h1 := ih r hrs (by omega : s ≤ N / 2)
        have h2 : Nat.choose N s ≤ Nat.choose N (s + 1) :=
          Nat.choose_le_succ_of_lt_half_left (by omega : s < N / 2)
        exact le_trans h1 h2
      · have : r = s + 1 := by omega
        subst this; rfl

lemma six_mul_choose3 (n : ℕ) :
    6 * Nat.choose (n + 2) 3 = (n + 2) * (n + 1) * n := by
  have h1 := Nat.choose_succ_right_eq (n + 2) 2
  have h2 := Nat.choose_succ_right_eq (n + 2) 1
  have e1 : Nat.choose (n + 2) 3 * 3 = Nat.choose (n + 2) 2 * n := by
    simpa using h1
  have e2 : Nat.choose (n + 2) 2 * 2 = (n + 2) * (n + 1) := by
    simpa [Nat.choose_one_right] using h2
  calc 6 * Nat.choose (n + 2) 3 = 2 * (Nat.choose (n + 2) 3 * 3) := by ring
    _ = 2 * (Nat.choose (n + 2) 2 * n) := by rw [e1]
    _ = (Nat.choose (n + 2) 2 * 2) * n := by ring
    _ = (n + 2) * (n + 1) * n := by rw [e2]

lemma sq_le_choose3 (n : ℕ) (hn : 2 ≤ n) :
    n ^ 2 ≤ Nat.choose (n + 2) 3 := by
  have h := six_mul_choose3 n
  zify
  have hZ : (6 : ℤ) * (Nat.choose (n + 2) 3 : ℤ) = ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) := by
    exact_mod_cast h
  have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith [hZ, mul_nonneg (show (0 : ℤ) ≤ n by omega)
      (mul_nonneg (show (0 : ℤ) ≤ (n : ℤ) - 1 by omega)
        (show (0 : ℤ) ≤ (n : ℤ) - 2 by omega))]

lemma choose_ge_sq (q n : ℕ) (hq : 4 ≤ q) (hn : q ≤ n) :
    (n : ℤ) ^ 2 ≤ (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
  have h1 : Nat.choose (n + 2) 3 ≤ Nat.choose (n + q - 2) 3 := by
    apply Nat.choose_le_choose
    omega
  have h2 : Nat.choose (n + q - 2) 3 ≤ Nat.choose (n + q - 2) (q - 1) := by
    apply choose_le_choose_of_le_half (N := n + q - 2) (s := q - 1) (r := 3)
    · omega
    · omega
  have h3 : n ^ 2 ≤ Nat.choose (n + 2) 3 := sq_le_choose3 n (by omega)
  have hNat : n ^ 2 ≤ Nat.choose (n + q - 2) (q - 1) :=
    le_trans h3 (le_trans h1 h2)
  exact_mod_cast hNat

lemma bterm_q_minus_one (q n : ℕ) (hq : 2 ≤ q) :
    bterm q n (q - 1) = Phi q n := by
  unfold bterm Phi
  have hq1 : ((q : ℤ) - ((q - 1 : ℕ) : ℤ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    ring
  have harg : n + (q - 1) - 1 = n + q - 2 := by omega
  rw [hq1, harg]
  ring

lemma bterm_self (q n : ℕ) : bterm q n q = 0 := by
  unfold bterm
  have h : ((q : ℤ) - (q : ℤ)) = 0 := by ring
  simp [h]

lemma Phi_le_bterm (q n k : ℕ) (hq : 4 ≤ q) (hn : q ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) : Phi q n ≤ bterm q n k := by
  by_cases hkq' : k = q
  · rw [hkq']
    rw [bterm_self]
    have hcs := choose_ge_sq q n hq hn
    unfold Phi
    linarith
  · by_cases hkqm : k = q - 1
    · subst hkqm
      rw [bterm_q_minus_one q n (by omega)]
    · have hkq_le : k ≤ q - 1 := by omega
      have hr := binom_ratio_le q n k (by omega) hn hk1 hkq_le
      have hcast : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
        rw [Nat.cast_sub (by omega : k ≤ q)]
      have hr' : ((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 1) k : ℤ)
          ≤ (Nat.choose (n + q - 2) (q - 1) : ℤ) := hr
      have hqk : (0 : ℤ) ≤ (q : ℤ) - (k : ℤ) - 1 := by omega
      have hsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
      unfold bterm Phi
      nlinarith [hr', hqk, hsq, mul_nonneg hqk hsq]

lemma Bq_eq_Phi (q n : ℕ) (hq : 4 ≤ q) (hn : q ≤ n) :
    Bq q n = Phi q n := by
  apply le_antisymm
  · have h := Bq_le_bterm q n (q - 1) (by omega) (by omega)
    rwa [bterm_q_minus_one q n (by omega)] at h
  · apply Bq_ge_of_all q n (Phi q n) (by omega)
    intro k hk1 hkq
    exact Phi_le_bterm q n k hq hn hk1 hkq


/-! ## maxF fold lemmas -/

lemma maxF_le (q n : ℕ) (hq : 2 ≤ q) (M : ℤ)
    (h : ∀ k, 2 ≤ k → k ≤ q → Fk q n k ≤ M) : maxF q n ≤ M := by
  unfold maxF
  apply foldl_max_le
  · exact h 2 (by omega) hq
  · intro i hi
    have hi' : i < q - 1 := List.mem_range.mp hi
    exact h (i + 2) (by omega) (by omega)

lemma le_maxF_of_mem (q n k : ℕ) (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    Fk q n k ≤ maxF q n := by
  unfold maxF
  by_cases hk : k = 2
  · subst hk
    exact foldl_max_le_start _ _ _
  · have hi : k - 2 ∈ List.range (q - 1) := mem_range_sub hk2 hkq
    have h := foldl_max_le_of_mem (List.range (q - 1)) (Fk q n 2)
      (fun i => Fk q n (i + 2)) hi
    have hk' : k - 2 + 2 = k := by omega
    simpa [hk'] using h

/-! ## `F <= 0` for `n >= q+1` -/

lemma choose_succ_mul_nat' (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Nat.choose (n + k - 2) k * k
      = Nat.choose (n + k - 3) (k - 1) * (n + k - 2) := by
  have e1 : n - 1 + k - 1 = n + k - 2 := by omega
  have e2 : n - 1 + k - 2 = n + k - 3 := by omega
  have h := choose_succ_mul_nat (n - 1) k (by omega) hk
  simpa [e1, e2] using h

lemma F_binom_nat (q n : ℕ) (hq : 2 ≤ q) (hn : q + 1 ≤ n) :
    ∀ k, 2 ≤ k → k ≤ q - 1 →
      (q - k) * Nat.choose (n + k - 2) k ≤ Nat.choose (n + q - 3) (q - 1) := by
  have hmain : ∀ d k, q - 1 = k + d → 2 ≤ k → k ≤ q - 1 →
      (q - k) * Nat.choose (n + k - 2) k ≤ Nat.choose (n + q - 3) (q - 1) := by
    intro d
    induction d with
    | zero =>
        intro k hk hk2 hkq
        have hk' : k = q - 1 := by omega
        rw [hk']
        have hsub : q - (q - 1) = 1 := by omega
        rw [hsub, one_mul]
        congr 1
        have harg : n + (q - 1) - 2 = n + q - 3 := by omega
        rw [harg]
    | succ d ih =>
        intro k hk hk2 hkq
        have hk1' : q - 1 = (k + 1) + d := by omega
        have hP := ih (k + 1) hk1' (by omega) (by omega)
        -- P(k+1)
        have hcho := choose_succ_mul_nat' n (k + 1) (by omega) (by omega)
        have e1 : n + (k + 1) - 2 = n + k - 1 := by omega
        have e2 : n + (k + 1) - 3 = n + k - 2 := by omega
        have e3 : (k + 1) - 1 = k := by omega
        rw [e1, e2, e3] at hcho
        -- hPmul : (q-(k+1))*C(n+k-1,k+1)*(k+1) <= C0*(k+1)
        have hPmul := Nat.mul_le_mul_right (k + 1) hP
        have hPmul' : (q - (k + 1)) * (Nat.choose (n + k - 2) k * (n + k - 1))
            ≤ Nat.choose (n + q - 3) (q - 1) * (k + 1) := by
          rw [← hcho]
          rwa [mul_assoc] at hPmul
        have hkey : (k + 1) * (q - k) ≤ (q - (k + 1)) * (n + k - 1) := by
          zify
          have h1 : ((q - (k + 1) : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have h2 : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
            rw [Nat.cast_sub (by omega)]
          have h3 : ((n + k - 1 : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n + k)]
            push_cast
            ring
          rw [h1, h2, h3]
          have h4 : (q : ℤ) + 1 ≤ n := by exact_mod_cast hn
          have h5 : (0 : ℤ) ≤ (q : ℤ) - (k : ℤ) - 2 := by omega
          nlinarith [mul_nonneg h5 (show (0 : ℤ) ≤ (q : ℤ) by positivity)]
        have hstep : (k + 1) * (q - k) * Nat.choose (n + k - 2) k
            ≤ (q - (k + 1)) * (n + k - 1) * Nat.choose (n + k - 2) k :=
          Nat.mul_le_mul_right _ hkey
        have hstep2 : (q - (k + 1)) * (n + k - 1) * Nat.choose (n + k - 2) k
            = (q - (k + 1)) * (Nat.choose (n + k - 2) k * (n + k - 1)) := by ring
        have hmul : (k + 1) * (q - k) * Nat.choose (n + k - 2) k
            ≤ Nat.choose (n + q - 3) (q - 1) * (k + 1) := by
          rw [hstep2] at hstep
          exact le_trans hstep hPmul'
        have hmul' : (k + 1) * ((q - k) * Nat.choose (n + k - 2) k)
            ≤ (k + 1) * Nat.choose (n + q - 3) (q - 1) := by
          calc (k + 1) * ((q - k) * Nat.choose (n + k - 2) k)
              = (k + 1) * (q - k) * Nat.choose (n + k - 2) k := by rw [mul_assoc]
            _ ≤ Nat.choose (n + q - 3) (q - 1) * (k + 1) := hmul
            _ = (k + 1) * Nat.choose (n + q - 3) (q - 1) := Nat.mul_comm _ _
        exact Nat.le_of_mul_le_mul_left hmul' (by omega)
  intro k hk2 hkq
  exact hmain (q - 1 - k) k (by omega) hk2 hkq

lemma Fk_nonpos (q n k : ℕ) (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q) : Fk q n k ≤ 0 := by
  have hn2 : 2 ≤ n := by omega
  rw [Fk_eq_FkS q n k hn2 hk2]
  by_cases hkq1 : k = q
  · rw [hkq1]
    unfold FkS
    simp
  · by_cases hkqm : k = q - 1
    · rw [hkqm]
      unfold FkS
      have hq1 : ((q : ℤ) - ((q - 1 : ℕ) : ℤ)) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast
        ring
      have harg : n + (q - 1) - 2 = n + q - 3 := by omega
      rw [hq1, harg]
      simp
    · have hb := F_binom_nat q n (by omega) hn k hk2 (by omega)
      have hbZ : ((q - k : ℕ) : ℤ) * (Nat.choose (n + k - 2) k : ℤ)
          ≤ (Nat.choose (n + q - 3) (q - 1) : ℤ) := by exact_mod_cast hb
      have hcast : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
        rw [Nat.cast_sub (by omega : k ≤ q)]
      unfold FkS
      rw [← hcast]
      linarith

lemma noB_neg (q n : ℕ) (hn : 2 ≤ n) : noB q n < 0 := by
  unfold noB
  have hn' : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * (n : ℤ) := by
    nlinarith [hn']
  have hC : (0 : ℤ) ≤ (Nat.choose (n + q - 3) (q - 1) : ℤ) := Nat.cast_nonneg _
  linarith

theorem large_n_equality (q n : ℕ) (hq : 5 ≤ q) (hn : q + 1 ≤ n) :
    max (maxF q n) (noB q n) = 0 ∧ Slack q n = 0 := by
  have hBq : Bq q n = Phi q n := Bq_eq_Phi q n (by omega) (by omega)
  have hBqm1 : Bq (q - 1) n = Phi (q - 1) n :=
    Bq_eq_Phi (q - 1) n (by omega) (by omega)
  have hDelta : Delta q n = 0 := by
    unfold Delta; rw [hBq]; ring
  have hDelta1 : Delta (q - 1) n = 0 := by
    unfold Delta; rw [hBqm1]; ring
  have hSlack : Slack q n = 0 := by
    unfold Slack; rw [hDelta, hDelta1]; ring
  have hmax : maxF q n = 0 := by
    apply le_antisymm
    · apply maxF_le q n (by omega)
      intro k hk2 hkq
      exact Fk_nonpos q n k (by omega) hn hk2 hkq
    · have hmem := le_maxF_of_mem q n (q - 1) (by omega) (by omega)
      have hval : Fk q n (q - 1) = 0 := by
        rw [Fk_eq_FkS q n (q - 1) (by omega) (by omega)]
        unfold FkS
        have hq1 : ((q : ℤ) - ((q - 1 : ℕ) : ℤ)) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]
          push_cast
          ring
        have harg : n + (q - 1) - 2 = n + q - 3 := by omega
        rw [hq1, harg]
        ring
      rwa [hval] at hmem
  have hnoB : noB q n < 0 := noB_neg q n (by omega)
  constructor
  · rw [hmax, max_eq_left hnoB.le]
  · exact hSlack



/-! ## Middle-interval ingredients: Lemmas 2a and 2c -/

lemma ratio_key_mid (q n j : ℕ) (hj1 : 1 ≤ j) (hjq : j + 3 ≤ q) (hn : q ≤ 2 * n) :
    j * (q - j + 1) ≤ (q - j) * (n + j - 1) := by
  zify
  have hqj : ((q - j : ℕ) : ℤ) = (q : ℤ) - (j : ℤ) := by
    rw [Nat.cast_sub (by omega)]
  have hnj : ((n + j - 1 : ℕ) : ℤ) = (n : ℤ) + (j : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n + j)]
    push_cast
    ring
  rw [hqj, hnj]
  have hnZ : (q : ℤ) ≤ 2 * (n : ℤ) := by exact_mod_cast hn
  have hjqZ : (j : ℤ) + 3 ≤ (q : ℤ) := by exact_mod_cast hjq
  have hA : (0 : ℤ) ≤ ((q : ℤ) - (j : ℤ)) * (2 * (n : ℤ) - (q : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have hB : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - (j : ℤ) - 2) :=
    mul_nonneg (by omega) (by omega)
  nlinarith [hA, hB]

lemma choose_ge_sq' (q n : ℕ) (hq : 5 ≤ q) (hnlo : (q + 1) / 2 ≤ n)
    (hnhi : n ≤ q - 1) :
    n ^ 2 ≤ Nat.choose (n + q - 3) (q - 2) := by
  have hn3 : 3 ≤ n := by omega
  by_cases hn : n = 3
  · subst n
    have hqle : q ≤ 6 := by omega
    interval_cases q <;> decide
  · have hn4 : 4 ≤ n := by omega
    have hN : n + 2 ≤ n + q - 3 := by omega
    have h1 : Nat.choose (n + 2) 3 ≤ Nat.choose (n + q - 3) 3 :=
      Nat.choose_le_choose 3 hN
    have h2 : Nat.choose (n + q - 3) 3 ≤ Nat.choose (n + q - 3) (n - 1) := by
      apply choose_le_choose_of_le_half (N := n + q - 3) (s := n - 1) (r := 3)
      · omega
      · omega
    have hsym : Nat.choose (n + q - 3) (q - 2) = Nat.choose (n + q - 3) (n - 1) := by
      have h := Nat.choose_symm (n := n + q - 3) (k := q - 2) (by omega)
      have hsub : n + q - 3 - (q - 2) = n - 1 := by omega
      rw [hsub] at h
      exact h.symm
    rw [hsym]
    exact le_trans (sq_le_choose3 n (by omega)) (le_trans h1 h2)

lemma two_mul_choose_ge (q n : ℕ) (hq : 5 ≤ q) (hn : (q + 1) / 2 ≤ n) :
    ∀ k, 1 ≤ k → k ≤ q - 3 →
      2 * Nat.choose (n + q - 3) (q - 2)
        ≥ (q - k) * Nat.choose (n + k - 1) k := by
  have hn2 : q ≤ 2 * n := by omega
  have hmain : ∀ d k, q - 3 = k + d → 1 ≤ k → k ≤ q - 3 →
      (q - k) * Nat.choose (n + k - 1) k ≤ 2 * Nat.choose (n + q - 3) (q - 2) := by
    intro d
    induction d with
    | zero =>
        intro k hk hk1 hkq
        have hk' : k = q - 3 := by omega
        rw [hk']
        have hqk : q - (q - 3) = 3 := by omega
        rw [hqk]
        have hrel : Nat.choose (n + q - 3) (q - 2) * (q - 2)
            = Nat.choose (n + q - 4) (q - 3) * (n + q - 3) := by
          have h := choose_succ_mul_nat' (n + 1) (q - 2) (by omega) (by omega)
          have e1 : (n + 1) + (q - 2) - 2 = n + q - 3 := by omega
          have e2 : (n + 1) + (q - 2) - 3 = n + q - 4 := by omega
          have e3 : q - 2 - 1 = q - 3 := by omega
          simpa [e1, e2, e3] using h
        have hgeq : 3 * (q - 2) ≤ 2 * (n + q - 3) := by omega
        have hrel2 : 2 * Nat.choose (n + q - 3) (q - 2) * (q - 2)
            = Nat.choose (n + q - 4) (q - 3) * (2 * (n + q - 3)) := by
          calc 2 * Nat.choose (n + q - 3) (q - 2) * (q - 2)
              = 2 * (Nat.choose (n + q - 3) (q - 2) * (q - 2)) := by ring
            _ = 2 * (Nat.choose (n + q - 4) (q - 3) * (n + q - 3)) := by rw [hrel]
            _ = Nat.choose (n + q - 4) (q - 3) * (2 * (n + q - 3)) := by ring
        have h3 : (3 * Nat.choose (n + q - 4) (q - 3)) * (q - 2)
            ≤ (2 * Nat.choose (n + q - 3) (q - 2)) * (q - 2) := by
          calc (3 * Nat.choose (n + q - 4) (q - 3)) * (q - 2)
              = Nat.choose (n + q - 4) (q - 3) * (3 * (q - 2)) := by ring
            _ ≤ Nat.choose (n + q - 4) (q - 3) * (2 * (n + q - 3)) :=
                Nat.mul_le_mul_left _ hgeq
            _ = 2 * Nat.choose (n + q - 3) (q - 2) * (q - 2) := by rw [← hrel2]
        have harg2 : n + (q - 3) - 1 = n + q - 4 := by omega
        rw [harg2]
        have hq2pos : 0 < q - 2 := by omega
        exact Nat.le_of_mul_le_mul_right h3 hq2pos
    | succ d ih =>
        intro k hk hk1 hkq
        have hk1' : q - 3 = (k + 1) + d := by omega
        have hP := ih (k + 1) hk1' (by omega) (by omega)
        have hcho := choose_succ_mul_nat n (k + 1) (by omega) (by omega)
        have e1 : n + (k + 1) - 1 = n + k := by omega
        have e2 : n + (k + 1) - 2 = n + k - 1 := by omega
        have e3 : (k + 1) - 1 = k := by omega
        rw [e1, e2, e3] at hcho
        have hPmul := Nat.mul_le_mul_right (k + 1) hP
        have hPmul' : (q - (k + 1)) * (Nat.choose (n + k - 1) k * (n + k))
            ≤ (2 * Nat.choose (n + q - 3) (q - 2)) * (k + 1) := by
          rw [← hcho]
          rwa [mul_assoc] at hPmul
        have hkey := ratio_key_mid q n (k + 1) (by omega) (by omega) hn2
        have hkey' : (k + 1) * (q - k) ≤ (q - (k + 1)) * (n + k) := by
          simpa [show q - (k + 1) + 1 = q - k by omega,
                 show n + (k + 1) - 1 = n + k by omega] using hkey
        have hstep : (k + 1) * (q - k) * Nat.choose (n + k - 1) k
            ≤ (q - (k + 1)) * (n + k) * Nat.choose (n + k - 1) k :=
          Nat.mul_le_mul_right _ hkey'
        have hstep2 : (q - (k + 1)) * (n + k) * Nat.choose (n + k - 1) k
            = (q - (k + 1)) * (Nat.choose (n + k - 1) k * (n + k)) := by ring
        have hmul : (k + 1) * (q - k) * Nat.choose (n + k - 1) k
            ≤ (2 * Nat.choose (n + q - 3) (q - 2)) * (k + 1) := by
          rw [hstep2] at hstep
          exact le_trans hstep hPmul'
        have hmul' : (k + 1) * ((q - k) * Nat.choose (n + k - 1) k)
            ≤ (k + 1) * (2 * Nat.choose (n + q - 3) (q - 2)) := by
          calc (k + 1) * ((q - k) * Nat.choose (n + k - 1) k)
              = (k + 1) * (q - k) * Nat.choose (n + k - 1) k := by rw [mul_assoc]
            _ ≤ (2 * Nat.choose (n + q - 3) (q - 2)) * (k + 1) := hmul
            _ = (k + 1) * (2 * Nat.choose (n + q - 3) (q - 2)) := Nat.mul_comm _ _
        exact Nat.le_of_mul_le_mul_left hmul' (by omega)
  intro k hk1 hkq
  exact hmain (q - 3 - k) k (by omega) hk1 hkq


/-! ## Lemma 2b ingredients: exact binomial products and `S >= n^2` -/

lemma twentyfour_mul_choose4 (n : ℕ) :
    24 * Nat.choose (n + 2) 4 = (n + 2) * (n + 1) * n * (n - 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) 3
  have earg : n + 2 - 3 = n - 1 := by omega
  rw [earg] at h
  have h6 := six_mul_choose3 n
  calc 24 * Nat.choose (n + 2) 4
      = 6 * (Nat.choose (n + 2) 4 * 4) := by ring
    _ = 6 * (Nat.choose (n + 2) 3 * (n - 1)) := by rw [h]
    _ = (6 * Nat.choose (n + 2) 3) * (n - 1) := by ring
    _ = ((n + 2) * (n + 1) * n) * (n - 1) := by rw [h6]
    _ = (n + 2) * (n + 1) * n * (n - 1) := by ring

lemma one_twenty_mul_choose5 (n : ℕ) :
    120 * Nat.choose (n + 2) 5 = (n + 2) * (n + 1) * n * (n - 1) * (n - 2) := by
  have h := Nat.choose_succ_right_eq (n + 2) 4
  have earg : n + 2 - 4 = n - 2 := by omega
  rw [earg] at h
  have h4 := twentyfour_mul_choose4 n
  calc 120 * Nat.choose (n + 2) 5
      = 24 * (Nat.choose (n + 2) 5 * 5) := by ring
    _ = 24 * (Nat.choose (n + 2) 4 * (n - 2)) := by rw [h]
    _ = (24 * Nat.choose (n + 2) 4) * (n - 2) := by ring
    _ = ((n + 2) * (n + 1) * n * (n - 1)) * (n - 2) := by rw [h4]
    _ = (n + 2) * (n + 1) * n * (n - 1) * (n - 2) := by ring

lemma choose5_ge_cube (n : ℕ) (hn : 15 ≤ n) :
    n ^ 3 ≤ Nat.choose (n + 2) 5 := by
  have h := one_twenty_mul_choose5 n
  zify
  have hZ : (120 : ℤ) * (Nat.choose (n + 2) 5 : ℤ)
      = ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    -- n-1, n-2 casts need n≥1, n≥2
    have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [e1, e2] at hcast
    exact hcast
  have hnZ : (15 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hfacEq : ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)
      - 120 * (n : ℤ) ^ 3
      = (n : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 125) + 4) := by ring
  have hsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 125) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hfac : (0 : ℤ) ≤ ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) *
      ((n : ℤ) - 1) * ((n : ℤ) - 2) - 120 * (n : ℤ) ^ 3 := by
    rw [hfacEq]
    exact mul_nonneg (by omega) (by linarith)
  nlinarith [hZ, hfac]

lemma S_mul_eq (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (hnhi : n ≤ q - 1) :
    (q - 1) * (Nat.choose (n + q - 3) (q - 2) - Nat.choose (n + q - 3) (q - 1))
      = (q - n) * Nat.choose (n + q - 3) (q - 2) := by
  have hrel := Nat.choose_succ_right_eq (n + q - 3) (q - 2)
  have hq2 : q - 2 + 1 = q - 1 := by omega
  have hsub : n + q - 3 - (q - 2) = n - 1 := by omega
  rw [hq2, hsub] at hrel
  have hrelZ : (Nat.choose (n + q - 3) (q - 1) : ℤ) * ((q : ℤ) - 1)
      = (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((n : ℤ) - 1) := by
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hrel
    push_cast at hcast
    have e1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
    have e2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [e1, e2] at hcast
    exact hcast
  have hle : Nat.choose (n + q - 3) (q - 1) ≤ Nat.choose (n + q - 3) (q - 2) := by
    have h1 : Nat.choose (n + q - 3) (q - 1) = Nat.choose (n + q - 3) (n - 2) := by
      have h := Nat.choose_symm (n := n + q - 3) (k := q - 1) (by omega)
      have hsub' : n + q - 3 - (q - 1) = n - 2 := by omega
      rw [hsub'] at h
      exact h.symm
    have h2 : Nat.choose (n + q - 3) (q - 2) = Nat.choose (n + q - 3) (n - 1) := by
      have h := Nat.choose_symm (n := n + q - 3) (k := q - 2) (by omega)
      have hsub' : n + q - 3 - (q - 2) = n - 1 := by omega
      rw [hsub'] at h
      exact h.symm
    rw [h1, h2]
    apply choose_le_choose_of_le_half (N := n + q - 3) (s := n - 1) (r := n - 2)
    · omega
    · omega
  have hqn : ((q - n : ℕ) : ℤ) = (q : ℤ) - (n : ℤ) := by
    rw [Nat.cast_sub (by omega : n ≤ q)]
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
  zify
  rw [Nat.cast_sub hle, hqn, hq1]
  nlinarith [hrelZ]

lemma choose_diff_ge_sq (q n : ℕ) (hq : 16 ≤ q) (hn10 : 10 ≤ n)
    (hnlo : (q + 1) / 2 ≤ n) (hnhi : n ≤ q - 1) :
    n ^ 2 ≤ Nat.choose (n + q - 3) (q - 2) - Nat.choose (n + q - 3) (q - 1) := by
  have hq2 : 2 ≤ q := by omega
  have hn2 : 2 ≤ n := by omega
  have hcross := S_mul_eq q n hq2 hn2 hnhi
  have hsym : Nat.choose (n + q - 3) (q - 2) = Nat.choose (n + q - 3) (n - 1) := by
    have h := Nat.choose_symm (n := n + q - 3) (k := q - 2) (by omega)
    have hsub : n + q - 3 - (q - 2) = n - 1 := by omega
    rw [hsub] at h
    exact h.symm
  have hmain : (q - 1) * n ^ 2 ≤ (q - n) * Nat.choose (n + q - 3) (q - 2) := by
    by_cases hn14 : n ≤ 14
    · have hN : n + 2 ≤ n + q - 3 := by omega
      have hC4le : Nat.choose (n + 2) 4 ≤ Nat.choose (n + q - 3) (n - 1) := by
        have h1 : Nat.choose (n + 2) 4 ≤ Nat.choose (n + q - 3) 4 :=
          Nat.choose_le_choose 4 hN
        have h2 : Nat.choose (n + q - 3) 4 ≤ Nat.choose (n + q - 3) (n - 1) := by
          apply choose_le_choose_of_le_half (N := n + q - 3) (s := n - 1) (r := 4)
          · omega
          · omega
        exact le_trans h1 h2
      have hC4le' : Nat.choose (n + 2) 4 ≤ Nat.choose (n + q - 3) (q - 2) := by
        rwa [← hsym] at hC4le
      have hfinite : 15 * n ^ 2 ≤ (16 - n) * Nat.choose (n + 2) 4 := by
        interval_cases n <;> decide
      have hC4sq : n ^ 2 ≤ Nat.choose (n + 2) 4 := by
        interval_cases n <;> decide
      have h1Z : (15 : ℤ) * (n : ℤ) ^ 2
          ≤ ((16 : ℤ) - (n : ℤ)) * (Nat.choose (n + 2) 4 : ℤ) := by
        have hcast : (15 : ℤ) * (n : ℤ) ^ 2
            ≤ ((16 - n : ℕ) : ℤ) * (Nat.choose (n + 2) 4 : ℤ) := by
          exact_mod_cast hfinite
        have e : ((16 - n : ℕ) : ℤ) = 16 - (n : ℤ) := by
          rw [Nat.cast_sub (by omega : n ≤ 16)]; norm_num
        rwa [e] at hcast
      have h2Z : (n : ℤ) ^ 2 ≤ (Nat.choose (n + 2) 4 : ℤ) := by exact_mod_cast hC4sq
      have hq16Z : (16 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      have hstepZ : ((q : ℤ) - 1) * (n : ℤ) ^ 2
          ≤ ((q : ℤ) - (n : ℤ)) * (Nat.choose (n + 2) 4 : ℤ) := by
        nlinarith [h1Z, h2Z, hq16Z,
          mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - 16 by linarith)
            (show (0 : ℤ) ≤ (Nat.choose (n + 2) 4 : ℤ) - (n : ℤ) ^ 2 by linarith)]
      have hstep : (q - 1) * n ^ 2 ≤ (q - n) * Nat.choose (n + 2) 4 := by
        have e1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have e2 : ((q - n : ℕ) : ℤ) = (q : ℤ) - (n : ℤ) := by
          rw [Nat.cast_sub (by omega : n ≤ q)]
        have hZ : (((q - 1) * n ^ 2 : ℕ) : ℤ) ≤ (((q - n) * Nat.choose (n + 2) 4 : ℕ) : ℤ) := by
          push_cast
          rw [e1, e2]
          exact hstepZ
        exact_mod_cast hZ
      exact le_trans hstep (Nat.mul_le_mul_left _ hC4le')
    · have hn15 : 15 ≤ n := by omega
      have hN : n + 2 ≤ n + q - 3 := by omega
      have hC5le : Nat.choose (n + 2) 5 ≤ Nat.choose (n + q - 3) (n - 1) := by
        have h1 : Nat.choose (n + 2) 5 ≤ Nat.choose (n + q - 3) 5 :=
          Nat.choose_le_choose 5 hN
        have h2 : Nat.choose (n + q - 3) 5 ≤ Nat.choose (n + q - 3) (n - 1) := by
          apply choose_le_choose_of_le_half (N := n + q - 3) (s := n - 1) (r := 5)
          · omega
          · omega
        exact le_trans h1 h2
      have hC5le' : Nat.choose (n + 2) 5 ≤ Nat.choose (n + q - 3) (q - 2) := by
        rwa [← hsym] at hC5le
      have hcube := choose5_ge_cube n hn15
      have hfacZ : ((q : ℤ) - 1) * (n : ℤ) ^ 2 ≤ ((q : ℤ) - (n : ℤ)) * (n : ℤ) ^ 3 := by
        have hnZ : (15 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn15
        have hqZ : (n : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast (by omega : n + 1 ≤ q)
        have hprod : (0 : ℤ) ≤ ((n : ℤ) - 1) * ((q : ℤ) - (n : ℤ) - 1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith [hprod]
      have hfac : (q - 1) * n ^ 2 ≤ (q - n) * n ^ 3 := by
        have e1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have e2 : ((q - n : ℕ) : ℤ) = (q : ℤ) - (n : ℤ) := by
          rw [Nat.cast_sub (by omega : n ≤ q)]
        have hZ : (((q - 1) * n ^ 2 : ℕ) : ℤ) ≤ (((q - n) * n ^ 3 : ℕ) : ℤ) := by
          push_cast
          rw [e1, e2]
          exact hfacZ
        exact_mod_cast hZ
      exact le_trans hfac (le_trans (Nat.mul_le_mul_left _ hcube)
        (Nat.mul_le_mul_left _ hC5le'))
  have hmul : (q - 1) * n ^ 2 ≤ (q - 1) * (Nat.choose (n + q - 3) (q - 2)
      - Nat.choose (n + q - 3) (q - 1)) := by
    rw [hcross]
    exact hmain
  have hpos : 0 < q - 1 := by omega
  exact Nat.le_of_mul_le_mul_left hmul hpos


/-! ## Lemma 4: the middle-interval minimizer `k = q-2` -/

lemma choose_adj_le (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (hnhi : n ≤ q - 1) :
    Nat.choose (n + q - 3) (q - 1) ≤ Nat.choose (n + q - 3) (q - 2) := by
  have h1 : Nat.choose (n + q - 3) (q - 1) = Nat.choose (n + q - 3) (n - 2) := by
    have h := Nat.choose_symm (n := n + q - 3) (k := q - 1) (by omega)
    have hsub' : n + q - 3 - (q - 1) = n - 2 := by omega
    rw [hsub'] at h
    exact h.symm
  have h2 : Nat.choose (n + q - 3) (q - 2) = Nat.choose (n + q - 3) (n - 1) := by
    have h := Nat.choose_symm (n := n + q - 3) (k := q - 2) (by omega)
    have hsub' : n + q - 3 - (q - 2) = n - 1 := by omega
    rw [hsub'] at h
    exact h.symm
  rw [h1, h2]
  apply choose_le_choose_of_le_half (N := n + q - 3) (s := n - 1) (r := n - 2)
  · omega
  · omega

lemma Bq_mid (q n : ℕ) (hq : 16 ≤ q) (hn10 : 10 ≤ n)
    (hnlo : (q + 1) / 2 ≤ n) (hnhi : n ≤ q - 1) :
    Bq q n = 2 * ((n : ℤ) ^ 2 - (Nat.choose (n + q - 3) (q - 2) : ℤ)) := by
  set P : ℤ := 2 * ((n : ℤ) ^ 2 - (Nat.choose (n + q - 3) (q - 2) : ℤ)) with hP
  apply le_antisymm
  · have h := Bq_le_bterm q n (q - 2) (by omega) (by omega)
    have heq : bterm q n (q - 2) = P := by
      unfold bterm
      rw [hP]
      have e1 : ((q : ℤ) - ((q - 2 : ℕ) : ℤ)) = 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ q)]
        push_cast
        ring
      have e2 : n + (q - 2) - 1 = n + q - 3 := by omega
      rw [e1, e2]
    rwa [heq] at h
  · apply Bq_ge_of_all q n P (by omega)
    intro k hk1 hkq
    by_cases hk : k = q - 2
    · rw [hk]
      unfold bterm
      rw [hP]
      have e1 : ((q : ℤ) - ((q - 2 : ℕ) : ℤ)) = 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ q)]
        push_cast
        ring
      have e2 : n + (q - 2) - 1 = n + q - 3 := by omega
      rw [e1, e2]
    · by_cases hkq1 : k = q
      · rw [hkq1, bterm_self]
        have hcs := choose_ge_sq' q n (by omega) hnlo hnhi
        have hcsZ : (n : ℤ) ^ 2 ≤ (Nat.choose (n + q - 3) (q - 2) : ℤ) := by
          exact_mod_cast hcs
        rw [hP]
        linarith
      · by_cases hkqm1 : k = q - 1
        · rw [hkqm1]
          have hbm := bterm_q_minus_one q n (by omega)
          rw [hbm]
          have hS := choose_diff_ge_sq q n hq hn10 hnlo hnhi
          have hle := choose_adj_le q n (by omega) (by omega) hnhi
          have hS' : (n : ℤ) ^ 2 ≤ (Nat.choose (n + q - 3) (q - 2) : ℤ)
              - (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
            have hcast : (n : ℤ) ^ 2 ≤ ((Nat.choose (n + q - 3) (q - 2)
                - Nat.choose (n + q - 3) (q - 1)) : ℕ) := by exact_mod_cast hS
            rwa [Nat.cast_sub hle] at hcast
          have hpascal : Nat.choose (n + q - 2) (q - 1)
              = Nat.choose (n + q - 3) (q - 1) + Nat.choose (n + q - 3) (q - 2) := by
            have h := Nat.choose_succ_succ (n + q - 3) (q - 2)
            simp only [Nat.succ_eq_add_one] at h
            have e1 : n + q - 3 + 1 = n + q - 2 := by omega
            have e2 : q - 2 + 1 = q - 1 := by omega
            rw [e1, e2] at h
            rw [h, Nat.add_comm]
          have hpascalZ : (Nat.choose (n + q - 2) (q - 1) : ℤ)
              = (Nat.choose (n + q - 3) (q - 1) : ℤ)
                + (Nat.choose (n + q - 3) (q - 2) : ℤ) := by exact_mod_cast hpascal
          unfold Phi
          rw [hP, hpascalZ]
          linarith
        · have hkq3 : k ≤ q - 3 := by omega
          have hbm := two_mul_choose_ge q n (by omega) hnlo k hk1 hkq3
          have hbmZ : ((q - k : ℕ) : ℤ) * (Nat.choose (n + k - 1) k : ℤ)
              ≤ 2 * (Nat.choose (n + q - 3) (q - 2) : ℤ) := by exact_mod_cast hbm
          have ecast : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
            rw [Nat.cast_sub (by omega : k ≤ q)]
          have hbmZ' : ((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 1) k : ℤ)
              ≤ 2 * (Nat.choose (n + q - 3) (q - 2) : ℤ) := by
            rwa [ecast] at hbmZ
          have hqk : (0 : ℤ) ≤ (q : ℤ) - (k : ℤ) - 2 := by omega
          have hsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
          unfold bterm
          rw [hP]
          nlinarith [hbmZ', hqk, hsq, mul_nonneg hqk hsq]


/-! ## Middle interval: monotonicity of `h_k`, `Slack = F_{q-2}`, and `maxF` -/

lemma choose_shift_mul (n k : ℕ) (hn : 2 ≤ n) :
    Nat.choose (n + k - 1) (k + 1) * (k + 1)
      = Nat.choose (n + k - 2) k * (n + k - 1) := by
  have hp := Nat.choose_succ_succ (n + k - 2) k
  simp only [Nat.succ_eq_add_one] at hp
  have e1 : n + k - 2 + 1 = n + k - 1 := by omega
  rw [e1] at hp
  have hr := Nat.choose_succ_right_eq (n + k - 2) k
  have hsub : n + k - 2 - k = n - 2 := by omega
  rw [hsub] at hr
  rw [hp, Nat.add_mul, hr, ← Nat.mul_add]
  congr 1
  omega

lemma h_mono (q n k : ℕ) (hk2 : 2 ≤ k) (hkq3 : k ≤ q - 3)
    (hnlo : (q + 3) / 2 ≤ n) :
    (q - k) * Nat.choose (n + k - 2) k
      ≤ (q - k - 1) * Nat.choose (n + k - 1) (k + 1) := by
  have hn2 : 2 ≤ n := by omega
  have hcho := choose_shift_mul n k hn2
  have hkey : (k + 1) * (q - k) ≤ (q - k - 1) * (n + k - 1) := by
    zify
    have e1 : ((q - k - 1 : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q - k), Nat.cast_sub (by omega : k ≤ q)]
      push_cast; ring
    have e2 : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
      rw [Nat.cast_sub (by omega : k ≤ q)]
    have e3 : ((n + k - 1 : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n + k)]; push_cast; ring
    rw [e1, e2, e3]
    have ht2 : (2 : ℤ) ≤ (q : ℤ) - (k : ℤ) - 1 := by omega
    have hn1 : (q : ℤ) ≤ 2 * ((n : ℤ) - 1) := by
      have hdiv : q + 3 ≤ n * 2 + 1 :=
        (Nat.div_le_iff_le_mul (by norm_num : 0 < 2)).mp hnlo
      have h2 : q + 2 ≤ 2 * n := by omega
      have h2Z : (q : ℤ) + 2 ≤ 2 * (n : ℤ) := by exact_mod_cast h2
      linarith
    have hdiff : ((q : ℤ) - (k : ℤ) - 1) * ((n : ℤ) + (k : ℤ) - 1)
        - ((k : ℤ) + 1) * ((q : ℤ) - (k : ℤ))
        = ((q : ℤ) - (k : ℤ) - 1) * ((n : ℤ) - 1) - (q : ℤ) := by ring
    have hprod : (0 : ℤ) ≤ ((q : ℤ) - (k : ℤ) - 1 - 2) * ((n : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [ht2, hn1, hdiff, hprod]
  have hstep : (k + 1) * (q - k) * Nat.choose (n + k - 2) k
      ≤ (q - k - 1) * (n + k - 1) * Nat.choose (n + k - 2) k :=
    Nat.mul_le_mul_right _ hkey
  have hstep2 : (q - k - 1) * (n + k - 1) * Nat.choose (n + k - 2) k
      = (q - k - 1) * (Nat.choose (n + k - 1) (k + 1) * (k + 1)) := by
    rw [hcho]
    ring
  have hmul : (k + 1) * (q - k) * Nat.choose (n + k - 2) k
      ≤ (q - k - 1) * Nat.choose (n + k - 1) (k + 1) * (k + 1) := by
    rw [hstep2] at hstep
    simpa [mul_assoc] using hstep
  have hmul' : (k + 1) * ((q - k) * Nat.choose (n + k - 2) k)
      ≤ (k + 1) * ((q - k - 1) * Nat.choose (n + k - 1) (k + 1)) := by
    calc (k + 1) * ((q - k) * Nat.choose (n + k - 2) k)
        = (k + 1) * (q - k) * Nat.choose (n + k - 2) k := by rw [mul_assoc]
      _ ≤ (q - k - 1) * Nat.choose (n + k - 1) (k + 1) * (k + 1) := hmul
      _ = (k + 1) * ((q - k - 1) * Nat.choose (n + k - 1) (k + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul' (by omega)

lemma h_le_last (q n : ℕ) (hq : 5 ≤ q) (hnlo : (q + 3) / 2 ≤ n) :
    ∀ k, 2 ≤ k → k ≤ q - 2 →
      (q - k) * Nat.choose (n + k - 2) k
        ≤ 2 * Nat.choose (n + q - 4) (q - 2) := by
  have hmain : ∀ d k, q - 2 = k + d → 2 ≤ k → k ≤ q - 2 →
      (q - k) * Nat.choose (n + k - 2) k
        ≤ 2 * Nat.choose (n + q - 4) (q - 2) := by
    intro d
    induction d with
    | zero =>
        intro k hk hk2 hkq
        have hk' : k = q - 2 := by omega
        rw [hk']
        have h1 : q - (q - 2) = 2 := by omega
        rw [h1]
        have h2 : n + (q - 2) - 2 = n + q - 4 := by omega
        rw [h2]
    | succ d ih =>
        intro k hk hk2 hkq
        have hk1' : q - 2 = (k + 1) + d := by omega
        have h1 := h_mono q n k hk2 (by omega) hnlo
        have h2 := ih (k + 1) hk1' (by omega) (by omega)
        exact le_trans h1 h2
  intro k hk2 hkq
  exact hmain (q - 2 - k) k (by omega) hk2 hkq

lemma FkS_qm2_eq (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    FkS q n (q - 2)
      = (Nat.choose (n + q - 4) (q - 2) : ℤ)
        - (Nat.choose (n + q - 4) (q - 1) : ℤ) := by
  unfold FkS
  have e1 : ((q : ℤ) - ((q - 2 : ℕ) : ℤ)) = 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
  have e2 : n + (q - 2) - 2 = n + q - 4 := by omega
  rw [e1, e2]
  have hp : Nat.choose (n + q - 3) (q - 1)
      = Nat.choose (n + q - 4) (q - 2) + Nat.choose (n + q - 4) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 4) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    have ea : n + q - 4 + 1 = n + q - 3 := by omega
    have eb : q - 2 + 1 = q - 1 := by omega
    rw [ea, eb] at h
    exact h
  have hpZ : (Nat.choose (n + q - 3) (q - 1) : ℤ)
      = (Nat.choose (n + q - 4) (q - 2) : ℤ)
        + (Nat.choose (n + q - 4) (q - 1) : ℤ) := by exact_mod_cast hp
  rw [hpZ]
  ring

lemma FkS_qm2_pos (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) (hnhi : n ≤ q - 2) :
    0 < FkS q n (q - 2) := by
  rw [FkS_qm2_eq q n (by omega) (by omega)]
  set B := Nat.choose (n + q - 4) (q - 2) with hB
  set C := Nat.choose (n + q - 4) (q - 1) with hC
  have hrel := Nat.choose_succ_right_eq (n + q - 4) (q - 2)
  have e1 : q - 2 + 1 = q - 1 := by omega
  rw [e1] at hrel
  have hsub : n + q - 4 - (q - 2) = n - 2 := by omega
  rw [hsub] at hrel
  rw [← hB, ← hC] at hrel
  have hBpos : 0 < B := by
    apply Nat.choose_pos
    omega
  have hlt : n - 2 < q - 1 := by omega
  have hmul_lt : B * (n - 2) < B * (q - 1) :=
    Nat.mul_lt_mul_of_pos_left hlt hBpos
  have hCB : C < B := by
    have hlt2 : C * (q - 1) < B * (q - 1) := by
      rw [hrel]
      exact hmul_lt
    exact Nat.lt_of_mul_lt_mul_right hlt2
  have hCBZ : (C : ℤ) < (B : ℤ) := by exact_mod_cast hCB
  change (B : ℤ) - (C : ℤ) > 0
  linarith

lemma Slack_mid (q n : ℕ) (hq : 17 ≤ q) (hn10 : 10 ≤ n)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) :
    Slack q n = FkS q n (q - 2) := by
  have hBq : Bq q n = 2 * ((n : ℤ) ^ 2 - (Nat.choose (n + q - 3) (q - 2) : ℤ)) :=
    Bq_mid q n (by omega) hn10 (by omega) (by omega)
  have hBqm1 : Bq (q - 1) n
      = 2 * ((n : ℤ) ^ 2 - (Nat.choose (n + q - 4) (q - 3) : ℤ)) := by
    have h := Bq_mid (q - 1) n (by omega) hn10 (by omega) (by omega)
    simpa [show n + (q - 1) - 3 = n + q - 4 by omega,
           show q - 1 - 2 = q - 3 by omega] using h
  have hp1 : Nat.choose (n + q - 2) (q - 1)
      = Nat.choose (n + q - 3) (q - 2) + Nat.choose (n + q - 3) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 3) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    have ea : n + q - 3 + 1 = n + q - 2 := by omega
    have eb : q - 2 + 1 = q - 1 := by omega
    rw [ea, eb] at h
    exact h
  have hp2 : Nat.choose (n + q - 3) (q - 2)
      = Nat.choose (n + q - 4) (q - 3) + Nat.choose (n + q - 4) (q - 2) := by
    have h := Nat.choose_succ_succ (n + q - 4) (q - 3)
    simp only [Nat.succ_eq_add_one] at h
    have ea : n + q - 4 + 1 = n + q - 3 := by omega
    have eb : q - 3 + 1 = q - 2 := by omega
    rw [ea, eb] at h
    exact h
  have hp1Z : (Nat.choose (n + q - 2) (q - 1) : ℤ)
      = (Nat.choose (n + q - 3) (q - 2) : ℤ) + (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
    exact_mod_cast hp1
  have hp2Z : (Nat.choose (n + q - 3) (q - 2) : ℤ)
      = (Nat.choose (n + q - 4) (q - 3) : ℤ) + (Nat.choose (n + q - 4) (q - 2) : ℤ) := by
    exact_mod_cast hp2
  have hp3 : Nat.choose (n + q - 3) (q - 1)
      = Nat.choose (n + q - 4) (q - 2) + Nat.choose (n + q - 4) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 4) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    have ea : n + q - 4 + 1 = n + q - 3 := by omega
    have eb : q - 2 + 1 = q - 1 := by omega
    rw [ea, eb] at h
    exact h
  have hp3Z : (Nat.choose (n + q - 3) (q - 1) : ℤ)
      = (Nat.choose (n + q - 4) (q - 2) : ℤ) + (Nat.choose (n + q - 4) (q - 1) : ℤ) := by
    exact_mod_cast hp3
  unfold Slack Delta Phi
  rw [hBq, hBqm1]
  rw [FkS_qm2_eq q n (by omega) (by omega)]
  simp only [show n + (q - 1) - 2 = n + q - 3 by omega,
             show q - 1 - 1 = q - 2 by omega]
  linarith [hp1Z, hp2Z, hp3Z]

lemma maxF_mid (q n : ℕ) (hq : 17 ≤ q) (hn10 : 10 ≤ n)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) :
    maxF q n = Fk q n (q - 2) := by
  have hpos : 0 < FkS q n (q - 2) := FkS_qm2_pos q n (by omega) (by omega) hnhi
  have hpos' : 0 < Fk q n (q - 2) := by
    rw [Fk_eq_FkS q n (q - 2) (by omega) (by omega)]
    exact hpos
  have hle : maxF q n ≤ Fk q n (q - 2) := by
    apply maxF_le q n (by omega)
    intro k hk2 hkq
    rw [Fk_eq_FkS q n k (by omega) hk2]
    rw [Fk_eq_FkS q n (q - 2) (by omega) (by omega)]
    unfold FkS
    by_cases hk : k ≤ q - 2
    · have hh := h_le_last q n (by omega) hnlo k hk2 hk
      -- hh : (q-k) C(n+k-2,k) ≤ 2 C(n+q-4,q-2)
      have hcast : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
        rw [Nat.cast_sub (by omega : k ≤ q)]
      have hcast2 : ((q : ℤ) - ((q - 2 : ℕ) : ℤ)) = 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
      have hhZ : ((q - k : ℕ) : ℤ) * (Nat.choose (n + k - 2) k : ℤ)
          ≤ (2 : ℤ) * (Nat.choose (n + q - 4) (q - 2) : ℤ) := by exact_mod_cast hh
      rw [hcast] at hhZ
      have e2 : n + (q - 2) - 2 = n + q - 4 := by omega
      rw [hcast2, e2]
      linarith
    · have hkq' : k = q - 1 ∨ k = q := by omega
      rcases hkq' with hk1 | hk1
      · rw [hk1]
        -- k = q-1 : F = 0
        have hq1 : ((q : ℤ) - ((q - 1 : ℕ) : ℤ)) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
        have e2 : n + (q - 1) - 2 = n + q - 3 := by omega
        have h1 : (q : ℤ) - ((q - 1 : ℕ) : ℤ) = 1 := hq1
        rw [h1, e2]
        -- need C(n+q-3,q-1) - C(n+q-3,q-1) inequality with q-2 side
        have e3 : n + (q - 2) - 2 = n + q - 4 := by omega
        have hcast2 : ((q : ℤ) - ((q - 2 : ℕ) : ℤ)) = 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
        rw [hcast2, e3]
        -- F_{q-2} in FkS form is 2*C(n+q-4,q-2)-C(n+q-3,q-1); need 0 ≤ that
        have : 0 < 2 * (Nat.choose (n + q - 4) (q - 2) : ℤ)
            - (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
          have hps := FkS_qm2_pos q n (by omega) (by omega) hnhi
          rw [FkS_qm2_eq q n (by omega) (by omega)] at hps
          -- hps : 0 < B - C where B=C(n+q-4,q-2), C=C(n+q-4,q-1)
          have hp : Nat.choose (n + q - 3) (q - 1)
              = Nat.choose (n + q - 4) (q - 2) + Nat.choose (n + q - 4) (q - 1) := by
            have h := Nat.choose_succ_succ (n + q - 4) (q - 2)
            simp only [Nat.succ_eq_add_one] at h
            have ea : n + q - 4 + 1 = n + q - 3 := by omega
            have eb : q - 2 + 1 = q - 1 := by omega
            rw [ea, eb] at h
            exact h
          have hpZ : (Nat.choose (n + q - 3) (q - 1) : ℤ)
              = (Nat.choose (n + q - 4) (q - 2) : ℤ)
                + (Nat.choose (n + q - 4) (q - 1) : ℤ) := by exact_mod_cast hp
          rw [hpZ]
          linarith
        linarith
      · rw [hk1]
        -- k = q : F = -C < 0, and F_{q-2} > 0
        have hq0 : ((q : ℤ) - (q : ℤ)) = 0 := by ring
        have e2 : n + q - 2 = n + q - 2 := rfl
        rw [hq0]
        have hcast2 : ((q : ℤ) - ((q - 2 : ℕ) : ℤ)) = 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
        have e3 : n + (q - 2) - 2 = n + q - 4 := by omega
        rw [hcast2, e3]
        have hFpos : 0 < Fk q n (q - 2) := hpos'
        rw [Fk_eq_FkS q n (q - 2) (by omega) (by omega)] at hFpos
        rw [FkS_qm2_eq q n (by omega) (by omega)] at hFpos
        -- target after rw: 0*C - C(n+q-3,q-1) ≤ 2*C(n+q-4,q-2) - C(n+q-3,q-1)
        have hcnon : (0 : ℤ) ≤ (Nat.choose (n + q - 3) (q - 1) : ℤ) := Nat.cast_nonneg _
        have hp : Nat.choose (n + q - 3) (q - 1)
            = Nat.choose (n + q - 4) (q - 2) + Nat.choose (n + q - 4) (q - 1) := by
          have h := Nat.choose_succ_succ (n + q - 4) (q - 2)
          simp only [Nat.succ_eq_add_one] at h
          have ea : n + q - 4 + 1 = n + q - 3 := by omega
          have eb : q - 2 + 1 = q - 1 := by omega
          rw [ea, eb] at h
          exact h
        have hpZ : (Nat.choose (n + q - 3) (q - 1) : ℤ)
            = (Nat.choose (n + q - 4) (q - 2) : ℤ)
              + (Nat.choose (n + q - 4) (q - 1) : ℤ) := by exact_mod_cast hp
        rw [hpZ]
        simp only [zero_mul, zero_sub]
        linarith
  have hge : Fk q n (q - 2) ≤ maxF q n := le_maxF_of_mem q n (q - 2) (by omega) (by omega)
  exact le_antisymm hle hge


/-! ## Final analytic theorems for the Boolean truncation defect -/

theorem middle_interval_equality (q n : ℕ) (hq : 17 ≤ q)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) :
    max (maxF q n) (noB q n) = Slack q n ∧ 0 < Slack q n := by
  have hn10 : 10 ≤ n := by omega
  have hmax := maxF_mid q n hq hn10 hnlo hnhi
  have hSlack := Slack_mid q n hq hn10 hnlo hnhi
  have hFkSpos := FkS_qm2_pos q n (by omega) (by omega) hnhi
  have hFkEq := Fk_eq_FkS q n (q - 2) (by omega) (by omega)
  have hmaxEq : maxF q n = Slack q n := by
    rw [hmax, hFkEq, hSlack]
  have hSlackPos : 0 < Slack q n := by
    rw [hSlack]
    exact hFkSpos
  have hnoB : noB q n < 0 := noB_neg q n (by omega)
  constructor
  · rw [hmaxEq]
    exact max_eq_left (by linarith)
  · exact hSlackPos

theorem middle_interval_holds (q n : ℕ) (hq : 17 ≤ q)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) :
    holdsBool q n = true := by
  have h := middle_interval_equality q n hq hnlo hnhi
  unfold holdsBool
  rw [h.1]
  exact decide_eq_true (le_refl _)

theorem large_n_holds (q n : ℕ) (hq : 5 ≤ q) (hn : q + 1 ≤ n) :
    holdsBool q n = true := by
  have h := large_n_equality q n hq hn
  unfold holdsBool
  rw [h.1, h.2]
  exact decide_eq_true (le_refl _)

example : holdsBool 4 5 = false := by native_decide
example : holdsBool 6 4 = false := by native_decide
example : holdsBool 7 5 = false := by native_decide

/-! ## Exact finite table `4 <= q <= 60`, `2 <= n <= q+5` -/

def allRange (lo hi : ℕ) (P : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all (fun i => P (lo + i))

def holdList (q : ℕ) : List ℕ :=
  (List.range (q + 4)).filter (fun j => holdsBool q (j + 2)) |>.map (fun j => j + 2)

def tableRef : List (ℕ × List ℕ) :=
  [
  (4, []), (5, [6, 7, 8, 9, 10]), (6, [7, 8, 9, 10, 11]), (7, [8, 9, 10, 11, 12]),
  (8, [5, 6, 9, 10, 11, 12, 13]), (9, [6, 7, 10, 11, 12, 13, 14]),
  (10, [6, 7, 8, 11, 12, 13, 14, 15]), (11, [7, 8, 9, 12, 13, 14, 15, 16]),
  (12, [5, 7, 8, 9, 10, 13, 14, 15, 16, 17]), (13, [8, 9, 10, 11, 14, 15, 16, 17, 18]),
  (14, [6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19]), (15, [6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20]),
  (16, [7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21]),
  (17, [7, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22]),
  (18, [7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23]),
  (19, [8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24]),
  (20, [6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25]),
  (21, [8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26]),
  (22, [9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27]),
  (23, [7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28]),
  (24, [7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29]),
  (25, [10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30]),
  (26, [8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31]),
  (27, [8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32]),
  (28, [8, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33]),
  (29, [9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34]),
  (30, [7, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35]),
  (31, [9, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36]),
  (32, [9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37]),
  (33, [10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38]),
  (34, [8, 10, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39]),
  (35, [8, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40]),
  (36, [10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41]),
  (37, [11, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42]),
  (38, [9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43]),
  (39, [9, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44]),
  (40, [9, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45]),
  (41, [12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46]),
  (42, [8, 10, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47]),
  (43, [10, 12, 13, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48]),
  (44, [10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49]),
  (45, [10, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50]),
  (46, [11, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51]),
  (47, [9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52]),
  (48, [9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53]),
  (49, [11, 14, 15, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54]),
  (50, [11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55]),
  (51, [12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56]),
  (52, [10, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57]),
  (53, [10, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58]),
  (54, [10, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59]),
  (55, [12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60]),
  (56, [9, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61]),
  (57, [11, 13, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62]),
  (58, [11, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63]),
  (59, [11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64]),
  (60, [11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65]),
]

theorem full_table_4_60 :
    (List.range 57).map (fun i => (4 + i, holdList (4 + i))) = tableRef := by
  native_decide

theorem interval_8_16 :
    allRange 8 16 (fun q => allRange ((q + 3) / 2) (q - 2) (fun n => holdsBool q n)) = true := by
  native_decide

theorem boundary_5_60 :
    allRange 5 60 (fun q => (!holdsBool q (q - 1)) && (!holdsBool q q)) = true := by
  native_decide

theorem q4_fails_2_65 : allRange 2 65 (fun n => !holdsBool 4 n) = true := by
  native_decide

/-! ## Sanity checks (exact native evaluation) -/

example : Bq 4 5 = -10 := by native_decide
example : Phi 4 5 = -10 := by native_decide
example : Slack 4 5 = -10 := by native_decide
example : maxF 17 3 = 64 := by native_decide
example : Slack 17 3 = 52 := by native_decide
example : maxF 18 4 = 375 := by native_decide
example : Slack 18 4 = 354 := by native_decide

end BoolTruncationArchive
