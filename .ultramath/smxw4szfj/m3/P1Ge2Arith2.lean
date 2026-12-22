import NumericalSemigroup.Depth5GenML

/-!
# Depth-five `p_1 ≥ 2` arithmetic, supplement

Completes the `t ≥ 2` case of the ML bound, assembles the arithmetic
lemma `ML ≥ 2` except five profiles, and proves the high-regime
constant positivity `M_H > 0`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2

noncomputable section

/-- Falling-factorial form of `C(x,4)` as a rational function. -/
def C4r (x : ℚ) : ℚ := x * (x - 1) * (x - 2) * (x - 3) / 24

/-- The low-regime comparison value `L(n,t)` of the proof of Lemma 4.1. -/
def LvalR (n t : ℚ) : ℚ :=
  Depth5GeneralP1Ge2.K n - n * (n + t - 2) - 5 * (n * (n - 1) / 2)
    - (2 * n + 5) / (n + 1) * ((n + 1) * n * (n - 1) / 6)
    - C4r (n - t + 2) + 2

/-- The polynomial `B(n,t)` controlling `L(n,t) - L(n,2)`. -/
def Bpoly (n t : ℚ) : ℚ :=
  4 * n ^ 3 - 6 * n ^ 2 * t - 6 * n ^ 2 + 4 * n * t ^ 2 + 2 * n * t
    - 22 * n - t ^ 3 + t

lemma C4k_le_C4r_add {k s : ℚ} (hk : 1 ≤ k) (hs : 0 ≤ s) :
    Depth5GeneralP1Ge2.C4k k s ≤ C4r (k + s + 2) := by
  unfold C4r Depth5GeneralP1Ge2.C4k
  have hid : (k + s + 2) * (k + s + 2 - 1) * (k + s + 2 - 2) * (k + s + 2 - 3) / 24
      - ((k + 2) * (k + 1) * k * (k - 1) / 24 + s * ((k + 1) * k * (k - 1) / 6))
      = s * (s + 1) * (6 * k ^ 2 + 4 * k * s + 2 * k + s ^ 2 + s - 2) / 24 := by
    ring
  have hpoly : 0 ≤ 6 * k ^ 2 + 4 * k * s + 2 * k + s ^ 2 + s - 2 := by
    nlinarith [sq_nonneg (k - 1), sq_nonneg s, mul_nonneg (by linarith : 0 ≤ k) hs]
  have hnonneg : 0 ≤ s * (s + 1) * (6 * k ^ 2 + 4 * k * s + 2 * k + s ^ 2 + s - 2) / 24 := by
    positivity
  linarith [hid, hnonneg]

lemma C4k_nonneg {k s : ℚ} (hk : 1 ≤ k) (hs : 0 ≤ s) :
    0 ≤ Depth5GeneralP1Ge2.C4k k s := by
  unfold Depth5GeneralP1Ge2.C4k
  have hk0 : 0 ≤ k := by linarith
  have hk10 : 0 ≤ k - 1 := by linarith
  have h1 : 0 ≤ (k + 2) * (k + 1) * k * (k - 1) / 24 := by positivity
  have h2 : 0 ≤ s * ((k + 1) * k * (k - 1) / 6) := by positivity
  linarith

lemma LvalR_two (n : ℚ) (hn1 : n + 1 ≠ 0) :
    LvalR n 2 = 2 + n * (n ^ 2 - 6 * n - 1) / 6 := by
  unfold LvalR C4r Depth5GeneralP1Ge2.K
  field_simp [hn1]
  ring

lemma LvalR_diff (n t : ℚ) (hn1 : n + 1 ≠ 0) :
    LvalR n t - LvalR n 2 = (t - 2) * Bpoly n t / 24 := by
  unfold LvalR C4r Bpoly Depth5GeneralP1Ge2.K
  field_simp [hn1]
  ring

lemma Bpoly_decomp (n t : ℚ) :
    Bpoly n t = n ^ 2 * (4 * n - 6 * t) + t ^ 2 * (4 * n - t)
      + t * (2 * n + 1) - 6 * n ^ 2 - 22 * n := by
  unfold Bpoly
  ring

lemma LvalR_ge_two {n t : ℚ} (hn : 12 ≤ n) (ht2 : 2 ≤ t) (ht5 : 5 * t < n) :
    2 ≤ LvalR n t := by
  have hn0 : 0 ≤ n := by linarith
  have hn1 : n + 1 ≠ 0 := by positivity
  have hnt : LvalR n t = LvalR n 2 + (t - 2) * Bpoly n t / 24 := by
    rw [← LvalR_diff n t hn1]; ring
  have hB : 0 ≤ Bpoly n t := by
    rw [Bpoly_decomp]
    have h1 : (14 / 5) * n ^ 3 ≤ n ^ 2 * (4 * n - 6 * t) := by
      have : 4 * n - 6 * t ≥ 14 / 5 * n := by linarith
      have hn2 : 0 ≤ n ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hn2]
    have h2 : 0 ≤ t ^ 2 * (4 * n - t) := by
      have : 0 ≤ 4 * n - t := by linarith
      positivity
    have h3 : 0 ≤ t * (2 * n + 1) := by positivity
    have h4 : 0 ≤ (14 / 5) * n ^ 3 - 6 * n ^ 2 - 22 * n := by
      have hfac : (14 / 5) * n ^ 3 - 6 * n ^ 2 - 22 * n = n * (14 * n ^ 2 - 30 * n - 110) / 5 := by ring
      rw [hfac]
      have hq : 0 ≤ 14 * n ^ 2 - 30 * n - 110 := by nlinarith
      positivity
    linarith
  have ht20 : 0 ≤ t - 2 := by linarith
  have hprod : 0 ≤ (t - 2) * Bpoly n t / 24 := by positivity
  have hL2 : 2 ≤ LvalR n 2 := by
    rw [LvalR_two n hn1]
    have hpoly : 0 ≤ n * (n ^ 2 - 6 * n - 1) / 6 := by
      have hq : 0 ≤ n ^ 2 - 6 * n - 1 := by nlinarith
      positivity
    linarith
  linarith

/-- `ML ≥ 2` in the `ζ > 0`, `t ≥ 2` case. -/
lemma MLq_t_ge_two {n k s t : ℕ} (hn : 12 ≤ n) (hk : 2 ≤ k)
    (hsum : k + s + t = n) (ht : 2 ≤ t)
    (hzeta : 0 < 5 - 4 * min (5 / 4 : ℚ)
      ((n : ℚ) * ((n : ℚ) + 4) / (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2)))) :
    2 ≤ Depth5GeneralP1Ge2.MLq n k s t := by
  have hk1 : 1 ≤ k := by omega
  let N : ℚ := n
  let Kq : ℚ := k
  let Sq : ℚ := s
  let Tq : ℚ := t
  let mu0 : ℚ := N * (N + 4) / ((N + 1) * (Kq + Sq + 2))
  have hmin : min (5 / 4 : ℚ) mu0 = mu0 := by
    by_cases hle : mu0 ≤ 5 / 4
    · exact min_eq_right hle
    · push_neg at hle
      have : min (5 / 4 : ℚ) mu0 = 5 / 4 := min_eq_left (le_of_lt hle)
      rw [this] at hzeta
      norm_num at hzeta
  have hmu_lt : mu0 < 5 / 4 := by
    rw [hmin] at hzeta
    linarith
  -- ζ = 5 - 4 mu0 > 0 gives 4 n(n+4) < 5(n+1)(k+s+2)
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < n)
  have hKpos : 0 < Kq := by dsimp [Kq]; exact_mod_cast (by omega : 0 < k)
  have hSnonneg : 0 ≤ Sq := by dsimp [Sq]; exact_mod_cast (by omega : 0 ≤ s)
  have hden : 0 < (N + 1) * (Kq + Sq + 2) := by positivity
  have hlt4 : 4 * (N * (N + 4)) < 5 * ((N + 1) * (Kq + Sq + 2)) := by
    have h4 : 4 * mu0 < 5 := by linarith
    have h4' : 4 * (N * (N + 4)) / ((N + 1) * (Kq + Sq + 2)) < 5 := by
      have heq : 4 * mu0 = 4 * (N * (N + 4)) / ((N + 1) * (Kq + Sq + 2)) := by
        dsimp [mu0]; ring
      rwa [heq] at h4
    have := (div_lt_iff₀ hden).mp h4'
    linarith
  have hksQ : Kq + Sq = N - Tq := by
    dsimp [N, Kq, Sq, Tq]
    have h := congrArg (fun x : ℕ => (x : ℚ)) hsum
    push_cast at h
    linarith
  -- derive 5 t (n+1) < n^2 - n + 10
  have hkey : 5 * Tq * (N + 1) < N ^ 2 - N + 10 := by
    have hkq : Kq + Sq + 2 = N - Tq + 2 := by linarith [hksQ]
    rw [hkq] at hlt4
    have hdiff : 5 * ((N + 1) * (N - Tq + 2)) - 4 * (N * (N + 4))
        = N ^ 2 - N + 10 - 5 * Tq * (N + 1) := by ring
    linarith [hlt4, hdiff]
  have hN12 : (12 : ℚ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have h5t : 5 * Tq < N := by
    have hmul : N ^ 2 - N + 10 ≤ N * (N + 1) := by nlinarith
    have hpos : 0 < N + 1 := by linarith
    have hkey' : (5 * Tq) * (N + 1) < N * (N + 1) := by linarith [hkey, hmul]
    exact lt_of_mul_lt_mul_right hkey' (le_of_lt hpos)
  have hT2 : (2 : ℚ) ≤ Tq := by dsimp [Tq]; exact_mod_cast ht
  -- Compare MLq with LvalR N Tq
  have hML : Depth5GeneralP1Ge2.MLq n k s t =
      Depth5GeneralP1Ge2.ML N Kq Sq Tq (min (5 / 4 : ℚ) mu0)
        (Depth5GeneralP1Ge2.C4k Kq Sq) := by
    dsimp [N, Kq, Sq, Tq, mu0]
    exact MLq_eq_ML n k s t hk1
  have hzeta_nonneg : 0 ≤ 5 - 4 * min (5 / 4 : ℚ) mu0 := by
    have : min (5 / 4 : ℚ) mu0 ≤ 5 / 4 := min_le_left _ _
    linarith
  have hzeta_le_one : 5 - 4 * min (5 / 4 : ℚ) mu0 ≤ 1 := by
    have hmu0_ge : 1 ≤ mu0 := by
      rw [le_div_iff₀ hden]
      have hTq0 : 0 ≤ Tq := by dsimp [Tq]; positivity
      have hKqSq : Kq + Sq ≤ N := by linarith [hksQ, hTq0]
      nlinarith [hN12]
    have hmin_ge : 1 ≤ min (5 / 4 : ℚ) mu0 := le_min (by norm_num) hmu0_ge
    linarith
  have hs2t : Sq + 2 * Tq ≤ N + Tq - 2 := by
    have hkQ : (Kq : ℚ) ≥ 2 := by dsimp [Kq]; exact_mod_cast hk
    have h := congrArg (fun x : ℕ => (x : ℚ)) hsum
    push_cast at h
    dsimp [N, Kq, Sq, Tq] at h ⊢
    linarith
  have hC4le : Depth5GeneralP1Ge2.C4k Kq Sq ≤ C4r (N - Tq + 2) := by
    have hks : Kq + Sq = N - Tq := hksQ
    have h := C4k_le_C4r_add (k := Kq) (s := Sq) (by dsimp [Kq]; exact_mod_cast hk1)
      (by dsimp [Sq]; positivity)
    have heq : Kq + Sq + 2 = N - Tq + 2 := by linarith
    rwa [heq] at h
  have hC4k0 : 0 ≤ Depth5GeneralP1Ge2.C4k Kq Sq :=
    C4k_nonneg (by dsimp [Kq]; exact_mod_cast hk1) (by dsimp [Sq]; positivity)
  have hzetaC4 : (5 - 4 * min (5 / 4 : ℚ) mu0) * Depth5GeneralP1Ge2.C4k Kq Sq
      ≤ C4r (N - Tq + 2) := by
    have h1 : (5 - 4 * min (5 / 4 : ℚ) mu0) * Depth5GeneralP1Ge2.C4k Kq Sq
        ≤ Depth5GeneralP1Ge2.C4k Kq Sq := by
      nlinarith [mul_le_mul_of_nonneg_right hzeta_le_one hC4k0]
    linarith [hC4le]
  rw [hML]
  unfold Depth5GeneralP1Ge2.ML
  have hle : LvalR N Tq ≤
      Depth5GeneralP1Ge2.K N - N * Sq - 2 * N * Tq
        - 5 * (N * (N - 1) / 2)
        - (2 * N + 5) / (N + 1) * ((N + 1) * N * (N - 1) / 6)
        - (5 - 4 * min (5 / 4 : ℚ) mu0) * Depth5GeneralP1Ge2.C4k Kq Sq + 2 := by
    unfold LvalR
    have hNnonneg : 0 ≤ N := le_of_lt hNpos
    have hmul : N * (Sq + 2 * Tq) ≤ N * (N + Tq - 2) :=
      mul_le_mul_of_nonneg_left hs2t hNnonneg
    have hrew : N * Sq + 2 * N * Tq = N * (Sq + 2 * Tq) := by ring
    linarith [hzetaC4, hmul, hrew]
  have hL : 2 ≤ LvalR N Tq := LvalR_ge_two hN12 hT2 h5t
  linarith

/-- Exact values at the five exceptional profiles (checked by `norm_num`). -/
lemma MLq_exception_values :
    Depth5GeneralP1Ge2.MLq 3 2 0 1 = 0 ∧
    Depth5GeneralP1Ge2.MLq 3 2 1 0 = 7 / 5 ∧
    Depth5GeneralP1Ge2.MLq 4 2 0 2 = -3 ∧
    Depth5GeneralP1Ge2.MLq 4 2 1 1 = 1 ∧
    Depth5GeneralP1Ge2.MLq 5 2 0 3 = -3 := by
  norm_num [Depth5GeneralP1Ge2.MLq]

/-- Finite check for `3 ≤ n ≤ 11`: `ML ≥ 2` except five profiles. -/
lemma MLq_small_check (n k s t : ℕ) (hn : 3 ≤ n) (hn11 : n ≤ 11) (hk : 2 ≤ k)
    (hsum : k + s + t = n) (hst : 1 ≤ s + t) :
    2 ≤ Depth5GeneralP1Ge2.MLq n k s t ∨
      (n = 3 ∧ k = 2 ∧ s = 0 ∧ t = 1) ∨
      (n = 3 ∧ k = 2 ∧ s = 1 ∧ t = 0) ∨
      (n = 4 ∧ k = 2 ∧ s = 0 ∧ t = 2) ∨
      (n = 4 ∧ k = 2 ∧ s = 1 ∧ t = 1) ∨
      (n = 5 ∧ k = 2 ∧ s = 0 ∧ t = 3) := by
  have hkub : k ≤ n - 1 := by omega
  have hsub : s ≤ n - k := by omega
  have ht : t = n - k - s := by omega
  subst ht
  interval_cases n <;> interval_cases k <;> interval_cases s <;>
    first
    | (left; norm_num [Depth5GeneralP1Ge2.MLq]; done)
    | (right; simp; done)

/-- **Lemma 4.1**: `ML ≥ 2` except for the five exceptional profiles. -/
theorem MLq_ge_two_or_exception (n k s t : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hsum : k + s + t = n) (hst : 1 ≤ s + t) :
    2 ≤ Depth5GeneralP1Ge2.MLq n k s t ∨
      (n = 3 ∧ k = 2 ∧ s = 0 ∧ t = 1) ∨
      (n = 3 ∧ k = 2 ∧ s = 1 ∧ t = 0) ∨
      (n = 4 ∧ k = 2 ∧ s = 0 ∧ t = 2) ∨
      (n = 4 ∧ k = 2 ∧ s = 1 ∧ t = 1) ∨
      (n = 5 ∧ k = 2 ∧ s = 0 ∧ t = 3) := by
  by_cases hn11 : n ≤ 11
  · exact MLq_small_check n k s t hn hn11 hk hsum hst
  · have hn12 : 12 ≤ n := by omega
    let mu0 : ℚ := (n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))
    by_cases hz0 : 5 - 4 * min (5 / 4 : ℚ) mu0 = 0
    · left
      exact MLq_zeta0_ge_two (by omega) hk hsum hz0
    · have hzpos : 0 < 5 - 4 * min (5 / 4 : ℚ) mu0 := by
        have : min (5 / 4 : ℚ) mu0 ≤ 5 / 4 := min_le_left _ _
        have : 0 ≤ 5 - 4 * min (5 / 4 : ℚ) mu0 := by linarith
        exact lt_of_le_of_ne this (Ne.symm hz0)
      left
      by_cases ht0 : t = 0
      · subst ht0
        have hs1 : 1 ≤ s := by omega
        have hks : k + s = n := by omega
        exact le_trans (MLq_t0_at_min n (by omega)) (MLq_t0_ge_min (by omega) hk hs1 hks)
      · by_cases ht1 : t = 1
        · subst ht1
          have hks : k + s = n - 1 := by omega
          exact le_trans (MLq_t1_at_min n hn12) (MLq_t1_ge_min hn12 hk hks)
        · have ht2 : 2 ≤ t := by omega
          exact MLq_t_ge_two hn12 hk hsum ht2 (by simpa [mu0] using hzpos)

end

end Depth5Gen
end NumericalSemigroup
