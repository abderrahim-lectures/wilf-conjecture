import NumericalSemigroup.Depth5GenP1Ge2Arith

/-!
# The arithmetic lemma `ML ≥ 2` for depth-five `p_1 ≥ 2` profiles
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5
open Depth5GeneralP1Ge2

noncomputable section

lemma MLq_eq_ML (n k s t : ℕ) (hk : 1 ≤ k) :
    MLq n k s t =
      Depth5GeneralP1Ge2.ML (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ)
        (min (5 / 4) ((n : ℚ) * ((n : ℚ) + 4) /
          (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))))
        (Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ)) := by
  unfold MLq Depth5GeneralP1Ge2.ML Depth5GeneralP1Ge2.C4k Depth5GeneralP1Ge2.K
  have hk' : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [hk']

/-- Rational form of the `C_4` difference from `(k,s)` to `(n-1,1)` for
`k + s = n`. -/
lemma C4k_diff_t0 (k s : ℕ) (hk : 2 ≤ k) (hs : 2 ≤ s) :
    C4k ((k + s - 1 : ℕ) : ℚ) 1 - C4k (k : ℚ) (s : ℚ) =
      ((s : ℚ) - 1) *
        (6 * (k : ℚ) ^ 2 * (s : ℚ) + 12 * (k : ℚ) ^ 2 +
          4 * (k : ℚ) * (s : ℚ) ^ 2 + 10 * (k : ℚ) * (s : ℚ) -
          12 * (k : ℚ) + (s : ℚ) ^ 3 + 3 * (s : ℚ) ^ 2 - 10 * (s : ℚ)) / 24 := by
  have hks : ((k + s - 1 : ℕ) : ℚ) = (k : ℚ) + (s : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k + s)]
    push_cast
    ring
  unfold C4k
  rw [hks]
  push_cast
  ring

lemma C4k_diff_t0_ge (k s : ℕ) (hk : 2 ≤ k) (hs : 2 ≤ s) :
    (s : ℚ) * 3 * ((k + s : ℕ) - 2 : ℚ) ≤
      (s : ℚ) * 3 * ((k + s : ℕ) - 2 : ℚ) := le_rfl

/-- The polynomial inequality behind the `t = 0` monotonicity. -/
lemma C4k_diff_t0_ge' (k s : ℕ) (hk : 2 ≤ k) (hs : 2 ≤ s) :
    ((s : ℚ) - 1) * 3 * (((k + s - 2 : ℕ)) : ℚ) ≤
      C4k ((k + s - 1 : ℕ) : ℚ) 1 - C4k (k : ℚ) (s : ℚ) := by
  rw [C4k_diff_t0 k s hk hs]
  let u : ℚ := (k : ℚ) - 2
  let v : ℚ := (s : ℚ) - 2
  have hu : 0 ≤ u := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    dsimp [u]; linarith
  have hv : 0 ≤ v := by
    have : (2 : ℚ) ≤ s := by exact_mod_cast hs
    dsimp [v]; linarith
  have hcast : (((k + s - 2 : ℕ)) : ℚ) = u + v + 2 := by
    dsimp [u, v]
    rw [Nat.cast_sub (by omega : 2 ≤ k + s)]
    push_cast
    ring
  rw [hcast]
  have hden : (0 : ℚ) < 24 := by norm_num
  rw [le_div_iff₀ hden]
  have hkey : 6 * (k : ℚ) ^ 2 * (s : ℚ) + 12 * (k : ℚ) ^ 2 +
      4 * (k : ℚ) * (s : ℚ) ^ 2 + 10 * (k : ℚ) * (s : ℚ) -
      12 * (k : ℚ) + (s : ℚ) ^ 3 + 3 * (s : ℚ) ^ 2 - 10 * (s : ℚ) -
      72 * (u + v + 2) =
      6 * u ^ 2 * v + 24 * u ^ 2 + 4 * u * v ^ 2 + 50 * u * v + 48 * u +
        v ^ 3 + 17 * v ^ 2 + 18 * v := by
    dsimp [u, v]; ring
  have hnonneg : (0 : ℚ) ≤ 6 * u ^ 2 * v + 24 * u ^ 2 + 4 * u * v ^ 2 +
      50 * u * v + 48 * u + v ^ 3 + 17 * v ^ 2 + 18 * v := by
    nlinarith [mul_nonneg (sq_nonneg u) hv, mul_nonneg hu (sq_nonneg v),
      mul_nonneg hu hv, sq_nonneg u, sq_nonneg v, hu, hv,
      pow_nonneg hu 3, pow_nonneg hv 3]
  have hs1 : (0 : ℚ) ≤ (s : ℚ) - 1 := by
    have : (2 : ℚ) ≤ s := by exact_mod_cast hs
    linarith
  -- expand the goal
  dsimp [u, v] at hcast hkey hnonneg
  nlinarith

/-- Rational zeta for `t = 0`. -/
lemma zeta_t0 (n : ℕ) :
    5 - 4 * min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((n : ℚ) + (0 : ℚ) + 2))) =
    ((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  have hle : (n : ℚ) * ((n : ℚ) + 4) / (((n : ℚ) + 1) * ((n : ℚ) + (0 : ℚ) + 2)) ≤
      5 / 4 := by
    have hden : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) + (0 : ℚ) + 2) := by positivity
    rw [div_le_iff₀ hden]
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
    nlinarith [sq_nonneg ((n : ℚ) - (1 : ℚ) / 2)]
  rw [min_eq_right hle]
  have hden : (n : ℚ) + 1 ≠ 0 := by positivity
  have hden2 : (n : ℚ) + 2 ≠ 0 := by positivity
  field_simp [hden, hden2]
  ring

lemma zeta_t0_ge (n : ℕ) (hn : 6 ≤ n) :
    (n : ℚ) ≤ 3 * (((n : ℚ) - 2)) *
      (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) := by
  have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) + 2) := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden]
  nlinarith [sq_nonneg ((n : ℚ) - 6), pow_nonneg (show (0:ℚ) ≤ (n:ℚ) by linarith) 2,
    mul_nonneg (show (0:ℚ) ≤ (n:ℚ) - 6 by linarith) (show (0:ℚ) ≤ (n:ℚ) by linarith)]

lemma MLq_t0_formula (n k s : ℕ) (hk : 1 ≤ k) (hks : k + s = n) :
    MLq n k s 0 =
      Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * (s : ℚ) -
        5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
        (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) -
        (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) + 2 := by
  rw [MLq_eq_ML n k s 0 hk]
  unfold Depth5GeneralP1Ge2.ML
  have hksQ : (k : ℚ) + (s : ℚ) = (n : ℚ) := by exact_mod_cast hks
  have hmin : min (5 / 4 : ℚ)
      ((n : ℚ) * ((n : ℚ) + 4) / (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))) =
      min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
        (((n : ℚ) + 1) * ((n : ℚ) + (0 : ℚ) + 2))) := by
    rw [hksQ]
    norm_num
  rw [hmin, zeta_t0]
  ring

lemma MLq_t0_at_min (n : ℕ) (hn : 6 ≤ n) :
    2 ≤ MLq n (n - 1) 1 0 := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hks : (n - 1) + 1 = n := by omega
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hfac : (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 + 5 * (n : ℚ) - 14 =
      ((n : ℚ) - 6) * ((n : ℚ) ^ 2 + 2 * (n : ℚ) + 17) + 88 := by ring
  have hfacpos : (0 : ℚ) ≤ (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 + 5 * (n : ℚ) - 14 := by
    have h1 : (0 : ℚ) ≤ (n : ℚ) - 6 := by linarith
    have h2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 + 2 * (n : ℚ) + 17 := by nlinarith [sq_nonneg (n : ℚ)]
    rw [hfac]; nlinarith [mul_nonneg h1 h2]
  have hmain_eq : MLq n (n - 1) 1 0 - 2 =
      (n : ℚ) * ((n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 + 5 * (n : ℚ) - 14) /
        (2 * ((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    rw [MLq_t0_formula n (n - 1) 1 hk1 hks]
    unfold Depth5GeneralP1Ge2.K Depth5GeneralP1Ge2.C4k
    rw [hsub]
    have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hN2 : (n : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hN1, hN2]
    ring
  have hmain : 0 ≤ MLq n (n - 1) 1 0 - 2 := by
    rw [hmain_eq]
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := by linarith
    have hden : (0 : ℚ) < 2 * ((n : ℚ) + 1) * ((n : ℚ) + 2) := by positivity
    exact div_nonneg (mul_nonneg hn0 hfacpos) (le_of_lt hden)
  linarith

lemma MLq_t0_ge_min {n k s : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hks : k + s = n) :
    MLq n (n - 1) 1 0 ≤ MLq n k s 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    have hkeq : k = n - 1 := by omega
    subst hkeq
    exact le_rfl
  · have hs2 : 2 ≤ s := by omega
    have hk1 : 1 ≤ k := by omega
    have hks' : (n - 1) + 1 = n := by omega
    have hsubn : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    have hzeta : 0 ≤ ((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
      have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast hn
      apply div_nonneg
      · nlinarith [sq_nonneg ((n:ℚ) - 1/2)]
      · positivity
    have hdiff := C4k_diff_t0_ge' k s hk hs2
    have hdiff' : ((s : ℚ) - 1) * 3 * ((n : ℚ) - 2) ≤
        Depth5GeneralP1Ge2.C4k ((n - 1 : ℕ) : ℚ) 1 -
          Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) := by
      have hnks : ((k + s - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
        rw [← hks, Nat.cast_sub (by omega : 2 ≤ k + s)]; push_cast; ring
      have h1 := hdiff
      rw [show ((k + s - 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) by rw [hks]] at h1
      rwa [hnks] at h1
    have hs1' : (0 : ℚ) ≤ (s : ℚ) - 1 := by
      have : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      linarith
    have hbig : ((s : ℚ) - 1) * (n : ℚ) ≤
        (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          (Depth5GeneralP1Ge2.C4k ((n - 1 : ℕ) : ℚ) 1 -
            Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ)) := by
      have hz3 := zeta_t0_ge n hn
      have hstep : ((s : ℚ) - 1) * (3 * ((n : ℚ) - 2) *
          (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2)))) ≤
          (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) *
            (((s : ℚ) - 1) * 3 * ((n : ℚ) - 2)) := by ring_nf; nlinarith
      have hstep2 := mul_le_mul_of_nonneg_left hdiff' hzeta
      have hz3' : (n : ℚ) ≤
          (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) *
            (3 * ((n : ℚ) - 2)) := by
        have h := zeta_t0_ge n hn
        linarith [show 3 * ((n : ℚ) - 2) *
            (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) =
            (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) *
              (3 * ((n : ℚ) - 2)) by ring]
      have hlow : ((s : ℚ) - 1) * (n : ℚ) ≤
          ((s : ℚ) - 1) * (3 * ((n : ℚ) - 2) *
            (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2)))) := by
        apply mul_le_mul_of_nonneg_left ?_ hs1'
        linarith [hz3']
      linarith
    have hgoal : MLq n k s 0 - MLq n (n - 1) 1 0 =
        (((n : ℚ) ^ 2 - (n : ℚ) + 10) / (((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          (Depth5GeneralP1Ge2.C4k ((n - 1 : ℕ) : ℚ) 1 -
            Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ)) -
        ((s : ℚ) - 1) * (n : ℚ) := by
      rw [MLq_t0_formula n k s hk1 hks, MLq_t0_formula n (n - 1) 1 (by omega) hks']
      unfold Depth5GeneralP1Ge2.K
      rw [hsubn]
      have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hN2 : (n : ℚ) + 2 ≠ 0 := by positivity
      field_simp [hN1, hN2]
      ring
    rw [← sub_nonneg]
    rw [hgoal]
    linarith

/-- Rational form of the `C_4` difference for `t = 1` (from `(k,s)` to
`(k+s,0)`). -/
lemma C4k_diff_t1 (k s : ℕ) :
    C4k ((k + s : ℕ) : ℚ) 0 - C4k (k : ℚ) (s : ℚ) =
      (s : ℚ) * ((s : ℚ) + 1) *
        (6 * (k : ℚ) ^ 2 + 4 * (k : ℚ) * (s : ℚ) + 2 * (k : ℚ) +
          (s : ℚ) ^ 2 + (s : ℚ) - 2) / 24 := by
  unfold C4k
  push_cast
  ring

lemma C4k_diff_t1_ge (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (s : ℚ) * 3 * (((k + s - 2 : ℕ)) : ℚ) ≤
      C4k ((k + s : ℕ) : ℚ) 0 - C4k (k : ℚ) (s : ℚ) := by
  rw [C4k_diff_t1 k s]
  have hcast : (((k + s - 2 : ℕ)) : ℚ) = (k : ℚ) + (s : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k + s)]
    push_cast
    ring
  rw [hcast]
  have hkQ : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hsQ : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hBpos : (0 : ℚ) ≤ 6 * (k : ℚ) ^ 2 + 4 * (k : ℚ) * (s : ℚ) + 2 * (k : ℚ) +
      (s : ℚ) ^ 2 + (s : ℚ) - 2 := by
    nlinarith [sq_nonneg (k : ℚ), sq_nonneg (s : ℚ)]
  by_cases hs1 : s = 1
  · subst hs1
    have hk2 : k = 2 ∨ 3 ≤ k := by omega
    have hden : (0 : ℚ) < 24 := by norm_num
    rw [le_div_iff₀ hden]
    rcases hk2 with hk2 | hk2
    · subst hk2; norm_num
    · have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast hk2
      have hprod : (0 : ℚ) ≤ ((k : ℚ) - 2) * ((k : ℚ) - 3) :=
        mul_nonneg (by linarith) (by linarith)
      norm_num
      nlinarith
  · have hs2 : 2 ≤ s := by omega
    have hsQ2 : (2 : ℚ) ≤ s := by exact_mod_cast hs2
    have hden : (0 : ℚ) < 24 := by norm_num
    rw [le_div_iff₀ hden]
    -- clear the positive factor s
    have hs0 : (0 : ℚ) < s := by linarith
    have hmul : (0 : ℚ) ≤ ((s : ℚ) - 1) := by linarith
    -- reduce to (s+1)B - 72(k+s-2) >= 0
    have hE : (0 : ℚ) ≤ ((s : ℚ) + 1) *
        (6 * (k : ℚ) ^ 2 + 4 * (k : ℚ) * (s : ℚ) + 2 * (k : ℚ) +
          (s : ℚ) ^ 2 + (s : ℚ) - 2) - 72 * ((k : ℚ) + (s : ℚ) - 2) := by
      let u : ℚ := (k : ℚ) - 2
      let v : ℚ := (s : ℚ) - 1
      have hu : 0 ≤ u := by dsimp [u]; linarith
      have hv : 1 ≤ v := by dsimp [v]; linarith
      have hident : ((s : ℚ) + 1) *
          (6 * (k : ℚ) ^ 2 + 4 * (k : ℚ) * (s : ℚ) + 2 * (k : ℚ) +
            (s : ℚ) ^ 2 + (s : ℚ) - 2) - 72 * ((k : ℚ) + (s : ℚ) - 2) =
          (6 * v + 12) * u ^ 2 + (4 * v ^ 2 + 38 * v - 12) * u +
            v * (v - 1) * (v + 14) := by
        dsimp [u, v]; ring
      rw [hident]
      have hc1 : (0 : ℚ) ≤ 6 * v + 12 := by linarith
      have hc2 : (0 : ℚ) ≤ 4 * v ^ 2 + 38 * v - 12 := by nlinarith [sq_nonneg v]
      have hc3 : (0 : ℚ) ≤ v * (v - 1) * (v + 14) := by
        have h1 : 0 ≤ v := by linarith
        have h2 : 0 ≤ v - 1 := by linarith
        have h3 : 0 ≤ v + 14 := by linarith
        positivity
      nlinarith [mul_nonneg hc1 (sq_nonneg u), mul_nonneg hc2 hu, hc3]
    nlinarith

lemma zeta_t1 (n : ℕ) (hn : 6 ≤ n) :
    5 - 4 * min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * (((n - 1 : ℕ) : ℚ) + 2))) =
    ((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2 := by
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [hsub]
  have hle : (n : ℚ) * ((n : ℚ) + 4) / (((n : ℚ) + 1) * ((n : ℚ) - 1 + 2)) ≤ 5 / 4 := by
    have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast hn
    have hden : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) - 1 + 2) := by
      have h1 : (0 : ℚ) < (n : ℚ) + 1 := by linarith
      have h2 : (0 : ℚ) < (n : ℚ) - 1 + 2 := by linarith
      positivity
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg ((n : ℚ) - 3)]
  rw [min_eq_right hle]
  have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hN1' : (1 : ℚ) + (n : ℚ) ≠ 0 := by positivity
  have hN1sq : ((n : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  have hN1sq' : ((1 : ℚ) + (n : ℚ)) ^ 2 ≠ 0 := by positivity
  have hden2 : (n : ℚ) - 1 + 2 ≠ 0 := by
    have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp [hN1, hN1', hN1sq, hN1sq', hden2]
  ring

lemma zeta_t1_ge (n : ℕ) (hn : 12 ≤ n) :
    (n : ℚ) ≤ 3 * ((n : ℚ) - 3) *
      (((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2) := by
  have hnQ : (12 : ℚ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℚ) < ((n : ℚ) + 1) ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden]
  have hfac : 3 * ((n : ℚ) - 3) * ((n : ℚ) - 1) * ((n : ℚ) - 5) -
      (n : ℚ) * ((n : ℚ) + 1) ^ 2 =
      ((n : ℚ) - 12) * (2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 8) + 51 := by ring
  have hq : (0 : ℚ) ≤ 2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 8 := by nlinarith [sq_nonneg (n : ℚ)]
  have h1 : (0 : ℚ) ≤ (n : ℚ) - 12 := by linarith
  nlinarith [mul_nonneg h1 hq]

lemma MLq_t1_formula (n k s : ℕ) (hk : 1 ≤ k) (hks : k + s = n - 1) (hn : 6 ≤ n) :
    MLq n k s 1 =
      Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * ((s : ℚ) + 2) -
        5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
        (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) -
        (((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2) *
          Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) + 2 := by
  rw [MLq_eq_ML n k s 1 hk]
  unfold Depth5GeneralP1Ge2.ML
  have hksQ : (k : ℚ) + (s : ℚ) = (n : ℚ) - 1 := by
    have h := hks
    have : ((k + s : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by exact_mod_cast h
    rw [Nat.cast_add] at this
    rw [this, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have hsubN : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hmin : min (5 / 4 : ℚ)
      ((n : ℚ) * ((n : ℚ) + 4) / (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))) =
      min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
        (((n : ℚ) + 1) * (((n - 1 : ℕ) : ℚ) + 2))) := by
    rw [hksQ, hsubN]
  rw [hmin, zeta_t1 n hn]
  ring

lemma MLq_t1_at_min (n : ℕ) (hn : 12 ≤ n) :
    2 ≤ MLq n (n - 1) 0 1 := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hks : (n - 1) + 0 = n - 1 := by omega
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hnQ : (12 : ℚ) ≤ n := by exact_mod_cast hn
  have hfacpos : (0 : ℚ) ≤ 2 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 - 5 * (n : ℚ) - 17 := by
    have hfac : 2 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 - 5 * (n : ℚ) - 17 =
        ((n : ℚ) - 12) * (2 * (n : ℚ) ^ 2 + 20 * (n : ℚ) + 235) + 2803 := by ring
    have h1 : (0 : ℚ) ≤ (n : ℚ) - 12 := by linarith
    have h2 : (0 : ℚ) ≤ 2 * (n : ℚ) ^ 2 + 20 * (n : ℚ) + 235 := by nlinarith [sq_nonneg (n : ℚ)]
    rw [hfac]; nlinarith [mul_nonneg h1 h2]
  have hmain_eq : MLq n (n - 1) 0 1 - 2 =
      (n : ℚ) * (2 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 - 5 * (n : ℚ) - 17) /
        (6 * ((n : ℚ) + 1)) := by
    rw [MLq_t1_formula n (n - 1) 0 hk1 hks (by omega)]
    unfold Depth5GeneralP1Ge2.K Depth5GeneralP1Ge2.C4k
    rw [hsub]
    have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hN1]
    ring
  have hmain : 0 ≤ MLq n (n - 1) 0 1 - 2 := by
    rw [hmain_eq]
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := by linarith
    have hden : (0 : ℚ) < 6 * ((n : ℚ) + 1) := by positivity
    exact div_nonneg (mul_nonneg hn0 hfacpos) (le_of_lt hden)
  linarith

lemma MLq_t1_ge_min {n k s : ℕ} (hn : 12 ≤ n) (hk : 2 ≤ k) (hks : k + s = n - 1) :
    MLq n (n - 1) 0 1 ≤ MLq n k s 1 := by
  have hk1 : 1 ≤ k := by omega
  have hminks : (n - 1) + 0 = n - 1 := by omega
  have hsubn : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hzeta : 0 ≤ ((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2 := by
    have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    apply div_nonneg
    · nlinarith
    · positivity
  by_cases hs0 : s = 0
  · subst hs0
    have hkeq : k = n - 1 := by omega
    subst hkeq
    exact le_rfl
  · have hs1 : 1 ≤ s := by omega
    have hdiff := C4k_diff_t1_ge k s hk hs1
    have hdiff' : (s : ℚ) * 3 * ((n : ℚ) - 3) ≤
        Depth5GeneralP1Ge2.C4k ((n - 1 : ℕ) : ℚ) 0 -
          Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) := by
      have hnks : (((n - 1 - 2 : ℕ)) : ℚ) = (n : ℚ) - 3 := by
        have hnat : n - 1 - 2 = n - 3 := by omega
        rw [hnat, Nat.cast_sub (by omega : 3 ≤ n)]
        push_cast; ring
      have h1 := hdiff
      rw [hks] at h1
      rwa [hnks] at h1
    have hs0' : (0 : ℚ) ≤ (s : ℚ) := by positivity
    have hz3 := zeta_t1_ge n hn
    have hbig : (s : ℚ) * (n : ℚ) ≤
        (((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2) *
          (Depth5GeneralP1Ge2.C4k ((n - 1 : ℕ) : ℚ) 0 -
            Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ)) := by
      have hstep := mul_le_mul_of_nonneg_left hdiff' hzeta
      have hz3' : (n : ℚ) ≤ 3 * ((n : ℚ) - 3) *
          (((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2) := hz3
      have hmul := mul_le_mul_of_nonneg_left hz3' hs0'
      nlinarith
    have hgoal : MLq n k s 1 - MLq n (n - 1) 0 1 =
        (((n : ℚ) - 1) * ((n : ℚ) - 5) / ((n : ℚ) + 1) ^ 2) *
          (Depth5GeneralP1Ge2.C4k ((n - 1 : ℕ) : ℚ) 0 -
            Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ)) - (s : ℚ) * (n : ℚ) := by
      rw [MLq_t1_formula n k s hk1 hks (by omega),
        MLq_t1_formula n (n - 1) 0 (by omega) hminks (by omega)]
      unfold Depth5GeneralP1Ge2.K
      rw [hsubn]
      have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hN1]
      ring
    rw [← sub_nonneg]
    rw [hgoal]
    linarith

/-- The `zeta = 0` (clipped) bound: `ML ≥ T(n) - n(s+2t) ≥ 2` for `n ≥ 6`. -/
lemma MLq_zeta0_ge_two {n k s t : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hsum : k + s + t = n)
    (hz : 5 - 4 * min (5 / 4 : ℚ) ((n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2))) = 0) :
    2 ≤ MLq n k s t := by
  have hk1 : 1 ≤ k := by omega
  have hnQ : (6 : ℚ) ≤ n := by exact_mod_cast hn
  have hsumQ : (k : ℚ) + (s : ℚ) + (t : ℚ) = (n : ℚ) := by exact_mod_cast hsum
  have hML : MLq n k s t =
      Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * (s : ℚ) - 2 * (n : ℚ) * (t : ℚ) -
        5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
        (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) + 2 := by
    rw [MLq_eq_ML n k s t hk1]
    unfold Depth5GeneralP1Ge2.ML
    rw [hz]
    ring
  have hs2t : (s : ℚ) + 2 * (t : ℚ) ≤ 2 * (n : ℚ) - 4 := by
    have hkQ : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hpoly : (0 : ℚ) ≤ (n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 - 37 * (n : ℚ) + 86 := by
    have hfac : (n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 - 37 * (n : ℚ) + 86 =
        ((n : ℚ) - 6) * ((n : ℚ) ^ 2 + 4 * (n : ℚ) - 13) + 8 := by ring
    have h1 : (0 : ℚ) ≤ (n : ℚ) - 6 := by linarith
    have h2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 + 4 * (n : ℚ) - 13 := by nlinarith [sq_nonneg (n : ℚ)]
    rw [hfac]; nlinarith [mul_nonneg h1 h2]
  have hkey : Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * (s : ℚ) -
      2 * (n : ℚ) * (t : ℚ) - 5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
      (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
        (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) + 2 - 2 =
      Depth5GeneralP1Ge2.K (n : ℚ) - 5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
        (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) + 2 - 2 -
        (n : ℚ) * ((s : ℚ) + 2 * (t : ℚ)) := by ring
  have hbase : Depth5GeneralP1Ge2.K (n : ℚ) - 5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
      (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
        (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) + 2 - 2 =
      (n : ℚ) * ((n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 - 37 * (n : ℚ) + 86) / 24 +
        2 * (n : ℚ) * ((n : ℚ) - 2) := by
    unfold Depth5GeneralP1Ge2.K
    have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hN1]
    ring
  have hfin : 2 ≤ Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * (s : ℚ) -
      2 * (n : ℚ) * (t : ℚ) - 5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
      (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
        (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) + 2 := by
    have h1 : Depth5GeneralP1Ge2.K (n : ℚ) - 5 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
        (2 * (n : ℚ) + 5) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) + 2 - 2 ≥
        2 * (n : ℚ) * ((n : ℚ) - 2) := by
      rw [hbase]
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by linarith
      nlinarith [mul_nonneg hn0 hpoly]
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := by linarith
    nlinarith [mul_nonneg hn0 (show (0:ℚ) ≤ 2 * (n : ℚ) - 4 - (s + 2 * t) by linarith)]
  rw [hML]; exact hfin
