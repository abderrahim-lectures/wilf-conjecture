import Q1112Arithmetic

/-!
# Top-layer profile minimization (Theorem C, step 1) for q = 11, 12

Formalizes the linear minimization over profiles with fixed `k = p_1+...+p_{q-2}`
and `s = p_{q-1} > 0`:

  LB(p) = B_q(k) + s(1+k+s) + c_1 p_1 + ... + c_{q-2} p_{q-2},

with `c_1 = -s`, `c_2 = -k-2s`, `c_j = -k(j-1) + s(q-j)` (j ≥ 3), and proves

  LB(p) ≥ min (LB2(k,s), LBtop(k,s))

for every profile with `p_1 ≥ 1`, `p_j ≥ 0`, `sum p_j = k`.
The finite checks `LB2, LBtop ≥ B_q(k+s)` for `k+s ≤ q` are kernel checked
for q = 11, 12.
-/

namespace Q1112

open Finset
open scoped BigOperators

/-- Coefficient `c_j` of `p_j` in the top-layer linear lower bound `LB(p)`. -/
def coeff (q k s : ℕ) (j : ℕ) : ℤ :=
  if j = 1 then -(s : ℤ)
  else if j = 2 then -(k : ℤ) - 2 * (s : ℤ)
  else -(k : ℤ) * ((j : ℤ) - 1) + (s : ℤ) * ((q : ℤ) - (j : ℤ))

/-- Linear lower bound `LB(p)` from (1) of `report_top_layer_Bq.md`, with
`p : ℕ → ℤ` indexed by levels `1..q-2` (values outside are ignored). -/
def LB (q k s : ℕ) (p : ℕ → ℤ) : ℤ :=
  (Bq q k : ℤ) + (s : ℤ) * (1 + (k : ℤ) + (s : ℤ)) +
    ∑ j ∈ Finset.range (q - 2), coeff q k s (j + 1) * p (j + 1)

/-- Endpoint value at `p_1 = 1, p_2 = k-1` (all other mass at level 2). -/
def LB2 (q k s : ℕ) : ℤ :=
  (Bq q k : ℤ) - (k : ℤ) * ((k : ℤ) - 1) +
    (s : ℤ) * ((s : ℤ) + 2 - (k : ℤ))

/-- Endpoint value at `p_1 = 1, p_{q-2} = k-1` (all other mass at level q-2). -/
def LBtop (q k s : ℕ) : ℤ :=
  (Bq q k : ℤ) - (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) +
    (s : ℤ) * (3 * (k : ℤ) - 2 + (s : ℤ))

lemma coeff_one (q k s : ℕ) : coeff q k s 1 = -(s : ℤ) := by
  simp [coeff]

lemma coeff_two (q k s : ℕ) : coeff q k s 2 = -(k : ℤ) - 2 * (s : ℤ) := by
  simp [coeff]

/-- For `j ≥ 3`, the coefficient is at least the top coefficient `c_{q-2}`. -/
lemma coeff_ge_top (q k s j : ℕ) (hj3 : 3 ≤ j) (hjq : j ≤ q - 2) :
    coeff q k s (q - 2) ≤ coeff q k s j := by
  have hq5 : 5 ≤ q := by omega
  have hj1 : j ≠ 1 := by omega
  have hj2 : j ≠ 2 := by omega
  have hq1 : q - 2 ≠ 1 := by omega
  have hq2 : q - 2 ≠ 2 := by omega
  unfold coeff
  rw [if_neg hj1, if_neg hj2, if_neg hq1, if_neg hq2]
  have hqcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q)]
    norm_num
  rw [hqcast]
  have hjcast : (j : ℤ) ≤ (q : ℤ) - 2 := by
    have := hjq
    omega
  -- difference is (k+s)*(q-2-j) ≥ 0
  have hdiff : -(k : ℤ) * ((j : ℤ) - 1) + (s : ℤ) * ((q : ℤ) - (j : ℤ))
      - (-(k : ℤ) * (((q : ℤ) - 2) - 1) + (s : ℤ) * ((q : ℤ) - ((q : ℤ) - 2)))
      = ((k : ℤ) + (s : ℤ)) * ((q : ℤ) - 2 - (j : ℤ)) := by ring
  have hnon : 0 ≤ ((k : ℤ) + (s : ℤ)) * ((q : ℤ) - 2 - (j : ℤ)) := by
    apply mul_nonneg
    · positivity
    · linarith
  linarith [hdiff, hnon]

/-- `c_1 ≥ c_2` (indeed `c_1 - c_2 = k+s ≥ 0`). -/
lemma coeff_two_le_one (q k s : ℕ) : coeff q k s 2 ≤ coeff q k s 1 := by
  rw [coeff_one, coeff_two]
  have hk : (0 : ℤ) ≤ (k : ℤ) := by positivity
  have hs : (0 : ℤ) ≤ (s : ℤ) := by positivity
  linarith

/-- The key profile inequality: `LB(p) ≥ min (LB2, LBtop)`. -/
theorem LB_ge_min (q k s : ℕ) (hq : 5 ≤ q) (p : ℕ → ℤ)
    (hp1 : 1 ≤ p 1)
    (hpnonneg : ∀ j, 1 ≤ j → j ≤ q - 2 → 0 ≤ p j)
    (hpsum : ∑ j ∈ Finset.range (q - 2), p (j + 1) = (k : ℤ)) :
    min (LB2 q k s) (LBtop q k s) ≤ LB q k s p := by
  have hq4 : 4 ≤ q := by omega
  have hk_ge : 1 ≤ k := by
    have hterm : p 1 ≤ ∑ j ∈ Finset.range (q - 2), p (j + 1) := by
      have h0mem : 0 ∈ Finset.range (q - 2) := by
        rw [Finset.mem_range]; omega
      have := Finset.single_le_sum
        (s := Finset.range (q - 2)) (f := fun j => p (j + 1))
        (fun j hj => by
          have hjlt : j < q - 2 := Finset.mem_range.mp hj
          exact hpnonneg (j + 1) (by omega) (by omega)) h0mem
      simpa using this
    have : (1 : ℤ) ≤ (k : ℤ) := by linarith
    omega
  let c1 : ℤ := coeff q k s 1
  let c2 : ℤ := coeff q k s 2
  let ct : ℤ := coeff q k s (q - 2)
  let m : ℤ := min c2 ct
  have hm_le_c1 : m ≤ c1 := by
    have h := coeff_two_le_one q k s
    exact le_trans (min_le_left c2 ct) (by simpa [c1, c2] using h)
  have hm_le_c2 : m ≤ c2 := min_le_left c2 ct
  have hm_le_ct : m ≤ ct := min_le_right c2 ct
  have hm_le_cj : ∀ j, 2 ≤ j → j ≤ q - 2 → m ≤ coeff q k s j := by
    intro j hj2 hjq
    rcases eq_or_lt_of_le hj2 with rfl | hlt
    · simp [c2, m]
    · have hj3 : 3 ≤ j := by omega
      exact le_trans hm_le_ct (by simpa [ct] using coeff_ge_top q k s j hj3 hjq)
  have hsum_eq : ∑ j ∈ Finset.range (q - 2), coeff q k s (j + 1) * p (j + 1)
      = m * (k : ℤ) +
        ∑ j ∈ Finset.range (q - 2), (coeff q k s (j + 1) - m) * p (j + 1) := by
    calc
      ∑ j ∈ Finset.range (q - 2), coeff q k s (j + 1) * p (j + 1)
          = ∑ j ∈ Finset.range (q - 2),
              (m * p (j + 1) + (coeff q k s (j + 1) - m) * p (j + 1)) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j ∈ Finset.range (q - 2), m * p (j + 1)) +
            ∑ j ∈ Finset.range (q - 2),
              (coeff q k s (j + 1) - m) * p (j + 1) := by
            rw [Finset.sum_add_distrib]
      _ = m * (∑ j ∈ Finset.range (q - 2), p (j + 1)) +
            ∑ j ∈ Finset.range (q - 2),
              (coeff q k s (j + 1) - m) * p (j + 1) := by
            rw [Finset.mul_sum]
      _ = m * (k : ℤ) +
            ∑ j ∈ Finset.range (q - 2),
              (coeff q k s (j + 1) - m) * p (j + 1) := by
            rw [hpsum]
  have hq3 : q - 2 = (q - 3) + 1 := by omega
  have hsplit : ∑ j ∈ Finset.range (q - 2), (coeff q k s (j + 1) - m) * p (j + 1)
      = (c1 - m) * p 1 +
        ∑ j ∈ Finset.range (q - 3), (coeff q k s (j + 2) - m) * p (j + 2) := by
    rw [hq3, Finset.sum_range_succ', add_comm]
  have hexcess_nonneg :
      0 ≤ ∑ j ∈ Finset.range (q - 3), (coeff q k s (j + 2) - m) * p (j + 2) := by
    apply Finset.sum_nonneg
    intro j hj
    have hjlt : j < q - 3 := Finset.mem_range.mp hj
    have hlevel_ge : 2 ≤ j + 2 := by omega
    have hlevel_le : j + 2 ≤ q - 2 := by omega
    have hcoef : 0 ≤ coeff q k s (j + 2) - m := by
      have := hm_le_cj (j + 2) hlevel_ge hlevel_le
      linarith
    have hp : 0 ≤ p (j + 2) := hpnonneg (j + 2) (by omega) hlevel_le
    exact mul_nonneg hcoef hp
  have hfirst : (c1 - m) ≤ (c1 - m) * p 1 := by
    have hcm : 0 ≤ c1 - m := by linarith
    have hp : (1 : ℤ) ≤ p 1 := hp1
    nlinarith
  have hexcess : (c1 - m) ≤
      ∑ j ∈ Finset.range (q - 2), (coeff q k s (j + 1) - m) * p (j + 1) := by
    rw [hsplit]
    linarith
  have hLB_lower : (Bq q k : ℤ) + (s : ℤ) * (1 + (k : ℤ) + (s : ℤ)) + c1 +
      m * ((k : ℤ) - 1) ≤ LB q k s p := by
    unfold LB
    linarith [hsum_eq, hexcess]
  have hc2_eq : (Bq q k : ℤ) + (s : ℤ) * (1 + (k : ℤ) + (s : ℤ)) + c1 + c2 * ((k : ℤ) - 1)
      = LB2 q k s := by
    simp [c1, c2, coeff_one, coeff_two, LB2]
    ring
  have hct_eq : (Bq q k : ℤ) + (s : ℤ) * (1 + (k : ℤ) + (s : ℤ)) + c1 + ct * ((k : ℤ) - 1)
      = LBtop q k s := by
    have hq1 : q - 2 ≠ 1 := by omega
    have hq2 : q - 2 ≠ 2 := by omega
    have hqcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]
      norm_num
    simp [c1, ct, coeff_one, coeff, hq1, hq2, hqcast, LBtop]
    ring
  have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by
    have : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge
    linarith
  have hmin_eq : (Bq q k : ℤ) + (s : ℤ) * (1 + (k : ℤ) + (s : ℤ)) + c1 + m * ((k : ℤ) - 1)
      = min (LB2 q k s) (LBtop q k s) := by
    by_cases hle : c2 ≤ ct
    · have hm : m = c2 := min_eq_left hle
      have hLB2_le : LB2 q k s ≤ LBtop q k s := by
        rw [← hc2_eq, ← hct_eq]
        nlinarith
      rw [hm, hc2_eq]
      exact (min_eq_left hLB2_le).symm
    · have hlt : ct ≤ c2 := by omega
      have hm : m = ct := min_eq_right hlt
      have hLBtop_le : LBtop q k s ≤ LB2 q k s := by
        rw [← hc2_eq, ← hct_eq]
        nlinarith
      rw [hm, hct_eq]
      exact (min_eq_right hLBtop_le).symm
  linarith

-- Finite checks of the two endpoint inequalities for n = k+s ≤ q.
theorem LB2_ge_Bq_finite_q11 :
    ∀ n ∈ Finset.Icc 2 11, ∀ k ∈ Finset.Icc 1 (n - 1),
      Bq 11 n ≤ LB2 11 k (n - k) := by
  native_decide

theorem LBtop_ge_Bq_finite_q11 :
    ∀ n ∈ Finset.Icc 2 11, ∀ k ∈ Finset.Icc 1 (n - 1),
      Bq 11 n ≤ LBtop 11 k (n - k) := by
  native_decide

theorem LB2_ge_Bq_finite_q12 :
    ∀ n ∈ Finset.Icc 2 12, ∀ k ∈ Finset.Icc 1 (n - 1),
      Bq 12 n ≤ LB2 12 k (n - k) := by
  native_decide

theorem LBtop_ge_Bq_finite_q12 :
    ∀ n ∈ Finset.Icc 2 12, ∀ k ∈ Finset.Icc 1 (n - 1),
      Bq 12 n ≤ LBtop 12 k (n - k) := by
  native_decide

/-- Combined finite-profile lower bound at q=11 for target `n = k+s ≤ 11`. -/
theorem LB_ge_Bq_q11 {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hn : k + s ≤ 11)
    (p : ℕ → ℤ) (hp1 : 1 ≤ p 1)
    (hpnonneg : ∀ j, 1 ≤ j → j ≤ 11 - 2 → 0 ≤ p j)
    (hpsum : ∑ j ∈ Finset.range (11 - 2), p (j + 1) = (k : ℤ)) :
    (Bq 11 (k + s) : ℤ) ≤ LB 11 k s p := by
  have hn2 : 2 ≤ k + s := by omega
  have hk_mem : k ∈ Finset.Icc 1 (k + s - 1) := by
    simp only [Finset.mem_Icc]; omega
  have h1 := LB2_ge_Bq_finite_q11 (k + s) (by simp only [Finset.mem_Icc]; omega)
    k hk_mem
  have h2 := LBtop_ge_Bq_finite_q11 (k + s) (by simp only [Finset.mem_Icc]; omega)
    k hk_mem
  have hmin := LB_ge_min 11 k s (by omega) p hp1 hpnonneg hpsum
  have hsub : k + s - k = s := by omega
  rw [hsub] at h1 h2
  exact le_trans (le_min (by exact_mod_cast h1) (by exact_mod_cast h2)) hmin

/-- Combined finite-profile lower bound at q=12 for target `n = k+s ≤ 12`. -/
theorem LB_ge_Bq_q12 {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hn : k + s ≤ 12)
    (p : ℕ → ℤ) (hp1 : 1 ≤ p 1)
    (hpnonneg : ∀ j, 1 ≤ j → j ≤ 12 - 2 → 0 ≤ p j)
    (hpsum : ∑ j ∈ Finset.range (12 - 2), p (j + 1) = (k : ℤ)) :
    (Bq 12 (k + s) : ℤ) ≤ LB 12 k s p := by
  have hn2 : 2 ≤ k + s := by omega
  have hk_mem : k ∈ Finset.Icc 1 (k + s - 1) := by
    simp only [Finset.mem_Icc]; omega
  have h1 := LB2_ge_Bq_finite_q12 (k + s) (by simp only [Finset.mem_Icc]; omega)
    k hk_mem
  have h2 := LBtop_ge_Bq_finite_q12 (k + s) (by simp only [Finset.mem_Icc]; omega)
    k hk_mem
  have hmin := LB_ge_min 12 k s (by omega) p hp1 hpnonneg hpsum
  have hsub : k + s - k = s := by omega
  rw [hsub] at h1 h2
  exact le_trans (le_min (by exact_mod_cast h1) (by exact_mod_cast h2)) hmin

end Q1112
