import Mathlib

/-!
# Exact arithmetic for the q = 11 and q = 12 bounds `B_q(n)` and top-layer margins

This file formalizes the finite arithmetic parts of the q = 11 and q = 12
top-layer reduction (Theorem C of `results/corrected-general-q10.md`):
the `B_q` and `Phi_q` tables on the range needed for `n ≤ q + 1`, the exact
required top-layer margins, the conditional top-layer propagation steps, and
a generic assembly lemma turning base-profile bounds plus margins into the
all-profile bound.

All finite checks are kernel-checked by `native_decide` (exact integer /
rational evaluation); the generic steps are kernel checked.
-/

namespace Q1112

/-- `Phi_q(n) = n^2 - C(n+q-2, q-1)`. -/
def Phi (q n : ℕ) : ℤ :=
  (n : ℤ) * (n : ℤ) - (Nat.choose (n + q - 2) (q - 1) : ℤ)

/-- The `k`-th term `(q-k)(n^2 - C(n+k-1,k))` of `B_q(n)`. -/
def Bterm (q n k : ℕ) : ℤ :=
  ((q - k : ℕ) : ℤ) *
    ((n : ℤ) * (n : ℤ) - (Nat.choose (n + k - 1) k : ℤ))

/-- `B_q(n) = min_{1≤k≤q} B_q^{(k)}(n)`. -/
def Bq (q n : ℕ) : ℤ :=
  (List.range' 1 q).foldl (fun acc k => min acc (Bterm q n k)) (Bterm q n 1)

theorem B11_values :
    Bq 11 1 = 0 ∧ Bq 11 2 = -16 ∧ Bq 11 3 = -108 ∧ Bq 11 4 = -447 ∧
    Bq 11 5 = -1410 ∧ Bq 11 6 = -3932 ∧ Bq 11 7 = -9912 ∧
    Bq 11 8 = -22752 ∧ Bq 11 9 = -48458 ∧ Bq 11 10 = -97040 ∧
    Bq 11 11 = -184635 ∧ Bq 11 12 = -352572 ∧ Bq 11 13 = -646477 := by
  native_decide

theorem Phi11_values :
    Phi 11 1 = 0 ∧ Phi 11 2 = -7 ∧ Phi 11 3 = -57 ∧ Phi 11 4 = -270 ∧
    Phi 11 5 = -976 ∧ Phi 11 6 = -2967 ∧ Phi 11 7 = -7959 ∧
    Phi 11 8 = -19384 ∧ Phi 11 9 = -43677 ∧ Phi 11 10 = -92278 ∧
    Phi 11 11 = -184635 ∧ Phi 11 12 = -352572 ∧ Phi 11 13 = -646477 := by
  native_decide

theorem B12_values :
    Bq 12 1 = 0 ∧ Bq 12 2 = -20 ∧ Bq 12 3 = -144 ∧ Bq 12 4 = -612 ∧
    Bq 12 5 = -2070 ∧ Bq 12 6 = -5934 ∧ Bq 12 7 = -15918 ∧
    Bq 12 8 = -38768 ∧ Bq 12 9 = -87354 ∧ Bq 12 10 = -184556 ∧
    Bq 12 11 = -369270 ∧ Bq 12 12 = -705288 ∧ Bq 12 13 = -1351909 ∧
    Bq 12 14 = -2495948 := by
  native_decide

theorem Phi12_values :
    Phi 12 1 = 0 ∧ Phi 12 2 = -8 ∧ Phi 12 3 = -69 ∧ Phi 12 4 = -348 ∧
    Phi 12 5 = -1340 ∧ Phi 12 6 = -4332 ∧ Phi 12 7 = -12327 ∧
    Phi 12 8 = -31760 ∧ Phi 12 9 = -75501 ∧ Phi 12 10 = -167860 ∧
    Phi 12 11 = -352595 ∧ Phi 12 12 = -705288 ∧ Phi 12 13 = -1351909 ∧
    Phi 12 14 = -2495948 := by
  native_decide

theorem B11_eq_Phi11_at_11_12_13 :
    Bq 11 11 = Phi 11 11 ∧ Bq 11 12 = Phi 11 12 ∧
    Bq 11 13 = Phi 11 13 := by
  native_decide

theorem B12_eq_Phi12_at_12_13_14 :
    Bq 12 12 = Phi 12 12 ∧ Bq 12 13 = Phi 12 13 ∧
    Bq 12 14 = Phi 12 14 := by
  native_decide

/-- Required margin at `n_U` for a top-layer step with `p = p_{q-1}`. -/
def requiredMargin (q nU p : ℕ) : ℚ :=
  ((Bq q (nU + p) - Bq q nU - Phi q (nU + p) + Phi q nU : ℤ) : ℚ)
    - ((p * (3 * p + 1) : ℕ) : ℚ) / 2

/-- Exact sufficient margin table for q=11 up to target `n ≤ 12`. -/
def marginBound11 : ℕ → ℚ
  | 4 => 100
  | 5 => 377
  | 6 => 925
  | 7 => 1927
  | 8 => 3353
  | 9 => 4774
  | 10 => 4760
  | _ => 0

/-- Exact sufficient margin table for q=12 up to target `n ≤ 13`. -/
def marginBound12 : ℕ → ℚ
  | 4 => 164
  | 5 => 653
  | 6 => 1545
  | 7 => 3551
  | 8 => 6982
  | 9 => 11838
  | 10 => 16689
  | 11 => 16673
  | _ => 0

theorem marginBound11_suffices_finset :
    ∀ nU ∈ Finset.Icc 0 11, ∀ p ∈ Finset.Icc 1 12,
      nU + p ≤ 12 → requiredMargin 11 nU p ≤ marginBound11 nU := by
  native_decide

theorem marginBound12_suffices_finset :
    ∀ nU ∈ Finset.Icc 0 12, ∀ p ∈ Finset.Icc 1 13,
      nU + p ≤ 13 → requiredMargin 12 nU p ≤ marginBound12 nU := by
  native_decide

theorem marginBound11_nonneg : ∀ k, 0 ≤ marginBound11 k := by
  intro k
  unfold marginBound11
  split <;> norm_num

theorem marginBound12_nonneg : ∀ k, 0 ≤ marginBound12 k := by
  intro k
  unfold marginBound12
  split <;> norm_num

theorem requiredMargin_le_marginBound11 {nU p : ℕ}
    (hnU : nU ≤ 11) (hp : 1 ≤ p) (hn : nU + p ≤ 12) :
    requiredMargin 11 nU p ≤ marginBound11 nU := by
  have hple : p ≤ 12 := by omega
  exact marginBound11_suffices_finset nU (by simp only [Finset.mem_Icc]; omega)
    p (by simp only [Finset.mem_Icc]; exact ⟨hp, hple⟩) hn

theorem requiredMargin_le_marginBound12 {nU p : ℕ}
    (hnU : nU ≤ 12) (hp : 1 ≤ p) (hn : nU + p ≤ 13) :
    requiredMargin 12 nU p ≤ marginBound12 nU := by
  have hple : p ≤ 13 := by omega
  exact marginBound12_suffices_finset nU (by simp only [Finset.mem_Icc]; omega)
    p (by simp only [Finset.mem_Icc]; exact ⟨hp, hple⟩) hn

/-- Exact top-layer propagation step at q=11. -/
theorem top_layer_B11_step {nU p : ℕ} {W0S W0U : ℤ} {mu : ℕ → ℚ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 12)
    (hU : (Bq 11 nU : ℚ) + mu nU ≤ (W0U : ℚ))
    (hm : requiredMargin 11 nU p ≤ mu nU)
    (htransfer : (W0S : ℚ) ≥ (W0U : ℚ) +
      ((Phi 11 (nU + p) - Phi 11 nU : ℤ) : ℚ) +
      ((p * (3 * p + 1) : ℕ) : ℚ) / 2) :
    (Bq 11 (nU + p) : ℚ) ≤ (W0S : ℚ) := by
  have hreq := requiredMargin_le_marginBound11 (nU := nU) (p := p) (by omega) hp hn
  have hU' : (Bq 11 nU : ℚ) + requiredMargin 11 nU p ≤ (W0U : ℚ) := by
    linarith
  unfold requiredMargin at hU'
  push_cast at hU' htransfer ⊢
  linarith

/-- Exact top-layer propagation step at q=12. -/
theorem top_layer_B12_step {nU p : ℕ} {W0S W0U : ℤ} {mu : ℕ → ℚ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 13)
    (hU : (Bq 12 nU : ℚ) + mu nU ≤ (W0U : ℚ))
    (hm : requiredMargin 12 nU p ≤ mu nU)
    (htransfer : (W0S : ℚ) ≥ (W0U : ℚ) +
      ((Phi 12 (nU + p) - Phi 12 nU : ℤ) : ℚ) +
      ((p * (3 * p + 1) : ℕ) : ℚ) / 2) :
    (Bq 12 (nU + p) : ℚ) ≤ (W0S : ℚ) := by
  have hreq := requiredMargin_le_marginBound12 (nU := nU) (p := p) (by omega) hp hn
  have hU' : (Bq 12 nU : ℚ) + requiredMargin 12 nU p ≤ (W0U : ℚ) := by
    linarith
  unfold requiredMargin at hU'
  push_cast at hU' htransfer ⊢
  linarith

/-- For target `n ≤ 6` no positive base margin is needed at q=11. -/
theorem requiredMargin_nonpos_q11_n_le_6_finset :
    ∀ nU ∈ Finset.Icc 1 5, ∀ p ∈ Finset.Icc 1 5,
      nU + p ≤ 6 → requiredMargin 11 nU p ≤ 0 := by
  native_decide

theorem requiredMargin_nonpos_q11_n_le_6 {nU p : ℕ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 6) :
    requiredMargin 11 nU p ≤ 0 := by
  have hnUle : nU ≤ 5 := by omega
  have hple : p ≤ 5 := by omega
  exact requiredMargin_nonpos_q11_n_le_6_finset nU (by simp [hnU, hnUle])
    p (by simp [hp, hple]) hn

/-- For target `n ≤ 6` no positive base margin is needed at q=12. -/
theorem requiredMargin_nonpos_q12_n_le_6_finset :
    ∀ nU ∈ Finset.Icc 1 5, ∀ p ∈ Finset.Icc 1 5,
      nU + p ≤ 6 → requiredMargin 12 nU p ≤ 0 := by
  native_decide

theorem requiredMargin_nonpos_q12_n_le_6 {nU p : ℕ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 6) :
    requiredMargin 12 nU p ≤ 0 := by
  have hnUle : nU ≤ 5 := by omega
  have hple : p ≤ 5 := by omega
  exact requiredMargin_nonpos_q12_n_le_6_finset nU (by simp [hnU, hnUle])
    p (by simp [hp, hple]) hn

/-- Generic single-step assembly: a top-layer profile is reduced to a base
profile (`s = 0`) whose certified margin dominates `requiredMargin`; base
profiles are covered by their own hypothesis. -/
theorem assembly_of_base_margins
    {T : Type} (q Nmax : ℕ) (n s : T → ℕ) (red : T → T) (W0 : T → ℤ)
    (mu : ℕ → ℚ)
    (hN : ∀ x, n x ≤ Nmax)
    (hred_n : ∀ x, s x > 0 → n (red x) + s x = n x)
    (hred_zero : ∀ x, s x > 0 → s (red x) = 0)
    (hmu_nonneg : ∀ k, 0 ≤ mu k)
    (hbase : ∀ x, s x = 0 → (Bq q (n x) : ℚ) + mu (n x) ≤ (W0 x : ℚ))
    (hmargin : ∀ nU p, 1 ≤ p → nU + p ≤ Nmax →
      requiredMargin q nU p ≤ mu nU)
    (htransfer : ∀ x, s x > 0 → (W0 x : ℚ) ≥ (W0 (red x) : ℚ) +
      ((Phi q (n x) - Phi q (n (red x)) : ℤ) : ℚ) +
      ((s x * (3 * s x + 1) : ℕ) : ℚ) / 2) :
    ∀ x, (Bq q (n x) : ℚ) ≤ (W0 x : ℚ) := by
  intro x
  by_cases hs : s x = 0
  · have hb := hbase x hs
    have hnn := hmu_nonneg (n x)
    linarith
  · have hspos : 0 < s x := Nat.pos_of_ne_zero hs
    have hredn := hred_n x hspos
    have hredz := hred_zero x hspos
    have hbase_red := hbase (red x) hredz
    have hmrg := hmargin (n (red x)) (s x) (by omega) (by
      have := hN x; omega)
    have htr := htransfer x hspos
    have hny : n x = n (red x) + s x := by omega
    unfold requiredMargin at hmrg
    rw [← hny] at hmrg
    push_cast at hbase_red htr hmrg ⊢
    linarith

end Q1112
