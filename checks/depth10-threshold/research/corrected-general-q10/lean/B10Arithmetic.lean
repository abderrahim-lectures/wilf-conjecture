import Mathlib

/-!
# Exact arithmetic for the corrected q=10 bound `B_10(n)` and top-layer margins

This file defines `Phi_q`, `B_q` and verifies the q=10 table by kernel
computation.  It also provides the finite top-layer propagation inequality
used to reduce a positive top profile `p_9 > 0` to `p_9 = 0` once exact
margins for the base relaxation are supplied.
-/

namespace Q10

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

theorem B10_values :
    Bq 10 1 = 0 ∧ Bq 10 2 = -12 ∧ Bq 10 3 = -81 ∧ Bq 10 4 = -312 ∧
    Bq 10 5 = -940 ∧ Bq 10 6 = -2502 ∧ Bq 10 7 = -5908 ∧
    Bq 10 8 = -12742 ∧ Bq 10 9 = -25578 ∧ Bq 10 10 = -48520 ∧
    Bq 10 11 = -92257 ∧ Bq 10 12 = -167816 := by
  native_decide

theorem Phi10_values :
    Phi 10 1 = 0 ∧ Phi 10 2 = -6 ∧ Phi 10 3 = -46 ∧ Phi 10 4 = -204 ∧
    Phi 10 5 = -690 ∧ Phi 10 6 = -1966 ∧ Phi 10 7 = -4956 ∧
    Phi 10 8 = -11376 ∧ Phi 10 9 = -24229 ∧ Phi 10 10 = -48520 ∧
    Phi 10 11 = -92257 ∧ Phi 10 12 = -167816 := by
  native_decide

theorem B10_eq_Phi10_at_ge_10 :
    Bq 10 10 = Phi 10 10 ∧ Bq 10 11 = Phi 10 11 ∧
    Bq 10 12 = Phi 10 12 := by
  native_decide

/-- Required margin at `n_U` for a top-layer step with `p = p_{q-1}`
in the q=10 all-profile propagation inequality. -/
def requiredMargin (nU p : ℕ) : ℚ :=
  ((Bq 10 (nU + p) - Bq 10 nU - Phi 10 (nU + p) + Phi 10 nU : ℤ) : ℚ)
    - ((p * (3 * p + 1) : ℕ) : ℚ) / 2

/-- Exact finite table of the maximum required margin over `p = 1..10`
for each `n_U = 1..10`. -/
theorem requiredMargin_table :
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 1 p ≤ -8) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 2 p ≤ -31) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 3 p ≤ -42) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 4 p ≤ 51) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 5 p ≤ 210) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 6 p ≤ 510) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 7 p ≤ 937) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 8 p ≤ 1359) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 9 p ≤ 1347) ∧
    (∀ p ∈ Finset.Icc 1 10, requiredMargin 10 p ≤ -2) := by
  native_decide

/-- A sufficient margin table for top-layer propagation up to `n ≤ 12`. -/
def marginBound : ℕ → ℚ
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 51
  | 5 => 210
  | 6 => 510
  | 7 => 937
  | 8 => 1359
  | 9 => 1347
  | _ => 0

theorem marginBound_suffices_finset :
    ∀ nU ∈ Finset.Icc 1 11, ∀ p ∈ Finset.Icc 1 11,
      nU + p ≤ 12 → requiredMargin nU p ≤ marginBound nU := by
  native_decide

theorem requiredMargin_le_marginBound {nU p : ℕ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 12) :
    requiredMargin nU p ≤ marginBound nU := by
  have hnUle : nU ≤ 11 := by omega
  have hple : p ≤ 11 := by omega
  exact marginBound_suffices_finset nU (by simp [hnU, hnUle]) p (by simp [hp, hple]) hn

/-- Exact top-layer propagation step for the corrected `B_10` bound. -/
theorem top_layer_B10_step {nU p : ℕ} {W0S W0U : ℤ} {mu : ℕ → ℚ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 12)
    (hU : (Bq 10 nU : ℚ) + mu nU ≤ (W0U : ℚ))
    (hm : requiredMargin nU p ≤ mu nU)
    (htransfer : (W0S : ℚ) ≥ (W0U : ℚ) +
      ((Phi 10 (nU + p) - Phi 10 nU : ℤ) : ℚ) +
      ((p * (3 * p + 1) : ℕ) : ℚ) / 2) :
    (Bq 10 (nU + p) : ℚ) ≤ (W0S : ℚ) := by
  have hreq := requiredMargin_le_marginBound (nU := nU) (p := p) hnU hp hn
  have hU' : (Bq 10 nU : ℚ) + requiredMargin nU p ≤ (W0U : ℚ) := by
    linarith
  unfold requiredMargin at hU'
  push_cast at hU' htransfer ⊢
  linarith

theorem requiredMargin_nonpos_le_8_finset :
    ∀ nU ∈ Finset.Icc 1 7, ∀ p ∈ Finset.Icc 1 7,
      nU + p ≤ 8 → requiredMargin nU p ≤ 0 := by
  native_decide

/-- For target `n ≤ 8`, no positive base margin is needed for the top-layer step. -/
theorem top_layer_B10_n_le_8 {nU p : ℕ} {W0S W0U : ℤ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 8)
    (hU : (Bq 10 nU : ℚ) ≤ (W0U : ℚ))
    (htransfer : (W0S : ℚ) ≥ (W0U : ℚ) +
      ((Phi 10 (nU + p) - Phi 10 nU : ℤ) : ℚ) +
      ((p * (3 * p + 1) : ℕ) : ℚ) / 2) :
    (Bq 10 (nU + p) : ℚ) ≤ (W0S : ℚ) := by
  have hnUle : nU ≤ 7 := by omega
  have hple : p ≤ 7 := by omega
  have hreq : requiredMargin nU p ≤ 0 :=
    requiredMargin_nonpos_le_8_finset nU (by simp [hnU, hnUle])
      p (by simp [hp, hple]) hn
  unfold requiredMargin at hreq
  push_cast at hreq htransfer ⊢
  linarith

/-- Sufficient margins for the target range `n ≤ 9` (all requirements are
nonpositive except `n_U = 8`, where `15` is enough). -/
def marginBound9 : ℕ → ℚ
  | 8 => 15
  | _ => 0

theorem marginBound9_suffices_finset :
    ∀ nU ∈ Finset.Icc 1 8, ∀ p ∈ Finset.Icc 1 8,
      nU + p ≤ 9 → requiredMargin nU p ≤ marginBound9 nU := by
  native_decide

theorem requiredMargin_le_marginBound9 {nU p : ℕ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 9) :
    requiredMargin nU p ≤ marginBound9 nU := by
  have hnUle : nU ≤ 8 := by omega
  have hple : p ≤ 8 := by omega
  exact marginBound9_suffices_finset nU (by simp [hnU, hnUle])
    p (by simp [hp, hple]) hn

/-- Top-layer propagation for the all-profile `q=10` theorem up to `n ≤ 9`,
using the small sufficient margins `marginBound9`. -/
theorem top_layer_B10_step9 {nU p : ℕ} {W0S W0U : ℤ} {mu : ℕ → ℚ}
    (hnU : 1 ≤ nU) (hp : 1 ≤ p) (hn : nU + p ≤ 9)
    (hU : (Bq 10 nU : ℚ) + mu nU ≤ (W0U : ℚ))
    (hm : marginBound9 nU ≤ mu nU)
    (htransfer : (W0S : ℚ) ≥ (W0U : ℚ) +
      ((Phi 10 (nU + p) - Phi 10 nU : ℤ) : ℚ) +
      ((p * (3 * p + 1) : ℕ) : ℚ) / 2) :
    (Bq 10 (nU + p) : ℚ) ≤ (W0S : ℚ) := by
  have hreq := requiredMargin_le_marginBound9 (nU := nU) (p := p) hnU hp hn
  have hU' : (Bq 10 nU : ℚ) + requiredMargin nU p ≤ (W0U : ℚ) := by
    linarith
  unfold requiredMargin at hU'
  push_cast at hU' htransfer ⊢
  linarith

end Q10
