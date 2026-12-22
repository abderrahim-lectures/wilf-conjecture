import Mathlib

/-!
# The Boolean truncation defect `F_q^{(k)}(n)` for all depths `q ≥ 4`

This file formalizes the scalar core of Proposition 4.3 of
`results/general-profiles.md`:

  F_q^{(k)}(n) = q * C(n+k-2,k) - (n-1) * C(n+k-2,k-1) - C(n+q-3,q-1) ≤ 0

for every `q ≥ 4`, `n ≥ q+1` and `2 ≤ k ≤ q-1`.

The proof follows the ratio argument of Proposition 4.3: after cancelling
the common factor `(n-1) C(n+q-3,q-1)`, the inequality is `R_k ≤ 1`, where

  R_k = ((q-k)/k) * (q-1)!/(k-1)! * (n+k-2)!/(n+q-3)!,

and `R_{k+1}/R_k = (q-k-1)(n+k-1)/((k+1)(q-k)) ≥ 1` for `n ≥ q+1`, while
`R_{q-1} = 1`.  No `native_decide`, no `sorry`, no added axioms.
-/

namespace TopLayerAnalytic

open scoped BigOperators

/-- Boolean truncation defect `F_q^{(k)}(n)` of Proposition 4.3. -/
def Fdef (q n k : ℕ) : ℤ :=
  (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ)
    - ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ)
    - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- The rational ratio `R_k` of Proposition 4.3. -/
noncomputable def Rratio (q n k : ℕ) : ℚ :=
  ((q : ℚ) - k) / k * (((q - 1).factorial : ℚ) / ((k - 1).factorial : ℚ))
    * (((n + k - 2).factorial : ℚ) / ((n + q - 3).factorial : ℚ))

lemma Fdef_q_minus_one (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    Fdef q n (q - 1) = 0 := by
  unfold Fdef
  have hsub : n + (q - 1) - 2 = n + q - 3 := by omega
  rw [hsub]
  have hq2' : q - 1 - 1 = q - 2 := by omega
  rw [hq2']
  have hchoose := Nat.choose_succ_right_eq (n + q - 3) (q - 2)
  have hq2 : q - 2 + 1 = q - 1 := by omega
  have hNsub : n + q - 3 - (q - 2) = n - 1 := by omega
  rw [hq2, hNsub] at hchoose
  have hchooseZ : (Nat.choose (n + q - 3) (q - 1) : ℤ) * ((q : ℤ) - 1) =
      (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((n : ℤ) - 1) := by
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hchoose
    push_cast at hcast
    have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
    have hn' : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub hn]; norm_num
    rw [hq', hn'] at hcast
    exact hcast
  have hchooseZ' : (Nat.choose (n + q - 3) (q - 1) : ℤ) * (q : ℤ) =
      (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((n : ℤ) - 1) +
        (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
    nlinarith [hchooseZ]
  linarith [hchooseZ']


lemma Rratio_succ (q n k : ℕ) (hk : 1 ≤ k) (hq : k + 1 ≤ q) (hn2 : 2 ≤ n) :
    Rratio q n (k + 1) / Rratio q n k =
      (((q : ℚ) - k - 1) * ((n : ℚ) + k - 1)) /
        (((k : ℚ) + 1) * ((q : ℚ) - k)) := by
  unfold Rratio
  have hk1 : (k : ℚ) ≠ 0 := by positivity
  have hkq : (q : ℚ) - k ≠ 0 := by
    have : (k : ℚ) < q := by exact_mod_cast (show k < q by omega)
    linarith
  have hkp1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hfac1 : ((k + 1 - 1).factorial : ℚ) = ((k - 1).factorial : ℚ) * (k : ℚ) := by
    have hk' : k + 1 - 1 = k := by omega
    rw [hk']
    cases k with
    | zero => omega
    | succ k' =>
        rw [Nat.factorial_succ]
        push_cast
        ring
  have hfac2 : ((n + (k + 1) - 2).factorial : ℚ) =
      ((n + k - 2).factorial : ℚ) * ((n : ℚ) + k - 1) := by
    have he : n + (k + 1) - 2 = (n + k - 2) + 1 := by omega
    rw [he, Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((n + k - 2 + 1 : ℕ) : ℚ) = (n : ℚ) + k - 1 := by
      have hnat : n + k - 2 + 1 = n + k - 1 := by omega
      rw [hnat]
      have hle : 1 ≤ n + k := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast]
    ring
  have hkq' : ((q : ℚ) - ((k + 1 : ℕ) : ℚ)) = (q : ℚ) - k - 1 := by
    push_cast; ring
  have hkp1' : (((k + 1 : ℕ) : ℚ)) = (k : ℚ) + 1 := by push_cast; ring
  rw [hfac1, hfac2, hkq', hkp1']
  field_simp [hk1, hkq, hkp1]

lemma Rratio_last (q n : ℕ) (hq : 2 ≤ q) : Rratio q n (q - 1) = 1 := by
  unfold Rratio
  have h1 : q - 1 - 1 = q - 2 := by omega
  have h2 : n + (q - 1) - 2 = n + q - 3 := by omega
  have h3 : ((q : ℚ) - ((q - 1 : ℕ) : ℚ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  have h4 : ((q - 1).factorial : ℚ) = ((q : ℚ) - 1) * ((q - 2).factorial : ℚ) := by
    have hqsub : q - 1 = (q - 2) + 1 := by omega
    rw [hqsub, Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((q - 2 + 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      have hnat : q - 2 + 1 = q - 1 := by omega
      rw [hnat, Nat.cast_sub (by omega : 1 ≤ q)]
      norm_num
    rw [hcast]
  rw [h1, h2, h3, h4]
  have hq1 : (q : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    linarith
  have hq3 : (((q - 1 : ℕ)) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
  rw [hq3]
  field_simp [hq1]

lemma Rratio_step_ge (q n k : ℕ) (hk : 1 ≤ k) (hkq : k + 2 ≤ q) (hn : q + 1 ≤ n) :
    Rratio q n k ≤ Rratio q n (k + 1) := by
  have hk0 : (0 : ℚ) < Rratio q n k := by
    unfold Rratio
    have hq1 : (0 : ℚ) < (q : ℚ) - k := by
      have : (k : ℚ) < q := by exact_mod_cast (show k < q by omega)
      linarith
    have hfacq : (0 : ℚ) < ((q - 1).factorial : ℚ) := by positivity
    have hfack : (0 : ℚ) < ((k - 1).factorial : ℚ) := by positivity
    have hfacn : (0 : ℚ) < ((n + k - 2).factorial : ℚ) := by positivity
    have hfacd : (0 : ℚ) < ((n + q - 3).factorial : ℚ) := by positivity
    positivity
  have hn2 : 2 ≤ n := by omega
  have hkq1 : k + 1 ≤ q := by omega
  have hratio := Rratio_succ q n k hk hkq1 hn2
  have hge : 1 ≤ Rratio q n (k + 1) / Rratio q n k := by
    rw [hratio]
    have hden : (0 : ℚ) < ((k : ℚ) + 1) * ((q : ℚ) - k) := by
      apply mul_pos
      · positivity
      · have : (k : ℚ) < q := by exact_mod_cast (show k < q by omega)
        linarith
    rw [le_div_iff₀ hden]
    have hnq : (q : ℚ) + 1 ≤ n := by exact_mod_cast hn
    have hkq' : (k : ℚ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
    have hml : ((q : ℚ) - k - 1) * ((q : ℚ) + k) ≤
        ((q : ℚ) - k - 1) * ((n : ℚ) + k - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith : (0 : ℚ) ≤ (q : ℚ) - k - 1)
      linarith
    have hid : ((q : ℚ) - k - 1) * ((q : ℚ) + k) - ((k : ℚ) + 1) * ((q : ℚ) - k)
        = (q : ℚ) * ((q : ℚ) - k - 2) := by ring
    have hqk_nat : k + 2 ≤ q := by omega
    have hqk : (k : ℚ) + 2 ≤ q := by exact_mod_cast hqk_nat
    have hnon : (0 : ℚ) ≤ (q : ℚ) * ((q : ℚ) - k - 2) := by
      apply mul_nonneg
      · positivity
      · linarith
    linarith
  have hge' := (le_div_iff₀ hk0).mp hge
  simpa using hge' 


lemma Rratio_le_one (q n k : ℕ) (hq : 2 ≤ q) (hn : q + 1 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 1) : Rratio q n k ≤ 1 := by
  have hmain : ∀ d k, q - 1 = k + d → 2 ≤ k → Rratio q n k ≤ 1 := by
    intro d
    induction d with
    | zero =>
        intro k hk hk2
        have hk' : k = q - 1 := by omega
        rw [hk', Rratio_last q n hq]
    | succ d ih =>
        intro k hk hk2
        have hkq2 : k + 2 ≤ q := by omega
        have hstep := Rratio_step_ge q n k (by omega) hkq2 hn
        have hnext : Rratio q n (k + 1) ≤ 1 := ih (k + 1) (by omega) (by omega)
        exact le_trans hstep hnext
  exact hmain (q - 1 - k) k (by omega) hk2

lemma Fdef_eq_choose_mul_Rratio (q n k : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 1) :
    (Fdef q n k : ℚ) =
      (Nat.choose (n + q - 3) (q - 1) : ℚ) * (Rratio q n k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hkM : k ≤ n + k - 2 := by omega
  have hkM1 : k - 1 ≤ n + k - 2 := by omega
  have hqN : q - 1 ≤ n + q - 3 := by omega
  have hn2 : 1 ≤ n - 1 := by omega
  -- choose casts via factorials
  have hCk : (Nat.choose (n + k - 2) k : ℚ) =
      ((n + k - 2).factorial : ℚ) /
        ((k.factorial : ℚ) * ((n - 2).factorial : ℚ)) := by
    rw [Nat.cast_choose ℚ hkM]
    have hsub : n + k - 2 - k = n - 2 := by omega
    rw [hsub]
  have hCk1 : (Nat.choose (n + k - 2) (k - 1) : ℚ) =
      ((n + k - 2).factorial : ℚ) /
        (((k - 1).factorial : ℚ) * ((n - 1).factorial : ℚ)) := by
    rw [Nat.cast_choose ℚ hkM1]
    have hsub : n + k - 2 - (k - 1) = n - 1 := by omega
    rw [hsub]
  have hCq : (Nat.choose (n + q - 3) (q - 1) : ℚ) =
      ((n + q - 3).factorial : ℚ) /
        (((q - 1).factorial : ℚ) * ((n - 2).factorial : ℚ)) := by
    rw [Nat.cast_choose ℚ hqN]
    have hsub : n + q - 3 - (q - 1) = n - 2 := by omega
    rw [hsub]
  -- factorial identities
  have hfacn1 : ((n - 1).factorial : ℚ) = ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) := by
    obtain ⟨d, hd⟩ : ∃ d, n - 1 = d + 1 := ⟨n - 2, by omega⟩
    rw [hd, Nat.factorial_succ, Nat.cast_mul]
    have hd' : d = n - 2 := by omega
    rw [hd']
    have hcast : ((n - 2 + 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      have hnat : n - 2 + 1 = n - 1 := by omega
      rw [hnat, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hcast]
  have hfack : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    rw [hd, Nat.factorial_succ, Nat.cast_mul]
    have hd' : d = k - 1 := by omega
    rw [hd']
    have hd2 : k - 1 + 1 - 1 = k - 1 := by omega
    rw [hd2]
  have hkQ : (k : ℚ) ≠ 0 := by positivity
  have hn1Q : ((n : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  unfold Fdef Rratio
  push_cast
  rw [hCk, hCk1, hCq, hfacn1, hfack]
  field_simp [hkQ, hn1Q]

theorem Fdef_nonpos (q n k : ℕ) (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 1) : Fdef q n k ≤ 0 := by
  have hq2 : 2 ≤ q := by omega
  have hn2 : 2 ≤ n := by omega
  have hid := Fdef_eq_choose_mul_Rratio q n k hq2 hn2 hk2 hkq
  have hR := Rratio_le_one q n k hq2 hn hk2 hkq
  have hCnon : (0 : ℚ) ≤ (Nat.choose (n + q - 3) (q - 1) : ℚ) := by positivity
  have hQnon : (Fdef q n k : ℚ) ≤ 0 := by
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos hCnon (by linarith)
  exact_mod_cast hQnon

end TopLayerAnalytic
