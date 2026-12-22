import Mathlib

/-!
# Boolean truncation defect at the boundary `n = q`

The Boolean truncation defect `F_q^{(k)}(n)` of Proposition 4.3 of
`results/general-profiles.md` is

  F_q^{(k)}(n) = q*C(n+k-2,k) - (n-1)*C(n+k-2,k-1) - C(n+q-3,q-1).

For `n = q` and `k = q-2` we prove the exact closed form

  F_q^{(q-2)}(q) = Catalan(q-2),

giving in particular `F_11^{(9)}(11) = 4862` and `F_12^{(10)}(12) = 16796`.
-/

namespace Q1112

/-- Boolean truncation defect `F_q^{(k)}(n)` (Proposition 4.3). -/
def Fdef (q n k : ℕ) : ℤ :=
  (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ)
    - ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ)
    - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- Exact closed form at the boundary `n = q`, `k = q-2`. -/
theorem Fdef_at_n_eq_q (m : ℕ) (hm : 1 ≤ m) :
    Fdef (m + 2) (m + 2) m = (catalan m : ℤ) := by
  have hA : ((m : ℤ) + 1) * (Nat.choose (2 * m) (m - 1) : ℤ) =
      (m : ℤ) * (Nat.choose (2 * m) m : ℤ) := by
    have hnat := Nat.choose_succ_right_eq (2 * m) (m - 1)
    have h1 : (m - 1) + 1 = m := by omega
    have h2 : 2 * m - (m - 1) = m + 1 := by omega
    rw [h1, h2] at hnat
    have hnat' : Nat.choose (2 * m) (m - 1) * (m + 1) =
        Nat.choose (2 * m) m * m := hnat.symm
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat'
    push_cast at hcast
    linarith
  have hC : (Nat.choose (2 * m + 1) (m + 1) : ℤ) =
      (Nat.choose (2 * m) m : ℤ) + (Nat.choose (2 * m) (m - 1) : ℤ) := by
    have hsym : Nat.choose (2 * m) (m + 1) = Nat.choose (2 * m) (m - 1) := by
      have h := Nat.choose_symm (n := 2 * m) (k := m + 1) (by omega)
      have h2 : 2 * m - (m + 1) = m - 1 := by omega
      rw [h2] at h
      exact h.symm
    have hnat : Nat.choose (2 * m + 1) (m + 1) =
        Nat.choose (2 * m) m + Nat.choose (2 * m) (m - 1) := by
      rw [Nat.choose_succ_succ (2 * m) m, hsym]
    exact_mod_cast hnat
  have hcat : ((m : ℤ) + 1) * (catalan m : ℤ) =
      (Nat.choose (2 * m) m : ℤ) := by
    have h := succ_mul_catalan_eq_centralBinom m
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hcast
    -- Nat.centralBinom m = Nat.choose (2*m) m
    simpa [Nat.centralBinom, mul_comm] using hcast
  have hn1 : (m + 2) + m - 2 = 2 * m := by omega
  have hn2 : (m + 2) + (m + 2) - 3 = 2 * m + 1 := by omega
  have hq1 : (m + 2) - 1 = m + 1 := by omega
  unfold Fdef
  rw [hn1, hn2, hq1]
  push_cast
  have hA' : ((m : ℤ) + 1) * (Nat.choose (2 * m) (m - 1) : ℤ) =
      (m : ℤ) * (Nat.choose (2 * m) m : ℤ) := hA
  have hC' : (Nat.choose (2 * m + 1) (m + 1) : ℤ) =
      (Nat.choose (2 * m) m : ℤ) + (Nat.choose (2 * m) (m - 1) : ℤ) := hC
  have hmul : ((m : ℤ) + 1) *
        ((Nat.choose (2 * m) m : ℤ) - (Nat.choose (2 * m) (m - 1) : ℤ)) =
      ((m : ℤ) + 1) * (catalan m : ℤ) := by
    nlinarith [hA', hC', hcat]
  have hcancel : (Nat.choose (2 * m) m : ℤ) - (Nat.choose (2 * m) (m - 1) : ℤ) =
      (catalan m : ℤ) := by
    exact mul_left_cancel₀ (by positivity : (m : ℤ) + 1 ≠ 0) hmul
  linarith

theorem defect_q11 : Fdef 11 11 9 = 4862 := by
  have h := Fdef_at_n_eq_q 9 (by norm_num)
  norm_num at h
  rw [h]
  native_decide

theorem defect_q12 : Fdef 12 12 10 = 16796 := by
  have h := Fdef_at_n_eq_q 10 (by norm_num)
  norm_num at h
  rw [h]
  native_decide

end Q1112
