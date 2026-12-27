import NumericalSemigroup.Paper8Band

/-!
# Paper 8 (`wilf-corrected-general-profiles`, v2): the sharpness criterion

This module formalizes Lemma `lem:criterion` of Paper 8:

for integers `q ≥ 4` and `n ≥ 1`,
`B_q(n) = Phi_q(n)` if and only if `q ∈ {4,5,6}` or `n = 1` or `n ≥ q`.

The proof follows the paper: compare consecutive summands
`B_q^(k)(n) = bTerm q n k` by the exact difference identity, check the nine
factorizations for `q ≤ 6`, and prove the strict descent at `k = q - 2` for
`q ≥ 7`, `2 ≤ n ≤ q - 1` using the binomial lower bound
`(q - n) * C(n+q-3, q-2) > n^2 * (q-1)`.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper8

/-! ## The exact consecutive-difference identity -/

/-- Binomial stepping relation:
`(k+1) * C(n+k, k+1) = (n+k) * C(n+k-1, k)` for `n ≥ 1`. -/
lemma choose_step_mul {n k : ℕ} (hn : 1 ≤ n) :
    (k + 1) * Nat.choose (n + k) (k + 1) =
      (n + k) * Nat.choose (n + k - 1) k := by
  -- `choose_succ_right_eq` turns `C(n+k,k+1)` into a multiple of `C(n+k,k)`.
  have h1 := Nat.choose_succ_right_eq (n + k) k
  -- `choose_mul_succ_eq` relates `C(n+k-1,k)` to `C(n+k,k)`.
  have h2 := Nat.choose_mul_succ_eq (n + k - 1) k
  -- Simplify the natural subtractions in both identities.
  have hnk : n + k - k = n := by omega
  have hsub1 : n + k - 1 + 1 = n + k := by omega
  rw [hsub1] at h2
  rw [hnk] at h2
  rw [hnk] at h1
  calc
    (k + 1) * Nat.choose (n + k) (k + 1)
        = Nat.choose (n + k) (k + 1) * (k + 1) := Nat.mul_comm _ _
    _ = Nat.choose (n + k) k * n := h1
    _ = Nat.choose (n + k - 1) k * (n + k) := h2.symm
    _ = (n + k) * Nat.choose (n + k - 1) k := Nat.mul_comm _ _

/-- **Consecutive-difference identity for the `B_q` summands**:
for `q ≥ k+1` and `n ≥ 1`,
`(k+1)(bTerm q n k - bTerm q n (k+1)) = (k+1)n^2
   + C(n+k-1,k) * (((q-k-1)n) - q)`. -/
lemma bTerm_sub_succ_mul (q n k : ℕ) (hn : 1 ≤ n) (hk : k + 1 ≤ q) :
    ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) =
      ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 +
        (Nat.choose (n + k - 1) k : ℤ) *
          ((((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)) := by
  -- Cast the natural differences `q - k` and `q - (k+1)` to `ℤ`.
  have hqk : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by
    rw [Nat.cast_sub (by omega : k ≤ q)]
  have hqk1 : ((q - (k + 1) : ℕ) : ℤ) = (q : ℤ) - ((k : ℤ) + 1) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hqk2 : ((q - k - 1 : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) - 1 := by
    have hqeq : q - k - 1 = q - (k + 1) := by omega
    rw [hqeq, hqk1]
    ring
  -- The binomial stepping identity cast to `ℤ`.
  have hstepZ : ((k + 1 : ℕ) : ℤ) *
      (Nat.choose (n + k) (k + 1) : ℤ) =
      ((n + k : ℕ) : ℤ) * (Nat.choose (n + k - 1) k : ℤ) := by
    exact_mod_cast choose_step_mul (n := n) (k := k) hn
  -- Abbreviate the two binomial coefficients and the scalar expressions.
  let U : ℤ := (Nat.choose (n + k - 1) k : ℤ)
  let V : ℤ := (Nat.choose (n + k) (k + 1) : ℤ)
  let a : ℤ := ((k + 1 : ℕ) : ℤ)
  let nz : ℤ := (n : ℤ)
  let qz : ℤ := (q : ℤ)
  -- Expand the left-hand side.
  have hleft :
      ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1))
        = a * ((qz - (k : ℤ)) * (nz ^ 2 - U) -
            (qz - (k : ℤ) - 1) * (nz ^ 2 - V)) := by
    dsimp [a, nz, qz, U, V]
    unfold bTerm
    have harg1 : n + (k + 1) - 1 = n + k := by omega
    rw [harg1, hqk, hqk1]
    ring
  rw [hleft]
  -- Rearrange so that the product `a * V` appears as a factor.
  have hrewrite :
      a * ((qz - (k : ℤ)) * (nz ^ 2 - U) -
          (qz - (k : ℤ) - 1) * (nz ^ 2 - V))
        = a * nz ^ 2 - a * (qz - (k : ℤ)) * U +
            (qz - (k : ℤ) - 1) * (a * V) := by ring
  rw [hrewrite]
  -- Substitute `a * V = (n+k) * U`.
  have hstepU : a * V = ((n + k : ℕ) : ℤ) * U := by
    dsimp [a, V, U]
    exact hstepZ
  rw [hstepU]
  -- Pure integer algebra.
  have hfinal :
      a * nz ^ 2 - a * (qz - (k : ℤ)) * U +
          (qz - (k : ℤ) - 1) * (((n + k : ℕ) : ℤ) * U)
        = a * nz ^ 2 + U * ((qz - (k : ℤ) - 1) * nz - qz) := by
    dsimp [a, nz, qz]
    push_cast
    ring
  rw [hfinal]
  dsimp [a, nz, qz, U]
  rw [hqk2]

/-! ## Antitone descent of the summands -/

/-- If every step `j → j+1` (`1 ≤ j`, `j+2 ≤ q`) is nonincreasing, then
`bTerm q n (q-1)` is a lower bound for all `bTerm q n k`, `1 ≤ k ≤ q-1`. -/
lemma bTerm_ge_last_of_steps (q n : ℕ)
    (hstep : ∀ j, 1 ≤ j → j + 2 ≤ q →
      bTerm q n (j + 1) ≤ bTerm q n j) :
    ∀ k, 1 ≤ k → k ≤ q - 1 → bTerm q n (q - 1) ≤ bTerm q n k := by
  intro k hk1 hkq
  -- Prove by induction on `d = q - 1 - k` downward from `k = q - 1`.
  have hanti : ∀ d, d ≤ q - 2 →
      bTerm q n (q - 1) ≤ bTerm q n (q - 1 - d) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp
    | succ d ih =>
        intro hd
        have hd' : d ≤ q - 2 := by omega
        have hprev := ih hd'
        -- Step from `q-1-(d+1)` to `q-1-d`.
        have hj1 : 1 ≤ q - 1 - (d + 1) := by omega
        have hjq : q - 1 - (d + 1) + 2 ≤ q := by omega
        have hst := hstep (q - 1 - (d + 1)) hj1 hjq
        have hidx : q - 1 - (d + 1) + 1 = q - 1 - d := by omega
        rw [hidx] at hst
        exact le_trans hprev hst
  have hd : q - 1 - k ≤ q - 2 := by omega
  have h := hanti (q - 1 - k) hd
  have hk : q - 1 - (q - 1 - k) = k := by omega
  rwa [hk] at h

/-- For `4 ≤ q ≤ 6`, `n ≥ 2`, and `1 ≤ k ≤ q-2`, the summands are
nonincreasing: `bTerm q n (k+1) ≤ bTerm q n k`. -/
lemma bTerm_step_nonneg_smallq (q n k : ℕ) (hq4 : 4 ≤ q) (hq6 : q ≤ 6)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q) :
    bTerm q n (k + 1) ≤ bTerm q n k := by
  have hform := bTerm_sub_succ_mul q n k (by omega : 1 ≤ n) (by omega : k + 1 ≤ q)
  have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) := by
    rw [hform]
    -- Write `c = (q-k-1)n - q`.
    by_cases hc : 0 ≤ (((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)
    · -- Both summands are nonnegative.
      have h1 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 := by positivity
      have h2 : (0 : ℤ) ≤ (Nat.choose (n + k - 1) k : ℤ) *
          ((((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)) := by
        exact mul_nonneg (by positivity) hc
      linarith
    · -- `c < 0` bounds `n < q ≤ 6`; check the finitely many cases exactly.
      push_neg at hc
      have hqk : 1 ≤ q - k - 1 := by omega
      have hnlt : n < q := by
        have h1 : ((q - k - 1 : ℕ) : ℤ) * (n : ℤ) < (q : ℤ) := by linarith
        have hle : (n : ℤ) ≤ ((q - k - 1 : ℕ) : ℤ) * (n : ℤ) := by
          have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
          have hcoef : (1 : ℤ) ≤ ((q - k - 1 : ℕ) : ℤ) := by exact_mod_cast hqk
          simpa using mul_le_mul_of_nonneg_right hcoef hn0
        have hqr : (n : ℤ) < (q : ℤ) := by linarith
        exact_mod_cast hqr
      have hqb : q ≤ 6 := hq6
      have hkb : k ≤ q - 2 := by omega
      have hnb : n ≤ 5 := by omega
      interval_cases q <;> interval_cases k <;> interval_cases n <;>
        norm_num [bTerm, Nat.choose]
  -- Cancel the positive factor `k+1`.
  have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  have hdiff : 0 ≤ bTerm q n k - bTerm q n (k + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpos
  linarith

/-- For `n ≥ q ≥ 4` and `1 ≤ k ≤ q-2`, the summands are nonincreasing. -/
lemma bTerm_step_nonneg_largen (q n k : ℕ) (hq : 4 ≤ q) (hnq : q ≤ n)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q) :
    bTerm q n (k + 1) ≤ bTerm q n k := by
  have hform := bTerm_sub_succ_mul q n k (by omega : 1 ≤ n) (by omega : k + 1 ≤ q)
  have hc : 0 ≤ (((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ) := by
    have hqk : 1 ≤ q - k - 1 := by omega
    have hcoef : (1 : ℤ) ≤ ((q - k - 1 : ℕ) : ℤ) := by exact_mod_cast hqk
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
    have hmul : (n : ℤ) ≤ ((q - k - 1 : ℕ) : ℤ) * (n : ℤ) := by
      simpa using mul_le_mul_of_nonneg_right hcoef hn0
    have hqn : (q : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnq
    linarith
  have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) := by
    rw [hform]
    have h1 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 := by positivity
    have h2 : (0 : ℤ) ≤ (Nat.choose (n + k - 1) k : ℤ) *
        ((((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)) :=
      mul_nonneg (by positivity) hc
    linarith
  have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  have hdiff : 0 ≤ bTerm q n k - bTerm q n (k + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpos
  linarith

/-- For `q ≥ 4` and `2 ≤ n`, `bTerm q n (q-1) = Phi_q(n) ≤ 0`. -/
lemma bTerm_last_eq_Phi_le_zero (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    bTerm q n (q - 1) = FinalConditional.Phi q n ∧
      bTerm q n (q - 1) ≤ 0 := by
  -- `bTerm q n (q-1) = n^2 - C(n+q-2, q-1)`.
  have hval : bTerm q n (q - 1) =
      (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
    unfold bTerm
    have hq1 : q - (q - 1) = 1 := by omega
    rw [hq1]
    have hidx : n + (q - 1) - 1 = n + q - 2 := by omega
    rw [hidx]
    norm_num
  have hphi : FinalConditional.Phi q n =
      (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
    rw [GeneralProfileBands.Phi_closed_form q n hq]
  have heq : bTerm q n (q - 1) = FinalConditional.Phi q n := by
    rw [hval, hphi]
  constructor
  · exact heq
  · rw [heq, hphi]
    -- Show `C(n+q-2,q-1) ≥ n^2` using `C(n+q-2,q-1) ≥ C(n+2,3) = n^2 + C(n,3)`.
    have hsym : Nat.choose (n + q - 2) (q - 1) = Nat.choose (n + q - 2) (n - 1) := by
      have h := Nat.choose_symm (by omega : n - 1 ≤ n + q - 2)
      rw [show n + q - 2 - (n - 1) = q - 1 by omega] at h
      exact h
    have hmono : Nat.choose (n + 2) (n - 1) ≤ Nat.choose (n + q - 2) (n - 1) :=
      Nat.choose_le_choose (n - 1) (by omega : n + 2 ≤ n + q - 2)
    have hsym2 : Nat.choose (n + 2) (n - 1) = Nat.choose (n + 2) 3 := by
      have h := Nat.choose_symm (by omega : 3 ≤ n + 2)
      rw [show n + 2 - 3 = n - 1 by omega] at h
      exact h
    have h43 := GeneralProfileBands.choose_add_two_three n
    have hchoose : n ^ 2 ≤ Nat.choose (n + q - 2) (q - 1) := by
      rw [hsym]
      have h1 : Nat.choose (n + 2) 3 ≤ Nat.choose (n + q - 2) (n - 1) := by
        rw [← hsym2]
        exact hmono
      rw [h43] at h1
      omega
    have hZ : (n : ℤ) ^ 2 ≤ (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
      exact_mod_cast hchoose
    linarith

/-! ## The central binomial bound -/

/-- Exact stepping identity for the central binomial coefficient:
`n^2 * C(2n,n) = (2n)(2n-1) * C(2n-2,n-1)` for `n ≥ 1`. -/
lemma central_choose_step_mul (n : ℕ) (hn : 1 ≤ n) :
    n ^ 2 * Nat.choose (2 * n) n =
      (2 * n) * (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by
  -- Pascal: `C(2n,n) = C(2n-1,n-1) + C(2n-1,n)`.
  have hpascal : Nat.choose (2 * n) n =
      Nat.choose (2 * n - 1) (n - 1) + Nat.choose (2 * n - 1) n := by
    have h := Nat.choose_succ_succ' (2 * n - 1) (n - 1)
    have h2n : 2 * n - 1 + 1 = 2 * n := by omega
    have hn1 : n - 1 + 1 = n := by omega
    rw [h2n, hn1] at h
    exact h
  -- Symmetry: the two middle binomial coefficients are equal.
  have hsym : Nat.choose (2 * n - 1) n = Nat.choose (2 * n - 1) (n - 1) := by
    have h := Nat.choose_symm (by omega : n - 1 ≤ 2 * n - 1)
    have hsub : 2 * n - 1 - (n - 1) = n := by omega
    rw [hsub] at h
    exact h
  -- `n * C(2n-1,n) = (2n-1) * C(2n-2,n-1)`.
  have hstep : n * Nat.choose (2 * n - 1) n =
      (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * n - 2) (n - 1)
    have hm : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    have hk : n - 1 + 1 = n := by omega
    rw [hm, hk] at h
    simpa [Nat.mul_comm] using h.symm
  have hcent : n * Nat.choose (2 * n) n =
      2 * (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by
    calc
      n * Nat.choose (2 * n) n
          = n * (Nat.choose (2 * n - 1) (n - 1) + Nat.choose (2 * n - 1) n) := by
              rw [hpascal]
      _ = n * Nat.choose (2 * n - 1) n + n * Nat.choose (2 * n - 1) n := by
              rw [hsym]; ring
      _ = (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) +
            (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by
              rw [hstep]
      _ = 2 * (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by ring
  calc
    n ^ 2 * Nat.choose (2 * n) n
        = n * (n * Nat.choose (2 * n) n) := by ring
    _ = n * (2 * (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1)) := by rw [hcent]
    _ = (2 * n) * (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by ring

/-- The central binomial coefficient satisfies `C(2n-2,n-1) > n^3` for
`n ≥ 7`. -/
lemma central_choose_gt_cube (n : ℕ) (hn : 7 ≤ n) :
    (n : ℤ) ^ 3 < (Nat.choose (2 * n - 2) (n - 1) : ℤ) := by
  -- Induction from `n = 7`.
  induction n, hn using Nat.le_induction with
  | base =>
      -- `C(12,6) = 924 > 7^3 = 343`.
      norm_num [Nat.choose]
  | succ n hn ih =>
      -- `n ≥ 7`, `n^3 < C(2n-2,n-1)`, prove `(n+1)^3 < C(2n,n)`.
      have hstep := central_choose_step_mul n (by omega : 1 ≤ n)
      have hstepZ : (n : ℤ) ^ 2 * (Nat.choose (2 * n) n : ℤ) =
          ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) *
            (Nat.choose (2 * n - 2) (n - 1) : ℤ) := by
        exact_mod_cast hstep
      -- Multiply `ih` by the positive factor `(2n)(2n-1)`.
      have h2npos : (0 : ℤ) < ((2 * n : ℕ) : ℤ) := by
        exact_mod_cast (by omega : 0 < 2 * n)
      have h2n1pos : (0 : ℤ) < (((2 * n - 1 : ℕ) : ℤ)) := by
        exact_mod_cast (by omega : 0 < 2 * n - 1)
      have hfacpos : (0 : ℤ) < ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) :=
        mul_pos h2npos h2n1pos
      have h1 : ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ) ^ 3 <
          ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) *
            (Nat.choose (2 * n - 2) (n - 1) : ℤ) :=
        mul_lt_mul_of_pos_left ih hfacpos
      rw [← hstepZ] at h1
      -- Divide by `n^2 > 0`.
      have hnpos : (0 : ℤ) < (n : ℤ) ^ 2 := by
        have hnpos0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
        nlinarith [hnpos0]
      have h3 : ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ) <
          (Nat.choose (2 * n) n : ℤ) := by
        -- Multiply `h1` on the left by the positive `n^2` factor and cancel.
        have h1' : (((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ)) *
            (n : ℤ)^2 < (Nat.choose (2 * n) n : ℤ) * (n : ℤ)^2 := by
          have heq : (((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ)) *
              (n : ℤ)^2 = ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ)^3 := by
            ring
          rw [heq]
          simpa [mul_comm] using h1
        exact lt_of_mul_lt_mul_right h1' (le_of_lt hnpos)
      -- Compare `(n+1)^3` with `(2n)(2n-1)n = 4n^3 - 2n^2`.
      have h4 : ((n + 1 : ℕ) : ℤ) ^ 3 <
          ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ) := by
        have hn7 : (7 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        -- Rewrite both sides as polynomials in `n`.
        have h2ncast : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
        have h2n1cast : (((2 * n - 1 : ℕ) : ℤ)) = 2 * (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
          push_cast
          ring
        have hpoly : ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ) -
            ((n + 1 : ℕ) : ℤ) ^ 3 =
            (n : ℤ)^2 * (3 * (n : ℤ) - 5) - 3 * (n : ℤ) - 1 := by
          rw [h2ncast, h2n1cast]
          push_cast
          ring
        have hsq : (49 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
        have hlin : (0 : ℤ) ≤ 3 * (n : ℤ) - 5 := by linarith
        have hprod : (49 : ℤ) * (3 * (n : ℤ) - 5) ≤
            (n : ℤ) ^ 2 * (3 * (n : ℤ) - 5) :=
          mul_le_mul_of_nonneg_right hsq hlin
        have hpos : (0 : ℤ) < (n : ℤ)^2 * (3 * (n : ℤ) - 5) - 3 * (n : ℤ) - 1 := by
          nlinarith
        have hsubpos : (0 : ℤ) <
            ((2 * n : ℕ) : ℤ) * (((2 * n - 1 : ℕ) : ℤ)) * (n : ℤ) -
              ((n + 1 : ℕ) : ℤ) ^ 3 := by
          rw [hpoly]
          exact hpos
        linarith
      -- Simplify the successor indices `2*(n+1)-2 = 2n`, `n+1-1 = n`.
      have hidx : 2 * (n + 1) - 2 = 2 * n := by omega
      have hidx2 : n + 1 - 1 = n := by omega
      rw [hidx, hidx2]
      exact lt_trans h4 h3

/-- **Binomial inequality for `q ≥ 7` and `2 ≤ n ≤ q-1`**:
`(q - n) * C(n+q-3,q-2) > n^2 * (q-1)`. -/
lemma choose_ineq_q_ge_7 (q n : ℕ) (hq : 7 ≤ q) (hn2 : 2 ≤ n) (hnq : n ≤ q - 1) :
    ((q - n : ℕ) : ℤ) * (Nat.choose (n + q - 3) (q - 2) : ℤ) >
      (n : ℤ) ^ 2 * (q - 1 : ℕ) := by
  -- Use the symmetric form `B(t) = C(n+t-3, n-1)` and the rational ratio.
  let B : ℕ → ℕ := fun t => Nat.choose (n + t - 3) (n - 1)
  let F : ℕ → ℚ := fun t => (B t : ℚ) * (((t - n : ℕ) : ℚ) / ((t - 1 : ℕ) : ℚ))
  -- `B` is nondecreasing in `t`.
  have hBmono : ∀ t, n + 1 ≤ t → B t ≤ B (t + 1) := by
    intro t ht
    apply Nat.choose_le_choose
    omega
  -- The ratio `(t - n)/(t - 1)` is nondecreasing for `t ≥ n+1`.
  have hratiomono : ∀ t, n + 1 ≤ t →
      ((t - n : ℕ) : ℚ) / ((t - 1 : ℕ) : ℚ) ≤
        ((t + 1 - n : ℕ) : ℚ) / (t : ℚ) := by
    intro t ht
    have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
    have ht1pos : (0 : ℚ) < ((t - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < t - 1)
    -- Cast the natural subtractions.
    have hcast1 : ((t - n : ℕ) : ℚ) = (t : ℚ) - (n : ℚ) := by
      exact_mod_cast (Nat.cast_sub (by omega : n ≤ t))
    have hcast2 : ((t + 1 - n : ℕ) : ℚ) = (t : ℚ) + 1 - (n : ℚ) := by
      rw [Nat.cast_sub (by omega : n ≤ t + 1)]
      push_cast
      ring
    have hcast3 : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
      exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ t))
    rw [hcast1, hcast2, hcast3]
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hden1 : (0 : ℚ) < (t : ℚ) - 1 := by linarith
    rw [div_le_div_iff₀ hden1 htpos]
    nlinarith
  -- Hence `F` is nondecreasing for `t ≥ n+1`.
  have hFmono : ∀ t, n + 1 ≤ t → F t ≤ F (t + 1) := by
    intro t ht
    have hBcast : (0 : ℚ) ≤ (B t : ℚ) := by positivity
    have hBcast2 : (B t : ℚ) ≤ (B (t + 1) : ℚ) := by
      exact_mod_cast hBmono t ht
    have hr0 : (0 : ℚ) ≤ ((t - n : ℕ) : ℚ) / ((t - 1 : ℕ) : ℚ) := by
      have hnum : (0 : ℚ) ≤ ((t - n : ℕ) : ℚ) := by positivity
      have hden : (0 : ℚ) ≤ ((t - 1 : ℕ) : ℚ) := by positivity
      exact div_nonneg hnum hden
    have hrm := hratiomono t ht
    dsimp [F]
    exact mul_le_mul hBcast2 hrm hr0 (le_trans hBcast hBcast2)
  -- Base case `n ≤ 6` at `t = 7`: five exact rational checks.
  have hbase_small : n ≤ 6 → (n : ℚ) ^ 2 < F 7 := by
    intro hn6
    dsimp [F, B]
    interval_cases n <;> norm_num [Nat.choose]
  -- Base case `n ≥ 7` at `t = n+1`: use the central binomial bound.
  have hbase_large : 7 ≤ n → (n : ℚ) ^ 2 < F (n + 1) := by
    intro hn7
    have hcentral := central_choose_gt_cube n hn7
    have hBval : B (n + 1) = Nat.choose (2 * n - 2) (n - 1) := by
      dsimp [B]
      have harg : n + (n + 1) - 3 = 2 * n - 2 := by omega
      rw [harg]
    have hratio : ((n + 1 - n : ℕ) : ℚ) / (n : ℚ) =
        (1 : ℚ) / (n : ℚ) := by
      have h1 : n + 1 - n = 1 := by omega
      rw [h1]
      norm_num
    dsimp [F]
    rw [hBval, hratio]
    have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hc : (n : ℚ) ^ 3 < (Nat.choose (2 * n - 2) (n - 1) : ℚ) := by
      exact_mod_cast hcentral
    -- Multiply `hc` by the positive inverse `n^{-1}`.
    have hinv : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr hnpos
    have hmul := mul_lt_mul_of_pos_right hc hinv
    have hcube : (n : ℚ) ^ 3 * (n : ℚ)⁻¹ = (n : ℚ) ^ 2 := by
      have hinvn : (n : ℚ) * (n : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hnpos)
      calc
        (n : ℚ) ^ 3 * (n : ℚ)⁻¹
            = (n : ℚ) ^ 2 * ((n : ℚ) * (n : ℚ)⁻¹) := by ring
        _ = (n : ℚ) ^ 2 := by rw [hinvn, mul_one]
    rw [show (1 : ℚ) / (n : ℚ) = (n : ℚ)⁻¹ by rw [one_div]]
    rw [← hcube]
    exact hmul
  -- A helper for monotone propagation from any lower index `t0 ≥ n+1`.
  have hprop : ∀ t0 : ℕ, n + 1 ≤ t0 → (n : ℚ) ^ 2 < F t0 →
      ∀ d : ℕ, (n : ℚ) ^ 2 < F (t0 + d) := by
    intro t0 ht0 hbase d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
        have ht0d : n + 1 ≤ t0 + d := by omega
        have hstep := hFmono (t0 + d) ht0d
        exact lt_of_lt_of_le ih hstep
  -- Choose the starting index: `7` for `n ≤ 6`, `n+1` for `n ≥ 7`.
  have hFq : (n : ℚ) ^ 2 < F q := by
    by_cases hn6 : n ≤ 6
    · have hbase := hbase_small hn6
      have h := hprop 7 (by omega) hbase (q - 7)
      have harg : 7 + (q - 7) = q := by omega
      rwa [harg] at h
    · have hn7 : 7 ≤ n := by omega
      have hbase := hbase_large hn7
      have h := hprop (n + 1) le_rfl hbase (q - (n + 1))
      have harg : n + 1 + (q - (n + 1)) = q := by omega
      rwa [harg] at h
  -- Multiply by `q-1 > 0` and identify `B q = C(n+q-3,q-2)`.
  have hqpos : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < q - 1)
  have hmul := mul_lt_mul_of_pos_right hFq hqpos
  have hqne : ((q - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hqpos
  have hsimp : (F q) * ((q - 1 : ℕ) : ℚ) =
      (B q : ℚ) * ((q - n : ℕ) : ℚ) := by
    dsimp [F]
    field_simp [hqne]
  rw [hsimp] at hmul
  have hBq : B q = Nat.choose (n + q - 3) (q - 2) := by
    dsimp [B]
    have h := Nat.choose_symm (by omega : n - 1 ≤ n + q - 3)
    have hsub : n + q - 3 - (n - 1) = q - 2 := by omega
    rw [hsub] at h
    exact h.symm
  rw [hBq] at hmul
  -- The final inequality is rational with natural casts; transport to `ℤ`.
  have hfinalQ : (n : ℚ) ^ 2 * ((q - 1 : ℕ) : ℚ) <
      ((q - n : ℕ) : ℚ) * (Nat.choose (n + q - 3) (q - 2) : ℚ) := by
    linarith
  exact_mod_cast hfinalQ

/-! ## Criterion for equality of `B_q` and `Phi_q` -/

/-- **Lemma `lem:criterion`** (Paper 8): for integers `q ≥ 4` and `n ≥ 1`,
`B_q(n) = Phi_q(n)` if and only if `q ∈ {4,5,6}` or `n = 1` or `n ≥ q`. -/
theorem lem_criterion (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    Bq q n = FinalConditional.Phi q n ↔
      (q = 4 ∨ q = 5 ∨ q = 6 ∨ n = 1 ∨ q ≤ n) := by
  -- `Phi_q(n)` is exactly the `k = q-1` summand of `B_q`.
  have hlast : bTerm q n (q - 1) = FinalConditional.Phi q n := by
    unfold bTerm
    have hq1 : q - (q - 1) = 1 := by omega
    rw [hq1]
    have hidx : n + (q - 1) - 1 = n + q - 2 := by omega
    rw [hidx]
    rw [GeneralProfileBands.Phi_closed_form q n hq]
    norm_num
  -- The `k = q` summand vanishes.
  have hqterm : bTerm q n q = 0 := by
    unfold bTerm
    simp
  constructor
  · -- Necessity: suppose `q ≥ 7`, `2 ≤ n ≤ q-1`; then `B_q < Phi_q`.
    intro heq
    by_contra hnot
    push_neg at hnot
    -- `hnot` gives `q ≠ 4,5,6`, `n ≠ 1`, and `¬ q ≤ n`, hence `q ≥ 7`,
    -- `2 ≤ n`, and `n ≤ q-1`.
    have hq7 : 7 ≤ q := by omega
    have hn2 : 2 ≤ n := by omega
    have hnq : n ≤ q - 1 := by omega
    -- The `k = q-2` summand is strictly below `Phi_q(n)`.
    have hdiff := bTerm_sub_succ_mul q n (q - 2) (by omega : 1 ≤ n) (by omega : q - 2 + 1 ≤ q)
    -- Here `q - (q-2) - 1 = 1`, and `q - 2 + 1 = q - 1`.
    have hidx1 : q - (q - 2) - 1 = 1 := by omega
    rw [hidx1] at hdiff
    have hq1 : q - 2 + 1 = q - 1 := by omega
    rw [hq1] at hdiff
    have hineq := choose_ineq_q_ge_7 q n hq7 hn2 hnq
    -- Rewrite the right-hand side of `hdiff` into the integer form.
    have hdiff' : ((q - 1 : ℕ) : ℤ) * (bTerm q n (q - 2) - bTerm q n (q - 1))
        = ((q - 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 -
            (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((q - n : ℕ) : ℤ) := by
      rw [hdiff]
      have hchoose_idx : n + (q - 2) - 1 = n + q - 3 := by omega
      rw [hchoose_idx]
      norm_num only [Nat.cast_one]
      have hsub : (q : ℤ) - (n : ℤ) = ((q - n : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : n ≤ q)]
      have hterm : (1 : ℤ) * (n : ℤ) - (q : ℤ) = -((q - n : ℕ) : ℤ) := by
        rw [← hsub]; ring
      rw [hterm]
      ring
    -- `(q-1)(b_{q-2}-b_{q-1}) = (q-1)n^2 - (q-n) C(...) < 0`.
    have hneg : ((q - 1 : ℕ) : ℤ) * (bTerm q n (q - 2) - bTerm q n (q - 1)) < 0 := by
      rw [hdiff']
      nlinarith
    -- Hence `bTerm(q-2) < Phi`.
    have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hlt_last : bTerm q n (q - 2) < bTerm q n (q - 1) := by
      have := hneg
      -- divide by positive `q-1`
      have hle : bTerm q n (q - 2) - bTerm q n (q - 1) < 0 := by
        by_contra hge
        push_neg at hge
        have := mul_nonneg (le_of_lt hqpos) hge
        linarith
      linarith
    have hBlast : Bq q n ≤ bTerm q n (q - 2) :=
      Bq_le_bTerm (q := q) (n := n) (k := q - 2) (by omega) (by omega) (by omega)
    have hltPhi : Bq q n < FinalConditional.Phi q n := by
      rw [← hlast]
      exact lt_of_le_of_lt hBlast hlt_last
    -- Contradiction with the assumed equality.
    linarith
  · -- Sufficiency in the three cases.
    intro hcases
    -- Handle `n = 1` first: both sides vanish.
    by_cases hn1 : n = 1
    · subst n
      have hphi0 : FinalConditional.Phi q 1 = 0 := by
        rw [GeneralProfileBands.Phi_closed_form q 1 hq]
        have harg : 1 + q - 2 = q - 1 := by omega
        rw [harg, Nat.choose_self]
        norm_num
      have hb0 : ∀ k, bTerm q 1 k = 0 := by
        intro k
        unfold bTerm
        have hchoose : Nat.choose (1 + k - 1) k = 1 := by
          have harg : 1 + k - 1 = k := by omega
          rw [harg, Nat.choose_self]
        rw [hchoose]
        norm_num
      -- `B_q(1) = Phi_q(1) = 0`.
      apply le_antisymm
      · calc
          Bq q 1 ≤ bTerm q 1 (q - 1) :=
            Bq_le_bTerm (q := q) (n := 1) (k := q - 1) (by omega) (by omega) (by omega)
          _ = FinalConditional.Phi q 1 := hlast
      · rw [Bq_eq_inf (by omega : 1 ≤ q)]
        apply Finset.le_inf'
        intro k _hk
        rw [hphi0, hb0 k]
    · -- Now `n ≥ 2`.
      have hn2 : 2 ≤ n := by omega
      -- Show `Phi_q(n) ≤ bTerm q n k` for every `k ∈ [1,q]`.
      have hPhi_le_all : ∀ k ∈ Finset.Icc 1 q,
          FinalConditional.Phi q n ≤ bTerm q n k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        -- Case `k = q`: the summand is `0` and `Phi ≤ 0`.
        by_cases hkq : k = q
        · subst k
          rw [hqterm]
          rcases hcases with rfl | rfl | rfl | h1 | hnq
          · have h := (bTerm_last_eq_Phi_le_zero 4 n (by norm_num) hn2).2
            rwa [hlast] at h
          · have h := (bTerm_last_eq_Phi_le_zero 5 n (by norm_num) hn2).2
            rwa [hlast] at h
          · have h := (bTerm_last_eq_Phi_le_zero 6 n (by norm_num) hn2).2
            rwa [hlast] at h
          · exact absurd h1 hn1
          · have h := (bTerm_last_eq_Phi_le_zero q n hq hn2).2
            rwa [hlast] at h
        · -- Now `k ≤ q - 1`.
          have hkq_le : k ≤ q - 1 := by omega
          rcases hcases with rfl | rfl | rfl | h1 | hnq
          · -- `q = 4`: antitone chain on `[1,3]`.
            have hstep : ∀ j, 1 ≤ j → j + 2 ≤ 4 →
                bTerm 4 n (j + 1) ≤ bTerm 4 n j :=
              fun j hj1 hjq => bTerm_step_nonneg_smallq 4 n j (by norm_num) (by norm_num)
                hn2 hj1 hjq
            have hle := bTerm_ge_last_of_steps 4 n hstep k hk.1 hkq_le
            rwa [hlast] at hle
          · -- `q = 5`.
            have hstep : ∀ j, 1 ≤ j → j + 2 ≤ 5 →
                bTerm 5 n (j + 1) ≤ bTerm 5 n j :=
              fun j hj1 hjq => bTerm_step_nonneg_smallq 5 n j (by norm_num) (by norm_num)
                hn2 hj1 hjq
            have hle := bTerm_ge_last_of_steps 5 n hstep k hk.1 hkq_le
            rwa [hlast] at hle
          · -- `q = 6`.
            have hstep : ∀ j, 1 ≤ j → j + 2 ≤ 6 →
                bTerm 6 n (j + 1) ≤ bTerm 6 n j :=
              fun j hj1 hjq => bTerm_step_nonneg_smallq 6 n j (by norm_num) (by norm_num)
                hn2 hj1 hjq
            have hle := bTerm_ge_last_of_steps 6 n hstep k hk.1 hkq_le
            rwa [hlast] at hle
          · exact absurd h1 hn1
          · -- `n ≥ q`: antitone chain via the large-`n` step.
            have hstep : ∀ j, 1 ≤ j → j + 2 ≤ q →
                bTerm q n (j + 1) ≤ bTerm q n j :=
              fun j hj1 hjq => bTerm_step_nonneg_largen q n j hq hnq hj1 hjq
            have hle := bTerm_ge_last_of_steps q n hstep k hk.1 hkq_le
            rwa [hlast] at hle
      -- `B_q` is the minimum of the summands, so equality follows.
      apply le_antisymm
      · calc
          Bq q n ≤ bTerm q n (q - 1) :=
            Bq_le_bTerm (q := q) (n := n) (k := q - 1) (by omega) (by omega) (by omega)
          _ = FinalConditional.Phi q n := hlast
      · rw [Bq_eq_inf (by omega : 1 ≤ q)]
        apply Finset.le_inf'
        intro k hk
        exact hPhi_le_all k hk

#print axioms choose_step_mul
#print axioms bTerm_sub_succ_mul
#print axioms bTerm_ge_last_of_steps
#print axioms bTerm_step_nonneg_smallq
#print axioms bTerm_step_nonneg_largen
#print axioms bTerm_last_eq_Phi_le_zero
#print axioms central_choose_step_mul
#print axioms central_choose_gt_cube
#print axioms choose_ineq_q_ge_7
#print axioms lem_criterion

end Paper8
end NumericalSemigroup
