import NumericalSemigroup.Paper8Band

/-!
# Paper 8 (`wilf-corrected-general-profiles`, v2): the binomial inequality and
the profile-free corrected bound

This module formalizes:

* `lem:binom`: for `q ≥ 5`, `n ≥ 1` and `1 ≤ k ≤ q`,
  `(q-k)(n^2 - C(n+k-1,k)) - n(q-3)(n-1) ≥ n^2 - C(n+q-1,q-1)`;
* `cor:free`: for every numerical semigroup of depth `q ≥ 5` and
  `n = |P ∩ L| ≥ 1`, `W_0(S) ≥ n^2 - C(n+q-1,q-1)`.

The binomial inequality follows the paper: the difference `D_k(q,n)` between
the two sides increases by `n + U_q - U_k ≥ n > 0` when `q` increases, so
it suffices to check `q = k ≥ 5` (by induction on `n`) and `q = 5, k ≤ 4`
(five explicit polynomial checks).  The corollary is proved by strong
induction on `n`, using the top-layer transfer when `p_{q-1} > 0` and the
band bound plus the LP weight estimate when `p_{q-1} = 0`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper8

/-! ## Small binomial multiplication identities -/

/-- `3! * C(N,3) = N(N-1)(N-2)` for every `N`. -/
lemma six_mul_choose_three (N : ℕ) :
    6 * Nat.choose N 3 = N * (N - 1) * (N - 2) := by
  -- `C(N,3)*3 = C(N,2)*(N-2)` and `2*C(N,2) = N(N-1)`.
  have h1 := Nat.choose_succ_right_eq N 2
  have h2 := Nat.two_mul_choose_two N
  -- `h1 : C(N,3)*3 = C(N,2)*(N-2)`.
  calc
    6 * Nat.choose N 3
        = 2 * (Nat.choose N 3 * 3) := by ring
    _ = 2 * (Nat.choose N 2 * (N - 2)) := by rw [h1]
    _ = (2 * Nat.choose N 2) * (N - 2) := by ring
    _ = N * (N - 1) * (N - 2) := by rw [h2]

/-- `4! * C(N,4) = N(N-1)(N-2)(N-3)` for every `N`. -/
lemma twentyfour_mul_choose_four (N : ℕ) :
    24 * Nat.choose N 4 = N * (N - 1) * (N - 2) * (N - 3) := by
  -- `C(N,4)*4 = C(N,3)*(N-3)`, then use the cubic identity.
  have h1 := Nat.choose_succ_right_eq N 3
  have h3 := six_mul_choose_three N
  calc
    24 * Nat.choose N 4
        = 6 * (Nat.choose N 4 * 4) := by ring
    _ = 6 * (Nat.choose N 3 * (N - 3)) := by rw [h1]
    _ = (6 * Nat.choose N 3) * (N - 3) := by ring
    _ = N * (N - 1) * (N - 2) * (N - 3) := by rw [h3]

/-! ## Rational closed forms for `U n k` at small `k` -/

/-- `U n 1 = n`. -/
lemma U_one_q (n : ℕ) : U n 1 = (n : ℚ) := by
  unfold U
  have harg : n + 1 - 1 = n := by omega
  rw [harg, Nat.choose_one_right]

/-- `U n 2 = n(n+1)/2`. -/
lemma U_two_q (n : ℕ) : U n 2 = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  unfold U
  have harg : n + 2 - 1 = n + 1 := by omega
  rw [harg]
  -- `2 * C(n+1,2) = (n+1)n`.
  have h := Nat.two_mul_choose_two (n + 1)
  have hs : n + 1 - 1 = n := by omega
  rw [hs] at h
  have hQ : (2 : ℚ) * (Nat.choose (n + 1) 2 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) := by exact_mod_cast h
  calc
    (Nat.choose (n + 1) 2 : ℚ)
        = (2 * (Nat.choose (n + 1) 2 : ℚ)) / 2 := by ring
    _ = (((n : ℚ) + 1) * (n : ℚ)) / 2 := by rw [hQ]
    _ = (n : ℚ) * ((n : ℚ) + 1) / 2 := by ring

/-- `U n 3 = n(n+1)(n+2)/6`. -/
lemma U_three_q (n : ℕ) :
    U n 3 = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
  unfold U
  have harg : n + 3 - 1 = n + 2 := by omega
  rw [harg]
  have h := six_mul_choose_three (n + 2)
  have hs1 : n + 2 - 1 = n + 1 := by omega
  have hs2 : n + 2 - 2 = n := by omega
  rw [hs1, hs2] at h
  have hQ : (6 : ℚ) * (Nat.choose (n + 2) 3 : ℚ) =
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) := by exact_mod_cast h
  calc
    (Nat.choose (n + 2) 3 : ℚ)
        = (6 * (Nat.choose (n + 2) 3 : ℚ)) / 6 := by ring
    _ = (((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ)) / 6 := by rw [hQ]
    _ = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by ring

/-- `U n 4 = n(n+1)(n+2)(n+3)/24`. -/
lemma U_four_q (n : ℕ) :
    U n 4 = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) / 24 := by
  unfold U
  have harg : n + 4 - 1 = n + 3 := by omega
  rw [harg]
  have h := twentyfour_mul_choose_four (n + 3)
  have hs1 : n + 3 - 1 = n + 2 := by omega
  have hs2 : n + 3 - 2 = n + 1 := by omega
  have hs3 : n + 3 - 3 = n := by omega
  rw [hs1, hs2, hs3] at h
  have hQ : (24 : ℚ) * (Nat.choose (n + 3) 4 : ℚ) =
      ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) := by
    exact_mod_cast h
  calc
    (Nat.choose (n + 3) 4 : ℚ)
        = (24 * (Nat.choose (n + 3) 4 : ℚ)) / 24 := by ring
    _ = (((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ)) / 24 := by rw [hQ]
    _ = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) / 24 := by ring

/-- `C(n+4,4) = (n+1)(n+2)(n+3)(n+4)/24`. -/
lemma choose_four_shift_q (n : ℕ) :
    (Nat.choose (n + 4) 4 : ℚ) =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) / 24 := by
  have h := twentyfour_mul_choose_four (n + 4)
  have hs1 : n + 4 - 1 = n + 3 := by omega
  have hs2 : n + 4 - 2 = n + 2 := by omega
  have hs3 : n + 4 - 3 = n + 1 := by omega
  rw [hs1, hs2, hs3] at h
  have hQ : (24 : ℚ) * (Nat.choose (n + 4) 4 : ℚ) =
      ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) := by
    exact_mod_cast h
  calc
    (Nat.choose (n + 4) 4 : ℚ)
        = (24 * (Nat.choose (n + 4) 4 : ℚ)) / 24 := by ring
    _ = (((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1)) / 24 := by rw [hQ]
    _ = ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) / 24 := by ring

/-! ## The difference functional `binD` -/

/-- The difference between the left-hand side and the right-hand side of
`lem:binom`, as a rational number:
`binD q n k = (q-k)(n^2 - U_k) - n(q-3)(n-1) - (n^2 - C(n+q-1,q-1))`. -/
noncomputable def binD (q n k : ℕ) : ℚ :=
  ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) -
    (n : ℚ) * ((q - 3 : ℕ) : ℚ) * ((n : ℚ) - 1) -
    ((n : ℚ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℚ))

/-- Pascal identity in the form needed for the `q`-recurrence of `binD`. -/
lemma choose_V_succ (n q : ℕ) (hq : 1 ≤ q) :
    (Nat.choose (n + q) q : ℚ) =
      (Nat.choose (n + q - 1) (q - 1) : ℚ) + U n q := by
  have h := Nat.choose_succ_succ (n + q - 1) (q - 1)
  simp only [Nat.succ_eq_add_one] at h
  have harg1 : n + q - 1 + 1 = n + q := by omega
  have harg2 : q - 1 + 1 = q := by omega
  rw [harg1, harg2] at h
  have hQ : (Nat.choose (n + q) q : ℚ) =
      (Nat.choose (n + q - 1) (q - 1) : ℚ) +
        (Nat.choose (n + q - 1) q : ℚ) := by exact_mod_cast h
  unfold U
  exact hQ

/-- Recurrence of `binD` in `q`: for `q ≥ 3` and `k ≤ q`,
`binD (q+1) n k - binD q n k = n + U n q - U n k`. -/
lemma binD_succ (q n k : ℕ) (hq : 3 ≤ q) (hk : k ≤ q) :
    binD (q + 1) n k - binD q n k = (n : ℚ) + U n q - U n k := by
  unfold binD
  -- Cast the natural differences `q+1-k` and `q+1-3`.
  have h1 : ((q + 1 - k : ℕ) : ℚ) = ((q - k : ℕ) : ℚ) + 1 := by
    have : q + 1 - k = (q - k) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have h2 : ((q + 1 - 3 : ℕ) : ℚ) = ((q - 3 : ℕ) : ℚ) + 1 := by
    have : q + 1 - 3 = (q - 3) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  -- The top binomial coefficients differ by `U n q`.
  have hV := choose_V_succ n q (by omega : 1 ≤ q)
  have hq1 : q + 1 - 1 = q := by omega
  have hargN : n + (q + 1) - 1 = n + q := by omega
  rw [h1, h2, hargN, hq1, hV]
  ring

/-! ## The base case `q = k ≥ 5` -/

/-- The base expression `F(k,n) = C(n+k-1,k-1) + n(k-3) - n^2(k-2)`. -/
noncomputable def Fbase (k n : ℕ) : ℚ :=
  (Nat.choose (n + k - 1) (k - 1) : ℚ) +
    (n : ℚ) * ((k - 3 : ℕ) : ℚ) - (n : ℚ) ^ 2 * ((k - 2 : ℕ) : ℚ)

/-- At `q = k`, `binD k n k = Fbase k n`. -/
lemma binD_diag_eq_Fbase (k n : ℕ) (hk : 3 ≤ k) :
    binD k n k = Fbase k n := by
  unfold binD Fbase
  have hkk : k - k = 0 := by omega
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  rw [hkk, hk2]
  push_cast
  ring

/-- `Fbase k 1 = k-1`. -/
lemma Fbase_one (k : ℕ) (hk : 3 ≤ k) : Fbase k 1 = ((k : ℚ) - 1) := by
  unfold Fbase
  have harg : 1 + k - 1 = k := by omega
  rw [harg]
  have hchoose : Nat.choose k (k - 1) = k := by
    have h := Nat.choose_succ_self_right (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at h
    exact h
  rw [hchoose]
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  rw [hk2]
  push_cast
  ring

/-- The `n`-step of `Fbase`:
`Fbase k (n+1) - Fbase k n = C(n+k-1,k-2) - 2n(k-2) - 1`. -/
lemma Fbase_step (k n : ℕ) (hk : 3 ≤ k) :
    Fbase k (n + 1) - Fbase k n =
      (Nat.choose (n + k - 1) (k - 2) : ℚ) -
        2 * (n : ℚ) * ((k - 2 : ℕ) : ℚ) - 1 := by
  unfold Fbase
  -- Pascal: `C(n+k, k-1) = C(n+k-1,k-2) + C(n+k-1,k-1)`.
  have hpascal := Nat.choose_succ_succ (n + k - 1) (k - 2)
  simp only [Nat.succ_eq_add_one] at hpascal
  have hk1 : k - 2 + 1 = k - 1 := by omega
  have harg : n + k - 1 + 1 = (n + 1) + k - 1 := by omega
  rw [hk1, harg] at hpascal
  have hpQ : (Nat.choose ((n + 1) + k - 1) (k - 1) : ℚ) =
      (Nat.choose (n + k - 1) (k - 2) : ℚ) +
        (Nat.choose (n + k - 1) (k - 1) : ℚ) := by exact_mod_cast hpascal
  rw [hpQ]
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  rw [hk2]
  push_cast
  ring

/-- Auxiliary monotonicity of `C(N, b)` in `b` up to `N/2`. -/
lemma choose_three_le_choose_aux (N d : ℕ) (hd : 3 + d ≤ N / 2) :
    Nat.choose N 3 ≤ Nat.choose N (3 + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hd' : 3 + d ≤ N / 2 := by omega
      have h := ih hd'
      have hlt : 3 + d < N / 2 := by omega
      exact h.trans (Nat.choose_le_succ_of_lt_half_left hlt)

/-- The lower bound `C(n+k-1, k-2) ≥ 2n(k-2) + 1` for `k ≥ 5`, `n ≥ 1`. -/
lemma choose_ge_linear (k n : ℕ) (hk : 5 ≤ k) (hn : 1 ≤ n) :
    (2 : ℚ) * (n : ℚ) * ((k - 2 : ℕ) : ℚ) + 1 ≤
      (Nat.choose (n + k - 1) (k - 2) : ℚ) := by
  -- Set `N = n + k - 1`.
  set N : ℕ := n + k - 1 with hNdef
  have hN : N = n + k - 1 := rfl
  have hN3 : 3 ≤ N := by omega
  -- Prove `2n(k-2)+1 ≤ C(N,3)` in `ℚ` using `6 * C(N,3) = N(N-1)(N-2)`.
  have hQ3 : (2 : ℚ) * (n : ℚ) * ((k - 2 : ℕ) : ℚ) + 1 ≤
      (Nat.choose N 3 : ℚ) := by
    -- Cast the cubic identity to `ℚ`, with the natural subtractions resolved.
    have h6 := six_mul_choose_three N
    have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      ring
    have hN2 : ((N - 2 : ℕ) : ℚ) = (N : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ N)]
      ring
    have h6Q : (6 : ℚ) * (Nat.choose N 3 : ℚ) =
        (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) := by
      have hcast := congrArg (fun x : ℕ => (x : ℚ)) h6
      push_cast at hcast
      rw [hN1, hN2] at hcast
      exact hcast
    -- Polynomial inequality in `ℚ` for `n ≥ 1`, `k ≥ 5`.
    have hpolyQ : (6 : ℚ) * ((2 : ℚ) * (n : ℚ) * ((k - 2 : ℕ) : ℚ) + 1) ≤
        (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) := by
      have hNcast : (N : ℚ) = (n : ℚ) + (k : ℚ) - 1 := by
        rw [show N = n + k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n + k)]
        push_cast
        ring
      have hk2Q : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]
        ring
      have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have hkQ : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      -- Substitute `a = n - 1 ≥ 0`, `b = k - 5 ≥ 0`: the difference has all
      -- nonnegative coefficients.
      let a : ℚ := (n : ℚ) - 1
      let b : ℚ := (k : ℚ) - 5
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hid : (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) -
          6 * ((2 : ℚ) * (n : ℚ) * ((k - 2 : ℕ) : ℚ) + 1) =
          a ^ 3 + 3 * a ^ 2 * b + 12 * a ^ 2 + 3 * a * b ^ 2 +
            12 * a * b + 11 * a + b ^ 3 + 12 * b ^ 2 + 35 * b + 18 := by
        dsimp [a, b]
        rw [hNcast, hk2Q]
        ring
      have hnonneg : 0 ≤ (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) -
          6 * ((2 : ℚ) * (n : ℚ) * ((k - 2 : ℕ) : ℚ) + 1) := by
        rw [hid]
        have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
        have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha 3
        have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
        have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb 3
        nlinarith [mul_nonneg ha2 hb, mul_nonneg ha hb2,
          mul_nonneg ha hb, mul_nonneg ha2 (by norm_num : (0:ℚ) ≤ 3),
          mul_nonneg ha (by norm_num : (0:ℚ) ≤ 11)]
      linarith
    have h6le : (6 : ℚ) * ((2 : ℚ) * (n : ℚ) * ((k - 2 : ℕ) : ℚ) + 1) ≤
        6 * (Nat.choose N 3 : ℚ) := by
      rw [h6Q]
      exact hpolyQ
    linarith
  -- Split on `n = 1` versus `n ≥ 2`.
  by_cases hn1 : n = 1
  · subst n
    -- `N = k`, and `C(k,k-2) = C(k,2)`.
    have hNk : N = k := by omega
    rw [hNk]
    have hsym : Nat.choose k (k - 2) = Nat.choose k 2 := by
      have h := Nat.choose_symm (by omega : k - 2 ≤ k)
      rw [show k - (k - 2) = 2 by omega] at h
      exact h.symm
    rw [hsym]
    -- Use `2*C(k,2) = k(k-1)` and `k ≥ 5`.
    have h2 : 2 * Nat.choose k 2 = k * (k - 1) := Nat.two_mul_choose_two k
    have hQ2 : (2 : ℚ) * (Nat.choose k 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
      have hcast := congrArg (fun x : ℕ => (x : ℚ)) h2
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ k)] at hcast
      exact hcast
    have hkQ : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hksub : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]
      ring
    rw [hksub]
    norm_num
    nlinarith [hQ2, hkQ]
  · -- `n ≥ 2`: compare with `C(N,3)`.
    have hn2 : 2 ≤ n := by omega
    have hchoose_ge3 : Nat.choose N 3 ≤ Nat.choose N (k - 2) := by
      by_cases hkn : k - 3 ≤ n
      · -- `k-2 ≤ N/2`.
        have hhalf : k - 2 ≤ N / 2 := by omega
        have hd : 3 + (k - 5) = k - 2 := by omega
        have h := choose_three_le_choose_aux N (k - 5) (by omega)
        simpa [hd] using h
      · -- Use symmetry and `n+1 ≤ N/2`.
        have hkbig : n + 3 ≤ k := by omega
        have hsym : Nat.choose N (k - 2) = Nat.choose N (n + 1) := by
          have h := Nat.choose_symm (by omega : n + 1 ≤ N)
          have hsub : N - (n + 1) = k - 2 := by omega
          rw [hsub] at h
          exact h
        rw [hsym]
        have hhalf : n + 1 ≤ N / 2 := by omega
        have h := choose_three_le_choose_aux N (n - 2) (by omega)
        simpa [show 3 + (n - 2) = n + 1 by omega] using h
    have hQchoose : (Nat.choose N 3 : ℚ) ≤ (Nat.choose N (k - 2) : ℚ) := by
      exact_mod_cast hchoose_ge3
    exact le_trans hQ3 hQchoose

/-- Base diagonal case: `Fbase k n ≥ 0` for `k ≥ 5` and `n ≥ 1`. -/
lemma Fbase_nonneg (k n : ℕ) (hk : 5 ≤ k) (hn : 1 ≤ n) : 0 ≤ Fbase k n := by
  -- Induct on `n` from `n = 1`.
  induction n, hn using Nat.le_induction with
  | base =>
      rw [Fbase_one k (by omega)]
      have hkQ : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
  | succ n hn ih =>
      have hstep := Fbase_step k n (by omega)
      have hlin := choose_ge_linear k n hk hn
      -- `F(k,n+1) = F(k,n) + step ≥ 0`.
      have hstep_nonneg : 0 ≤ Fbase k (n + 1) - Fbase k n := by
        rw [hstep]
        linarith
      rw [sub_nonneg] at hstep_nonneg
      linarith

/-! ## The base case `q = 5`, `k ≤ 4` -/

/-- `binD 5 n k ≥ 0` for `1 ≤ k ≤ 4` and `n ≥ 1`. -/
lemma binD_five_nonneg (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    0 ≤ binD 5 n k := by
  have hV5 : (Nat.choose (n + 5 - 1) (5 - 1) : ℚ) =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) / 24 := by
    have harg1 : n + 5 - 1 = n + 4 := by omega
    have harg2 : 5 - 1 = 4 := by norm_num
    rw [harg1, harg2]
    exact choose_four_shift_q n
  unfold binD
  rw [hV5]
  -- The five (four here) cases `k = 1,2,3,4`.
  interval_cases k
  · -- `k = 1`
    rw [U_one_q n]
    norm_num
    nlinarith [hn]
  · -- `k = 2`
    rw [U_two_q n]
    norm_num
    nlinarith [hn]
  · -- `k = 3`
    rw [U_three_q n]
    norm_num
    nlinarith [hn]
  · -- `k = 4`
    rw [U_four_q n]
    norm_num
    -- The remainder is `(n(n-3)^2 + 14n + 6)/6 ≥ 0`.
    nlinarith [sq_nonneg ((n : ℚ) - 3), hn]

/-! ## Lemma `lem:binom` -/

/-- **Lemma `lem:binom`** (Paper 8): for `q ≥ 5`, `n ≥ 1`, `1 ≤ k ≤ q`,
`(q-k)(n^2 - C(n+k-1,k)) - n(q-3)(n-1) ≥ n^2 - C(n+q-1,q-1)`. -/
theorem lem_binom (q n k : ℕ) (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ) ≤
      ((q - k : ℕ) : ℤ) * ((n : ℤ) ^ 2 - (Nat.choose (n + k - 1) k : ℤ)) -
        (n : ℤ) * ((q - 3 : ℕ) : ℤ) * ((n : ℤ) - 1) := by
  -- Prove `0 ≤ binD q n k` in `ℚ`, then transport to `ℤ`.
  have hmain : 0 ≤ binD q n k := by
    -- Base index `q0 = k` if `k ≥ 5`, otherwise `q0 = 5`.
    have hprop : ∀ q0, 5 ≤ q0 → k ≤ q0 → 0 ≤ binD q0 n k →
        ∀ d : ℕ, 0 ≤ binD (q0 + d) n k := by
      intro q0 hq0 hkq0 hbase d
      induction d with
      | zero => simpa using hbase
      | succ d ih =>
          -- `binD (q0+d+1) = binD (q0+d) + n + U(q0+d) - U_k ≥ binD`.
          have hrec := binD_succ (q0 + d) n k (by omega) (by omega)
          -- `U n k ≤ U n (q0+d)` since `k ≤ q0+d`.
          have hmono : U n k ≤ U n (q0 + d) :=
            U_mono n hn (by omega : k ≤ q0 + d)
          have hpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
          have hinc : 0 ≤ binD (q0 + d) n k +
              ((n : ℚ) + U n (q0 + d) - U n k) := by linarith
          have hnext : binD (q0 + (d + 1)) n k =
              binD (q0 + d) n k + ((n : ℚ) + U n (q0 + d) - U n k) := by
            have heq : q0 + (d + 1) = q0 + d + 1 := by omega
            rw [heq]
            linarith [hrec]
          rw [hnext]
          exact hinc
    by_cases hk5 : 5 ≤ k
    · -- Base at `q0 = k`: diagonal case.
      have hbase : 0 ≤ binD k n k := by
        rw [binD_diag_eq_Fbase k n (by omega)]
        exact Fbase_nonneg k n hk5 hn
      have h := hprop k hk5 le_rfl hbase (q - k)
      have harg : k + (q - k) = q := by omega
      rwa [harg] at h
    · -- `k ≤ 4`: base at `q0 = 5`.
      have hbase : 0 ≤ binD 5 n k :=
        binD_five_nonneg n k hn hk1 (by omega)
      have h := hprop 5 le_rfl (by omega) hbase (q - 5)
      have harg : 5 + (q - 5) = q := by omega
      rwa [harg] at h
  -- Identify the rational difference with the integer difference cast to `ℚ`.
  have hcast : (n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ) ≤
      ((q - k : ℕ) : ℤ) * ((n : ℤ) ^ 2 - (Nat.choose (n + k - 1) k : ℤ)) -
        (n : ℤ) * ((q - 3 : ℕ) : ℤ) * ((n : ℤ) - 1) := by
    -- The difference of the two integer sides casts to `binD q n k`.
    have hdiff : binD q n k =
        ((((q - k : ℕ) : ℤ) * ((n : ℤ) ^ 2 -
          (Nat.choose (n + k - 1) k : ℤ)) -
        (n : ℤ) * ((q - 3 : ℕ) : ℤ) * ((n : ℤ) - 1)) -
        ((n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ)) : ℚ) := by
      unfold binD U
      push_cast
      ring
    have hnonneg : (0 : ℤ) ≤
        (((q - k : ℕ) : ℤ) * ((n : ℤ) ^ 2 -
          (Nat.choose (n + k - 1) k : ℤ)) -
        (n : ℤ) * ((q - 3 : ℕ) : ℤ) * ((n : ℤ) - 1)) -
        ((n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ)) := by
      have hQ : (0 : ℚ) ≤
          ((((q - k : ℕ) : ℤ) * ((n : ℤ) ^ 2 -
            (Nat.choose (n + k - 1) k : ℤ)) -
          (n : ℤ) * ((q - 3 : ℕ) : ℤ) * ((n : ℤ) - 1)) -
          ((n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ)) : ℚ) := by
        rw [← hdiff]
        exact hmain
      exact_mod_cast hQ
    linarith
  exact_mod_cast hcast

#print axioms six_mul_choose_three
#print axioms twentyfour_mul_choose_four
#print axioms U_one_q
#print axioms U_two_q
#print axioms U_three_q
#print axioms U_four_q
#print axioms choose_four_shift_q
#print axioms binD_succ
#print axioms binD_diag_eq_Fbase
#print axioms Fbase_one
#print axioms Fbase_step
#print axioms choose_three_le_choose_aux
#print axioms choose_ge_linear
#print axioms Fbase_nonneg
#print axioms binD_five_nonneg
#print axioms lem_binom

end Paper8
end NumericalSemigroup
