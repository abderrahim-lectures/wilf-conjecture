import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.EnvelopeBoolean

/-!
# Paper 6 (`wilf-corrected-concentrated-bound`, v3): the corrected concentrated bound

This file formalizes the analytic core of Paper 6:

* `lem:concentrated` (concentrated band identity): for a concentrated
  numerical semigroup `S` of depth `q ≥ 4`, with `n = |P ∩ L|`,
  - `d_q = n + ∑_{r=2}^q T_r`,
  - `|L| = q + (n-1)(q-1) + ∑_{r=2}^q ∑_{w=1}^{q-r} h_r^(w)`,
  - `W_0 - rho = n(n-1)(q-1) + ∑_{r=2}^q (-q T_r + n ∑_{w=1}^{q-r} h_r^(w))`;
* `lem:gap`: the general gap expansion
  `G_q(S) = K_q(n) + rho - n L_p + ∑_{j=2}^q (n(q-j)-q) b_j`;
* `thm:corrected`: for every concentrated `S` of depth `q ≥ 4` and `n ≥ 1`,
  `W_0(S) - rho(S) ≥ B_q(n) ≥ C_q(n)`, where
  `B_q(n) = min_{1≤k≤q} (q-k)(n^2 - C(n+k-1,k))` and
  `C_q(n) = n^2 - C(n+q-1,q-1)`.

The proof of `thm:corrected` follows the paper: the normalized band table
`lambda_{r,w} = h_r^(w)/B_r` is affine-linearly decomposed into Boolean
threshold tables (implemented constructively by peeling the minimum positive
value), the Boolean tables are classified by their suffix lengths `t_r`, and
the resulting hockey-stick identity is verified in exact rational arithmetic.

All declarations below are proved without `sorry`, `native_decide`, or new
axioms.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Depth5Gen
open EnvelopeBoolean

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper6Corrected

noncomputable section

/-! ## Definitions attached to `lem:gap`, `thm:corrected`, and the linear relaxation -/

/-- Row width `W_r = q + 1 - r` of the normalized band table. -/
def rowW (q r : ℕ) : ℕ := q + 1 - r

/-- The `k`-th summand of the corrected bound:
`(q-k)(n^2 - C(n+k-1,k))`. -/
def bTerm (q n k : ℕ) : ℤ :=
  ((q - k : ℕ) : ℤ) * ((n : ℤ) ^ 2 - (Nat.choose (n + k - 1) k : ℤ))

/-- `B_q(n) = min_{1≤k≤q} (q-k)(n^2 - C(n+k-1,k))` as an integer. -/
noncomputable def Bq (q n : ℕ) : ℤ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (fun k => bTerm q n k)
  else
    0

/-- `C_q(n) = n^2 - C(n+q-1,q-1)` as an integer. -/
def Cq (q n : ℕ) : ℤ :=
  (n : ℤ) ^ 2 - (Nat.choose (n + q - 1) (q - 1) : ℤ)

/-- The constant `K_q(n)` appearing in `lem:gap`. -/
def Kq (q n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1) +
    (Nat.choose (n + q - 2) (q - 1) : ℤ) - (n : ℤ) ^ 2

/-- The affine linear functional `F(lambda)` of `eq:Flam`:
`n(n-1)(q-1) + ∑_{r=2}^q B_r(-q λ_{r,W_r} + n ∑_{w=1}^{q-r} λ_{r,w})`. -/
def Fval (q n : ℕ) (lam : ℕ → ℕ → ℚ) : ℚ :=
  (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
    ∑ r ∈ Finset.Icc 2 q,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * lam r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), lam r w)

/-- A real (rational) monotone normalized band table on the staircase
`2 ≤ r ≤ q`, `1 ≤ w ≤ W_r`, with `λ_{r,0} = 0`. -/
structure IsStairTable (q : ℕ) (lam : ℕ → ℕ → ℚ) : Prop where
  zero : ∀ r, lam r 0 = 0
  nonneg : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → 0 ≤ lam r w
  le_one : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → lam r w ≤ 1
  wmono : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ rowW q r →
    lam r w ≤ lam r (w + 1)
  rmono : ∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
    lam r w ≤ lam (r - 1) w

/-- A Boolean monotone normalized band table (`0/1` entries) on the staircase. -/
structure IsBoolStair (q : ℕ) (b : ℕ → ℕ → ℚ) : Prop where
  zero : ∀ r, b r 0 = 0
  bool : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → b r w = 0 ∨ b r w = 1
  wmono : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ rowW q r →
    b r w ≤ b r (w + 1)
  rmono : ∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
    b r w ≤ b (r - 1) w

/-- Every Boolean staircase table is a real staircase table. -/
lemma IsBoolStair.toIsStairTable {q : ℕ} {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b) :
    IsStairTable q b where
  -- The dummy entry `λ_{r,0}` vanishes.
  zero := hb.zero
  -- Boolean values are nonnegative.
  nonneg := by
    intro r w hr2 hrq hw1 hwW
    rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Boolean values are at most one.
  le_one := by
    intro r w hr2 hrq hw1 hwW
    rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Monotonicity in the width variable.
  wmono := hb.wmono
  -- Inter-row monotonicity.
  rmono := hb.rmono

/-! ## Elementary properties of `B_q` and `C_q` -/

/-- For `q ≥ 1`, `B_q(n)` is the `inf'` of the summands `bTerm q n k`. -/
lemma Bq_eq_inf {q n : ℕ} (hq : 1 ≤ q) :
    Bq q n =
      (Finset.Icc 1 q).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
        (fun k => bTerm q n k) := by
  -- Unfold the definition and discharge its `1 ≤ q` test.
  unfold Bq
  rw [dite_eq_left hq]

/-- Every summand is at least the minimum `B_q(n)`. -/
lemma Bq_le_bTerm {q n k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    Bq q n ≤ bTerm q n k := by
  -- Rewrite `B_q` as an `inf'` and use the universal lower-bound property.
  rw [Bq_eq_inf hq]
  exact Finset.inf'_le (fun k => bTerm q n k) (Finset.mem_Icc.mpr ⟨hk1, hkq⟩)

/-- `B_q(n)` is attained by some summand `k ∈ [1,q]`. -/
lemma exists_bTerm_eq_Bq {q n : ℕ} (hq : 1 ≤ q) :
    ∃ k ∈ Finset.Icc 1 q, bTerm q n k = Bq q n := by
  -- The minimum of a nonempty finite set is one of its elements.
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.Icc 1 q) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
    (fun k => bTerm q n k)
  refine ⟨k, hk, ?_⟩
  rw [Bq_eq_inf hq]
  exact hval.symm

/-- For `n = 1`, every summand of `B_q` vanishes, hence `B_q = 0`. -/
lemma Bq_one (q : ℕ) (hq : 1 ≤ q) : Bq q 1 = 0 := by
  -- Each summand is `(q-k)((1)^2 - C(k,k)) = 0`.
  have hterm : ∀ k ∈ Finset.Icc 1 q, bTerm q 1 k = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    -- `C(1+k-1,k) = C(k,k) = 1` and `1^2 = 1`.
    unfold bTerm
    have hchoose : Nat.choose (1 + k - 1) k = 1 := by
      rw [show 1 + k - 1 = k by omega, Nat.choose_self]
    rw [hchoose]
    norm_num
  -- Lower bound `0 ≤ B_q`: all summands are `0`.
  have hge : (0 : ℤ) ≤ Bq q 1 := by
    rw [Bq_eq_inf hq]
    apply Finset.le_inf'
    intro k hk
    rw [hterm k hk]
  -- Upper bound `B_q ≤ 0`: evaluate at `k = 1`.
  have hle : Bq q 1 ≤ 0 := by
    have h := Bq_le_bTerm (q := q) (n := 1) (k := 1) hq le_rfl hq
    simpa [hterm 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩)] using h
  exact le_antisymm hle hge

/-- `B_q(n)` is nonpositive for `q ≥ 4` and `n ≥ 1`, because the term `k = q`
is `0`. -/
lemma Bq_nonpos {q n : ℕ} (hq : 4 ≤ q) (_hn : 1 ≤ n) : Bq q n ≤ 0 := by
  -- Evaluate the minimum at the admissible index `k = q`.
  have h := Bq_le_bTerm (q := q) (n := n) (k := q) (by omega) (by omega) le_rfl
  have hterm : bTerm q n q = 0 := by
    -- The factor `q - q` vanishes.
    unfold bTerm
    simp
  simpa [hterm] using h

/-- The Bernoulli/binomial `U_k = C(n+k-1,k)` as a rational number. -/
def U (n k : ℕ) : ℚ := (Nat.choose (n + k - 1) k : ℚ)

/-- The hockey-stick identity `∑_{j=0}^{L} C(n+j-1,j) = C(n+L,L)` in `ℚ`. -/
lemma sum_U_range (n L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), U n j) = (Nat.choose (n + L) L : ℚ) := by
  -- Induct on the top index `L`, using Pascal's identity.
  induction L with
  | zero =>
      -- Base case: `U_0 = C(n-1,0) = 1 = C(n,0)`.
      simp [U]
  | succ L ih =>
      -- Split the last term of the range sum.
      rw [Finset.sum_range_succ, ih]
      -- The last term is `U_{L+1} = C(n+L, L+1)`.
      have hlast : U n (L + 1) = (Nat.choose (n + L) (L + 1) : ℚ) := by
        unfold U
        rw [show n + (L + 1) - 1 = n + L by omega]
      rw [hlast]
      -- Apply Pascal's identity `C(n+L+1, L+1) = C(n+L,L) + C(n+L,L+1)`.
      have hp := Nat.choose_succ_succ (n + L) L
      -- Cast the integer identity to `ℚ`, then push the successor indices.
      have hpQ : (Nat.choose (n + L + 1) (L + 1) : ℚ) =
          (Nat.choose (n + L) L : ℚ) + (Nat.choose (n + L) (L + 1) : ℚ) := by
        exact_mod_cast hp
      rw [show n + (L + 1) = n + L + 1 by omega]
      rw [hpQ]

/-- Monotonicity of `U_k = C(n+k-1,k)` in `k` for `n ≥ 1`. -/
lemma U_mono (n : ℕ) (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) : U n a ≤ U n b := by
  -- Rewrite both binomials with fixed lower index `n-1`.
  have hA : U n a = (Nat.choose (n + a - 1) (n - 1) : ℚ) := by
    unfold U
    have hk : n - 1 ≤ n + a - 1 := by omega
    have hsym := Nat.choose_symm hk
    rw [show n + a - 1 - (n - 1) = a by omega] at hsym
    exact_mod_cast hsym
  have hB : U n b = (Nat.choose (n + b - 1) (n - 1) : ℚ) := by
    unfold U
    have hk : n - 1 ≤ n + b - 1 := by omega
    have hsym := Nat.choose_symm hk
    rw [show n + b - 1 - (n - 1) = b by omega] at hsym
    exact_mod_cast hsym
  rw [hA, hB]
  -- Fix the lower index and increase the upper index.
  exact_mod_cast Nat.choose_le_choose (n - 1) (by omega : n + a - 1 ≤ n + b - 1)

/-- Hockey-stick domination: `(q-k)U_k ≤ C(n+q-1,q-1)` for `1 ≤ k ≤ q-1`. -/
lemma mul_U_le_top_choose (n q k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkq : k ≤ q - 1) :
    ((q - k : ℕ) : ℚ) * U n k ≤ (Nat.choose (n + q - 1) (q - 1) : ℚ) := by
  -- The right side is the full hockey-stick sum `∑_{j=0}^{q-1} U_j`.
  have hV : (Nat.choose (n + q - 1) (q - 1) : ℚ) =
      ∑ j ∈ Finset.range q, U n j := by
    have h := sum_U_range n (q - 1)
    rw [show n + (q - 1) = n + q - 1 by omega] at h
    rw [← h]
    have hqeq : q - 1 + 1 = q := Nat.sub_add_cancel (by omega : 1 ≤ q)
    rw [hqeq]
  -- Rewrite `(q-k)U_k` as the constant sum over `j ∈ [k,q-1]`.
  have hconst : ((q - k : ℕ) : ℚ) * U n k =
      ∑ j ∈ Finset.Icc k (q - 1), U n k := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : q - 1 + 1 - k = q - k := by omega
    rw [hcard]
    ring
  rw [hV, hconst]
  -- Compare with `∑_{j=k}^{q-1} U_j ≤ ∑_{j=0}^{q-1} U_j`.
  have hstep1 : (∑ j ∈ Finset.Icc k (q - 1), U n k) ≤
      ∑ j ∈ Finset.Icc k (q - 1), U n j := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact U_mono n hn hj.1
  have hstep2 : (∑ j ∈ Finset.Icc k (q - 1), U n j) ≤
      ∑ j ∈ Finset.range q, U n j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j hj hnot
      -- Every `U` is a cast of a natural number, hence nonnegative.
      unfold U
      positivity
  exact hstep1.trans hstep2

/-- For `q ≥ 4` and `n ≥ 1`, `C(n+q-1,q-1) ≥ n^2`. -/
lemma top_choose_ge_square (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    (n : ℤ) ^ 2 ≤ (Nat.choose (n + q - 1) (q - 1) : ℤ) := by
  -- Symmetry turns the binomial into `C(n+q-1, n)`.
  have hsym : Nat.choose (n + q - 1) (q - 1) = Nat.choose (n + q - 1) n := by
    have h := Nat.choose_symm (by omega : n ≤ n + q - 1)
    rw [show n + q - 1 - n = q - 1 by omega] at h
    exact h
  -- Monotonicity in the upper index gives `≥ C(n+3,n)`.
  have hmono : Nat.choose (n + 3) n ≤ Nat.choose (n + q - 1) n :=
    Nat.choose_le_choose n (by omega : n + 3 ≤ n + q - 1)
  -- Symmetry again: `C(n+3,n) = C(n+3,3)`.
  have hsym3 : Nat.choose (n + 3) n = Nat.choose (n + 3) 3 := by
    have h := Nat.choose_symm (by omega : 3 ≤ n + 3)
    rw [show n + 3 - 3 = n by omega] at h
    exact h
  -- Pascal: `C(n+3,3) = C(n+2,2) + C(n+2,3)`.
  have hpascal : Nat.choose (n + 3) 3 =
      Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 := by
    have h := Nat.choose_succ_succ (n + 2) 2
    simp only [Nat.succ_eq_add_one] at h
    rw [show n + 2 + 1 = n + 3 by omega] at h
    rw [show 2 + 1 = 3 by omega] at h
    exact h
  -- The depth-four identity `C(n+2,3) = n^2 + C(n,3)`.
  have h43 := GeneralProfileBands.choose_add_two_three n
  -- Combine the integer inequalities.
  have hmain : n ^ 2 ≤ Nat.choose (n + 3) 3 := by
    rw [hpascal, h43]
    omega
  -- Cast the natural inequality to `ℤ`.
  have hZ : (n : ℤ) ^ 2 ≤ (Nat.choose (n + 3) 3 : ℤ) := by
    exact_mod_cast hmain
  have hV : Nat.choose (n + 3) 3 ≤ Nat.choose (n + q - 1) (q - 1) := by
    rw [hsym, ← hsym3]
    exact hmono
  have hVZ : (Nat.choose (n + 3) 3 : ℤ) ≤
      (Nat.choose (n + q - 1) (q - 1) : ℤ) := by
    exact_mod_cast hV
  exact hZ.trans hVZ

/-- Every summand of `B_q(n)` is at least `C_q(n)`. -/
lemma Cq_le_bTerm (q n k : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) : Cq q n ≤ bTerm q n k := by
  -- Split off the last index `k = q`.
  by_cases hk_eq : k = q
  · -- At `k = q` the summand is zero and `C_q(n) = n^2 - V ≤ 0`.
    subst k
    have hterm : bTerm q n q = 0 := by
      unfold bTerm
      simp
    rw [hterm]
    unfold Cq
    -- It remains to show `n^2 ≤ C(n+q-1,q-1)`.
    have htop := top_choose_ge_square q n hq hn
    linarith
  · -- For `1 ≤ k ≤ q-1`, use `(q-k) U_k ≤ V`.
    have hk_le : k ≤ q - 1 := by omega
    -- Work in `ℚ` first, where `bTerm` is `(q-k)(n^2 - U_k)`.
    have hQ : (Cq q n : ℚ) ≤ (bTerm q n k : ℚ) := by
      -- Cast the definitions to `ℚ`.
      unfold Cq bTerm
      push_cast
      -- The domination inequality `(q-k) U_k ≤ V`, converted to the explicit binomial.
      have hdom : ((q - k : ℕ) : ℚ) * (Nat.choose (n + k - 1) k : ℚ) ≤
          (Nat.choose (n + q - 1) (q - 1) : ℚ) := by
        simpa [U] using mul_U_le_top_choose n q k hn hk1 hk_le
      -- Since `q-k ≥ 1`, multiplying `n^2` by `q-k` only increases it.
      have hqk : (1 : ℚ) ≤ ((q - k : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 1 ≤ q - k)
      have hn2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := by positivity
      have h1 : (n : ℚ) ^ 2 ≤ ((q - k : ℕ) : ℚ) * (n : ℚ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hqk hn2
        simpa using this
      -- Expand the product and compare using `h1` and `hdom`.
      have hexp : ((q - k : ℕ) : ℚ) *
            ((n : ℚ) ^ 2 - (Nat.choose (n + k - 1) k : ℚ)) =
          ((q - k : ℕ) : ℚ) * (n : ℚ) ^ 2 -
            ((q - k : ℕ) : ℚ) * (Nat.choose (n + k - 1) k : ℚ) := by ring
      rw [hexp]
      linarith
    -- Transport the rational inequality back to `ℤ`.
    exact_mod_cast hQ

/-- **Second inequality of `thm:corrected`**: for `q ≥ 4` and `n ≥ 1`,
`B_q(n) ≥ C_q(n) = n^2 - C(n+q-1,q-1)`. -/
theorem Bq_ge_Cq (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    Cq q n ≤ Bq q n := by
  -- Unfold `B_q` as the minimum over `k ∈ [1,q]`.
  rw [Bq_eq_inf (by omega : 1 ≤ q)]
  apply Finset.le_inf'
  intro k hk
  rw [Finset.mem_Icc] at hk
  -- Every summand dominates `C_q(n)`.
  exact Cq_le_bTerm q n k hq hn hk.1 hk.2

/-! ## Boolean suffix classification -/

/-- A monotone `{0,1}` row of width `W` is a suffix of ones: there is a unique
length `t ∈ [0,W]` such that `f w = 1 ↔ W - t < w` for `1 ≤ w ≤ W`. -/
lemma row_suffix_cutoff {W : ℕ} (f : ℕ → ℚ) (_h0 : f 0 = 0)
    (hb : ∀ w, 1 ≤ w → w ≤ W → f w = 0 ∨ f w = 1)
    (hm : ∀ w, 1 ≤ w → w + 1 ≤ W → f w ≤ f (w + 1)) :
    ∃ t ≤ W, ∀ w, 1 ≤ w → w ≤ W → (f w = 1 ↔ W - t < w) := by
  classical
  -- Extend monotonicity to arbitrary comparable indices in `[1,W]`.
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ W → f a ≤ f b := by
    intro a b ha hab hbW
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
        -- One step of the row monotonicity.
        exact le_trans (ih (by omega)) (hm b (by omega) (by omega))
  -- Split according to whether the row contains a `1`.
  by_cases h : ∃ w, 1 ≤ w ∧ w ≤ W ∧ f w = 1
  · -- `w0` is the first position carrying a `1`.
    let w0 := Nat.find h
    have hw0 : 1 ≤ w0 ∧ w0 ≤ W ∧ f w0 = 1 := Nat.find_spec h
    have hw0_min : ∀ w, w < w0 → ¬ (1 ≤ w ∧ w ≤ W ∧ f w = 1) :=
      fun w hlt => Nat.find_min h hlt
    -- The suffix length is `W - w0 + 1`.
    refine ⟨W - w0 + 1, by omega, ?_⟩
    -- Simplify the threshold `W - (W - w0 + 1) = w0 - 1`.
    have hval : W - (W - w0 + 1) = w0 - 1 := by omega
    intro w hw1 hwW
    rw [hval]
    constructor
    · -- If `f w = 1`, minimality of `w0` forces `w0 ≤ w`.
      intro hfw
      have hw0le : w0 ≤ w := by
        by_contra hnot
        have hlt : w < w0 := by omega
        exact hw0_min w hlt ⟨hw1, hwW, hfw⟩
      omega
    · -- If `w0 - 1 < w`, monotonicity and the Boolean range force `f w = 1`.
      intro hgt
      have hw0le : w0 ≤ w := by omega
      have hle := hmono w0 w hw0.1 hw0le hwW
      rw [hw0.2.2] at hle
      rcases hb w hw1 hwW with h0w | h1w
      · rw [h0w] at hle
        norm_num at hle
      · exact h1w
  · -- No row entry equals `1`: the suffix length is `t = 0`.
    have hno : ∀ w, 1 ≤ w → w ≤ W → f w ≠ 1 := by
      intro w hw1 hwW hfw
      exact h ⟨w, hw1, hwW, hfw⟩
    refine ⟨0, by omega, ?_⟩
    intro w hw1 hwW
    constructor
    · intro hfw
      -- A `1` would contradict the assumption that no entry is `1`.
      exfalso
      exact hno w hw1 hwW hfw
    · intro hlt
      -- `W - 0 < w` contradicts `w ≤ W`.
      omega

/-- Every Boolean staircase table admits row suffix lengths `t r ∈ [0,W_r]`. -/
lemma exists_bool_cutoffs {q : ℕ} {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b) :
    ∃ t : ℕ → ℕ, ∀ r, 2 ≤ r → r ≤ q →
      t r ≤ rowW q r ∧
        ∀ w, 1 ≤ w → w ≤ rowW q r → (b r w = 1 ↔ rowW q r - t r < w) := by
  classical
  -- Produce a cutoff for every row, with a dummy value off the staircase.
  have hcut : ∀ r, ∃ t, 2 ≤ r → r ≤ q →
      t ≤ rowW q r ∧
        ∀ w, 1 ≤ w → w ≤ rowW q r → (b r w = 1 ↔ rowW q r - t < w) := by
    intro r
    by_cases hr : 2 ≤ r ∧ r ≤ q
    · -- Apply the single-row suffix lemma.
      obtain ⟨t, htw, hspec⟩ := row_suffix_cutoff (W := rowW q r) (f := b r)
        (hb.zero r)
        (fun w hw1 hwW => hb.bool r w hr.1 hr.2 hw1 hwW)
        (fun w hw1 hwW => hb.wmono r w hr.1 hr.2 hw1 hwW)
      exact ⟨t, fun _ _ => ⟨htw, hspec⟩⟩
    · -- Outside `[2,q]` any value works.
      exact ⟨0, fun h2 hq => absurd ⟨h2, hq⟩ hr⟩
  -- Choose the cutoffs.
  choose t ht using hcut
  exact ⟨t, fun r hr2 hrq => ht r hr2 hrq⟩

/-- Inter-row monotonicity forces `t_{r-1} ≥ t_r + 1` whenever `t_r ≥ 1`. -/
lemma bool_cutoff_step {q : ℕ} {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b)
    {t : ℕ → ℕ}
    (ht : ∀ r, 2 ≤ r → r ≤ q →
      t r ≤ rowW q r ∧
        ∀ w, 1 ≤ w → w ≤ rowW q r → (b r w = 1 ↔ rowW q r - t r < w))
    {r : ℕ} (hr3 : 3 ≤ r) (hrq : r ≤ q) (htr : 1 ≤ t r) :
    t r + 1 ≤ t (r - 1) := by
  -- The first position of the suffix in row `r`.
  set Wr := rowW q r
  set w0 := Wr - t r + 1
  have hr2 : 2 ≤ r := by omega
  have htrle := ht r hr2 hrq
  have hprev := ht (r - 1) (by omega) (by omega)
  -- Row `r-1` has width `W_r + 1`.
  have hWprev : rowW q (r - 1) = Wr + 1 := by
    dsimp [Wr]
    unfold rowW
    omega
  -- `w0` lies in both row ranges.
  have hw0_1 : 1 ≤ w0 := by dsimp [w0]; omega
  have hw0_le : w0 ≤ Wr := by dsimp [w0]; omega
  have hw0_le_prev : w0 ≤ rowW q (r - 1) := by rw [hWprev]; omega
  -- Row `r` is `1` at `w0`.
  have hb_r : b r w0 = 1 := by
    exact (htrle.2 w0 hw0_1 hw0_le).mpr (by dsimp [w0]; omega)
  -- Vertical monotonicity gives `1 ≤ b (r-1) w0`; since values are `0/1`, it is `1`.
  have hle := hb.rmono r w0 hr3 hrq hw0_1 hw0_le
  have hb_prev : b (r - 1) w0 = 1 := by
    rcases hb.bool (r - 1) w0 (by omega) (by omega) hw0_1 hw0_le_prev with h0 | h1
    · rw [hb_r, h0] at hle
      norm_num at hle
    · exact h1
  -- Read off the cutoff inequality in row `r-1`.
  have hineq := (hprev.2 w0 hw0_1 hw0_le_prev).mp hb_prev
  rw [hWprev] at hineq
  dsimp [w0, Wr] at hineq
  unfold rowW at hWprev hineq
  omega

/-- The positive suffix lengths form an initial segment `2..k`: there exists
`k ∈ [1,q]` such that `t_r ≥ 1 ↔ r ≤ k` on the staircase, and
`t_r ≥ k + 1 - r` for `2 ≤ r ≤ k`. -/
lemma cutoff_class (q : ℕ) (hq : 2 ≤ q) (t : ℕ → ℕ)
    (hstep : ∀ r, 3 ≤ r → r ≤ q → 1 ≤ t r → t r + 1 ≤ t (r - 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ q ∧
      (∀ r, 2 ≤ r → r ≤ q → (1 ≤ t r ↔ r ≤ k)) ∧
      (∀ r, 2 ≤ r → r ≤ k → k + 1 - r ≤ t r) := by
  classical
  -- The set of rows with a positive suffix length.
  let P := (Finset.Icc 2 q).filter (fun r => 1 ≤ t r)
  by_cases hP : P.Nonempty
  · -- If some row is positive, let `k` be the largest such row.
    let k := P.max' hP
    have hkP : k ∈ P := Finset.max'_mem P hP
    have hk_mem : 2 ≤ k ∧ k ≤ q ∧ 1 ≤ t k := by
      have hk' := hkP
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hk'
      exact ⟨hk'.1.1, hk'.1.2, hk'.2⟩
    -- Downward induction: positivity propagates from `k` down to every `r ≥ 2`.
    have hpos_down : ∀ d, d ≤ k - 2 → 1 ≤ t (k - d) := by
      intro d
      induction d with
      | zero =>
          -- Base row `k`.
          intro _
          simpa using hk_mem.2.2
      | succ d ih =>
          -- Step from row `k-d` to row `k-d-1`.
          intro hd
          have hd' : d ≤ k - 2 := by omega
          have ih' := ih hd'
          have hrow : 3 ≤ k - d := by omega
          have hqrow : k - d ≤ q := by omega
          have hle := hstep (k - d) hrow hqrow ih'
          have heq : k - (d + 1) = (k - d) - 1 := by omega
          rw [heq]
          omega
    -- Quantitative downward induction: `t_{k-d} ≥ t_k + d`.
    have hlin_down : ∀ d, d ≤ k - 2 → t k + d ≤ t (k - d) := by
      intro d
      induction d with
      | zero =>
          intro _
          simp
      | succ d ih =>
          intro hd
          have hd' : d ≤ k - 2 := by omega
          have ih' := ih hd'
          have hrow : 3 ≤ k - d := by omega
          have hqrow : k - d ≤ q := by omega
          have hpos : 1 ≤ t (k - d) := by omega
          have hle := hstep (k - d) hrow hqrow hpos
          have heq : k - (d + 1) = (k - d) - 1 := by omega
          rw [heq]
          omega
    refine ⟨k, by omega, hk_mem.2.1, ?_, ?_⟩
    · -- Positive rows are exactly `2 ≤ r ≤ k`.
      intro r hr2 hrq
      constructor
      · -- A positive row lies in `P`, hence below its maximum `k`.
        intro htr
        have hrP : r ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hr2, hrq⟩, htr⟩
        exact Finset.le_max' P r hrP
      · -- Conversely every `r ≤ k` is positive by downward propagation.
        intro hrk
        have hd : k - r ≤ k - 2 := by omega
        have h := hpos_down (k - r) hd
        rwa [show k - (k - r) = r by omega] at h
    · -- The lower bound `t_r ≥ k + 1 - r`.
      intro r hr2 hrk
      have hd : k - r ≤ k - 2 := by omega
      have h := hlin_down (k - r) hd
      rw [show k - (k - r) = r by omega] at h
      omega
  · -- If no row is positive, take `k = 1`.
    refine ⟨1, le_rfl, by omega, ?_, ?_⟩
    · intro r hr2 hrq
      constructor
      · intro htr
        -- A positive row would belong to the empty set `P`.
        exfalso
        have hrP : r ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hr2, hrq⟩, htr⟩
        exact hP ⟨r, hrP⟩
      · intro hrle
        omega
    · intro r hr2 hrle
      omega

/-! ## Exact evaluation of the Boolean objective -/

/-- The unweighted hockey-stick sum over the staircase:
`∑_{r=2}^k B_r = U_k - n` for `n ≥ 2`, `k ≥ 2`. -/
lemma sum_B_Icc_two (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) = U n k - (n : ℚ) := by
  -- Start from the full range sum `∑_{r=0}^k B_r = U_k`.
  have hrange := EnvelopeBoolean.sum_B_range hn k
  -- Identify the right side with `U n k`.
  have hU : ((n + k - 1).choose k : ℚ) = U n k := rfl
  rw [hU] at hrange
  -- Split the range into `{0,1}` and `[2,k]`.
  have hset : Finset.range (k + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 k := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 k) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_Icc] at hr'
    rcases hr with rfl | rfl <;> omega
  rw [hset, Finset.sum_union hdisj] at hrange
  -- The first two terms are `B_0 + B_1 = 1 + (n-1) = n`.
  have h01 : (∑ r ∈ ({0, 1} : Finset ℕ), EnvelopeBoolean.B n r) = (n : ℚ) := by
    rw [show ({0, 1} : Finset ℕ) = insert 0 {1} by rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [EnvelopeBoolean.B_zero hn, EnvelopeBoolean.B_one hn]
    ring
  rw [h01] at hrange
  -- Read off the staircase sum.
  linarith

/-- The weighted hockey-stick sum over the staircase:
`∑_{r=2}^k r B_r = (n-1)(k U_k / n - 1)`. -/
lemma sum_rB_Icc_two (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) =
      ((n : ℚ) - 1) * (((k : ℚ) * U n k) / (n : ℚ) - 1) := by
  -- `H n k = U n k` is the full unweighted sum.
  have hH : EnvelopeBoolean.H n k = U n k := by
    rw [EnvelopeBoolean.H_eq hn]
    rfl
  -- The weighted `(k-r)` sum from the existing lemma.
  have hweighted := EnvelopeBoolean.sum_range_weighted hn k
  -- Rewrite the right side of `hweighted` using `H = U`.
  rw [hH] at hweighted
  -- Relate the full `r`-weighted sum to `k H - ∑ (k-r) B_r`.
  have hsplit : (∑ r ∈ Finset.range (k + 1), ((k : ℚ) * EnvelopeBoolean.B n r)) =
      (∑ r ∈ Finset.range (k + 1), ((k - r : ℕ) : ℚ) * EnvelopeBoolean.B n r) +
        (∑ r ∈ Finset.range (k + 1), (r : ℚ) * EnvelopeBoolean.B n r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    -- On `r ≤ k`, `k = (k-r) + r`.
    have hcast : (k : ℚ) = ((k - r : ℕ) : ℚ) + (r : ℚ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [hcast]
    ring
  -- Replace `∑ k B_r` by `k * H`.
  have hmul : (∑ r ∈ Finset.range (k + 1), ((k : ℚ) * EnvelopeBoolean.B n r)) =
      (k : ℚ) * EnvelopeBoolean.H n k := by
    rw [EnvelopeBoolean.H]
    rw [Finset.mul_sum]
  -- Hence the full `r`-weighted sum is `k U - (k/n) U`.
  have hsum_full : (∑ r ∈ Finset.range (k + 1), (r : ℚ) * EnvelopeBoolean.B n r) =
      (k : ℚ) * U n k - ((k : ℚ) / (n : ℚ)) * U n k := by
    calc
      (∑ r ∈ Finset.range (k + 1), (r : ℚ) * EnvelopeBoolean.B n r)
          = (∑ r ∈ Finset.range (k + 1), ((k : ℚ) * EnvelopeBoolean.B n r)) -
              (∑ r ∈ Finset.range (k + 1),
                ((k - r : ℕ) : ℚ) * EnvelopeBoolean.B n r) := by
            rw [hsplit]
            ring
      _ = (k : ℚ) * EnvelopeBoolean.H n k -
            ((k : ℚ) / (n : ℚ)) * U n k := by
            rw [hmul, hweighted]
      _ = (k : ℚ) * U n k - ((k : ℚ) / (n : ℚ)) * U n k := by
            rw [hH]
  -- Remove the `r=0` (zero) and `r=1` (`B_1 = n-1`) terms.
  have hset : Finset.range (k + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 k := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 k) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_Icc] at hr'
    rcases hr with rfl | rfl <;> omega
  have h01 : (∑ r ∈ ({0, 1} : Finset ℕ), (r : ℚ) * EnvelopeBoolean.B n r) =
      (n : ℚ) - 1 := by
    rw [show ({0, 1} : Finset ℕ) = insert 0 {1} by rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [EnvelopeBoolean.B_one hn]
    ring
  have hsplit_range : (∑ r ∈ Finset.range (k + 1), (r : ℚ) * EnvelopeBoolean.B n r) =
      (∑ r ∈ ({0, 1} : Finset ℕ), (r : ℚ) * EnvelopeBoolean.B n r) +
        ∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r := by
    rw [hset, Finset.sum_union hdisj]
  rw [hsplit_range, h01] at hsum_full
  -- Move the constant term and simplify the linear combination of `U`.
  have hmain : (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) =
      ((n : ℚ) - 1) * (((k : ℚ) * U n k) / (n : ℚ) - 1) := by
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    -- Solve the linear equation for the staircase sum first.
    have hSexpr : (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) =
        (k : ℚ) * U n k - ((k : ℚ) / (n : ℚ)) * U n k - ((n : ℚ) - 1) := by
      linarith [hsum_full]
    rw [hSexpr]
    -- Clear the denominator; `field_simp` closes the resulting ring identity.
    field_simp [hn0]
  exact hmain

/-- Exact evaluation of the Boolean objective at suffix cutoffs:
`n(n-1)(q-1) + ∑_{r=2}^k B_r(n(k-r)-q) = (q-k)(n^2 - U_k)`. -/
lemma boolean_explicit (q n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r * ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ)) =
      ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) := by
  -- Split off `k = 1`, where the sum is empty.
  by_cases hk_eq : k = 1
  · subst k
    -- The staircase sum over `[2,1]` is empty.
    have hempty : Finset.Icc 2 1 = (∅ : Finset ℕ) := by
      ext r
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    -- `U_1 = C(n,1) = n`, so `n^2 - U_1 = n(n-1)`.
    have hU1 : U n 1 = (n : ℚ) := by
      unfold U
      simp
    rw [hU1]
    -- Replace the natural subtraction `q - 1` by subtraction in `ℚ`.
    rw [Nat.cast_sub hkq]
    ring
  · -- For `k ≥ 2`, use the two hockey-stick sums.
    have hk2 : 2 ≤ k := by omega
    have hS0 := sum_B_Icc_two n k hn hk2
    have hS1 := sum_rB_Icc_two n k hn hk2
    -- Expand the staircase sum into `n*k*S0 - n*S1 - q*S0`.
    have hsum_expand :
        (∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ))) =
        (n : ℚ) * (k : ℚ) * (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) -
          (n : ℚ) * (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) -
          (q : ℚ) * (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) := by
      -- Rewrite each summand using `k - r = k - r` and linearity.
      have hterm : ∀ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ)) =
          (n : ℚ) * (k : ℚ) * EnvelopeBoolean.B n r -
            (n : ℚ) * ((r : ℚ) * EnvelopeBoolean.B n r) -
            (q : ℚ) * EnvelopeBoolean.B n r := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        -- Cast the natural difference `k - r` using `r ≤ k`.
        rw [Nat.cast_sub hr.2]
        ring
      rw [Finset.sum_congr rfl hterm]
      -- Distribute the finite sums.
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    -- Substitute the two closed-form sums.
    rw [hsum_expand, hS0, hS1]
    -- Replace the natural subtraction `q - k` by subtraction in `ℚ`.
    rw [Nat.cast_sub hkq]
    -- Pure rational algebra.
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
    ring

/-! ## The Boolean objective is bounded below by `B_q(n)` -/

/-- In a Boolean row of width `W_r` with suffix length `t ≥ 1`, the number of
ones among the first `W_r - 1 = q - r` entries equals `t - 1`. -/
lemma bool_row_sum {q r t : ℕ} {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b)
    (hr2 : 2 ≤ r) (hrq : r ≤ q)
    (htle : t ≤ rowW q r)
    (hspec : ∀ w, 1 ≤ w → w ≤ rowW q r → (b r w = 1 ↔ rowW q r - t < w))
    (htpos : 1 ≤ t) :
    (∑ w ∈ Finset.Icc 1 (q - r), b r w) = (t : ℚ) - 1 := by
  -- Unfold the row width so `omega` sees all arithmetic bounds.
  unfold rowW at htle hspec
  -- Every entry in the row is its cutoff indicator.
  have hbw : ∀ w ∈ Finset.Icc 1 (q - r),
      b r w = (if rowW q r - t < w then (1 : ℚ) else 0) := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    -- The range `w ≤ q-r` lies inside the row width `rowW q r`.
    have hwW : w ≤ rowW q r := by
      have : q - r ≤ rowW q r := by unfold rowW; omega
      omega
    by_cases hlt : rowW q r - t < w
    · -- The cutoff condition gives `b r w = 1`.
      rw [(hspec w hw.1 hwW).mpr hlt]
      simp [hlt]
    · -- Otherwise the Boolean value is `0`.
      rcases hb.bool r w hr2 hrq hw.1 hwW with h0 | h1
      · rw [h0]
        simp [hlt]
      · -- `b r w = 1` would contradict the cutoff condition.
        exact absurd ((hspec w hw.1 hwW).mp h1) hlt
  -- Replace the sum by a cardinality of a filtered interval.
  rw [Finset.sum_congr rfl hbw]
  rw [Finset.sum_boole]
  -- Identify the filtered interval.
  have hfilter : (Finset.Icc 1 (q - r)).filter (fun w => rowW q r - t < w) =
      Finset.Icc (rowW q r - t + 1) (q - r) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hw1, hwq⟩, hlt⟩
      exact ⟨by omega, hwq⟩
    · rintro ⟨hlo, hwq⟩
      have hlo1 : 1 ≤ w := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hlo
      exact ⟨⟨hlo1, hwq⟩, by omega⟩
  rw [hfilter, Nat.card_Icc]
  -- The interval has length `t - 1`.
  have hcard : q - r + 1 - (rowW q r - t + 1) = t - 1 := by
    unfold rowW
    omega
  rw [hcard]
  -- Cast `t - 1` to `ℚ`.
  rw [Nat.cast_sub htpos]
  norm_num

/-- **Boolean threshold bound**: for `n ≥ 2` and every Boolean staircase table,
`F(λ) ≥ B_q(n)`. -/
theorem Fval_ge_Bq_of_bool (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair q b) :
    (Bq q n : ℚ) ≤ Fval q n b := by
  classical
  -- Obtain the row suffix lengths `t r` and their initial-segment parameter `k`.
  obtain ⟨t, ht⟩ := exists_bool_cutoffs hb
  have hstep : ∀ r, 3 ≤ r → r ≤ q → 1 ≤ t r → t r + 1 ≤ t (r - 1) := by
    intro r hr3 hrq htr
    exact bool_cutoff_step hb ht hr3 hrq htr
  obtain ⟨k, hk1, hkq, hk_pos, hk_low⟩ :=
    cutoff_class q (by omega : 2 ≤ q) t hstep
  -- The top entry of row `r` is `1` exactly on the positive rows `r ≤ k`.
  have htop_eq : ∀ r, 2 ≤ r → r ≤ q →
      b r (rowW q r) = (if r ≤ k then (1 : ℚ) else 0) := by
    intro r hr2 hrq
    -- Width is positive.
    have hW1 : 1 ≤ rowW q r := by unfold rowW; omega
    by_cases hrk : r ≤ k
    · -- On a positive row, the top entry is `1`.
      simp only [hrk, ite_true]
      have htr : 1 ≤ t r := (hk_pos r hr2 hrq).mpr hrk
      have h := ht r hr2 hrq
      exact (h.2 (rowW q r) hW1 le_rfl).mpr (by omega)
    · -- On a nonpositive row, the suffix length is `0` and the top entry is `0`.
      simp only [hrk, ite_false]
      have htr0 : t r = 0 := by
        have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
        omega
      have h := ht r hr2 hrq
      rcases hb.bool r (rowW q r) hr2 hrq hW1 le_rfl with h0 | h1
      · exact h0
      · -- `b = 1` would force `rowW < rowW`.
        have hlt := (h.2 (rowW q r) hW1 le_rfl).mp h1
        rw [htr0] at hlt
        omega
  -- Any nonpositive row contributes zero to `F`.
  have hzero_row : ∀ r, 2 ≤ r → r ≤ q → ¬ r ≤ k →
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
    intro r hr2 hrq hrk
    have htr0 : t r = 0 := by
      have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
      omega
    -- Every entry in the row, including the top, is zero.
    have hrowzero : ∀ w, 1 ≤ w → w ≤ rowW q r → b r w = 0 := by
      intro w hw1 hwW
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · have hlt := (ht r hr2 hrq).2 w hw1 hwW |>.mp h1
        rw [htr0] at hlt
        omega
    have htop0 : b r (rowW q r) = 0 := by
      apply hrowzero
      · unfold rowW; omega
      · rfl
    have hsum0 : (∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [Finset.mem_Icc] at hw
      apply hrowzero w hw.1
      unfold rowW
      omega
    rw [htop0, hsum0]
    ring
  -- On the positive block `2 ≤ r ≤ k`, evaluate the row sum and top entry.
  have hpos_term : ∀ r ∈ Finset.Icc 2 k,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) =
      EnvelopeBoolean.B n r *
        (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    -- Row `r` is positive and lies on the staircase.
    have hrq : r ≤ q := le_trans hr.2 hkq
    have htr : 1 ≤ t r := (hk_pos r hr.1 hrq).mpr hr.2
    have hspec := (ht r hr.1 hrq).2
    have htle := (ht r hr.1 hrq).1
    have htop1 : b r (rowW q r) = 1 := by
      rw [htop_eq r hr.1 hrq]
      simp only [hr.2, ite_true]
    have hsum := bool_row_sum hb hr.1 hrq htle hspec htr
    rw [htop1, hsum]
    ring
  -- Split the sum over `[2,q]` into `[2,k]` and the zero part.
  have hsum_split : (∑ r ∈ Finset.Icc 2 q,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w)) =
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * b r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) := by
    symm
    apply Finset.sum_subset
    · -- `Icc 2 k ⊆ Icc 2 q`.
      intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1, le_trans hr.2 hkq⟩
    · -- Terms outside `[2,k]` vanish.
      intro r hrq hrnot
      rw [Finset.mem_Icc] at hrq
      have hrk : ¬ r ≤ k := by
        intro hle
        exact hrnot (Finset.mem_Icc.mpr ⟨hrq.1, hle⟩)
      exact hzero_row r hrq.1 hrq.2 hrk
  -- Rewrite `Fval` using `hsum_split` and the positive-block evaluation.
  have hFval_eq : Fval q n b =
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r *
            (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    unfold Fval
    rw [hsum_split]
    congr 1
    exact Finset.sum_congr rfl hpos_term
  -- Bound each `(t r - 1)` below by `k - r`.
  have hsum_ge : (∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1))) ≥
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ)) := by
    apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hlow := hk_low r hr.1 hr.2
    have htr1 : 1 ≤ t r := by omega
    -- Cast `t r ≥ k + 1 - r` to `t r - 1 ≥ k - r`.
    have hnat : k - r ≤ t r - 1 := by omega
    have hcast : ((k - r : ℕ) : ℚ) ≤ (t r : ℚ) - 1 := by
      have hc : ((k - r : ℕ) : ℚ) ≤ ((t r - 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub htr1] at hc
      exact hc
    -- Multiply by the positive coefficient `B_r`.
    apply mul_le_mul_of_nonneg_left _
      (le_of_lt (EnvelopeBoolean.B_pos (n := n) (r := r) hn))
    have hnq : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 0 ≤ n)
    have hmul := mul_le_mul_of_nonneg_left hcast hnq
    linarith
  -- Evaluate the lower bound using the Boolean hockey-stick identity.
  have hreorder :
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r *
            (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ)) =
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r *
            ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ)) := by
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have hexp := boolean_explicit q n k hn hk1 hkq
  -- Finally compare the `k`-th summand with the minimum `B_q(n)`.
  have hBle : (Bq q n : ℚ) ≤
      ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) := by
    have hZ := Bq_le_bTerm (q := q) (n := n) (k := k) (by omega) hk1 hkq
    have hQ : (Bq q n : ℚ) ≤ (bTerm q n k : ℚ) := by exact_mod_cast hZ
    have hbtermQ : (bTerm q n k : ℚ) =
        ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) := by
      unfold bTerm U
      push_cast
      rfl
    rwa [hbtermQ] at hQ
  -- Combine `F ≥ lower expression ≥ B_q`.
  have hbound : (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r *
            (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) ≥
      ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) := by
    calc
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
          ∑ r ∈ Finset.Icc 2 k,
            EnvelopeBoolean.B n r *
              (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1))
          ≥ (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
            ∑ r ∈ Finset.Icc 2 k,
              EnvelopeBoolean.B n r *
                (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ)) := by
              linarith [hsum_ge]
      _ = ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) := by
              rw [hreorder, hexp]
  rw [hFval_eq]
  exact le_trans hBle hbound

/-! ## Threshold decomposition of a real table -/

/-- `F` depends only on the values of `λ` on the staircase. -/
lemma Fval_congr {q n : ℕ} {lam mu : ℕ → ℕ → ℚ}
    (h : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → lam r w = mu r w) :
    Fval q n lam = Fval q n mu := by
  -- Unfold `F` and match the constant and every staircase entry.
  unfold Fval
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  -- The top entry `w = W_r` is in the staircase.
  have hrow1 : 1 ≤ rowW q r := by unfold rowW; omega
  have htop := h r (rowW q r) hr.1 hr.2 hrow1 le_rfl
  -- The inner width sum is also pointwise equal.
  have hsum : (∑ w ∈ Finset.Icc 1 (q - r), lam r w) =
      ∑ w ∈ Finset.Icc 1 (q - r), mu r w := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.mem_Icc] at hw
    apply h r w hr.1 hr.2 hw.1
    have hle : q - r ≤ rowW q r := by unfold rowW; omega
    omega
  rw [htop, hsum]

/-- Affine linearity of `F` along a convex combination of tables. -/
lemma Fval_affine {q n : ℕ} (a c : ℚ) (hac : a + c = 1)
    (b d lam : ℕ → ℕ → ℚ)
    (hlam : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = a * b r w + c * d r w) :
    Fval q n lam = a * Fval q n b + c * Fval q n d := by
  -- The constant term is unchanged because `a + c = 1`.
  have hconst : (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) =
      a * ((n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1)) +
        c * ((n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1)) := by
    rw [← add_mul, hac, one_mul]
  -- The staircase sum is affine by linearity of finite sums.
  have hsum_eq :
      (∑ r ∈ Finset.Icc 2 q,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * lam r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), lam r w)) =
      a * (∑ r ∈ Finset.Icc 2 q,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * b r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w)) +
      c * (∑ r ∈ Finset.Icc 2 q,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * d r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), d r w)) := by
    -- Factor the scalars into the sums and distribute.
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    -- The top entry of row `r`.
    have hrow1 : 1 ≤ rowW q r := by unfold rowW; omega
    have htop := hlam r (rowW q r) hr.1 hr.2 hrow1 le_rfl
    -- The inner width sum.
    have hsumlam : (∑ w ∈ Finset.Icc 1 (q - r), lam r w) =
        a * (∑ w ∈ Finset.Icc 1 (q - r), b r w) +
          c * (∑ w ∈ Finset.Icc 1 (q - r), d r w) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_Icc] at hw
      apply hlam r w hr.1 hr.2 hw.1
      have hle : q - r ≤ rowW q r := by unfold rowW; omega
      omega
    -- Substitute and expand.
    rw [htop, hsumlam]
    ring
  unfold Fval
  -- Rewrite only the left-hand side; the right-hand side keeps its factored form.
  conv_lhs => rw [hconst, hsum_eq]
  ring

/-- The threshold table `1_{λ ≥ v}` (with `v > 0`). -/
def thresh (lam : ℕ → ℕ → ℚ) (v : ℚ) : ℕ → ℕ → ℚ :=
  fun r w => if v ≤ lam r w then 1 else 0

/-- Every positive threshold of a real staircase table is Boolean. -/
lemma thresh_isBoolStair {q : ℕ} {lam : ℕ → ℕ → ℚ} (hlam : IsStairTable q lam)
    {v : ℚ} (hv : 0 < v) :
    IsBoolStair q (thresh lam v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The dummy entry stays zero because `v > 0`.
    intro r
    unfold thresh
    rw [hlam.zero r]
    have hnot : ¬ v ≤ (0 : ℚ) := not_le.mpr hv
    simp [hnot]
  · -- Every value is `0` or `1`.
    intro r w hr2 hrq hw1 hwW
    unfold thresh
    by_cases h : v ≤ lam r w <;> simp [h]
  · -- Monotonicity in the width variable.
    intro r w hr2 hrq hw1 hw2
    unfold thresh
    by_cases h : v ≤ lam r w
    · -- If the earlier entry is above `v`, so is the later one.
      have h' : v ≤ lam r (w + 1) :=
        le_trans h (hlam.wmono r w hr2 hrq hw1 hw2)
      simp [h, h']
    · -- Otherwise the left indicator is `0`.
      split_ifs <;> norm_num
  · -- Inter-row monotonicity.
    intro r w hr3 hrq hw1 hwW
    unfold thresh
    by_cases h : v ≤ lam r w
    · -- If row `r` is above `v`, row `r-1` is as well.
      have h' : v ≤ lam (r - 1) w :=
        le_trans h (hlam.rmono r w hr3 hrq hw1 hwW)
      simp [h, h']
    · -- Otherwise the left indicator is `0`.
      split_ifs <;> norm_num

/-- The peeled transform `x ↦ (x-v)/(1-v) (x>0), 0 (x≤0)` is monotone on
nonnegative inputs whose positive values are at least `v`. -/
lemma phi_mono {v x y : ℚ} (_hv : 0 < v) (hv1 : v < 1)
    (_hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hyv : 0 < y → v ≤ y) :
    (if 0 < x then (x - v) / (1 - v) else 0) ≤
      (if 0 < y then (y - v) / (1 - v) else 0) := by
  -- The denominator is positive.
  have hden : 0 < 1 - v := by linarith
  by_cases hx : 0 < x <;> by_cases hy : 0 < y
  · -- Both entries are positive: divide the inequality `x ≤ y`.
    simp only [hx, hy, ite_true]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
  · -- `x > 0` forces `y ≥ x > 0`.
    exfalso
    exact hy (lt_of_lt_of_le hx hxy)
  · -- The left transform is zero; the right one is nonnegative.
    simp only [hx, hy, ite_false, ite_true]
    exact div_nonneg (by linarith [hyv hy]) (le_of_lt hden)
  · -- Both entries are nonpositive; both transforms vanish.
    simp only [hx, hy, ite_false]
    norm_num

/-- The constant term `n(n-1)(q-1)` is at least `B_q(n)` (the `k = 1` term). -/
lemma Bq_le_const (q n : ℕ) (hq : 4 ≤ q) (_hn : 2 ≤ n) :
    (Bq q n : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
  -- Evaluate the minimum at `k = 1`.
  have hZ := Bq_le_bTerm (q := q) (n := n) (k := 1) (by omega) le_rfl (by omega)
  have hQ : (Bq q n : ℚ) ≤ (bTerm q n 1 : ℚ) := by exact_mod_cast hZ
  -- Identify the `k = 1` summand with `n(n-1)(q-1)`.
  have hb : (bTerm q n 1 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
    unfold bTerm
    push_cast
    rw [Nat.choose_one_right]
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    ring
  rwa [hb] at hQ

/-- The value of `F` at the zero table. -/
lemma Fval_zero (q n : ℕ) :
    Fval q n (fun _ _ => (0 : ℚ)) =
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
  -- Every coefficient in the staircase sum vanishes.
  unfold Fval
  have hsum : (∑ r ∈ Finset.Icc 2 q,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * (0 : ℚ) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), (0 : ℚ))) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp
  rw [hsum, add_zero]

/-- **Peeling induction**: if the positive staircase values of `lam` lie in a
finite set `T ⊂ (0,1]`, then `F(lam) ≥ B_q(n)`.  The proof peels off the
minimum positive value `v` of `T`, writing `lam = v b + (1-v) lam'` where `b`
is a Boolean threshold table and `lam'` has fewer positive values. -/
private lemma Fval_ge_Bq_aux (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    ∀ K : ℕ, ∀ (T : Finset ℚ) (lam : ℕ → ℕ → ℚ),
      T.card = K → IsStairTable q lam →
      (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        0 < lam r w → lam r w ∈ T) →
      (∀ v ∈ T, 0 < v ∧ v ≤ 1) →
      (Bq q n : ℚ) ≤ Fval q n lam := by
  intro K
  -- Strong induction on the cardinality of the value set `T`.
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro T lam hTcard hlam hmem hTpos
    classical
    -- Case 1: no positive entry, so `lam` is the zero table.
    by_cases hTempty : T = ∅
    · have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          lam r w = 0 := by
        intro r w hr2 hrq hw1 hwW
        have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
        by_contra hne
        -- A positive entry would belong to the empty set `T`.
        have hpos : 0 < lam r w := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        rw [hTempty] at hmemT
        exact (Finset.notMem_empty (lam r w)) hmemT
      -- Hence `F(lam)` equals the constant term.
      have hFzero : Fval q n lam =
          (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
        unfold Fval
        have hsumzero : (∑ r ∈ Finset.Icc 2 q,
            EnvelopeBoolean.B n r *
              (-(q : ℚ) * lam r (rowW q r) +
                (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), lam r w)) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          rw [Finset.mem_Icc] at hr
          have hrow1 : 1 ≤ rowW q r := by unfold rowW; omega
          have htop := hzero r (rowW q r) hr.1 hr.2 hrow1 le_rfl
          have hinner : (∑ w ∈ Finset.Icc 1 (q - r), lam r w) = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            rw [Finset.mem_Icc] at hw
            apply hzero r w hr.1 hr.2 hw.1
            have hle : q - r ≤ rowW q r := by unfold rowW; omega
            omega
          rw [htop, hinner]
          ring
        rw [hsumzero, add_zero]
      rw [hFzero]
      exact Bq_le_const q n hq hn
    · -- Case 2: `T` is nonempty; peel off its minimum `v`.
      have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hTempty
      let v := T.min' hTne
      have hv_mem : v ∈ T := Finset.min'_mem T hTne
      have hv_pos : 0 < v := (hTpos v hv_mem).1
      have hv_le1 : v ≤ 1 := (hTpos v hv_mem).2
      have hv_min : ∀ t ∈ T, v ≤ t := fun t ht => Finset.min'_le T t ht
      -- The threshold table at `v` is Boolean.
      let b := thresh lam v
      have hb : IsBoolStair q b := thresh_isBoolStair hlam hv_pos
      have hbbound : (Bq q n : ℚ) ≤ Fval q n b :=
        Fval_ge_Bq_of_bool q n hq hn b hb
      -- Subcase 2a: `v = 1`, so `lam` itself is Boolean on the staircase.
      by_cases hv1 : v = 1
      · have hlam_b : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            lam r w = b r w := by
          intro r w hr2 hrq hw1 hwW
          dsimp [b, thresh]
          have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
          have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
          by_cases hpos : 0 < lam r w
          · -- A positive entry belongs to `T`, so `v ≤ lam`, hence `lam = 1`.
            have hmemT := hmem r w hr2 hrq hw1 hwW hpos
            have hvle := hv_min (lam r w) hmemT
            have hlam1 : lam r w = 1 := by
              have hge : (1 : ℚ) ≤ lam r w := by rwa [hv1] at hvle
              exact le_antisymm hle1 hge
            rw [hlam1]
            simp only [hv1, le_refl, ite_true]
          · -- A nonpositive entry is `0`, and `v = 1 > 0` is not below it.
            have hlam0 : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
            rw [hlam0]
            have hnot : ¬ v ≤ (0 : ℚ) := not_le.mpr hv_pos
            simp only [hnot, ite_false]
        have hFeq : Fval q n lam = Fval q n b := Fval_congr hlam_b
        rw [hFeq]
        exact hbbound
      · -- Subcase 2b: `v < 1`; peel below the threshold.
        have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
        let den := 1 - v
        have hden_pos : 0 < den := by dsimp [den]; linarith
        let phi : ℚ → ℚ := fun t => (t - v) / den
        let T' : Finset ℚ := (T.erase v).image phi
        let lam' : ℕ → ℕ → ℚ :=
          fun r w => if 0 < lam r w then (lam r w - v) / den else 0
        -- Every element of `T'` lies in `(0,1]`.
        have hT'pos : ∀ u ∈ T', 0 < u ∧ u ≤ 1 := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          rw [Finset.mem_erase] at ht
          obtain ⟨hnev, htT⟩ := ht
          have htpos := (hTpos t htT).1
          have htle := (hTpos t htT).2
          have hvlt : v < t := lt_of_le_of_ne (hv_min t htT) (Ne.symm hnev)
          dsimp [phi]
          constructor
          · -- Numerator and denominator are positive.
            exact div_pos (by linarith) hden_pos
          · -- The ratio is at most one because `t ≤ 1`.
            rw [div_le_one hden_pos]
            linarith
        -- Positive staircase values of `lam'` lie in `T'`.
        have hmem' : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            0 < lam' r w → lam' r w ∈ T' := by
          intro r w hr2 hrq hw1 hwW hpos'
          -- `lam' > 0` forces `lam > 0`.
          have hpos : 0 < lam r w := by
            by_contra hnot
            have hz : lam r w = 0 := le_antisymm (le_of_not_gt hnot)
              (hlam.nonneg r w hr2 hrq hw1 hwW)
            simp [lam', hz] at hpos'
          have hmemT := hmem r w hr2 hrq hw1 hwW hpos
          -- The value cannot equal the peeled minimum `v`.
          have hne : lam r w ≠ v := by
            intro heq
            have hval : lam' r w = 0 := by
              dsimp [lam']
              simp only [hpos, ite_true]
              rw [heq]
              simp
            rw [hval] at hpos'
            exact lt_irrefl 0 hpos'
          have hmemE : lam r w ∈ T.erase v := Finset.mem_erase.mpr ⟨hne, hmemT⟩
          refine Finset.mem_image.mpr ⟨lam r w, hmemE, ?_⟩
          dsimp [phi, lam']
          simp only [hpos, ite_true]
        -- `lam'` is again a real staircase table.
        have hlam' : IsStairTable q lam' := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · -- Dummy entry at `w = 0`.
            intro r
            dsimp [lam']
            rw [hlam.zero r]
            norm_num
          · -- Nonnegativity.
            intro r w hr2 hrq hw1 hwW
            have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · -- A positive value is at least `v`.
              have hmemT := hmem r w hr2 hrq hw1 hwW hpos
              have hvle := hv_min (lam r w) hmemT
              have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hval]
              exact div_nonneg (by linarith) (le_of_lt hden_pos)
            · -- A nonpositive value is zero.
              have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · -- Upper bound `lam' ≤ 1`.
            intro r w hr2 hrq hw1 hwW
            have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hval, div_le_one hden_pos]
              linarith
            · have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
              have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · -- Monotonicity in the width variable.
            intro r w hr2 hrq hw1 hw2
            have hmono := hlam.wmono r w hr2 hrq hw1 hw2
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 (by omega)
            have hnonneg_w1 := hlam.nonneg r (w + 1) hr2 hrq (by omega) hw2
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 (by omega) hpos)
            have hyv : 0 < lam r (w + 1) → v ≤ lam r (w + 1) := by
              intro hpos
              exact hv_min (lam r (w + 1)) (hmem r (w + 1) hr2 hrq (by omega) hw2 hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
          · -- Inter-row monotonicity.
            intro r w hr3 hrq hw1 hwW
            have hr2 : 2 ≤ r := by omega
            have hmono := hlam.rmono r w hr3 hrq hw1 hwW
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 hwW
            have hnonneg_prev := hlam.nonneg (r - 1) w (by omega) (by omega) hw1
              (by unfold rowW at hwW ⊢; omega)
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 hwW hpos)
            have hyv : 0 < lam (r - 1) w → v ≤ lam (r - 1) w := by
              intro hpos
              exact hv_min (lam (r - 1) w)
                (hmem (r - 1) w (by omega) (by omega) hw1 (by unfold rowW at hwW ⊢; omega) hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
        -- `T'` has strictly smaller cardinality.
        have hT'card_lt : T'.card < K := by
          have hle : T'.card ≤ (T.erase v).card := Finset.card_image_le
          have herase : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hv_mem
          have hTposcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        -- Apply the induction hypothesis to `lam'`.
        have hlam'_bound : (Bq q n : ℚ) ≤ Fval q n lam' :=
          ih T'.card hT'card_lt T' lam' rfl hlam' hmem' hT'pos
        -- The convex decomposition `lam = v b + (1-v) lam'`.
        have hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            lam r w = v * b r w + (1 - v) * lam' r w := by
          intro r w hr2 hrq hw1 hwW
          have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
          by_cases hpos : 0 < lam r w
          · -- Positive entry: `b = 1` and `lam' = (lam-v)/(1-v)`.
            have hmemT := hmem r w hr2 hrq hw1 hwW hpos
            have hvle := hv_min (lam r w) hmemT
            dsimp [b, thresh, lam']
            have hb1 : (if v ≤ lam r w then (1 : ℚ) else 0) = 1 := by
              simp only [hvle, ite_true]
            have hl1 : (if 0 < lam r w then (lam r w - v) / den else 0) =
                (lam r w - v) / den := by simp only [hpos, ite_true]
            rw [hb1, hl1]
            have hden_ne : (1 : ℚ) - v ≠ 0 := by linarith
            field_simp [hden_ne]
            ring
          · -- Zero entry: both `b` and `lam'` vanish.
            have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
            dsimp [b, thresh, lam']
            have hnot : ¬ v ≤ lam r w := by rw [hz]; exact not_le.mpr hv_pos
            have hnotpos : ¬ 0 < lam r w := hpos
            simp only [hnot, hnotpos, ite_false]
            rw [hz]
            ring
        -- Affine linearity.
        have haffine : Fval q n lam = v * Fval q n b + (1 - v) * Fval q n lam' :=
          Fval_affine v (1 - v) (by ring) b lam' lam hrel
        rw [haffine]
        -- Convex combination of two lower bounds is the same lower bound.
        have hv0 : 0 ≤ v := le_of_lt hv_pos
        have h1v0 : 0 ≤ 1 - v := by linarith
        have h1 := mul_le_mul_of_nonneg_left hbbound hv0
        have h2 := mul_le_mul_of_nonneg_left hlam'_bound h1v0
        have hcomb := add_le_add h1 h2
        have hleft : v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) = (Bq q n : ℚ) := by
          ring
        rwa [hleft] at hcomb

/-- **Real table bound**: for `q ≥ 4`, `n ≥ 2`, and every real staircase table
`λ` (entries in `[0,1]`, monotone in `w` and vertically), `F(λ) ≥ B_q(n)`. -/
theorem Fval_ge_Bq (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam) :
    (Bq q n : ℚ) ≤ Fval q n lam := by
  classical
  -- The finite set of positive values attained on the staircase.
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 q ×ˢ Finset.Icc 1 q).filter
      (fun p => p.2 ≤ rowW q p.1 ∧ 0 < lam p.1 p.2)
  let T : Finset ℚ := S.image (fun p => lam p.1 p.2)
  -- Every positive staircase value belongs to `T`.
  have hmem : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      0 < lam r w → lam r w ∈ T := by
    intro r w hr2 hrq hw1 hwW hpos
    apply Finset.mem_image.mpr
    refine ⟨(r, w), ?_, rfl⟩
    rw [Finset.mem_filter]
    constructor
    · -- The pair lies in the bounding product.
      rw [Finset.mem_product]
      constructor
      · exact Finset.mem_Icc.mpr ⟨hr2, hrq⟩
      · exact Finset.mem_Icc.mpr ⟨hw1, by
          have hrowq : rowW q r ≤ q := by unfold rowW; omega
          exact le_trans hwW hrowq⟩
    · -- It satisfies the width bound and is positive.
      exact ⟨hwW, hpos⟩
  -- Every value in `T` lies in `(0,1]`.
  have hTpos : ∀ u ∈ T, 0 < u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpair, hwle, hpos⟩ := hp
    rw [Finset.mem_product] at hpair
    obtain ⟨hrI, hwI⟩ := hpair
    rw [Finset.mem_Icc] at hrI hwI
    refine ⟨hpos, ?_⟩
    exact hlam.le_one p.1 p.2 hrI.1 hrI.2 hwI.1 hwle
  -- Apply the peeling induction.
  exact Fval_ge_Bq_aux q n hq hn T.card T lam rfl hlam hmem hTpos

/-! ## Concentrated profiles and the band identity `lem:concentrated` -/

/-- A numerical semigroup has a concentrated profile when all left primitive
elements lie in the first level: `P ∩ L = {m} ∪ X_1`. -/
def IsConcentrated (S : NS) : Prop :=
  S.Pleft = Section5.firstLevelPrims S

/-- Under a concentrated profile, `p_j = 0` for every `2 ≤ j < q`. -/
lemma p_eq_zero_of_concentrated {S : NS} (hconc : IsConcentrated S)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < S.q) : S.p j = 0 := by
  classical
  -- Show the level-`j` primitive set is empty.
  unfold NS.p
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
  -- A primitive in level `j < q` lies below the conductor, hence in `Pleft`.
  have hxltc : x < S.conductor :=
    GeneralProfileBands.Plevel_lt_conductor_gen (by omega : 1 ≤ j) hjlt hx
  have hxP : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hxprimMem, hxltc⟩
  -- Concentration puts `x` in `{m} ∪ X_1`.
  rw [hconc] at hxP
  unfold Section5.firstLevelPrims at hxP
  rcases Finset.mem_insert.mp hxP with hxm | hxX
  · -- `x = m` lies in level 1, contradicting `j ≥ 2`.
    subst hxm
    have hm1 : S.inLevel 1 S.mult := by
      unfold NS.inLevel
      have h1 := S.rho_lt_mult
      have h2 := S.mult_pos
      omega
    exact absurd (Section5.inLevel_unique hm1 hlev) (by omega)
  · -- `x ∈ X_1` lies in level 1, contradicting `j ≥ 2`.
    have hlev1 := ((S.mem_Xlevel).1 hxX).2
    exact absurd (Section5.inLevel_unique hlev1 hlev) (by omega)

/-- The definition `Pleft = {m} ∪ X_1` is equivalent to the paper's profile
condition `p_j = 0` for every `2 ≤ j < q`. -/
lemma isConcentrated_iff_profile (S : NS) (hq : 2 ≤ S.q) :
    IsConcentrated S ↔ ∀ j, 2 ≤ j → j < S.q → S.p j = 0 := by
  constructor
  · -- Concentration forces every `p_j` with `2 ≤ j < q` to vanish.
    intro hconc j hj2 hjlt
    exact p_eq_zero_of_concentrated hconc hj2 hjlt
  · -- If all those `p_j` vanish, only level 1 carries left primitives.
    intro hprof
    unfold IsConcentrated
    rw [GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S hq]
    -- Split the index range `[1,q-1]` into `{1}` and `[2,q-1]`.
    have hI : Finset.Icc 1 (S.q - 1) = insert 1 (Finset.Icc 2 (S.q - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.biUnion_insert]
    -- The union over `j ∈ [2,q-1]` is empty.
    have hempty : (Finset.Icc 2 (S.q - 1)).biUnion S.Plevel = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      rw [Finset.mem_Icc] at hj
      have hp0 := hprof j hj.1 (by omega)
      unfold NS.p at hp0
      have hcard0 : (S.Plevel j).card = 0 := hp0
      rw [Finset.card_eq_zero] at hcard0
      rw [hcard0] at hxj
      simp at hxj
    rw [hempty, Finset.union_empty]
    -- Level-one primitives are exactly `{m} ∪ X_1`.
    exact Depth5Gen.Plevel_one_eq (S := S) hq

/-- Under a concentrated profile, the weighted profile sum `L_p` vanishes. -/
lemma Lp_eq_zero_of_concentrated {S : NS} (hconc : IsConcentrated S) :
    Lp S = 0 := by
  -- Every summand vanishes: the `j = 1` factor is zero, and `p_j = 0` for `j ≥ 2`.
  unfold Lp
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Icc] at hj
  by_cases hj1 : j = 1
  · subst j
    simp
  · have hj2 : 2 ≤ j := by omega
    rw [p_eq_zero_of_concentrated hconc hj2 (by omega)]
    simp

/-- Under a concentrated profile and for `2 ≤ j ≤ q`, `α_j` is the sum of its
exact-length strata `β_{j,r}` for `r ≥ 2`. -/
lemma alpha_eq_sum_gbeta_of_concentrated {S : NS} (hconc : IsConcentrated S)
    {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = ∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r := by
  -- Start from the general stratum partition.
  rw [GeneralProfileBands.alpha_eq_sum_gbeta_gen S (by omega) hjq]
  -- Split off the `r = 1` stratum, which vanishes for a concentrated profile.
  have hsplit : Finset.Icc 1 j = ({1} : Finset ℕ) ∪ Finset.Icc 2 j := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 j) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_singleton] at hr
    rw [Finset.mem_Icc] at hr'
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  -- The `r = 1` stratum count is zero.
  have hzero : gbeta S S.Pleft j 1 = 0 := by
    by_cases hjlt : j < S.q
    · rw [GeneralProfileBands.gbeta_one_eq_of_lt hj2 hjlt]
      exact p_eq_zero_of_concentrated hconc hj2 hjlt
    · have hjeq : j = S.q := by omega
      subst j
      exact GeneralProfileBands.gbeta_q_one
  rw [hzero, zero_add]

/-- **Part of `lem:concentrated`**: for a concentrated semigroup,
`d_q = n + ∑_{r=2}^q T_r`. -/
theorem dq_eq_of_concentrated (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S) :
    S.dq = S.Pleft.card + ∑ r ∈ Finset.Icc 2 S.q, gT S r := by
  -- Start from `d_q = ∑_{i=0}^q α_i`.
  rw [N2Assembly.dq_eq_sum_alpha S (by omega)]
  -- Split `range (q+1)` into `{0,1}` and `[2,q]`.
  have hsplit : Finset.range (S.q + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 S.q := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 S.q) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_Icc] at hr'
    rcases hr with rfl | rfl <;> omega
  rw [hsplit, Finset.sum_union hdisj]
  -- The `i = 0, 1` terms give `1 + (n-1) = n`.
  have h01 : (∑ i ∈ ({0, 1} : Finset ℕ), S.alpha i) = S.Pleft.card := by
    rw [show ({0, 1} : Finset ℕ) = insert 0 {1} by rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [N2Assembly.alpha_zero_NS S (by omega),
      N2Assembly.alpha_one_eq S hconc (by omega)]
    -- `n = |Pleft|` is positive because `m ∈ Pleft`.
    have hnpos : 1 ≤ S.Pleft.card :=
      Finset.card_pos.mpr ⟨S.mult, GeneralProfileBands.mult_mem_Pleft_gen (by omega)⟩
    omega
  rw [h01]
  congr 1
  -- Rewrite each `α_j` by its exact strata, then swap the triangular sum.
  have halpha : (∑ j ∈ Finset.Icc 2 S.q, S.alpha j) =
      ∑ j ∈ Finset.Icc 2 S.q, ∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact alpha_eq_sum_gbeta_of_concentrated hconc hj.1 hj.2
  rw [halpha, GeneralProfileBands.sum_triangular_gen
    (fun j r => gbeta S S.Pleft j r) S.q]
  -- The triangle is the definition of `gT`.
  rfl

/-- **Part of `lem:concentrated`**: for a concentrated semigroup,
`|L| = q + (n-1)(q-1) + ∑_{r=2}^q ∑_{w=1}^{q-r} h_r^(w)`. -/
theorem L_card_eq_of_concentrated (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S) :
    S.L.card = S.q + (S.Pleft.card - 1) * (S.q - 1) +
      ∑ r ∈ Finset.Icc 2 S.q,
        ∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r := by
  -- Start from `|L| = ∑_{i=0}^{q-1} (q-i) α_i`.
  rw [N2Assembly.L_card_eq_sum_alpha S (by omega)]
  -- Split `range q` into `{0,1}` and `[2,q-1]`.
  have hsplit : Finset.range S.q =
      ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (S.q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_Icc] at hr'
    rcases hr with rfl | rfl <;> omega
  rw [hsplit, Finset.sum_union hdisj]
  -- The two bottom terms contribute `q + (n-1)(q-1)`.
  have h01 : (∑ i ∈ ({0, 1} : Finset ℕ), (S.q - i) * S.alpha i) =
      S.q + (S.Pleft.card - 1) * (S.q - 1) := by
    rw [show ({0, 1} : Finset ℕ) = insert 0 {1} by rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [N2Assembly.alpha_zero_NS S (by omega),
      N2Assembly.alpha_one_eq S hconc (by omega)]
    -- Evaluate the two natural-number products.
    simp only [Nat.sub_zero, mul_one]
    ring
  rw [h01]
  congr 1
  -- Rewrite the remaining sum using the exact strata and swap the triangle.
  have hrest :
      (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.alpha j) =
      ∑ j ∈ Finset.Icc 2 (S.q - 1),
        ∑ r ∈ Finset.Icc 2 j, (S.q - j) * gbeta S S.Pleft j r := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [alpha_eq_sum_gbeta_of_concentrated hconc hj.1 (by omega)]
    rw [Finset.mul_sum]
  -- The sum of band counts over widths is the weighted stratum sum.
  have hband_width (r : ℕ) (hr : r ∈ Finset.Icc 2 (S.q - 1)) :
      (∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * gbeta S S.Pleft j r) =
      ∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r := by
    rw [Finset.mem_Icc] at hr
    exact (GeneralProfileBands.sum_gBand_eq_widths S (by omega : 1 ≤ r)
      (by omega : r ≤ S.q)).symm
  -- Extend the outer sum from `[2,q-1]` to `[2,q]`; the top index contributes zero.
  have hI : Finset.Icc 2 S.q =
      Finset.Icc 2 (S.q - 1) ∪ ({S.q} : Finset ℕ) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisjI : Disjoint (Finset.Icc 2 (S.q - 1)) ({S.q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    rw [Finset.mem_Icc] at hr
    simp only [Finset.mem_singleton] at hr'
    omega
  have hq0 : (∑ w ∈ Finset.Icc 1 (S.q - S.q), gBand S w S.q) = 0 := by
    have hz : S.q - S.q = 0 := by omega
    rw [hz]
    -- `Icc 1 0` is empty.
    simp
  -- Assemble the identity.
  calc
    (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.alpha j)
        = ∑ j ∈ Finset.Icc 2 (S.q - 1),
            ∑ r ∈ Finset.Icc 2 j, (S.q - j) * gbeta S S.Pleft j r := hrest
    _ = ∑ r ∈ Finset.Icc 2 (S.q - 1),
          ∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * gbeta S S.Pleft j r := by
          rw [GeneralProfileBands.sum_triangular_gen
            (fun j r => (S.q - j) * gbeta S S.Pleft j r) (S.q - 1)]
    _ = ∑ r ∈ Finset.Icc 2 (S.q - 1),
          ∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r := by
          apply Finset.sum_congr rfl
          exact hband_width
    _ = ∑ r ∈ Finset.Icc 2 S.q,
          ∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r := by
          -- Split the right-hand index range and discard the top zero term.
          rw [hI, Finset.sum_union hdisjI, Finset.sum_singleton, hq0, add_zero]

/-- **`eq:F` of `lem:concentrated`**: for a concentrated semigroup,
`W_0 - rho = n(n-1)(q-1) + ∑_{r=2}^q (-q T_r + n ∑_{w=1}^{q-r} h_r^(w))`. -/
theorem W0_sub_rho_eqF_of_concentrated (S : NS) (hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) :
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℤ) * (gT S r : ℤ) +
            (S.Pleft.card : ℤ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) := by
  -- Start from the general expansion in `b_j`; `L_p = 0` for concentrated profiles.
  rw [GeneralProfileBands.expansion_beta S hq, Lp_eq_zero_of_concentrated hconc]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  congr 1
  -- Rewrite `b_j` as the exact-length sum, then swap the triangle.
  have hstep1 :
      (∑ j ∈ Finset.Icc 2 S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (bLevel S j : ℤ))) =
      ∑ j ∈ Finset.Icc 2 S.q,
        ∑ r ∈ Finset.Icc 2 j,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (gbeta S S.Pleft j r : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    -- Unfold `bLevel` and factor the coefficient into the sum.
    unfold bLevel
    push_cast
    rw [Finset.mul_sum]
  rw [hstep1, GeneralProfileBands.sum_triangular_gen
    (fun j r => (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
      (gbeta S S.Pleft j r : ℤ))) S.q]
  -- Evaluate the inner sum for each fixed `r`.
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  -- Split the coefficient `n(q-j)-q` into an `n`-part and a `-q`-part.
  have hsplit_r :
      (∑ j ∈ Finset.Icc r S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (gbeta S S.Pleft j r : ℤ))) =
      (S.Pleft.card : ℤ) *
          (∑ j ∈ Finset.Icc r S.q,
            ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) -
        (S.q : ℤ) * (∑ j ∈ Finset.Icc r S.q, (gbeta S S.Pleft j r : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsplit_r]
  -- Identify the unweighted sum with `T_r`.
  have hT : (∑ j ∈ Finset.Icc r S.q, (gbeta S S.Pleft j r : ℤ)) = (gT S r : ℤ) := by
    unfold gT
    push_cast
    rfl
  -- Identify the weighted sum with the band-width sum.
  have hG :
      (∑ j ∈ Finset.Icc r S.q,
        ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) =
      ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ) := by
    -- The weighted sum up to `q-1` is the band-width sum (cast to `ℤ`).
    have hw := GeneralProfileBands.sum_gBand_eq_widths S (by omega : 1 ≤ r) hr.2
    have hwZ : (∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) =
        ∑ j ∈ Finset.Icc r (S.q - 1),
          ((S.q - j : ℕ) : ℤ) * (gbeta S S.Pleft j r : ℤ) := by
      have hcast := congrArg (fun x : ℕ => (x : ℤ)) hw
      push_cast at hcast
      exact hcast
    -- Drop the `j = q` term, which vanishes.
    have hI : Finset.Icc r S.q =
        Finset.Icc r (S.q - 1) ∪ ({S.q} : Finset ℕ) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisjI : Disjoint (Finset.Icc r (S.q - 1)) ({S.q} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_Icc] at hj
      simp only [Finset.mem_singleton] at hj'
      omega
    have hqterm : ((S.q : ℤ) - (S.q : ℤ)) *
        (gbeta S S.Pleft S.q r : ℤ) = 0 := by ring
    have hdrop :
        (∑ j ∈ Finset.Icc r S.q,
          ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) =
        ∑ j ∈ Finset.Icc r (S.q - 1),
          ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ) := by
      rw [hI, Finset.sum_union hdisjI, Finset.sum_singleton, hqterm, add_zero]
    -- Rewrite `(q:ℤ)-(j:ℤ)` as the cast of the natural difference `q-j`.
    have hcastj :
        (∑ j ∈ Finset.Icc r (S.q - 1),
          ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) =
        ∑ j ∈ Finset.Icc r (S.q - 1),
          ((S.q - j : ℕ) : ℤ) * (gbeta S S.Pleft j r : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega : j ≤ S.q)]
    calc
      (∑ j ∈ Finset.Icc r S.q,
        ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ))
          = ∑ j ∈ Finset.Icc r (S.q - 1),
              ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ) := hdrop
      _ = ∑ j ∈ Finset.Icc r (S.q - 1),
              ((S.q - j : ℕ) : ℤ) * (gbeta S S.Pleft j r : ℤ) := hcastj
      _ = ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ) := hwZ.symm
  rw [hT, hG]
  ring

/-- **Lemma `lem:concentrated`** (concentrated band identity): for a
concentrated `S` of depth `q ≥ 4` with `n = |P ∩ L|`,
`d_q = n + ∑_{r=2}^q T_r`,
`|L| = q + (n-1)(q-1) + ∑_{r=2}^q ∑_{w=1}^{q-r} h_r^(w)`, and
`W_0 - rho = n(n-1)(q-1) + ∑_{r=2}^q (-q T_r + n ∑_{w=1}^{q-r} h_r^(w))`. -/
theorem lem_concentrated (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S) :
    S.dq = S.Pleft.card + ∑ r ∈ Finset.Icc 2 S.q, gT S r ∧
    S.L.card = S.q + (S.Pleft.card - 1) * (S.q - 1) +
      ∑ r ∈ Finset.Icc 2 S.q,
        ∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r ∧
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℤ) * (gT S r : ℤ) +
            (S.Pleft.card : ℤ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) := by
  -- Combine the three proved identities.
  exact ⟨dq_eq_of_concentrated S hq hconc,
    L_card_eq_of_concentrated S hq hconc,
    W0_sub_rho_eqF_of_concentrated S hq hconc⟩

/-- **Lemma `lem:gap`**: for every `S` of depth `q ≥ 4` with `n = |P ∩ L|`,
`G_q(S) = W_0(S) - Φ_q(n) = K_q(n) + rho - n L_p + ∑_{j=2}^q (n(q-j)-q) b_j`. -/
theorem lem_gap (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - FinalConditional.Phi S.q S.Pleft.card =
      Kq S.q S.Pleft.card + (S.rho : ℤ) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) +
        ∑ j ∈ Finset.Icc 2 S.q,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (bLevel S j : ℤ)) := by
  -- Identify the `D, J` expression with the level-`b_j` sum.
  have hsum :
      (∑ j ∈ Finset.Icc 2 S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (bLevel S j : ℤ))) =
      ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) * (Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (Jtotal S : ℤ) := by
    -- Expand `Dtotal` and `Jtotal`, then compare summands.
    unfold Dtotal Jtotal
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  -- Start from the already proved general gap expansion.
  rw [GeneralProfileBands.gap_expansion S hq, Kq, hsum]
  ring

/-- Rational form of `eq:F`: for `n ≥ 2`, `W_0 - rho = F(λ)` where
`λ_{r,w} = gLam S r w`. -/
lemma W0_cast_eq_Fval_of_concentrated (S : NS) (hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) (hn : 2 ≤ S.Pleft.card) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) = Fval S.q S.Pleft.card (gLam S) := by
  -- First express `F` in terms of `gT` and `gBand`.
  have hFval_eq : Fval S.q S.Pleft.card (gLam S) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * ((S.q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℚ) * (gT S r : ℚ) +
            (S.Pleft.card : ℚ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℚ)) := by
    -- Unfold `F` and replace each `B_r λ_{r,w}` by `h_r^(w)`.
    unfold Fval
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    -- `EnvelopeBoolean.B n r` is the rational cast of `gB n r`.
    have hBcast : EnvelopeBoolean.B S.Pleft.card r = (gB S.Pleft.card r : ℚ) :=
      (GeneralProfileBands.gB_cast_eq_B S.Pleft.card r).symm
    rw [hBcast]
    -- The top staircase entry is a valid width `≥ 1`.
    have hrow1 : 1 ≤ rowW S.q r := by unfold rowW; omega
    have hwave : rowW S.q r = S.q - r + 1 := by unfold rowW; omega
    -- `B_r λ_{r,W_r} = T_r`.
    have htopmul : (gB S.Pleft.card r : ℚ) * gLam S r (rowW S.q r) =
        (gT S r : ℚ) := by
      rw [GeneralProfileBands.gB_mul_gLam (S := S) hn hrow1, hwave,
        GeneralProfileBands.gBand_max_width S hr.2 (by omega)]
    -- `B_r ∑_w λ_{r,w} = ∑_w h_r^(w)`.
    have hsummul : (gB S.Pleft.card r : ℚ) *
          (∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w) =
        ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_Icc] at hw
      exact GeneralProfileBands.gB_mul_gLam (S := S) hn hw.1
    calc
      (gB S.Pleft.card r : ℚ) *
          (-(S.q : ℚ) * gLam S r (rowW S.q r) +
            (S.Pleft.card : ℚ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w)
          = -(S.q : ℚ) * ((gB S.Pleft.card r : ℚ) * gLam S r (rowW S.q r)) +
              (S.Pleft.card : ℚ) *
                ((gB S.Pleft.card r : ℚ) *
                  ∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w) := by ring
      _ = -(S.q : ℚ) * (gT S r : ℚ) +
            (S.Pleft.card : ℚ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℚ) := by
            rw [htopmul, hsummul]
  rw [hFval_eq]
  -- Cast `eq:F` from ℤ to ℚ; the cast is definitional after `rw`.
  have hF := W0_sub_rho_eqF_of_concentrated S hq hconc
  rw [hF]
  push_cast
  rfl

/-- **Theorem `thm:corrected`** (corrected concentrated bound): for every
concentrated numerical semigroup `S` of depth `q ≥ 4` with `n = |P ∩ L| ≥ 1`,
`W_0(S) - rho(S) ≥ B_q(n) ≥ C_q(n) = n^2 - C(n+q-1,q-1)`. -/
theorem thm_corrected (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 1 ≤ S.Pleft.card) :
    S.W0 - (S.rho : ℤ) ≥ Bq S.q S.Pleft.card ∧
      Bq S.q S.Pleft.card ≥ Cq S.q S.Pleft.card := by
  constructor
  · -- First inequality `W_0 - rho ≥ B_q(n)`.
    by_cases hn1 : S.Pleft.card = 1
    · -- Case `n = 1`: `eq:F` and `B_1 = 0` reduce the claim to `0 ≥ 0`.
      have hband0 : ∀ r w, 1 ≤ r → r ≤ S.q → 1 ≤ w → gBand S w r = 0 := by
        intro r w hr1 hrq hw1
        -- The degree cap gives `h_r^(w) ≤ C(r-1,r) = 0`.
        have hle := GeneralProfileBands.gBand_le_choose S (by omega : 2 ≤ S.q) hr1 hw1
        rw [hn1] at hle
        have hchoose : (1 + r - 2).choose r = 0 := by
          rw [show 1 + r - 2 = r - 1 by omega]
          exact Nat.choose_eq_zero_of_lt (by omega : r - 1 < r)
        rw [hchoose] at hle
        exact Nat.eq_zero_of_le_zero hle
      -- Evaluate `eq:F` with `n = 1`.
      have hF := W0_sub_rho_eqF_of_concentrated S hq hconc
      rw [hn1] at hF
      have hsumzero : (∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℤ) * (gT S r : ℤ) +
            ((1 : ℕ) : ℤ) * ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ))) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_Icc] at hr
        -- The total `T_r` vanishes because the maximal-width band is zero.
        have hgt : gT S r = 0 := by
          have h := GeneralProfileBands.gBand_max_width (S := S) (r := r) hr.2 (by omega : 1 ≤ r)
          rw [← h]
          exact hband0 r (S.q - r + 1) (by omega) hr.2 (by omega)
        -- The width sum also vanishes.
        have hbsum : (∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro w hw
          rw [Finset.mem_Icc] at hw
          rw [hband0 r w (by omega) hr.2 hw.1]
          simp
        rw [hgt, hbsum]
        simp
      have hW0 : S.W0 - (S.rho : ℤ) = 0 := by
        rw [hF, hsumzero]
        ring
      -- Now `B_q(1) = 0`.
      have hBzero : Bq S.q S.Pleft.card = 0 := by
        rw [hn1]
        exact Bq_one S.q (by omega)
      rw [hW0, hBzero]
    · -- Case `n ≥ 2`: evaluate `F(gLam)` and apply the real-table bound.
      have hn2 : 2 ≤ S.Pleft.card := by omega
      -- Rational identity `W_0 - rho = F(gLam)`.
      have hWQ := W0_cast_eq_Fval_of_concentrated S hq hconc hn2
      -- The normalized band table satisfies all staircase hypotheses.
      have hlam : IsStairTable S.q (gLam S) := by
        obtain ⟨hnonneg, hle1, hwmono, hrmono, _hzero⟩ :=
          GeneralProfileBands.lambda_inequalities S hq hn2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · -- `λ_{r,0} = 0`.
          intro r
          exact GeneralProfileBands.gLam_zero S r
        · -- Nonnegativity on the staircase.
          intro r w hr2 hrq hw1 hwW
          exact hnonneg r w hr2 hrq
        · -- Upper bound `λ ≤ 1` on the staircase.
          intro r w hr2 hrq hw1 hwW
          exact hle1 r w hr2 hrq
        · -- Monotonicity in the width variable.
          intro r w hr2 hrq hw1 hw2
          exact hwmono r w hr2 hrq
        · -- Inter-row monotonicity.
          intro r w hr3 hrq hw1 hwW
          exact hrmono r w hr3 hrq
      -- Apply the table bound.
      have hboundQ : (Bq S.q S.Pleft.card : ℚ) ≤
          Fval S.q S.Pleft.card (gLam S) :=
        Fval_ge_Bq S.q S.Pleft.card hq hn2 (gLam S) hlam
      -- Transport to the integer inequality.
      have hboundZ : Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
        have hQ : (Bq S.q S.Pleft.card : ℚ) ≤
            ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) := by
          rw [hWQ]
          exact hboundQ
        exact_mod_cast hQ
      exact hboundZ
  · -- Second inequality `B_q(n) ≥ C_q(n)`.
    exact Bq_ge_Cq S.q S.Pleft.card hq hn

/-- **Theorem `thm:corrected` in the paper's profile language**: if all
profile entries beyond level one vanish (`p_j = 0` for `2 ≤ j < q`), then
`W_0 - rho ≥ B_q(n) ≥ C_q(n)`. -/
theorem thm_corrected_of_profile (S : NS) (hq : 4 ≤ S.q)
    (hprof : ∀ j, 2 ≤ j → j < S.q → S.p j = 0) (hn : 1 ≤ S.Pleft.card) :
    S.W0 - (S.rho : ℤ) ≥ Bq S.q S.Pleft.card ∧
      Bq S.q S.Pleft.card ≥ Cq S.q S.Pleft.card :=
  thm_corrected S hq ((isConcentrated_iff_profile S (by omega)).mpr hprof) hn

#print axioms Bq_ge_Cq
#print axioms Fval_ge_Bq_of_bool
#print axioms Fval_ge_Bq
#print axioms dq_eq_of_concentrated
#print axioms L_card_eq_of_concentrated
#print axioms W0_sub_rho_eqF_of_concentrated
#print axioms lem_concentrated
#print axioms lem_gap
#print axioms thm_corrected
#print axioms thm_corrected_of_profile
#print axioms isConcentrated_iff_profile

end

end NumericalSemigroup.Paper6Corrected
