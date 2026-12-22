import NumericalSemigroup.ConcentratedIdentities
import NumericalSemigroup.TruncationArithmetic

/-!
# General-profile arithmetic for the conductor-truncation step

On top of the project's Mathlib/TauCeti API (`NumericalSemigroup.TauCetiPath`),
this file records the exact general-profile expansion of `W0 - rho` in the
Apéry level counts `alpha_i`, and the arithmetic recurrence for the `Phi_q`
gap under conductor truncation `S -> T` when `p_{q-1}=0`.

The structural semigroup facts identifying `alpha_i(T)=alpha_i(S)` for
`i <= q-1` and `p_{q-1}(T)=alpha_q(S)+p_q(S)` are proved separately; this file
contains the exact integer arithmetic used after those identifications.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q6General

/-- General-profile depth-`q` expression for `W0 - rho` in terms of the
level counts `a i = alpha_i` (`i = 0,...,q`), with `a 0 = 1`. -/
def value (q n : ℕ) (a : ℕ → ℤ) : ℤ :=
  (q : ℤ) * ((n : ℤ) - 1) +
    (∑ i ∈ Finset.Ico 1 q,
      ((n : ℤ) * ((q : ℤ) - (i : ℤ)) - (q : ℤ)) * a i) -
    (q : ℤ) * a q

/-- `mass q a = sum_{i=0}^{q-1} alpha_i`, assuming `a 0 = 1`. -/
def mass (q : ℕ) (a : ℕ → ℤ) : ℤ :=
  1 + ∑ i ∈ Finset.Ico 1 q, a i

/-- Exact difference of the general-profile value under depth lowering. -/
lemma value_succ_sub (k n : ℕ) (a : ℕ → ℤ) (hk : 1 ≤ k) :
    value (k + 1) (TauCetiPath.nLeft S) a - value k (TauCetiPath.nLeft S) a =
      ((n : ℤ) - 1) * mass (k + 1) a - ((k + 1 : ℕ) : ℤ) * a (k + 1) := by
  unfold value mass
  have hsum : (∑ i ∈ Finset.Ico 1 (k + 1),
      ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (i : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a i)
      = (∑ i ∈ Finset.Ico 1 k,
        ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (i : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a i)
        + ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (k : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a k := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
  rw [hsum]
  have hsplit : (∑ i ∈ Finset.Ico 1 k,
      ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (i : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a i)
      - (∑ i ∈ Finset.Ico 1 k,
        ((n : ℤ) * ((k : ℤ) - (i : ℤ)) - (k : ℤ)) * a i)
      = ((n : ℤ) - 1) * (∑ i ∈ Finset.Ico 1 k, a i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hki : (i : ℤ) ≤ (k : ℤ) := by
      have := (Finset.mem_Ico.mp hi).2
      exact_mod_cast Nat.le_of_lt this
    push_cast
    ring
  have hkcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  rw [hkcast] at hsplit ⊢
  have hmass : (∑ i ∈ Finset.Ico 1 (k + 1), a i)
      = (∑ i ∈ Finset.Ico 1 k, a i) + a k := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
  rw [hmass]
  linear_combination hsplit

/-- Depth recurrence for the `Phi_q` function (from `TruncationArithmetic`). -/
lemma phi_succ' (k n : ℕ) (hk : 4 ≤ k) :
    ConcentratedTruncation.phi (k + 1) n =
      ConcentratedTruncation.phi k n - (Nat.choose (n + k - 2) k : ℤ) :=
  ConcentratedTruncation.phi_succ k n hk

/-- The general-profile `Phi_q` gap at depth `q`. -/
def gap (q n : ℕ) (a : ℕ → ℤ) : ℤ :=
  value q n a - ConcentratedTruncation.phi q n

/-- Exact gap recurrence under depth lowering (same `alpha_0,...,alpha_{q-1}`). -/
lemma gap_succ (k n : ℕ) (a : ℕ → ℤ) (hk : 4 ≤ k) :
    gap (k + 1) n a =
      gap k n a +
        (((n : ℤ) - 1) * mass (k + 1) a -
          ((k + 1 : ℕ) : ℤ) * a (k + 1) +
          (Nat.choose (n + k - 2) k : ℤ)) := by
  unfold gap
  have hv := value_succ_sub k n a (by omega : 1 ≤ k)
  have hp := phi_succ' k n hk
  linear_combination hv - hp

/-- If the depth-`k` gap is nonnegative and the truncation defect is
nonnegative, then the depth-`(k+1)` gap is nonnegative. -/
lemma key_step_of_nonneg_defect {k n : ℕ} {a : ℕ → ℤ}
    (hk : 4 ≤ k)
    (hprev : 0 ≤ gap k n a)
    (hdef : 0 ≤ (((n : ℤ) - 1) * mass (k + 1) a -
      ((k + 1 : ℕ) : ℤ) * a (k + 1) + (Nat.choose (n + k - 2) k : ℤ))) :
    0 ≤ gap (k + 1) n a := by
  rw [gap_succ k n a hk]
  linarith

/-! ## Identification with the actual TauCeti `W0` -/

/-- General-profile exact expansion of `W0(S) - rho(S)` in the Apéry level
counts `alpha S i`. -/
theorem W0_sub_rho_eq_value (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ TauCetiPath.q S) :
    TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) =
      value (TauCetiPath.q S) (TauCetiPath.nLeft S)
        (fun i => (TauCetiPath.alpha S i : ℤ)) := by
  classical
  set q := TauCetiPath.q S
  set n := TauCetiPath.nLeft S
  set a : ℕ → ℤ := fun i => (TauCetiPath.alpha S i : ℤ)
  have hq2 : 2 ≤ q := hq
  have hdq0 := TauCetiPath.proposition_4_5_dq S hS hq2
  have hdq : TauCetiPath.dq S = ∑ i ∈ Finset.range (q + 1), TauCetiPath.alpha S i := by
    rw [← TauCetiPath.dqT_eq_dq S, hdq0]
  have hL0 := TauCetiPath.proposition_4_5_L_card S hS hq2
  have hL : (TauCetiPath.L S).card =
      ∑ i ∈ Finset.range q, (q - i) * TauCetiPath.alpha S i := by
    simpa [q] using hL0
  have h0 := TauCetiPath.alpha_zero S hS (by omega : 1 ≤ q)
  unfold TauCetiPath.W0 value
  change (n : ℤ) * ((TauCetiPath.L S).card : ℤ) -
      (q : ℤ) * (TauCetiPath.dq S : ℤ) + (TauCetiPath.rho S : ℤ) -
      (TauCetiPath.rho S : ℤ) = _
  rw [hdq, hL]
  have hLZ : ((∑ i ∈ Finset.range q, (q - i) * TauCetiPath.alpha S i : ℕ) : ℤ)
      = ∑ i ∈ Finset.range q, ((q : ℤ) - (i : ℤ)) * (TauCetiPath.alpha S i : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hx))]
  have hdqZ : ((∑ i ∈ Finset.range (q + 1), TauCetiPath.alpha S i : ℕ) : ℤ)
      = ∑ i ∈ Finset.range (q + 1), (TauCetiPath.alpha S i : ℤ) := by
    rw [Nat.cast_sum]
  rw [hLZ, hdqZ]
  have hLsplit : (∑ i ∈ Finset.range q,
        ((q : ℤ) - (i : ℤ)) * (TauCetiPath.alpha S i : ℤ))
      = (q : ℤ) * 1 +
        (∑ i ∈ Finset.Ico 1 q,
          ((q : ℤ) - (i : ℤ)) * (TauCetiPath.alpha S i : ℤ)) := by
    have h1 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
    rw [h1, Finset.sum_insert h0not]
    simp [h0]
  have hdqsplit : (∑ i ∈ Finset.range (q + 1), (TauCetiPath.alpha S i : ℤ))
      = 1 + (∑ i ∈ Finset.Ico 1 q, (TauCetiPath.alpha S i : ℤ)) +
          (TauCetiPath.alpha S q : ℤ) := by
    have h1 : Finset.range (q + 1) = insert 0 (insert q (Finset.Ico 1 q)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hqnot : q ∉ Finset.Ico 1 q := by simp
    have h0not : (0 : ℕ) ∉ insert q (Finset.Ico 1 q) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert h0not, Finset.sum_insert hqnot]
    simp only [h0]
    ring
  rw [hLsplit, hdqsplit]
  rw [add_sub_cancel_right]
  change (n : ℤ) * ((q : ℤ) * 1 +
        (∑ i ∈ Finset.Ico 1 q, ((q : ℤ) - (i : ℤ)) * a i)) -
        (q : ℤ) * (1 + (∑ i ∈ Finset.Ico 1 q, a i) + a q)
      = (q : ℤ) * ((n : ℤ) - 1) +
        (∑ i ∈ Finset.Ico 1 q,
          ((n : ℤ) * ((q : ℤ) - (i : ℤ)) - (q : ℤ)) * a i) -
        (q : ℤ) * a q
  rw [mul_add, Finset.mul_sum, mul_add, mul_add, Finset.mul_sum]
  have hsub : (∑ i ∈ Finset.Ico 1 q,
        (n : ℤ) * (((q : ℤ) - (i : ℤ)) * a i))
        - (q : ℤ) * (∑ i ∈ Finset.Ico 1 q, a i)
        = ∑ i ∈ Finset.Ico 1 q,
          ((n : ℤ) * ((q : ℤ) - (i : ℤ)) - (q : ℤ)) * a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hmul : (q : ℤ) * (∑ i ∈ Finset.Ico 1 q, a i)
      = ∑ i ∈ Finset.Ico 1 q, (q : ℤ) * a i := by
    rw [Finset.mul_sum]
  linear_combination hsub + hmul


/-- Conditional general-profile truncation transfer: if `T` is a depth-`k`
truncation of `S` (same `rho, n` and same `alpha_i` for `i ≤ k`), then
the ordinary `W0` gaps satisfy the exact defect recurrence. -/
theorem gap_transfer (S T : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hT : T.IsNumericalSemigroup)
    {k n : ℕ}
    (hk : 4 ≤ k)
    (hqS : TauCetiPath.q S = k + 1) (hqT : TauCetiPath.q T = k)
    (hrho : TauCetiPath.rho S = TauCetiPath.rho T)
    (hn : TauCetiPath.nLeft S = TauCetiPath.nLeft T)
    (hn' : n = TauCetiPath.nLeft S)
    (halpha : ∀ i ≤ k, TauCetiPath.alpha T i = TauCetiPath.alpha S i) :
    TauCetiPath.W0 S - ConcentratedTruncation.phi (k + 1) n =
      (TauCetiPath.W0 T - ConcentratedTruncation.phi k n) +
        (((n : ℤ) - 1) * mass (k + 1) (fun i => (TauCetiPath.alpha S i : ℤ)) -
          ((k + 1 : ℕ) : ℤ) * (TauCetiPath.alpha S (k + 1) : ℤ) +
          (Nat.choose (n + k - 2) k : ℤ)) := by
  subst n
  have hqS2 : 2 ≤ TauCetiPath.q S := by omega
  have hqT2 : 2 ≤ TauCetiPath.q T := by omega
  have hSval := W0_sub_rho_eq_value S hS hqS2
  have hTval := W0_sub_rho_eq_value T hT hqT2
  set a : ℕ → ℤ := fun i => (TauCetiPath.alpha S i : ℤ) with ha_def
  have hS' : TauCetiPath.W0 S = (TauCetiPath.rho S : ℤ) + value (k + 1) (TauCetiPath.nLeft S) a := by
    have h := hSval
    rw [hqS] at h
    have h' : TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) = value (k + 1) (TauCetiPath.nLeft S) a := by
      simpa [a] using h
    rw [← h']; ring
  have hT' : TauCetiPath.W0 T = (TauCetiPath.rho T : ℤ) + value k (TauCetiPath.nLeft S) a := by
    have h := hTval
    rw [hqT, ← hn] at h
    -- direct rewrite of value using agreement on indices 1..k-1 and k
    have hval : value k (TauCetiPath.nLeft T) (fun i => (TauCetiPath.alpha T i : ℤ))
        = value k (TauCetiPath.nLeft S) a := by
      unfold value
      have hsum : (∑ i ∈ Finset.Ico 1 k,
          ((TauCetiPath.nLeft T : ℤ) * ((k : ℤ) - (i : ℤ)) - (k : ℤ)) *
            (TauCetiPath.alpha T i : ℤ))
          = ∑ i ∈ Finset.Ico 1 k,
            ((n : ℤ) * ((k : ℤ) - (i : ℤ)) - (k : ℤ)) * a i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hik : i < k := (Finset.mem_Ico.mp hi).2
        have hle : i ≤ k := Nat.le_of_lt hik
        simp only [a]
        rw [hn, halpha i hle]
      have htop : (TauCetiPath.alpha T k : ℤ) = a k := by simp [a, halpha k le_rfl]
      rw [hn, hsum, htop]
    have h' : TauCetiPath.W0 T - (TauCetiPath.rho T : ℤ) = value k (TauCetiPath.nLeft S) a := by
      rw [hqT] at h
      rw [← hn] at hval
      exact h.trans hval
    rw [← h']; ring
  have hg := gap_succ k (TauCetiPath.nLeft S) a hk
  unfold gap at hg
  rw [hS', hT', ← hrho]
  dsimp [a] at hg ⊢
  linear_combination hg

end Q6General

#print axioms Q6General.value_succ_sub
#print axioms Q6General.gap_succ
#print axioms Q6General.key_step_of_nonneg_defect
#print axioms Q6General.W0_sub_rho_eq_value
