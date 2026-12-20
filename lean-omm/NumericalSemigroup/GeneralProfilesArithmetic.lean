import NumericalSemigroup.ConcentratedIdentities
import NumericalSemigroup.TruncationArithmetic

/-!
# General-profile arithmetic for conductor truncation and Phi_q

On top of the Mathlib/TauCeti API (`NumericalSemigroup.TauCetiPath`), this
file records:
* the exact general-profile expansion of `W_0(S) - rho(S)` in the Apéry
  level counts `alpha_i`;
* the arithmetic recurrence for the `Phi_q` gap under depth lowering
  `q -> q-1` when `p_{q-1}=0` (same `alpha_0,...,alpha_{q-1}`);
* the exact identity `-Phi_q(n) = C(n+q-2,q-1) - n^2`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfiles

/-- General-profile depth-`q` expression for `W_0 - rho` in terms of
`a i = alpha_i` (`i = 0,...,q`), with `a 0 = 1`. -/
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
    value (k + 1) n a - value k n a =
      ((n : ℤ) - 1) * mass (k + 1) a - ((k + 1 : ℕ) : ℤ) * a (k + 1) := by
  unfold value mass
  have hk1 : (k + 1 : ℕ) = k + 1 := rfl
  have hsum_split : (∑ i ∈ Finset.Ico 1 (k + 1),
      ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (i : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a i)
      = (∑ i ∈ Finset.Ico 1 k,
        ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (i : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a i)
        + ((n : ℤ) * (((k + 1 : ℕ) : ℤ) - (k : ℤ)) - ((k + 1 : ℕ) : ℤ)) * a k := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
  rw [hsum_split]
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
  have hmass' : (∑ i ∈ Finset.Ico 1 (k + 1), a i)
      = (∑ i ∈ Finset.Ico 1 k, a i) + a k := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
  rw [hmass']
  have htop : ((n : ℤ) * (((k : ℤ) + 1) - (k : ℤ)) - ((k : ℤ) + 1)) * a k =
      (n : ℤ) * a k - ((k : ℤ) + 1) * a k := by ring
  rw [htop]
  linear_combination hsplit

/-- Depth recurrence `Phi_{k+1} = Phi_k - C(n+k-2,k)` for `k >= 4`. -/
lemma phi_succ (k n : ℕ) (hk : 4 ≤ k) :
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
  have hp := phi_succ k n hk
  linear_combination hv - hp

/-- Nonnegative predecessor gap and nonnegative defect imply the next gap. -/
lemma key_step_of_nonneg_defect {k n : ℕ} {a : ℕ → ℤ}
    (hk : 4 ≤ k)
    (hprev : 0 ≤ gap k n a)
    (hdef : 0 ≤ (((n : ℤ) - 1) * mass (k + 1) a -
      ((k + 1 : ℕ) : ℤ) * a (k + 1) + (Nat.choose (n + k - 2) k : ℤ))) :
    0 ≤ gap (k + 1) n a := by
  rw [gap_succ k n a hk]
  linarith

/-- General-profile exact expansion of `W_0(S) - rho(S)` in the Apéry
level counts `alpha S i`. -/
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
  rw [hLsplit, hdqsplit, add_sub_cancel_right]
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

/-- Arithmetic truncation transfer: if the depth-`k` gap is nonnegative and
the defect `R` is nonnegative, then the depth-`k+1` gap is nonnegative. -/
theorem gap_transfer_arith (k n : ℕ) (a : ℕ → ℤ) (hk : 4 ≤ k)
    (hprev : 0 ≤ gap k n a)
    (hdef : 0 ≤ (((n : ℤ) - 1) * mass (k + 1) a -
      ((k + 1 : ℕ) : ℤ) * a (k + 1) + (Nat.choose (n + k - 2) k : ℤ))) :
    0 ≤ gap (k + 1) n a :=
  key_step_of_nonneg_defect hk hprev hdef


end GeneralProfiles

#print axioms GeneralProfiles.value_succ_sub
#print axioms GeneralProfiles.gap_succ
#print axioms GeneralProfiles.key_step_of_nonneg_defect
#print axioms GeneralProfiles.W0_sub_rho_eq_value
