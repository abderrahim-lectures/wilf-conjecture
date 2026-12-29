import NumericalSemigroup.Paper12BoolT
import NumericalSemigroup.Paper12BoolMaxM

/-!
# Paper 12: the maximizer lemma `lem:boolmaxW` (label 87)

This module completes the proof of `lem:boolmaxW` and discharges its two
conditional threshold dependents.  The partial binomial/factorial bounds from
the earlier `smy5z6jmn/m5` work are kept at the top and completed with the
monotonicity, value and uniqueness statements.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12BoolClassM

open Paper12

noncomputable section

/-- Auxiliary AM--GM step: `2 * m^m ≤ (m+1)^m` for `m ≥ 1`, from Bernoulli's
inequality `(1 + 1/m)^m ≥ 2`. -/
lemma two_mul_pow_le_succ_pow_Q {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℚ) ^ m ≤ ((m : ℚ) + 1) ^ m := by
  have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := by linarith
  have hb := one_add_mul_le_pow (a := (1 : ℚ) / (m : ℚ)) (by
    have h : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
    linarith) m
  have hma : (m : ℚ) * (1 / (m : ℚ)) = 1 := by field_simp
  have hbern : 2 ≤ (1 + 1 / (m : ℚ)) ^ m := by
    rw [hma] at hb
    norm_num at hb
    simpa [one_div] using hb
  have hid : ((m : ℚ) + 1) ^ m = (m : ℚ) ^ m * (1 + 1 / (m : ℚ)) ^ m := by
    rw [show 1 + 1 / (m : ℚ) = ((m : ℚ) + 1) / (m : ℚ) by field_simp,
      div_pow]
    field_simp [pow_ne_zero m hm0]
  calc
    2 * (m : ℚ) ^ m = (m : ℚ) ^ m * 2 := by ring
    _ ≤ (m : ℚ) ^ m * (1 + 1 / (m : ℚ)) ^ m :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = ((m : ℚ) + 1) ^ m := hid.symm

/-- Factorial bound `m! ≤ (m/2)^m` for `m ≥ 6`, proved by induction from the
previous Bernoulli step; this is the `m!` part of the paper's `g(m)` bound. -/
lemma factorial_half_pow_Q {m : ℕ} (hm : 6 ≤ m) :
    (Nat.factorial m : ℚ) ≤ ((m : ℚ) / 2) ^ m := by
  refine Nat.le_induction (m := 6)
    (motive := fun t _ => (Nat.factorial t : ℚ) ≤ ((t : ℚ) / 2) ^ t)
    (by norm_num [Nat.factorial]) ?_ m hm
  intro t ht ih
  have ht1 : 1 ≤ t := by omega
  have hpow := two_mul_pow_le_succ_pow_Q ht1
  have htQ : (6 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  calc
    ((t : ℚ) + 1) * (Nat.factorial t : ℚ) ≤ ((t : ℚ) + 1) * ((t : ℚ) / 2) ^ t :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    _ ≤ (((t : ℚ) + 1) / 2) ^ t * (((t : ℚ) + 1) / 2) := by
      rw [div_pow, div_pow]
      field_simp [pow_ne_zero t (by norm_num : (2 : ℚ) ≠ 0)]
      have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℚ) ≤ (t : ℚ) + 1 by linarith)
      nlinarith

/-- If `(m+1)^2 m! < t^(m-1)` and `0 < t`, then `(m+1)^2 t < C(t+m-1,m)`:
the product formula `C(t+m-1,m) = ∏_{i=1}^m (t+i-1)/i ≥ t^m/m!` gives the
paper's binomial lower bound. -/
lemma choose_gt_of_factorial_power {m t : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (hkey : ((m : ℚ) + 1) ^ 2 * (Nat.factorial m : ℚ) < (t : ℚ) ^ (m - 1)) :
    ((m : ℚ) + 1) ^ 2 * (t : ℚ) < (Nat.choose (t + m - 1) m : ℚ) := by
  have htQ : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have hfactpos : (0 : ℚ) < (Nat.factorial m : ℚ) := by
    exact_mod_cast Nat.factorial_pos m
  have hchoose := Nat.pow_le_choose (α := ℚ) m (t + m - 1)
  have hN : t + m - 1 + 1 - m = t := by omega
  rw [hN] at hchoose
  have hmul := mul_lt_mul_of_pos_left hkey htQ
  have htm : (t : ℚ) ^ (m - 1) * (t : ℚ) = (t : ℚ) ^ m := by
    rw [← pow_succ]
    congr 1
    omega
  have hlt : ((m : ℚ) + 1) ^ 2 * (t : ℚ) <
      (t : ℚ) ^ m / (Nat.factorial m : ℚ) := by
    apply (lt_div_iff₀ hfactpos).mpr
    calc
      ((m : ℚ) + 1) ^ 2 * (t : ℚ) * (Nat.factorial m : ℚ) =
          (t : ℚ) * (((m : ℚ) + 1) ^ 2 * (Nat.factorial m : ℚ)) := by ring
      _ < (t : ℚ) * (t : ℚ) ^ (m - 1) := hmul
      _ = (t : ℚ) ^ m := by rw [← htm]; ring
  exact hlt.trans_le hchoose

/-- The monotone comparison `(m+1)^2 (m/2)^m < (m^2/2)^(m-1)` for `m ≥ 6`,
used to show `(m^2/2)^(m-1) > (m+1)^2 m!` in the paper's `g(m)` induction. -/
lemma maxW_power_comparison {m : ℕ} (hm : 6 ≤ m) :
    ((m : ℚ) + 1) ^ 2 * ((m : ℚ) / 2) ^ m <
      ((m : ℚ) ^ 2 / 2) ^ (m - 1) := by
  have hmQ : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hpowm : ((m : ℚ) / 2) ^ m = ((m : ℚ) / 2) ^ (m - 1) * ((m : ℚ) / 2) := by
    have h := pow_succ ((m : ℚ) / 2) (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    exact h
  have hfactor : ((m : ℚ) ^ 2 / 2) ^ (m - 1) =
      ((m : ℚ) / 2) ^ (m - 1) * (m : ℚ) ^ (m - 1) := by
    have hbaseeq : (m : ℚ) ^ 2 / 2 = ((m : ℚ) / 2) * (m : ℚ) := by ring
    rw [hbaseeq, mul_pow]
  have hP : (0 : ℚ) < ((m : ℚ) / 2) ^ (m - 1) := by positivity
  have hexp : (m : ℚ) ^ 3 ≤ (m : ℚ) ^ (m - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h1 : 0 ≤ ((m : ℚ) - 6) * (m : ℚ) ^ 2 :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ ((m : ℚ) - 6) * (m : ℚ) :=
    mul_nonneg (by linarith) (by linarith)
  have hpoly : ((m : ℚ) + 1) ^ 2 * ((m : ℚ) / 2) < (m : ℚ) ^ 3 := by
    nlinarith
  have hA : ((m : ℚ) + 1) ^ 2 * ((m : ℚ) / 2) < (m : ℚ) ^ (m - 1) :=
    hpoly.trans_le hexp
  calc
    ((m : ℚ) + 1) ^ 2 * ((m : ℚ) / 2) ^ m =
        ((m : ℚ) / 2) ^ (m - 1) * (((m : ℚ) + 1) ^ 2 * ((m : ℚ) / 2)) := by
      rw [hpowm]
      ring
    _ < ((m : ℚ) / 2) ^ (m - 1) * (m : ℚ) ^ (m - 1) :=
      mul_lt_mul_of_pos_left hA hP
    _ = ((m : ℚ) ^ 2 / 2) ^ (m - 1) := hfactor.symm

/-- Combine the factorial bound and the power comparison:
`(m+1)^2 m! < t^(m-1)` for `m ≥ 6` and `t ≥ (m-1)^2`. -/
lemma factorial_power_bound_of_six_le {m t : ℕ} (hm : 6 ≤ m)
    (ht : (m - 1) ^ 2 ≤ t) :
    ((m : ℚ) + 1) ^ 2 * (Nat.factorial m : ℚ) < (t : ℚ) ^ (m - 1) := by
  have hmQ : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have htQ : (((m - 1) ^ 2 : ℕ) : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have hmcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  norm_num only [Nat.cast_pow, hmcast] at htQ
  have ht0 : (0 : ℚ) < (t : ℚ) := by
    have : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hbase : (m : ℚ) ^ 2 / 2 ≤ (t : ℚ) := by
    have hprod : 0 ≤ ((m : ℚ) - 4) * (m : ℚ) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hpowt : ((m : ℚ) ^ 2 / 2) ^ (m - 1) ≤ (t : ℚ) ^ (m - 1) :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hfact := factorial_half_pow_Q hm
  have hleft : ((m : ℚ) + 1) ^ 2 * (Nat.factorial m : ℚ) ≤
      ((m : ℚ) + 1) ^ 2 * ((m : ℚ) / 2) ^ m :=
    mul_le_mul_of_nonneg_left hfact (by positivity)
  exact hleft.trans_lt ((maxW_power_comparison hm).trans_le hpowt)

/-- `(m+1)^2 m! < t^(m-1)` for all `m ≥ 4` and `t ≥ (m-1)^2`: the small cases
`m = 4` (`9^3 = 729 > 600`) and `m = 5` (`16^4 > 36·120`) are checked directly
and `m ≥ 6` is the previous lemma. -/
lemma factorial_power_bound {m t : ℕ} (hm : 4 ≤ m) (ht : (m - 1) ^ 2 ≤ t) :
    ((m : ℚ) + 1) ^ 2 * (Nat.factorial m : ℚ) < (t : ℚ) ^ (m - 1) := by
  by_cases hm4 : m = 4
  · subst m
    norm_num [Nat.factorial]
    have ht9 : (9 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 9) ht9 3
    norm_num at hp ⊢
    linarith
  · by_cases hm5 : m = 5
    · subst m
      norm_num [Nat.factorial]
      have ht16 : (16 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 16) ht16 4
      norm_num at hp ⊢
      linarith
    · exact factorial_power_bound_of_six_le (by omega) ht

/-- The paper's binomial lower bound: for `m ≥ 4` and `t ≥ (m-1)^2`,
`(m+1)^2 * t < C(t+m-1,m)`.  (The paper proves it for `t ≥ m^2/2` at `m ≥ 5`
and `t ≥ 9` at `m = 4`; `t ≥ (m-1)^2` implies those bounds.) -/
lemma choose_boolmaxW_bound {m t : ℕ} (hm : 4 ≤ m) (ht : (m - 1) ^ 2 ≤ t) :
    ((m : ℚ) + 1) ^ 2 * (t : ℚ) < (Nat.choose (t + m - 1) m : ℚ) := by
  apply choose_gt_of_factorial_power (m := m) (t := t) (by omega) (by
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have htQ : (((m - 1) ^ 2 : ℕ) : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hmcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    norm_num only [Nat.cast_pow, hmcast] at htQ
    have : (0 : ℚ) < ((m : ℚ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    exact_mod_cast (show (0 : ℚ) < (t : ℚ) by linarith))
  exact factorial_power_bound hm ht

/-- `B_s(q)=s(c_{q-s}-n^2)` in exact rational arithmetic. -/
def boolBQ (q n s : ℕ) : ℚ :=
  (s : ℚ) * ((boolC n (q - s) : ℚ) - (n : ℚ) ^ 2)

/-- The difference quotient `phi_q(s)` from `lem:boolmaxW`. -/
def boolPhiQ (q n s : ℕ) : ℚ :=
  ((q : ℚ) - (n : ℚ) * (s : ℚ)) / ((q - s : ℕ) : ℚ) *
    (boolC n (q - s - 1) : ℚ)

/-- Binomial recurrence in rational form:
`k * C(n+k-1,k) = (n+k-1) * C(n+k-2,k-1)` for `2 ≤ n`, `1 ≤ k`. -/
lemma boolC_pred_relQ {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (k : ℚ) * (boolC n k : ℚ) =
      ((n : ℚ) + (k : ℚ) - 1) * (boolC n (k - 1) : ℚ) := by
  have htop : n + k - 1 = k + (n - 1) := by omega
  have htop' : n + (k - 1) - 1 = (k - 1) + (n - 1) := by omega
  have hs := Nat.choose_symm_add (a := k) (b := n - 1)
  have hs' := Nat.choose_symm_add (a := k - 1) (b := n - 1)
  have h := Nat.choose_mul_succ_eq (k + (n - 1) - 1) (n - 1)
  have hN : k + (n - 1) - 1 + 1 = k + (n - 1) := by omega
  have hsub : k + (n - 1) - (n - 1) = k := by omega
  rw [hN] at h
  rw [hsub] at h
  have hZ : (Nat.choose (k + (n - 1) - 1) (n - 1) : ℤ) *
        ((k + (n - 1) : ℕ) : ℤ) =
      (Nat.choose (k + (n - 1)) (n - 1) : ℤ) * (k : ℤ) := by
    exact_mod_cast h
  have hCk : boolC n k = (Nat.choose (k + (n - 1)) (n - 1) : ℤ) := by
    unfold boolC
    rw [htop, hs]
  have hCp : boolC n (k - 1) = (Nat.choose (k + (n - 1) - 1) (n - 1) : ℤ) := by
    unfold boolC
    rw [htop']
    have harg : (k - 1) + (n - 1) = k + (n - 1) - 1 := by omega
    rw [hs', harg]
  rw [hCk, hCp]
  have hcast : ((k + (n - 1) : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) - 1 := by
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at hZ
  exact_mod_cast (show (k : ℤ) * (Nat.choose (k + (n - 1)) (n - 1) : ℤ) =
      ((n : ℤ) + (k : ℤ) - 1) * (Nat.choose (k + (n - 1) - 1) (n - 1) : ℤ) by
    linear_combination -hZ)

/-- The exact one-step identity from the proof of `lem:boolmaxW`:
`B_{s+1}(q) - B_s(q) = phi_q(s) - n^2` for `0 ≤ s ≤ q-2`. -/
lemma boolBQ_step {q n s : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hs : s ≤ q - 2) :
    boolBQ q n (s + 1) - boolBQ q n s = boolPhiQ q n s - (n : ℚ) ^ 2 := by
  let k := q - s
  have hsq : s ≤ q := by omega
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hkq : q - s = k := rfl
  have hnext : q - (s + 1) = k - 1 := by dsimp [k]; omega
  have hprev : q - s - 1 = k - 1 := rfl
  have hkcast : ((q - s : ℕ) : ℚ) = (k : ℚ) := rfl
  have hqsk : (q : ℚ) = (k : ℚ) + (s : ℚ) := by
    dsimp [k]
    rw [Nat.cast_sub hsq]
    ring
  have hrel := boolC_pred_relQ (n := n) (k := k) hn (by omega)
  unfold boolBQ boolPhiQ
  rw [hnext, hprev, hkcast]
  have hk0 : (k : ℚ) ≠ 0 := by
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    linarith
  field_simp [hk0]
  push_cast
  linear_combination (-(s : ℚ)) * hrel - (boolC n (k - 1) : ℚ) * hqsk


/-! ### New lemmas toward `lem:boolmaxW` -/

/-- Casting the rational summand `boolBQ` gives `boolBS`. -/
lemma boolBQ_eq_cast (q n s : ℕ) : boolBQ q n s = (boolBS q n s : ℚ) := by
  unfold boolBQ boolBS
  push_cast
  ring

/-- The binomial `boolC n k` is a positive integer. -/
lemma boolC_posZ {n k : ℕ} (hn : 1 ≤ n) : 0 < boolC n k := by
  unfold boolC
  exact_mod_cast Nat.choose_pos (show k ≤ n + k - 1 by omega)

/-- If `s ≥ ceil(q/n)` then the rational increment quotient `phi_q(s)` is nonpositive. -/
lemma boolPhiQ_le_zero_of_ceil_le {q n s : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hsq : s ≤ q - 1) (hs : natCeilDiv q n ≤ s) :
    boolPhiQ q n s ≤ 0 := by
  -- `s ≥ ceil(q/n)` gives `n*s ≥ q`, so the numerator `q - n*s` is nonpositive.
  have hns : q ≤ n * s := by
    have hge := natCeilDiv_mul_ge (a := q) (b := n) (by omega : 0 < n)
    exact le_trans hge (Nat.mul_le_mul_left n hs)
  have hnum : (q : ℚ) - (n : ℚ) * (s : ℚ) ≤ 0 := by
    have h := (Nat.cast_le (α := ℚ)).2 hns
    push_cast at h
    linarith
  have hden : (0 : ℚ) < ((q - s : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < q - s by omega)
  have hC : (0 : ℚ) < (boolC n (q - s - 1) : ℚ) := by
    exact_mod_cast boolC_posZ (n := n) (k := q - s - 1) (by omega)
  unfold boolPhiQ
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)) (le_of_lt hC)

/-- Past the ceiling `ceil(q/n)` the integer summand `boolBS` strictly decreases. -/
lemma boolBQ_step_neg {q n s : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hs : s ≤ q - 2)
    (hs0 : natCeilDiv q n ≤ s) :
    boolBQ q n (s + 1) < boolBQ q n s := by
  -- The step increment is `phi_q(s) - n^2 ≤ 0 - n^2 < 0`.
  have hstep := boolBQ_step (q := q) (n := n) (s := s) hn hq hs
  have hphi := boolPhiQ_le_zero_of_ceil_le (q := q) (n := n) (s := s) hn (by omega)
    (by omega) hs0
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hnpos : (0 : ℚ) < (n : ℚ) ^ 2 := pow_pos hnQ 2
  have hneg : boolBQ q n (s + 1) - boolBQ q n s < 0 := by
    rw [hstep]
    linarith
  linarith

/-- For `1 ≤ s` and `n * s < q`, the quotient `phi_q` strictly decreases:
`phi_q(s) < phi_q(s-1)`. -/
lemma boolPhiQ_pred_gt {q n s : ℕ} (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsq : s ≤ q - 1)
    (hlt : n * s < q) :
    boolPhiQ q n s < boolPhiQ q n (s - 1) := by
  let k := q - s
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hpred : q - (s - 1) = k + 1 := by dsimp [k]; omega
  have hpred1 : q - (s - 1) - 1 = k := by dsimp [k]; omega
  have hqs1 : q - s - 1 = k - 1 := rfl
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkQ
  have hk1ne : (k : ℚ) + 1 ≠ 0 := by positivity
  have hCprev : (0 : ℚ) < (boolC n (k - 1) : ℚ) := by
    exact_mod_cast boolC_posZ (n := n) (k := k - 1) (by omega)
  have hrel := boolC_pred_relQ (n := n) (k := k) hn hk1
  have hs1cast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hx : (0 : ℚ) < (q : ℚ) - (n : ℚ) * (s : ℚ) := by
    have hcast : ((n * s : ℕ) : ℚ) < (q : ℚ) := by exact_mod_cast hlt
    push_cast at hcast
    linarith
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  unfold boolPhiQ
  rw [hpred1, hpred, hqs1, hs1cast]
  have hqsQ : ((q - s : ℕ) : ℚ) = (k : ℚ) := rfl
  rw [hqsQ]
  have hCk : (boolC n k : ℚ) =
      (((n : ℚ) + (k : ℚ) - 1) * (boolC n (k - 1) : ℚ)) / (k : ℚ) := by
    rw [eq_div_iff hkne]
    linarith [hrel]
  rw [hCk]
  have hnum_pred : (q : ℚ) - (n : ℚ) * ((s : ℚ) - 1) =
      ((q : ℚ) - (n : ℚ) * (s : ℚ)) + (n : ℚ) := by ring
  rw [hnum_pred]
  -- Divide both sides by the positive factor `C / (k*(k+1))`.
  have hCk1 : (boolC n (k - 1) : ℚ) ≠ 0 := ne_of_gt hCprev
  set X : ℚ := (q : ℚ) - (n : ℚ) * (s : ℚ)
  have hgoal : X * ((k : ℚ) + 1) < (X + (n : ℚ)) * ((n : ℚ) + (k : ℚ) - 1) := by
    nlinarith [hx, hnQ, hkQ]
  have hfac : (0 : ℚ) < (boolC n (k - 1) : ℚ) / (k : ℚ) :=
    div_pos hCprev hkQ
  have hgoal2 : X < (X + (n : ℚ)) * ((n : ℚ) + (k : ℚ) - 1) / ((k : ℚ) + 1) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (k : ℚ) + 1)]
    exact hgoal
  calc
    X / (k : ℚ) * (boolC n (k - 1) : ℚ) =
        X * ((boolC n (k - 1) : ℚ) / (k : ℚ)) := by ring
    _ < ((X + (n : ℚ)) * ((n : ℚ) + (k : ℚ) - 1) / ((k : ℚ) + 1)) *
          ((boolC n (k - 1) : ℚ) / (k : ℚ)) :=
      mul_lt_mul_of_pos_right hgoal2 hfac
    _ = (X + (n : ℚ)) / ((k + 1 : ℕ) : ℚ) *
          (((n : ℚ) + (k : ℚ) - 1) * (boolC n (k - 1) : ℚ) / (k : ℚ)) := by
      push_cast
      ring


/-- Ceiling division by `n ≥ 3` is at most `q - 2` for `q ≥ 4`. -/
lemma natCeilDiv_le_q_sub_two_n {q n : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n) :
    natCeilDiv q n ≤ q - 2 := by
  have hn0 : 0 < n := by omega
  by_contra hnot
  push Not at hnot
  have hr : q - 1 ≤ natCeilDiv q n := by omega
  have hpred := natCeilDiv_pred_mul_lt (a := q) (b := n) hn0 (by omega)
  have hchain : q < q := by
    calc
      q ≤ 2 * (q - 2) := by omega
      _ ≤ n * (q - 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n * (natCeilDiv q n - 1) := Nat.mul_le_mul_left _ (by omega)
      _ < q := hpred
  exact (lt_irrefl q) hchain

/-- The paper's lower bound `t = q - ceil(q/n) + 1 ≥ (n-2)^2`. -/
lemma boolmaxW_t_ge_sq {n q : ℕ} (hn : 5 ≤ n) (hq : (n - 1) * (n - 2) - 1 ≤ q) :
    (n - 2) ^ 2 ≤ q - natCeilDiv q n + 1 := by
  have hsq : (n - 1) * (n - 2) = (n - 2) ^ 2 + (n - 2) := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul, pow_two]
  have hAq : (n - 2) ^ 2 ≤ q := by
    have hprod : (n - 1) * (n - 2) - 1 = (n - 2) ^ 2 + (n - 3) := by
      rw [hsq]
      omega
    rw [hprod] at hq
    omega
  have hnZ : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hAqZ : ((n : ℤ) - 2) ^ 2 ≤ (q : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hAq
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ n)] at h
    exact h
  have hqZ : ((n : ℤ) - 1) * ((n : ℤ) - 2) - 1 ≤ (q : ℤ) := by
    have hprodpos : 1 ≤ (n - 1) * (n - 2) := by
      have h4 : 4 ≤ n - 1 := by omega
      have h3 : 3 ≤ n - 2 := by omega
      have := Nat.mul_le_mul h4 h3
      omega
    have h := (Nat.cast_le (α := ℤ)).2 hq
    rw [Nat.cast_sub hprodpos, Nat.cast_mul, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at h
    push_cast at h
    exact h
  have hR : natCeilDiv q n ≤ q - (n - 2) ^ 2 + 1 := by
    rw [natCeilDiv_le_iff (by omega : 0 < n)]
    have hcast : ((q - (n - 2) ^ 2 + 1 : ℕ) : ℤ) =
        (q : ℤ) - ((n : ℤ) - 2) ^ 2 + 1 := by
      have hsub : ((q - (n - 2) ^ 2 : ℕ) : ℤ) =
          (q : ℤ) - ((n : ℤ) - 2) ^ 2 := by
        rw [Nat.cast_sub hAq, Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ n)]
        ring
      rw [Nat.cast_add, Nat.cast_one, hsub]
    have hleZ : (q : ℤ) ≤ (n : ℤ) * ((q - (n - 2) ^ 2 + 1 : ℕ) : ℤ) := by
      rw [hcast]
      have hmul := mul_le_mul_of_nonneg_left hqZ (by linarith : (0 : ℤ) ≤ (n : ℤ) - 1)
      have hnonneg : (0 : ℤ) ≤ ((n : ℤ) - 1) *
          ((q : ℤ) - (((n : ℤ) - 1) * ((n : ℤ) - 2) - 1)) := by
        have hid : ((n : ℤ) - 1) * ((q : ℤ) - (((n : ℤ) - 1) * ((n : ℤ) - 2) - 1)) =
            ((n : ℤ) - 1) * (q : ℤ) -
              ((n : ℤ) - 1) * (((n : ℤ) - 1) * ((n : ℤ) - 2) - 1) := by ring
        rw [hid]
        linarith [hmul]
      have hkey : (n : ℤ) * ((q : ℤ) - ((n : ℤ) - 2) ^ 2 + 1) - (q : ℤ) =
          ((n : ℤ) - 1) * ((q : ℤ) - (((n : ℤ) - 1) * ((n : ℤ) - 2) - 1)) +
            ((n : ℤ) - 1) := by ring
      have hn1pos : (1 : ℤ) ≤ (n : ℤ) - 1 := by linarith
      linarith [hnonneg, hkey, hn1pos]
    have hleN : q ≤ n * (q - (n - 2) ^ 2 + 1) := by
      exact_mod_cast hleZ
    exact hleN
  omega


/-- Under the hypothesis `q ≥ (n-1)(n-2) - 1` with `n ≥ 5`, one has `q ≥ 11`. -/
lemma q_ge_eleven_of_boolmaxW {n q : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) : 11 ≤ q := by
  have h4 : 4 ≤ n - 1 := by omega
  have h3 : 3 ≤ n - 2 := by omega
  have hprod : 12 ≤ (n - 1) * (n - 2) := by
    have := Nat.mul_le_mul h4 h3
    omega
  omega

/-- Binomial comparison at the last step `s = s0 - 1`. -/
lemma boolPhiQ_last_gt_sq {n q : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) :
    (n : ℚ) ^ 2 < boolPhiQ q n (natCeilDiv q n - 1) := by
  let s0 := natCeilDiv q n
  let t := q - s0 + 1
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  have hq4 : 4 ≤ q := by omega
  have hs0pos : 1 ≤ s0 := natCeilDiv_pos (by omega : 0 < n) (by omega : 0 < q)
  have hs0le : s0 ≤ q - 2 := natCeilDiv_le_q_sub_two_n hq4 (by omega : 3 ≤ n)
  have hs0q : s0 ≤ q := by omega
  have hlt : n * (s0 - 1) < q := by
    dsimp [s0]
    exact natCeilDiv_pred_mul_lt (a := q) (b := n) (by omega) (by omega)
  have ht_ge : (n - 2) ^ 2 ≤ t := by
    dsimp [t]
    have h := boolmaxW_t_ge_sq hn hq
    simpa [s0] using h
  have htpos : 0 < t := by
    have h3 : 3 ≤ n - 2 := by omega
    have h9 : 9 ≤ (n - 2) ^ 2 := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ (n - 2) ^ 2 := Nat.pow_le_pow_left h3 2
    omega
  -- The paper's binomial bound `C(t+n-2, n-1) > n^2 * t` via
  -- `choose_boolmaxW_bound` at `m = n - 1`, rewritten as `boolC n (t-1)`.
  have hchoose := choose_boolmaxW_bound (m := n - 1) (t := t) (by omega) (by
    have he : n - 1 - 1 = n - 2 := by omega
    rwa [he])
  have hchooseZ : (n : ℚ) ^ 2 * (t : ℚ) < (boolC n (t - 1) : ℚ) := by
    have hcast1 : (((n - 1 : ℕ) : ℚ) + 1) = (n : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have hidx : t + (n - 1) - 1 = n + (t - 1) - 1 := by omega
    have hsymm := Nat.choose_symm (n := n + (t - 1) - 1) (k := n - 1) (by omega)
    have hsubidx : n + (t - 1) - 1 - (n - 1) = t - 1 := by omega
    rw [hsubidx] at hsymm
    have hchooseNat : Nat.choose (t + (n - 1) - 1) (n - 1) =
        Nat.choose (n + (t - 1) - 1) (t - 1) := by
      rw [hidx]
      exact hsymm.symm
    have hchooseQ : (Nat.choose (t + (n - 1) - 1) (n - 1) : ℚ) =
        (boolC n (t - 1) : ℚ) := by
      unfold boolC
      push_cast
      rw [hchooseNat]
    have hc := hchoose
    rw [hcast1, hchooseQ] at hc
    exact hc
  -- Express `phi_q(s0 - 1) = delta * C(t+n-2,n-1) / t` with
  -- `t = q - s0 + 1` and `delta = q - n*(s0 - 1) ≥ 1`.
  have hqs : q - (s0 - 1) = t := by dsimp [t]; omega
  have hqs1 : q - (s0 - 1) - 1 = t - 1 := by dsimp [t]; omega
  have hcast_s0 : ((s0 - 1 : ℕ) : ℚ) = (s0 : ℚ) - 1 := by
    rw [Nat.cast_sub hs0pos, Nat.cast_one]
  have hnumcast : (q : ℚ) - (n : ℚ) * ((s0 - 1 : ℕ) : ℚ) =
      ((q - n * (s0 - 1) : ℕ) : ℚ) := by
    have hle : n * (s0 - 1) ≤ q := le_of_lt hlt
    rw [Nat.cast_sub hle]
    push_cast
    rw [hcast_s0]
  unfold boolPhiQ
  rw [hqs1, hqs, hnumcast]
  set delta := q - n * (s0 - 1)
  have hdelta : 1 ≤ delta := by dsimp [delta]; omega
  have hdeltaQ : (1 : ℚ) ≤ (delta : ℚ) := by exact_mod_cast hdelta
  have htQ : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
  have hCpos : (0 : ℚ) < (boolC n (t - 1) : ℚ) := by
    exact_mod_cast boolC_posZ (n := n) (k := t - 1) (by omega)
  have hfrac : (n : ℚ) ^ 2 < (boolC n (t - 1) : ℚ) / (t : ℚ) := by
    rw [lt_div_iff₀ htQ]
    exact hchooseZ
  have hle2 : (boolC n (t - 1) : ℚ) / (t : ℚ) ≤
      (delta : ℚ) / (t : ℚ) * (boolC n (t - 1) : ℚ) := by
    have h1 : (1 : ℚ) / (t : ℚ) ≤ (delta : ℚ) / (t : ℚ) :=
      div_le_div_of_nonneg_right hdeltaQ (le_of_lt htQ)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hCpos)
    calc
      (boolC n (t - 1) : ℚ) / (t : ℚ) =
          (1 : ℚ) / (t : ℚ) * (boolC n (t - 1) : ℚ) := by ring
      _ ≤ (delta : ℚ) / (t : ℚ) * (boolC n (t - 1) : ℚ) := h2
  exact lt_of_lt_of_le hfrac hle2

/-- Strict decrease of `phi_q` from `1` up to `s0 - 1`. -/
lemma boolPhiQ_gt_sq_before_ceil {n q s : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) (hs : s < natCeilDiv q n) :
    (n : ℚ) ^ 2 < boolPhiQ q n s := by
  let s0 := natCeilDiv q n
  have hn2 : 2 ≤ n := by omega
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  have hq4 : 4 ≤ q := by omega
  have hs0pos : 1 ≤ s0 := natCeilDiv_pos (by omega : 0 < n) (by omega : 0 < q)
  have hs0le : s0 ≤ q - 2 := natCeilDiv_le_q_sub_two_n hq4 (by omega : 3 ≤ n)
  have hlt_last : n * (s0 - 1) < q := by
    dsimp [s0]
    exact natCeilDiv_pred_mul_lt (a := q) (b := n) (by omega) (by omega)
  have hlast : (n : ℚ) ^ 2 < boolPhiQ q n (s0 - 1) := by
    simpa [s0] using boolPhiQ_last_gt_sq hn hq
  -- `phi_q` is strictly decreasing on `[1, s0 - 1]`, so its minimum there is
  -- at `s0 - 1`; this also dominates `phi_q(0)` since `s0 ≥ 2`.
  have hle : s ≤ s0 - 1 := by omega
  have hanti : boolPhiQ q n (s0 - 1) ≤ boolPhiQ q n s := by
    refine Nat.le_induction (m := s)
      (motive := fun j _ => j ≤ s0 - 1 → boolPhiQ q n j ≤ boolPhiQ q n s)
      (fun _ => le_rfl) ?_ (s0 - 1) hle le_rfl
    intro j hj ih hjs
    apply le_trans ?_ (ih (by omega))
    apply le_of_lt
    apply boolPhiQ_pred_gt (q := q) (n := n) (s := j + 1) hn2 (by omega)
      (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left n (by omega)) hlt_last
  exact lt_of_lt_of_le hlast hanti

/-- Strict increase of `boolBS` below the ceiling. -/
lemma boolBS_lt_succ_of_lt_ceil {n q s : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) (hs : s < natCeilDiv q n) :
    boolBS q n s < boolBS q n (s + 1) := by
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  have hq4 : 4 ≤ q := by omega
  have hs0le : natCeilDiv q n ≤ q - 2 :=
    natCeilDiv_le_q_sub_two_n hq4 (by omega)
  have hsq : s ≤ q - 2 := by omega
  -- Positive increment below the ceiling: `B_{s+1} - B_s = phi_q(s) - n^2 > 0`.
  have hstep := boolBQ_step (q := q) (n := n) (s := s) (by omega) (by omega) hsq
  have hphi := boolPhiQ_gt_sq_before_ceil hn hq hs
  have hpos : boolBQ q n s < boolBQ q n (s + 1) := by
    have hsub : 0 < boolBQ q n (s + 1) - boolBQ q n s := by
      rw [hstep]
      linarith
    linarith
  rw [boolBQ_eq_cast, boolBQ_eq_cast] at hpos
  exact_mod_cast hpos

/-- Strict decrease of `boolBS` from the ceiling up to `q - 2`. -/
lemma boolBS_succ_lt_of_ceil_le {n q s : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q)
    (hs0 : natCeilDiv q n ≤ s) (hs : s ≤ q - 2) :
    boolBS q n (s + 1) < boolBS q n s := by
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  -- Negative increment at and above the ceiling: `phi_q(s) ≤ 0 < n^2`.
  have hneg := boolBQ_step_neg (q := q) (n := n) (s := s) (by omega) (by omega) hs hs0
  rw [boolBQ_eq_cast, boolBQ_eq_cast] at hneg
  exact_mod_cast hneg

/-- Chaining the strict increases up to the ceiling. -/
lemma boolBS_lt_of_lt_of_le_ceil {n q s t : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q)
    (hst : s < t) (ht : t ≤ natCeilDiv q n) :
    boolBS q n s < boolBS q n t := by
  have h1 : s + 1 ≤ t := hst
  refine Nat.le_induction (m := s + 1)
    (motive := fun j _ => j ≤ t → boolBS q n s < boolBS q n j)
    ?base ?step t h1 le_rfl
  · intro _
    have hlt0 : s < natCeilDiv q n := lt_of_lt_of_le hst ht
    have := boolBS_lt_succ_of_lt_ceil (n := n) (q := q) (s := s) hn hq hlt0
    simpa using this
  · intro j hj ih hjt
    apply lt_trans (ih (by omega))
    apply boolBS_lt_succ_of_lt_ceil hn hq
    omega

/-- Chaining the strict decreases from the ceiling. -/
lemma boolBS_lt_of_le_ceil_lt {n q s t : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q)
    (hs : natCeilDiv q n ≤ s) (hst : s < t) (ht : t ≤ q - 1) :
    boolBS q n t < boolBS q n s := by
  have h1 : s + 1 ≤ t := hst
  refine Nat.le_induction (m := s + 1)
    (motive := fun j _ => j ≤ t → boolBS q n j < boolBS q n s)
    ?base ?step t h1 le_rfl
  · intro _
    have := boolBS_succ_lt_of_ceil_le (n := n) (q := q) (s := s) hn hq hs
      (by omega)
    simpa using this
  · intro j hj ih hjt
    apply lt_trans ?_ (ih (by omega))
    apply boolBS_succ_lt_of_ceil_le hn hq (by omega) (by omega)

/-- The ceiling value dominates every `boolBS q n s`, `0 ≤ s ≤ q - 1`. -/
lemma boolBS_le_ceil {n q s : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) (hs : s ≤ q - 1) :
    boolBS q n s ≤ boolBS q n (natCeilDiv q n) := by
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  have hq4 : 4 ≤ q := by omega
  have hs0le : natCeilDiv q n ≤ q - 2 :=
    natCeilDiv_le_q_sub_two_n hq4 (by omega : 3 ≤ n)
  by_cases h : s ≤ natCeilDiv q n
  · by_cases heq : s = natCeilDiv q n
    · rw [heq]
    · have hlt : s < natCeilDiv q n := lt_of_le_of_ne h heq
      exact le_of_lt (boolBS_lt_of_lt_of_le_ceil hn hq hlt le_rfl)
  · have hlt : natCeilDiv q n < s := by omega
    exact le_of_lt (boolBS_lt_of_le_ceil_lt hn hq le_rfl hlt hs)

/-- Equality with the ceiling value happens only at the ceiling index. -/
lemma boolBS_eq_ceil_iff {n q s : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) (hs : s ≤ q - 1) :
    boolBS q n s = boolBS q n (natCeilDiv q n) ↔ s = natCeilDiv q n := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := boolBS_lt_of_lt_of_le_ceil hn hq hlt le_rfl
      linarith
    · have hgt' := boolBS_lt_of_le_ceil_lt hn hq le_rfl hgt hs
      linarith
  · intro h; rw [h]

/-- The exact value of `W(q)` at the ceiling index (core form). -/
theorem boolW_eq_boolBS_ceil_core {n q : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) :
    boolW q n = boolBS q n (natCeilDiv q n) := by
  let s0 := natCeilDiv q n
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  have hq1 : 1 ≤ q := by omega
  have hs0le : s0 ≤ q - 2 :=
    natCeilDiv_le_q_sub_two_n (by omega) (by omega)
  have hs0q : s0 ≤ q := by omega
  -- Upper bound: every `boolWTerm q n k` equals `boolBS q n (q-k)` and is
  -- dominated by the ceiling value.
  apply le_antisymm
  · rw [boolW, dite_eq_left hq1]
    apply Finset.sup'_le
    intro k hk
    obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
    have hval : boolWTerm q n k = boolBS q n (q - k) := by
      have h := boolWTerm_eq_boolBS (q := q) (n := n) (s := q - k) (by omega)
      rwa [show q - (q - k) = k by omega] at h
    rw [hval]
    exact boolBS_le_ceil hn hq (by omega)
  -- Lower bound: the ceiling index `k = q - s0` lies in `[1,q]` and attains
  -- the ceiling value.
  · have hk1 : 1 ≤ q - s0 := by omega
    have hkq : q - s0 ≤ q := by omega
    have hle := le_boolW (q := q) (n := n) (k := q - s0) hq1 hk1 hkq
    have hval : boolWTerm q n (q - s0) = boolBS q n s0 :=
      boolWTerm_eq_boolBS (q := q) (n := n) (s := s0) hs0q
    rwa [hval] at hle

/-- Core form of `lem:boolmaxW`: monotonicity, value and uniqueness. -/
theorem boolmaxW_core {n q : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) :
    let s0 := natCeilDiv q n
    (∀ s, s < s0 → boolBS q n s < boolBS q n (s + 1)) ∧
    (∀ s, s0 ≤ s → s ≤ q - 2 → boolBS q n (s + 1) < boolBS q n s) ∧
    boolW q n = boolBS q n s0 ∧
    (∀ k ∈ Finset.Icc 1 q, boolWTerm q n k = boolW q n → k = q - s0) := by
  intro s0
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq
  have hq4 : 4 ≤ q := by omega
  have hs0le : s0 ≤ q - 2 :=
    natCeilDiv_le_q_sub_two_n hq4 (by omega : 3 ≤ n)
  refine ⟨fun s hs => boolBS_lt_succ_of_lt_ceil hn hq hs,
    fun s hs0 hs => boolBS_succ_lt_of_ceil_le hn hq hs0 hs,
    boolW_eq_boolBS_ceil_core hn hq, ?_⟩
  intro k hk hval
  obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
  have hval' : boolBS q n (q - k) = boolBS q n s0 := by
    have hW := boolW_eq_boolBS_ceil_core hn hq
    have hterm : boolWTerm q n k = boolBS q n (q - k) := by
      have h := boolWTerm_eq_boolBS (q := q) (n := n) (s := q - k) (by omega)
      rwa [show q - (q - k) = k by omega] at h
    rw [← hterm, hval, hW]
  have heq := (boolBS_eq_ceil_iff hn hq (by omega : q - k ≤ q - 1)).1 hval'
  omega

/-- **Lemma `lem:boolmaxW`** (paper form, label 87).  For `m ≥ 4`, `n = m+1`,
`q ≥ m(m-1) - 1` and `s0 = ceil(q/n)`, the sequence `B_s(q)` increases strictly
on `0 ≤ s < s0`, decreases strictly on `s0 ≤ s ≤ q - 2`, and `W(q) = B_{s0}(q)`
is attained uniquely at `k = q - s0`. -/
theorem lem_boolmaxW {m : ℕ} (hm : 4 ≤ m) (q : ℕ) (hq : m * (m - 1) - 1 ≤ q) :
    (∀ s, s < natCeilDiv q (m + 1) →
      boolBS q (m + 1) s < boolBS q (m + 1) (s + 1)) ∧
    (∀ s, natCeilDiv q (m + 1) ≤ s → s ≤ q - 2 →
      boolBS q (m + 1) (s + 1) < boolBS q (m + 1) s) ∧
    boolW q (m + 1) = boolBS q (m + 1) (natCeilDiv q (m + 1)) ∧
    (∀ k ∈ Finset.Icc 1 q, boolWTerm q (m + 1) k = boolW q (m + 1) → k = q - natCeilDiv q (m + 1)) ∧
    (∀ s, s ≤ q - 1 → boolBS q (m + 1) s = boolW q (m + 1) → s = natCeilDiv q (m + 1)) := by
  have hn : 5 ≤ m + 1 := by omega
  have hq' : ((m + 1) - 1) * ((m + 1) - 2) - 1 ≤ q := by
    have e1 : m + 1 - 1 = m := by omega
    have e2 : m + 1 - 2 = m - 1 := by omega
    rw [e1, e2]
    exact hq
  have hc := boolmaxW_core (n := m + 1) (q := q) hn hq'
  have hq11 : 11 ≤ q := q_ge_eleven_of_boolmaxW hn hq'
  have hq4 : 4 ≤ q := by omega
  have hs0le : natCeilDiv q (m + 1) ≤ q - 2 :=
    natCeilDiv_le_q_sub_two_n hq4 (by omega : 3 ≤ m + 1)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
  intro s hs heq
  by_contra hne
  have hmem : q - s ∈ Finset.Icc 1 q := by
    rw [Finset.mem_Icc]
    omega
  have hval : boolWTerm q (m + 1) (q - s) = boolW q (m + 1) := by
    have hterm : boolWTerm q (m + 1) (q - s) = boolBS q (m + 1) s :=
      boolWTerm_eq_boolBS (q := q) (n := m + 1) (s := s) (by omega)
    rw [hterm, heq]
  have hk := hc.2.2.2 (q - s) hmem hval
  omega

/-- Paper-facing value formula for the dependent threshold theorems. -/
theorem boolW_eq_boolBS_ceil {n q : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) - 1 ≤ q) :
    boolW q n = boolBS q n (natCeilDiv q n) :=
  boolW_eq_boolBS_ceil_core hn hq

/-- **`thm:boolthresholdfail`** (unconditional): with the value formula
`lem:boolmaxW` proved, both cases of the threshold failure theorem follow. -/
theorem thm_boolthresholdfail {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) :
    (q % n = 1 → (n : ℤ) ^ 2 ≤ maxBoolF q n - slack q n) ∧
    (q % n ≠ 1 →
      maxBoolF q n - slack q n =
          boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n) ∧
        0 < boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n)) := by
  have hqT : (n - 1) * (n - 2) - 1 ≤ q := by omega
  have hqpred : (n - 1) * (n - 2) - 1 ≤ q - 1 := by omega
  have hW := boolW_eq_boolBS_ceil hn hqT
  have hWpred := boolW_eq_boolBS_ceil (q := q - 1) hn hqpred
  exact thm_boolthresholdfail_from_boolmaxW hn hq hW hWpred

/-- **`cor:boolthresholdgap`** (unconditional): near-threshold gap formula. -/
theorem cor_boolthresholdgap {n i : ℕ} (hn : 5 ≤ n)
    (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    maxBoolF ((n - 1) * (n - 2) + i) n - slack ((n - 1) * (n - 2) + i) n =
        ((n - 1 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i - 1) (n - 2) : ℤ) -
          ((n - 2 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i) (n - 2) : ℤ) ∧
      0 < ((n - 1 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i - 1) (n - 2) : ℤ) -
          ((n - 2 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i) (n - 2) : ℤ) := by
  have hqT : (n - 1) * (n - 2) - 1 ≤ (n - 1) * (n - 2) + i := by omega
  have hqpred : (n - 1) * (n - 2) - 1 ≤ (n - 1) * (n - 2) + i - 1 := by omega
  have hW := boolW_eq_boolBS_ceil hn hqT
  have hWpred := boolW_eq_boolBS_ceil (q := (n - 1) * (n - 2) + i - 1) hn hqpred
  exact cor_boolthresholdgap_from_boolmaxW hn hi1 hi3 hW hWpred

#check @NumericalSemigroup.Paper12BoolClassM.lem_boolmaxW
#check @NumericalSemigroup.Paper12BoolClassM.thm_boolthresholdfail
#check @NumericalSemigroup.Paper12BoolClassM.cor_boolthresholdgap
#check @NumericalSemigroup.Paper12BoolClassM.boolmaxW_core
#check @NumericalSemigroup.Paper12BoolClassM.boolW_eq_boolBS_ceil

#print axioms NumericalSemigroup.Paper12BoolClassM.lem_boolmaxW
#print axioms NumericalSemigroup.Paper12BoolClassM.boolmaxW_core
#print axioms NumericalSemigroup.Paper12BoolClassM.boolW_eq_boolBS_ceil
#print axioms NumericalSemigroup.Paper12BoolClassM.thm_boolthresholdfail
#print axioms NumericalSemigroup.Paper12BoolClassM.cor_boolthresholdgap

end
end NumericalSemigroup.Paper12BoolClassM
