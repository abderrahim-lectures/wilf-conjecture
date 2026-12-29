import NumericalSemigroup.Paper12Boolean

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12BoolClassM

open Paper12

noncomputable section

/-- Ceiling division for a positive natural divisor. -/
def natCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The summand `A_s(q)=s*C(q-s+n-2,n-2)` from `lem:boolmaxM`. -/
def boolAS (q n s : ℕ) : ℤ :=
  (s : ℤ) * (Nat.choose (q - s + n - 2) (n - 2) : ℤ)

/-- Rational form of `boolAS`, used for the exact difference formula. -/
def boolASQ (q n s : ℕ) : ℚ :=
  (s : ℚ) * (Nat.choose (q - s + n - 2) (n - 2) : ℚ)

/-- The summand `B_s(q)=s*(c_(q-s)-n^2)` used in `lem:boolmaxW`. -/
def boolBS (q n s : ℕ) : ℤ :=
  (s : ℤ) * (boolC n (q - s) - (n : ℤ) ^ 2)

lemma natCeilDiv_mul_ge {a b : ℕ} (hb : 0 < b) : a ≤ b * natCeilDiv a b := by
  unfold natCeilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  omega

lemma natCeilDiv_pred_mul_lt {a b : ℕ} (hb : 0 < b) (ha : 0 < a) :
    b * (natCeilDiv a b - 1) < a := by
  unfold natCeilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  by_cases hz : (a + b - 1) / b = 0
  · rw [hz] at h
    omega
  · have hr : 1 ≤ (a + b - 1) / b := Nat.pos_of_ne_zero hz
    have hmul : b * ((a + b - 1) / b - 1) + b = b * ((a + b - 1) / b) := by
      rw [Nat.mul_sub_left_distrib]
      simp only [mul_one]
      exact Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left b hr)
    omega

lemma natCeilDiv_pos {a b : ℕ} (hb : 0 < b) (ha : 0 < a) : 0 < natCeilDiv a b := by
  by_contra h
  have hz : natCeilDiv a b = 0 := by omega
  have hge := natCeilDiv_mul_ge (a := a) hb
  rw [hz] at hge
  simp at hge
  omega

lemma natCeilDiv_le_iff {a b s : ℕ} (hb : 0 < b) :
    natCeilDiv a b ≤ s ↔ a ≤ b * s := by
  rw [Nat.mul_comm b s]
  unfold natCeilDiv
  rw [Nat.div_le_iff_le_mul hb]
  omega

lemma natCeilDiv_eq_iff {a b s : ℕ} (hb : 0 < b) (ha : 0 < a) :
    natCeilDiv a b = s ↔ b * (s - 1) < a ∧ a ≤ b * s := by
  constructor
  · intro h
    rw [← h]
    exact ⟨natCeilDiv_pred_mul_lt hb ha, natCeilDiv_mul_ge hb⟩
  · rintro ⟨hlo, hhi⟩
    have hle : natCeilDiv a b ≤ s := (natCeilDiv_le_iff hb).2 hhi
    have hnle : ¬ natCeilDiv a b ≤ s - 1 := by
      rw [natCeilDiv_le_iff hb]
      exact not_le_of_gt hlo
    omega

lemma natCeilDiv_pred_eq_of_mod_ne_one {q n : ℕ} (hn : 5 ≤ n)
    (hq : 1 < q) (hmod : q % n ≠ 1) :
    natCeilDiv (q - 1) n = natCeilDiv q n := by
  have hs : 0 < natCeilDiv q n := natCeilDiv_pos (by omega) (by omega)
  have hb := (natCeilDiv_eq_iff (a := q) (b := n) (s := natCeilDiv q n)
    (by omega) (by omega)).1 rfl
  apply (natCeilDiv_eq_iff (a := q - 1) (b := n) (s := natCeilDiv q n)
    (by omega) (by omega)).2
  refine ⟨?_, by omega⟩
  by_contra hnot
  have hqval : q = n * (natCeilDiv q n - 1) + 1 := by omega
  have hqmod : q % n = 1 := by
    rw [hqval, Nat.add_mod, Nat.mul_mod_right]
    simp only [zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  exact hmod hqmod

lemma boolAS_eq_mul_boolD {q n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ q) :
    boolAS q n s = (s : ℤ) * boolD n (q - s) := by
  unfold boolAS boolD
  have harg : n + (q - s) - 2 = q - s + n - 2 := by omega
  rw [harg]
  have hle : q - s ≤ q - s + n - 2 := by omega
  have hsymm := Nat.choose_symm hle
  have hsub : q - s + n - 2 - (q - s) = n - 2 := by omega
  rw [hsub] at hsymm
  rw [hsymm]

lemma boolASQ_eq_cast {q n s : ℕ} : boolASQ q n s = (boolAS q n s : ℚ) := by
  unfold boolASQ boolAS
  norm_num

lemma boolD_step_reverseQ {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (t : ℚ) * (Nat.choose (n + t - 2) t : ℚ) =
      ((n : ℚ) + (t : ℚ) - 2) *
        (Nat.choose (n + (t - 1) - 2) (t - 1) : ℚ) := by
  have h := boolD_relQ (n := n) (j := t - 1) hn
  rw [show t - 1 + 1 = t by omega] at h
  have hcast : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at h
  convert h using 1 <;> push_cast <;> ring

/-- The exact rational difference formula in `lem:boolmaxM`. -/
theorem boolASQ_step {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n) (hs : s ≤ q - 3) :
    boolASQ q n (s + 1) - boolASQ q n s =
      (Nat.choose (q - s + n - 2) (n - 2) : ℚ) *
        ((q : ℚ) - (s : ℚ) * ((n : ℚ) - 1)) /
          (((q - s : ℕ) : ℚ) + (n : ℚ) - 2) := by
  have hsq : s + 1 ≤ q := by omega
  have ht : 1 ≤ q - s := by omega
  have hsub : q - (s + 1) = q - s - 1 := by omega
  have hrec := boolD_step_reverseQ (n := n) (t := q - s) (by omega) ht
  have hargsymm := Nat.choose_symm (show q - s ≤ q - s + n - 2 by omega)
  have hsubarg : q - s + n - 2 - (q - s) = n - 2 := by omega
  rw [hsubarg] at hargsymm
  have hargsymm_prev := Nat.choose_symm
    (show q - s - 1 ≤ q - s - 1 + n - 2 by omega)
  have hsubarg_prev : q - s - 1 + n - 2 - (q - s - 1) = n - 2 := by omega
  rw [hsubarg_prev] at hargsymm_prev
  have hprevarg : n + (q - s - 1) - 2 = q - s - 1 + n - 2 := by omega
  rw [hprevarg, ← hargsymm_prev] at hrec
  have hcurarg : n + (q - s) - 2 = q - s + n - 2 := by omega
  rw [hcurarg, ← hargsymm] at hrec
  have hden : (((q - s : ℕ) : ℚ) + (n : ℚ) - 2) ≠ 0 := by
    have htQ : (1 : ℚ) ≤ ((q - s : ℕ) : ℚ) := by exact_mod_cast ht
    have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hqs : ((q - s : ℕ) : ℚ) = (q : ℚ) - (s : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  unfold boolASQ
  rw [hsub]
  field_simp [hden]
  rw [hqs] at hrec ⊢
  push_cast at hrec ⊢
  linear_combination -((s : ℚ) + 1) * hrec

lemma boolAS_choose_posQ {q n s : ℕ} (hn : 2 ≤ n) :
    (0 : ℚ) < (Nat.choose (q - s + n - 2) (n - 2) : ℚ) := by
  exact_mod_cast Nat.choose_pos (show n - 2 ≤ q - s + n - 2 by omega)

lemma boolAS_lt_succ {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s ≤ q - 3) (hsm : s * (n - 1) < q) :
    boolAS q n s < boolAS q n (s + 1) := by
  have hstep := boolASQ_step hq hn hs
  have hD := boolAS_choose_posQ (q := q) (n := n) (s := s) (by omega)
  have ht : 1 ≤ q - s := by omega
  have htQ : (1 : ℚ) ≤ ((q - s : ℕ) : ℚ) := by exact_mod_cast ht
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hden : (0 : ℚ) < ((q - s : ℕ) : ℚ) + (n : ℚ) - 2 := by linarith
  have hsmQ : (s : ℚ) * ((n - 1 : ℕ) : ℚ) < (q : ℚ) := by exact_mod_cast hsm
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hsmQ
  have hnum : (0 : ℚ) < (q : ℚ) - (s : ℚ) * ((n : ℚ) - 1) := by linarith
  have hpos : (0 : ℚ) < boolASQ q n (s + 1) - boolASQ q n s := by
    rw [hstep]
    exact div_pos (mul_pos hD hnum) hden
  rw [boolASQ_eq_cast, boolASQ_eq_cast] at hpos
  exact_mod_cast (show (boolAS q n s : ℚ) < (boolAS q n (s + 1) : ℚ) by linarith)

lemma boolAS_succ_le {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s ≤ q - 3) (hsm : q ≤ s * (n - 1)) :
    boolAS q n (s + 1) ≤ boolAS q n s := by
  have hstep := boolASQ_step hq hn hs
  have hD := boolAS_choose_posQ (q := q) (n := n) (s := s) (by omega)
  have ht : 1 ≤ q - s := by omega
  have htQ : (1 : ℚ) ≤ ((q - s : ℕ) : ℚ) := by exact_mod_cast ht
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hden : (0 : ℚ) < ((q - s : ℕ) : ℚ) + (n : ℚ) - 2 := by linarith
  have hsmQ : (q : ℚ) ≤ (s : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hsm
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hsmQ
  have hnum : (q : ℚ) - (s : ℚ) * ((n : ℚ) - 1) ≤ 0 := by linarith
  have hnonpos : boolASQ q n (s + 1) - boolASQ q n s ≤ 0 := by
    rw [hstep]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD) hnum)
      (le_of_lt hden)
  rw [boolASQ_eq_cast, boolASQ_eq_cast] at hnonpos
  exact_mod_cast (show (boolAS q n (s + 1) : ℚ) ≤ (boolAS q n s : ℚ) by linarith)

lemma natCeilDiv_le_q_sub_two {q n : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n) :
    natCeilDiv q (n - 1) ≤ q - 2 := by
  have hm : 0 < n - 1 := by omega
  have hpred := natCeilDiv_pred_mul_lt (a := q) hm (by omega)
  by_contra hnot
  push Not at hnot
  have hr : q - 1 ≤ natCeilDiv q (n - 1) := by omega
  have hchain : q < q := by
    calc
      q ≤ 2 * (q - 2) := by omega
      _ ≤ (n - 1) * (q - 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (n - 1) * (natCeilDiv q (n - 1) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ < q := hpred
  exact (lt_irrefl q) hchain

lemma boolAS_le_ceil {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s ≤ q - 2) : boolAS q n s ≤ boolAS q n (natCeilDiv q (n - 1)) := by
  have hm : 0 < n - 1 := by omega
  have hr0 : 0 < natCeilDiv q (n - 1) := natCeilDiv_pos hm (by omega)
  have hrle : natCeilDiv q (n - 1) ≤ q - 2 := natCeilDiv_le_q_sub_two hq hn
  by_cases hsr : s ≤ natCeilDiv q (n - 1)
  · refine Nat.le_induction (m := s)
      (motive := fun t _ => t ≤ natCeilDiv q (n - 1) → boolAS q n s ≤ boolAS q n t)
      (fun _ => le_rfl) ?_ (natCeilDiv q (n - 1)) hsr le_rfl
    intro t ht ih htr
    apply le_trans (ih (by omega))
    apply le_of_lt
    apply boolAS_lt_succ hq hn (by omega)
    have htle : t ≤ natCeilDiv q (n - 1) - 1 := by omega
    have hpred := natCeilDiv_pred_mul_lt (a := q) hm (by omega)
    have hmul : t * (n - 1) ≤ (n - 1) * (natCeilDiv q (n - 1) - 1) := by
      calc
        t * (n - 1) ≤ (natCeilDiv q (n - 1) - 1) * (n - 1) :=
          Nat.mul_le_mul_right _ htle
        _ = (n - 1) * (natCeilDiv q (n - 1) - 1) := Nat.mul_comm _ _
    exact lt_of_le_of_lt hmul hpred
  · have hrs : natCeilDiv q (n - 1) ≤ s := by omega
    refine Nat.le_induction (m := natCeilDiv q (n - 1))
      (motive := fun t _ => t ≤ s → boolAS q n t ≤ boolAS q n (natCeilDiv q (n - 1)))
      (fun _ => le_rfl) ?_ s hrs le_rfl
    intro t ht ih hts
    apply le_trans ?_ (ih (by omega))
    apply boolAS_succ_le hq hn (by omega)
    have hge := natCeilDiv_mul_ge (a := q) hm
    have hmul : (n - 1) * natCeilDiv q (n - 1) ≤ t * (n - 1) := by
      rw [Nat.mul_comm (n - 1) (natCeilDiv q (n - 1))]
      exact Nat.mul_le_mul_right _ ht
    exact le_trans hge hmul

lemma boolMTerm_eq_boolAS {q n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    boolMTerm q n k = boolAS q n (q - k) := by
  rw [boolAS_eq_mul_boolD hn (by omega)]
  unfold boolMTerm
  rw [show q - (q - k) = k by omega, Nat.cast_sub hkq]

lemma boolM_eq_boolAS_ceil {q n : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n) :
    boolM q n = boolAS q n (natCeilDiv q (n - 1)) := by
  have hr0 : 0 < natCeilDiv q (n - 1) := natCeilDiv_pos (by omega) (by omega)
  have hrle : natCeilDiv q (n - 1) ≤ q - 2 := natCeilDiv_le_q_sub_two hq hn
  apply le_antisymm
  · obtain ⟨k, hk, hval⟩ := exists_boolMTerm_eq (q := q) (n := n) (by omega)
    have hk' := Finset.mem_Icc.mp hk
    rw [← hval, boolMTerm_eq_boolAS (by omega) hk'.1 hk'.2]
    exact boolAS_le_ceil hq hn (by omega)
  · have hle := le_boolM (q := q) (n := n) (k := q - natCeilDiv q (n - 1))
      (by omega) (by omega) (by omega)
    rw [boolMTerm_eq_boolAS (by omega) (by omega) (by omega),
      show q - (q - natCeilDiv q (n - 1)) = natCeilDiv q (n - 1) by omega] at hle
    exact hle

lemma boolAS_succ_lt {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s ≤ q - 3) (hsm : q < s * (n - 1)) :
    boolAS q n (s + 1) < boolAS q n s := by
  have hstep := boolASQ_step hq hn hs
  have hD := boolAS_choose_posQ (q := q) (n := n) (s := s) (by omega)
  have ht : 1 ≤ q - s := by omega
  have htQ : (1 : ℚ) ≤ ((q - s : ℕ) : ℚ) := by exact_mod_cast ht
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hden : (0 : ℚ) < ((q - s : ℕ) : ℚ) + (n : ℚ) - 2 := by linarith
  have hsmQ : (q : ℚ) < (s : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hsm
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hsmQ
  have hnum : (q : ℚ) - (s : ℚ) * ((n : ℚ) - 1) < 0 := by linarith
  have hneg : boolASQ q n (s + 1) - boolASQ q n s < 0 := by
    rw [hstep]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hnum) hden
  rw [boolASQ_eq_cast, boolASQ_eq_cast] at hneg
  exact_mod_cast (show (boolAS q n (s + 1) : ℚ) < (boolAS q n s : ℚ) by linarith)

lemma boolAS_le_upto_ceil {q n s t : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hst : s ≤ t) (ht : t ≤ natCeilDiv q (n - 1)) :
    boolAS q n s ≤ boolAS q n t := by
  have hm : 0 < n - 1 := by omega
  have hrle : natCeilDiv q (n - 1) ≤ q - 2 := natCeilDiv_le_q_sub_two hq hn
  refine Nat.le_induction (m := s)
    (motive := fun j _ => j ≤ t → boolAS q n s ≤ boolAS q n j)
    (fun _ => le_rfl) ?_ t hst le_rfl
  intro j hj ih hjt
  apply le_trans (ih (by omega))
  apply le_of_lt
  apply boolAS_lt_succ hq hn (by omega)
  have hjle : j ≤ natCeilDiv q (n - 1) - 1 := by omega
  have hpred := natCeilDiv_pred_mul_lt (a := q) hm (by omega)
  have hmul : j * (n - 1) ≤ (n - 1) * (natCeilDiv q (n - 1) - 1) := by
    calc
      j * (n - 1) ≤ (natCeilDiv q (n - 1) - 1) * (n - 1) :=
        Nat.mul_le_mul_right _ hjle
      _ = (n - 1) * (natCeilDiv q (n - 1) - 1) := Nat.mul_comm _ _
  exact lt_of_le_of_lt hmul hpred

lemma boolAS_lt_ceil_of_lt {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s < natCeilDiv q (n - 1)) :
    boolAS q n s < boolAS q n (natCeilDiv q (n - 1)) := by
  have hm : 0 < n - 1 := by omega
  have hr0 : 0 < natCeilDiv q (n - 1) := natCeilDiv_pos hm (by omega)
  have hrle : natCeilDiv q (n - 1) ≤ q - 2 := natCeilDiv_le_q_sub_two hq hn
  have hpre : boolAS q n s ≤ boolAS q n (natCeilDiv q (n - 1) - 1) :=
    boolAS_le_upto_ceil hq hn (by omega) (by omega)
  have hlast : boolAS q n (natCeilDiv q (n - 1) - 1) <
      boolAS q n (natCeilDiv q (n - 1)) := by
    have h := boolAS_lt_succ (q := q) (n := n)
      (s := natCeilDiv q (n - 1) - 1) hq hn (by omega) (by
        have hpred := natCeilDiv_pred_mul_lt (a := q) hm (by omega)
        simpa [Nat.mul_comm] using hpred)
    rwa [show natCeilDiv q (n - 1) - 1 + 1 = natCeilDiv q (n - 1) by omega] at h
  exact lt_of_le_of_lt hpre hlast

lemma boolWTerm_eq_boolBS {q n s : ℕ} (hs : s ≤ q) :
    boolWTerm q n (q - s) = boolBS q n s := by
  unfold boolWTerm boolBS
  rw [Nat.cast_sub hs]
  ring

lemma boolC_boolD_rel_int {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ((n - 1 : ℕ) : ℤ) * boolC n k =
      ((n + k - 1 : ℕ) : ℤ) * boolD n k := by
  have h := Nat.choose_mul_succ_eq (n + k - 2) k
  have hN : n + k - 2 + 1 = n + k - 1 := by omega
  have hsub : n + k - 1 - k = n - 1 := by omega
  rw [hN, hsub] at h
  have hZ : (Nat.choose (n + k - 2) k : ℤ) * ((n + k - 1 : ℕ) : ℤ) =
      (Nat.choose (n + k - 1) k : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  unfold boolC boolD
  linear_combination -hZ

lemma boolC_eq_mul_boolD_mul_index {n a : ℕ} (hn : 5 ≤ n) (ha : 1 ≤ a) :
    boolC n ((n - 1) * a) = ((a + 1 : ℕ) : ℤ) * boolD n ((n - 1) * a) := by
  have hrel := boolC_boolD_rel_int (n := n) (k := (n - 1) * a)
    (by omega) (Nat.mul_pos (by omega) ha)
  have hcoef : n + (n - 1) * a - 1 = (n - 1) * (a + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hcoef] at hrel
  have hmZ : ((n - 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  apply mul_left_cancel₀ hmZ
  push_cast at hrel ⊢
  linear_combination hrel

lemma boolW_sub_pred_eq_AS_of_same {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s ≤ q - 2)
    (hW : boolW q n = boolBS q n s)
    (hWpred : boolW (q - 1) n = boolBS (q - 1) n s) :
    boolW q n - boolW (q - 1) n = boolAS q n s := by
  rw [hW, hWpred, boolAS_eq_mul_boolD (by omega) (by omega)]
  have hidx : q - 1 - s = q - s - 1 := by omega
  unfold boolBS
  rw [hidx]
  have hC := boolC_sub_pred (n := n) (k := q - s) (by omega) (by omega)
  linear_combination (s : ℤ) * hC

lemma maxBoolF_sub_slack_eq_boolM {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    maxBoolF q n - slack q n = boolM q n - (boolW q n - boolW (q - 1) n) := by
  rw [maxBoolF_eq_boolM_sub hq hn, slack_eq_boolW_sub hq hn]
  ring

lemma maxBoolF_sub_slack_eq_ceil {q n : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n) :
    maxBoolF q n - slack q n = boolAS q n (natCeilDiv q (n - 1)) -
      (boolW q n - boolW (q - 1) n) := by
  rw [maxBoolF_sub_slack_eq_boolM hq (by omega), boolM_eq_boolAS_ceil hq hn]

lemma maxBoolF_sub_slack_eq_AS_sub {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hW : boolW q n - boolW (q - 1) n = boolAS q n s) :
    maxBoolF q n - slack q n =
      boolAS q n (natCeilDiv q (n - 1)) - boolAS q n s := by
  rw [maxBoolF_sub_slack_eq_ceil hq hn, hW]

lemma n_sq_le_maxBoolF_sub_slack_of_wdiff {q n s : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n)
    (hs : s ≤ q - 2)
    (hW : boolW q n - boolW (q - 1) n = boolAS q n s - (n : ℤ) ^ 2) :
    (n : ℤ) ^ 2 ≤ maxBoolF q n - slack q n := by
  rw [maxBoolF_sub_slack_eq_ceil hq hn, hW]
  have hle := boolAS_le_ceil (q := q) (n := n) (s := s) hq hn hs
  linarith

lemma natCeilDiv_near_threshold {n i : ℕ} (hn : 5 ≤ n) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    natCeilDiv ((n - 1) * (n - 2) + i) (n - 1) = n - 1 := by
  have hmul : (n - 1) * (n - 2) + (n - 1) = (n - 1) * (n - 1) := by
    calc
      (n - 1) * (n - 2) + (n - 1) = (n - 1) * ((n - 2) + 1) :=
        (Nat.mul_succ _ _).symm
      _ = (n - 1) * (n - 1) := by congr 1; omega
  have hpos : 1 ≤ (n - 1) * (n - 2) + i + (n - 1) := by omega
  have hN : (n - 1) * (n - 2) + i + (n - 1) - 1 + 1 =
      (n - 1) * (n - 1) + i := by
    rw [Nat.sub_add_cancel hpos]
    calc
      (n - 1) * (n - 2) + i + (n - 1) =
          ((n - 1) * (n - 2) + (n - 1)) + i := by omega
      _ = (n - 1) * (n - 1) + i := by rw [hmul]
  unfold natCeilDiv
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

lemma near_threshold_q_bounds {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) : 4 ≤ q ∧ n - 1 ≤ q ∧ n + 1 ≤ q := by
  have hle1 : n - 1 ≤ (n - 1) * (n - 2) := by
    have h := Nat.mul_le_mul_left (n - 1) (show 1 ≤ n - 2 by omega)
    simpa using h
  have hle2 : n ≤ (n - 1) * (n - 2) := by
    calc
      n ≤ 3 * (n - 1) := by omega
      _ = (n - 1) * 3 := Nat.mul_comm _ _
      _ ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_left _ (by omega)
  omega

lemma boolAS_near_threshold_gap {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) :
    boolAS q n (n - 1) - boolAS q n (n - 2) =
      ((n - 1 : ℕ) : ℤ) * (Nat.choose (q - 1) (n - 2) : ℤ) -
        ((n - 2 : ℕ) : ℤ) * (Nat.choose q (n - 2) : ℤ) := by
  have hb := near_threshold_q_bounds hn hq
  unfold boolAS
  rw [show q - (n - 1) + n - 2 = q - 1 by omega,
    show q - (n - 2) + n - 2 = q by omega]

lemma boolAS_near_threshold_gap_pos {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) :
    0 < ((n - 1 : ℕ) : ℤ) * (Nat.choose (q - 1) (n - 2) : ℤ) -
      ((n - 2 : ℕ) : ℤ) * (Nat.choose q (n - 2) : ℤ) := by
  have hb := near_threshold_q_bounds hn hq
  have hstep : boolAS q n (n - 2) < boolAS q n (n - 1) := by
    have h := boolAS_lt_succ (q := q) (n := n) (s := n - 2)
      hb.1 (by omega) (by omega) (by simpa [Nat.mul_comm] using hq)
    rwa [show n - 2 + 1 = n - 1 by omega] at h
  rw [← boolAS_near_threshold_gap hn hq]
  linarith

lemma natCeilDiv_near_threshold_n {n i : ℕ} (hn : 5 ≤ n) (hi3 : i ≤ 3) :
    natCeilDiv ((n - 1) * (n - 2) + i) n = n - 2 := by
  have hT : (n - 1) * (n - 2) + (n - 2) = n * (n - 2) := by
    calc
      (n - 1) * (n - 2) + (n - 2) = ((n - 1) + 1) * (n - 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = n * (n - 2) := by congr 1; omega
  have hN : (n - 1) * (n - 2) + i + n - 1 = n * (n - 2) + (i + 1) := by
    omega
  unfold natCeilDiv
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm (n - 2) n]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n - 2) n]
    omega

lemma natCeilDiv_mono_denominator {q n : ℕ} (hn : 5 ≤ n) (hq : 0 < q) :
    natCeilDiv q n ≤ natCeilDiv q (n - 1) := by
  by_contra hnot
  have hr : natCeilDiv q (n - 1) < natCeilDiv q n := by omega
  have hs0 : 0 < natCeilDiv q n := natCeilDiv_pos (by omega) hq
  have hpred := natCeilDiv_pred_mul_lt (a := q) (b := n) (by omega) hq
  have hge := natCeilDiv_mul_ge (a := q) (b := n - 1) (by omega)
  have hle : natCeilDiv q (n - 1) ≤ natCeilDiv q n - 1 := by omega
  have hfalse : q < q := by
    calc
      q ≤ (n - 1) * natCeilDiv q (n - 1) := hge
      _ ≤ (n - 1) * (natCeilDiv q n - 1) := Nat.mul_le_mul_left _ hle
      _ ≤ n * (natCeilDiv q n - 1) := Nat.mul_le_mul_right _ (by omega)
      _ < q := hpred
  exact (lt_irrefl q) hfalse

lemma threshold_T_eq {n : ℕ} (hn : 5 ≤ n) :
    (n - 1) * (n - 2) = (n - 3) * n + 2 := by
  calc
    (n - 1) * (n - 2) = ((n - 3) + 2) * ((n - 3) + 1) := by
      congr 1 <;> omega
    _ = (n - 3) * ((n - 3) + 3) + 2 := by ring
    _ = (n - 3) * n + 2 := by congr 2; omega

lemma natCeilDiv_eq_mod_one_of_threshold {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q)
    (heq : natCeilDiv q n = natCeilDiv q (n - 1)) : q % n = 1 := by
  have hq0 : 0 < q := by omega
  have hs0 : 0 < natCeilDiv q n := natCeilDiv_pos (by omega) hq0
  have hge := natCeilDiv_mul_ge (a := q) (b := n - 1) (by omega)
  rw [← heq] at hge
  have hpred := natCeilDiv_pred_mul_lt (a := q) (b := n) (by omega) hq0
  have hs_lt : natCeilDiv q n < n := by
    by_contra hnot
    have hns : n ≤ natCeilDiv q n := by omega
    have hcomp : (n - 1) * natCeilDiv q n ≤ n * (natCeilDiv q n - 1) := by
      calc
        (n - 1) * natCeilDiv q n = n * natCeilDiv q n - natCeilDiv q n := by
          rw [Nat.sub_mul, Nat.one_mul]
        _ ≤ n * natCeilDiv q n - n := Nat.sub_le_sub_left hns _
        _ = n * (natCeilDiv q n - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : q < q := lt_of_le_of_lt (hge.trans hcomp) hpred
    exact (lt_irrefl q) this
  have hs_lower : n - 2 ≤ natCeilDiv q n := by
    by_contra hnot
    have hs : natCeilDiv q n ≤ n - 3 := by omega
    have hle : (n - 1) * natCeilDiv q n ≤ (n - 1) * (n - 3) :=
      Nat.mul_le_mul_left _ hs
    have hlt : (n - 1) * (n - 3) < (n - 1) * (n - 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hs_cases : natCeilDiv q n = n - 2 ∨ natCeilDiv q n = n - 1 := by omega
  rcases hs_cases with hs | hs
  · rw [hs] at hge
    omega
  · have hqlo : n * (n - 2) < q := by
      rw [hs, show n - 1 - 1 = n - 2 by omega] at hpred
      exact hpred
    have hqhi : q ≤ n * (n - 2) + 1 := by
      rw [hs] at hge
      calc
        q ≤ (n - 1) * (n - 1) := hge
        _ = n * (n - 2) + 1 := by
          calc
            (n - 1) * (n - 1) = ((n - 2) + 1) * ((n - 2) + 1) := by congr 1 <;> omega
            _ = ((n - 2) + 2) * (n - 2) + 1 := by ring
            _ = n * (n - 2) + 1 := by congr 2; omega
    have hqval : q = n * (n - 2) + 1 := by omega
    rw [hqval, Nat.add_mod, Nat.mul_mod_right]
    simp only [zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)

lemma threshold_mod_one_data {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) (hmod : q % n = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ q = n * a + 1 ∧
      natCeilDiv q n = a + 1 ∧ natCeilDiv (q - 1) n = a := by
  let a := q / n
  have hdiv : n * (q / n) + q % n = q := by
    simpa [Nat.mul_comm] using Nat.div_add_mod q n
  rw [hmod] at hdiv
  have hqval : q = n * a + 1 := by dsimp [a]; omega
  have hb := near_threshold_q_bounds hn hq
  have ha : 1 ≤ a := by
    by_contra hnot
    have ha0 : a = 0 := Nat.eq_zero_of_not_pos (show ¬ 0 < a from hnot)
    rw [ha0] at hqval
    simp at hqval
    omega
  have hceil : natCeilDiv q n = a + 1 := by
    apply (natCeilDiv_eq_iff (a := q) (b := n) (s := a + 1)
      (by omega) (by omega)).2
    constructor
    · simp only [Nat.add_sub_cancel]
      omega
    · rw [hqval, Nat.mul_add, Nat.mul_one]
      omega
  have hceilpred : natCeilDiv (q - 1) n = a := by
    apply (natCeilDiv_eq_iff (a := q - 1) (b := n) (s := a)
      (by omega) (by omega)).2
    constructor
    · have hlt : n * (a - 1) < n * a :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    · omega
  exact ⟨a, ha, hqval, hceil, hceilpred⟩

lemma boolW_sub_pred_eq_AS_sub_sq_of_mod_one {q n a : ℕ} (hn : 5 ≤ n)
    (ha : 1 ≤ a) (hqval : q = n * a + 1)
    (hceil : natCeilDiv q n = a + 1) (hceilpred : natCeilDiv (q - 1) n = a)
    (hW : boolW q n = boolBS q n (natCeilDiv q n))
    (hWpred : boolW (q - 1) n = boolBS (q - 1) n (natCeilDiv (q - 1) n)) :
    boolW q n - boolW (q - 1) n = boolAS q n (a + 1) - (n : ℤ) ^ 2 := by
  rw [hceil] at hW
  rw [hceilpred] at hWpred
  have hprod : (n - 1) * a = n * a - a := by rw [Nat.sub_mul, Nat.one_mul]
  have hqidx : q - (a + 1) = (n - 1) * a := by omega
  have hpidx : q - 1 - a = (n - 1) * a := by omega
  have hna : a ≤ n * a := by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ n by omega)
  rw [hW, hWpred, boolAS_eq_mul_boolD (by omega) (by omega)]
  unfold boolBS
  rw [hqidx, hpidx, boolC_eq_mul_boolD_mul_index hn ha]
  push_cast
  ring

lemma natCeilDiv_lt_of_threshold_of_mod_ne_one {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) (hmod : q % n ≠ 1) :
    natCeilDiv q n < natCeilDiv q (n - 1) := by
  have hle := natCeilDiv_mono_denominator (q := q) hn (by omega)
  have hne : natCeilDiv q n ≠ natCeilDiv q (n - 1) := by
    intro heq
    exact hmod (natCeilDiv_eq_mod_one_of_threshold hn hq heq)
  omega

lemma boolAS_gap_pos_of_threshold_mod_ne_one {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) (hmod : q % n ≠ 1) :
    0 < boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n) := by
  have hlt := natCeilDiv_lt_of_threshold_of_mod_ne_one hn hq hmod
  have hpeak := boolAS_lt_ceil_of_lt (q := q) (n := n) (s := natCeilDiv q n)
    (near_threshold_q_bounds hn hq).1 (by omega) hlt
  linarith

/-- Non-residue part of `thm:boolthresholdfail`, with the two `boolmaxW`
value formulas made explicit as hypotheses. -/
theorem thm_boolthresholdfail_from_boolmaxW_nonres {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q) (hmod : q % n ≠ 1)
    (hW : boolW q n = boolBS q n (natCeilDiv q n))
    (hWpred : boolW (q - 1) n = boolBS (q - 1) n (natCeilDiv (q - 1) n)) :
    maxBoolF q n - slack q n =
        boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n) ∧
      0 < boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n) := by
  have hb := near_threshold_q_bounds hn hq
  have hs0le : natCeilDiv q n ≤ q - 2 := by
    have h := natCeilDiv_le_q_sub_two (q := q) (n := n + 1) (by omega) (by omega)
    simpa using h
  have hpidx := natCeilDiv_pred_eq_of_mod_ne_one hn (by omega) hmod
  rw [hpidx] at hWpred
  have hWdiff := boolW_sub_pred_eq_AS_of_same (q := q) (n := n)
    (s := natCeilDiv q n) hb.1 (by omega) hs0le hW hWpred
  exact ⟨maxBoolF_sub_slack_eq_AS_sub hb.1 (by omega) hWdiff,
    boolAS_gap_pos_of_threshold_mod_ne_one hn hq hmod⟩

/-- **`thm:boolthresholdfail`**, with precisely the two `boolmaxW` value
formulas needed from the parallel maximizer development as hypotheses. -/
theorem thm_boolthresholdfail_from_boolmaxW {q n : ℕ} (hn : 5 ≤ n)
    (hq : (n - 1) * (n - 2) < q)
    (hW : boolW q n = boolBS q n (natCeilDiv q n))
    (hWpred : boolW (q - 1) n = boolBS (q - 1) n (natCeilDiv (q - 1) n)) :
    (q % n = 1 → (n : ℤ) ^ 2 ≤ maxBoolF q n - slack q n) ∧
    (q % n ≠ 1 →
      maxBoolF q n - slack q n =
          boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n) ∧
        0 < boolAS q n (natCeilDiv q (n - 1)) - boolAS q n (natCeilDiv q n)) := by
  constructor
  · intro hmod
    obtain ⟨a, ha, hqval, hceil, hceilpred⟩ := threshold_mod_one_data hn hq hmod
    have hWdiff := boolW_sub_pred_eq_AS_sub_sq_of_mod_one hn ha hqval hceil hceilpred hW hWpred
    have hna : 5 * a ≤ n * a := Nat.mul_le_mul_right _ hn
    have hs : a + 1 ≤ q - 2 := by omega
    exact n_sq_le_maxBoolF_sub_slack_of_wdiff (q := q) (n := n) (s := a + 1)
      (near_threshold_q_bounds hn hq).1 (by omega) hs hWdiff
  · intro hmod
    exact thm_boolthresholdfail_from_boolmaxW_nonres hn hq hmod hW hWpred

/-- Near-threshold gap formula, conditional only on the `boolmaxW` values at
`q` and `q-1`. -/
theorem cor_boolthresholdgap_from_boolmaxW {n i : ℕ} (hn : 5 ≤ n)
    (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hW : boolW ((n - 1) * (n - 2) + i) n =
      boolBS ((n - 1) * (n - 2) + i) n
        (natCeilDiv ((n - 1) * (n - 2) + i) n))
    (hWpred : boolW ((n - 1) * (n - 2) + i - 1) n =
      boolBS ((n - 1) * (n - 2) + i - 1) n
        (natCeilDiv ((n - 1) * (n - 2) + i - 1) n)) :
    maxBoolF ((n - 1) * (n - 2) + i) n - slack ((n - 1) * (n - 2) + i) n =
        ((n - 1 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i - 1) (n - 2) : ℤ) -
          ((n - 2 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i) (n - 2) : ℤ) ∧
      0 < ((n - 1 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i - 1) (n - 2) : ℤ) -
          ((n - 2 : ℕ) : ℤ) *
            (Nat.choose ((n - 1) * (n - 2) + i) (n - 2) : ℤ) := by
  let q := (n - 1) * (n - 2) + i
  have hq : (n - 1) * (n - 2) < q := by dsimp [q]; omega
  have hb := near_threshold_q_bounds hn hq
  have hs0 : natCeilDiv q n = n - 2 := natCeilDiv_near_threshold_n hn hi3
  have hpredq : q - 1 = (n - 1) * (n - 2) + (i - 1) := by dsimp [q]; omega
  have hs0pred : natCeilDiv (q - 1) n = n - 2 := by
    rw [hpredq]
    exact natCeilDiv_near_threshold_n hn (by omega)
  change boolW q n = boolBS q n (natCeilDiv q n) at hW
  change boolW (q - 1) n = boolBS (q - 1) n (natCeilDiv (q - 1) n) at hWpred
  rw [hs0] at hW
  rw [hs0pred] at hWpred
  have hs0le : n - 2 ≤ q - 2 := by omega
  have hWdiff := boolW_sub_pred_eq_AS_of_same (q := q) (n := n) (s := n - 2)
    hb.1 (by omega) hs0le hW hWpred
  have hgap := maxBoolF_sub_slack_eq_AS_sub (q := q) (n := n) (s := n - 2)
    hb.1 (by omega) hWdiff
  have hr : natCeilDiv q (n - 1) = n - 1 := natCeilDiv_near_threshold hn hi1 hi3
  rw [hr] at hgap
  rw [boolAS_near_threshold_gap hn hq] at hgap
  exact ⟨hgap, boolAS_near_threshold_gap_pos hn hq⟩

/-- **Lemma `lem:boolmaxM`**, including the exact rational step formula. -/
theorem lem_boolmaxM {q n : ℕ} (hq : 4 ≤ q) (hn : 3 ≤ n) :
    (∀ s, s ≤ q - 3 →
      boolASQ q n (s + 1) - boolASQ q n s =
        (Nat.choose (q - s + n - 2) (n - 2) : ℚ) *
          ((q : ℚ) - (s : ℚ) * ((n : ℚ) - 1)) /
            (((q - s : ℕ) : ℚ) + (n : ℚ) - 2)) ∧
    maxBoolF q n = boolAS q n (natCeilDiv q (n - 1)) -
      (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  refine ⟨fun s hs => boolASQ_step hq hn hs, ?_⟩
  rw [maxBoolF_eq_boolM_sub hq (by omega), boolM_eq_boolAS_ceil hq hn]
  unfold boolD
  rw [show n + (q - 1) - 2 = n + q - 3 by omega]

#check @NumericalSemigroup.Paper12BoolClassM.boolASQ_step
#check @NumericalSemigroup.Paper12BoolClassM.lem_boolmaxM
#check @NumericalSemigroup.Paper12BoolClassM.thm_boolthresholdfail_from_boolmaxW
#check @NumericalSemigroup.Paper12BoolClassM.cor_boolthresholdgap_from_boolmaxW
#check @NumericalSemigroup.Paper12BoolClassM.boolAS_gap_pos_of_threshold_mod_ne_one
#check @NumericalSemigroup.Paper12BoolClassM.boolAS_near_threshold_gap_pos

#print axioms NumericalSemigroup.Paper12BoolClassM.boolASQ_step
#print axioms NumericalSemigroup.Paper12BoolClassM.lem_boolmaxM
#print axioms NumericalSemigroup.Paper12BoolClassM.thm_boolthresholdfail_from_boolmaxW
#print axioms NumericalSemigroup.Paper12BoolClassM.cor_boolthresholdgap_from_boolmaxW
#print axioms NumericalSemigroup.Paper12BoolClassM.boolAS_gap_pos_of_threshold_mod_ne_one
#print axioms NumericalSemigroup.Paper12BoolClassM.boolAS_near_threshold_gap_pos

end
end NumericalSemigroup.Paper12BoolClassM
