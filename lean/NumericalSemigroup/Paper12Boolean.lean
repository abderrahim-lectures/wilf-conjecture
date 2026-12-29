import NumericalSemigroup.Paper11Boolean
import NumericalSemigroup.Paper11Core
import NumericalSemigroup.Paper11Arithmetic

/-!
# Paper 12: scalar Boolean truncation-defect calculus

This candidate uses the project's integer Boolean defect and corrected bound.
The scalar `phi` below is the closed formula used in Paper 12 for every depth,
including depth three; `FinalConditional.Phi` is definitionally different at
depth three, so the bridge is stated only in its valid range `q ≥ 4`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12

open Paper6Corrected

noncomputable section

/-- The explicit Boolean B-row defect `F_q^(k)(n)`. -/
abbrev boolF (q n k : ℕ) : ℤ := Paper11.booleanDefectTerm q n k

/-- The coarse defect bound for a Boolean table with no B-row. -/
def noBNeg (q n : ℕ) : ℤ :=
  -((n : ℤ) - 1) * (n : ℤ) - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- The finite maximum of the explicit B-row defects for `2 ≤ k ≤ q`.
The value outside the nonempty index range is the unused sentinel zero. -/
noncomputable def maxBoolF (q n : ℕ) : ℤ :=
  if hq : 2 ≤ q then
    (Finset.Icc 2 q).sup'
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (fun k => boolF q n k)
  else 0

/-- The closed-form profile constant used throughout Paper 12. -/
def phi (q n : ℕ) : ℤ :=
  (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ)

/-- `Δ_q(n) = Φ_q(n) - B_q(n)`. -/
def delta (q n : ℕ) : ℤ := phi q n - Paper6Corrected.Bq q n

/-- `Slack_q(n) = Δ_q(n) - Δ_(q-1)(n)`. -/
def slack (q n : ℕ) : ℤ := delta q n - delta (q - 1) n

/-- The Boolean truncation test (BT) from Paper 12. -/
def BoolCondition (q n : ℕ) : Prop :=
  max (maxBoolF q n) (noBNeg q n) ≤ slack q n

/-- Bridge to the existing project profile constant in its valid range. -/
lemma phi_eq_final (q n : ℕ) (hq : 4 ≤ q) :
    phi q n = FinalConditional.Phi q n := by
  rw [GeneralProfileBands.Phi_closed_form q n hq]
  rfl

lemma maxBoolF_le {q n v : ℕ} (hq : 2 ≤ q)
    (h : ∀ k ∈ Finset.Icc 2 q, boolF q n k ≤ (v : ℤ)) :
    maxBoolF q n ≤ (v : ℤ) := by
  rw [maxBoolF, dif_pos hq]
  exact Finset.sup'_le _ _ h

lemma maxBoolF_le_int {q n : ℕ} {v : ℤ} (hq : 2 ≤ q)
    (h : ∀ k ∈ Finset.Icc 2 q, boolF q n k ≤ v) :
    maxBoolF q n ≤ v := by
  rw [maxBoolF, dif_pos hq]
  exact Finset.sup'_le _ _ h

lemma le_maxBoolF {q n k : ℕ} (hq : 2 ≤ q) (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    boolF q n k ≤ maxBoolF q n := by
  rw [maxBoolF, dif_pos hq]
  exact Finset.le_sup' (fun j => boolF q n j) (Finset.mem_Icc.mpr ⟨hk2, hkq⟩)

lemma exists_boolF_eq_maxBoolF {q n : ℕ} (hq : 2 ≤ q) :
    ∃ k ∈ Finset.Icc 2 q, boolF q n k = maxBoolF q n := by
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.Icc 2 q) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
    (fun k => boolF q n k)
  refine ⟨k, hk, ?_⟩
  rw [maxBoolF, dif_pos hq]
  exact hval.symm

/-- **Lemma `lem:boolident`**, in exact integer arithmetic. -/
theorem lem_boolident {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    (∀ k, 1 ≤ k → k ≤ q →
      boolF q n k = ((q : ℤ) - (k : ℤ)) *
          (Nat.choose (n + k - 2) k : ℤ) -
        (Nat.choose (n + q - 3) (q - 1) : ℤ)) ∧
    boolF q n (q - 1) = 0 ∧
    boolF q n q = -(Nat.choose (n + q - 3) (q - 1) : ℤ) ∧
    noBNeg q n < boolF q n q := by
  have hform : ∀ k, 1 ≤ k → k ≤ q →
      boolF q n k = ((q : ℤ) - (k : ℤ)) *
          (Nat.choose (n + k - 2) k : ℤ) -
        (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
    intro k hk1 hkq
    have hc := BooleanAllQ.choose_mul_eq (n := n) (k := k) (by omega) hk1
    unfold boolF Paper11.booleanDefectTerm
    rw [← hc]
    ring
  refine ⟨hform, ?_, ?_, ?_⟩
  · rw [hform (q - 1) (by omega) (by omega)]
    have hqc : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have harg : n + (q - 1) - 2 = n + q - 3 := by omega
    have hkarg : (q - 1) - 1 = q - 2 := by omega
    rw [hqc, harg]
    ring
  · rw [hform q (by omega) le_rfl]
    simp
  · rw [hform q (by omega) le_rfl]
    unfold noBNeg
    have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    simp only [Nat.cast_le, sub_self, zero_mul, zero_sub]
    nlinarith

lemma delta_eq_zero_of_criterion {q n : ℕ} (hq : 4 ≤ q) (hn : 1 ≤ n)
    (hcrit : q = 4 ∨ q = 5 ∨ q = 6 ∨ n = 1 ∨ q ≤ n) :
    delta q n = 0 := by
  have hc : Paper6Corrected.Bq q n = FinalConditional.Phi q n :=
    (Paper8.lem_criterion q n hq hn).mpr hcrit
  unfold delta
  rw [phi_eq_final q n hq, hc]
  ring

/-- **Lemma `lem:booldeltaQ`**. -/
theorem lem_booldeltaQ {Q : ℕ} (hQ : 5 ≤ Q) :
    delta Q Q = 0 ∧ delta (Q - 1) Q = 0 := by
  constructor
  · exact delta_eq_zero_of_criterion (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))
  · exact delta_eq_zero_of_criterion (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

lemma slack_eq_zero_of_large {q n : ℕ} (hq : 5 ≤ q) (hn : q + 1 ≤ n) :
    slack q n = 0 := by
  unfold slack
  rw [delta_eq_zero_of_criterion (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
    delta_eq_zero_of_criterion (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))]
  ring

lemma boolF_nonpos_of_large {q n k : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q) : boolF q n k ≤ 0 := by
  exact BooleanAllQ.F_explicit_nonpos hq hn hk2 hkq

lemma maxBoolF_eq_zero_of_large {q n : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n) :
    maxBoolF q n = 0 := by
  apply le_antisymm
  · exact maxBoolF_le_int (by omega) (fun k hk =>
      boolF_nonpos_of_large hq hn (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  · have hzero : boolF q n (q - 1) = 0 := (lem_boolident hq (by omega)).2.1
    rw [← hzero]
    exact le_maxBoolF (by omega) (by omega) (by omega)

lemma noBNeg_neg (q n : ℕ) (hn : 2 ≤ n) : noBNeg q n < 0 := by
  unfold noBNeg
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hc : (0 : ℤ) ≤ (Nat.choose (n + q - 3) (q - 1) : ℤ) := by positivity
  nlinarith

/-- **Theorem `thm:boollarge`**, including the depth-four failure clause. -/
theorem thm_boollarge {q n : ℕ} :
    (5 ≤ q → q + 1 ≤ n →
      maxBoolF q n = 0 ∧ slack q n = 0 ∧
        max (maxBoolF q n) (noBNeg q n) = slack q n ∧ BoolCondition q n) ∧
    (q = 4 → 2 ≤ n →
      slack 4 n = -((n : ℤ) * ((n : ℤ) - 1) / 2) ∧
        boolF 4 n 3 = 0 ∧ 0 ≤ maxBoolF 4 n ∧ ¬ BoolCondition 4 n) := by
  constructor
  · intro hq hn
    have hmax := maxBoolF_eq_zero_of_large (by omega) hn
    have hslack := slack_eq_zero_of_large hq hn
    have hno := noBNeg_neg q n (by omega)
    refine ⟨hmax, hslack, ?_, ?_⟩
    · rw [hmax, hslack, max_eq_left (le_of_lt hno)]
    · unfold BoolCondition
      rw [hmax, hslack, max_eq_left (le_of_lt hno)]
  · intro hq hn
    subst q
    have hΔ4 : delta 4 n = 0 := delta_eq_zero_of_criterion le_rfl (by omega) (Or.inl rfl)
    have hB3 : Paper6Corrected.Bq 3 n = 0 := by
      apply le_antisymm
      · have hle := Paper6Corrected.Bq_le_bTerm (q := 3) (n := n) (k := 3)
          (by omega) (by omega) le_rfl
        simpa [Paper6Corrected.bTerm] using hle
      · rw [Paper6Corrected.Bq_eq_inf (show 1 ≤ 3 by omega)]
        apply Finset.le_inf'
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk3⟩
        interval_cases k
        · exact le_of_lt (Paper11.bTerm_one_pos 3 n (by omega) hn)
        · exact le_of_lt (Paper11.bTerm_two_pos 3 n le_rfl hn)
        · simp [Paper6Corrected.bTerm]
    have hΦ3 : phi 3 n = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
      unfold phi
      have harg : n + 3 - 2 = n + 1 := by omega
      rw [harg]
      norm_num only [Nat.reduceSub]
      have hchoose := Nat.two_mul_choose_two (n + 1)
      have hchooseZ : 2 * (Nat.choose (n + 1) 2 : ℤ) =
          ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by exact_mod_cast hchoose
      push_cast at hchooseZ
      have hZ : 2 * ((n : ℤ) ^ 2 - (Nat.choose (n + 1) 2 : ℤ)) =
          (n : ℤ) * ((n : ℤ) - 1) := by nlinarith
      omega
    have hslack : slack 4 n = -((n : ℤ) * ((n : ℤ) - 1) / 2) := by
      unfold slack
      norm_num only [Nat.reduceSub]
      rw [hΔ4]
      change 0 - (phi 3 n - Paper6Corrected.Bq 3 n) = _
      rw [hB3, hΦ3]
      ring
    have hF : boolF 4 n 3 = 0 := (lem_boolident le_rfl hn).2.1
    have hmax : 0 ≤ maxBoolF 4 n := by
      rw [← hF]
      exact le_maxBoolF (by omega) (by omega) (by omega)
    refine ⟨hslack, hF, hmax, ?_⟩
    unfold BoolCondition
    rw [hslack]
    have hleft : 0 ≤ max (maxBoolF 4 n) (noBNeg 4 n) := le_trans hmax (le_max_left _ _)
    have hneg : -((n : ℤ) * ((n : ℤ) - 1) / 2) < 0 := by
      have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hp : 2 ≤ (n : ℤ) * ((n : ℤ) - 1) := by nlinarith
      have hp' : 0 < (n : ℤ) * ((n : ℤ) - 1) / 2 := by omega
      linarith
    intro hle
    have hnonpos := hleft.trans hle
    linarith

/-- The binomial `c_k = C(n+k-1,k)` in `lem:boolreduce`. -/
def boolC (n k : ℕ) : ℤ := (Nat.choose (n + k - 1) k : ℤ)

/-- The binomial `d_k = C(n+k-2,k)` in `lem:boolreduce`. -/
def boolD (n k : ℕ) : ℤ := (Nat.choose (n + k - 2) k : ℤ)

/-- The signed summand whose maximum is `W(q)`. -/
def boolWTerm (q n k : ℕ) : ℤ :=
  ((q : ℤ) - (k : ℤ)) * (boolC n k - (n : ℤ) ^ 2)

/-- The finite maximum `W(q)` from `lem:boolreduce`. -/
noncomputable def boolW (q n : ℕ) : ℤ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (fun k => boolWTerm q n k)
  else 0

/-- The summand `(q-k)d_k` whose maximum is `M(q)`. -/
def boolMTerm (q n k : ℕ) : ℤ := ((q : ℤ) - (k : ℤ)) * boolD n k

/-- The finite maximum `M(q)` over `2 ≤ k ≤ q`. -/
noncomputable def boolM (q n : ℕ) : ℤ :=
  if hq : 2 ≤ q then
    (Finset.Icc 2 q).sup'
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (fun k => boolMTerm q n k)
  else 0

lemma le_boolW {q n k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    boolWTerm q n k ≤ boolW q n := by
  rw [boolW, dif_pos hq]
  exact Finset.le_sup' (fun j => boolWTerm q n j) (Finset.mem_Icc.mpr ⟨hk1, hkq⟩)

lemma exists_boolWTerm_eq {q n : ℕ} (hq : 1 ≤ q) :
    ∃ k ∈ Finset.Icc 1 q, boolWTerm q n k = boolW q n := by
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.Icc 1 q) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
    (fun k => boolWTerm q n k)
  refine ⟨k, hk, ?_⟩
  rw [boolW, dif_pos hq]
  exact hval.symm

lemma le_boolM {q n k : ℕ} (hq : 2 ≤ q) (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    boolMTerm q n k ≤ boolM q n := by
  rw [boolM, dif_pos hq]
  exact Finset.le_sup' (fun j => boolMTerm q n j) (Finset.mem_Icc.mpr ⟨hk2, hkq⟩)

lemma exists_boolMTerm_eq {q n : ℕ} (hq : 2 ≤ q) :
    ∃ k ∈ Finset.Icc 2 q, boolMTerm q n k = boolM q n := by
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.Icc 2 q) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
    (fun k => boolMTerm q n k)
  refine ⟨k, hk, ?_⟩
  rw [boolM, dif_pos hq]
  exact hval.symm

lemma bTerm_eq_neg_boolWTerm {q n k : ℕ} (hkq : k ≤ q) :
    Paper6Corrected.bTerm q n k = -boolWTerm q n k := by
  unfold Paper6Corrected.bTerm boolWTerm boolC
  rw [Nat.cast_sub hkq]
  ring

lemma Bq_eq_neg_boolW {q n : ℕ} (hq : 1 ≤ q) :
    Paper6Corrected.Bq q n = -boolW q n := by
  apply le_antisymm
  · obtain ⟨k, hk, hval⟩ := exists_boolWTerm_eq (q := q) (n := n) hq
    have hk' := Finset.mem_Icc.mp hk
    calc
      Paper6Corrected.Bq q n ≤ Paper6Corrected.bTerm q n k :=
        Paper6Corrected.Bq_le_bTerm hq hk'.1 hk'.2
      _ = -boolW q n := by rw [bTerm_eq_neg_boolWTerm hk'.2, hval]
  · obtain ⟨k, hk, hval⟩ := Paper6Corrected.exists_bTerm_eq_Bq (q := q) (n := n) hq
    have hk' := Finset.mem_Icc.mp hk
    have hw := le_boolW (q := q) (n := n) (k := k) hq hk'.1 hk'.2
    rw [← hval, bTerm_eq_neg_boolWTerm hk'.2]
    exact neg_le_neg hw

lemma boolF_eq_boolMTerm_sub {q n k : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    boolF q n k = boolMTerm q n k - boolD n (q - 1) := by
  rw [(lem_boolident hq hn).1 k hk1 hkq]
  unfold boolMTerm boolD
  have harg : n + (q - 1) - 2 = n + q - 3 := by omega
  rw [harg]

lemma maxBoolF_eq_boolM_sub {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    maxBoolF q n = boolM q n - boolD n (q - 1) := by
  apply le_antisymm
  · apply maxBoolF_le_int (by omega)
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [boolF_eq_boolMTerm_sub hq hn (by omega) hk'.2]
    exact sub_le_sub_right (le_boolM (by omega) hk'.1 hk'.2) _
  · obtain ⟨k, hk, hval⟩ := exists_boolMTerm_eq (q := q) (n := n) (by omega)
    have hk' := Finset.mem_Icc.mp hk
    have hF := le_maxBoolF (q := q) (n := n) (k := k) (by omega) hk'.1 hk'.2
    rw [boolF_eq_boolMTerm_sub hq hn (by omega) hk'.2, hval] at hF
    exact hF

lemma phi_eq_sub_boolC {q n : ℕ} (hq : 1 ≤ q) :
    phi q n = (n : ℤ) ^ 2 - boolC n (q - 1) := by
  unfold phi boolC
  have harg : n + (q - 1) - 1 = n + q - 2 := by omega
  rw [harg]

lemma boolC_sub_pred {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    boolC n k - boolC n (k - 1) = boolD n k := by
  unfold boolC boolD
  have hp := Nat.choose_succ_succ (n + k - 2) (k - 1)
  simp only [Nat.succ_eq_add_one] at hp
  have hk1 : k - 1 + 1 = k := by omega
  have hn1 : n + k - 2 + 1 = n + k - 1 := by omega
  rw [hk1, hn1] at hp
  have hpZ : (Nat.choose (n + k - 1) k : ℤ) =
      (Nat.choose (n + k - 2) (k - 1) : ℤ) + (Nat.choose (n + k - 2) k : ℤ) := by
    exact_mod_cast hp
  have hkm : n + (k - 1) - 1 = n + k - 2 := by omega
  rw [hkm]
  linarith

lemma slack_eq_boolW_sub {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    slack q n = boolW q n - boolW (q - 1) n - boolD n (q - 1) := by
  have hC := boolC_sub_pred (n := n) (k := q - 1) hn (by omega)
  have hC' : boolC n (q - 1) - boolC n (q - 1 - 1) = boolD n (q - 1) := by
    convert hC using 2 <;> omega
  unfold slack delta
  rw [phi_eq_sub_boolC (by omega), phi_eq_sub_boolC (by omega),
    Bq_eq_neg_boolW (by omega), Bq_eq_neg_boolW (by omega)]
  linear_combination -hC'

/-- **Lemma `lem:boolreduce`**: exact finite-extremum reduction of (BT). -/
theorem lem_boolreduce {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    Paper6Corrected.Bq q n = -boolW q n ∧
    slack q n = boolW q n - boolW (q - 1) n - boolD n (q - 1) ∧
    (BoolCondition q n ↔ boolM q n ≤ boolW q n - boolW (q - 1) n) := by
  refine ⟨Bq_eq_neg_boolW (by omega), slack_eq_boolW_sub hq hn, ?_⟩
  have hnoF : noBNeg q n < maxBoolF q n := by
    exact (lem_boolident hq hn).2.2.2.trans_le (le_maxBoolF (by omega) (by omega) le_rfl)
  have hmax : max (maxBoolF q n) (noBNeg q n) = maxBoolF q n :=
    max_eq_left (le_of_lt hnoF)
  rw [BoolCondition, hmax, maxBoolF_eq_boolM_sub hq hn, slack_eq_boolW_sub hq hn]
  constructor <;> intro h <;> linarith

lemma boolC_two (k : ℕ) : boolC 2 k = (k : ℤ) + 1 := by
  unfold boolC
  rw [show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]
  norm_num

lemma boolD_two (k : ℕ) : boolD 2 k = 1 := by
  unfold boolD
  rw [show 2 + k - 2 = k by omega, Nat.choose_self]
  norm_num

lemma boolF_two {q k : ℕ} (hq : 4 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    boolF q 2 k = (q : ℤ) - (k : ℤ) - 1 := by
  rw [boolF_eq_boolMTerm_sub hq le_rfl hk1 hkq]
  unfold boolMTerm
  rw [boolD_two, boolD_two]
  ring

lemma boolW_two {q : ℕ} (hq : 3 ≤ q) :
    boolW q 2 = (((q - 3 : ℕ) : ℤ) ^ 2) / 4 := by
  apply le_antisymm
  · obtain ⟨k, hk, hval⟩ := exists_boolWTerm_eq (q := q) (n := 2) (by omega)
    rw [← hval]
    have hsq := sq_nonneg ((q : ℤ) + 3 - 2 * (k : ℤ))
    have hcast : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hbound : 4 * boolWTerm q 2 k ≤ (((q - 3 : ℕ) : ℤ) ^ 2) := by
      rw [boolWTerm, boolC_two, hcast]
      push_cast
      nlinarith
    omega
  · obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' q
    · have hr : 2 ≤ r := by omega
      have hN : (((2 * r) - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 3 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hN]
      have hdiv : (2 * (r : ℤ) - 3) ^ 2 / 4 =
          ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
        have hid : (2 * (r : ℤ) - 3) ^ 2 =
            4 * (((r : ℤ) - 1) * ((r : ℤ) - 2)) + 1 := by ring
        omega
      rw [hdiv]
      have hterm : boolWTerm (2 * r) 2 (r + 1) =
          ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
        rw [boolWTerm, boolC_two]
        push_cast
        ring
      rw [← hterm]
      exact le_boolW (by omega) (by omega) (by omega)
    · have hr : 1 ≤ r := by omega
      have hN : (((2 * r + 1) - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hN]
      have hdiv : (2 * (r : ℤ) - 2) ^ 2 / 4 = ((r : ℤ) - 1) ^ 2 := by
        have hid : (2 * (r : ℤ) - 2) ^ 2 = 4 * ((r : ℤ) - 1) ^ 2 := by ring
        omega
      rw [hdiv]
      have hterm : boolWTerm (2 * r + 1) 2 (r + 2) = ((r : ℤ) - 1) ^ 2 := by
        rw [boolWTerm, boolC_two]
        push_cast
        ring
      rw [← hterm]
      exact le_boolW (by omega) (by omega) (by omega)

lemma slack_two {q : ℕ} (hq : 4 ≤ q) :
    slack q 2 = -1 + ((q - 3 : ℕ) : ℤ) / 2 := by
  have hq1 : 3 ≤ q - 1 := by omega
  rw [slack_eq_boolW_sub hq le_rfl, boolW_two (by omega),
    boolW_two (q := q - 1) hq1, boolD_two]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' q
  · have hr : 2 ≤ r := by omega
    have hN0 : (((2 * r) - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hN1 : ((((2 * r) - 1) - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 4 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hN0, hN1]
    have hdiv0 : (2 * (r : ℤ) - 3) ^ 2 / 4 =
        ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
      have hid : (2 * (r : ℤ) - 3) ^ 2 =
          4 * (((r : ℤ) - 1) * ((r : ℤ) - 2)) + 1 := by ring
      omega
    have hdiv1 : (2 * (r : ℤ) - 4) ^ 2 / 4 = ((r : ℤ) - 2) ^ 2 := by
      have hid : (2 * (r : ℤ) - 4) ^ 2 = 4 * ((r : ℤ) - 2) ^ 2 := by ring
      omega
    rw [hdiv0, hdiv1]
    have hfloor : (2 * (r : ℤ) - 3) / 2 = (r : ℤ) - 2 := by omega
    rw [hfloor]
    ring
  · have hr : 2 ≤ r := by omega
    have hN0 : (((2 * r + 1) - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hN1 : ((((2 * r + 1) - 1) - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hN0, hN1]
    have hdiv0 : (2 * (r : ℤ) - 2) ^ 2 / 4 = ((r : ℤ) - 1) ^ 2 := by
      have hid : (2 * (r : ℤ) - 2) ^ 2 = 4 * ((r : ℤ) - 1) ^ 2 := by ring
      omega
    have hdiv1 : (2 * (r : ℤ) - 3) ^ 2 / 4 =
        ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
      have hid : (2 * (r : ℤ) - 3) ^ 2 =
          4 * (((r : ℤ) - 1) * ((r : ℤ) - 2)) + 1 := by ring
      omega
    rw [hdiv0, hdiv1]
    have hfloor : (2 * (r : ℤ) - 2) / 2 = (r : ℤ) - 1 := by omega
    rw [hfloor]
    ring

/-- **Theorem `thm:booln2`**. -/
theorem thm_booln2 {q : ℕ} (hq : 4 ≤ q) :
    maxBoolF q 2 = (q : ℤ) - 3 ∧
    slack q 2 = -1 + ((q - 3 : ℕ) : ℤ) / 2 ∧
    maxBoolF q 2 > slack q 2 ∧ ¬ BoolCondition q 2 := by
  have hmax : maxBoolF q 2 = (q : ℤ) - 3 := by
    apply le_antisymm
    · apply maxBoolF_le_int (by omega)
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [boolF_two hq (by omega) hk'.2]
      have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk'.1
      linarith
    · have hle := le_maxBoolF (q := q) (n := 2) (k := 2) (by omega) le_rfl (by omega)
      rw [boolF_two hq (by omega) (by omega)] at hle
      convert hle using 1 <;> ring
  have hslack := slack_two hq
  have hgap : maxBoolF q 2 > slack q 2 := by
    rw [hmax, hslack]
    have hN : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hN]
    have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    omega
  refine ⟨hmax, hslack, hgap, ?_⟩
  unfold BoolCondition
  exact not_le_of_gt (lt_of_lt_of_le hgap (le_max_left _ _))

/-- The shifted numerator `a_k=(q-k)C(n+k-2,k)` of `F_q^(k)`. -/
def boolA (q n k : ℕ) : ℤ :=
  ((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 2) k : ℤ)

lemma boolF_eq_boolA_sub {q n k : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    boolF q n k = boolA q n k - (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  rw [(lem_boolident hq hn).1 k hk1 hkq]
  rfl

lemma choose_succ_mul_bool {n k : ℕ} (hn : 2 ≤ n) :
    ((k : ℤ) + 1) * (Nat.choose (n + (k + 1) - 2) (k + 1) : ℤ) =
      ((n : ℤ) + (k : ℤ) - 1) * (Nat.choose (n + k - 2) k : ℤ) := by
  have hp := Nat.add_one_mul_choose_eq (n + k - 2) k
  have hN : n + k - 2 + 1 = n + (k + 1) - 2 := by omega
  rw [hN] at hp
  have hpZ : ((k + 1 : ℕ) : ℤ) * (Nat.choose (n + (k + 1) - 2) (k + 1) : ℤ) =
      ((n + (k + 1) - 2 : ℕ) : ℤ) * (Nat.choose (n + k - 2) k : ℤ) := by
    rw [mul_comm]
    exact_mod_cast hp.symm
  have hNcast : ((n + (k + 1) - 2 : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) - 1 := by
    rw [show n + (k + 1) - 2 = n + k - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hNcast] at hpZ
  convert hpZ using 1 <;> push_cast <;> ring

lemma boolA_step_up {q n k : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hceil : (q + 3) / 2 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ q - 3) :
    boolA q n k ≤ boolA q n (k + 1) := by
  have hqn : q + 2 ≤ 2 * n := by omega
  have hkZ : (k : ℤ) ≤ (q : ℤ) - 3 := by
    have hkZ' : (k : ℤ) ≤ ((q - 3 : ℕ) : ℤ) := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at hkZ'
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hprod : 0 ≤ ((q : ℤ) - 3 - (k : ℤ)) * ((n : ℤ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hqnZ : (q : ℤ) + 2 ≤ 2 * (n : ℤ) := by exact_mod_cast hqn
  have hscalar : ((q : ℤ) - (k : ℤ)) * ((k : ℤ) + 1) ≤
      ((q : ℤ) - ((k : ℤ) + 1)) * ((n : ℤ) + (k : ℤ) - 1) := by
    nlinarith
  have hC : (0 : ℤ) ≤ (Nat.choose (n + k - 2) k : ℤ) := by positivity
  have hkpos : (0 : ℤ) < (k : ℤ) + 1 := by positivity
  have hmul : ((k : ℤ) + 1) * boolA q n k ≤ ((k : ℤ) + 1) * boolA q n (k + 1) := by
    unfold boolA
    calc
      ((k : ℤ) + 1) * (((q : ℤ) - (k : ℤ)) * (Nat.choose (n + k - 2) k : ℤ)) =
          (Nat.choose (n + k - 2) k : ℤ) *
            (((q : ℤ) - (k : ℤ)) * ((k : ℤ) + 1)) := by ring
      _ ≤ (Nat.choose (n + k - 2) k : ℤ) *
            (((q : ℤ) - ((k : ℤ) + 1)) * ((n : ℤ) + (k : ℤ) - 1)) :=
        mul_le_mul_of_nonneg_left hscalar hC
      _ = ((k : ℤ) + 1) * (((q : ℤ) - ((k : ℤ) + 1)) *
            (Nat.choose (n + (k + 1) - 2) (k + 1) : ℤ)) := by
        have hrec := choose_succ_mul_bool (n := n) (k := k) hn
        calc
          (Nat.choose (n + k - 2) k : ℤ) *
              (((q : ℤ) - ((k : ℤ) + 1)) * ((n : ℤ) + (k : ℤ) - 1)) =
            ((q : ℤ) - ((k : ℤ) + 1)) *
              (((n : ℤ) + (k : ℤ) - 1) * (Nat.choose (n + k - 2) k : ℤ)) := by ring
          _ = ((q : ℤ) - ((k : ℤ) + 1)) * (((k : ℤ) + 1) *
              (Nat.choose (n + (k + 1) - 2) (k + 1) : ℤ)) :=
            (congrArg (fun z : ℤ => ((q : ℤ) - ((k : ℤ) + 1)) * z) hrec).symm
          _ = ((k : ℤ) + 1) * (((q : ℤ) - ((k : ℤ) + 1)) *
              (Nat.choose (n + (k + 1) - 2) (k + 1) : ℤ)) := by ring
  exact (mul_le_mul_iff_right₀ hkpos).mp hmul

lemma boolA_last_step_down {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hhi : n ≤ q + 1) : boolA q n (q - 1) ≤ boolA q n (q - 2) := by
  have hqc1 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hqc2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrec := choose_succ_mul_bool (n := n) (k := q - 2) hn
  rw [show (q - 2) + 1 = q - 1 by omega] at hrec
  have hNcast : (n : ℤ) + ((q - 2 : ℕ) : ℤ) - 1 = (n : ℤ) + (q : ℤ) - 3 := by
    rw [hqc1]; ring
  rw [hNcast] at hrec
  have hC : (0 : ℤ) ≤ (Nat.choose (n + (q - 2) - 2) (q - 2) : ℤ) := by positivity
  have hpos : (0 : ℤ) < ((q - 2 : ℕ) : ℤ) + 1 := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  have hcoef : (n : ℤ) + (q : ℤ) - 3 ≤ 2 * (((q - 2 : ℕ) : ℤ) + 1) := by
    have hnZ : (n : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast hhi
    rw [hqc1]
    linarith
  calc
    (((q - 2 : ℕ) : ℤ) + 1) * boolA q n (q - 1) =
        (((q - 2 : ℕ) : ℤ) + 1) *
          (Nat.choose (n + (q - 1) - 2) (q - 1) : ℤ) := by
      unfold boolA
      rw [hqc2]
      ring
    _ = ((n : ℤ) + (q : ℤ) - 3) *
          (Nat.choose (n + (q - 2) - 2) (q - 2) : ℤ) := hrec
    _ ≤ (2 * (((q - 2 : ℕ) : ℤ) + 1)) *
          (Nat.choose (n + (q - 2) - 2) (q - 2) : ℤ) :=
      mul_le_mul_of_nonneg_right hcoef hC
    _ = (((q - 2 : ℕ) : ℤ) + 1) * boolA q n (q - 2) := by
      unfold boolA
      rw [hqc1]
      ring

lemma boolA_le_at_q_sub_two {q n k : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hceil : (q + 3) / 2 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ q - 2) :
    boolA q n k ≤ boolA q n (q - 2) := by
  refine Nat.le_induction (m := k)
    (motive := fun j _ => j ≤ q - 2 → boolA q n k ≤ boolA q n j)
    (fun _ => le_rfl) ?_ (q - 2) hk le_rfl
  intro j hj ih hjle
  exact le_trans (ih (by omega))
    (boolA_step_up (k := j) hq hn hceil (by omega) (by omega))

/-- **Lemma `lem:boolmaxF`**. -/
theorem lem_boolmaxF {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hceil : (q + 3) / 2 ≤ n) (hhi : n ≤ q + 1) :
    maxBoolF q n = boolF q n (q - 2) := by
  apply le_antisymm
  · apply maxBoolF_le_int (by omega)
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [boolF_eq_boolA_sub hq hn (by omega) hk'.2,
      boolF_eq_boolA_sub hq hn (by omega) (by omega)]
    apply sub_le_sub_right
    by_cases hklast : k ≤ q - 2
    · exact boolA_le_at_q_sub_two hq hn hceil hk'.1 hklast
    · by_cases hkq1 : k = q - 1
      · subst k
        exact boolA_last_step_down hq hn hhi
      · have hkq : k = q := by omega
        subst k
        have hnonneg : 0 ≤ boolA q n (q - 2) := by
          unfold boolA
          have hc : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
            rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
          have hcoef : (q : ℤ) - ((q - 2 : ℕ) : ℤ) = 2 := by rw [hc]; ring
          rw [hcoef]
          positivity
        simpa [boolA] using hnonneg
  · exact le_maxBoolF (by omega) (by omega) (by omega)

lemma two_choose_sub_catalan (r : ℕ) :
    2 * (Nat.choose (2 * r) r : ℤ) - (Nat.choose (2 * r + 1) (r + 1) : ℤ) =
      (catalan r : ℤ) := by
  have hpascal := Nat.choose_succ_succ (2 * r) r
  simp only [Nat.succ_eq_add_one] at hpascal
  have hpascalZ : (Nat.choose (2 * r + 1) (r + 1) : ℤ) =
      (Nat.choose (2 * r) r : ℤ) + (Nat.choose (2 * r) (r + 1) : ℤ) := by
    exact_mod_cast hpascal
  have hrec := Nat.choose_succ_right_eq (2 * r) r
  have hsub : 2 * r - r = r := by omega
  rw [hsub] at hrec
  have hrecZ : (Nat.choose (2 * r) (r + 1) : ℤ) * ((r : ℤ) + 1) =
      (Nat.choose (2 * r) r : ℤ) * (r : ℤ) := by exact_mod_cast hrec
  have hcat := succ_mul_catalan_eq_centralBinom r
  have hcatZ : ((r : ℤ) + 1) * (catalan r : ℤ) = (Nat.choose (2 * r) r : ℤ) := by
    exact_mod_cast hcat
  have hpos : (0 : ℤ) < (r : ℤ) + 1 := by positivity
  apply (mul_left_cancel₀ (ne_of_gt hpos))
  rw [hpascalZ]
  nlinarith

lemma catalan_pos_local (r : ℕ) : 0 < catalan r := by
  have hcat := succ_mul_catalan_eq_centralBinom r
  have hposC : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  by_contra hnot
  have hz : catalan r = 0 := by omega
  rw [hz] at hcat
  simp only [mul_zero, Nat.centralBinom] at hcat
  omega

/-- **Theorem `thm:boolnq`**. -/
theorem thm_boolnq {q : ℕ} (hq : 5 ≤ q) :
    maxBoolF q q = (catalan (q - 2) : ℤ) ∧ slack q q = 0 ∧
      0 < (catalan (q - 2) : ℤ) ∧ ¬ BoolCondition q q := by
  have hslack : slack q q = 0 := by
    unfold slack
    rw [(lem_booldeltaQ hq).1, (lem_booldeltaQ hq).2]
    ring
  have hmax0 := lem_boolmaxF (q := q) (n := q) (by omega) (by omega)
    (by omega) (by omega)
  have heval : boolF q q (q - 2) = (catalan (q - 2) : ℤ) := by
    rw [(lem_boolident (q := q) (n := q) (by omega) (by omega)).1
      (q - 2) (by omega) (by omega)]
    have hqc : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hqc, show q + (q - 2) - 2 = 2 * (q - 2) by omega,
      show q + q - 3 = 2 * (q - 2) + 1 by omega,
      show q - 1 = (q - 2) + 1 by omega]
    convert two_choose_sub_catalan (q - 2) using 1 <;> ring
  have hcatpos : 0 < (catalan (q - 2) : ℤ) := by exact_mod_cast catalan_pos_local (q - 2)
  have hmax : maxBoolF q q = (catalan (q - 2) : ℤ) := by rw [hmax0, heval]
  refine ⟨hmax, hslack, hcatpos, ?_⟩
  unfold BoolCondition
  rw [hmax, hslack]
  exact not_le_of_gt (lt_of_lt_of_le hcatpos (le_max_left _ _))

/-- Rational version of `A_j(q)=(q-j)d_j` in `lem:boolS`. -/
def boolAQ (q n j : ℕ) : ℚ :=
  ((q : ℚ) - (j : ℚ)) * (Nat.choose (n + j - 2) j : ℚ)

/-- The rational threshold `S_j=(n-1)(j+1)/(n-2)`. -/
def boolSQ (n j : ℕ) : ℚ :=
  ((n : ℚ) - 1) * ((j : ℚ) + 1) / ((n : ℚ) - 2)

lemma boolD_relQ {n j : ℕ} (hn : 2 ≤ n) :
    ((j : ℚ) + 1) * (Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) =
      ((n : ℚ) + (j : ℚ) - 1) * (Nat.choose (n + j - 2) j : ℚ) := by
  have h := choose_succ_mul_bool (n := n) (k := j) hn
  exact_mod_cast h

lemma boolD_diff_relQ {n j : ℕ} (hn : 2 ≤ n) :
    ((j : ℚ) + 1) *
        ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
          (Nat.choose (n + j - 2) j : ℚ)) =
      ((n : ℚ) - 2) * (Nat.choose (n + j - 2) j : ℚ) := by
  have h := boolD_relQ (n := n) (j := j) hn
  nlinarith

lemma boolD_diff_posQ {n j : ℕ} (hn : 3 ≤ n) :
    0 < (Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
      (Nat.choose (n + j - 2) j : ℚ) := by
  have hrel := boolD_diff_relQ (n := n) (j := j) (by omega)
  have hD : (0 : ℚ) < (Nat.choose (n + j - 2) j : ℚ) := by
    exact_mod_cast Nat.choose_pos (show j ≤ n + j - 2 by omega)
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hprod : 0 < ((n : ℚ) - 2) * (Nat.choose (n + j - 2) j : ℚ) :=
    mul_pos (by linarith) hD
  have hj : (0 : ℚ) < (j : ℚ) + 1 := by positivity
  by_contra hnot
  push_neg at hnot
  have hnonpos : ((j : ℚ) + 1) *
      ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
        (Nat.choose (n + j - 2) j : ℚ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hj) hnot
  linarith

lemma boolAQ_step {q n j : ℕ} (hn : 3 ≤ n) :
    boolAQ q n (j + 1) - boolAQ q n j =
      ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
        (Nat.choose (n + j - 2) j : ℚ)) * ((q : ℚ) - boolSQ n j) := by
  have hp := boolD_relQ (n := n) (j := j) (by omega)
  have hrel := boolD_diff_relQ (n := n) (j := j) (by omega)
  have hden : (n : ℚ) - 2 ≠ 0 := by
    have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hA : boolAQ q n (j + 1) - boolAQ q n j =
      (q : ℚ) * ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
        (Nat.choose (n + j - 2) j : ℚ)) -
        ((n : ℚ) - 1) * (Nat.choose (n + j - 2) j : ℚ) := by
    unfold boolAQ
    push_cast
    linear_combination -hp
  rw [hA]
  have hD : ((n : ℚ) - 1) * (Nat.choose (n + j - 2) j : ℚ) =
      ((n : ℚ) - 1) * ((j : ℚ) + 1) / ((n : ℚ) - 2) *
        ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
          (Nat.choose (n + j - 2) j : ℚ)) := by
    field_simp [hden]
    linear_combination -((n : ℚ) - 1) * hrel
  rw [hD]
  unfold boolSQ
  ring

lemma boolSQ_mono {n j l : ℕ} (hn : 3 ≤ n) (hjl : j ≤ l) :
    boolSQ n j ≤ boolSQ n l := by
  unfold boolSQ
  apply (div_le_div_iff_of_pos_right (by
    have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith : (0 : ℚ) < (n : ℚ) - 2)).mpr
  have hjlQ : (j : ℚ) ≤ (l : ℚ) := by exact_mod_cast hjl
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  nlinarith

lemma boolAQ_le_succ {q n j : ℕ} (hn : 3 ≤ n) (hS : boolSQ n j ≤ (q : ℚ)) :
    boolAQ q n j ≤ boolAQ q n (j + 1) := by
  have hstep := boolAQ_step (q := q) (n := n) (j := j) hn
  have hdiff := boolD_diff_posQ (n := n) (j := j) hn
  have hprod : 0 ≤
      ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
        (Nat.choose (n + j - 2) j : ℚ)) * ((q : ℚ) - boolSQ n j) :=
    mul_nonneg (le_of_lt hdiff) (sub_nonneg.mpr hS)
  linarith

lemma boolAQ_succ_le {q n j : ℕ} (hn : 3 ≤ n) (hS : (q : ℚ) ≤ boolSQ n j) :
    boolAQ q n (j + 1) ≤ boolAQ q n j := by
  have hstep := boolAQ_step (q := q) (n := n) (j := j) hn
  have hdiff := boolD_diff_posQ (n := n) (j := j) hn
  have hprod :
      ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
        (Nat.choose (n + j - 2) j : ℚ)) * ((q : ℚ) - boolSQ n j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdiff) (sub_nonpos.mpr hS)
  linarith

/-- **Lemma `lem:boolS`**, with the maximum stated pointwise. -/
theorem lem_boolS {q n : ℕ} (hn : 5 ≤ n) (hq : 4 ≤ q) :
    (∀ j, 2 ≤ j → j ≤ q - 1 →
      boolAQ q n (j + 1) - boolAQ q n j =
        ((Nat.choose (n + (j + 1) - 2) (j + 1) : ℚ) -
          (Nat.choose (n + j - 2) j : ℚ)) * ((q : ℚ) - boolSQ n j)) ∧
    (∀ k, 3 ≤ k → k ≤ q - 1 →
      ((∀ j, 2 ≤ j → j ≤ q → boolAQ q n j ≤ boolAQ q n k) ↔
        boolSQ n (k - 1) ≤ (q : ℚ) ∧ (q : ℚ) ≤ boolSQ n k)) := by
  refine ⟨fun j _ _ => boolAQ_step (by omega), ?_⟩
  intro k hk3 hkq
  constructor
  · intro hmax
    have hleft := hmax (k - 1) (by omega) (by omega)
    have hstep := boolAQ_step (q := q) (n := n) (j := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hstep
    have hdiff := boolD_diff_posQ (n := n) (j := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hdiff
    have hprod : 0 ≤
        ((Nat.choose (n + k - 2) k : ℚ) -
          (Nat.choose (n + (k - 1) - 2) (k - 1) : ℚ)) *
          ((q : ℚ) - boolSQ n (k - 1)) := by linarith
    have hlo : boolSQ n (k - 1) ≤ (q : ℚ) := by
      have := nonneg_of_mul_nonneg_right hprod hdiff
      linarith
    have hright := hmax (k + 1) (by omega) (by omega)
    have hstep' := boolAQ_step (q := q) (n := n) (j := k) (by omega)
    have hdiff' := boolD_diff_posQ (n := n) (j := k) (by omega)
    have hprod' :
        ((Nat.choose (n + (k + 1) - 2) (k + 1) : ℚ) -
          (Nat.choose (n + k - 2) k : ℚ)) * ((q : ℚ) - boolSQ n k) ≤ 0 := by
      linarith
    have hhi : (q : ℚ) ≤ boolSQ n k := by
      have := nonpos_of_mul_nonpos_right hprod' hdiff'
      linarith
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩ j hj2 hjq
    have hprefix : ∀ j, 2 ≤ j → j ≤ k → boolAQ q n j ≤ boolAQ q n k := by
      intro j hj2 hjk
      refine Nat.le_induction (m := j)
        (motive := fun t _ => t ≤ k → boolAQ q n j ≤ boolAQ q n t)
        (fun _ => le_rfl) ?_ k hjk le_rfl
      intro t ht ih htle
      have hts : t ≤ k - 1 := by omega
      have hS : boolSQ n t ≤ (q : ℚ) :=
        (boolSQ_mono (by omega) hts).trans hlo
      exact le_trans (ih (by omega)) (boolAQ_le_succ (by omega) hS)
    have hsuffix : ∀ j, k ≤ j → j ≤ q → boolAQ q n j ≤ boolAQ q n k := by
      intro j hkj hjq
      refine Nat.le_induction (m := k)
        (motive := fun t _ => t ≤ j → boolAQ q n t ≤ boolAQ q n k)
        (fun _ => le_rfl) ?_ j hkj le_rfl
      intro t ht ih htle
      have hkt : k ≤ t := ht
      have hS : (q : ℚ) ≤ boolSQ n t := hhi.trans (boolSQ_mono (by omega) hkt)
      exact le_trans (boolAQ_succ_le (by omega) hS) (ih (by omega))
    by_cases hjk : j ≤ k
    · exact hprefix j hj2 hjk
    · exact hsuffix j (by omega) hjq

lemma bTerm_succ_le_of_mid {Q n k : ℕ} (hQ : 10 ≤ Q) (hn : 2 ≤ n)
    (hQn : Q ≤ 2 * n) (hk1 : 1 ≤ k) (hk : k ≤ Q - 3) :
    Paper6Corrected.bTerm Q n (k + 1) ≤ Paper6Corrected.bTerm Q n k := by
  have hb : Q ≤ (Q - k - 1) * n := by
    have hk' : 2 ≤ Q - k - 1 := by omega
    calc
      Q ≤ 2 * n := hQn
      _ ≤ (Q - k - 1) * n := Nat.mul_le_mul_right n hk'
  have hbZ' : (Q : ℤ) ≤ (((Q - k - 1) * n : ℕ) : ℤ) := by exact_mod_cast hb
  push_cast at hbZ'
  have hbZ : (0 : ℤ) ≤ ((Q - k - 1 : ℕ) : ℤ) * (n : ℤ) - (Q : ℤ) :=
    sub_nonneg.mpr hbZ'
  have hdiff := Paper8.bTerm_sub_succ_mul Q n k (by omega) (by omega)
  have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℤ) *
      (Paper6Corrected.bTerm Q n k - Paper6Corrected.bTerm Q n (k + 1)) := by
    rw [hdiff]
    have hC : (0 : ℤ) ≤ (Nat.choose (n + k - 1) k : ℤ) := by positivity
    have hsecond : 0 ≤ (Nat.choose (n + k - 1) k : ℤ) *
        (((Q - k - 1 : ℕ) : ℤ) * (n : ℤ) - (Q : ℤ)) :=
      mul_nonneg hC hbZ
    have hfirst : 0 ≤ ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 := by positivity
    linarith
  have hd : 0 ≤ Paper6Corrected.bTerm Q n k - Paper6Corrected.bTerm Q n (k + 1) :=
    nonneg_of_mul_nonneg_right hnonneg (by positivity)
  linarith

lemma bTerm_qsub2_le_of_le {Q n k : ℕ} (hQ : 10 ≤ Q) (hn : 2 ≤ n)
    (hQn : Q ≤ 2 * n) (hk1 : 1 ≤ k) (hk : k ≤ Q - 2) :
    Paper6Corrected.bTerm Q n (Q - 2) ≤ Paper6Corrected.bTerm Q n k := by
  refine Nat.le_induction (m := k)
    (motive := fun t _ => t ≤ Q - 2 → Paper6Corrected.bTerm Q n t ≤ Paper6Corrected.bTerm Q n k)
    (fun _ => le_rfl) ?_ (Q - 2) hk le_rfl
  intro t ht ih htle
  exact (bTerm_succ_le_of_mid hQ hn hQn (by omega) (by omega)).trans (ih (by omega))

/-- **Lemma `lem:boolminB`**. -/
theorem lem_boolminB {Q n : ℕ} (hQ : 10 ≤ Q)
    (hn : max 9 ((Q + 1) / 2) ≤ n) (hnQ : n ≤ Q - 1) :
    Paper6Corrected.Bq Q n = Paper6Corrected.bTerm Q n (Q - 2) ∧
      Paper6Corrected.Bq Q n =
        2 * ((n : ℤ) ^ 2 - (Nat.choose (n + Q - 3) (Q - 2) : ℤ)) := by
  have hn2 : 2 ≤ n := by omega
  have hQn : Q ≤ 2 * n := by
    have hhalf : (Q + 1) / 2 ≤ n := le_trans (Nat.le_max_right _ _) hn
    omega
  have hlast : Paper6Corrected.bTerm Q n (Q - 2) < Paper6Corrected.bTerm Q n (Q - 1) :=
    Paper11.bTerm_qsub2_lt_qsub1 Q n (by omega) hn2 hnQ
  have hnonpos : Paper6Corrected.bTerm Q n (Q - 1) ≤ 0 :=
    (Paper8.bTerm_last_eq_Phi_le_zero Q n (by omega) hn2).2
  have hpoint : ∀ k ∈ Finset.Icc 1 Q,
      Paper6Corrected.bTerm Q n (Q - 2) ≤ Paper6Corrected.bTerm Q n k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    by_cases hk2 : k ≤ Q - 2
    · exact bTerm_qsub2_le_of_le hQ hn2 hQn hk'.1 hk2
    · by_cases hk1 : k = Q - 1
      · subst k
        exact le_of_lt hlast
      · have hkQ : k = Q := by omega
        subst k
        rw [Paper11.bTerm_q_eq_zero]
        linarith
  have hmin : Paper6Corrected.Bq Q n = Paper6Corrected.bTerm Q n (Q - 2) := by
    apply le_antisymm
    · exact Paper6Corrected.Bq_le_bTerm (by omega) (by omega) (by omega)
    · obtain ⟨k, hk, hval⟩ := Paper6Corrected.exists_bTerm_eq_Bq (q := Q) (n := n) (by omega)
      rw [← hval]
      exact hpoint k hk
  refine ⟨hmin, ?_⟩
  rw [hmin, Paper11.bTerm_qsub2_eq Q n (by omega)]

#print axioms NumericalSemigroup.Paper12.lem_boolident
#print axioms NumericalSemigroup.Paper12.lem_booldeltaQ
#print axioms NumericalSemigroup.Paper12.thm_boollarge
#print axioms NumericalSemigroup.Paper12.lem_boolreduce
#print axioms NumericalSemigroup.Paper12.thm_booln2
#print axioms NumericalSemigroup.Paper12.lem_boolmaxF
#print axioms NumericalSemigroup.Paper12.thm_boolnq
#print axioms NumericalSemigroup.Paper12.lem_boolS
#print axioms NumericalSemigroup.Paper12.lem_boolminB

end
end NumericalSemigroup.Paper12
