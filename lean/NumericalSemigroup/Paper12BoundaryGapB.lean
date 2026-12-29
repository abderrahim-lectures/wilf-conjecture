import NumericalSemigroup.Paper12Profile
import NumericalSemigroup.Paper12Rhobound
import NumericalSemigroup.Paper12BoolClassA

open scoped BigOperators
open Finset MeasureTheory
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- The core slack and the scalar Boolean-development slack agree. -/
lemma slack_eq_bool_slack {q n : ℕ} (hq : 5 ≤ q) :
    Slack q n = Paper12.slack q n := by
  unfold Slack Paper12.slack Delta Paper12.delta
  rw [Paper12.phi_eq_final q n (by omega),
    Paper12.phi_eq_final (q - 1) n (by omega)]

/-- At the predecessor boundary, the terminal Boolean value is Catalan. -/
lemma boolF_pred_qsub2_catalan {q : ℕ} (hq : 5 ≤ q) :
    Paper12.boolF q (q - 1) (q - 2) = (catalan (q - 2) : ℤ) := by
  rw [Paper12BoolClassA.boolF_pred_qsub2_formula hq]
  have hmid := Paper12BoolClassA.choose_pred_middle hq
  have hout := Paper12BoolClassA.choose_pred_outer_one (by omega : 5 ≤ q)
  have hmidZ : (Nat.choose (2 * q - 4) (q - 2) : ℤ) =
      2 * (Nat.choose (2 * q - 5) (q - 2) : ℤ) := by exact_mod_cast hmid
  have houtZ : (Nat.choose (2 * q - 3) (q - 1) : ℤ) =
      (Nat.choose (2 * q - 4) (q - 2) : ℤ) +
        (Nat.choose (2 * q - 4) (q - 1) : ℤ) := by exact_mod_cast hout
  have hcat := Paper12.two_choose_sub_catalan (q - 2)
  have he1 : 2 * (q - 2) = 2 * q - 4 := by omega
  have he2 : 2 * (q - 2) + 1 = 2 * q - 3 := by omega
  have he3 : q - 2 + 1 = q - 1 := by omega
  rw [he2, he1, he3] at hcat
  linarith

/-- Both boundary values of the terminal Boolean value are Catalan. -/
lemma boolF_boundary_qsub2_catalan {q n : ℕ} (hq : 5 ≤ q)
    (hn : n = q - 1 ∨ n = q) :
    Paper12.boolF q n (q - 2) = (catalan (q - 2) : ℤ) := by
  rcases hn with h | h
  · subst n
    exact boolF_pred_qsub2_catalan hq
  · subst n
    have hmax := (Paper12.thm_boolnq hq).1
    have hmax' := Paper12.lem_boolmaxF (q := q) (n := q) (by omega)
      (by omega) (by omega) (by omega)
    rw [hmax'] at hmax
    exact hmax

/-- **Lemma `lem:boundaryvalues`**.  Monotonicity is non-strict, as proved by
the binomial ratio argument; the displayed values are exact integers. -/
theorem lem_boundaryvalues {q n : ℕ} (hq : 11 ≤ q)
    (hn : n = q - 1 ∨ n = q) :
    (∀ k : ℕ, 2 ≤ k → k + 1 ≤ q - 2 →
      Fq q n k ≤ Fq q n (k + 1)) ∧
    Fq q n (q - 2) = (catalan (q - 2) : ℤ) ∧
    Fq q n (q - 1) = 0 ∧
    Slack q (q - 1) = (catalan (q - 2) : ℤ) - (((q - 1 : ℕ) : ℤ) ^ 2) ∧
    Slack q q = 0 := by
  have hn2 : 2 ≤ n := by rcases hn with h | h <;> omega
  have hceil : (q + 3) / 2 ≤ n := by rcases hn with h | h <;> omega
  refine ⟨?_, boolF_boundary_qsub2_catalan (by omega) hn,
    (Paper12.lem_boolident (q := q) (n := n) (by omega) hn2).2.1, ?_, ?_⟩
  · intro k hk2 hk
    change Paper12.boolF q n k ≤ Paper12.boolF q n (k + 1)
    rw [Paper12.boolF_eq_boolA_sub (by omega) hn2 (by omega) (by omega),
      Paper12.boolF_eq_boolA_sub (by omega) hn2 (by omega) (by omega)]
    exact sub_le_sub_right
      (Paper12.boolA_step_up (q := q) (n := n) (k := k) (by omega) hn2
        hceil hk2 (by omega)) _
  · rw [slack_eq_bool_slack (q := q) (n := q - 1) (by omega),
      Paper12BoolClassA.slack_pred_eq_max_sub_sq (by omega),
      Paper12BoolClassA.maxBoolF_pred (by omega),
      ← Paper12BoolClassA.boolF_pred_qsub2_eq_boolPredValue (by omega),
      boolF_pred_qsub2_catalan (by omega)]
  · rw [slack_eq_bool_slack (q := q) (n := q) (by omega)]
    have h := Paper12.lem_booldeltaQ (Q := q) (by omega)
    unfold Paper12.slack
    rw [h.1, h.2]
    ring

end

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- The coefficient `alpha` in the predecessor-boundary measure estimate. -/
def boundaryAlpha (q : ℕ) : ℚ :=
  ((q : ℚ) - 7) * ((q : ℚ) - 2) / (2 * (2 * (q : ℚ) - 5))

/-- Exact rational Catalan recurrence, in the form used at the boundary. -/
lemma catalan_succ_cast (r : ℕ) :
    ((r : ℚ) + 2) * (catalan (r + 1) : ℚ) =
      2 * (2 * (r : ℚ) + 1) * (catalan r : ℚ) := by
  have h0 := succ_mul_catalan_eq_centralBinom r
  have h1 := succ_mul_catalan_eq_centralBinom (r + 1)
  have hc := Nat.succ_mul_centralBinom_succ r
  have h0Q : (((r + 1) * catalan r : ℕ) : ℚ) = (r.centralBinom : ℚ) := by
    exact_mod_cast h0
  have h1Q : (((r + 1 + 1) * catalan (r + 1) : ℕ) : ℚ) =
      ((r + 1).centralBinom : ℚ) := by exact_mod_cast h1
  have hcQ : (((r + 1) * (r + 1).centralBinom : ℕ) : ℚ) =
      ((2 * (2 * r + 1) * r.centralBinom : ℕ) : ℚ) := by exact_mod_cast hc
  push_cast at h0Q h1Q hcQ
  have hr : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  apply (mul_left_cancel₀ (ne_of_gt hr))
  calc
    ((r : ℚ) + 1) * (((r : ℚ) + 2) * (catalan (r + 1) : ℚ)) =
        2 * (2 * (r : ℚ) + 1) * (((r : ℚ) + 1) * (catalan r : ℚ)) := by
      calc
        ((r : ℚ) + 1) * (((r : ℚ) + 2) * (catalan (r + 1) : ℚ)) =
            ((r : ℚ) + 1) * (((r : ℚ) + 1 + 1) * (catalan (r + 1) : ℚ)) := by ring
        _ = ((r : ℚ) + 1) * ((r + 1).centralBinom : ℚ) := by rw [h1Q]
        _ = (2 * (2 * r + 1) * r.centralBinom : ℕ) := by exact_mod_cast hc
        _ = 2 * (2 * (r : ℚ) + 1) * (r.centralBinom : ℚ) := by push_cast; ring
        _ = 2 * (2 * (r : ℚ) + 1) * (((r : ℚ) + 1) * (catalan r : ℚ)) :=
          congrArg (fun x : ℚ => 2 * (2 * (r : ℚ) + 1) * x) h0Q.symm
    _ = ((r : ℚ) + 1) *
        (2 * (2 * (r : ℚ) + 1) * (catalan r : ℚ)) := by ring

lemma boundaryAlpha_mono {q : ℕ} (hq : 11 ≤ q) :
    boundaryAlpha q ≤ boundaryAlpha (q + 1) := by
  unfold boundaryAlpha
  have hqQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  push_cast
  rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (2 * (q : ℚ) - 5))
    (by push_cast; linarith : (0 : ℚ) < 2 * (2 * ((q : ℚ) + 1) - 5))]
  nlinarith

/-- The Catalan/alpha inequality used to close the predecessor boundary. -/
lemma boundary_catalan_growth {q : ℕ} (hq : 11 ≤ q) :
    4 * (((q : ℚ) - 1) ^ 2) ≤
      (catalan (q - 2) : ℚ) * (1 + boundaryAlpha q) := by
  induction q, hq using Nat.le_induction with
  | base =>
      norm_num [boundaryAlpha, catalan_eq_centralBinom_div, Nat.centralBinom,
        Nat.choose]
  | succ q hq ih =>
      have hqQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hrec := catalan_succ_cast (q - 2)
      have hcast : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      have hsucc : q - 2 + 1 = q - 1 := by omega
      rw [hcast, hsucc] at hrec
      have hrec' : (q : ℚ) * (catalan (q - 1) : ℚ) =
          2 * (2 * (q : ℚ) - 3) * (catalan (q - 2) : ℚ) := by
        convert hrec using 1 <;> ring
      have hcat0 : (0 : ℚ) ≤ (catalan (q - 2) : ℚ) := by positivity
      have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
      have hgrow : 3 * (catalan (q - 2) : ℚ) ≤ (catalan (q - 1) : ℚ) := by
        rw [← (mul_le_mul_iff_right₀ hqpos)]
        rw [hrec']
        nlinarith
      have ha := boundaryAlpha_mono hq
      have hα0 : 0 ≤ boundaryAlpha q := by
        unfold boundaryAlpha
        exact div_nonneg (mul_nonneg (by linarith) (by linarith))
          (by linarith : (0 : ℚ) ≤ 2 * (2 * (q : ℚ) - 5))
      have ha0 : 0 ≤ 1 + boundaryAlpha q := by linarith
      have hnext : (3 * (catalan (q - 2) : ℚ)) * (1 + boundaryAlpha q) ≤
          (catalan (q - 1) : ℚ) * (1 + boundaryAlpha (q + 1)) := by
        exact mul_le_mul hgrow (by linarith) ha0 (by positivity)
      have hsq : q + 1 - 2 = q - 1 := by omega
      rw [hsq]
      push_cast
      calc
        4 * (((q : ℚ) + 1) - 1) ^ 2 ≤
            3 * (4 * (((q : ℚ) - 1) ^ 2)) := by nlinarith
        _ ≤ 3 * ((catalan (q - 2) : ℚ) * (1 + boundaryAlpha q)) := by
          nlinarith
        _ = (3 * (catalan (q - 2) : ℚ)) * (1 + boundaryAlpha q) := by ring
        _ ≤ (catalan (q - 1) : ℚ) * (1 + boundaryAlpha (q + 1)) := hnext

/-- Algebraic closure at `n=q-1`, given the measure estimate and `theta≤3/4`. -/
theorem boundaryclose_pred_aux {q : ℕ} (hq : 11 ≤ q)
    (lam : ℕ → ℕ → ℚ) (theta : ℚ)
    (hmeasure : defectF q (q - 1) lam ≤
      (-boundaryAlpha q * (catalan (q - 2) : ℚ)) * (1 - theta) +
        (catalan (q - 2) : ℚ) * theta)
    (htheta : theta ≤ 3 / 4) :
    defectF q (q - 1) lam ≤ (Slack q (q - 1) : ℚ) := by
  have hval := (lem_boundaryvalues (q := q) (n := q - 1) hq (Or.inl rfl)).2.2.2.1
  have hgrow := boundary_catalan_growth hq
  have hqQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hcast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hslack : (Slack q (q - 1) : ℚ) =
      (catalan (q - 2) : ℚ) - ((q : ℚ) - 1) ^ 2 := by
    rw [hval]
    push_cast
    rw [hcast]
  have hα0 : 0 ≤ boundaryAlpha q := by
    unfold boundaryAlpha
    exact div_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith : (0 : ℚ) ≤ 2 * (2 * (q : ℚ) - 5))
  have ha0 : 0 ≤ 1 + boundaryAlpha q := by linarith
  have hcat0 : (0 : ℚ) ≤ (catalan (q - 2) : ℚ) := by positivity
  calc
    defectF q (q - 1) lam ≤
        (-boundaryAlpha q * (catalan (q - 2) : ℚ)) * (1 - theta) +
          (catalan (q - 2) : ℚ) * theta := hmeasure
    _ = (catalan (q - 2) : ℚ) * (theta * (1 + boundaryAlpha q) - boundaryAlpha q) := by ring
    _ ≤ (catalan (q - 2) : ℚ) * ((3 / 4) * (1 + boundaryAlpha q) - boundaryAlpha q) := by
      apply mul_le_mul_of_nonneg_left _ hcat0
      nlinarith [mul_le_mul_of_nonneg_right htheta ha0]
    _ ≤ (catalan (q - 2) : ℚ) - ((q : ℚ) - 1) ^ 2 := by nlinarith
    _ = (Slack q (q - 1) : ℚ) := hslack.symm

/-- Algebraic closure at `n=q`, given the measure estimate and the displayed
upper bound for `theta`. -/
theorem boundaryclose_self_aux {q : ℕ} (hq : 11 ≤ q)
    (lam : ℕ → ℕ → ℚ) (theta : ℚ)
    (hmeasure : defectF q q lam ≤
      (-(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ)) * (1 - theta) +
        (catalan (q - 2) : ℚ) * theta)
    (htheta : theta ≤ (3 * (q : ℚ) - 7) / (2 * (2 * (q : ℚ) - 5))) :
    defectF q q lam ≤ (Slack q q : ℚ) := by
  have hval := (lem_boundaryvalues (q := q) (n := q) hq (Or.inr rfl)).2.2.2.2
  have hqQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  let t : ℚ := ((q : ℚ) - 3) / ((q : ℚ) - 1)
  have ht0 : (3 * (q : ℚ) - 7) / (2 * (2 * (q : ℚ) - 5)) ≤ t := by
    dsimp [t]
    rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (2 * (q : ℚ) - 5))
      (by linarith : (0 : ℚ) < (q : ℚ) - 1)]
    nlinarith
  have htheta' : theta ≤ t := htheta.trans ht0
  have hcat0 : (0 : ℚ) ≤ (catalan (q - 2) : ℚ) := by positivity
  have hcoef : 0 ≤ (catalan (q - 2) : ℚ) * (1 + ((q : ℚ) - 3) / 2) := by
    exact mul_nonneg hcat0 (by nlinarith)
  have hzero : (-(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ)) * (1 - t) +
      (catalan (q - 2) : ℚ) * t = 0 := by
    dsimp [t]
    have hden : (q : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  calc
    defectF q q lam ≤
        (-(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ)) * (1 - theta) +
          (catalan (q - 2) : ℚ) * theta := hmeasure
    _ = -(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ) +
        theta * ((catalan (q - 2) : ℚ) * (1 + ((q : ℚ) - 3) / 2)) := by ring
    _ ≤ -(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ) +
        t * ((catalan (q - 2) : ℚ) * (1 + ((q : ℚ) - 3) / 2)) := by
      nlinarith [mul_le_mul_of_nonneg_right htheta' hcoef]
    _ = 0 := by rw [← hzero]; ring
    _ = (Slack q q : ℚ) := by rw [hval]; norm_num

end

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- Monotonicity of the Boolean values up to any index at most `q-2`. -/
lemma boolF_mono_upto {q n k l : ℕ} (hq : 11 ≤ q) (hn2 : 2 ≤ n)
    (hceil : (q + 3) / 2 ≤ n) (hk2 : 2 ≤ k) (hkl : k ≤ l)
    (hl : l ≤ q - 2) : Paper12.boolF q n k ≤ Paper12.boolF q n l := by
  refine Nat.le_induction (m := k)
    (motive := fun j _ => j ≤ q - 2 → Paper12.boolF q n k ≤ Paper12.boolF q n j)
    (fun _ => le_rfl) ?_ l hkl hl
  intro j hj ih hjle
  apply (ih (by omega)).trans
  rw [Paper12.boolF_eq_boolA_sub (by omega) hn2 (by omega) (by omega),
    Paper12.boolF_eq_boolA_sub (by omega) hn2 (by omega) (by omega)]
  exact sub_le_sub_right
    (Paper12.boolA_step_up (q := q) (n := n) (k := j) (by omega) hn2
      hceil (by omega) (by omega)) _

/-- The row-`q` value is below the row-`(q-3)` value at every `n≥2`. -/
lemma boolF_q_le_qsub3 {q n : ℕ} (hq : 11 ≤ q) (hn : 2 ≤ n) :
    Paper12.boolF q n q ≤ Paper12.boolF q n (q - 3) := by
  rw [Paper12.boolF_eq_boolA_sub (by omega) hn (by omega) le_rfl,
    Paper12.boolF_eq_boolA_sub (by omega) hn (by omega) (by omega)]
  have hAq : Paper12.boolA q n q = 0 := by simp [Paper12.boolA]
  have hA0 : 0 ≤ Paper12.boolA q n (q - 3) := by
    unfold Paper12.boolA
    have hc : ((q - 3 : ℕ) : ℤ) = (q : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hc]
    have hqZ : (11 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hcoef : (q : ℤ) - ((q : ℤ) - 3) = 3 := by ring
    rw [hcoef]
    positivity
  rw [hAq]
  linarith

lemma noBNeg_le_qsub3 {q n : ℕ} (hq : 11 ≤ q) (hn : 2 ≤ n) :
    Paper12.noBNeg q n ≤ Paper12.boolF q n (q - 3) :=
  (Paper12.lem_boolident (q := q) (n := n) (by omega) hn).2.2.2.le.trans
    (boolF_q_le_qsub3 hq hn)

/-- Every Boolean B-row value at a boundary is at most Catalan. -/
lemma boolF_le_boundary_catalan {q n k : ℕ} (hq : 11 ≤ q)
    (hn : n = q - 1 ∨ n = q) (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    Paper12.boolF q n k ≤ (catalan (q - 2) : ℤ) := by
  have hn2 : 2 ≤ n := by rcases hn with h | h <;> omega
  have hmax := Paper12.lem_boolmaxF (q := q) (n := n) (by omega) hn2
    (by rcases hn with h | h <;> omega) (by rcases hn with h | h <;> omega)
  calc
    Paper12.boolF q n k ≤ Paper12.maxBoolF q n :=
      Paper12.le_maxBoolF (by omega) hk2 hkq
    _ = Paper12.boolF q n (q - 2) := hmax
    _ = (catalan (q - 2) : ℤ) := boolF_boundary_qsub2_catalan (by omega) hn

lemma noBNeg_le_boundary_catalan {q n : ℕ} (hq : 11 ≤ q)
    (hn : n = q - 1 ∨ n = q) : Paper12.noBNeg q n ≤ (catalan (q - 2) : ℤ) := by
  have hn2 : 2 ≤ n := by rcases hn with h | h <;> omega
  exact (Paper12.lem_boolident (q := q) (n := n) (by omega) hn2).2.2.2.le.trans
    (boolF_le_boundary_catalan hq hn (by omega) le_rfl)

/-- Cast an integer Boolean table to a rational Boolean staircase. -/
lemma isBoolStair_intCast {q : ℕ} {b : ℕ → ℕ → ℤ}
    (hb : BooleanAllQ.IsBoolTable q b) :
    IsBoolStair q (fun r w => (b r w : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    have h := hb.zero r
    exact_mod_cast h
  · intro r w hr2 hrq hw1 hwW
    rcases hb.bool r w hr2 hrq hw1 hwW with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro r w hr2 hrq hw1 hwW
    exact_mod_cast hb.wmono r w hr2 hrq hw1 hwW
  · intro r w hr3 hrq hw1 hwW
    exact_mod_cast hb.rmono r w hr3 hrq hw1 hwW

/-- The rational LP defect on a cast integer table is the cast Boolean value. -/
lemma defectF_intCast (q n : ℕ) (b : ℕ → ℕ → ℤ) :
    defectF q n (fun r w => (b r w : ℚ)) = (BooleanAllQ.Fval n q b : ℚ) := by
  change Paper11.LP.defectF q n (fun r w => (b r w : ℚ)) = _
  unfold Paper11.LP.defectF Paper11.LP.tableAlpha Paper11.LP.tableC
  unfold BooleanAllQ.Fval BooleanAllQ.alphaQ BooleanAllQ.Cval
  push_cast
  have hpen (r : ℕ) : q + 1 - r - 1 = q - r := by omega
  simp only [GeneralProfileBands.gB_cast_eq_B, EnvelopeBoolean.B, BooleanAllQ.B,
    Paper6Corrected.rowW, BooleanAllQ.W, hpen]
  push_cast
  rfl

/-- Casting the rational defect to real gives the real threshold functional. -/
lemma fqR_cast_defectF (q n : ℕ) (lam : ℕ → ℕ → ℚ) :
    Paper5RealBoolean.FqR n q (fun r w => (lam r w : ℝ)) =
      (defectF q n lam : ℝ) := by
  change _ = (Paper11.LP.defectF q n lam : ℝ)
  unfold Paper5RealBoolean.FqR Paper11.LP.defectF
  unfold Paper11.LP.tableAlpha Paper11.LP.tableC
  push_cast
  have hpen (r : ℕ) : q + 1 - r - 1 = q - r := by omega
  simp only [Paper5RealBoolean.B_cast_eq_gB, Paper6Corrected.rowW,
    BooleanAllQ.W, hpen]

end

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- A B-row among the last three rows forces its top entry below
`lambda_(q-2,3)` by the staircase monotonicities. -/
lemma last_top_le_lambda_qsub2_three {q k : ℕ} {lam : ℕ → ℕ → ℝ}
    (hq : 11 ≤ q) (hlam : Paper5RealBoolean.IsNormTable q lam)
    (hk2 : 2 ≤ k) (hkq : k ≤ q) (hklast : q - 2 ≤ k) :
    lam k (Paper6Corrected.rowW q k) ≤ lam (q - 2) 3 := by
  have hk : k = q - 2 ∨ k = q - 1 ∨ k = q := by omega
  rcases hk with h | h | h
  · subst k
    have hW : Paper6Corrected.rowW q (q - 2) = 3 := by
      unfold Paper6Corrected.rowW
      omega
    rw [hW]
  · subst k
    have hr : lam (q - 1) 2 ≤ lam (q - 2) 2 := by
      have h := hlam.rmono (q - 1) 2 (by omega) (by omega) (by omega) (by omega)
      simpa only [show q - 1 - 1 = q - 2 by omega] using h
    have hw : lam (q - 2) 2 ≤ lam (q - 2) 3 :=
      hlam.wmono (q - 2) 2 (by omega) (by omega) (by omega) (by omega)
    have hW : Paper6Corrected.rowW q (q - 1) = 2 := by
      unfold Paper6Corrected.rowW
      omega
    rw [hW]
    exact hr.trans hw
  · subst k
    have hr1 : lam q 1 ≤ lam (q - 1) 1 := by
      have h := hlam.rmono q 1 (by omega) (by omega) (by omega) (by omega)
      simpa only [show q - 1 = q - 1 by rfl] using h
    have hr2 : lam (q - 1) 1 ≤ lam (q - 2) 1 := by
      have h := hlam.rmono (q - 1) 1 (by omega) (by omega) (by omega) (by omega)
      simpa only [show q - 1 - 1 = q - 2 by omega] using h
    have hw12 : lam (q - 2) 1 ≤ lam (q - 2) 2 :=
      hlam.wmono (q - 2) 1 (by omega) (by omega) (by omega) (by omega)
    have hw23 : lam (q - 2) 2 ≤ lam (q - 2) 3 :=
      hlam.wmono (q - 2) 2 (by omega) (by omega) (by omega) (by omega)
    have hW : Paper6Corrected.rowW q q = 1 := by
      unfold Paper6Corrected.rowW
      omega
    rw [hW]
    exact (hr1.trans hr2).trans (hw12.trans hw23)

/-- Pointwise Boolean threshold bound at the two boundary values of `n`.
Below `lambda_(q-2,3)` the uniform Catalan bound applies; above it all
remaining B-rows are at most the `(q-3)`-row value. -/
lemma threshold_pointwise_boundary {q n : ℕ} {lam : ℕ → ℕ → ℝ}
    (hq : 11 ≤ q) (hn : n = q - 1 ∨ n = q)
    (hlam : Paper5RealBoolean.IsNormTable q lam) (theta : ℝ) :
    Paper5RealBoolean.FqR n q (Paper5RealBoolean.threshR lam theta) ≤
      if theta ≤ lam (q - 2) 3 then (catalan (q - 2) : ℝ)
      else (Fq q n (q - 3) : ℝ) := by
  have hn2 : 2 ≤ n := by rcases hn with h | h <;> omega
  have hceil : (q + 3) / 2 ≤ n := by rcases hn with h | h <;> omega
  let b : ℕ → ℕ → ℤ := Paper5RealBoolean.threshInt lam theta
  let bQ : ℕ → ℕ → ℚ := fun r w => (b r w : ℚ)
  have hb : BooleanAllQ.IsBoolTable q b := Paper5RealBoolean.isBoolTable_thresh hlam theta
  have hbQ : IsBoolStair q bQ := isBoolStair_intCast hb
  have hid : (BooleanAllQ.Fval n q b : ℝ) = (defectF q n bQ : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (defectF_intCast q n b)
    change (defectF q n bQ : ℝ) = _ at h
    push_cast at h
    exact h.symm
  have hcases := Paper11.LP.defectF_bool_cases (q := q) (n := n)
    (by omega) hn2 bQ hbQ
  rw [Paper5RealBoolean.FqR_thresh_eq, hid]
  by_cases htheta : theta ≤ lam (q - 2) 3
  · simp only [htheta, if_true]
    rcases hcases with hno | ⟨k, hk, heq, htop, hpen⟩
    · have hle : Paper11.LP.noBDefect q n ≤ (catalan (q - 2) : ℤ) := by
        simpa [Paper11.LP.noBDefect, Paper12.noBNeg] using
          (noBNeg_le_boundary_catalan (q := q) (n := n) hq hn)
      have hleQ : (Paper11.LP.noBDefect q n : ℚ) ≤ (catalan (q - 2) : ℚ) := by
        exact_mod_cast hle
      have h := hno.trans hleQ
      exact_mod_cast h
    · have hk' := Finset.mem_Icc.mp hk
      have hle : Paper11.LP.boolDefect q n k ≤ (catalan (q - 2) : ℤ) := by
        simpa [Paper11.LP.boolDefect, Paper11.booleanDefectTerm] using
          (boolF_le_boundary_catalan (q := q) (n := n) (k := k) hq hn hk'.1 hk'.2)
      change (Paper11.LP.defectF q n bQ : ℝ) ≤ (catalan (q - 2) : ℝ)
      rw [heq]
      exact_mod_cast hle
  · simp only [htheta, if_false]
    rcases hcases with hno | ⟨k, hk, heq, htop, hpen⟩
    · have hle : Paper11.LP.noBDefect q n ≤ Fq q n (q - 3) := by
        simpa [Paper11.LP.noBDefect, Paper12.noBNeg, Fq,
          Paper11.booleanDefectTerm] using (noBNeg_le_qsub3 (q := q) (n := n) hq hn2)
      have hleQ : (Paper11.LP.noBDefect q n : ℚ) ≤ (Fq q n (q - 3) : ℚ) := by
        exact_mod_cast hle
      have h := hno.trans hleQ
      exact_mod_cast h
    · have hk' := Finset.mem_Icc.mp hk
      by_cases hklow : k ≤ q - 3
      · have hle : Paper11.LP.boolDefect q n k ≤ Fq q n (q - 3) := by
          simpa [Paper11.LP.boolDefect, Fq, Paper11.booleanDefectTerm] using
            (boolF_mono_upto (q := q) (n := n) (k := k) (l := q - 3)
              hq hn2 hceil hk'.1 hklow (by omega))
        change (Paper11.LP.defectF q n bQ : ℝ) ≤ (Fq q n (q - 3) : ℝ)
        rw [heq]
        exact_mod_cast hle
      · exfalso
        apply htheta
        change (b k (Paper6Corrected.rowW q k) : ℚ) = 1 at htop
        have htopZ : b k (Paper6Corrected.rowW q k) = 1 := by
          exact_mod_cast htop
        have hw0 : Paper6Corrected.rowW q k ≠ 0 := by
          unfold Paper6Corrected.rowW
          omega
        have hθk : theta ≤ lam k (Paper6Corrected.rowW q k) := by
          by_contra hnot
          simp [b, Paper5RealBoolean.threshInt, hw0, hnot] at htopZ
        exact hθk.trans (last_top_le_lambda_qsub2_three hq hlam hk'.1 hk'.2 (by omega))

end

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- A rational staircase table casts to a normalized real table. -/
lemma isNormTable_cast {q : ℕ} {lam : ℕ → ℕ → ℚ}
    (hlam : IsStairTable q lam) :
    Paper5RealBoolean.IsNormTable q (fun r w => (lam r w : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have h := hlam.zero r
    exact_mod_cast h
  · intro r w hr2 hrq hw1 hwW
    exact_mod_cast hlam.nonneg r w hr2 hrq hw1 hwW
  · intro r w hr2 hrq hw1 hwW
    exact_mod_cast hlam.le_one r w hr2 hrq hw1 hwW
  · intro r w hr2 hrq hw1 hwW
    exact_mod_cast hlam.wmono r w hr2 hrq hw1 hwW
  · intro r w hr3 hrq hw1 hwW
    exact_mod_cast hlam.rmono r w hr3 hrq hw1 hwW

/-- The real threshold-measure estimate with `M=F_q^(q-3)`. -/
theorem fqR_boundary_measure_qsub3 {q n : ℕ} {lam : ℕ → ℕ → ℝ}
    (hq : 11 ≤ q) (hn : n = q - 1 ∨ n = q)
    (hlam : Paper5RealBoolean.IsNormTable q lam) :
    Paper5RealBoolean.FqR n q lam ≤
      (Fq q n (q - 3) : ℝ) * (1 - lam (q - 2) 3) +
        (catalan (q - 2) : ℝ) * lam (q - 2) 3 := by
  let theta0 : ℝ := lam (q - 2) 3
  let M : ℝ := (Fq q n (q - 3) : ℝ)
  let F : ℝ := (catalan (q - 2) : ℝ)
  let g : ℝ → ℝ := fun theta =>
    M + (F - M) * (if theta ≤ theta0 then (1 : ℝ) else 0)
  have ht0 : 0 ≤ theta0 := by
    dsimp [theta0]
    exact hlam.nonneg (q - 2) 3 (by omega) (by omega) (by omega) (by omega)
  have ht1 : theta0 ≤ 1 := by
    dsimp [theta0]
    exact hlam.le_one (q - 2) 3 (by omega) (by omega) (by omega) (by omega)
  have hg : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    dsimp [g]
    exact intervalIntegrable_const.add
      ((RealEnvelope.intervalIntegrable_indicator_le theta0).const_mul (F - M))
  have hpoint : ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      Paper5RealBoolean.FqR n q (Paper5RealBoolean.threshR lam theta) ≤ g theta := by
    intro theta _
    have h := threshold_pointwise_boundary hq hn hlam theta
    by_cases ht : theta ≤ theta0
    · simpa [g, theta0, M, F, ht] using h
    · simpa [g, theta0, M, F, ht] using h
  have hInt := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := fun theta => Paper5RealBoolean.FqR n q (Paper5RealBoolean.threshR lam theta))
    (g := g) (by norm_num) (Paper5RealBoolean.intervalIntegrable_FqR_thresh lam n)
    hg hpoint
  have hgint : (∫ theta in (0 : ℝ)..1, g theta) = M + (F - M) * theta0 := by
    dsimp [g]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((RealEnvelope.intervalIntegrable_indicator_le theta0).const_mul (F - M))]
    rw [intervalIntegral.integral_const_mul,
      RealEnvelope.integral_indicator_le theta0 ht0 ht1,
      intervalIntegral.integral_const]
    simp
  rw [hgint, Paper5RealBoolean.integral_FqR_thresh hlam] at hInt
  dsimp [M, F, theta0] at hInt
  convert hInt using 1 <;> ring

/-- Rational form of the boundary measure estimate, with the row-`(q-3)`
value still unexpanded. -/
theorem defectF_boundary_measure_qsub3 {q n : ℕ} (hq : 11 ≤ q)
    (hn : n = q - 1 ∨ n = q) (lam : ℕ → ℕ → ℚ)
    (hlam : IsStairTable q lam) :
    defectF q n lam ≤ (Fq q n (q - 3) : ℚ) * (1 - lam (q - 2) 3) +
      (catalan (q - 2) : ℚ) * lam (q - 2) 3 := by
  have hreal := fqR_boundary_measure_qsub3 (q := q) (n := n)
    (lam := fun r w => (lam r w : ℝ)) hq hn (isNormTable_cast hlam)
  rw [fqR_cast_defectF] at hreal
  exact_mod_cast hreal

end

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- Closed form of the penultimate negative row at `n=q`. -/
lemma fq_self_qsub3_formula {q : ℕ} (hq : 11 ≤ q) :
    (Fq q q (q - 3) : ℚ) =
      -(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ) := by
  have hform := (Paper12.lem_boolident (q := q) (n := q) (by omega)
    (by omega)).1 (q - 3) (by omega) (by omega)
  change (Paper12.boolF q q (q - 3) : ℚ) = _
  rw [hform]
  have harg1 : q + (q - 3) - 2 = 2 * q - 5 := by omega
  have harg2 : q + q - 3 = 2 * q - 3 := by omega
  have hsym := Paper12BoolClassA.choose_pred_symm (by omega : 5 ≤ q)
  rw [harg1, harg2, ← hsym]
  push_cast
  have hcast : ((q - 3 : ℕ) : ℚ) = (q : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast]
  have hmid := Paper12BoolClassA.choose_pred_middle (by omega : 5 ≤ q)
  have hmidQ : (Nat.choose (2 * q - 4) (q - 2) : ℚ) =
      2 * (Nat.choose (2 * q - 5) (q - 2) : ℚ) := by exact_mod_cast hmid
  have hcat := Paper12.two_choose_sub_catalan (q - 2)
  have he1 : 2 * (q - 2) = 2 * q - 4 := by omega
  have he2 : 2 * (q - 2) + 1 = 2 * q - 3 := by omega
  have he3 : q - 2 + 1 = q - 1 := by omega
  rw [he2, he1, he3] at hcat
  have hcatQ : 2 * (Nat.choose (2 * q - 4) (q - 2) : ℚ) -
      (Nat.choose (2 * q - 3) (q - 1) : ℚ) = (catalan (q - 2) : ℚ) := by
    exact_mod_cast hcat
  have hcentral := succ_mul_catalan_eq_centralBinom (q - 2)
  have hcentralQ : (((q - 2 + 1) * catalan (q - 2) : ℕ) : ℚ) =
      (Nat.choose (2 * (q - 2)) (q - 2) : ℚ) := by exact_mod_cast hcentral
  rw [he1, he3] at hcentralQ
  push_cast at hcentralQ
  have hcast1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast1] at hcentralQ
  nlinarith

/-- Closed form of the penultimate negative row at `n=q-1`. -/
lemma fq_pred_qsub3_formula {q : ℕ} (hq : 11 ≤ q) :
    (Fq q (q - 1) (q - 3) : ℚ) =
      -boundaryAlpha q * (catalan (q - 2) : ℚ) := by
  have hform := (Paper12.lem_boolident (q := q) (n := q - 1) (by omega)
    (by omega)).1 (q - 3) (by omega) (by omega)
  change (Paper12.boolF q (q - 1) (q - 3) : ℚ) = _
  rw [hform]
  have harg1 : q - 1 + (q - 3) - 2 = 2 * q - 6 := by omega
  have harg2 : q - 1 + q - 3 = 2 * q - 4 := by omega
  rw [harg1, harg2]
  push_cast
  have hcast : ((q - 3 : ℕ) : ℚ) = (q : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast]
  have hmid := Paper12BoolClassA.choose_pred_middle (by omega : 5 ≤ q)
  have hmidQ : (Nat.choose (2 * q - 4) (q - 2) : ℚ) =
      2 * (Nat.choose (2 * q - 5) (q - 2) : ℚ) := by exact_mod_cast hmid
  have hcat := boolF_pred_qsub2_catalan (q := q) (by omega)
  rw [Paper12BoolClassA.boolF_pred_qsub2_formula (by omega)] at hcat
  have hcatQ : 2 * (Nat.choose (2 * q - 5) (q - 2) : ℚ) -
      (Nat.choose (2 * q - 4) (q - 1) : ℚ) = (catalan (q - 2) : ℚ) := by
    exact_mod_cast hcat
  have hcentral := succ_mul_catalan_eq_centralBinom (q - 2)
  have he1 : 2 * (q - 2) = 2 * q - 4 := by omega
  have he3 : q - 2 + 1 = q - 1 := by omega
  have hcentralQ : (((q - 2 + 1) * catalan (q - 2) : ℕ) : ℚ) =
      (Nat.choose (2 * (q - 2)) (q - 2) : ℚ) := by exact_mod_cast hcentral
  rw [he1, he3] at hcentralQ
  push_cast at hcentralQ
  have hcast1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast1] at hcentralQ
  have hD : (Nat.choose (2 * q - 4) (q - 1) : ℚ) =
      ((q : ℚ) - 2) * (catalan (q - 2) : ℚ) := by
    nlinarith
  have hE0 := succ_mul_catalan_eq_centralBinom (q - 3)
  have hE0Q : (((q - 3 + 1) * catalan (q - 3) : ℕ) : ℚ) =
      (Nat.choose (2 * (q - 3)) (q - 3) : ℚ) := by exact_mod_cast hE0
  have he4 : q - 3 + 1 = q - 2 := by omega
  have he5 : 2 * (q - 3) = 2 * q - 6 := by omega
  rw [he4, he5] at hE0Q
  push_cast at hE0Q
  rw [hcast2] at hE0Q
  have hrec := catalan_succ_cast (q - 3)
  have hrcast : ((q - 3 : ℕ) : ℚ) = (q : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hrcast, he4] at hrec
  have hrec' : ((q : ℚ) - 1) * (catalan (q - 2) : ℚ) =
      2 * (2 * (q : ℚ) - 5) * (catalan (q - 3) : ℚ) := by
    convert hrec using 1 <;> ring
  have hE : (Nat.choose (2 * q - 6) (q - 3) : ℚ) =
      ((q : ℚ) - 2) * (catalan (q - 3) : ℚ) := by
    rw [← hE0Q]
  have hErel : 2 * (2 * (q : ℚ) - 5) * (Nat.choose (2 * q - 6) (q - 3) : ℚ) =
      ((q : ℚ) - 2) * ((q : ℚ) - 1) * (catalan (q - 2) : ℚ) := by
    calc
      2 * (2 * (q : ℚ) - 5) * (Nat.choose (2 * q - 6) (q - 3) : ℚ) =
          2 * (2 * (q : ℚ) - 5) * (((q : ℚ) - 2) * (catalan (q - 3) : ℚ)) := by rw [hE]
      _ = ((q : ℚ) - 2) *
          (2 * (2 * (q : ℚ) - 5) * (catalan (q - 3) : ℚ)) := by ring
      _ = ((q : ℚ) - 2) * (((q : ℚ) - 1) * (catalan (q - 2) : ℚ)) := by rw [← hrec']
      _ = ((q : ℚ) - 2) * ((q : ℚ) - 1) * (catalan (q - 2) : ℚ) := by ring
  have hqQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hden : 2 * (2 * (q : ℚ) - 5) ≠ 0 := by linarith
  have hden' : (q : ℚ) * 2 - 5 ≠ 0 := by linarith
  rw [hD]
  unfold boundaryAlpha
  field_simp [hden']
  nlinarith

end

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

noncomputable section

/-- The exact negative row bound from `lem:boundarymeasure`. -/
def boundaryM (q n : ℕ) : ℚ :=
  if n = q - 1 then -boundaryAlpha q * (catalan (q - 2) : ℚ)
  else -(((q : ℚ) - 3) / 2) * (catalan (q - 2) : ℚ)

/-- **Measure half of `lem:boundarymeasure`**, for every rational staircase. -/
theorem lem_boundarymeasure_core {q n : ℕ} (hq : 11 ≤ q)
    (hn : n = q - 1 ∨ n = q) (lam : ℕ → ℕ → ℚ)
    (hlam : IsStairTable q lam) :
    defectF q n lam ≤ boundaryM q n * (1 - lam (q - 2) 3) +
      (catalan (q - 2) : ℚ) * lam (q - 2) 3 := by
  have h := defectF_boundary_measure_qsub3 hq hn lam hlam
  rcases hn with h | h
  · subst n
    rw [fq_pred_qsub3_formula hq] at h
    simpa [boundaryM] using h
  · subst n
    rw [fq_self_qsub3_formula hq] at h
    simpa only [boundaryM, if_neg (show q ≠ q - 1 by omega)] using h

/-- The remaining part (ii) of `lem:rhobound`, after its finite maximum has
been evaluated at `b₃=1`.  It is an explicit proposition, not an axiom. -/
def RhoBoundIIBoundary : Prop :=
  ∀ S : NS, 11 ≤ S.q → S.p (S.q - 1) = 0 →
    (S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q) →
    S.p 1 + S.p 2 + S.p 3 = S.Pleft.card → 1 ≤ S.p 3 →
    gLam S (S.q - 2) 3 ≤
      if S.Pleft.card = S.q - 1 then
        ((S.q : ℚ) - 3) * (3 * (S.q : ℚ) - 8) /
          ((2 * (S.q : ℚ) - 5) * (2 * (S.q : ℚ) - 6))
      else (3 * (S.q : ℚ) - 7) / (2 * (2 * (S.q : ℚ) - 5))

/-- Full semigroup form of `lem:boundarymeasure`, conditional only on the
explicit rhobound(ii) proposition above. -/
theorem lem_boundarymeasure (hrhoII : RhoBoundIIBoundary)
    {q : ℕ} (hq : 11 ≤ q) (S : NS) (hqS : S.q = q)
    (hp : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = q - 1 ∨ S.Pleft.card = q) :
    defectF q S.Pleft.card (gLam S) ≤
        boundaryM q S.Pleft.card * (1 - gLam S (q - 2) 3) +
          (catalan (q - 2) : ℚ) * gLam S (q - 2) 3 ∧
      (S.p 1 + S.p 2 + S.p 3 < S.Pleft.card →
        gLam S (q - 2) 3 ≤ ((S.Pleft.card : ℚ) - 2) /
          ((S.Pleft.card : ℚ) + (q : ℚ) - 4)) ∧
      (S.p 1 + S.p 2 + S.p 3 = S.Pleft.card → 1 ≤ S.p 3 →
        gLam S (q - 2) 3 ≤
          if S.Pleft.card = q - 1 then
            ((q : ℚ) - 3) * (3 * (q : ℚ) - 8) /
              ((2 * (q : ℚ) - 5) * (2 * (q : ℚ) - 6))
          else (3 * (q : ℚ) - 7) / (2 * (2 * (q : ℚ) - 5))) := by
  have hn2 : 2 ≤ S.Pleft.card := by rcases hn with h | h <;> omega
  have hlam : IsStairTable q (gLam S) := by
    rw [← hqS]
    exact Paper8.isStairTable_gLam S (by omega) hn2
  refine ⟨lem_boundarymeasure_core hq hn _ hlam, ?_, ?_⟩
  · intro hP3
    have h := lem_rhobound_i S (by omega) hP3
    simpa [hqS] using h
  · intro hP3 hp3
    have h := hrhoII S (by omega) (by simpa [hqS] using hp)
      (by simpa [hqS] using hn) hP3 hp3
    simpa [hqS] using h

/-- **`lem:boundaryclose`**.  The two profile alternatives are precisely the
ones to which rhobound(i)/(ii) apply; the exceptional support case is handled
separately in `thm:qboundary`. -/
theorem lem_boundaryclose (hrhoII : RhoBoundIIBoundary)
    {q : ℕ} (hq : 11 ≤ q) (S : NS) (hqS : S.q = q)
    (hp : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = q - 1 ∨ S.Pleft.card = q)
    (hcase : S.p 1 + S.p 2 + S.p 3 < S.Pleft.card ∨
      (S.p 1 + S.p 2 + S.p 3 = S.Pleft.card ∧ 1 ≤ S.p 3)) :
    defectF q S.Pleft.card (gLam S) ≤ (Slack q S.Pleft.card : ℚ) := by
  have hn2 : 2 ≤ S.Pleft.card := by rcases hn with h | h <;> omega
  have hlam : IsStairTable q (gLam S) := by
    rw [← hqS]
    exact Paper8.isStairTable_gLam S (by omega) hn2
  have hmeasure := lem_boundarymeasure_core hq hn (gLam S) hlam
  have hqQ : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpS : S.p (S.q - 1) = 0 := by simpa [hqS] using hp
  have hnS : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q := by
    simpa [hqS] using hn
  rcases hn with h | h
  · rw [h] at hmeasure ⊢
    apply boundaryclose_pred_aux hq (gLam S) (gLam S (q - 2) 3)
    · simpa [boundaryM] using hmeasure
    · rcases hcase with hlow | ⟨heq, hp3⟩
      · have hθ := lem_rhobound_i S (by omega) hlow
        have hcast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hθ' : gLam S (q - 2) 3 ≤
            ((q : ℚ) - 3) / (2 * (q : ℚ) - 5) := by
          have he : (((q - 1 : ℕ) : ℚ) - 2) /
              (((q - 1 : ℕ) : ℚ) + (q : ℚ) - 4) =
              ((q : ℚ) - 3) / (2 * (q : ℚ) - 5) := by
            rw [hcast]
            ring
          rw [h, hqS, he] at hθ
          exact hθ
        apply hθ'.trans
        rw [div_le_iff₀ (by linarith : (0 : ℚ) < 2 * (q : ℚ) - 5)]
        nlinarith
      · have hθ := hrhoII S (by omega) hpS hnS heq hp3
        rw [h, hqS] at hθ
        simp only [if_true] at hθ
        apply hθ.trans
        rw [div_le_iff₀ (mul_pos (by linarith) (by linarith) : (0 : ℚ) <
          (2 * (q : ℚ) - 5) * (2 * (q : ℚ) - 6))]
        nlinarith
  · rw [h] at hmeasure ⊢
    apply boundaryclose_self_aux hq (gLam S) (gLam S (q - 2) 3)
    · simpa only [boundaryM, if_neg (show q ≠ q - 1 by omega)] using hmeasure
    · rcases hcase with hlow | ⟨heq, hp3⟩
      · have hθ := lem_rhobound_i S (by omega) hlow
        have hθ' : gLam S (q - 2) 3 ≤
            ((q : ℚ) - 2) / (2 * (q : ℚ) - 4) := by
          have he : ((q : ℚ) - 2) / ((q : ℚ) + (q : ℚ) - 4) =
              ((q : ℚ) - 2) / (2 * (q : ℚ) - 4) := by ring
          rw [h, hqS, he] at hθ
          exact hθ
        apply hθ'.trans
        rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (q : ℚ) - 4)
          (by linarith : (0 : ℚ) < 2 * (2 * (q : ℚ) - 5))]
        nlinarith
      · have hθ := hrhoII S (by omega) hpS hnS heq hp3
        rw [h, hqS] at hθ
        simp only [show q ≠ q - 1 by omega, if_false] at hθ
        exact hθ

end

end NumericalSemigroup.Paper12GapB
