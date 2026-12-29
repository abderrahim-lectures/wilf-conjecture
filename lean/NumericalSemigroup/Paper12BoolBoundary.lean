import NumericalSemigroup.Paper12BoolTable

namespace Paper12Boolean

/-- At `n = q`, both adjacent defects vanish. -/
lemma slack_self {q : ℕ} (hq : 5 ≤ q) : Slack q q = 0 := by
  unfold Slack Delta
  rw [Bq_eq_Phi q q (by omega) (by omega),
    Bq_eq_Phi (q - 1) q (by omega) (by omega)]
  ring

/-- The maximizing index at `n = q` is `q-2`. -/
lemma maxF_self {q : ℕ} (hq : 17 ≤ q) :
    maxF q q = Fk q q (q - 2) := by
  exact maxF_mid q q hq (by omega) (by omega) (by omega)

/-- Structural proof of the `n = q` table failure. -/
theorem booltable_boundary_self_unconditional {q : ℕ} (hq : 17 ≤ q) :
    ¬ BoolCondition q q := by
  have hmax : maxF q q = Fk q q (q - 2) := maxF_self hq
  have hposS : 0 < FkS q q (q - 2) :=
    FkS_qm2_pos q q (by omega) (by omega) (by omega)
  have hpos : 0 < Fk q q (q - 2) := by
    rwa [Fk_eq_FkS q q (q - 2) (by omega) (by omega)]
  rw [BoolCondition, slack_self (by omega), hmax]
  have hmaxpos : 0 < max (Fk q q (q - 2)) (noB q q) :=
    lt_of_lt_of_le hpos (le_max_left _ _)
  omega

/-- At `n = q-1`, slack is the `(q-2)`-nd defect value minus `n^2`.
This is the exact arithmetic behind the second boundary failure. -/
lemma slack_pred {q : ℕ} (hq : 17 ≤ q) :
    Slack q (q - 1) = FkS q (q - 1) (q - 2) - (((q - 1 : ℕ) : ℤ) ^ 2) := by
  have hBq : Bq q (q - 1) =
      2 * ((((q - 1 : ℕ) : ℤ) ^ 2) -
        (Nat.choose ((q - 1) + q - 3) (q - 2) : ℤ)) :=
    Bq_mid q (q - 1) (by omega) (by omega) (by omega) (by omega)
  have hBqm1 : Bq (q - 1) (q - 1) = Phi (q - 1) (q - 1) :=
    Bq_eq_Phi (q - 1) (q - 1) (by omega) (by omega)
  have hp1 : Nat.choose ((q - 1) + q - 2) (q - 1) =
      Nat.choose ((q - 1) + q - 3) (q - 2) +
        Nat.choose ((q - 1) + q - 3) (q - 1) := by
    have h := Nat.choose_succ_succ ((q - 1) + q - 3) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    have ea : (q - 1) + q - 3 + 1 = (q - 1) + q - 2 := by omega
    have eb : q - 2 + 1 = q - 1 := by omega
    rw [ea, eb] at h
    exact h
  have hp2 : Nat.choose ((q - 1) + q - 3) (q - 2) =
      Nat.choose ((q - 1) + q - 4) (q - 3) +
        Nat.choose ((q - 1) + q - 4) (q - 2) := by
    have h := Nat.choose_succ_succ ((q - 1) + q - 4) (q - 3)
    simp only [Nat.succ_eq_add_one] at h
    have ea : (q - 1) + q - 4 + 1 = (q - 1) + q - 3 := by omega
    have eb : q - 3 + 1 = q - 2 := by omega
    rw [ea, eb] at h
    exact h
  have hp2symm : Nat.choose ((q - 1) + q - 4) (q - 3) =
      Nat.choose ((q - 1) + q - 4) (q - 2) := by
    have h := Nat.choose_symm (n := (q - 1) + q - 4) (k := q - 3) (by omega)
    have e : (q - 1) + q - 4 - (q - 3) = q - 2 := by omega
    rw [e] at h
    exact h.symm
  have hp3 : Nat.choose ((q - 1) + q - 3) (q - 1) =
      Nat.choose ((q - 1) + q - 4) (q - 2) +
        Nat.choose ((q - 1) + q - 4) (q - 1) := by
    have h := Nat.choose_succ_succ ((q - 1) + q - 4) (q - 2)
    simp only [Nat.succ_eq_add_one] at h
    have ea : (q - 1) + q - 4 + 1 = (q - 1) + q - 3 := by omega
    have eb : q - 2 + 1 = q - 1 := by omega
    rw [ea, eb] at h
    exact h
  have hp1Z : (Nat.choose ((q - 1) + q - 2) (q - 1) : ℤ) =
      (Nat.choose ((q - 1) + q - 3) (q - 2) : ℤ) +
        (Nat.choose ((q - 1) + q - 3) (q - 1) : ℤ) := by exact_mod_cast hp1
  have hp2Z : (Nat.choose ((q - 1) + q - 3) (q - 2) : ℤ) =
      (Nat.choose ((q - 1) + q - 4) (q - 3) : ℤ) +
        (Nat.choose ((q - 1) + q - 4) (q - 2) : ℤ) := by exact_mod_cast hp2
  have hp2symmZ : (Nat.choose ((q - 1) + q - 4) (q - 3) : ℤ) =
      (Nat.choose ((q - 1) + q - 4) (q - 2) : ℤ) := by exact_mod_cast hp2symm
  have hp3Z : (Nat.choose ((q - 1) + q - 3) (q - 1) : ℤ) =
      (Nat.choose ((q - 1) + q - 4) (q - 2) : ℤ) +
        (Nat.choose ((q - 1) + q - 4) (q - 1) : ℤ) := by exact_mod_cast hp3
  unfold Slack Delta
  rw [hBq, hBqm1]
  rw [FkS_qm2_eq q (q - 1) (by omega) (by omega)]
  unfold Phi
  simp only [show (q - 1) + (q - 1) - 2 = (q - 1) + q - 3 by omega,
    show q - 1 - 1 = q - 2 by omega]
  linarith

/-- The maximizing index at `n = q-1` is `q-2`. -/
lemma maxF_pred {q : ℕ} (hq : 17 ≤ q) :
    maxF q (q - 1) = Fk q (q - 1) (q - 2) := by
  exact maxF_mid q (q - 1) hq (by omega) (by omega) (by omega)

/-- Structural proof of the `n = q-1` table failure. -/
theorem booltable_boundary_pred_unconditional {q : ℕ} (hq : 17 ≤ q) :
    ¬ BoolCondition q (q - 1) := by
  have hmax : maxF q (q - 1) = Fk q (q - 1) (q - 2) := maxF_pred hq
  have hFk : Fk q (q - 1) (q - 2) = FkS q (q - 1) (q - 2) :=
    Fk_eq_FkS q (q - 1) (q - 2) (by omega) (by omega)
  rw [BoolCondition, slack_pred hq, hmax, hFk]
  have hbase : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast (show 0 < q - 1 by omega)
  have hsq : 0 < (((q - 1 : ℕ) : ℤ) ^ 2) := pow_pos hbase 2
  have hle : FkS q (q - 1) (q - 2) ≤
      max (FkS q (q - 1) (q - 2)) (noB q (q - 1)) := le_max_left _ _
  omega

/-- Both boundary failures in `prop:booltable`, without a finite premise. -/
theorem booltable_boundary_unconditional {q : ℕ} (hq : 17 ≤ q) :
    ¬ BoolCondition q (q - 1) ∧ ¬ BoolCondition q q :=
  ⟨booltable_boundary_pred_unconditional hq,
    booltable_boundary_self_unconditional hq⟩

#print axioms Paper12Boolean.slack_self
#print axioms Paper12Boolean.maxF_self
#print axioms Paper12Boolean.booltable_boundary_self_unconditional
#print axioms Paper12Boolean.slack_pred
#print axioms Paper12Boolean.maxF_pred
#print axioms Paper12Boolean.booltable_boundary_pred_unconditional
#print axioms Paper12Boolean.booltable_boundary_unconditional

end Paper12Boolean
