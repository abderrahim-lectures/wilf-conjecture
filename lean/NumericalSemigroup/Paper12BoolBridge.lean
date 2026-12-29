import NumericalSemigroup.Paper12Boolean
import NumericalSemigroup.Paper12BoolTable

namespace Paper12Boolean

open NumericalSemigroup

lemma project_boolF_eq_Fk (q n k : ℕ) :
    Paper12.boolF q n k = Fk q n k := rfl

lemma project_noBNeg_eq_noB (q n : ℕ) :
    Paper12.noBNeg q n = noB q n := by
  unfold Paper12.noBNeg noB
  ring

lemma project_bTerm_eq_bterm {q n k : ℕ} (hkq : k ≤ q) :
    Paper6Corrected.bTerm q n k = bterm q n k := by
  unfold Paper6Corrected.bTerm bterm
  rw [Nat.cast_sub hkq]

lemma project_Bq_eq_Bq {q n : ℕ} (hq : 1 ≤ q) :
    Paper6Corrected.Bq q n = Bq q n := by
  apply le_antisymm
  · apply Bq_ge_of_all q n _ hq
    intro k hk1 hkq
    rw [← project_bTerm_eq_bterm hkq]
    exact Paper6Corrected.Bq_le_bTerm hq hk1 hkq
  · obtain ⟨k, hk, hval⟩ := Paper6Corrected.exists_bTerm_eq_Bq (q := q) (n := n) hq
    have hk' := Finset.mem_Icc.mp hk
    calc
      Bq q n ≤ bterm q n k := Bq_le_bterm q n k hk'.1 hk'.2
      _ = Paper6Corrected.bTerm q n k := (project_bTerm_eq_bterm hk'.2).symm
      _ = Paper6Corrected.Bq q n := hval

lemma project_maxBoolF_eq_maxF {q n : ℕ} (hq : 2 ≤ q) :
    Paper12.maxBoolF q n = maxF q n := by
  apply le_antisymm
  · apply Paper12.maxBoolF_le_int hq
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [project_boolF_eq_Fk]
    exact le_maxF_of_mem q n k hk'.1 hk'.2
  · apply maxF_le q n hq
    intro k hk2 hkq
    rw [← project_boolF_eq_Fk]
    exact Paper12.le_maxBoolF hq hk2 hkq

lemma project_phi_eq_Phi (q n : ℕ) : Paper12.phi q n = Phi q n := rfl

lemma project_slack_eq_Slack {q n : ℕ} (hq : 2 ≤ q) :
    Paper12.slack q n = Slack q n := by
  unfold Paper12.slack Paper12.delta Slack Delta
  rw [project_Bq_eq_Bq (q := q) (n := n) (by omega),
    project_Bq_eq_Bq (q := q - 1) (n := n) (by omega)]
  rfl

lemma project_BoolCondition_iff {q n : ℕ} (hq : 4 ≤ q) :
    Paper12.BoolCondition q n ↔ BoolCondition q n := by
  unfold Paper12.BoolCondition BoolCondition
  rw [project_maxBoolF_eq_maxF (by omega), project_noBNeg_eq_noB,
    project_slack_eq_Slack (by omega)]

/-- Transport of the finite `n=3` predicate to the project `Finset` API. -/
lemma project_boolSmallNFailure3_of_archive (h : BoolSmallNFailure3) :
    ∀ q ∈ Finset.Icc 4 35, ¬ Paper12.BoolCondition q 3 := by
  intro q hq hhold
  have hq' := Finset.mem_Icc.mp hq
  exact h q hq ((project_BoolCondition_iff (q := q) (n := 3) (by omega)).mp hhold)

/-- Transport of the finite `n=4` predicate to the project `Finset` API. -/
lemma project_boolSmallNFailure4_of_archive (h : BoolSmallNFailure4) :
    ∀ q ∈ Finset.Icc 4 180, ¬ Paper12.BoolCondition q 4 := by
  intro q hq hhold
  have hq' := Finset.mem_Icc.mp hq
  exact h q hq ((project_BoolCondition_iff (q := q) (n := 4) (by omega)).mp hhold)

#print axioms Paper12Boolean.project_Bq_eq_Bq
#print axioms Paper12Boolean.project_maxBoolF_eq_maxF
#print axioms Paper12Boolean.project_slack_eq_Slack
#print axioms Paper12Boolean.project_BoolCondition_iff

end Paper12Boolean
