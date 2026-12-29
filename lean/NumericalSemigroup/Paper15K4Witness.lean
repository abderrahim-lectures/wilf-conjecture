import NumericalSemigroup.Paper15K4WitnessData
import NumericalSemigroup.Paper10K4Witnesses
import NumericalSemigroup.Paper10K4

/-!
# Paper 15: the explicit `(1,10,20)` K4 realization

Every invariant below is proved from the literal Apéry certificate and the
project's `NS` definitions.  The separate non-near-miss assertion is not
silently included in this realization theorem.
-/

namespace Paper15.Concentrated.K4Witness

open NumericalSemigroup
open NumericalSemigroup.Paper10
open NumericalSemigroup.Section5
open Paper15.Concentrated.K4WitnessData

lemma mult : data.NS.mult = 74 := data.mult
lemma conductor : data.NS.conductor = 259 := data.conductor
lemma q : data.NS.q = 4 := by rw [data.q]; decide
lemma rho : data.NS.rho = 37 := by rw [data.rho]; decide
lemma Pleft : data.NS.Pleft = gens.toFinset := data.Pleft_eq (by decide) (by decide)

lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 74 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega

lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  K4.Witness.Pleft_eq_firstLevelPrims_of_q4 q concentrated

lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  K4.Witness.Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel

lemma Delta_eq : Delta data.NS = {9, 28, 30, 33} := by
  rw [Delta, Xlevel_one, mult]
  decide

lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
lemma alpha_one : data.NS.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
lemma alpha_two : data.NS.alpha 2 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
lemma alpha_three : data.NS.alpha 3 = 10 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

lemma H : Paper7.H data.NS = 16 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]

lemma dq : data.NS.dq = 36 := by rw [data.dq_count]; decide

lemma alpha_four : data.NS.alpha 4 = 20 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega

lemma L_card : data.NS.L.card = 28 := by rw [data.L_card]; decide
lemma p_four : data.NS.p 4 = 38 := by
  have h := data.NS.p_q_add_dq
  rw [q, dq, mult] at h
  omega

lemma W0 : data.NS.W0 = 33 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  decide

lemma W : data.NS.W = 945 := by
  have h := data.NS.wilf_eq_pq_add_W0
  rw [q, L_card, p_four, W0] at h
  norm_num at h ⊢
  exact h

/-- The exact witness and every numerical invariant in the realization part
of **`thm:k4realized`**. -/
theorem thm_k4realized_witness :
    data.NS.q = 4 ∧ data.NS.Pleft = firstLevelPrims data.NS ∧
      data.NS.Pleft.card = 5 ∧ data.NS.mult = 74 ∧ data.NS.rho = 37 ∧
      data.NS.alpha 2 = 1 ∧ data.NS.alpha 3 = 10 ∧ data.NS.alpha 4 = 20 ∧
      data.NS.L.card = 28 ∧ data.NS.p 4 = 38 ∧
      data.NS.W0 = 33 ∧ data.NS.W = 945 := by
  exact ⟨q, firstLevel, Pleft_card, mult, rho, alpha_two, alpha_three,
    alpha_four, L_card, p_four, W0, W⟩

/-- The signature formula `W₀ = ρ - 4` for `(1,10,20)`, which is the starting
point of the paper's separate non-near-miss argument. -/
theorem W0_eq_rho_sub_four (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5)
    (h2 : S.alpha 2 = 1) (h3 : S.alpha 3 = 10) (h4 : S.alpha 4 = 20) :
    S.W0 = (S.rho : ℤ) - 4 := by
  have h := NumericalSemigroup.Paper10.K4.W0_formula S hq hconc hk
  rw [h2, h3, h4] at h
  norm_num at h ⊢
  linarith

end Paper15.Concentrated.K4Witness

#print axioms Paper15.Concentrated.K4Witness.thm_k4realized_witness
#print axioms Paper15.Concentrated.K4Witness.W0_eq_rho_sub_four
