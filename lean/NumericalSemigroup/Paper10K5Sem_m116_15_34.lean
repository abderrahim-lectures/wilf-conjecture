import NumericalSemigroup.Paper10K5WitnessCommon
import NumericalSemigroup.Paper10K5Data_m116_15_34

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! Semantic certificate for (u,w)=(15,34), m=116, rho=12. -/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10
namespace K5
namespace M116_15_34

open NumericalSemigroup.AperyCertificate
open NumericalSemigroup.Paper10.K5WitnessData.K5_m116_15_34
open Section5

/-- The multiplicity is the designated generator 116. -/
lemma mult : data.NS.mult = 116 := data.mult

/-- The conductor is 4*116-12. -/
lemma conductor : data.NS.conductor = 452 := data.conductor

/-- The depth is four. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide

/-- The conductor offset rho is 12. -/
lemma rho : data.NS.rho = 12 := by rw [data.rho]; decide

/-- The generators are exactly the left primitives. -/
lemma Pleft : data.NS.Pleft = gens.toFinset :=
  data.Pleft_eq (by decide) (by decide)

/-- The generated profile is concentrated in the Paper 5 sense. -/
lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 116 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega

/-- The left primitives are {m}∪X1. -/
lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  Pleft_eq_firstLevelPrims_of_q4 q concentrated

/-- X1 consists of the five non-multiplicity generators. -/
lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel

/-- The generator shifts are Delta=(52,53,57,70,73). -/
lemma Delta_eq : Delta data.NS = {52, 53, 57, 70, 73} := by
  rw [Delta, Xlevel_one, mult]
  decide

/-- The semigroup lies in the clean region. -/
lemma clean : CleanQ4 data.NS := by
  refine ⟨⟨q, firstLevel⟩, ?_, ?_⟩
  · norm_num [alphaDelta, minOf, Delta_eq, tau, mult, rho]
  · norm_num [betaDelta, maxOf, Delta_eq, tau, mult, rho]

/-- There are six left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 6 := by rw [Pleft]; decide

/-- The zeroth Apéry level has one element. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- The first Apéry level has five elements. -/
lemma alpha_one : data.NS.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- The second Apéry level is empty. -/
lemma alpha_two : data.NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- The third Apéry level has 15 elements. -/
lemma alpha_three : data.NS.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- H=1+5+0+15=21. -/
lemma H : Paper7.H data.NS = 21 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]

/-- The top decomposable level has 55 elements. -/
lemma dq : data.NS.dq = 55 := by rw [data.dq_count]; decide

/-- The decomposable top Apéry count is alpha4=34. -/
lemma alpha_four : data.NS.alpha 4 = 34 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega

/-- There are 34 left elements. -/
lemma L_card : data.NS.L.card = 34 := by rw [data.L_card]; decide

/-- The top primitive count is p4=61. -/
lemma p_four : data.NS.p 4 = 61 := by
  have h := data.NS.p_q_add_dq
  rw [q, dq, mult] at h
  omega

/-- The embedding dimension is 67. -/
lemma embeddingDim : data.NS.embeddingDim = 67 := by
  rw [data.NS.embeddingDim_eq_Pleft_add_pq, q, Pleft_card, p_four]

/-- W0=-4, as required for the (15,34) near-miss. -/
lemma W0 : data.NS.W0 = -4 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  norm_num

/-- The actual Wilf number is W=1826. -/
lemma W : data.NS.W = 1826 := by
  unfold NS.W
  rw [embeddingDim, L_card, conductor]
  norm_num

/-- This certificate realizes (alpha3,alpha4,rho,W0)=(15,34,12,-4). -/
theorem realized : AlphaWitness 15 34 12 (-4) :=
  ⟨data.NS, clean, Pleft_card, rho, alpha_three, alpha_four, W0⟩

end M116_15_34
end K5
end Paper10
end NumericalSemigroup
