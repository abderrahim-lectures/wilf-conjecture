import NumericalSemigroup.Paper10Core
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.Paper10K4WitnessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# The five realized signatures in Paper 10, `thm:K4all`

All Apéry tables and the arithmetic below are checked by kernel reduction.
The second row uses the corrected witness `(66,2,(32,35,42,43))`; the printed
`(57,2,(28,31,37,38))` has `alpha4=15` and is not clean.
-/

namespace NumericalSemigroup
namespace Paper10
namespace K4
namespace Witness

open Section5

/-- At depth four, vanishing second and third primitive levels gives concentration. -/
lemma Pleft_eq_firstLevelPrims_of_q4 {S : NS} (hq : S.q = 4)
    (hc : Paper5StrongFail.IsConcentrated S) :
    S.Pleft = firstLevelPrims S := by
  have hp2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp (hc 2 (by omega) (by omega))
  have hp3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp (hc 3 (by omega) (by omega))
  have hPleft : S.Pleft = S.Plevel 1 := by
    rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq, hp2, hp3]
    simp
  rw [hPleft, firstLevelPrims,
    ← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one S]

/-- Cancel the multiplicity from `Pleft = {m} ∪ X₁`. -/
lemma Xlevel_one_eq_erase_of_Pleft_eq {S : NS} {G : Finset ℕ}
    (hP : S.Pleft = G) (hfirst : S.Pleft = firstLevelPrims S) :
    S.Xlevel 1 = G.erase S.mult := by
  ext x
  by_cases hx : x = S.mult
  · subst x
    simp [Section5.mult_not_mem_Xlevel_one]
  · have hxP : x ∈ S.Pleft ↔ x ∈ S.Xlevel 1 := by
      rw [hfirst, firstLevelPrims, Finset.mem_insert]
      simp [hx]
    rw [← hxP, hP, Finset.mem_erase]
    simp [hx]

/-- A semigroup realizing one of the six classified signatures and its `W₀`. -/
def Realizes (a2 a3 a4 : ℕ) (w0 : ℤ) (S : NS) : Prop :=
  ConcentratedQ4 S ∧ S.Pleft.card = 5 ∧ S.alpha 2 = a2 ∧
    S.alpha 3 = a3 ∧ S.alpha 4 = a4 ∧ S.W0 = w0


namespace a01018
open NumericalSemigroup.Paper10.K4WitnessData.a01018

/-- Multiplicity of the displayed witness. -/
lemma mult : data.NS.mult = 55 := data.mult
/-- Conductor of the displayed witness. -/
lemma conductor : data.NS.conductor = 219 := data.conductor
/-- The witness has depth four. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide
/-- The witness has conductor offset `rho = 1`. -/
lemma rho : data.NS.rho = 1 := by rw [data.rho]; decide
/-- The displayed generators are exactly the left primitives. -/
lemma Pleft : data.NS.Pleft = gens.toFinset :=
  data.Pleft_eq (by decide) (by decide)
/-- All primitive levels above one are empty. -/
lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 55 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega
/-- The left primitives are `{m} ∪ X₁`. -/
lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  Pleft_eq_firstLevelPrims_of_q4 q concentrated
/-- The first Apéry level is the generator list without the multiplicity. -/
lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel
/-- The offset set is exactly `{27, 30, 35, 36}`. -/
lemma Delta_eq : Delta data.NS = {27, 30, 35, 36} := by
  rw [Delta, Xlevel_one, mult]
  decide
/-- There are five left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide
/-- The zeroth Apéry level count is one. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The first Apéry level count is four. -/
lemma alpha_one : data.NS.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The second Apéry level count is `0`. -/
lemma alpha_two : data.NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The third Apéry level count is `10`. -/
lemma alpha_three : data.NS.alpha 3 = 10 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The lower-level sum is `15`. -/
lemma H : Paper7.H data.NS = 15 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]
/-- The top decomposable count is `33`. -/
lemma dq : data.NS.dq = 33 := by rw [data.dq_count]; decide
/-- The top decomposable Apéry count is `18`. -/
lemma alpha_four : data.NS.alpha 4 = 18 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega
/-- The left-part cardinality is `26`. -/
lemma L_card : data.NS.L.card = 26 := by rw [data.L_card]; decide
/-- The exact Wilf lower bound is `W₀ = -1`. -/
lemma W0 : data.NS.W0 = -1 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  decide
/-- This table realizes its classified signature and `W₀`. -/
theorem realized : Realizes 0 10 18 (-1 : ℤ) data.NS :=
  ⟨⟨q, firstLevel⟩, Pleft_card, alpha_two, alpha_three, alpha_four, W0⟩


/-- The witness satisfies both clean-region inequalities. -/
lemma clean : CleanQ4 data.NS := by
  refine ⟨⟨q, firstLevel⟩, ?_, ?_⟩
  · norm_num [alphaDelta, minOf, Delta_eq, tau, mult, rho]
  · norm_num [betaDelta, maxOf, Delta_eq, tau, mult, rho]

end a01018


namespace a01019
open NumericalSemigroup.Paper10.K4WitnessData.a01019

/-- Multiplicity of the displayed witness. -/
lemma mult : data.NS.mult = 66 := data.mult
/-- Conductor of the displayed witness. -/
lemma conductor : data.NS.conductor = 262 := data.conductor
/-- The witness has depth four. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide
/-- The witness has conductor offset `rho = 2`. -/
lemma rho : data.NS.rho = 2 := by rw [data.rho]; decide
/-- The displayed generators are exactly the left primitives. -/
lemma Pleft : data.NS.Pleft = gens.toFinset :=
  data.Pleft_eq (by decide) (by decide)
/-- All primitive levels above one are empty. -/
lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 66 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega
/-- The left primitives are `{m} ∪ X₁`. -/
lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  Pleft_eq_firstLevelPrims_of_q4 q concentrated
/-- The first Apéry level is the generator list without the multiplicity. -/
lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel
/-- The offset set is exactly `{32, 35, 42, 43}`. -/
lemma Delta_eq : Delta data.NS = {32, 35, 42, 43} := by
  rw [Delta, Xlevel_one, mult]
  decide
/-- There are five left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide
/-- The zeroth Apéry level count is one. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The first Apéry level count is four. -/
lemma alpha_one : data.NS.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The second Apéry level count is `0`. -/
lemma alpha_two : data.NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The third Apéry level count is `10`. -/
lemma alpha_three : data.NS.alpha 3 = 10 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The lower-level sum is `15`. -/
lemma H : Paper7.H data.NS = 15 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]
/-- The top decomposable count is `34`. -/
lemma dq : data.NS.dq = 34 := by rw [data.dq_count]; decide
/-- The top decomposable Apéry count is `19`. -/
lemma alpha_four : data.NS.alpha 4 = 19 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega
/-- The left-part cardinality is `26`. -/
lemma L_card : data.NS.L.card = 26 := by rw [data.L_card]; decide
/-- The exact Wilf lower bound is `W₀ = -4`. -/
lemma W0 : data.NS.W0 = -4 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  decide
/-- This table realizes its classified signature and `W₀`. -/
theorem realized : Realizes 0 10 19 (-4 : ℤ) data.NS :=
  ⟨⟨q, firstLevel⟩, Pleft_card, alpha_two, alpha_three, alpha_four, W0⟩


/-- The witness satisfies both clean-region inequalities. -/
lemma clean : CleanQ4 data.NS := by
  refine ⟨⟨q, firstLevel⟩, ?_, ?_⟩
  · norm_num [alphaDelta, minOf, Delta_eq, tau, mult, rho]
  · norm_num [betaDelta, maxOf, Delta_eq, tau, mult, rho]

end a01019


namespace a01020
open NumericalSemigroup.Paper10.K4WitnessData.a01020

/-- Multiplicity of the displayed witness. -/
lemma mult : data.NS.mult = 72 := data.mult
/-- Conductor of the displayed witness. -/
lemma conductor : data.NS.conductor = 280 := data.conductor
/-- The witness has depth four. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide
/-- The witness has conductor offset `rho = 8`. -/
lemma rho : data.NS.rho = 8 := by rw [data.rho]; decide
/-- The displayed generators are exactly the left primitives. -/
lemma Pleft : data.NS.Pleft = gens.toFinset :=
  data.Pleft_eq (by decide) (by decide)
/-- All primitive levels above one are empty. -/
lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 72 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega
/-- The left primitives are `{m} ∪ X₁`. -/
lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  Pleft_eq_firstLevelPrims_of_q4 q concentrated
/-- The first Apéry level is the generator list without the multiplicity. -/
lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel
/-- The offset set is exactly `{32, 35, 44, 45}`. -/
lemma Delta_eq : Delta data.NS = {32, 35, 44, 45} := by
  rw [Delta, Xlevel_one, mult]
  decide
/-- There are five left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide
/-- The zeroth Apéry level count is one. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The first Apéry level count is four. -/
lemma alpha_one : data.NS.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The second Apéry level count is `0`. -/
lemma alpha_two : data.NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The third Apéry level count is `10`. -/
lemma alpha_three : data.NS.alpha 3 = 10 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The lower-level sum is `15`. -/
lemma H : Paper7.H data.NS = 15 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]
/-- The top decomposable count is `35`. -/
lemma dq : data.NS.dq = 35 := by rw [data.dq_count]; decide
/-- The top decomposable Apéry count is `20`. -/
lemma alpha_four : data.NS.alpha 4 = 20 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega
/-- The left-part cardinality is `26`. -/
lemma L_card : data.NS.L.card = 26 := by rw [data.L_card]; decide
/-- The exact Wilf lower bound is `W₀ = -2`. -/
lemma W0 : data.NS.W0 = -2 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  decide
/-- This table realizes its classified signature and `W₀`. -/
theorem realized : Realizes 0 10 20 (-2 : ℤ) data.NS :=
  ⟨⟨q, firstLevel⟩, Pleft_card, alpha_two, alpha_three, alpha_four, W0⟩


/-- The witness satisfies both clean-region inequalities. -/
lemma clean : CleanQ4 data.NS := by
  refine ⟨⟨q, firstLevel⟩, ?_, ?_⟩
  · norm_num [alphaDelta, minOf, Delta_eq, tau, mult, rho]
  · norm_num [betaDelta, maxOf, Delta_eq, tau, mult, rho]

end a01020


namespace a1919
open NumericalSemigroup.Paper10.K4WitnessData.a1919

/-- Multiplicity of the displayed witness. -/
lemma mult : data.NS.mult = 58 := data.mult
/-- Conductor of the displayed witness. -/
lemma conductor : data.NS.conductor = 232 := data.conductor
/-- The witness has depth four. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide
/-- The witness has conductor offset `rho = 0`. -/
lemma rho : data.NS.rho = 0 := by rw [data.rho]; decide
/-- The displayed generators are exactly the left primitives. -/
lemma Pleft : data.NS.Pleft = gens.toFinset :=
  data.Pleft_eq (by decide) (by decide)
/-- All primitive levels above one are empty. -/
lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 58 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega
/-- The left primitives are `{m} ∪ X₁`. -/
lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  Pleft_eq_firstLevelPrims_of_q4 q concentrated
/-- The first Apéry level is the generator list without the multiplicity. -/
lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel
/-- The offset set is exactly `{26, 33, 37, 38}`. -/
lemma Delta_eq : Delta data.NS = {26, 33, 37, 38} := by
  rw [Delta, Xlevel_one, mult]
  decide
/-- There are five left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide
/-- The zeroth Apéry level count is one. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The first Apéry level count is four. -/
lemma alpha_one : data.NS.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The second Apéry level count is `1`. -/
lemma alpha_two : data.NS.alpha 2 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The third Apéry level count is `9`. -/
lemma alpha_three : data.NS.alpha 3 = 9 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The lower-level sum is `15`. -/
lemma H : Paper7.H data.NS = 15 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]
/-- The top decomposable count is `34`. -/
lemma dq : data.NS.dq = 34 := by rw [data.dq_count]; decide
/-- The top decomposable Apéry count is `19`. -/
lemma alpha_four : data.NS.alpha 4 = 19 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega
/-- The left-part cardinality is `27`. -/
lemma L_card : data.NS.L.card = 27 := by rw [data.L_card]; decide
/-- The exact Wilf lower bound is `W₀ = -1`. -/
lemma W0 : data.NS.W0 = -1 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  decide
/-- This table realizes its classified signature and `W₀`. -/
theorem realized : Realizes 1 9 19 (-1 : ℤ) data.NS :=
  ⟨⟨q, firstLevel⟩, Pleft_card, alpha_two, alpha_three, alpha_four, W0⟩

end a1919


namespace a1920
open NumericalSemigroup.Paper10.K4WitnessData.a1920

/-- Multiplicity of the displayed witness. -/
lemma mult : data.NS.mult = 105 := data.mult
/-- Conductor of the displayed witness. -/
lemma conductor : data.NS.conductor = 417 := data.conductor
/-- The witness has depth four. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide
/-- The witness has conductor offset `rho = 3`. -/
lemma rho : data.NS.rho = 3 := by rw [data.rho]; decide
/-- The displayed generators are exactly the left primitives. -/
lemma Pleft : data.NS.Pleft = gens.toFinset :=
  data.Pleft_eq (by decide) (by decide)
/-- All primitive levels above one are empty. -/
lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  intro g hg
  change g ∈ gens at hg
  change g < 2 * 105 - data.NS.rho
  rw [rho]
  simp [gens] at hg
  omega
/-- The left primitives are `{m} ∪ X₁`. -/
lemma firstLevel : data.NS.Pleft = firstLevelPrims data.NS :=
  Pleft_eq_firstLevelPrims_of_q4 q concentrated
/-- The first Apéry level is the generator list without the multiplicity. -/
lemma Xlevel_one : data.NS.Xlevel 1 = gens.toFinset.erase data.NS.mult :=
  Xlevel_one_eq_erase_of_Pleft_eq Pleft firstLevel
/-- The offset set is exactly `{50, 57, 65, 68}`. -/
lemma Delta_eq : Delta data.NS = {50, 57, 65, 68} := by
  rw [Delta, Xlevel_one, mult]
  decide
/-- There are five left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 5 := by rw [Pleft]; decide
/-- The zeroth Apéry level count is one. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The first Apéry level count is four. -/
lemma alpha_one : data.NS.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The second Apéry level count is `1`. -/
lemma alpha_two : data.NS.alpha 2 = 1 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The third Apéry level count is `9`. -/
lemma alpha_three : data.NS.alpha 3 = 9 := by
  rw [AperyCertificate.alpha_eq_table data.apery]
  simp only [NS.inLevel, q, mult, rho]
  decide
/-- The lower-level sum is `15`. -/
lemma H : Paper7.H data.NS = 15 := by
  unfold Paper7.H
  rw [q]
  norm_num [Finset.sum_range_succ, alpha_zero, alpha_one, alpha_two, alpha_three]
/-- The top decomposable count is `35`. -/
lemma dq : data.NS.dq = 35 := by rw [data.dq_count]; decide
/-- The top decomposable Apéry count is `20`. -/
lemma alpha_four : data.NS.alpha 4 = 20 := by
  have h := Paper7.dq_eq_H_add_alpha_q data.NS (by rw [q]; norm_num)
  rw [dq, H, q] at h
  omega
/-- The left-part cardinality is `27`. -/
lemma L_card : data.NS.L.card = 27 := by rw [data.L_card]; decide
/-- The exact Wilf lower bound is `W₀ = -2`. -/
lemma W0 : data.NS.W0 = -2 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  decide
/-- This table realizes its classified signature and `W₀`. -/
theorem realized : Realizes 1 9 20 (-2 : ℤ) data.NS :=
  ⟨⟨q, firstLevel⟩, Pleft_card, alpha_two, alpha_three, alpha_four, W0⟩

end a1920


/-- All five realizable signatures from `thm:K4all` are certified. -/
theorem all_five_realized :
    Realizes 0 10 18 (-1) K4WitnessData.a01018.data.NS ∧
    Realizes 0 10 19 (-4) K4WitnessData.a01019.data.NS ∧
    Realizes 0 10 20 (-2) K4WitnessData.a01020.data.NS ∧
    Realizes 1 9 19 (-1) K4WitnessData.a1919.data.NS ∧
    Realizes 1 9 20 (-2) K4WitnessData.a1920.data.NS := by
  exact ⟨a01018.realized, a01019.realized, a01020.realized,
    a1919.realized, a1920.realized⟩


end Witness
end K4
end Paper10
end NumericalSemigroup
