import NumericalSemigroup.Paper30KunzBridge
import NumericalSemigroup.Paper28SumsetsDefs
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper30OneVar

/-!
# Paper 18: exact Apéry-level identities

This module uses the project's canonical residue table `Sumsets.wRes`, its
level function `Sumsets.ell`, and cumulative residue sets `Sumsets.Lcum`.
The Kunz coordinate `Paper30.CensusData.kunzOf` is the exponent `x_i` in
`w_i = i + m * x_i`.

The printed Proposition 4.5 and the last identity in Theorem
`thm:levelidentities` need `2 ≤ q`; depth-one counterexamples are recorded
below. The other identities are proved without that additional hypothesis.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper18

open NS Sumsets

/-- The explicit ordinary semigroup `{0} ∪ [2,∞)`, used for the depth-one errata. -/
noncomputable def depthOneOrdinary : NS := NS.ordinaryNS 2 (by norm_num)

lemma depthOneOrdinary_q : depthOneOrdinary.q = 1 := by
  apply (NS.q_eq_one_iff_isOrdinary _).2
  exact NS.ordinaryNS_isOrdinary 2 (by norm_num)

/-- The canonical Apéry representatives form an Apéry table. -/
lemma wRes_isAperyTable (S : NS) :
    AperyCertificate.IsAperyTable S (wRes S) := by
  refine ⟨fun r _ => wRes_mem S r, ?_, ?_⟩
  · intro r hr
    rw [wRes_mod, Nat.mod_eq_of_lt hr]
  · intro r _
    exact ((S.mem_apery).1 (wRes_apery S r)).2

/-- The paper's Kunz exponent gives the canonical Apéry value. -/
lemma wRes_eq_residue_add_mul_kunzOf (S : NS) {i : ℕ} (hi : i < S.mult) :
    wRes S i = i + S.mult * Paper30.CensusData.kunzOf S i := by
  rw [wRes_eq_aperyRep S hi]
  exact Paper30.CensusData.aperyRep_eq_residue_add_mul_kunzOf S hi

/-- Exact-level residue counts agree with the project's Apéry-level counts. -/
lemma card_Xlevel_eq_card_Ares (S : NS) (j : ℕ) :
    (S.Xlevel j).card = (Ares S j).card := by
  classical
  rw [AperyCertificate.Xlevel_card_eq_table (wRes_isAperyTable S) j]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, mem_Ares]
  rw [S.inLevel_iff_levelF_eq]
  rfl

/-- A cumulative residue level set is the union of the exact-level sets. -/
lemma Lcum_eq_biUnion_Ares (S : NS) (r : ℕ) :
    Lcum S r = (Finset.range (r + 1)).biUnion (Ares S) := by
  classical
  ext i
  rw [mem_Lcum, Finset.mem_biUnion]
  constructor
  · intro hi
    refine ⟨ell S i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2), ?_⟩
    exact (mem_Ares S (ell S i) i).2 ⟨hi.1, rfl⟩
  · rintro ⟨j, hj, hi⟩
    have hjr : j ≤ r := by
      have := Finset.mem_range.mp hj
      omega
    have hi' := (mem_Ares S j i).1 hi
    exact ⟨hi'.1, by omega⟩

/-- Exact-level residue sets with different indices are disjoint. -/
lemma Ares_disjoint (S : NS) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ares S i) (Ares S j) := by
  classical
  rw [Finset.disjoint_left]
  intro a hai haj
  have hi := (mem_Ares S i a).1 hai
  have hj := (mem_Ares S j a).1 haj
  exact hij (hi.2.symm.trans hj.2)

/-- Cardinality of a cumulative residue level set as a sum of exact counts. -/
lemma card_Lcum_eq_sum_Ares (S : NS) (r : ℕ) :
    (Lcum S r).card = ∑ i ∈ Finset.range (r + 1), (Ares S i).card := by
  classical
  rw [Lcum_eq_biUnion_Ares, Finset.card_biUnion]
  intro i _ j _ hij
  exact Ares_disjoint S hij

/-- For levels below the depth, `Lcum` and `levelFinset` have the same card. -/
lemma card_Lcum_eq_card_levelFinset (S : NS) {r : ℕ} (hr : r < S.q) :
    (Lcum S r).card = (S.levelFinset r).card := by
  classical
  rw [card_Lcum_eq_sum_Ares, S.card_levelFinset_eq_sum_Xlevel hr]
  apply Finset.sum_congr rfl
  intro i _
  exact (card_Xlevel_eq_card_Ares S i).symm

/-- Paper 18, `thm:levelidentities` (first equality): `|L| = ∑ᵣ |Lᵣ|`. -/
lemma L_card_eq_sum_Lcum (S : NS) :
    S.L.card = ∑ r ∈ Finset.range S.q, (Lcum S r).card := by
  classical
  rw [S.L_card_eq_sum_levelFinset]
  apply Finset.sum_congr rfl
  intro r hr
  exact (card_Lcum_eq_card_levelFinset S (Finset.mem_range.mp hr)).symm

/-- The sum of the depth-minus-level weights is the truncated Nat difference. -/
lemma sum_range_depth_sub_ell (S : NS) :
    (∑ i ∈ Finset.range S.mult, (S.q - ell S i)) =
      S.q * S.mult - ∑ i ∈ Finset.range S.mult, ell S i := by
  classical
  rw [Finset.sum_tsub_distrib (Finset.range S.mult)
    (fun i _ => ell_le_q S i)]
  simp [Finset.sum_const, Nat.mul_comm]

/-- Paper 18, `thm:levelidentities` (second equality):
`|L| = qm - ∑ᵢ ℓᵢ`. -/
lemma L_card_eq_depth_mul_sub_sum_ell (S : NS) :
    S.L.card = S.q * S.mult - ∑ i ∈ Finset.range S.mult, ell S i := by
  classical
  have h := Paper28Section2.card_L_eq_sum_apery_weights S
  rw [AperyCertificate.sum_apery_eq_sum_range (wRes_isAperyTable S)
    (fun a => S.q - Paper28Section2.levelOf S a)] at h
  change S.L.card = ∑ i ∈ Finset.range S.mult, (S.q - ell S i) at h
  rw [h, sum_range_depth_sub_ell]

/-- Paper 18, `lem:genus`: the genus is the sum of the nonzero Kunz coordinates. -/
lemma lem_genus (S : NS) :
    S.genus = ∑ i ∈ (Finset.range S.mult).erase 0,
      Paper30.CensusData.kunzOf S i := by
  classical
  have hzero : 0 ∈ Finset.range S.mult := Finset.mem_range.mpr S.mult_pos
  have hsum := Finset.sum_erase_add (Finset.range S.mult)
    (Paper30.CensusData.kunzOf S) hzero
  have hk0 : Paper30.CensusData.kunzOf S 0 = 0 := by
    rw [Paper30.CensusData.kunzOf_eq S S.mult_pos]
    exact S.kunzCoord_zero
  rw [hk0] at hsum
  rw [Paper30.CensusData.genus_eq_sum_kunz_range]
  omega

/-- The genus is also conductor minus the left-part cardinality. -/
lemma genus_eq_conductor_sub_L_card (S : NS) :
    S.genus = S.conductor - S.L.card :=
  AperyCertificate.genus_eq_conductor_sub_L S

/-- The cumulative count through level `q-1` is the sum of `α₀,…,α_{q-1}`. -/
lemma card_Lcum_pred_eq_sum_alpha (S : NS) (hq : 1 ≤ S.q) :
    (Lcum S (S.q - 1)).card = ∑ i ∈ Finset.range S.q, S.alpha i := by
  classical
  rw [card_Lcum_eq_card_levelFinset S (by omega),
    S.card_levelFinset_eq_sum_Xlevel (by omega)]
  have hrange : S.q - 1 + 1 = S.q := by omega
  rw [hrange]
  apply Finset.sum_congr rfl
  intro i hi
  exact (S.alpha_eq_card_Xlevel (Finset.mem_range.mp hi)).symm

/-- Paper 18, `thm:levelidentities`: `d_q = |L_{q-1}| + α_q` (corrected to `q ≥ 2`). -/
lemma dq_eq_card_Lcum_pred_add_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.dq = (Lcum S (S.q - 1)).card + S.alpha S.q := by
  rw [Paper28Section2.dq_eq_sum_alpha S hq, Finset.sum_range_succ,
    ← card_Lcum_pred_eq_sum_alpha S (by omega : 1 ≤ S.q)]

/-- The top-strip identity `d_q = m - p_q`. -/
lemma dq_eq_mult_sub_p (S : NS) : S.dq = S.mult - S.p S.q := by
  have h := S.p_q_add_dq
  omega

/-- The `|L|` half of Proposition 4.5 is valid at every depth, including one. -/
theorem prop_45_L_card_unconditional (S : NS) :
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i :=
  Paper28Section2.card_L_eq_sum_alpha S

/-- The side condition `α₀ = 1` in Proposition 4.5 is valid at every depth. -/
theorem prop_45_alpha_zero_unconditional (S : NS) : S.alpha 0 = 1 :=
  N2Assembly.alpha_zero_NS S S.q_pos

/-- Paper 18, Proposition 4.5, with the necessary depth hypothesis and `α₀ = 1`. -/
theorem prop_45_corrected (S : NS) (hq : 2 ≤ S.q) :
    S.dq = (∑ i ∈ Finset.range (S.q + 1), S.alpha i) ∧
      S.L.card = (∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i) ∧
      S.alpha 0 = 1 := by
  refine ⟨(Paper7.prop_45 S hq).1, (Paper7.prop_45 S hq).2, ?_⟩
  exact N2Assembly.alpha_zero_NS S (by omega)

/-- Erratum: the first identity printed in Proposition 4.5 fails at depth one. -/
theorem prop_45_depth_one_erratum (S : NS) (hq : S.q = 1) :
    S.dq ≠ ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
  Paper28Section2.prop45_dq_fails_q1 S hq

/-- The depth-independent part of Paper 18, Theorem `thm:levelidentities`. -/
theorem levelidentities_depth_independent (S : NS) :
    S.L.card = (∑ r ∈ Finset.range S.q, (Lcum S r).card) ∧
      S.L.card = S.q * S.mult - (∑ i ∈ Finset.range S.mult, ell S i) ∧
      S.genus = (∑ i ∈ (Finset.range S.mult).erase 0,
        Paper30.CensusData.kunzOf S i) ∧
      S.genus = S.conductor - S.L.card := by
  exact ⟨L_card_eq_sum_Lcum S, L_card_eq_depth_mul_sub_sum_ell S,
    lem_genus S, genus_eq_conductor_sub_L_card S⟩

/-- Paper 18, Theorem `thm:levelidentities`, corrected by adding `2 ≤ q`.
All six printed equalities are included as separate conjuncts. -/
theorem levelidentities_corrected (S : NS) (hq : 2 ≤ S.q) :
    S.L.card = (∑ r ∈ Finset.range S.q, (Lcum S r).card) ∧
      S.L.card = S.q * S.mult - (∑ i ∈ Finset.range S.mult, ell S i) ∧
      S.genus = (∑ i ∈ (Finset.range S.mult).erase 0,
        Paper30.CensusData.kunzOf S i) ∧
      S.genus = S.conductor - S.L.card ∧
      S.dq = (Lcum S (S.q - 1)).card + S.alpha S.q ∧
      S.dq = S.mult - S.p S.q := by
  exact ⟨L_card_eq_sum_Lcum S, L_card_eq_depth_mul_sub_sum_ell S,
    lem_genus S, genus_eq_conductor_sub_L_card S,
    dq_eq_card_Lcum_pred_add_alpha S hq, dq_eq_mult_sub_p S⟩

/-- Erratum: the identity `d_q = |L_{q-1}| + α_q` printed in
`thm:levelidentities` is false at depth one. -/
theorem levelidentities_depth_one_erratum (S : NS) (hq : S.q = 1) :
    S.dq ≠ (Lcum S (S.q - 1)).card + S.alpha S.q := by
  intro h
  apply prop_45_depth_one_erratum S hq
  rw [Finset.sum_range_succ, ← card_Lcum_pred_eq_sum_alpha S (by omega)]
  exact h

/-- An unconditional counterexample to Proposition 4.5 as printed, without `q ≥ 2`. -/
theorem prop_45_printed_depth_one_counterexample :
    ∃ S : NS, S.q = 1 ∧
      S.dq ≠ ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
  ⟨depthOneOrdinary, depthOneOrdinary_q,
    prop_45_depth_one_erratum depthOneOrdinary depthOneOrdinary_q⟩

/-- An unconditional counterexample to the last identity of `thm:levelidentities`
as printed, without `q ≥ 2`. -/
theorem levelidentities_printed_depth_one_counterexample :
    ∃ S : NS, S.q = 1 ∧
      S.dq ≠ (Lcum S (S.q - 1)).card + S.alpha S.q :=
  ⟨depthOneOrdinary, depthOneOrdinary_q,
    levelidentities_depth_one_erratum depthOneOrdinary depthOneOrdinary_q⟩

/-- Paper 18, Lemma `cor:levelw0`: the cumulative-level form of `W₀`. -/
theorem cor_levelw0 (S : NS) :
    S.W0 = (S.Pleft.card : ℤ) *
        ((∑ r ∈ Finset.range S.q, (Lcum S r).card : ℕ) : ℤ) -
      (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ) := by
  unfold NS.W0
  rw [L_card_eq_sum_Lcum]

end Paper18
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper18.prop_45_corrected
#print axioms NumericalSemigroup.Paper18.prop_45_L_card_unconditional
#print axioms NumericalSemigroup.Paper18.prop_45_alpha_zero_unconditional
#print axioms NumericalSemigroup.Paper18.prop_45_depth_one_erratum
#print axioms NumericalSemigroup.Paper18.lem_genus
#print axioms NumericalSemigroup.Paper18.L_card_eq_sum_Lcum
#print axioms NumericalSemigroup.Paper18.L_card_eq_depth_mul_sub_sum_ell
#print axioms NumericalSemigroup.Paper18.dq_eq_card_Lcum_pred_add_alpha
#print axioms NumericalSemigroup.Paper18.levelidentities_depth_independent
#print axioms NumericalSemigroup.Paper18.levelidentities_corrected
#print axioms NumericalSemigroup.Paper18.levelidentities_depth_one_erratum
#print axioms NumericalSemigroup.Paper18.prop_45_printed_depth_one_counterexample
#print axioms NumericalSemigroup.Paper18.levelidentities_printed_depth_one_counterexample
#print axioms NumericalSemigroup.Paper18.cor_levelw0
