import NumericalSemigroup.Paper15Core
import NumericalSemigroup.Paper15Conditions
import NumericalSemigroup.Paper9LevelPair2

/-!
# Paper 15: signatures and exhaustive primitive search

This module gives the semantic map from numerical semigroups to the abstract
signature rows of `def:signature`, an exact finite candidate space for the
primitive-residue search, and explicit finite-check interfaces for Tables 1--2.
No finite table or saved search output is asserted unconditionally.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## From a numerical semigroup to its signature -/

/-- The signature tuple determined by a numerical semigroup.  The total
functions are the existing level functions; only their paper ranges are used. -/
def ofNS (S : NS) : Sig where
  q := S.q
  a := fun i => if 1 ≤ i ∧ i ≤ S.q - 1 then S.alpha i else 0
  p := fun i => if 2 ≤ i ∧ i ≤ S.q - 1 then S.p i else 0
  aq := S.alpha S.q
  pq := S.p S.q
  m := S.mult
  e := S.embeddingDim

@[simp] lemma ofNS_q (S : NS) : (ofNS S).q = S.q := rfl
lemma ofNS_a_of_mem (S : NS) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ S.q - 1) :
    (ofNS S).a i = S.alpha i := by simp [ofNS, hi]
lemma ofNS_a_of_not_mem (S : NS) {i : ℕ} (hi : ¬ (1 ≤ i ∧ i ≤ S.q - 1)) :
    (ofNS S).a i = 0 := by simp [ofNS, hi]
lemma ofNS_p_of_mem (S : NS) {i : ℕ} (hi : 2 ≤ i ∧ i ≤ S.q - 1) :
    (ofNS S).p i = S.p i := by simp [ofNS, hi]
lemma ofNS_p_of_not_mem (S : NS) {i : ℕ} (hi : ¬ (2 ≤ i ∧ i ≤ S.q - 1)) :
    (ofNS S).p i = 0 := by simp [ofNS, hi]
@[simp] lemma ofNS_aq (S : NS) : (ofNS S).aq = S.alpha S.q := rfl
@[simp] lemma ofNS_pq (S : NS) : (ofNS S).pq = S.p S.q := rfl
@[simp] lemma ofNS_m (S : NS) : (ofNS S).m = S.mult := rfl
@[simp] lemma ofNS_e (S : NS) : (ofNS S).e = S.embeddingDim := rfl

lemma ofNS_n (S : NS) (hq : 2 ≤ S.q) : (ofNS S).n = nLeft S := by
  unfold Sig.n
  simp only [ofNS_q]
  rw [ofNS_a_of_mem S ⟨by omega, by omega⟩]
  have hsum : (∑ i ∈ Finset.Icc 2 (S.q - 1), (ofNS S).p i) =
      ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ofNS_p_of_mem S (Finset.mem_Icc.mp hi)
  rw [hsum]
  exact (nLeft_eq_alpha_one_add_profile S hq).symm

lemma ofNS_D0 (S : NS) (hq : 2 ≤ S.q) : (ofNS S).D0 = D0 S := by
  unfold Sig.D0 D0
  simp only [ofNS_q]
  have hsum : (∑ i ∈ Finset.Icc 2 (S.q - 1), ((ofNS S).a i - (ofNS S).p i)) =
      ∑ i ∈ Finset.Icc 2 (S.q - 1), (S.alpha i - S.p i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ofNS_a_of_mem S (by have h := Finset.mem_Icc.mp hi; omega),
      ofNS_p_of_mem S (Finset.mem_Icc.mp hi)]
  rw [hsum, Paper9.Dred_eq_sum S hq]

lemma ofNS_H (S : NS) (hq : 2 ≤ S.q) : (ofNS S).H = Htot S := by
  unfold Sig.H
  rw [ofNS_n S hq, ofNS_D0 S hq]
  have hle : nLeft S ≤ Htot S := Paper7.H_ge_n S hq
  unfold D0 Htot Paper9.Dred Paper9.n Paper9.H nLeft
  exact Nat.add_sub_cancel' hle

lemma ofNS_delta (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).delta = Paper9.delta S hq := by
  unfold Sig.delta
  simp only [ofNS_q]
  have hsum : (∑ i ∈ Finset.Icc 1 (S.q - 2),
      (S.q - 1 - i) * (ofNS S).a i) =
      ∑ i ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - i) * S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ofNS_a_of_mem S (by have h := Finset.mem_Icc.mp hi; omega)]
  rw [hsum, Paper9.delta_eq_sum S hq]

lemma ofNS_Lsum (S : NS) (hq : 2 ≤ S.q) :
    (ofNS S).Lsum = S.L.card := by
  unfold Sig.Lsum
  simp only [ofNS_q]
  have hsum : (∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * (ofNS S).a i) =
      ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ofNS_a_of_mem S (Finset.mem_Icc.mp hi)]
  rw [hsum]
  exact (L_card_eq_q_add_interior_alpha S hq).symm

lemma ofNS_A0 (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).A0 = Paper9.A0S S hq := by
  unfold Sig.A0 Paper9.A0S
  rw [ofNS_n S (by omega), ofNS_D0 S (by omega), ofNS_delta S hq]
  rfl

lemma ofNS_B0 (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).B0 = Paper9.B0S S hq := by
  unfold Sig.B0 Paper9.B0S
  rw [ofNS_n S (by omega), ofNS_D0 S (by omega), ofNS_delta S hq]
  rfl

lemma ofNS_pmin (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).pmin = Paper9.pMin S hq := by
  unfold Sig.pmin Paper9.pMin
  rw [ofNS_n S (by omega), ofNS_H S (by omega), ofNS_D0 S (by omega),
    ofNS_delta S hq]
  rfl

lemma ofNS_pmax (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).pmax = Paper9.pMax S hq := by
  unfold Sig.pmax Paper9.pMax
  rw [ofNS_n S (by omega), ofNS_H S (by omega), ofNS_D0 S (by omega),
    ofNS_delta S hq]
  rfl

lemma ofNS_A (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).A = Paper9.Aparam S hq (S.p S.q : ℤ) := by
  unfold Sig.A Paper9.Aparam
  rw [ofNS_A0 S hq, ofNS_H S (by omega), ofNS_delta S hq]
  rfl

lemma ofNS_B (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).B = Paper9.Bparam S hq (S.p S.q : ℤ) := by
  unfold Sig.B Paper9.Bparam
  rw [ofNS_B0 S hq, ofNS_delta S hq]
  rfl

lemma ofNS_pPredT (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).pPredT = pPredT S := by
  unfold Sig.pPredT pPredT
  simp only [ofNS_q, ofNS_pq, ofNS_aq]
  have hqi : 2 ≤ S.q - 1 := by omega
  rw [ofNS_p_of_mem S (i := S.q - 1) ⟨hqi, le_rfl⟩]

lemma ofNS_nT (S : NS) (hq : 4 ≤ S.q) : (ofNS S).nT = nTrunc S := by
  unfold Sig.nT nTrunc
  simp only [ofNS_q]
  have hqi : 2 ≤ S.q - 1 := by omega
  rw [ofNS_n S (by omega), ofNS_p_of_mem S (i := S.q - 1) ⟨hqi, le_rfl⟩]

lemma ofNS_W0 (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).W0 S.rho = S.W0 := by
  unfold Sig.W0
  rw [ofNS_A0 S hq, W0_eq_rho_sub_A0S S hq]

lemma ofNS_W0T (S : NS) (hq : 4 ≤ S.q) :
    (ofNS S).W0T S.rho = (GeneralTruncation.truncNS S hq).W0 := by
  unfold Sig.W0T
  rw [ofNS_B S hq, ofNS_delta S hq, ofNS_pPredT S hq]
  exact (W0_trunc_eq_rho_sub_Bparam_sub_pPredT S hq).symm

lemma ofNS_pairPi (S : NS) {j k : ℕ}
    (hj : 1 ≤ j ∧ j ≤ S.q - 1) (hk : 1 ≤ k ∧ k ≤ S.q - 1) :
    (ofNS S).pairPi j k = pairPiNS S j k := by
  unfold Sig.pairPi pairPiNS
  rw [ofNS_a_of_mem S hj, ofNS_a_of_mem S hk]

lemma ofNS_pairCap (S : NS) (d : ℕ) :
    (ofNS S).pairCap d = pairCapNS S S.q d := by
  unfold Sig.pairCap pairCapNS
  simp only [ofNS_q]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_Icc.mp hk
  by_cases hjk : j + k = d
  · simp [hjk, ofNS_pairPi S ⟨hj'.1, hj'.2⟩ ⟨by omega, hk'.2⟩]
  · simp [hjk]

lemma ofNS_cap (S : NS) (t : ℕ) :
    (ofNS S).cap S.rho t = capNS S t := by
  unfold Sig.cap capNS
  simp only [ofNS_q, ofNS_m, ofNS_pairCap]

/-- The abstract row determined by a semigroup satisfying (N1)--(N5) has
exactly the paper's arithmetic row conditions. -/
theorem rowArith_of_N1toN5At (S : NS) (hq : 4 ≤ S.q)
    (h : N1toN5At S hq) : RowArith S.L.card (ofNS S) S.rho := by
  rcases h with ⟨h5, h20, he, hrhoNat, haq, hnT, hW0, hW0T,
    hpmin, hpmax, hrho0, hB, hA, hrhoM, hcap, hcapq⟩
  have hq2 : 2 ≤ S.q := by omega
  refine ⟨hq, ?aout, ?pout, ?ple, ?hL, ?hm, ?he, ?h5, ?h20, ?he3, ?hrhoNat,
    ?haq, ?hnT, ?hW0, ?hW0T, ?hpmin, ?hpmax, hrho0, ?hB, ?hA, hrhoM, ?hcap, ?hcapq⟩
  · intro i hi
    exact ofNS_a_of_not_mem S hi
  · intro i hi
    exact ofNS_p_of_not_mem S hi
  · intro i hi2 hi
    rw [ofNS_a_of_mem S ⟨by omega, hi⟩, ofNS_p_of_mem S ⟨hi2, hi⟩]
    exact (Paper7.lem_alpha S hq2).2.2 i hi2 hi
  · rw [ofNS_Lsum S hq2]
  · rw [ofNS_H S hq2]
    exact Paper7.lem_rewrite S hq2 |>.1
  · rw [ofNS_n S hq2]
    exact Paper9.embeddingDim_eq_n_add_pq S
  · rwa [ofNS_n S hq2]
  · exact h20
  · exact he
  · exact hrhoNat
  · exact haq
  · rwa [ofNS_nT S hq]
  · rw [ofNS_n S hq2, ofNS_W0 S hq]
    exact hW0
  · rw [ofNS_nT S hq, ofNS_W0T S hq]
    exact hW0T
  · rwa [ofNS_pmin S hq]
  · rwa [ofNS_pmax S hq]
  · rwa [ofNS_B S hq]
  · rwa [ofNS_A S hq]
  · intro t ht2 ht
    rw [ofNS_a_of_mem S ⟨by omega, ht⟩, ofNS_p_of_mem S ⟨ht2, ht⟩, ofNS_cap]
    exact hcap t ht2 ht
  · rw [ofNS_cap]
    exact hcapq

end

end Paper15
end NumericalSemigroup
