import NumericalSemigroup.Paper12TopLayer

/-!
# Paper 12: the all-q top-layer reduction

This module proves the all-q part of `thm:toplayerallq` apart from the
small-n scalar inequality.  The latter is split into the paper's finite
`10 ≤ q ≤ 17` check and its analytic `q ≥ 18` input.  The unbounded base
`k ≥ q, s = 1` and every increment in `s` are proved here unconditionally.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.TopLayerGeneral

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- Binomial coefficients increase up to the middle of a row. -/
lemma choose_le_of_le_half {N a r : ℕ} (ha : a ≤ r) (hr : r ≤ N / 2) :
    Nat.choose N a ≤ Nat.choose N r := by
  induction r, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ r ha ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- On the increasing half of a binomial row, the third entry is a lower
bound for every entry from index three onwards. -/
lemma choose_three_le_of_le_half {N r : ℕ} (h3 : 3 ≤ r) (hr : r ≤ N / 2) :
    Nat.choose N 3 ≤ Nat.choose N r :=
  choose_le_of_le_half h3 hr

/-- Exact integer cubic formula for `C(N,3)`, including `N < 3`. -/
lemma six_mul_choose_three (N : ℕ) :
    6 * (Nat.choose N 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  by_cases hN : 3 ≤ N
  · have h := Nat.descFactorial_eq_factorial_mul_choose N 3
    norm_num [Nat.descFactorial, Nat.factorial] at h
    have hZ : ((N - 2 : ℕ) : ℤ) * (((N - 1 : ℕ) : ℤ) * (N : ℤ)) =
        6 * (Nat.choose N 3 : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ N)] at hZ
    push_cast at hZ
    linear_combination -hZ
  · have hN' : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hN' with rfl | rfl | rfl <;> norm_num [Nat.choose]

/-- Exact integer quartic formula for `C(N,4)`, including `N < 4`. -/
lemma twentyfour_mul_choose_four (N : ℕ) :
    24 * (Nat.choose N 4 : ℤ) =
      (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  by_cases hN : 4 ≤ N
  · have h := Nat.descFactorial_eq_factorial_mul_choose N 4
    norm_num [Nat.descFactorial, Nat.factorial] at h
    have hZ : ((N - 3 : ℕ) : ℤ) * (((N - 2 : ℕ) : ℤ) *
        (((N - 1 : ℕ) : ℤ) * (N : ℤ))) = 24 * (Nat.choose N 4 : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
      Nat.cast_sub (by omega : 1 ≤ N)] at hZ
    push_cast at hZ
    linear_combination -hZ
  · have hN' : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
    rcases hN' with rfl | rfl | rfl | rfl <;> norm_num [Nat.choose]

/-- The quadratic and cubic polynomial estimates used at `s = 1`. -/
lemma topLayer_binomial_poly (k q : ℕ) (hq : 10 ≤ q) (hk : q ≤ k) :
    6 * ((k : ℤ) ^ 2 + 2 * (k : ℤ) - 2) ≤
        ((k + 8 : ℕ) : ℤ) * (((k + 8 : ℕ) : ℤ) - 1) * (((k + 8 : ℕ) : ℤ) - 2) ∧
    24 * ((k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) - (k : ℤ) + 2) ≤
        ((k + 8 : ℕ) : ℤ) * (((k + 8 : ℕ) : ℤ) - 1) *
          (((k + 8 : ℕ) : ℤ) - 2) * (((k + 8 : ℕ) : ℤ) - 3) := by
  have hk10 : 10 ≤ k := by omega
  have hkqZ : (q : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hkZ : (10 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk10
  push_cast
  constructor <;> nlinarith [sq_nonneg ((k : ℤ) - 10), sq_nonneg ((k : ℤ) - 1),
    sq_nonneg ((k : ℤ) - (q : ℤ)), sq_nonneg ((k : ℤ) + 8)]

/-- Cubic lower bound for the first `s = 1` binomial coefficient. -/
lemma choose_three_add_eight_le_topLayer (k q : ℕ) (hq : 10 ≤ q) (hk : q ≤ k) :
    Nat.choose (k + 8) 3 ≤ Nat.choose (k + q - 2) (q - 2) := by
  calc
    Nat.choose (k + 8) 3 ≤ Nat.choose (k + q - 2) 3 :=
      Nat.choose_le_choose 3 (by omega)
    _ ≤ Nat.choose (k + q - 2) (q - 2) :=
      choose_le_of_le_half (by omega) (by omega)

/-- Quartic lower bound for the second `s = 1` binomial coefficient. -/
lemma choose_four_add_eight_le_topLayer (k q : ℕ) (hq : 10 ≤ q) (hk : q ≤ k) :
    Nat.choose (k + 8) 4 ≤ Nat.choose (k + q - 2) (q - 2) := by
  calc
    Nat.choose (k + 8) 4 ≤ Nat.choose (k + q - 2) 4 :=
      Nat.choose_le_choose 4 (by omega)
    _ ≤ Nat.choose (k + q - 2) (q - 2) :=
      choose_le_of_le_half (by omega) (by omega)

/-- First `s = 1` base inequality for every `q ≥ 10` and `k ≥ q`. -/
lemma G2_one_nonneg_allq (q k : ℕ) (hq : 10 ≤ q) (hkq : q ≤ k) :
    0 ≤ G2 q k 1 := by
  have hq4 : 4 ≤ q := by omega
  have hpoly := (topLayer_binomial_poly k q hq hkq).1
  have hmono : (Nat.choose (k + 8) 3 : ℤ) ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_three_add_eight_le_topLayer k q hq hkq
  have hsix := six_mul_choose_three (k + 8)
  have htarget : (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2 ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    nlinarith
  unfold G2 Paper11.topLayerLB2
  rw [Bq_raw_eq_Phi_of_ge q k hq4 (by omega),
    Bq_eq_Phi_of_ge q (k + 1) hq4 (by omega), Phi_succ_n q k hq4]
  push_cast
  ring_nf
  nlinarith

/-- Second `s = 1` base inequality for every `q ≥ 10` and `k ≥ q`. -/
lemma GLast_one_nonneg_allq (q k : ℕ) (hq : 10 ≤ q) (hkq : q ≤ k) :
    0 ≤ GLast q k 1 := by
  have hq4 : 4 ≤ q := by omega
  have hpoly := (topLayer_binomial_poly k q hq hkq).2
  have hmono : (Nat.choose (k + 8) 4 : ℤ) ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_four_add_eight_le_topLayer k q hq hkq
  have hsix := twentyfour_mul_choose_four (k + 8)
  have htarget : (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) - (k : ℤ) + 2 ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    nlinarith
  unfold GLast Paper11.topLayerLBlast
  rw [Bq_raw_eq_Phi_of_ge q k hq4 (by omega),
    Bq_eq_Phi_of_ge q (k + 1) hq4 (by omega), Phi_succ_n q k hq4]
  push_cast
  ring_nf
  nlinarith

/-- The small-n scalar input of `thm:toplayerallq` at one depth. -/
def TopLayerSmallNBound (q : ℕ) : Prop :=
  ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → k + s ≤ q →
    Bq q (k + s) ≤
      min (Paper11.topLayerLB2 q k s) (Paper11.topLayerLBlast q k s)

/-- Exact finite certificate for depths `10,...,17`.  Every quantifier is
bounded by `q`; no semigroup or real-number data occurs. -/
def TopLayerFiniteSmallNCheck : Prop :=
  ∀ q ∈ Finset.Icc 10 17, TopLayerSmallNBound q

/-- The remaining analytic small-n input for `q ≥ 18`. -/
def TopLayerLargeQSmallNBound : Prop :=
  ∀ q : ℕ, 18 ≤ q → TopLayerSmallNBound q

/-- Combine the finite check and large-q analytic input at any `q ≥ 10`. -/
lemma topLayerSmallNBound_of_certificates (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) {q : ℕ} (hq : 10 ≤ q) :
    TopLayerSmallNBound q := by
  by_cases hq17 : q ≤ 17
  · exact hfin q (Finset.mem_Icc.mpr ⟨hq, hq17⟩)
  · exact hlarge q (by omega)

/-- Full scalar reduction once the small-n input is supplied.  The proof
uses the unconditional cubic base above and the existing all-q increments. -/
theorem topLayer_LB_ge_Bq_allq_of_smallN {q : ℕ} (hq : 10 ≤ q)
    (hsmall : TopLayerSmallNBound q) (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Bq q (k + s) ≤
      min (Paper11.topLayerLB2 q k s) (Paper11.topLayerLBlast q k s) := by
  have hq4 : 4 ≤ q := by omega
  by_cases hle : k + s ≤ q
  · exact hsmall k s hk hs hle
  · have hge : q ≤ k + s := by omega
    have hG2 : 0 ≤ G2 q k s := by
      by_cases hkq : k < q
      · have hbase : 0 ≤ G2 q k (q - k) := by
          have hfin := hsmall k (q - k) hk (by omega) (by omega)
          have hleft : Bq q (k + (q - k)) ≤ Paper11.topLayerLB2 q k (q - k) :=
            le_trans hfin (min_le_left _ _)
          unfold G2
          linarith
        have hs0 : q - k ≤ s := by omega
        have hmono : ∀ t, q - k ≤ t → 0 ≤ G2 q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := G2_succ_nonneg q k t hq hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs0
      · have hbase := G2_one_nonneg_allq q k hq (by omega)
        have hmono : ∀ t, 1 ≤ t → 0 ≤ G2 q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := G2_succ_nonneg q k t hq hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs
    have hGl : 0 ≤ GLast q k s := by
      by_cases hkq : k < q
      · have hbase : 0 ≤ GLast q k (q - k) := by
          have hfin := hsmall k (q - k) hk (by omega) (by omega)
          have hright : Bq q (k + (q - k)) ≤ Paper11.topLayerLBlast q k (q - k) :=
            le_trans hfin (min_le_right _ _)
          unfold GLast
          linarith
        have hs0 : q - k ≤ s := by omega
        have hmono : ∀ t, q - k ≤ t → 0 ≤ GLast q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := GLast_succ_nonneg q k t hq hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs0
      · have hbase := GLast_one_nonneg_allq q k hq (by omega)
        have hmono : ∀ t, 1 ≤ t → 0 ≤ GLast q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := GLast_succ_nonneg q k t hq hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs
    exact le_min (by unfold G2 at hG2; linarith) (by unfold GLast at hGl; linarith)

/-- **`thm:toplayerallq`**, conditional precisely on the finite depths
10--17 check and the analytic small-n bound for `q ≥ 18`.  The semigroup
transfer and all unbounded induction steps are proved. -/
theorem thm_toplayerallq (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound)
    (S : NS) (hq : 10 ≤ S.q) (hs : 0 < S.p (S.q - 1))
    (hn : 2 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
  have hq4 : 4 ≤ S.q := by omega
  let k := (lowPrims S).card
  let s := S.p (S.q - 1)
  have hk : 1 ≤ k := by
    apply Finset.card_pos.mpr
    exact ⟨S.mult, mult_mem_lowPrims hq4⟩
  have hs1 : 1 ≤ s := Nat.succ_le_of_lt hs
  have hnks : S.Pleft.card = k + s :=
    Pleft_card_eq_lowPrims_add_topPrims S hq4
  have hsmall := topLayerSmallNBound_of_certificates hfin hlarge hq
  have hscalar := topLayer_LB_ge_Bq_allq_of_smallN hq hsmall k s hk hs1
  have hmargin := Paper11.topLayer_margin_general S hq4 hs
  rw [hnks]
  exact le_trans hscalar hmargin

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.choose_le_of_le_half
#print axioms NumericalSemigroup.Paper12.choose_three_le_of_le_half
#print axioms NumericalSemigroup.Paper12.six_mul_choose_three
#print axioms NumericalSemigroup.Paper12.twentyfour_mul_choose_four
#print axioms NumericalSemigroup.Paper12.topLayer_binomial_poly
#print axioms NumericalSemigroup.Paper12.choose_three_add_eight_le_topLayer
#print axioms NumericalSemigroup.Paper12.choose_four_add_eight_le_topLayer
#print axioms NumericalSemigroup.Paper12.G2_one_nonneg_allq
#print axioms NumericalSemigroup.Paper12.GLast_one_nonneg_allq
#print axioms NumericalSemigroup.Paper12.topLayer_LB_ge_Bq_allq_of_smallN
#print axioms NumericalSemigroup.Paper12.thm_toplayerallq
