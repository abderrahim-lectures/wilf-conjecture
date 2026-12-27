import NumericalSemigroup.Paper9Capacity

/-!
# Paper 9, Section `sec:levelpair`: the profile-refined bottleneck bound

This module proves the second displayed conclusion of `prop:bottleneck`:
for a counterexample `W(S) < 0` of depth `q >= 2` with `n = |P cap L| >= 2`,
`m <= (q+1) B_P(q) - 1`, where
`B_P(q) = n + sum_{j=2}^q sum_{r=2}^j sum_{lambda in Lambda_{j,r}} C(lambda)`
is `Bprofile S`.  It uses `lem_capacity` for the level counts.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- The paper's profile-refined bottleneck constant
`B_P(q) = n + sum_{j=2}^q capacityBound S j`. -/
noncomputable def Bprofile (S : NS) : ℕ :=
  S.Pleft.card + ∑ j ∈ Finset.Icc 2 S.q, capacityBound S j

/-- The top level count satisfies `d_q <= B_P(q)`. -/
lemma dq_le_Bprofile (S : NS) (hq : 2 ≤ S.q) :
    S.dq ≤ Bprofile S := by
  let n := S.Pleft.card
  have hdq : S.dq = Paper7.H S + S.alpha S.q := by
    have h := (Paper7.lem_rewrite S hq).2.1
    exact h
  have hH_eq : Paper7.H S = n + Dred S := by
    unfold Dred
    change Paper7.H S = n + (Paper7.H S - n)
    have hHn : n ≤ Paper7.H S := Paper7.H_ge_n S hq
    omega
  have hDred_sum : Dred S =
      ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j) :=
    Dred_eq_sum S hq
  have hDred_le : Dred S ≤
      ∑ j ∈ Finset.Icc 2 (S.q - 1), capacityBound S j := by
    rw [hDred_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact (lem_capacity S hq).1 j hj.1 (by omega)
  have hαq_le : S.alpha S.q ≤ capacityBound S S.q := (lem_capacity S hq).2
  have hsplit : Finset.Icc 2 S.q = insert S.q (Finset.Icc 2 (S.q - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hqnot : S.q ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hsum : ∑ j ∈ Finset.Icc 2 S.q, capacityBound S j =
      capacityBound S S.q + ∑ j ∈ Finset.Icc 2 (S.q - 1), capacityBound S j := by
    rw [hsplit, Finset.sum_insert hqnot]
  unfold Bprofile
  rw [hdq, hH_eq, hsum]
  omega

/-- From `W < 0` and `n >= 2`, `p_q + 1 <= q * d_q`. -/
lemma pq_succ_le_q_mul_dq (S : NS) (hq : 2 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (hW : S.W < 0) :
    S.p S.q + 1 ≤ S.q * S.dq := by
  let n := S.Pleft.card
  -- From `W < 0` derive `p_q + 1 ≤ q * d_q`.
  have hp_le : S.p S.q + 1 ≤ S.q * S.dq := by
    have hc := S.conductor_add_rho
    have hW0 : S.W0 = (n : ℤ) * (S.L.card : ℤ) -
        (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ) := by
      unfold NS.W0
      rfl
    have hW_eq : S.W = S.W0 + (S.p S.q : ℤ) *
        ((S.L.card : ℤ) - (S.q : ℤ)) := by
      rw [S.wilf_eq_pq_add_W0, add_comm]
    have hLq : 1 ≤ (S.L.card : ℤ) - (S.q : ℤ) := by
      have h45 := prop_45 S hq
      have hLprop : S.L.card =
          ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := h45.2.1
      have hα0 : S.alpha 0 = 1 := h45.2.2
      have hH := Paper7.H_eq_one_add_sum_alpha S hq
      have hHn : n ≤ Paper7.H S := Paper7.H_ge_n S hq
      have hsum_pos : 1 ≤ ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i := by
        have : 2 ≤ Paper7.H S := le_trans hn hHn
        omega
      have hsplit : Finset.range S.q = insert 0 (Finset.Icc 1 (S.q - 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 1) := by simp
      have hL_eq : S.L.card = S.q +
          ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
        rw [hLprop, hsplit, Finset.sum_insert hnot, hα0]
        have hz : (S.q - 0) * 1 = S.q := by simp
        rw [hz]
      -- Some positive term in `Icc 1 (q-1)` contributes at least `1`.
      obtain ⟨i0, hi0mem, hi0pos⟩ : ∃ i0 ∈ Finset.Icc 1 (S.q - 1),
          1 ≤ S.alpha i0 := by
        by_contra hnone
        push_neg at hnone
        have hzero : ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have := hnone i hi
          omega
        omega
      have hcoeff : 1 ≤ S.q - i0 := by
        rw [Finset.mem_Icc] at hi0mem
        omega
      have hterm : 1 ≤ (S.q - i0) * S.alpha i0 := by
        calc (1 : ℕ) = 1 * 1 := by ring
          _ ≤ (S.q - i0) * S.alpha i0 :=
              Nat.mul_le_mul hcoeff hi0pos
      have hsum_ge : 1 ≤
          ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
        have hsingle : (S.q - i0) * S.alpha i0 ≤
            ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i :=
          Finset.single_le_sum
            (f := fun i => (S.q - i) * S.alpha i)
            (fun i _ => Nat.zero_le _) hi0mem
        exact le_trans hterm hsingle
      have hLge : S.q + 1 ≤ S.L.card := by omega
      have hcast : (S.q : ℤ) + 1 ≤ (S.L.card : ℤ) := by exact_mod_cast hLge
      linarith
    have hpq0 : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
    have hpq_lt : (S.p S.q : ℤ) < (S.q : ℤ) * (S.dq : ℤ) := by
      have hneg : S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) < 0 := by
        rwa [← hW_eq]
      have hmul_ge : (S.p S.q : ℤ) ≤ (S.p S.q : ℤ) *
          ((S.L.card : ℤ) - (S.q : ℤ)) := by
        nlinarith
      have hW0le : -S.W0 ≤ (S.q : ℤ) * (S.dq : ℤ) := by
        rw [hW0]
        have hρ : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
        have hnL : (0 : ℤ) ≤ (n : ℤ) * (S.L.card : ℤ) := by positivity
        nlinarith
      linarith
    have hpqZ : (S.p S.q : ℤ) + 1 ≤ (S.q : ℤ) * (S.dq : ℤ) := by omega
    exact_mod_cast hpqZ
  exact hp_le

/-- **Profile-refined `prop:bottleneck`** (second displayed bound): every
counterexample `W(S) < 0` of depth `q >= 2` with `n = |P cap L| >= 2`
satisfies `m <= (q+1) B_P(q) - 1`. -/
theorem prop_bottleneck_profile (S : NS) (hq : 2 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (hW : S.W < 0) :
    S.mult ≤ (S.q + 1) * Bprofile S - 1 := by
  have hp_le := pq_succ_le_q_mul_dq S hq hn hW
  have hd := dq_le_Bprofile S hq
  have hpadd : S.p S.q + S.dq = S.mult := S.p_q_add_dq
  have hmulB : (S.q + 1) * S.dq ≤ (S.q + 1) * Bprofile S :=
    Nat.mul_le_mul_left _ hd
  have hq1mul : (S.q + 1) * S.dq = S.q * S.dq + S.dq := by
    rw [Nat.add_mul, Nat.one_mul]
  have hm_le : S.mult ≤ (S.q + 1) * S.dq - 1 := by omega
  exact le_trans hm_le (Nat.sub_le_sub_right hmulB 1)

end Paper9
end NumericalSemigroup
