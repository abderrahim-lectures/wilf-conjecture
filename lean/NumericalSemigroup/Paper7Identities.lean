import NumericalSemigroup.Paper7Core
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.Depth5GenStrata
import NumericalSemigroup.GeneralProfileBands

/-!
# Paper 7, Section 2: completion identities, sign criterion, and recalled bounds

This file formalises:

* recalled `prop:45` (Eliahou 2018, Proposition 4.5): `d_q = ∑_{i=0}^q α_i`
  and `|L| = ∑_{i=0}^{q-1}(q-i) α_i` (via the existing `N2Assembly` lemmas);
* recalled `lem:alpha` (Eliahou 2018, Notation 4.4): `α_0 = 1`, `α_1 = p_1 - 1`,
  and `α_i ≥ p_i` for `2 ≤ i ≤ q-1`;
* recalled `prop:22` (Eliahou--Fromentin 2019, Proposition 2.2):
  `W = W_0 + p_q(|L|-q)` (the existing `NS.wilf_eq_pq_add_W0`);
* `lem:rewrite`: `m = H + α_q + p_q`, `d_q = H + α_q = m - p_q`, `e = n + p_q`;
* `lem:rewriteW`: the three identities rewriting `W`, `W_0`, and `q W`;
* `cor:sign`: the sign criterion in the two cases `n|L| ≥ c` and `n|L| < c`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper7

/-! ## Recalled Proposition 4.5 of Eliahou (2018) -/

/-- **Recalled `prop:45`** (Eliahou 2018, Proposition 4.5): for depth `q ≥ 2`,
`d_q = ∑_{i=0}^q α_i` and `|L(S)| = ∑_{i=0}^{q-1} (q-i) α_i`. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i :=
  ⟨N2Assembly.dq_eq_sum_alpha S hq, N2Assembly.L_card_eq_sum_alpha S hq⟩

/-! ## Recalled Notation 4.4 of Eliahou (2018) -/

/-- Every primitive element in level `i ≥ 2` is an Apéry element. -/
lemma Plevel_subset_Xlevel_of_two_le {S : NS} {i x : ℕ} (hi : 2 ≤ i)
    (hx : x ∈ S.Plevel i) : x ∈ S.Xlevel i := by
  rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
  have hprim := (S.mem_primitives).1 hxprimMem
  have hpos : 0 < x := hprim.2.1
  have hxge : S.mult ≤ x := S.mult_le hxS hpos
  -- Level `i ≥ 2` lies strictly above `m`.
  have hlt_low : 2 * S.mult - S.rho ≤ x := by
    have hmul : 2 * S.mult ≤ i * S.mult := Nat.mul_le_mul_right S.mult hi
    have hsub := Nat.sub_le_sub_right hmul S.rho
    exact le_trans hsub hlev.1
  have hgt_m : S.mult < x := by
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    have h2 : 2 * S.mult - S.rho > S.mult := by omega
    omega
  -- If `x - m` were in `S`, then `x = m + (x - m)` would be decomposable.
  have hxm_not : x - S.mult ∉ S := by
    intro hxm
    have hxm_pos : 0 < x - S.mult := by omega
    exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hxm S.mult_pos hxm_pos
      (by omega : x = S.mult + (x - S.mult))
  refine (S.mem_Xlevel).2 ⟨(S.mem_apery).2 ⟨hxS, Or.inr hxm_not⟩, hlev⟩

/-- **Recalled `lem:alpha`** (Eliahou 2018, Notation 4.4): if `q ≥ 2`, then
`α_0 = 1`, `α_1 = p_1 - 1`, and `α_i ≥ p_i` for every `2 ≤ i ≤ q-1`. -/
theorem lem_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.alpha 0 = 1 ∧
    S.alpha 1 = S.p 1 - 1 ∧
    ∀ i, 2 ≤ i → i ≤ S.q - 1 → S.p i ≤ S.alpha i := by
  refine ⟨?_, ?_, ?_⟩
  · exact N2Assembly.alpha_zero_NS S (by omega)
  · -- `Plevel 1 = {m} ∪ X_1` and `m ∉ X_1`.
    have hP : S.Plevel 1 = insert S.mult (S.Xlevel 1) := Depth5Gen.Plevel_one_eq hq
    have hcard : S.p 1 = (S.Xlevel 1).card + 1 := by
      unfold NS.p
      rw [hP, Finset.card_insert_of_notMem (Section5.mult_not_mem_Xlevel_one S)]
    have halpha1 : S.alpha 1 = (S.Xlevel 1).card := by
      unfold NS.alpha
      rw [ite_eq_left (by omega : 1 < S.q)]
    omega
  · intro i hi2 hile
    have hilt : i < S.q := by omega
    have halpha : S.alpha i = (S.Xlevel i).card := by
      unfold NS.alpha
      rw [ite_eq_left hilt]
    rw [halpha]
    unfold NS.p
    apply Finset.card_le_card
    intro x hx
    exact Plevel_subset_Xlevel_of_two_le hi2 hx

/-! ## Recalled Proposition 2.2 of Eliahou--Fromentin (2019) -/

/-- **Recalled `prop:22`** (Eliahou--Fromentin 2019, Proposition 2.2):
`W(S) = W_0(S) + p_q(|L| - q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  have h := S.wilf_eq_pq_add_W0
  linarith

/-! ## `lem:rewrite`: the completion identities -/

/-- **Lemma `lem:rewrite`**: for depth `q ≥ 2`,
`m = H + α_q + p_q`, `d_q = H + α_q = m - p_q`, and `e = n + p_q`. -/
theorem lem_rewrite (S : NS) (hq : 2 ≤ S.q) :
    S.mult = H S + S.alpha S.q + S.p S.q ∧
    S.dq = H S + S.alpha S.q ∧
    S.dq = S.mult - S.p S.q ∧
    S.embeddingDim = n S + S.p S.q := by
  have hdq : S.dq = H S + S.alpha S.q := by
    have h := N2Assembly.dq_eq_sum_alpha S hq
    unfold H
    rw [h, Finset.sum_range_succ]
  have hpadd : S.p S.q + S.dq = S.mult := S.p_q_add_dq
  have he : S.embeddingDim = S.Pleft.card + S.p S.q :=
    S.embeddingDim_eq_Pleft_add_pq
  refine ⟨?_, hdq, ?_, ?_⟩
  · omega
  · omega
  · unfold n
    omega

/-! ## `lem:rewriteW`: rewriting `W`, `W_0`, and `q W` -/

/-- **Lemma `lem:rewriteW`**: the three exact rewriting identities in terms of
`p_q`, `|L|`, `n = |P ∩ L|` and `c`. -/
theorem lem_rewriteW (S : NS) :
    S.W = (S.p S.q : ℤ) * (S.L.card : ℤ) -
      ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) ∧
    S.W0 = (S.q : ℤ) * (S.p S.q : ℤ) -
      ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) ∧
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have hmZ : (S.mult : ℤ) = (S.p S.q : ℤ) + (S.dq : ℤ) := by
    exact_mod_cast (S.p_q_add_dq).symm
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  have hdq : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by linarith
  have hrho : (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.conductor : ℤ) := by
    linarith
  have hW0 : S.W0 = (S.q : ℤ) * (S.p S.q : ℤ) -
      ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) := by
    unfold NS.W0
    rw [hdq, hrho]
    ring
  have hW : S.W = (S.p S.q : ℤ) * (S.L.card : ℤ) -
      ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) := by
    have h := S.wilf_eq_pq_add_W0
    rw [h, hW0]
    ring
  refine ⟨hW, hW0, ?_⟩
  rw [hW, hW0]
  ring

/-! ## `cor:sign`: the sign criterion -/

/-- **Corollary `cor:sign`**: if `n|L| ≥ c`, then `W ≥ 0` and `W_0 ≥ 0`; if
`n|L| < c`, then `W ≥ 0` is equivalent to
`|L| W_0 ≥ (|L|-q)(n|L|-c)`, while `W_0 < 0 ↔ q p_q < c - n|L|` and
`W < 0 ↔ |L| p_q < c - n|L|`. -/
theorem cor_sign (S : NS) :
    ((S.Pleft.card : ℤ) * (S.L.card : ℤ) ≥ (S.conductor : ℤ) →
      S.W ≥ 0 ∧ S.W0 ≥ 0) ∧
    ((S.Pleft.card : ℤ) * (S.L.card : ℤ) < (S.conductor : ℤ) →
      (0 ≤ S.W ↔
          (S.L.card : ℤ) * S.W0 ≥
            ((S.L.card : ℤ) - (S.q : ℤ)) *
              ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ))) ∧
      (S.W0 < 0 ↔
          (S.q : ℤ) * (S.p S.q : ℤ) <
            (S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) ∧
      (S.W < 0 ↔
          (S.L.card : ℤ) * (S.p S.q : ℤ) <
            (S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ))) := by
  constructor
  · intro hge
    have hdeficit : (S.conductor : ℤ) -
        (S.Pleft.card : ℤ) * (S.L.card : ℤ) ≤ 0 := by linarith
    have hW := (lem_rewriteW S).1
    have hW0 := (lem_rewriteW S).2.1
    have hpL : (0 : ℤ) ≤ (S.p S.q : ℤ) * (S.L.card : ℤ) := by positivity
    have hq : (0 : ℤ) ≤ (S.q : ℤ) * (S.p S.q : ℤ) := by positivity
    constructor <;> linarith
  · intro hlt
    have hWsplit : S.W = (S.L.card : ℤ) * (S.p S.q : ℤ) -
        ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) := by
      have h := (lem_rewriteW S).1
      linarith
    have hW0 := (lem_rewriteW S).2.1
    have hqW := (lem_rewriteW S).2.2
    have hdef : (S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ) > 0 := by
      linarith
    have hqpos : (0 : ℤ) < (S.q : ℤ) := by exact_mod_cast S.q_pos
    refine ⟨?_, ?_, ?_⟩
    · -- `0 ≤ W ↔ |L| W_0 ≥ (|L|-q)(n|L|-c)`.
      constructor
      · intro hW
        have hmul : (0 : ℤ) ≤ (S.q : ℤ) * S.W :=
          mul_nonneg (le_of_lt hqpos) hW
        linarith
      · intro hle
        have hmul : (0 : ℤ) ≤ (S.q : ℤ) * S.W := by linarith
        by_contra hnot
        have hneg : S.W < 0 := lt_of_not_ge hnot
        nlinarith
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith


/-! ## Helpers for `H`, `n`, and the profile sum `∑ p_j` -/

/-- `H` split into the level-zero term `α_0 = 1` and the sum over levels
`1, ..., q-1`. -/
lemma H_eq_one_add_sum_alpha (S : NS) (hq : 2 ≤ S.q) :
    H S = 1 + ∑ j ∈ Finset.Icc 1 (S.q - 1), S.alpha j := by
  have hI : Finset.Icc 1 (S.q - 1) = Finset.Ico 1 S.q := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold H
  conv_lhs => rw [show S.q = (S.q - 1) + 1 by omega]
  rw [Finset.sum_range_succ']
  rw [N2Assembly.alpha_zero_NS S (by omega)]
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_comm 1]

/-- The left-primitive count is the sum of the profile entries:
`|P ∩ L| = ∑_{j=1}^{q-1} p_j` for `q ≥ 2`. -/
lemma Pleft_card_eq_sum_p (S : NS) (hq : 2 ≤ S.q) :
    S.Pleft.card = ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j :=
  GeneralProfileBands.Pleft_card_eq_sum_p S hq

/-- `H ≥ n` for depth at least two: every left primitive (except `m`, which
accounts for the `α_0 = 1` term) contributes at least one Apéry element. -/
lemma H_ge_n (S : NS) (hq : 2 ≤ S.q) : S.Pleft.card ≤ H S := by
  have hsplit : Finset.Icc 1 (S.q - 1) = insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
  rw [Pleft_card_eq_sum_p S hq, H_eq_one_add_sum_alpha S hq, hsplit]
  rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
  have h1 := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq
  have hrest : (∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j) ≤
      ∑ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact (lem_alpha S hq).2.2 j hj'.1 (by omega)
  omega

/-- `H ≥ 1` for depth at least two (the `α_0 = 1` term). -/
lemma H_ge_one (S : NS) (hq : 2 ≤ S.q) : 1 ≤ H S := by
  rw [H_eq_one_add_sum_alpha S hq]
  omega

end Paper7
end NumericalSemigroup
