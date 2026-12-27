import NumericalSemigroup.Paper9BlockLayers

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- `3!` times a third binomial coefficient, in natural arithmetic. -/
lemma six_mul_choose_three_gen (N : ℕ) :
    6 * Nat.choose N 3 = N * (N - 1) * (N - 2) := by
  have h1 := Nat.choose_succ_right_eq N 2
  have h2 := Nat.two_mul_choose_two N
  calc
    6 * Nat.choose N 3 = 2 * (Nat.choose N 3 * 3) := by ring
    _ = 2 * (Nat.choose N 2 * (N - 2)) := by rw [h1]
    _ = (2 * Nat.choose N 2) * (N - 2) := by ring
    _ = N * (N - 1) * (N - 2) := by rw [h2]

namespace BlockData

variable (D : BlockData)

/-! ## Interval disjointness of the top groups -/

/-- The `3A` and `A+B` intervals are disjoint. -/
lemma disjoint_sum3_sumPair_m3 : Disjoint (sumSetN D.A 3) (sumPairSet D.A D.B) := by
  rw [Finset.disjoint_left]
  intro x h3 hp
  have h3b := D.sum3_A_bounds h3
  have hpb := D.sumPair_bounds hp
  have hm := D.hm
  nlinarith

/-- The `3A` and `2B` intervals are disjoint. -/
lemma disjoint_sum3_sum2B : Disjoint (sumSetN D.A 3) (sumSetN D.B 2) := by
  rw [Finset.disjoint_left]
  intro x h3 h2
  have h3b := D.sum3_A_bounds h3
  have h2b := D.sum2_B_bounds h2
  have hm := D.hm
  nlinarith

/-- The `A+B` and `2B` intervals are disjoint. -/
lemma disjoint_sumPair_sum2B : Disjoint (sumPairSet D.A D.B) (sumSetN D.B 2) := by
  rw [Finset.disjoint_left]
  intro x hp h2
  have hpb := D.sumPair_bounds hp
  have h2b := D.sum2_B_bounds h2
  have hm := D.hm
  nlinarith

/-- The union of `3A` and `A+B` is disjoint from `2B`. -/
lemma disjoint_sum3_union_sumPair_sum2B :
    Disjoint (sumSetN D.A 3 ∪ sumPairSet D.A D.B) (sumSetN D.B 2) := by
  rw [Finset.disjoint_left]
  intro x hx h2
  rw [Finset.mem_union] at hx
  rcases hx with h3 | hp
  · exact (Finset.disjoint_left.mp D.disjoint_sum3_sum2B) h3 h2
  · exact (Finset.disjoint_left.mp D.disjoint_sumPair_sum2B) hp h2

/-! ## Exact cardinalities -/

/-- Translation/scaling injectivity gives `|A+B| = |A||B|`. -/
lemma card_sumPairSet : (sumPairSet D.A D.B).card = D.r * D.s := by
  classical
  rw [sumPairSet, Finset.card_image_of_injective _ D.hAB, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_coe, D.hA_card, D.hB_card]

/-- The two-sum cardinality is `C(r+1,2)`. -/
lemma card_sum2_A : (sumSetN D.A 2).card = (D.r + 1).choose 2 := by
  have h := card_sumSetN_of_injective (A := D.A) (n := 2) D.hA2
  rw [D.hA_card] at h
  have heq : D.r + 2 - 1 = D.r + 1 := by omega
  rw [heq] at h
  exact h

/-- The three-sum cardinality is `C(r+2,3)`. -/
lemma card_sum3_A : (sumSetN D.A 3).card = (D.r + 2).choose 3 := by
  have h := card_sumSetN_of_injective (A := D.A) (n := 3) D.hA3
  rw [D.hA_card] at h
  have heq : D.r + 3 - 1 = D.r + 2 := by omega
  rw [heq] at h
  exact h

/-- The level-two block has `C(s+1,2)` two-sums. -/
lemma card_sum2_B : (sumSetN D.B 2).card = (D.s + 1).choose 2 := by
  have h := card_sumSetN_of_injective (A := D.B) (n := 2) D.hB2
  rw [D.hB_card] at h
  have heq : D.s + 2 - 1 = D.s + 1 := by omega
  rw [heq] at h
  exact h

/-- The decomposable top Apéry count in binomial form. -/
lemma XqMinusP_card : D.NS.XqMinusP.card =
    (D.r + 2).choose 3 + D.r * D.s + (D.s + 1).choose 2 := by
  classical
  rw [D.XqMinusP_eq, Finset.card_union_of_disjoint D.disjoint_sum3_union_sumPair_sum2B,
    Finset.card_union_of_disjoint D.disjoint_sum3_sumPair_m3,
    D.card_sum3_A, D.card_sumPairSet, D.card_sum2_B]

/-- `α_0 = 1`. -/
lemma alpha_zero : D.NS.alpha 0 = 1 :=
  (prop_45 D.NS (by rw [D.q_eq]; norm_num)).2.2

/-- `α_1 = r`. -/
lemma alpha_one : D.NS.alpha 1 = D.r := by
  rw [NS.alpha, if_pos (by rw [D.q_eq]; norm_num), D.Xlevel_one_eq, D.hA_card]

/-- `α_2 = s`. -/
lemma alpha_two : D.NS.alpha 2 = D.s := by
  rw [NS.alpha, if_pos (by rw [D.q_eq]; norm_num), D.Xlevel_two_eq, D.hB_card]

/-- `α_3 = C(r+1,2)`. -/
lemma alpha_three : D.NS.alpha 3 = (D.r + 1).choose 2 := by
  rw [NS.alpha, if_pos (by rw [D.q_eq]; norm_num), D.Xlevel_three_eq, D.card_sum2_A]

/-- `α_4 = C(r+2,3)+rs+C(s+1,2)`. -/
lemma alpha_four : D.NS.alpha 4 =
    (D.r + 2).choose 3 + D.r * D.s + (D.s + 1).choose 2 := by
  calc
    D.NS.alpha 4 = D.NS.alpha D.NS.q := by rw [D.q_eq]
    _ = D.NS.XqMinusP.card := Paper7.alpha_q_eq_XqMinusP_card D.NS
    _ = _ := D.XqMinusP_card

/-- The top decomposable count `d_4` in binomial form. -/
lemma dq_eq_binomial : D.NS.dq =
    1 + D.r + D.s + (D.r + 1).choose 2 +
      ((D.r + 2).choose 3 + D.r * D.s + (D.s + 1).choose 2) := by
  have h := (prop_45 D.NS (by rw [D.q_eq]; norm_num)).1
  rw [D.q_eq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [D.alpha_zero, D.alpha_one, D.alpha_two, D.alpha_three, D.alpha_four] at h
  exact h

/-- The left-part cardinality in binomial form. -/
lemma L_card_eq_binomial : D.NS.L.card =
    4 + 3 * D.r + 2 * D.s + (D.r + 1).choose 2 := by
  have h := (prop_45 D.NS (by rw [D.q_eq]; norm_num)).2.1
  rw [D.q_eq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [D.alpha_zero, D.alpha_one, D.alpha_two, D.alpha_three] at h
  norm_num at h
  exact h

/-! ## Polynomial forms of `d_4` and `|L|` -/

/-- `6d_4` is the displayed third-degree polynomial. -/
lemma six_mul_dq : 6 * D.NS.dq =
    D.r ^ 3 + 6 * D.r ^ 2 + 6 * D.r * D.s + 11 * D.r +
      3 * D.s ^ 2 + 9 * D.s + 6 := by
  have hd := D.dq_eq_binomial
  have h2 := Nat.two_mul_choose_two (D.r + 1)
  have h3 := six_mul_choose_three_gen (D.r + 2)
  have hs2 := Nat.two_mul_choose_two (D.s + 1)
  simp only [Nat.add_sub_cancel] at h2 hs2
  have h3eq : D.r + 2 - 1 = D.r + 1 := by omega
  rw [h3eq] at h3
  have h3eq2 : D.r + 2 - 2 = D.r := by omega
  rw [h3eq2] at h3
  nlinarith

/-- Twice the left-part cardinality is `r^2+7r+4s+8`. -/
lemma two_mul_L_card : 2 * D.NS.L.card =
    D.r ^ 2 + 7 * D.r + 4 * D.s + 8 := by
  have hL := D.L_card_eq_binomial
  have h2 := Nat.two_mul_choose_two (D.r + 1)
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

/-- `d_4` in the paper's exact natural-number division form. -/
lemma dq_eq_polynomial : D.NS.dq =
    (D.r ^ 3 + 6 * D.r ^ 2 + 6 * D.r * D.s + 11 * D.r +
      3 * D.s ^ 2 + 9 * D.s + 6) / 6 := by
  have h := D.six_mul_dq
  omega

/-- `|L|` in the paper's exact natural-number division form. -/
lemma L_card_eq_polynomial : D.NS.L.card =
    (D.r ^ 2 + 7 * D.r + 4 * D.s + 8) / 2 := by
  have h := D.two_mul_L_card
  omega

/-! ## `W_0`, `W`, and a uniform positivity criterion -/

/-- Six times `W_0` is the negative of the paper's cubic numerator. -/
lemma six_mul_W0 : 6 * D.NS.W0 =
    -((D.r : ℤ) * ((D.r : ℤ) ^ 2 - 3 * (D.r : ℤ) * (D.s : ℤ) -
      9 * (D.s : ℤ) - 1)) := by
  have h := q4_slack D.NS D.q_eq
  rw [D.rho_eq, D.Pleft_card_eq, D.alpha_one, D.alpha_two,
    D.alpha_three, D.alpha_four] at h
  have h2 := Nat.two_mul_choose_two (D.r + 1)
  have h3 := six_mul_choose_three_gen (D.r + 2)
  have hs2 := Nat.two_mul_choose_two (D.s + 1)
  simp only [Nat.add_sub_cancel] at h2 hs2
  have h3eq : D.r + 2 - 1 = D.r + 1 := by omega
  rw [h3eq] at h3
  have h3eq2 : D.r + 2 - 2 = D.r := by omega
  rw [h3eq2] at h3
  have h2Z : 2 * (((D.r + 1).choose 2 : ℕ) : ℤ) =
      ((D.r + 1 : ℕ) : ℤ) * (D.r : ℤ) := by exact_mod_cast h2
  have h3Z : 6 * (((D.r + 2).choose 3 : ℕ) : ℤ) =
      ((D.r + 2 : ℕ) : ℤ) * ((D.r + 1 : ℕ) : ℤ) * (D.r : ℤ) := by
    exact_mod_cast h3
  have hs2Z : 2 * (((D.s + 1).choose 2 : ℕ) : ℤ) =
      ((D.s + 1 : ℕ) : ℤ) * (D.s : ℤ) := by exact_mod_cast hs2
  push_cast at h h2Z h3Z hs2Z
  norm_num at h
  nlinarith

/-- The exact `W_0` formula from Corollary `cor:twoblockinv`. -/
lemma W0_eq : D.NS.W0 =
    -((D.r : ℤ) * ((D.r : ℤ) ^ 2 - 3 * (D.r : ℤ) * (D.s : ℤ) -
      9 * (D.s : ℤ) - 1)) / 6 := by
  have h := D.six_mul_W0
  omega

/-- `W = (n+m-d_4)|L|-4m`, with subtraction in the integers. -/
lemma W_eq : D.NS.W =
    (((D.r : ℤ) + (D.s : ℤ) + 1 + (D.m : ℤ) - (D.NS.dq : ℤ)) *
      (D.NS.L.card : ℤ)) - 4 * (D.m : ℤ) := by
  have he := D.NS.embeddingDim_eq_Pleft_add_pq
  have hp := D.NS.p_q_add_dq
  have heZ : (D.NS.embeddingDim : ℤ) =
      (D.NS.Pleft.card : ℤ) + (D.NS.p D.NS.q : ℤ) := by exact_mod_cast he
  have hpZ : (D.NS.p D.NS.q : ℤ) + (D.NS.dq : ℤ) = (D.NS.mult : ℤ) := by
    exact_mod_cast hp
  rw [D.mult_eq] at hpZ
  unfold NS.W
  rw [heZ, D.conductor_eq, D.Pleft_card_eq]
  push_cast
  nlinarith

/-- If `r ≥ 1`, then `|L| ≥ 8`. -/
lemma eight_le_L_card (hr : 1 ≤ D.r) : 8 ≤ D.NS.L.card := by
  have h := D.two_mul_L_card
  nlinarith

/-- Uniform positivity: the large-scale construction only needs
`2d_4 < m`; the polynomial bounds later give this with a wide margin. -/
lemma W_pos (hr : 1 ≤ D.r) (hm : 2 * D.NS.dq < D.m) : 0 < D.NS.W := by
  have hL := D.eight_le_L_card hr
  have hLZ : (8 : ℤ) ≤ (D.NS.L.card : ℤ) := by exact_mod_cast hL
  have hmZ : 2 * (D.NS.dq : ℤ) < (D.m : ℤ) := by exact_mod_cast hm
  have hd0 : (0 : ℤ) ≤ (D.NS.dq : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (D.r : ℤ) + (D.s : ℤ) + 1 := by positivity
  have hstep : ((D.NS.dq : ℤ) - ((D.r : ℤ) + (D.s : ℤ) + 1)) *
      (D.NS.L.card : ℤ) ≤ (D.NS.dq : ℤ) * (D.NS.L.card : ℤ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hscale : (D.NS.dq : ℤ) * (D.NS.L.card : ℤ) ≤
      2 * (D.NS.dq : ℤ) * ((D.NS.L.card : ℤ) - 4) := by
    nlinarith
  have hmul : 2 * (D.NS.dq : ℤ) * ((D.NS.L.card : ℤ) - 4) <
      (D.m : ℤ) * ((D.NS.L.card : ℤ) - 4) := by
    exact mul_lt_mul_of_pos_right hmZ (by linarith)
  rw [D.W_eq]
  nlinarith

end BlockData
end Paper9
end NumericalSemigroup
