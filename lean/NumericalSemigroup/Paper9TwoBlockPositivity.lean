import NumericalSemigroup.Paper9TwoBlockFamily

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- A finite set of integers bounded by `N` has at most `N+1` elements. -/
lemma card_le_of_forall_le {X : Finset ℕ} {N : ℕ} (h : ∀ x ∈ X, x ≤ N) :
    X.card ≤ N + 1 := by
  have hsub : X ⊆ Finset.range (N + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (by have := h x hx; omega)
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_range] using hc

namespace TwoBlockInput

variable (T : TwoBlockInput)

/-- The scaled second raw block has cardinality `s`. -/
lemma scaledC_card : (T.C.image (fun c => T.K * c)).card = T.s := by
  classical
  rw [Finset.card_image_of_injective _ (fun a b h =>
    Nat.eq_of_mul_eq_mul_left T.K_pos (show T.K * a = T.K * b from h)), T.hC_card]

/-- Addition is injective on the raw `A` and scaled `C` subtypes. -/
lemma rawCross_image_injective : Function.Injective
    (fun p : {x // x ∈ T.A} × {y // y ∈ T.C.image (fun c => T.K * c)} =>
      p.1.1 + p.2.1) := by
  classical
  intro p q hpq
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases q with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
  rw [Finset.mem_image] at hb hb'
  rcases hb with ⟨c, hc, rfl⟩
  rcases hb' with ⟨c', hc', rfl⟩
  have hraw : a + T.K * c = a' + T.K * c' := hpq
  have hpairs :
      (⟨⟨a, ha⟩, ⟨c, hc⟩⟩ : {x // x ∈ T.A} × {y // y ∈ T.C}) =
        (⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ : {x // x ∈ T.A} × {y // y ∈ T.C}) :=
    rawCross_injective T.K_pos (fun a ha => T.A_lt_K ha) hraw
  have ha_eq : a = a' := congrArg (fun z => z.1.1) hpairs
  have hc_eq : c = c' := congrArg (fun z => z.2.1) hpairs
  cases ha_eq
  cases hc_eq
  rfl

/-- Raw cross sums have exactly `rs` elements. -/
lemma rawCross_card : (sumPairSet T.A (T.C.image (fun c => T.K * c))).card =
    T.r * T.s := by
  classical
  rw [sumPairSet, Finset.card_image_of_injective _
    T.rawCross_image_injective, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_coe, T.hA_card, T.scaledC_card]

/-- Every raw cross sum is at most `D+E`. -/
lemma rawCross_le {x : ℕ}
    (hx : x ∈ sumPairSet T.A (T.C.image (fun c => T.K * c))) : x ≤ T.D + T.E := by
  rw [mem_sumPairSet_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  rw [Finset.mem_image] at hb
  rcases hb with ⟨c, hc, rfl⟩
  have haD := T.hA_bound a ha
  have hcE := T.scaled_le_E hc
  omega

/-- The raw first-block size is at most `D+1`. -/
lemma r_le_D_add_one : T.r ≤ T.D + 1 := by
  rw [← T.hA_card]
  exact card_le_of_forall_le T.hA_bound

/-- The raw second-block size is at most `E0+1`. -/
lemma s_le_E0_add_one : T.s ≤ T.E0 + 1 := by
  rw [← T.hC_card]
  exact card_le_of_forall_le T.hC_bound

/-- `E0 ≤ E`. -/
lemma E0_le_E : T.E0 ≤ T.E := by
  unfold E
  exact Nat.le_mul_of_pos_left T.E0 T.K_pos

/-- `C(r+2,3) ≤ 3D+1`. -/
lemma choose_three_le : (T.r + 2).choose 3 ≤ 3 * T.D + 1 := by
  have hcard : (sumSetN T.A 3).card = (T.r + 2).choose 3 := by
    have h := card_sumSetN_of_injective (A := T.A) (n := 3) T.hA3
    rw [T.hA_card] at h
    have heq : T.r + 3 - 1 = T.r + 2 := by omega
    rw [heq] at h
    exact h
  rw [← hcard]
  apply card_le_of_forall_le
  intro x hx
  rw [mem_sumSetN_three_iff] at hx
  rcases hx with ⟨a, ha, b, hb, c, hc, rfl⟩
  have haD := T.hA_bound a ha
  have hbD := T.hA_bound b hb
  have hcD := T.hA_bound c hc
  omega

/-- `C(r+1,2) ≤ 2D+1`. -/
lemma choose_two_A_le : (T.r + 1).choose 2 ≤ 2 * T.D + 1 := by
  have hcard : (sumSetN T.A 2).card = (T.r + 1).choose 2 := by
    have h := card_sumSetN_of_injective (A := T.A) (n := 2)
      (IsB2_of_IsB3 T.hA_zero T.hA3)
    rw [T.hA_card] at h
    have heq : T.r + 2 - 1 = T.r + 1 := by omega
    rw [heq] at h
    exact h
  rw [← hcard]
  apply card_le_of_forall_le
  intro x hx
  rw [mem_sumSetN_two_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have haD := T.hA_bound a ha
  have hbD := T.hA_bound b hb
  omega

/-- `C(s+1,2) ≤ 2E0+1`. -/
lemma choose_two_C_le_E0 : (T.s + 1).choose 2 ≤ 2 * T.E0 + 1 := by
  have hcard : (sumSetN T.C 2).card = (T.s + 1).choose 2 := by
    have h := card_sumSetN_of_injective (A := T.C) (n := 2) T.hC2
    rw [T.hC_card] at h
    have heq : T.s + 2 - 1 = T.s + 1 := by omega
    rw [heq] at h
    exact h
  rw [← hcard]
  apply card_le_of_forall_le
  intro x hx
  rw [mem_sumSetN_two_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have haE := T.hC_bound a ha
  have hbE := T.hC_bound b hb
  omega

/-- `C(s+1,2) ≤ 2E+1`. -/
lemma choose_two_C_le : (T.s + 1).choose 2 ≤ 2 * T.E + 1 := by
  have h := T.choose_two_C_le_E0
  have hE := T.E0_le_E
  nlinarith

/-- `rs ≤ D+E+1`. -/
lemma rs_le : T.r * T.s ≤ T.D + T.E + 1 := by
  rw [← T.rawCross_card]
  exact card_le_of_forall_le (fun x hx => T.rawCross_le hx)

/-- Uniform linear bound `d_4 ≤ 7(D+E+1)`. -/
lemma dq_le_seven : T.semigroup.dq ≤ 7 * (T.D + T.E + 1) := by
  rw [T.toBlockData.dq_eq_binomial]
  have hr := T.r_le_D_add_one
  have hs0 := T.s_le_E0_add_one
  have hE0 := T.E0_le_E
  have h2 := T.choose_two_A_le
  have h3 := T.choose_three_le
  have hc2 := T.choose_two_C_le
  have hrs := T.rs_le
  change 1 + T.r + T.s + (T.r + 1).choose 2 +
    ((T.r + 2).choose 3 + T.r * T.s + (T.s + 1).choose 2) ≤ _
  nlinarith

/-- `D+E+1 ≤ 2M`. -/
lemma D_E_add_one_le_two_M : T.D + T.E + 1 ≤ 2 * T.M := by
  have hD := T.D_lt_M
  have hE := T.E_lt_M
  omega

/-- The large-scale construction satisfies the uniform positivity bound
`2d_4 < m` with a factor of more than thirty to spare. -/
lemma two_dq_lt_m : 2 * T.semigroup.dq < T.m := by
  have hd := T.dq_le_seven
  have hM := T.D_E_add_one_le_two_M
  have hpos := T.M_pos
  unfold m
  nlinarith

/-- Wilf's number is strictly positive for every two-block input. -/
lemma W_pos : 0 < T.semigroup.W := T.toBlockData.W_pos T.hr T.two_dq_lt_m

/-- **`cor:twoblockinv`**: all exact invariants and positivity, with no
additional arithmetic or structural hypothesis. -/
theorem cor_twoblockinv (T : TwoBlockInput) :
    T.semigroup.alpha 0 = 1 ∧ T.semigroup.alpha 1 = T.r ∧
    T.semigroup.alpha 2 = T.s ∧
    T.semigroup.alpha 3 = (T.r + 1).choose 2 ∧
    T.semigroup.alpha 4 = (T.r + 2).choose 3 + T.r * T.s + (T.s + 1).choose 2 ∧
    T.semigroup.L.card = (T.r ^ 2 + 7 * T.r + 4 * T.s + 8) / 2 ∧
    T.semigroup.dq =
      (T.r ^ 3 + 6 * T.r ^ 2 + 6 * T.r * T.s + 11 * T.r +
        3 * T.s ^ 2 + 9 * T.s + 6) / 6 ∧
    T.semigroup.W0 =
      -((T.r : ℤ) * ((T.r : ℤ) ^ 2 - 3 * (T.r : ℤ) * (T.s : ℤ) -
        9 * (T.s : ℤ) - 1)) / 6 ∧
    T.semigroup.W =
      (((T.r : ℤ) + (T.s : ℤ) + 1 + (T.m : ℤ) - (T.semigroup.dq : ℤ)) *
        (T.semigroup.L.card : ℤ)) - 4 * (T.m : ℤ) ∧
    0 < T.semigroup.W := by
  exact ⟨T.toBlockData.alpha_zero, T.toBlockData.alpha_one,
    T.toBlockData.alpha_two, T.toBlockData.alpha_three,
    T.toBlockData.alpha_four, T.toBlockData.L_card_eq_polynomial,
    T.toBlockData.dq_eq_polynomial, T.toBlockData.W0_eq,
    T.toBlockData.W_eq, T.W_pos⟩

end TwoBlockInput


/-! ## Root-level paper wrappers -/

/-- Root-level wrapper for `thm:twoblock`. -/
theorem thm_twoblock (T : TwoBlockInput) :
    T.semigroup.mult = T.m ∧ T.semigroup.conductor = 4 * T.m ∧
    T.semigroup.q = 4 ∧ T.semigroup.rho = 0 ∧
    T.semigroup.Pleft = insert T.m (T.A1 ∪ T.B1) ∧
    T.semigroup.Pleft.card = T.r + T.s + 1 ∧
    T.semigroup.Xlevel 1 = T.A1 ∧ T.semigroup.Xlevel 2 = T.B1 ∧
    T.semigroup.Xlevel 3 = sumSetN T.A1 2 ∧
    T.semigroup.XqMinusP =
      (sumSetN T.A1 3 ∪ sumPairSet T.A1 T.B1) ∪ sumSetN T.B1 2 :=
  T.thm_twoblock

/-- Root-level wrapper for `cor:twoblockinv`. -/
theorem cor_twoblockinv (T : TwoBlockInput) :
    T.semigroup.alpha 0 = 1 ∧ T.semigroup.alpha 1 = T.r ∧
    T.semigroup.alpha 2 = T.s ∧
    T.semigroup.alpha 3 = (T.r + 1).choose 2 ∧
    T.semigroup.alpha 4 = (T.r + 2).choose 3 + T.r * T.s + (T.s + 1).choose 2 ∧
    T.semigroup.L.card = (T.r ^ 2 + 7 * T.r + 4 * T.s + 8) / 2 ∧
    T.semigroup.dq =
      (T.r ^ 3 + 6 * T.r ^ 2 + 6 * T.r * T.s + 11 * T.r +
        3 * T.s ^ 2 + 9 * T.s + 6) / 6 ∧
    T.semigroup.W0 =
      -((T.r : ℤ) * ((T.r : ℤ) ^ 2 - 3 * (T.r : ℤ) * (T.s : ℤ) -
        9 * (T.s : ℤ) - 1)) / 6 ∧
    T.semigroup.W =
      (((T.r : ℤ) + (T.s : ℤ) + 1 + (T.m : ℤ) - (T.semigroup.dq : ℤ)) *
        (T.semigroup.L.card : ℤ)) - 4 * (T.m : ℤ) ∧
    0 < T.semigroup.W :=
  T.cor_twoblockinv

end Paper9
end NumericalSemigroup
