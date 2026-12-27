import NumericalSemigroup.Paper9BlockConstruction

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-! ## Cross sums of translated/scaled blocks -/

/-- Base-`K` injectivity persists after independent translations of the two
blocks. -/
lemma cross_shiftScale_injective {A C : Finset ℕ} (a0 b0 K : ℕ) (hK : 0 < K)
    (hA : ∀ a ∈ A, a < K) :
    Function.Injective
      (fun p : {x // x ∈ A.image (fun a => a0 + a)} ×
        {y // y ∈ C.image (fun c => b0 + K * c)} => p.1.1 + p.2.1) := by
  classical
  intro p q hpq
  rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  rcases q with ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
  rw [Finset.mem_image] at hx hx'
  rw [Finset.mem_image] at hy hy'
  rcases hx with ⟨a, ha, rfl⟩
  rcases hx' with ⟨a', ha', rfl⟩
  rcases hy with ⟨c, hc, rfl⟩
  rcases hy' with ⟨c', hc', rfl⟩
  have hraw : a + K * c = a' + K * c' := by
    change a0 + a + (b0 + K * c) = a0 + a' + (b0 + K * c') at hpq
    omega
  have hpairs :
      (⟨⟨a, ha⟩, ⟨c, hc⟩⟩ : {x // x ∈ A} × {y // y ∈ C}) =
        (⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ : {x // x ∈ A} × {y // y ∈ C}) :=
    rawCross_injective hK hA hraw
  have ha_eq : a = a' := congrArg (fun z => z.1.1) hpairs
  have hc_eq : c = c' := congrArg (fun z => z.2.1) hpairs
  cases ha_eq
  cases hc_eq
  rfl

/-! ## The paper's raw two-block input -/

/-- Exact hypotheses of `thm:twoblock`: a nonempty `B_3` block and a possibly
empty `B_2` block, with their stated minima and maxima. -/
structure TwoBlockInput where
  A : Finset ℕ
  C : Finset ℕ
  r : ℕ
  s : ℕ
  D : ℕ
  E0 : ℕ
  hr : 1 ≤ r
  hA_card : A.card = r
  hC_card : C.card = s
  hA_zero : 0 ∈ A
  hA_max_mem : D ∈ A
  hA_bound : ∀ a ∈ A, a ≤ D
  hC_zero : 0 < s → 0 ∈ C
  hC_max_mem : 0 < s → E0 ∈ C
  hC_bound : ∀ c ∈ C, c ≤ E0
  hA3 : IsB3 A
  hC2 : IsB2 C

namespace TwoBlockInput

variable (T : TwoBlockInput)

/-- Base used to separate raw `A` digits from raw `C` digits. -/
def K : ℕ := T.D + 1

/-- The maximum scaled entry of the second block. -/
def E : ℕ := T.K * T.E0

/-- Uniform strict upper bound for both offsets and both cardinalities. -/
def M : ℕ := max (max T.D T.E) (max T.r T.s) + 1

/-- Multiplicity `m = 1000M`. -/
def m : ℕ := 1000 * T.M

/-- Offset `a0 = 1520M = (38/25)m`. -/
def a0 : ℕ := 1520 * T.M

/-- Offset `b0 = 2490M = (249/100)m`. -/
def b0 : ℕ := 2490 * T.M

/-- First translated block `A_1 = a0+A`. -/
def A1 : Finset ℕ := T.A.image (fun a => T.a0 + a)

/-- Second translated/scaled block `B_1 = b0+K*C`. -/
def B1 : Finset ℕ := T.C.image (fun c => T.b0 + T.K * c)

/-- `0 < K`. -/
lemma K_pos : 0 < T.K := by unfold K; omega

/-- Every raw `A` entry is a proper base-`K` digit. -/
lemma A_lt_K {a : ℕ} (ha : a ∈ T.A) : a < T.K := by
  have h := T.hA_bound a ha
  unfold K
  omega

/-- `D < M`. -/
lemma D_lt_M : T.D < T.M := by
  unfold M
  have hle : T.D ≤ max (max T.D T.E) (max T.r T.s) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  omega

/-- `E < M`. -/
lemma E_lt_M : T.E < T.M := by
  unfold M
  have hle : T.E ≤ max (max T.D T.E) (max T.r T.s) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  omega

/-- `r < M`. -/
lemma r_lt_M : T.r < T.M := by
  unfold M
  have hle : T.r ≤ max (max T.D T.E) (max T.r T.s) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  omega

/-- `s < M`. -/
lemma s_lt_M : T.s < T.M := by
  unfold M
  have hle : T.s ≤ max (max T.D T.E) (max T.r T.s) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  omega

/-- `M` is positive. -/
lemma M_pos : 0 < T.M := by unfold M; omega

/-- The scaled entries of `C` are bounded by `E`. -/
lemma scaled_le_E {c : ℕ} (hc : c ∈ T.C) : T.K * c ≤ T.E := by
  unfold E
  exact Nat.mul_le_mul_left T.K (T.hC_bound c hc)

/-- The first translated block has cardinality `r`. -/
lemma A1_card : T.A1.card = T.r := by
  classical
  rw [A1, Finset.card_image_of_injective _ (shift_injective T.a0), T.hA_card]

/-- The second block has cardinality `s`. -/
lemma B1_card : T.B1.card = T.s := by
  classical
  rw [B1, Finset.card_image_of_injective _
    (scaleShift_injective T.b0 T.K T.K_pos), T.hC_card]

/-- Lower interval bound for `A_1`. -/
lemma A1_low : ∀ x ∈ T.A1, 152 * T.m ≤ 100 * x := by
  intro x hx
  rw [A1, Finset.mem_image] at hx
  rcases hx with ⟨a, ha, rfl⟩
  have hbound := T.hA_bound a ha
  have hDM := T.D_lt_M
  unfold m a0
  nlinarith

/-- Upper interval bound for `A_1`. -/
lemma A1_high : ∀ x ∈ T.A1, 100 * x < 153 * T.m := by
  intro x hx
  rw [A1, Finset.mem_image] at hx
  rcases hx with ⟨a, ha, rfl⟩
  have hbound := T.hA_bound a ha
  have hDM := T.D_lt_M
  unfold m a0
  nlinarith

/-- Lower interval bound for `B_1`. -/
lemma B1_low : ∀ x ∈ T.B1, 249 * T.m ≤ 100 * x := by
  intro x hx
  rw [B1, Finset.mem_image] at hx
  rcases hx with ⟨c, hc, rfl⟩
  have hbound := T.scaled_le_E hc
  have hEM := T.E_lt_M
  unfold m b0
  nlinarith

/-- Upper interval bound for `B_1`. -/
lemma B1_high : ∀ x ∈ T.B1, 100 * x < 250 * T.m := by
  intro x hx
  rw [B1, Finset.mem_image] at hx
  rcases hx with ⟨c, hc, rfl⟩
  have hbound := T.scaled_le_E hc
  have hEM := T.E_lt_M
  unfold m b0
  nlinarith

/-- The translated first block is `B_3`. -/
lemma A1_B3 : IsB3 T.A1 := isB3_shift T.a0 T.hA3

/-- The translated first block is `B_2`, derived from `B_3` and `0 ∈ A`. -/
lemma A1_B2 : IsB2 T.A1 :=
  isB2_shift T.a0 (IsB2_of_IsB3 T.hA_zero T.hA3)

/-- The translated/scaled second block is `B_2`. -/
lemma B1_B2 : IsB2 T.B1 := isB2_scaleShift T.b0 T.K T.K_pos T.hC2

/-- The two translated blocks have injective cross sums. -/
lemma A1_B1_cross : Function.Injective
    (fun p : {x // x ∈ T.A1} × {y // y ∈ T.B1} => p.1.1 + p.2.1) :=
  cross_shiftScale_injective T.a0 T.b0 T.K T.K_pos (fun a ha => T.A_lt_K ha)

/-- The generic separated block data constructed from the paper's input. -/
noncomputable def toBlockData : BlockData where
  m := T.m
  hm := by have := T.M_pos; unfold m; nlinarith
  A := T.A1
  B := T.B1
  r := T.r
  s := T.s
  hA_card := T.A1_card
  hB_card := T.B1_card
  hA_low := T.A1_low
  hA_high := T.A1_high
  hB_low := T.B1_low
  hB_high := T.B1_high
  hA2 := T.A1_B2
  hA3 := T.A1_B3
  hB2 := T.B1_B2
  hAB := T.A1_B1_cross

/-- The numerical semigroup of the two-block construction. -/
noncomputable abbrev semigroup : NS := T.toBlockData.NS

/-- **`thm:twoblock`**, structure and all four Apéry-layer statements. -/
theorem thm_twoblock (T : TwoBlockInput) :
    T.semigroup.mult = T.m ∧ T.semigroup.conductor = 4 * T.m ∧
    T.semigroup.q = 4 ∧ T.semigroup.rho = 0 ∧
    T.semigroup.Pleft = insert T.m (T.A1 ∪ T.B1) ∧
    T.semigroup.Pleft.card = T.r + T.s + 1 ∧
    T.semigroup.Xlevel 1 = T.A1 ∧ T.semigroup.Xlevel 2 = T.B1 ∧
    T.semigroup.Xlevel 3 = sumSetN T.A1 2 ∧
    T.semigroup.XqMinusP =
      (sumSetN T.A1 3 ∪ sumPairSet T.A1 T.B1) ∪ sumSetN T.B1 2 := by
  exact ⟨T.toBlockData.mult_eq, T.toBlockData.conductor_eq,
    T.toBlockData.q_eq, T.toBlockData.rho_eq, T.toBlockData.Pleft_eq,
    T.toBlockData.Pleft_card_eq, T.toBlockData.Xlevel_one_eq,
    T.toBlockData.Xlevel_two_eq, T.toBlockData.Xlevel_three_eq,
    T.toBlockData.XqMinusP_eq⟩

end TwoBlockInput
end Paper9
end NumericalSemigroup
