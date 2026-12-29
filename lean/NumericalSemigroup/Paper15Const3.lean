import NumericalSemigroup.Paper15Additive
/-!
# Paper 15: sharp constant three

The ratio identities, limit, and arithmetic sharpness are unconditional.
Semantic realization predicates for the two interval families are stated
explicitly; they are never declared as axioms.
-/

open scoped BigOperators Topology
open Finset Filter

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The ratio in Proposition `prop:additive`, with integer subtraction
interpreted in `ℝ` rather than truncated natural subtraction. -/
def additiveRatioR (A a2 a3 : ℕ) : ℝ :=
  (((Nat.choose (A + 1) 2 : ℕ) : ℝ) - a2) * A /
    (((Nat.choose (A + 2) 3 : ℕ) : ℝ) - a3 +
      ((Nat.choose (A + 1) 2 : ℕ) : ℝ))

/-- Closed form of the constant-three ratio. -/
def const3Ratio (A : ℕ) : ℝ :=
  3 * A * (A - 1) / (A ^ 2 + 6 * A - 1)

lemma cast_N2_real (A : ℕ) :
    ((Nat.choose (A + 1) 2 : ℕ) : ℝ) = A * (A + 1) / 2 := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (cast_N2 A)
  simpa only [Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using h

lemma cast_N3_real (A : ℕ) :
    ((Nat.choose (A + 2) 3 : ℕ) : ℝ) = A * (A + 1) * (A + 2) / 6 := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (cast_N3 A)
  simpa only [Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using h

lemma const3_den_pos (A : ℕ) (hA : 1 ≤ A) :
    0 < (A : ℝ) ^ 2 + 6 * A - 1 := by
  have hAR : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  nlinarith [sq_nonneg ((A : ℝ) - 1)]

lemma const3_num (A : ℕ) :
    ((((Nat.choose (A + 1) 2 : ℕ) : ℝ) - A) * A) =
      (A : ℝ) ^ 2 * (A - 1) / 2 := by
  rw [cast_N2_real]
  ring

lemma const3_den (A : ℕ) :
    (((Nat.choose (A + 2) 3 : ℕ) : ℝ) - A +
      ((Nat.choose (A + 1) 2 : ℕ) : ℝ)) =
      (A : ℝ) * (A ^ 2 + 6 * A - 1) / 6 := by
  rw [cast_N2_real, cast_N3_real]
  ring

lemma const3Ratio_eq_additive (A : ℕ) (hA : 1 ≤ A) :
    additiveRatioR A A A = const3Ratio A := by
  rw [additiveRatioR, const3_num, const3_den, const3Ratio]
  have hA0 : (A : ℝ) ≠ 0 := by
    have : 1 ≤ (A : ℝ) := by exact_mod_cast hA
    positivity
  have hD : (A : ℝ) ^ 2 + 6 * A - 1 ≠ 0 := ne_of_gt (const3_den_pos A hA)
  field_simp [hA0, hD]
  ring

lemma const3Ratio_alt (A : ℕ) (hA : 1 ≤ A) :
    const3Ratio A = 3 - 3 * (7 * A - 1) / (A ^ 2 + 6 * A - 1) := by
  unfold const3Ratio
  have hD : (A : ℝ) ^ 2 + 6 * A - 1 ≠ 0 := ne_of_gt (const3_den_pos A hA)
  rw [eq_sub_iff_add_eq, ← add_div]
  exact (div_eq_iff hD).2 (by ring)

lemma const3Ratio_lt_three (A : ℕ) (hA : 1 ≤ A) : const3Ratio A < 3 := by
  rw [const3Ratio_alt A hA]
  have hD := const3_den_pos A hA
  have hAR : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hpos : 0 < 3 * (7 * (A : ℝ) - 1) / (A ^ 2 + 6 * A - 1) := by
    apply div_pos <;> nlinarith
  linarith

lemma const3_error_bound (A : ℕ) (hA : 1 ≤ A) :
    0 ≤ 3 - const3Ratio A ∧ 3 - const3Ratio A < 21 / A := by
  have hAR : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hApos : 0 < (A : ℝ) := by linarith
  have hD := const3_den_pos A hA
  constructor
  · linarith [const3Ratio_lt_three A hA]
  rw [const3Ratio_alt A hA]
  have hcalc : 3 - (3 - 3 * (7 * (A : ℝ) - 1) / (A ^ 2 + 6 * A - 1)) =
      3 * (7 * A - 1) / (A ^ 2 + 6 * A - 1) := by ring
  rw [hcalc, div_lt_div_iff₀ hD hApos]
  nlinarith

/-- The ratio tends to three as `A → ∞`. -/
lemma const3Ratio_tendsto :
    Tendsto const3Ratio atTop (nhds 3) := by
  have hzero : Tendsto (fun A : ℕ => 3 - const3Ratio A) atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 1] with A hA
      exact (const3_error_bound A hA).1
    · filter_upwards [eventually_ge_atTop 1] with A hA
      exact le_of_lt (const3_error_bound A hA).2
    · exact tendsto_const_div_atTop_nhds_zero_nat 21
  have hthree : Tendsto (fun A : ℕ => (3 : ℝ) - (3 - const3Ratio A))
      atTop (nhds (3 - 0)) :=
    (tendsto_const_nhds (x := (3 : ℝ))).sub hzero
  simpa only [sub_sub_cancel, sub_zero] using hthree

/-- Theorem `thm:const3ratio`: the closed ratio, its alternative form, its
strict upper bound, and its limit. -/
theorem thm_const3ratio :
    (∀ A : ℕ, 1 ≤ A → additiveRatioR A A A = const3Ratio A) ∧
    (∀ A : ℕ, 1 ≤ A →
      const3Ratio A = 3 - 3 * (7 * A - 1) / (A ^ 2 + 6 * A - 1)) ∧
    (∀ A : ℕ, 1 ≤ A → const3Ratio A < 3) ∧
    Tendsto const3Ratio atTop (nhds 3) := by
  exact ⟨const3Ratio_eq_additive, const3Ratio_alt, const3Ratio_lt_three,
    const3Ratio_tendsto⟩

/-- Arithmetic form of `cor:const3optimal`: every constant below three is
exceeded by a member of the family, while every family ratio is below three. -/
theorem const3_optimal_arithmetic {C : ℝ} (hC : C < 3) :
    ∃ A : ℕ, 1 ≤ A ∧ C < const3Ratio A ∧ const3Ratio A < 3 := by
  have heps : 0 < 3 - C := by linarith
  obtain ⟨A, hA⟩ := exists_nat_gt (21 / (3 - C) : ℝ)
  have hApos : 0 < (A : ℝ) := by
    have hpos : 0 < 21 / (3 - C) := div_pos (by norm_num) heps
    exact lt_trans hpos hA
  have hA1 : 1 ≤ A := by exact_mod_cast hApos
  have hlarge : 21 / (A : ℝ) < 3 - C := by
    rw [div_lt_iff₀ hApos]
    have hmul := (div_lt_iff₀ heps).mp hA
    nlinarith
  have herr := (const3_error_bound A hA1).2
  exact ⟨A, hA1, by linarith, const3Ratio_lt_three A hA1⟩

/-- `|L|` for both extremal families, written with `C(q,2)` so all formulas
are exact in naturals. -/
def const3L (q A : ℕ) : ℕ := q + A * Nat.choose q 2

lemma cast_const3L (q A : ℕ) :
    (const3L q A : ℚ) = q + A * ((q : ℚ) * (q - 1) / 2) := by
  unfold const3L
  push_cast
  rw [ConcentratedAudit.cast_choose_two]

/-- `τ = (q-1)A+2` for the weak family. -/
def const3Tau (q A : ℕ) : ℕ := (q - 1) * A + 2

/-- The numerator inside the floor in `E(A,q)`, over `ℚ`. -/
def weakX (q A : ℕ) : ℚ :=
  (A + 1) * (const3L q A : ℚ) - q * (const3Tau q A : ℚ)

/-- The exact threshold `E(A,q)` of Theorem `thm:const3weak`. -/
def weakThreshold (q A : ℕ) : ℤ := ⌊weakX q A / ((q : ℚ) - 1)⌋ + 1

/-- The semantic realization input for the weak family.  It records precisely
the interval-semigroup calculations in the paper, not the sign conclusions. -/
def Const3WeakRealization : Prop :=
  ∀ (q A rho : ℕ), 4 ≤ q → 1 ≤ A →
    max 0 (weakThreshold q A) ≤ (rho : ℤ) →
    ∃ S : NS,
      S.q = q ∧ S.mult = const3Tau q A + rho ∧
      S.conductor = q * S.mult - rho ∧ S.rho = rho ∧
      IsLevelOneConcentrated S ∧ nLeft S = A + 1 ∧
      Lcard S = const3L q A ∧ S.p S.q = rho ∧
      S.embeddingDim = A + 1 + rho ∧
      S.alpha 1 = A ∧ S.alpha 2 = A ∧ S.alpha 3 = A ∧ S.alpha S.q = 1

lemma weakX_nonneg (q A : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A) : 0 ≤ weakX q A := by
  have hqQ : (4 : ℚ) ≤ q := by exact_mod_cast hq
  have hAQ : (1 : ℚ) ≤ A := by exact_mod_cast hA
  have hL := cast_const3L q A
  have hq1 : 1 ≤ q := by omega
  have htau : (const3Tau q A : ℚ) = ((q : ℚ) - 1) * A + 2 := by
    unfold const3Tau
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq1]
    norm_num
  have hX : weakX q A =
      (q : ℚ) * (A - 1) * (A * q - A + 2) / 2 := by
    unfold weakX
    push_cast
    rw [hL, htau]
    ring
  rw [hX]
  have hA0 : 0 ≤ (A : ℚ) := by positivity
  have hprod : 0 ≤ (A : ℚ) * ((q : ℚ) - 1) :=
    mul_nonneg hA0 (by linarith)
  have hlast : 0 ≤ (A : ℚ) * q - A + 2 := by nlinarith
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hlast) (by norm_num)

/-- Theorem `thm:const3weak`, conditional on the explicit realization input.
The floor threshold and both signs are proved here. -/
theorem thm_const3weak (hreal : Const3WeakRealization)
    (q A rho : ℕ) (hq : 4 ≤ q) (hA : 1 ≤ A)
    (hrho : max 0 (weakThreshold q A) ≤ (rho : ℤ)) :
    ∃ S : NS,
      S.q = q ∧ S.mult = const3Tau q A + rho ∧
      S.conductor = q * S.mult - rho ∧ S.rho = rho ∧
      IsLevelOneConcentrated S ∧ nLeft S = A + 1 ∧
      Lcard S = const3L q A ∧ S.p S.q = rho ∧
      S.embeddingDim = A + 1 + rho ∧
      S.alpha 1 = A ∧ S.alpha 2 = A ∧ S.alpha 3 = A ∧ S.alpha S.q = 1 ∧
      Wfake S < 0 ∧ 0 < S.W := by
  obtain ⟨S, hqS, hmS, hcS, hrS, hcone, hnS, hLS, hpqS, heS,
    ha1, ha2, ha3, haq⟩ := hreal q A rho hq hA hrho
  refine ⟨S, hqS, hmS, hcS, hrS, hcone, hnS, hLS, hpqS, heS,
    ha1, ha2, ha3, haq, ?_, ?_⟩
  · have hqQ : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (4 : ℚ) ≤ q := by exact_mod_cast hq
      linarith
    have hthreshold : weakX q A / ((q : ℚ) - 1) < (rho : ℚ) := by
      have h1 := Int.lt_floor_add_one (weakX q A / ((q : ℚ) - 1))
      have h2 : ((weakThreshold q A : ℤ) : ℚ) ≤ (rho : ℚ) := by
        exact_mod_cast le_trans (le_max_right 0 (weakThreshold q A)) hrho
      unfold weakThreshold at h2
      push_cast at h2
      exact lt_of_lt_of_le h1 h2
    have hnum : weakX q A < (rho : ℚ) * ((q : ℚ) - 1) := by
      exact (div_lt_iff₀ hqQ).mp hthreshold
    have hcNat : rho ≤ q * S.mult := by
      have hm : S.mult = const3Tau q A + rho := hmS
      have htau : rho ≤ S.mult := by omega
      have hq1 : 1 ≤ q := by omega
      nlinarith [Nat.mul_le_mul_left q htau]
    have hcQ : (S.conductor : ℚ) = q * (const3Tau q A : ℚ) +
        ((q : ℚ) - 1) * rho := by
      rw [hcS, Nat.cast_sub hcNat, hmS]
      have hq1 : 1 ≤ q := by omega
      unfold const3Tau
      push_cast
      rw [Nat.cast_sub hq1]
      push_cast
      ring
    have hwQ : (Wfake S : ℚ) = weakX q A - ((q : ℚ) - 1) * rho := by
      change (((nLeft S : ℤ) * (Lcard S : ℤ) - (S.conductor : ℤ) : ℤ) : ℚ) = _
      push_cast
      rw [hnS, hLS, hcQ]
      unfold weakX
      push_cast
      ring
    have hneg : (Wfake S : ℚ) < 0 := by rw [hwQ]; linarith
    exact_mod_cast hneg
  · have hrho1 : 1 ≤ rho := by
      have hX := weakX_nonneg q A hq hA
      have hfloor : 0 ≤ ⌊weakX q A / ((q : ℚ) - 1)⌋ := by
        apply Int.floor_nonneg.mpr
        apply div_nonneg hX
        have : (4 : ℚ) ≤ q := by exact_mod_cast hq
        linarith
      have hE : 1 ≤ weakThreshold q A := by
        unfold weakThreshold
        omega
      have := le_trans (le_max_left 0 (weakThreshold q A)) hrho
      omega
    have hcNat : rho ≤ q * S.mult := by
      have htau : rho ≤ S.mult := by omega
      have hq1 : 1 ≤ q := by omega
      nlinarith [Nat.mul_le_mul_left q htau]
    have hcQ : (S.conductor : ℚ) = q * (const3Tau q A : ℚ) +
        ((q : ℚ) - 1) * rho := by
      rw [hcS, Nat.cast_sub hcNat, hmS]
      have hq1 : 1 ≤ q := by omega
      unfold const3Tau
      push_cast
      rw [Nat.cast_sub hq1]
      push_cast
      ring
    have hwQ : (S.W : ℚ) = weakX q A +
        (rho : ℚ) * ((const3L q A : ℚ) - ((q : ℚ) - 1)) := by
      change (((S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) : ℤ) : ℚ) = _
      push_cast
      rw [heS, show S.L.card = const3L q A from hLS, hcQ]
      unfold weakX
      push_cast
      ring
    have hLgt : 0 < (const3L q A : ℚ) - ((q : ℚ) - 1) := by
      have hL := cast_const3L q A
      have hqQ : (4 : ℚ) ≤ q := by exact_mod_cast hq
      have hAQ : (1 : ℚ) ≤ A := by exact_mod_cast hA
      have hpos : 0 < (A : ℚ) * ((q : ℚ) * ((q : ℚ) - 1) / 2) := by
        apply mul_pos (by linarith)
        exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      linarith
    have hrhoQ : (1 : ℚ) ≤ rho := by exact_mod_cast hrho1
    have hpos : 0 < (S.W : ℚ) := by
      rw [hwQ]
      have hprod : 0 < (rho : ℚ) * ((const3L q A : ℚ) - ((q : ℚ) - 1)) :=
        mul_pos (by linarith) hLgt
      have hX := weakX_nonneg q A hq hA
      linarith
    exact_mod_cast hpos


/-- Ratio using exactly the natural-subtraction expression in
`prop:additive`. -/
def additiveRatioNS (S : NS) : ℝ :=
  (((Nat.choose (S.alpha 1 + 1) 2 - S.alpha 2 : ℕ) : ℝ) * S.alpha 1) /
    ((Nat.choose (S.alpha 1 + 2) 3 - S.alpha 3 +
      Nat.choose (S.alpha 1 + 1) 2 : ℕ) : ℝ)

lemma choose_two_ge (A : ℕ) : A ≤ Nat.choose (A + 1) 2 := by
  induction A with
  | zero => simp
  | succ A ih =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.choose_one_right]
      omega

lemma choose_three_ge (A : ℕ) : A ≤ Nat.choose (A + 2) 3 := by
  have hrec : Nat.choose (A + 2) 3 =
      Nat.choose (A + 1) 2 + Nat.choose (A + 1) 3 :=
    Nat.choose_succ_succ (A + 1) 2
  rw [hrec]
  have h := choose_two_ge A
  omega

lemma const3_additiveRatioNS (A : ℕ) (hA : 1 ≤ A) :
    (((Nat.choose (A + 1) 2 - A : ℕ) : ℝ) * A) /
        ((Nat.choose (A + 2) 3 - A + Nat.choose (A + 1) 2 : ℕ) : ℝ) =
      const3Ratio A := by
  simp only [Nat.cast_add, Nat.cast_sub (choose_two_ge A),
    Nat.cast_sub (choose_three_ge A)]
  push_cast
  rw [← const3Ratio_eq_additive A hA]
  rfl

lemma additiveRatioNS_le_three (hcollision : AdditiveCollisionTripleBound)
    (hinterp : LevelOneAdditiveInterpretation) (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) : additiveRatioNS S ≤ 3 := by
  have h := prop_additive hcollision hinterp S hq hcone
  have hApos : 1 ≤ S.alpha 1 := by
    rcases hcone with ⟨Δ, hΔcard, hΔlt, hPleft⟩
    have hc : IsLevelOneConcentrated S := ⟨Δ, hΔcard, hΔlt, hPleft⟩
    rw [levelOne_alpha_one_eq_card S Δ hq hc hΔcard hΔlt hPleft]
    exact hΔcard
  have hN2 : 0 < Nat.choose (S.alpha 1 + 1) 2 := Nat.choose_pos (by omega)
  have hden : 0 < Nat.choose (S.alpha 1 + 2) 3 - S.alpha 3 +
      Nat.choose (S.alpha 1 + 1) 2 := by omega
  have hdenR : 0 < ((Nat.choose (S.alpha 1 + 2) 3 - S.alpha 3 +
      Nat.choose (S.alpha 1 + 1) 2 : ℕ) : ℝ) := by exact_mod_cast hden
  unfold additiveRatioNS
  rw [div_le_iff₀ hdenR]
  exact_mod_cast h

/-- Exact data of the interval family `S_{q,a}` in Theorem
`thm:const3family`. -/
structure Const3FamilyData (S : NS) (q a : ℕ) : Prop where
  mult : S.mult = q * a + 1
  conductor : S.conductor = q * S.mult
  depth : S.q = q
  rho : S.rho = 0
  levelOne : IsLevelOneConcentrated S
  primitives : S.primitives = Finset.Icc S.mult (S.mult + a)
  alpha_zero : S.alpha 0 = 1
  alpha : ∀ j, 1 ≤ j → j ≤ q → S.alpha j = a
  p_one : S.p 1 = a + 1
  p_zero : ∀ j, 2 ≤ j → j ≤ q → S.p j = 0
  nLeft : nLeft S = a + 1
  emb : S.embeddingDim = a + 1
  Lcard : Lcard S = const3L q a

/-- The semantic realization input for `S_{q,a}`. -/
def Const3FamilyRealization : Prop :=
  ∀ q a : ℕ, 4 ≤ q → 1 ≤ a → ∃ S : NS, Const3FamilyData S q a

/-- Theorem `thm:const3family`, with the interval-semigroup realization
isolated explicitly and all Wilf/ratio arithmetic proved. -/
theorem thm_const3family (hreal : Const3FamilyRealization)
    (q a : ℕ) (hq : 4 ≤ q) (ha : 1 ≤ a) :
    ∃ S : NS, Const3FamilyData S q a ∧
      (S.W : ℚ) = a * (a - 1) * (Nat.choose q 2 : ℚ) ∧ 0 ≤ S.W ∧
      (((Nat.choose (a + 1) 2 - S.alpha 2 : ℕ) : ℝ) * a) /
        ((Nat.choose (a + 2) 3 - S.alpha 3 + Nat.choose (a + 1) 2 : ℕ) : ℝ) =
          const3Ratio a := by
  obtain ⟨S, hS⟩ := hreal q a hq ha
  have h2 : S.alpha 2 = a := hS.alpha 2 (by omega) (by omega)
  have h3 : S.alpha 3 = a := hS.alpha 3 (by omega) (by omega)
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · change (((S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) : ℤ) : ℚ) = _
    push_cast
    rw [hS.emb, show S.L.card = const3L q a from hS.Lcard,
      hS.conductor, hS.mult, cast_const3L]
    have hc : ((Nat.choose q 2 : ℕ) : ℚ) = (q : ℚ) * (q - 1) / 2 :=
      ConcentratedAudit.cast_choose_two q
    push_cast
    rw [hc]
    ring
  · have hnonneg : (0 : ℚ) ≤ a * (a - 1) * (Nat.choose q 2 : ℚ) := by
      have haQ : (1 : ℚ) ≤ a := by exact_mod_cast ha
      positivity
    have hwQ : (S.W : ℚ) = a * (a - 1) * (Nat.choose q 2 : ℚ) := by
      change (((S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) : ℤ) : ℚ) = _
      push_cast
      rw [hS.emb, show S.L.card = const3L q a from hS.Lcard,
        hS.conductor, hS.mult, cast_const3L]
      have hc : ((Nat.choose q 2 : ℕ) : ℚ) = (q : ℚ) * (q - 1) / 2 :=
        ConcentratedAudit.cast_choose_two q
      push_cast
      rw [hc]
      ring
    have hw : (0 : ℚ) ≤ (S.W : ℚ) := by rw [hwQ]; exact hnonneg
    exact_mod_cast hw
  · rw [h2, h3]
    exact const3_additiveRatioNS a ha

/-- Corollary `cor:const3optimal`: no constant below three works on the
actual realized family. -/
theorem cor_const3optimal (hreal : Const3FamilyRealization)
    {C : ℝ} (hC : C < 3) :
    ∃ (q a : ℕ) (S : NS), 4 ≤ q ∧ 1 ≤ a ∧ Const3FamilyData S q a ∧
      C < (((Nat.choose (a + 1) 2 - S.alpha 2 : ℕ) : ℝ) * a) /
        ((Nat.choose (a + 2) 3 - S.alpha 3 + Nat.choose (a + 1) 2 : ℕ) : ℝ) ∧
      (((Nat.choose (a + 1) 2 - S.alpha 2 : ℕ) : ℝ) * a) /
        ((Nat.choose (a + 2) 3 - S.alpha 3 + Nat.choose (a + 1) 2 : ℕ) : ℝ) < 3 := by
  obtain ⟨a, ha, hCa, ha3⟩ := const3_optimal_arithmetic hC
  obtain ⟨S, hS⟩ := hreal 4 a (by norm_num) ha
  have h2 : S.alpha 2 = a := hS.alpha 2 (by omega) (by omega)
  have h3 : S.alpha 3 = a := hS.alpha 3 (by omega) (by omega)
  refine ⟨4, a, S, by norm_num, ha, hS, ?_, ?_⟩
  · rw [h2, h3, const3_additiveRatioNS a ha]
    exact hCa
  · rw [h2, h3, const3_additiveRatioNS a ha]
    exact ha3

/-- Ratios of level-one concentrated semigroups of depth at least four with
`W_fake < 0`. -/
def weakRatioSet : Set ℝ :=
  {r | ∃ S : NS, 4 ≤ S.q ∧ IsLevelOneConcentrated S ∧ Wfake S < 0 ∧
    r = additiveRatioNS S}

/-- The corresponding class under actual `W < 0`. -/
def negativeRatioSet : Set ℝ :=
  {r | ∃ S : NS, 4 ≤ S.q ∧ IsLevelOneConcentrated S ∧ S.W < 0 ∧
    r = additiveRatioNS S}

lemma weakRatioSet_upper (hcollision : AdditiveCollisionTripleBound)
    (hinterp : LevelOneAdditiveInterpretation) :
    ∀ r ∈ weakRatioSet, r ≤ 3 := by
  rintro r ⟨S, hq, hcone, hw, rfl⟩
  exact additiveRatioNS_le_three hcollision hinterp S hq hcone

lemma negativeRatioSet_subset : negativeRatioSet ⊆ weakRatioSet := by
  rintro r ⟨S, hq, hcone, hw, rfl⟩
  have hp : (0 : ℤ) ≤ (S.p S.q : ℤ) * (S.L.card : ℤ) := by positivity
  have hid := (Wfake_id S).1
  exact ⟨S, hq, hcone, by linarith, rfl⟩

lemma weakRatioSet_realizes (hreal : Const3WeakRealization)
    (A : ℕ) (hA : 1 ≤ A) : const3Ratio A ∈ weakRatioSet := by
  let E := max 0 (weakThreshold 4 A)
  let rho : ℕ := E.toNat
  have hE0 : 0 ≤ E := le_max_left _ _
  have hrho : max 0 (weakThreshold 4 A) ≤ (rho : ℤ) := by
    change E ≤ (rho : ℤ)
    rw [show (rho : ℤ) = E from Int.toNat_of_nonneg hE0]
  obtain ⟨S, hqS, hmS, hcS, hrS, hcone, hnS, hLS, hpqS, heS,
    ha1, ha2, ha3, haq, hwfake, hw⟩ := thm_const3weak hreal 4 A rho
      (by norm_num) hA hrho
  have hqa : 4 ≤ S.q := by omega
  have hratio : const3Ratio A = additiveRatioNS S := by
    unfold additiveRatioNS
    rw [ha1, ha2, ha3]
    exact (const3_additiveRatioNS A hA).symm
  exact ⟨S, hqa, hcone, hwfake, hratio⟩

/-- Corollary `cor:const3weakoptimal`: the weak supremum is three and the
actual-`W < 0` supremum is at most three (the latter class may be empty). -/
theorem cor_const3weakoptimal (hcollision : AdditiveCollisionTripleBound)
    (hinterp : LevelOneAdditiveInterpretation) (hreal : Const3WeakRealization) :
    sSup weakRatioSet = 3 ∧ sSup negativeRatioSet ≤ 3 := by
  have hu := weakRatioSet_upper hcollision hinterp
  have hne : weakRatioSet.Nonempty := ⟨const3Ratio 1,
    weakRatioSet_realizes hreal 1 (by norm_num)⟩
  have heq : sSup weakRatioSet = 3 := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt hne hu
    intro w hw
    obtain ⟨A, hA, hwA, _⟩ := const3_optimal_arithmetic hw
    exact ⟨const3Ratio A, weakRatioSet_realizes hreal A hA, hwA⟩
  refine ⟨heq, ?_⟩
  by_cases hn : negativeRatioSet.Nonempty
  · exact csSup_le hn (fun r hr => hu r (negativeRatioSet_subset hr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

end

end Paper15
end NumericalSemigroup
