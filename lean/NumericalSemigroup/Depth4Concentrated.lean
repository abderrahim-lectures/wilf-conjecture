import NumericalSemigroup.Q4Bands
import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.MacaulayReal.BinomRepBase

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

/-!
# Paper 1: the depth-four bound for concentrated profiles

This file adds the missing Lean declarations of Paper 1,
`papers/wilf-depth4-concentrated.tex` (version 2):

* Theorem B (`thm:B`);
* the corollary after Theorem B for `ov_3 = 0`;
* Corollary `cor:allk`;
* Corollary `cor:overlap`;
* Proposition `prop:enum`, including the extremal `k = 13` tuple.

The definitions `u, v, w, z, ov3, ov4, R, alpha, W0, rho, q, Pleft` and
`firstLevelPrims` are reused from `Section5.lean`; none is redefined here.
-/

namespace NumericalSemigroup
namespace Depth4Concentrated

open Section5
open scoped BigOperators

/-! ## Basic set-cardinality lemmas -/

lemma ov3_le_v (S : NS) : ov3 S ≤ v S := by
  have hsub : S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 ∩
      sumExact (S.Xlevel 1) 3 ⊆ S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3 := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  exact Finset.card_le_card hsub

lemma ov4_le_z (S : NS) : ov4 S ≤ z S := by
  have hsub : X4D S ∩ sumExact (S.Xlevel 1) 3 ∩
      sumExact (S.Xlevel 1) 4 ⊆ X4D S ∩ sumExact (S.Xlevel 1) 4 := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  exact Finset.card_le_card hsub

lemma Pleft_card_pos (S : NS) (hconc : S.Pleft = firstLevelPrims S) :
    1 ≤ S.Pleft.card := by
  have hmem : S.mult ∈ S.Pleft := by
    rw [hconc]
    unfold firstLevelPrims
    simp
  exact Finset.card_pos.mpr ⟨S.mult, hmem⟩

lemma u_add_v_eq_alpha_three_add_ov3 (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    u S + v S = S.alpha 3 + ov3 S := by
  have h := alpha_three_eq hq hconc
  have hle := ov3_le_u S
  omega

/-! ## Theorem B (`thm:B`) and its corollaries -/

/-- **Theorem B (`thm:B`)**, chain form for `k = |Pleft| ≥ 4`:
`4 α₄ ≤ 4(w+z) ≤ R + (2k−4)α₂ + (k−4)(u+v)
 = R + (2k−4)α₂ + (k−4)α₃ + (k−4)ov₃`. -/
theorem theorem_B_concentrated (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ 4 * ((w S : ℤ) + (z S : ℤ)) ∧
    4 * ((w S : ℤ) + (z S : ℤ)) ≤
      (R S.Pleft.card : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * ((u S : ℤ) + (v S : ℤ)) ∧
    ((R S.Pleft.card : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * ((u S : ℤ) + (v S : ℤ)) =
      (R S.Pleft.card : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (ov3 S : ℤ)) := by
  have hM := Q4Bands.macaulayBoundsFor_concentrated S hq hconc hk
  refine ⟨?_, ?_, ?_⟩
  · have hle : w S + z S - ov4 S ≤ w S + z S :=
      Nat.sub_le (w S + z S) (ov4 S)
    have h4 : 4 * (w S + z S - ov4 S) ≤ 4 * (w S + z S) :=
      Nat.mul_le_mul_left 4 hle
    have h4z : ((4 * (w S + z S - ov4 S) : ℕ) : ℤ) ≤
        ((4 * (w S + z S) : ℕ) : ℤ) := by exact_mod_cast h4
    push_cast at h4z ⊢
    have hα : (S.alpha 4 : ℤ) = ((w S + z S - ov4 S : ℕ) : ℤ) := by
      rw [alpha_four_eq hq hconc]
    rw [hα]
    norm_num at h4z ⊢
    exact h4z
  · have h1 := hM.lemma_one
    have h2 := hM.lemma_two
    have h1z : 4 * (z S : ℤ) ≤
        (S.Pleft.card : ℤ) * ((S.alpha 2 : ℤ) + (v S : ℤ)) := by
      exact_mod_cast h1
    have hkz : (4 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hk
    have h2z : 4 * ((v S : ℤ) + (w S : ℤ)) ≤
        (R S.Pleft.card : ℤ) +
          ((S.Pleft.card : ℤ) - 4) * ((S.alpha 2 : ℤ) + (u S : ℤ)) := by
      have h := h2
      have hz : (4 : ℤ) * ((v S + w S : ℕ) : ℤ) ≤
          (R S.Pleft.card : ℤ) +
            ((S.Pleft.card - 4 : ℕ) : ℤ) *
              ((S.alpha 2 + u S : ℕ) : ℤ) := by
        exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_add,
        Nat.cast_sub (by omega : 4 ≤ S.Pleft.card)] at hz
      norm_num at hz
      exact hz
    nlinarith [h1z, h2z, hkz]
  · have huv := u_add_v_eq_alpha_three_add_ov3 S hq hconc
    have huvZ : (u S : ℤ) + (v S : ℤ) =
        (S.alpha 3 : ℤ) + (ov3 S : ℤ) := by exact_mod_cast huv
    rw [huvZ]
    ring

/-- **Theorem B (`thm:B`)**, single-inequality form:
`4 α₄ ≤ R + (2k−4)α₂ + (k−4)α₃ + (k−4)ov₃`. -/
theorem theorem_B_concentrated_ineq (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤
      (R S.Pleft.card : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (ov3 S : ℤ) := by
  rcases theorem_B_concentrated S hq hconc hk with ⟨h1, h2, h3⟩
  calc
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ 4 * ((w S : ℤ) + (z S : ℤ)) := h1
    _ ≤ (R S.Pleft.card : ℤ) +
          (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
          ((S.Pleft.card : ℤ) - 4) * ((u S : ℤ) + (v S : ℤ)) := h2
    _ = (R S.Pleft.card : ℤ) +
          (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
          ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) +
          ((S.Pleft.card : ℤ) - 4) * (ov3 S : ℤ) := h3

/-- Equation `(T)` for a concentrated depth-four profile. -/
def TargetT (S : NS) : Prop :=
  (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (R S.Pleft.card : ℤ) +
    (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
    ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ)

/-- Equation `(T)` is equivalent to `W₀ − ρ ≥ −C(k,3)` (paper equation `eq:W0`). -/
theorem targetT_iff_W0_sub_rho (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    TargetT S ↔
      -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  have hW := GeneralQ4Reductions.concentrated_W0_sub_rho_NS S hq hconc
  have hk1 := Pleft_card_pos S hconc
  have hR := GeneralQ4Reductions.cast_R_NS S.Pleft.card hk1
  unfold TargetT
  constructor <;> intro h <;> linarith [hW, hR, h]

/-- **Corollary after Theorem B (`ov₃ = 0`)** in integer form:
for `k ≥ 4` and `ov₃ = 0`, `(T)` holds and hence
`W₀(S) − ρ(S) ≥ −C(k,3)`. -/
theorem corollary_ov3_zero (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card)
    (hov : ov3 S = 0) :
    TargetT S ∧ -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  have hnat := theorem_B_concentrated_ineq S hq hconc hk
  have hT : TargetT S := by
    unfold TargetT
    rw [show (ov3 S : ℤ) = 0 by rw [hov]; rfl, mul_zero, add_zero] at hnat
    exact hnat
  exact ⟨hT, (targetT_iff_W0_sub_rho S hq hconc).mp hT⟩

/-- **Corollary `cor:allk`**, `k ≤ 3` part: uses the existing library proof
`GeneralQ4Reductions.concentrated_small_k` upgraded to the `W₀ − ρ` form. -/
theorem corollary_allk_small_k (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S)
    (hk1 : 1 ≤ S.Pleft.card) (hk3 : S.Pleft.card ≤ 3) :
    -(((S.Pleft.card).choose 3 : ℕ) : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  classical
  set k : ℕ := S.Pleft.card
  have hbands := Q4Bands.q4_bands S hq hconc
  rcases hbands with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
  have hb1' : 2 * (S.alpha 2 + u S) ≤ k * (k - 1) := by simpa [k] using hb1
  have hb2' : 3 * (v S + w S) ≤ (k + 1) * (S.alpha 2 + u S) := by simpa [k] using hb2
  have hb3' : 3 * v S ≤ (k + 1) * S.alpha 2 := by simpa [k] using hb3
  have hb4' : 4 * z S ≤ (k + 2) * v S := by simpa [k] using hb4
  have hac : S.alpha 2 + u S ≤ Nat.choose k 2 :=
    GeneralQ4Reductions.smallk_constraint_one k (S.alpha 2 + u S) hk1 hk3 hb1'
  have ha : S.alpha 2 ≤ Nat.choose k 2 := by omega
  have hb : v S ≤ GeneralQ4.raise2small (S.alpha 2) :=
    GeneralQ4Reductions.smallk_raise2_bound k (S.alpha 2) (v S) hk1 hk3 ha hb3'
  have hbd : v S + w S ≤ GeneralQ4.raise2small (S.alpha 2 + u S) :=
    GeneralQ4Reductions.smallk_raise2_bound k (S.alpha 2 + u S) (v S + w S) hk1 hk3 hac hb2'
  have he : z S ≤ GeneralQ4.raise3small (v S) :=
    GeneralQ4Reductions.smallk_raise3_bound k (S.alpha 2) (v S) (z S) hk1 hk3 ha hb hb4'
  have hbc := GeneralQ4.finitebc_k_le_three k (S.alpha 2) (v S) (u S) (w S) (z S)
    hk1 hk3 hac hb hbd he
  have ha3le : S.alpha 3 ≤ v S + u S := by
    rw [alpha_three_eq hq hconc]
    have := ov3_le_u S
    omega
  have ha4le : S.alpha 4 ≤ w S + z S := by
    rw [alpha_four_eq hq hconc]
    have := ov4_le_w S
    omega
  have ha3Z : (S.alpha 3 : ℤ) ≤ (v S : ℤ) + (u S : ℤ) := by
    exact_mod_cast ha3le
  have ha4Z : (S.alpha 4 : ℤ) ≤ (w S : ℤ) + (z S : ℤ) := by
    exact_mod_cast ha4le
  have hbc' : 4 * ((w S : ℤ) + (z S : ℤ)) ≤
      (GeneralQ4.bigR k : ℤ) + (2 * (k : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((k : ℤ) - 4) * ((v S : ℤ) + (u S : ℤ)) := by
    have h := hbc
    push_cast at h
    exact h
  have hcoef : (k : ℤ) - 4 < 0 := by
    have : (k : ℤ) ≤ 3 := by exact_mod_cast hk3
    linarith
  have hstep : ((k : ℤ) - 4) * ((v S : ℤ) + (u S : ℤ)) ≤
      ((k : ℤ) - 4) * (S.alpha 3 : ℤ) :=
    mul_le_mul_of_nonpos_left ha3Z (le_of_lt hcoef)
  have hbigR : (GeneralQ4.bigR k : ℤ) = (Section5.R k : ℤ) := rfl
  have hRineq : 4 * (S.alpha 4 : ℤ) ≤ (Section5.R k : ℤ) +
      (2 * (k : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((k : ℤ) - 4) * (S.alpha 3 : ℤ) := by
    nlinarith [hbc', ha4Z, hstep, hbigR]
  have hW := GeneralQ4Reductions.concentrated_W0_sub_rho_NS S hq hconc
  have hcastR := GeneralQ4Reductions.cast_R_NS k hk1
  have hW' : S.W0 - (S.rho : ℤ) =
      3 * (k : ℤ) * ((k : ℤ) - 1) +
        (2 * (k : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((k : ℤ) - 4) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) := by
    simpa [k] using hW
  have hchoose : ((k.choose 3 : ℕ) : ℤ) =
      (Section5.R k : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) := by
    rw [hcastR]; ring
  rw [hW', hchoose]
  linarith

/-- **Corollary `cor:allk`**: for every numerical semigroup of depth `4` with
concentrated profile `(k,0,0)`, `W₀(S) − ρ(S) ≥ −C(k,3)`. -/
theorem corollary_allk (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  by_cases hk4 : 4 ≤ S.Pleft.card
  · exact Q4Bands.theorem_C_W0_sub_rho_NSS S hq hconc hk4
  · have hk1 := Pleft_card_pos S hconc
    have hk3 : S.Pleft.card ≤ 3 := by omega
    exact corollary_allk_small_k S hq hconc hk1 hk3

/-! ## Corollary `cor:overlap` -/

/-- Paper's slack `S₁ = k(α₂+v) − 4z`, as an integer. -/
noncomputable def slackS1 (S : NS) : ℤ :=
  (S.Pleft.card : ℤ) * ((S.alpha 2 : ℤ) + (v S : ℤ)) - 4 * (z S : ℤ)

/-- Paper's slack `S₂ = R(k) + (k−4)(α₂+u) − 4(v+w)`, as an integer. -/
noncomputable def slackS2 (S : NS) : ℤ :=
  (R S.Pleft.card : ℤ) +
    ((S.Pleft.card : ℤ) - 4) * ((S.alpha 2 : ℤ) + (u S : ℤ)) -
    4 * ((v S : ℤ) + (w S : ℤ))

/-- **Corollary `cor:overlap`**: for `k ≥ 4`,
`(k−4) ov₃ ≤ S₁ + S₂ + 4 ov₄`. -/
theorem corollary_overlap (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card) :
    ((S.Pleft.card : ℤ) - 4) * (ov3 S : ℤ) ≤
      slackS1 S + slackS2 S + 4 * (ov4 S : ℤ) := by
  have hM := Q4Bands.macaulayBoundsFor_concentrated S hq hconc hk
  have h1 := hM.lemma_one
  have h2 := hM.lemma_two
  have h3 := hM.lemma_three
  have h1z : 4 * (z S : ℤ) ≤
      (S.Pleft.card : ℤ) * ((S.alpha 2 : ℤ) + (v S : ℤ)) := by
    exact_mod_cast h1
  have hkz : (4 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hk
  have h2z : 4 * ((v S : ℤ) + (w S : ℤ)) ≤
      (R S.Pleft.card : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * ((S.alpha 2 : ℤ) + (u S : ℤ)) := by
    have h := h2
    have hz : (4 : ℤ) * ((v S + w S : ℕ) : ℤ) ≤
        (R S.Pleft.card : ℤ) +
          ((S.Pleft.card - 4 : ℕ) : ℤ) *
            ((S.alpha 2 + u S : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (by omega : 4 ≤ S.Pleft.card)] at hz
    norm_num at hz
    exact hz
  have h3z : 4 * ((z S : ℤ) - (ov4 S : ℤ)) ≤
      (S.Pleft.card : ℤ) *
        ((S.alpha 2 : ℤ) + ((v S : ℤ) - (ov3 S : ℤ))) := by
    have h := h3
    have hz : (4 : ℤ) * ((z S - ov4 S : ℕ) : ℤ) ≤
        (S.Pleft.card : ℤ) *
          ((S.alpha 2 : ℤ) + ((v S - ov3 S : ℕ) : ℤ)) := by
      exact_mod_cast h
    have hov4z : ov4 S ≤ z S := ov4_le_z S
    have hov3v : ov3 S ≤ v S := ov3_le_v S
    rw [Nat.cast_sub hov4z, Nat.cast_sub hov3v] at hz
    simpa [Nat.cast_add] using hz
  have hov3_nonneg : (0 : ℤ) ≤ (ov3 S : ℤ) := by positivity
  unfold slackS1 slackS2
  nlinarith [h1z, h2z, h3z, hkz, hov3_nonneg]



/-! ## Macaulay raises `m^{<2>}` and `m^{<3>}`

The paper's Macaulay raise is the binomial-representation raise.  We give a
computable exact implementation `macRaise2`/`macRaise3` (structurally recursive
on the input, with a simple specification), prove it equals
`Macaulay.macaulayRaise` from `MacaulayReal/BinomRepBase`, and separately give
a binary-search implementation `raise2`/`raise3` for fast kernel evaluation.
-/

/-- `C(n,2)` in division form. -/
def bc2 (n : ℕ) : ℕ := n * (n - 1) / 2

/-- `C(n,3)` in division form. -/
def bc3 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) / 6

/-- `C(n,4)` in division form. -/
def bc4 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) / 24

lemma bc2_eq_choose (n : ℕ) : bc2 n = Nat.choose n 2 := by
  unfold bc2
  rw [Nat.choose_two_right]

lemma bc3_eq_choose (n : ℕ) : bc3 n = Nat.choose n 3 := by
  unfold bc3
  rw [Section5.six_mul_choose_three n]
  exact Nat.mul_div_right _ (by norm_num : 0 < 6)

lemma bc4_eq_choose (n : ℕ) : bc4 n = Nat.choose n 4 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hprod : n * (n - 1) * (n - 2) * (n - 3) =
      24 * Nat.choose n 4 := by
    simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using h
  unfold bc4
  rw [hprod]
  exact Nat.mul_div_right _ (by norm_num : 0 < 24)

lemma bc2_succ (n : ℕ) : bc2 (n + 1) = bc2 n + n := by
  rw [bc2_eq_choose, bc2_eq_choose]
  have h := Nat.choose_succ_succ n 1
  norm_num at h
  rw [h]
  omega

lemma bc3_succ (n : ℕ) : bc3 (n + 1) = bc3 n + bc2 n := by
  rw [bc3_eq_choose, bc3_eq_choose, bc2_eq_choose]
  have h := Nat.choose_succ_succ n 2
  norm_num at h
  rw [h]
  omega

lemma bc2_mono : Monotone bc2 := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      rw [bc2_succ]
      omega

/-- Largest `x` with `C(x,2) ≤ m`, by recursion on `m`. -/
def maxTri : ℕ → ℕ
  | 0 => 1
  | m + 1 => if bc2 (maxTri m + 1) ≤ m + 1 then maxTri m + 1 else maxTri m

lemma maxTri_spec (m : ℕ) :
    1 ≤ maxTri m ∧ bc2 (maxTri m) ≤ m ∧ m < bc2 (maxTri m + 1) := by
  induction m with
  | zero => norm_num [maxTri, bc2]
  | succ m ih =>
      rcases ih with ⟨hpos, hle, hlt⟩
      unfold maxTri
      by_cases h : bc2 (maxTri m + 1) ≤ m + 1
      · rw [if_pos h]
        refine ⟨by omega, h, ?_⟩
        have hs := bc2_succ (maxTri m + 1)
        rw [show maxTri m + 1 + 1 = maxTri m + 1 + 1 from rfl, hs]
        omega
      · rw [if_neg h]
        refine ⟨hpos, by omega, by omega⟩

/-- Largest `x` with `C(x,3) ≤ m`, by recursion on `m`. -/
def maxCu : ℕ → ℕ
  | 0 => 2
  | m + 1 => if bc3 (maxCu m + 1) ≤ m + 1 then maxCu m + 1 else maxCu m

lemma maxCu_spec (m : ℕ) :
    2 ≤ maxCu m ∧ bc3 (maxCu m) ≤ m ∧ m < bc3 (maxCu m + 1) := by
  induction m with
  | zero => norm_num [maxCu, bc3]
  | succ m ih =>
      rcases ih with ⟨hpos, hle, hlt⟩
      unfold maxCu
      by_cases h : bc3 (maxCu m + 1) ≤ m + 1
      · rw [if_pos h]
        refine ⟨by omega, h, ?_⟩
        have hs := bc3_succ (maxCu m + 1)
        rw [show maxCu m + 1 + 1 = maxCu m + 1 + 1 from rfl, hs]
        have hb : 3 ≤ bc2 (maxCu m + 1) := by
          have hm := bc2_mono (by omega : 3 ≤ maxCu m + 1)
          norm_num [bc2] at hm ⊢
          exact hm
        omega
      · rw [if_neg h]
        refine ⟨hpos, by omega, by omega⟩

/-- Computable exact `m^{<2>}` (greedy binomial representation). -/
def macRaise2 (n : ℕ) : ℕ :=
  let x := maxTri n
  let y := n - bc2 x
  bc3 (x + 1) + bc2 (y + 1)

/-- Computable exact `m^{<3>}` (greedy binomial representation). -/
def macRaise3 (n : ℕ) : ℕ :=
  let x := maxCu n
  let rem := n - bc3 x
  let y := maxTri rem
  let z := rem - bc2 y
  bc4 (x + 1) + bc3 (y + 1) + bc2 (z + 1)

/-- The computable Macaulay raise `m^{<2>}` agrees with the library's
`Macaulay.macaulayRaise 2`. -/
theorem macRaise2_eq_macaulayRaise (n : ℕ) :
    macRaise2 n = Macaulay.macaulayRaise 2 n := by
  classical
  let x := maxTri n
  let y := n - bc2 x
  have hx := maxTri_spec n
  have hxle : bc2 x ≤ n := by simpa [x] using hx.2.1
  have hxlt : n < bc2 (x + 1) := by simpa [x] using hx.2.2
  have hc2succ : bc2 (x + 1) = bc2 x + x := bc2_succ x
  rw [hc2succ] at hxlt
  have hy_lt : y < x := by omega
  let r : Fin 2 → ℕ := fun i => if i.val = 0 then y else x
  have hmono : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> omega
  have hsum : (∑ i : Fin 2, Nat.choose (r i) (i.val + 1)) = n := by
    rw [Fin.sum_univ_two]
    have h0 : r (0 : Fin 2) = y := by simp [r]
    have h1 : r (1 : Fin 2) = x := by simp [r]
    change Nat.choose (r 0) (0 + 1) + Nat.choose (r 1) (1 + 1) = n
    rw [h0, h1, Nat.choose_one_right]
    have hc : Nat.choose x 2 = bc2 x := (bc2_eq_choose x).symm
    rw [hc]
    omega
  have hr : Macaulay.IsBinomRep 2 n r := ⟨hmono, hsum⟩
  have hR := Macaulay.macaulayRaise_eq_sum (k := 2) (n := n) r hr
  unfold macRaise2
  change bc3 (x + 1) + bc2 (y + 1) = Macaulay.macaulayRaise 2 n
  rw [hR, Fin.sum_univ_two]
  have h0 : r (0 : Fin 2) = y := by simp [r]
  have h1 : r (1 : Fin 2) = x := by simp [r]
  change bc3 (x + 1) + bc2 (y + 1) =
    Nat.choose (r 0 + 1) (0 + 2) + Nat.choose (r 1 + 1) (1 + 2)
  rw [h0, h1]
  norm_num
  rw [← bc2_eq_choose (y + 1), ← bc3_eq_choose (x + 1)]
  omega

/-- The computable Macaulay raise `m^{<3>}` agrees with the library's
`Macaulay.macaulayRaise 3`. -/
theorem macRaise3_eq_macaulayRaise (n : ℕ) :
    macRaise3 n = Macaulay.macaulayRaise 3 n := by
  classical
  let x := maxCu n
  let rem := n - bc3 x
  let y := maxTri rem
  let z := rem - bc2 y
  have hx := maxCu_spec n
  have hxle : bc3 x ≤ n := by simpa [x] using hx.2.1
  have hxlt : n < bc3 (x + 1) := by simpa [x] using hx.2.2
  have hc3succ : bc3 (x + 1) = bc3 x + bc2 x := bc3_succ x
  rw [hc3succ] at hxlt
  have hrem_lt : rem < bc2 x := by omega
  have hy := maxTri_spec rem
  have hyle : bc2 y ≤ rem := by simpa [y] using hy.2.1
  have hylt : rem < bc2 (y + 1) := by simpa [y] using hy.2.2
  have hc2succ : bc2 (y + 1) = bc2 y + y := bc2_succ y
  rw [hc2succ] at hylt
  have hz_lt_y : z < y := by omega
  have hy_lt_x : y < x := by
    by_contra hnot
    have hxy : x ≤ y := by omega
    have hmono := bc2_mono hxy
    omega
  have hz_add : z + bc2 y = rem := by omega
  have hrem_add : rem + bc3 x = n := by omega
  let r : Fin 3 → ℕ :=
    fun i => if i.val = 0 then z else if i.val = 1 then y else x
  have hmono : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> omega
  have hsum : (∑ i : Fin 3, Nat.choose (r i) (i.val + 1)) = n := by
    rw [Fin.sum_univ_three]
    have h0 : r (0 : Fin 3) = z := by simp [r]
    have h1 : r (1 : Fin 3) = y := by simp [r]
    have h2 : r (2 : Fin 3) = x := by simp [r]
    change Nat.choose (r 0) (0 + 1) + Nat.choose (r 1) (1 + 1) +
      Nat.choose (r 2) (2 + 1) = n
    rw [h0, h1, h2, Nat.choose_one_right]
    have hc2 : Nat.choose y 2 = bc2 y := (bc2_eq_choose y).symm
    have hc3 : Nat.choose x 3 = bc3 x := (bc3_eq_choose x).symm
    rw [hc2, hc3]
    omega
  have hr : Macaulay.IsBinomRep 3 n r := ⟨hmono, hsum⟩
  have hR := Macaulay.macaulayRaise_eq_sum (k := 3) (n := n) r hr
  unfold macRaise3
  change bc4 (x + 1) + bc3 (y + 1) + bc2 (z + 1) =
    Macaulay.macaulayRaise 3 n
  rw [hR, Fin.sum_univ_three]
  have h0 : r (0 : Fin 3) = z := by simp [r]
  have h1 : r (1 : Fin 3) = y := by simp [r]
  have h2 : r (2 : Fin 3) = x := by simp [r]
  change bc4 (x + 1) + bc3 (y + 1) + bc2 (z + 1) =
    Nat.choose (r 0 + 1) (0 + 2) + Nat.choose (r 1 + 1) (1 + 2) +
      Nat.choose (r 2 + 1) (2 + 2)
  rw [h0, h1, h2]
  norm_num
  rw [← bc2_eq_choose (z + 1), ← bc3_eq_choose (y + 1),
    ← bc4_eq_choose (x + 1)]
  ring


/-- Fast binary-search implementation of `m^{<2>}` for kernel evaluation. -/
def largestC2Aux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if bc2 mid ≤ n then largestC2Aux n f mid hi
        else largestC2Aux n f lo mid

/-- Fast binary-search implementation of the triangular root. -/
def largestC2 (n : ℕ) : ℕ := largestC2Aux n (n + 2) 0 (n + 2)

/-- Fast binary-search implementation of `m^{<3>}` for kernel evaluation. -/
def largestC3Aux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if bc3 mid ≤ n then largestC3Aux n f mid hi
        else largestC3Aux n f lo mid

/-- Fast binary-search implementation of the cubic root. -/
def largestC3 (n : ℕ) : ℕ := largestC3Aux n (n + 3) 0 (n + 3)

/-- Fast computable `m^{<2>}` used by the finite checkers. -/
def raise2 (n : ℕ) : ℕ :=
  let x := largestC2 n
  let y := n - bc2 x
  bc3 (x + 1) + bc2 (y + 1)

/-- Fast computable `m^{<3>}` used by the finite checkers. -/
def raise3 (n : ℕ) : ℕ :=
  let x := largestC3 n
  let rem := n - bc3 x
  let y := largestC2 rem
  let z := rem - bc2 y
  bc4 (x + 1) + bc3 (y + 1) + bc2 (z + 1)

/-- `C(k,2)`. -/
abbrev enumC2 (k : ℕ) : ℕ := Nat.choose k 2

/-- Synchronisation of the fast raises with the exact structural raises on the
ranges needed by `prop:enum` (`k ≤ 13`). -/
def syncCheck : Bool :=
  (List.range 79).all (fun n => decide (raise2 n = macRaise2 n)) &&
    (List.range 365).all (fun n => decide (raise3 n = macRaise3 n))

theorem syncCheck_true : syncCheck = true := by decide

/-- `raise2` is strictly increasing on `[0,78]`. -/
lemma raise2_eq_macRaise2 {n : ℕ} (hn : n ≤ 78) : raise2 n = macRaise2 n := by
  have h := syncCheck_true
  unfold syncCheck at h
  rw [Bool.and_eq_true] at h
  have h1 := h.1
  rw [List.all_eq_true] at h1
  have hn' : n ∈ List.range 79 := by rw [List.mem_range]; omega
  exact of_decide_eq_true (h1 n hn')

/-- `raise3` agrees with the exact raise on `[0,364]`. -/
lemma raise3_eq_macRaise3 {n : ℕ} (hn : n ≤ 364) : raise3 n = macRaise3 n := by
  have h := syncCheck_true
  unfold syncCheck at h
  rw [Bool.and_eq_true] at h
  have h2 := h.2
  rw [List.all_eq_true] at h2
  have hn' : n ∈ List.range 365 := by rw [List.mem_range]; omega
  exact of_decide_eq_true (h2 n hn')

/-- Bound certificate: `raise2 a ≤ 364` for all `a ≤ 78`. -/
def raise2BoundCheck : Bool :=
  (List.range 79).all (fun n => decide (macRaise2 n ≤ 364))

theorem raise2BoundCheck_true : raise2BoundCheck = true := by decide

lemma macRaise2_le_364 {n : ℕ} (hn : n ≤ 78) : macRaise2 n ≤ 364 := by
  have h := raise2BoundCheck_true
  unfold raise2BoundCheck at h
  rw [List.all_eq_true] at h
  have hn' : n ∈ List.range 79 := by rw [List.mem_range]; omega
  exact of_decide_eq_true (h n hn')

/-- The paper-facing feasibility predicate of Proposition `prop:enum`, in
terms of the library Macaulay raise `Macaulay.macaulayRaise`. -/
def MacaulayFeasible (k a b c d e : ℕ) : Prop :=
  a + c ≤ Nat.choose k 2 ∧
    b ≤ Macaulay.macaulayRaise 2 a ∧
    b + d ≤ Macaulay.macaulayRaise 2 (a + c) ∧
    e ≤ Macaulay.macaulayRaise 3 b

/-- The integer slack of `prop:enum`,
`R(k) + (2k-4)a + (k-4)max(b,c) - 4(d+e)`. -/
def enumSlack (k a b c d e : ℕ) : ℤ :=
  (R k : ℤ) + (2 * (k : ℤ) - 4) * (a : ℤ) +
    ((k : ℤ) - 4) * ((max b c : ℕ) : ℤ) -
    4 * ((d : ℤ) + (e : ℤ))

/-- Computable feasibility constraints using the fast computationally exact
Macaulay raises `raise2`, `raise3`. -/
def Feasible (k a b c d e : ℕ) : Prop :=
  a + c ≤ enumC2 k ∧ b ≤ raise2 a ∧ b + d ≤ raise2 (a + c) ∧ e ≤ raise3 b

/-- Slack with `d` and `e` replaced by their maximal admissible values. -/
def enumSlackRed (k a b c : ℕ) : ℤ :=
  enumSlack k a b c (raise2 (a + c) - b) (raise3 b)

/-- Boundary slack (on `a + c = C(k,2)`). -/
def enumSlackBoundary (k a b : ℕ) : ℤ :=
  enumSlack k a b (enumC2 k - a) (raise2 (enumC2 k) - b) (raise3 b)

/-! ## Kernel checkers and soundness -/

/-- One boundary tuple for `k ≥ 4`: the reordered inequality
`4(d+e) ≤ R(k) + (2k-4)a + (k-4)max(b,c) + extra`. -/
def okBnat (k extra a b : ℕ) : Bool :=
  decide (4 * ((raise2 (enumC2 k) - b) + raise3 b) ≤
    R k + (2 * k - 4) * a + (k - 4) * max b (enumC2 k - a) + extra)

/-- Check all boundary tuples for fixed `k` and slack shift `extra`. -/
def checkOneK (k extra : ℕ) : Bool :=
  (List.range (enumC2 k + 1)).all fun a =>
    (List.range (raise2 a + 1)).all fun b =>
      okBnat k extra a b

/-- Check `k = 4, ..., 12` with `extra = 0`. -/
def checkSmall : Bool :=
  (List.range 9).all fun i => checkOneK (i + 4) 0

/-- Check `k = 13` with `extra = 7` (i.e. slack `≥ -7`). -/
def check13 : Bool :=
  checkOneK 13 7

/-- Integer boundary check for `k = 0, 1, 2, 3`. -/
def okBInt (k a b : ℕ) : Bool := decide (0 ≤ enumSlackBoundary k a b)

/-- Check all boundary tuples for fixed `k < 4`. -/
def checkOneKInt (k : ℕ) : Bool :=
  (List.range (enumC2 k + 1)).all fun a =>
    (List.range (raise2 a + 1)).all fun b =>
      okBInt k a b

/-- Check `k = 0, 1, 2, 3`. -/
def checkSmallInt : Bool :=
  (List.range 4).all fun k => checkOneKInt k

/-- The monotonicity estimate used to reduce to the boundary `a+c = C(k,2)`. -/
abbrev condProp (k s : ℕ) : Prop :=
  raise2 s ≤ raise2 (enumC2 k) ∧
    (4 : ℤ) * ((raise2 (enumC2 k) : ℤ) - (raise2 s : ℤ)) ≥
      ((k : ℤ) - 4) * ((enumC2 k : ℤ) - (s : ℤ))

def condOK (k s : ℕ) : Bool := decide (condProp k s)

def condCheckK (k : ℕ) : Bool :=
  (List.range (enumC2 k + 1)).all fun s => condOK k s

def condCheck : Bool :=
  (List.range 14).all fun k => condCheckK k

theorem condCheck_true : condCheck = true := by decide
theorem checkSmall_true : checkSmall = true := by decide
theorem check13_true : check13 = true := by decide
theorem checkSmallInt_true : checkSmallInt = true := by decide

lemma condCheck_sound {k s : ℕ} (hk : k < 14) (hs : s ≤ enumC2 k) : condProp k s := by
  have h := condCheck_true
  unfold condCheck at h
  rw [List.all_eq_true] at h
  have hk' : k ∈ List.range 14 := by rw [List.mem_range]; exact hk
  have h1 := h k hk'
  unfold condCheckK at h1
  rw [List.all_eq_true] at h1
  have hs' : s ∈ List.range (enumC2 k + 1) := by rw [List.mem_range]; omega
  have h2 := h1 s hs'
  unfold condOK at h2
  exact of_decide_eq_true h2

lemma checkOneK_sound {k extra a b : ℕ}
    (h : checkOneK k extra = true) (ha : a ≤ enumC2 k) (hb : b ≤ raise2 a) :
    okBnat k extra a b = true := by
  unfold checkOneK at h
  rw [List.all_eq_true] at h
  have ha' : a ∈ List.range (enumC2 k + 1) := by rw [List.mem_range]; omega
  have h1 := h a ha'
  rw [List.all_eq_true] at h1
  have hb' : b ∈ List.range (raise2 a + 1) := by rw [List.mem_range]; omega
  exact h1 b hb'

lemma checkSmall_sound {k a b : ℕ} (hk4 : 4 ≤ k) (hk12 : k ≤ 12)
    (ha : a ≤ enumC2 k) (hb : b ≤ raise2 a) :
    okBnat k 0 a b = true := by
  have h := checkSmall_true
  unfold checkSmall at h
  rw [List.all_eq_true] at h
  have hi : k - 4 < 9 := by omega
  have hi' : k - 4 ∈ List.range 9 := by rw [List.mem_range]; exact hi
  have h1 := h (k - 4) hi'
  have hk_eq : k - 4 + 4 = k := by omega
  rw [hk_eq] at h1
  exact checkOneK_sound h1 ha hb

lemma check13_sound {a b : ℕ} (ha : a ≤ enumC2 13) (hb : b ≤ raise2 a) :
    okBnat 13 7 a b = true := by
  have h := check13_true
  unfold check13 at h
  exact checkOneK_sound h ha hb

lemma checkSmallInt_sound {k a b : ℕ} (hk : k < 4)
    (ha : a ≤ enumC2 k) (hb : b ≤ raise2 a) :
    okBInt k a b = true := by
  have h := checkSmallInt_true
  unfold checkSmallInt at h
  rw [List.all_eq_true] at h
  have hk' : k ∈ List.range 4 := by rw [List.mem_range]; exact hk
  have h1 := h k hk'
  unfold checkOneKInt at h1
  rw [List.all_eq_true] at h1
  have ha' : a ∈ List.range (enumC2 k + 1) := by rw [List.mem_range]; omega
  have h2 := h1 a ha'
  rw [List.all_eq_true] at h2
  have hb' : b ∈ List.range (raise2 a + 1) := by rw [List.mem_range]; omega
  exact h2 b hb'

lemma enumSlackBoundary_eq_slackRed {k a b : ℕ} (ha : a ≤ enumC2 k) :
    enumSlackBoundary k a b = enumSlackRed k a b (enumC2 k - a) := by
  unfold enumSlackBoundary enumSlackRed enumSlack
  have hac : a + (enumC2 k - a) = enumC2 k := by omega
  rw [hac]

lemma okBInt_sound {k a b : ℕ} (h : okBInt k a b = true) (ha : a ≤ enumC2 k) :
    0 ≤ enumSlackRed k a b (enumC2 k - a) := by
  unfold okBInt at h
  have h' : 0 ≤ enumSlackBoundary k a b := of_decide_eq_true h
  rwa [enumSlackBoundary_eq_slackRed ha] at h'

lemma okBnat_sound {k extra a b : ℕ}
    (hk : k < 14) (hk4 : 4 ≤ k) (ha : a ≤ enumC2 k) (hb : b ≤ raise2 a)
    (h : okBnat k extra a b = true) :
    -(extra : ℤ) ≤ enumSlackRed k a b (enumC2 k - a) := by
  have hcond := condCheck_sound (k := k) (s := a) hk ha
  have hmono : raise2 a ≤ raise2 (enumC2 k) := hcond.1
  have hbc : b ≤ raise2 (enumC2 k) := le_trans hb hmono
  unfold okBnat at h
  have hineq : 4 * ((raise2 (enumC2 k) - b) + raise3 b) ≤
      R k + (2 * k - 4) * a + (k - 4) * max b (enumC2 k - a) + extra :=
    of_decide_eq_true h
  have h2k : ((2 * k - 4 : ℕ) : ℤ) = 2 * (k : ℤ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * k)]
    push_cast
    ring
  have hk4c : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by
    rw [Nat.cast_sub hk4]
    push_cast
    ring
  have hsub : (((raise2 (enumC2 k) - b) + raise3 b : ℕ) : ℤ) =
      (raise2 (enumC2 k) : ℤ) - (b : ℤ) + (raise3 b : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hbc]
  have hcast : (4 : ℤ) * ((raise2 (enumC2 k) : ℤ) - (b : ℤ) + (raise3 b : ℤ)) ≤
      (R k : ℤ) + (2 * (k : ℤ) - 4) * (a : ℤ) +
        ((k : ℤ) - 4) * ((max b (enumC2 k - a) : ℕ) : ℤ) + (extra : ℤ) := by
    have h0 : ((4 * ((raise2 (enumC2 k) - b) + raise3 b) : ℕ) : ℤ) ≤
        ((R k + (2 * k - 4) * a + (k - 4) * max b (enumC2 k - a) + extra : ℕ) : ℤ) := by
      exact_mod_cast hineq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hbc, h2k, hk4c,
      Nat.cast_ofNat] at h0
    simpa [hsub] using h0
  have hac : a + (enumC2 k - a) = enumC2 k := by omega
  unfold enumSlackRed enumSlack
  rw [hac]
  have hsub' : (((raise2 (enumC2 k) - b : ℕ) : ℤ)) = (raise2 (enumC2 k) : ℤ) - (b : ℤ) := by
    rw [Nat.cast_sub hbc]
  rw [hsub']
  linarith

/-- Replacing `d,e` by their maximal admissible values decreases the slack. -/
lemma enumSlack_ge_slackRed {k a b c d e : ℕ}
    (hbd : b + d ≤ raise2 (a + c)) (he : e ≤ raise3 b) :
    enumSlackRed k a b c ≤ enumSlack k a b c d e := by
  have hd : d ≤ raise2 (a + c) - b := by omega
  have hd' : (d : ℤ) ≤ ((raise2 (a + c) - b : ℕ) : ℤ) := by exact_mod_cast hd
  have he' : (e : ℤ) ≤ (raise3 b : ℤ) := by exact_mod_cast he
  unfold enumSlackRed enumSlack
  linarith

lemma max_sub_le_max {a b c : ℕ} (h : a ≤ b) :
    max c b - max c a ≤ b - a := by
  rcases le_total c a with hca | hac
  · rw [Nat.max_eq_right hca, Nat.max_eq_right (le_trans hca h)]
  · by_cases hcb : c ≤ b
    · rw [Nat.max_eq_right hcb, Nat.max_eq_left hac]
      omega
    · have hbc : b ≤ c := by omega
      rw [Nat.max_eq_left hbc, Nat.max_eq_left hac]
      omega

/-- Boundary reduction: the boundary slack is at most the reduced slack. -/
lemma enumSlackRed_ge_boundary {k a b c : ℕ}
    (hk : k < 14) (hac : a + c ≤ enumC2 k) (hb : b ≤ raise2 (a + c)) :
    enumSlackRed k a b (enumC2 k - a) ≤ enumSlackRed k a b c := by
  have hcond := condCheck_sound (k := k) (s := a + c) hk hac
  rcases hcond with ⟨hmono, hineq⟩
  have hbck : b ≤ raise2 (enumC2 k) := le_trans hb hmono
  have hc_le_cp : c ≤ enumC2 k - a := by omega
  have hcp_sub : (enumC2 k - a) - c = enumC2 k - (a + c) := by omega
  have hD_le_nat : max b (enumC2 k - a) - max b c ≤ enumC2 k - (a + c) := by
    have h := max_sub_le_max (c := b) hc_le_cp
    rw [hcp_sub] at h
    exact h
  have hD_nonneg_nat : max b c ≤ max b (enumC2 k - a) :=
    max_le_max_left b hc_le_cp
  have hD_nonneg : (0 : ℤ) ≤ ((max b (enumC2 k - a) : ℕ) : ℤ) -
      ((max b c : ℕ) : ℤ) := by
    have hle : ((max b c : ℕ) : ℤ) ≤ ((max b (enumC2 k - a) : ℕ) : ℤ) := by
      exact_mod_cast hD_nonneg_nat
    linarith
  have hD_le : ((max b (enumC2 k - a) : ℕ) : ℤ) - ((max b c : ℕ) : ℤ) ≤
      (enumC2 k : ℤ) - ((a + c : ℕ) : ℤ) := by
    have h1 : ((max b (enumC2 k - a) - max b c : ℕ) : ℤ) ≤
        ((enumC2 k - (a + c) : ℕ) : ℤ) := by exact_mod_cast hD_le_nat
    have h2 : ((max b (enumC2 k - a) - max b c : ℕ) : ℤ) =
        ((max b (enumC2 k - a) : ℕ) : ℤ) - ((max b c : ℕ) : ℤ) := by
      rw [Nat.cast_sub hD_nonneg_nat]
    have h3 : ((enumC2 k - (a + c) : ℕ) : ℤ) = (enumC2 k : ℤ) - ((a + c : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : a + c ≤ enumC2 k)]
    linarith
  have key : ((k : ℤ) - 4) * (((max b (enumC2 k - a) : ℕ) : ℤ) -
        ((max b c : ℕ) : ℤ)) ≤
      4 * ((raise2 (enumC2 k) : ℤ) - (raise2 (a + c) : ℤ)) := by
    by_cases hk4 : 4 ≤ k
    · have hcoef : (0 : ℤ) ≤ (k : ℤ) - 4 := by omega
      have hmul := mul_le_mul_of_nonneg_left hD_le hcoef
      linarith
    · have hcoef : (k : ℤ) - 4 ≤ 0 := by omega
      have hmul := mul_nonpos_of_nonpos_of_nonneg hcoef hD_nonneg
      have hdiff : 0 ≤ 4 * ((raise2 (enumC2 k) : ℤ) - (raise2 (a + c) : ℤ)) := by
        have hcaster : ((raise2 (a + c) : ℕ) : ℤ) ≤ ((raise2 (enumC2 k) : ℕ) : ℤ) := by
          exact_mod_cast hmono
        linarith
      linarith
  unfold enumSlackRed enumSlack
  have hac1 : a + (enumC2 k - a) = enumC2 k := by omega
  rw [hac1]
  have hs1 : (((raise2 (enumC2 k) - b : ℕ) : ℤ)) = (raise2 (enumC2 k) : ℤ) - (b : ℤ) := by
    rw [Nat.cast_sub hbck]
  have hs2 : (((raise2 (a + c) - b : ℕ) : ℤ)) = (raise2 (a + c) : ℤ) - (b : ℤ) := by
    rw [Nat.cast_sub hb]
  rw [hs1, hs2]
  linarith

/-! ## Final finite statements -/

theorem prop_enum_small :
    ∀ k a b c d e : ℕ, k ≤ 12 → Feasible k a b c d e →
      0 ≤ enumSlack k a b c d e := by
  intro k a b c d e hk hf
  rcases hf with ⟨hac, hb, hbd, he⟩
  have ha : a ≤ enumC2 k := by omega
  have hk14 : k < 14 := by omega
  have hb_red : b ≤ raise2 (a + c) := by omega
  have hred : 0 ≤ enumSlackRed k a b (enumC2 k - a) := by
    by_cases hk4 : 4 ≤ k
    · have hok := checkSmall_sound hk4 hk ha hb
      have hs := okBnat_sound hk14 hk4 ha hb hok
      simpa using hs
    · have hklt4 : k < 4 := by omega
      have hok := checkSmallInt_sound hklt4 ha hb
      exact okBInt_sound hok ha
  have hstep1 : enumSlackRed k a b (enumC2 k - a) ≤ enumSlackRed k a b c :=
    enumSlackRed_ge_boundary hk14 hac hb_red
  have hstep2 : enumSlackRed k a b c ≤ enumSlack k a b c d e :=
    enumSlack_ge_slackRed hbd he
  linarith

theorem prop_enum_k13_fast :
    ∀ a b c d e : ℕ, Feasible 13 a b c d e →
      (-7 : ℤ) ≤ enumSlack 13 a b c d e := by
  intro a b c d e hf
  rcases hf with ⟨hac, hb, hbd, he⟩
  have ha : a ≤ enumC2 13 := by omega
  have hb_red : b ≤ raise2 (a + c) := by omega
  have hok := check13_sound ha hb
  have hs := okBnat_sound (by omega : 13 < 14) (by omega : 4 ≤ 13) ha hb hok
  have hstep1 : enumSlackRed 13 a b (enumC2 13 - a) ≤ enumSlackRed 13 a b c :=
    enumSlackRed_ge_boundary (by omega) hac hb_red
  have hstep2 : enumSlackRed 13 a b c ≤ enumSlack 13 a b c d e :=
    enumSlack_ge_slackRed hbd he
  exact le_trans hs (le_trans hstep1 hstep2)

/-! ## Exact values and attainability -/

theorem raise2_21 : raise2 21 = 56 := by decide
theorem raise2_78 : raise2 78 = 364 := by decide
theorem raise3_56 : raise3 56 = 126 := by decide

theorem raise2_zero : raise2 0 = 0 := by decide
theorem raise3_zero : raise3 0 = 0 := by decide

theorem macRaise2_zero : macRaise2 0 = 0 := by
  rw [← raise2_eq_macRaise2 (by norm_num : 0 ≤ 78), raise2_zero]
theorem macRaise3_zero : macRaise3 0 = 0 := by
  rw [← raise3_eq_macRaise3 (by norm_num : 0 ≤ 364), raise3_zero]

theorem macaulayRaise2_zero : Macaulay.macaulayRaise 2 0 = 0 := by
  rw [← macRaise2_eq_macaulayRaise, macRaise2_zero]
theorem macaulayRaise3_zero : Macaulay.macaulayRaise 3 0 = 0 := by
  rw [← macRaise3_eq_macaulayRaise, macRaise3_zero]

theorem macRaise2_21 : Macaulay.macaulayRaise 2 21 = 56 := by
  rw [← macRaise2_eq_macaulayRaise,
    ← raise2_eq_macRaise2 (by norm_num : 21 ≤ 78)]
  exact raise2_21

theorem macRaise2_78 : Macaulay.macaulayRaise 2 78 = 364 := by
  rw [← macRaise2_eq_macaulayRaise,
    ← raise2_eq_macRaise2 (by norm_num : 78 ≤ 78)]
  exact raise2_78

theorem macRaise3_56 : Macaulay.macaulayRaise 3 56 = 126 := by
  rw [← macRaise3_eq_macaulayRaise,
    ← raise3_eq_macRaise3 (by norm_num : 56 ≤ 364)]
  exact raise3_56

theorem prop_enum_small_ineq :
    ∀ k a b c d e : ℕ, k ≤ 12 → Feasible k a b c d e →
      (4 : ℤ) * ((d : ℤ) + (e : ℤ)) ≤
        (R k : ℤ) + (2 * (k : ℤ) - 4) * (a : ℤ) +
          ((k : ℤ) - 4) * ((max b c : ℕ) : ℤ) := by
  intro k a b c d e hk hf
  have h := prop_enum_small k a b c d e hk hf
  unfold enumSlack at h
  linarith

theorem prop_enum_small_attained (k : ℕ) (hk : k ≤ 12) :
    Feasible k 0 0 (enumC2 k) (raise2 (enumC2 k)) 0 ∧
      enumSlack k 0 0 (enumC2 k) (raise2 (enumC2 k)) 0 = 0 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [enumC2]
    · simp [raise2_zero]
    · simp
    · simp [raise3_zero]
  · interval_cases k <;> decide

theorem prop_enum_k13_attained_fast :
    Feasible 13 21 56 57 308 126 ∧
      enumSlack 13 21 56 57 308 126 = -7 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · decide

/-! ## Paper-facing statements of `prop:enum` -/

/-- The feasibility predicate of `prop:enum` in terms of the fast raises is
equivalent to `Macaulay.macaulayRaise` on the range used by the proposition. -/
lemma feasible_of_macaulayFeasible {k a b c d e : ℕ} (hk : k ≤ 13)
    (hf : MacaulayFeasible k a b c d e) : Feasible k a b c d e := by
  rcases hf with ⟨hac, hb, hbd, he⟩
  have hH : Nat.choose k 2 ≤ 78 := by
    have hle := Nat.choose_le_choose 2 hk
    have h13 : Nat.choose 13 2 = 78 := by decide
    omega
  have hac78 : a + c ≤ 78 := le_trans hac hH
  have ha78 : a ≤ 78 := by omega
  have hb' : b ≤ raise2 a := by
    have hEq : raise2 a = macRaise2 a := raise2_eq_macRaise2 ha78
    have hEqM : macRaise2 a = Macaulay.macaulayRaise 2 a := macRaise2_eq_macaulayRaise a
    rw [hEq, hEqM]
    exact hb
  have hbd' : b + d ≤ raise2 (a + c) := by
    have hEq : raise2 (a + c) = macRaise2 (a + c) := raise2_eq_macRaise2 hac78
    have hEqM : macRaise2 (a + c) = Macaulay.macaulayRaise 2 (a + c) :=
      macRaise2_eq_macaulayRaise (a + c)
    rw [hEq, hEqM]
    exact hbd
  have he' : e ≤ raise3 b := by
    have hb364 : b ≤ 364 := by
      have hbMac : b ≤ macRaise2 a := by
        rw [macRaise2_eq_macaulayRaise a]
        exact hb
      exact le_trans hbMac (macRaise2_le_364 ha78)
    have hEq : raise3 b = macRaise3 b := raise3_eq_macRaise3 (by omega)
    have hEqM : macRaise3 b = Macaulay.macaulayRaise 3 b :=
      macRaise3_eq_macaulayRaise b
    rw [hEq, hEqM]
    exact he
  exact ⟨hac, hb', hbd', he'⟩

/-- **Proposition `prop:enum`**, `k ≤ 12` part: for every `k ≤ 12` and all
nonnegative `(a,b,c,d,e)` satisfying the four Macaulay-feasibility constraints,
`4(d+e) ≤ R(k) + (2k−4)a + (k−4) max(b,c)`. -/
theorem prop_enum (k a b c d e : ℕ) (hk : k ≤ 12)
    (hf : MacaulayFeasible k a b c d e) :
    (4 : ℤ) * ((d : ℤ) + (e : ℤ)) ≤
      (R k : ℤ) + (2 * (k : ℤ) - 4) * (a : ℤ) +
        ((k : ℤ) - 4) * ((max b c : ℕ) : ℤ) := by
  exact prop_enum_small_ineq k a b c d e hk
    (feasible_of_macaulayFeasible (by omega) hf)

/-- **Proposition `prop:enum`**, slack form for `k ≤ 12`:
`0 ≤ slack` with minimum `0` attained at `(0,0,C(k,2), C(k+1,3), 0)`. -/
theorem prop_enum_slack_nonneg (k a b c d e : ℕ) (hk : k ≤ 12)
    (hf : MacaulayFeasible k a b c d e) :
    0 ≤ enumSlack k a b c d e :=
  prop_enum_small k a b c d e hk
    (feasible_of_macaulayFeasible (by omega) hf)

/-- Attainment of the minimum slack `0` at
`(a,b,c,d,e) = (0, 0, C(k,2), (C(k,2))^{<2>}, 0)` for `k ≤ 12`. -/
theorem prop_enum_attained (k : ℕ) (hk : k ≤ 12) :
    MacaulayFeasible k 0 0 (Nat.choose k 2)
        (Macaulay.macaulayRaise 2 (Nat.choose k 2)) 0 ∧
      enumSlack k 0 0 (Nat.choose k 2)
        (Macaulay.macaulayRaise 2 (Nat.choose k 2)) 0 = 0 := by
  have hH : Nat.choose k 2 ≤ 78 := by
    have hle := Nat.choose_le_choose 2 (by omega : k ≤ 13)
    have h13 : Nat.choose 13 2 = 78 := by decide
    omega
  have hEq : raise2 (enumC2 k) = Macaulay.macaulayRaise 2 (enumC2 k) := by
    rw [raise2_eq_macRaise2 hH, macRaise2_eq_macaulayRaise]
  have ht := prop_enum_small_attained k hk
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · rw [macaulayRaise2_zero]
    · simp only [Nat.zero_add]
      exact le_rfl
    · rw [macaulayRaise3_zero]
  · have hs := ht.2
    have hEq' : raise2 (enumC2 k) = Macaulay.macaulayRaise 2 (enumC2 k) := hEq
    rw [hEq'] at hs
    simpa using hs

/-- **Proposition `prop:enum`**, `k = 13` lower bound:
every feasible tuple at `k = 13` has slack at least `-7`. -/
theorem prop_enum_k13_lower (a b c d e : ℕ)
    (hf : MacaulayFeasible 13 a b c d e) :
    (-7 : ℤ) ≤ enumSlack 13 a b c d e :=
  prop_enum_k13_fast a b c d e (feasible_of_macaulayFeasible le_rfl hf)

/-- **Proposition `prop:enum`**, `k = 13` witness:
`(a,b,c,d,e) = (21,56,57,308,126)` is feasible and has slack `-7`. -/
theorem prop_enum_k13_attained :
    MacaulayFeasible 13 21 56 57 308 126 ∧
      enumSlack 13 21 56 57 308 126 = -7 := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [macRaise2_21]
    · rw [show (21 : ℕ) + 57 = 78 by norm_num, macRaise2_78]
    · rw [macRaise3_56]
  · decide

/-- **Proposition `prop:enum`**, `k = 13` minimum statement: the minimum
slack is `-7`, attained at `(21,56,57,308,126)`. -/
theorem prop_enum_k13_min :
    (∀ a b c d e : ℕ, MacaulayFeasible 13 a b c d e →
      (-7 : ℤ) ≤ enumSlack 13 a b c d e) ∧
    MacaulayFeasible 13 21 56 57 308 126 ∧
      enumSlack 13 21 56 57 308 126 = -7 :=
  ⟨prop_enum_k13_lower, prop_enum_k13_attained⟩

/-- The exact numerical identities at the `k = 13` extremal tuple. -/
theorem prop_enum_k13_values :
    21 = Nat.choose 7 2 ∧
    Macaulay.macaulayRaise 2 21 = 56 ∧ 56 = Nat.choose 8 3 ∧
    21 + 57 = Nat.choose 13 2 ∧
    Macaulay.macaulayRaise 2 78 = 364 ∧ 56 + 308 = 364 ∧
    364 = Nat.choose 14 3 ∧
    Macaulay.macaulayRaise 3 56 = 126 ∧ 126 = Nat.choose 9 4 := by
  refine ⟨by decide, macRaise2_21, by decide, by decide, macRaise2_78,
    by decide, by decide, macRaise3_56, by decide⟩
