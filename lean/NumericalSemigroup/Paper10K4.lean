import NumericalSemigroup.Depth4Concentrated
import NumericalSemigroup.MacaulayReal.QuotientInstantiation
import NumericalSemigroup.Paper8Recalled
import NumericalSemigroup.Paper10Identities
import NumericalSemigroup.Paper10Boxes

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

/-!
# Paper 10: the concentrated `K = 4` calculations

This file separates the general Macaulay reduction from the finite arithmetic
enumeration in `thm:K4all`. The enumeration is checked by Lean's kernel. The
semigroup enumeration for `m ≤ 36` is kept as an explicit proposition; it is
not used by the signature theorem or by the large-`m` Wilf inequality.
-/

namespace NumericalSemigroup
namespace Paper10
namespace K4

open Section5
open Depth4Concentrated

/-- The six signatures in `thm:K4all`, in the order used by the paper. -/
def Signature (a b c : ℕ) : Prop :=
  (a = 0 ∧ b = 10 ∧ c = 18) ∨
  (a = 0 ∧ b = 10 ∧ c = 19) ∨
  (a = 0 ∧ b = 10 ∧ c = 20) ∨
  (a = 1 ∧ b = 9 ∧ c = 19) ∨
  (a = 1 ∧ b = 9 ∧ c = 20) ∨
  (a = 1 ∧ b = 10 ∧ c = 20)

/-- The signature predicate is decidable by equality and finite disjunction. -/
instance decidableSignature (a b c : ℕ) : Decidable (Signature a b c) := by
  unfold Signature
  infer_instance

/-- The defect at `K = 4`, written with the reduced variables `r` and `q₀`. -/
def defect (a U r W q0 : ℕ) : ℤ :=
  70 + 6 * (a : ℤ) + (U : ℤ) + (r : ℤ) - 4 * ((W : ℤ) + (q0 : ℤ))

/-- Exact lookup table for `macRaise2` on `0, …, 10`. -/
def r2 (n : ℕ) : ℕ :=
  [0, 1, 2, 4, 5, 7, 10, 11, 13, 16, 20].getD n 0

/-- Exact lookup table for `macRaise3` on `0, …, 20`. -/
def r3 (n : ℕ) : ℕ :=
  [0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 15, 16, 17, 19, 20, 22, 25, 26, 28, 31, 35].getD n 0

/-- The lookup table agrees with the recursive definition of `macRaise2`. -/
lemma r2_eq {n : ℕ} (hn : n ≤ 10) : r2 n = macRaise2 n := by
  interval_cases n <;> decide

/-- The lookup table agrees with the recursive definition of `macRaise3`. -/
lemma r3_eq {n : ℕ} (hn : n ≤ 20) : r3 n = macRaise3 n := by
  interval_cases n <;> decide

/-- The exact Macaulay and defect constraints used in the finite enumeration. -/
def Feasible (a U V W z o q : ℕ) : Prop :=
  a + U ≤ 10 ∧
  V + W ≤ r2 (a + U) ∧
  z ≤ r3 (V + W) ∧
  V - o ≤ r2 a ∧
  z - q ≤ r3 (V - o) ∧
  0 ≤ defect a U (V - o) W (z - q) ∧
  defect a U (V - o) W (z - q) ≤ 9

/-- All feasibility rows have a computable decidability instance. -/
instance decidableFeasible (a U V W z o q : ℕ) :
    Decidable (Feasible a U V W z o q) := by
  unfold Feasible
  infer_instance

/-- The second Macaulay raise is at most `20` on the required range. -/
lemma r2_le_twenty {n : ℕ} (hn : n ≤ 10) : r2 n ≤ 20 := by
  interval_cases n <;> decide

/-- The third Macaulay raise is at most `35` on the required range. -/
lemma r3_le_thirtyfive {n : ℕ} (hn : n ≤ 20) : r3 n ≤ 35 := by
  interval_cases n <;> decide

/-- On inputs at most one, the third Macaulay raise is also at most one. -/
lemma r3_le_one {n : ℕ} (hn : n ≤ 1) : r3 n ≤ 1 := by
  interval_cases n <;> decide

/-- A lower bound on the defect using only `a,U,V,o`. -/
def minDefect (a U V o : ℕ) : ℤ :=
  70 + 6 * (a : ℤ) + (U : ℤ) + ((V - o : ℕ) : ℤ) -
    4 * (((r2 (a + U) - V + r3 (V - o) : ℕ) : ℤ))

/-- One row of the small certificate eliminating `a ≥ 2`. -/
def highAOk (a U V o : ℕ) : Bool :=
  if V ≤ r2 (a + U) ∧ V - o ≤ r2 a then decide (9 < minDefect a U V o)
  else true

/-- The exact 1092-row necessary-condition certificate for `2 ≤ a ≤ 10`. -/
def highACheck : Bool :=
  (List.range 11).all fun a =>
    if 2 ≤ a then
      (List.range (11 - a)).all fun U =>
        (List.range 21).all fun V =>
          (List.range (min U V + 1)).all fun o => highAOk a U V o
    else true

/-- The small high-`a` certificate evaluates to true by kernel reduction. -/
theorem highACheck_true : highACheck = true := by decide

/-- No feasible tuple has `a ≥ 2`. -/
theorem not_feasible_of_two_le_a {a U V W z o q : ℕ}
    (ha2 : 2 ≤ a) (ha : a ≤ 10) (haU : a + U ≤ 10)
    (hV20 : V ≤ 20) (ho : o ≤ min U V)
    (hf : Feasible a U V W z o q) : False := by
  rcases hf with ⟨-, hVWmac, -, hrmac, hq0mac, -, hd9⟩
  have h := highACheck_true
  unfold highACheck at h
  rw [List.all_eq_true] at h
  have ha' : a ∈ List.range 11 := by rw [List.mem_range]; omega
  have h1 := h a ha'
  rw [if_pos ha2] at h1
  rw [List.all_eq_true] at h1
  have hU' : U ∈ List.range (11 - a) := by rw [List.mem_range]; omega
  have h2 := h1 U hU'
  rw [List.all_eq_true] at h2
  have hV' : V ∈ List.range 21 := by rw [List.mem_range]; omega
  have h3 := h2 V hV'
  rw [List.all_eq_true] at h3
  have ho' : o ∈ List.range (min U V + 1) := by rw [List.mem_range]; omega
  have h4 := h3 o ho'
  have hV : V ≤ r2 (a + U) := by omega
  unfold highAOk at h4
  rw [if_pos ⟨hV, hrmac⟩] at h4
  have hmin : 9 < minDefect a U V o := of_decide_eq_true h4
  have hW : W ≤ r2 (a + U) - V := by omega
  have hsum : W + (z - q) ≤ r2 (a + U) - V + r3 (V - o) := by omega
  have hsumZ : ((W + (z - q) : ℕ) : ℤ) ≤
      ((r2 (a + U) - V + r3 (V - o) : ℕ) : ℤ) := by exact_mod_cast hsum
  unfold defect at hd9
  unfold minDefect at hmin
  simp only [Nat.cast_add] at hsumZ hmin
  linarith

/-- Every feasible integer tuple has one of the six paper signatures. -/
theorem signature_of_feasible {a U V W z o q : ℕ}
    (hoU : o ≤ U) (hoV : o ≤ V) (hqW : q ≤ W) (hqz : q ≤ z)
    (hf : Feasible a U V W z o q) :
    Signature a (U + (V - o)) (W + (z - q)) := by
  have haU := hf.1
  have ha : a ≤ 10 := by omega
  have hVW20 : V + W ≤ 20 := le_trans hf.2.1 (r2_le_twenty haU)
  have hV20 : V ≤ 20 := by omega
  by_cases ha2 : 2 ≤ a
  · exact (not_feasible_of_two_le_a ha2 ha haU hV20 (le_min hoU hoV) hf).elim
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases hf with ⟨-, hVWmac, -, hrmac, hq0mac, hd0, hd9⟩
  rcases ha01 with rfl | rfl
  · have hr0 : V - o = 0 := by simpa [r2] using hrmac
    rw [hr0] at hq0mac
    have hq00 : z - q = 0 := by simpa [r3] using hq0mac
    have hVW' : V + W ≤ r2 U := by simpa only [Nat.zero_add] using hVWmac
    have hW : W ≤ r2 U := by omega
    have hU : U ≤ 10 := by omega
    rw [hr0, hq00]
    rw [hr0, hq00] at hd0 hd9
    interval_cases U <;> norm_num [r2, r3, defect, Signature] at * <;> omega
  · have hrle : V - o ≤ 1 := by simpa [r2] using hrmac
    have hq0le : z - q ≤ 1 := le_trans hq0mac (r3_le_one hrle)
    have hW : W ≤ r2 (1 + U) := by omega
    have hU : U ≤ 9 := by omega
    interval_cases hR : V - o <;>
      interval_cases hQ : z - q <;>
      interval_cases U <;>
      norm_num [r2, r3, defect, Signature] at * <;> omega

/-- The two exact degree-two and degree-three Macaulay bounds for `R/J_Ap`. -/
lemma apery_macaulay_bounds (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    v S + w S ≤ Macaulay.macaulayRaise 2 (S.alpha 2 + u S) ∧
    z S ≤ Macaulay.macaulayRaise 3 (v S + w S) := by
  have hM := Q4Bands.integerMacaulay_lemmaTwoH S hq hconc
  have h2 := hM.macaulay 2 (by omega)
  have h3 := hM.macaulay 3 (by omega)
  exact ⟨by simpa [GeneralQ4Infrastructure.lemmaTwoH, macRaise2_eq_macaulayRaise] using h2,
    by simpa [GeneralQ4Infrastructure.lemmaTwoH, macRaise3_eq_macaulayRaise] using h3⟩

/-- The two exact degree-two and degree-three Macaulay bounds for `R/I`. -/
lemma cumulative_macaulay_bounds (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    v S - ov3 S ≤ Macaulay.macaulayRaise 2 (S.alpha 2) ∧
    z S - ov4 S ≤ Macaulay.macaulayRaise 3 (v S - ov3 S) := by
  have hM := Q4Bands.integerMacaulay_lemmaThreeH S hq hconc
  have h2 := hM.macaulay 2 (by omega)
  have h3 := hM.macaulay 3 (by omega)
  exact ⟨by simpa [GeneralQ4Infrastructure.lemmaThreeH, macRaise2_eq_macaulayRaise] using h2,
    by simpa [GeneralQ4Infrastructure.lemmaThreeH, macRaise3_eq_macaulayRaise] using h3⟩

/-- The degree-one bound `α₂ + u ≤ 10` for five left primitives. -/
lemma alpha_two_add_u_le_ten (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    S.alpha 2 + u S ≤ 10 := by
  have hb := (Q4Bands.q4_bands S hq hconc).1
  rw [hk] at hb
  omega

/-- The defect is nonnegative by the unconditional concentrated Theorem C. -/
lemma defect_nonneg (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    0 ≤ 70 + 6 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) := by
  have hC := Q4Bands.theorem_C_concentrated_unconditional S hq hconc (by omega)
  norm_num [Section5.R, hk, Nat.choose] at hC
  linarith

/-- The concentrated `W₀` formula specialized to `K = 4`. -/
lemma W0_formula (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    S.W0 = 60 + (S.rho : ℤ) + 6 * (S.alpha 2 : ℤ) +
      (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) := by
  have hW := GeneralQ4Reductions.concentrated_W0_sub_rho_NS S hq hconc
  norm_num [hk] at hW
  linarith

/-- Unconditional signature classification in `thm:K4all` when `W₀ < 0`. -/
theorem thm_K4all_signatures (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5)
    (hneg : S.W0 < 0) :
    Signature (S.alpha 2) (S.alpha 3) (S.alpha 4) := by
  have hAU := alpha_two_add_u_le_ten S hq hconc hk
  have hAp := apery_macaulay_bounds S hq hconc
  have hCum := cumulative_macaulay_bounds S hq hconc
  have ha3 : S.alpha 3 = u S + (v S - ov3 S) := by
    rw [alpha_three_eq hq hconc]
    have := Depth4Concentrated.ov3_le_v S
    omega
  have ha4 : S.alpha 4 = w S + (z S - ov4 S) := by
    rw [alpha_four_eq hq hconc]
    have := Depth4Concentrated.ov4_le_z S
    omega
  have hd0 := defect_nonneg S hq hconc hk
  have hW := W0_formula S hq hconc hk
  have hd9 : 70 + 6 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) -
      4 * (S.alpha 4 : ℤ) ≤ 9 := by
    have hrho : (0 : ℤ) ≤ S.rho := by positivity
    linarith
  have hov3u := Section5.ov3_le_u S
  have hov3v := Depth4Concentrated.ov3_le_v S
  have hov4w := Section5.ov4_le_w S
  have hov4z := Depth4Concentrated.ov4_le_z S
  have ha10 : S.alpha 2 ≤ 10 := by omega
  have hVWr2 : v S + w S ≤ r2 (S.alpha 2 + u S) := by
    rw [r2_eq hAU, macRaise2_eq_macaulayRaise]
    exact hAp.1
  have hVW20 : v S + w S ≤ 20 := le_trans hVWr2 (r2_le_twenty hAU)
  have hr20 : v S - ov3 S ≤ 20 := by omega
  have hf : Feasible (S.alpha 2) (u S) (v S) (w S) (z S) (ov3 S) (ov4 S) := by
    rw [ha3, ha4] at hd0 hd9
    refine ⟨hAU, hVWr2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r3_eq hVW20, macRaise3_eq_macaulayRaise]
      exact hAp.2
    · rw [r2_eq ha10, macRaise2_eq_macaulayRaise]
      exact hCum.1
    · rw [r3_eq hr20, macRaise3_eq_macaulayRaise]
      exact hCum.2
    · simpa [defect, add_assoc] using hd0
    · simpa [defect, add_assoc] using hd9
  rw [ha3, ha4]
  exact signature_of_feasible hov3u hov3v hov4w hov4z hf

/-- `K = 4` in the paper's `Delta` notation is five left primitives. -/
lemma pleft_card_five_of_delta (S : NS) (hconc : S.Pleft = firstLevelPrims S)
    (hK : (Delta S).card = 4) : S.Pleft.card = 5 := by
  rw [Pleft_card_eq_Delta_card_add_one S hconc, hK]

/-- Conversely, five left primitives give `|Delta| = 4`. -/
lemma delta_card_four (S : NS) (hconc : S.Pleft = firstLevelPrims S)
    (hk : S.Pleft.card = 5) : (Delta S).card = 4 := by
  have h := Pleft_card_eq_Delta_card_add_one S hconc
  omega

/-- The numerical conclusion of `prop:cleanregion` needed by the `K = 4` results. -/
def CleanNumerics (S : NS) : Prop :=
  S.alpha 2 = 0 ∧ S.alpha 3 = u S ∧ S.alpha 4 = w S ∧
    u S ≤ 10 ∧ w S ≤ r2 (u S)

/-- The clean near-miss arithmetic in `cor:K4near`. -/
theorem near_arithmetic {rho U W : ℕ} (hU : U ≤ 10) (hW : W ≤ r2 U) :
    60 + (U : ℤ) - 4 * (W : ℤ) + (rho : ℤ) < 0 ↔
      U = 10 ∧ (W = 18 ∨ W = 19 ∨ W = 20) ∧
        (rho : ℤ) < 4 * (W : ℤ) - 70 := by
  have hW20 : W ≤ 20 := le_trans hW (r2_le_twenty hU)
  interval_cases U <;> norm_num [r2] at hW ⊢ <;> omega

/-- `thm:K4clean`, with the general clean-region proposition isolated as `hN`. -/
theorem thm_K4clean_of_cleanregion (S : NS) (hclean : CleanQ4 S)
    (hK : (Delta S).card = 4) (hN : CleanNumerics S) :
    S.alpha 2 = 0 ∧ S.alpha 3 = u S ∧ u S ≤ 10 ∧
      S.alpha 4 = w S ∧ w S ≤ Macaulay.macaulayRaise 2 (u S) ∧
      S.W0 = 60 + (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) := by
  rcases hN with ⟨ha2, ha3, ha4, hU, hW⟩
  have hq := hclean.1.1
  have hconc := hclean.1.2
  have hk := pleft_card_five_of_delta S hconc hK
  have hW0 := W0_formula S hq hconc hk
  rw [ha2, ha3, ha4] at hW0
  norm_num at hW0
  have hW' : w S ≤ Macaulay.macaulayRaise 2 (u S) := by
    rw [← macRaise2_eq_macaulayRaise, ← r2_eq hU]
    exact hW
  exact ⟨ha2, ha3, hU, ha4, hW', by linarith⟩

/-- `cor:K4near`, conditional only on the general clean-region numerical input. -/
theorem cor_K4near_of_cleanregion (S : NS) (hclean : CleanQ4 S)
    (hK : (Delta S).card = 4) (hN : CleanNumerics S) :
    S.W0 < 0 ↔ S.alpha 2 = 0 ∧ S.alpha 3 = 10 ∧
      (S.alpha 4 = 18 ∨ S.alpha 4 = 19 ∨ S.alpha 4 = 20) ∧
      (S.rho : ℤ) < 4 * (S.alpha 4 : ℤ) - 70 := by
  rcases hN with ⟨ha2, ha3, ha4, hU, hW⟩
  have hW0 := W0_formula S hclean.1.1 hclean.1.2
    (pleft_card_five_of_delta S hclean.1.2 hK)
  rw [ha2, ha3, ha4] at hW0
  norm_num at hW0
  rw [hW0]
  have har := near_arithmetic (rho := S.rho) hU hW
  rw [← ha3, ← ha4] at har
  constructor
  · intro h
    have h' : 60 + (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) < 0 := by
      rw [ha3, ha4]
      linarith
    exact ⟨ha2, har.mp h'⟩
  · rintro ⟨-, hh⟩
    have h' := har.mpr hh
    rw [ha3, ha4] at h'
    linarith

/-- The first Apéry level has four elements when `K = 4`. -/
lemma alpha_one_four (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    S.alpha 1 = 4 := by
  rw [alpha_one_eq_Delta_card S hq hconc, delta_card_four S hconc hk]

/-- At `K = 4`, `|L| = 16 + 2 α₂ + α₃`. -/
lemma L_card_formula (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    S.L.card = 16 + 2 * S.alpha 2 + S.alpha 3 := by
  have h45 := Paper9.prop_45 S (by rw [hq]; norm_num : 2 ≤ S.q)
  rw [hq] at h45
  have ha0 := GeneralQ4Reductions.alpha_zero_ns S (by omega)
  have ha1 := alpha_one_four S hq hconc hk
  rw [h45.2.1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [ha0, ha1]
  omega

/-- At `K = 4`, `d₄ = 5 + α₂ + α₃ + α₄`. -/
lemma dq_formula (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    S.dq = 5 + S.alpha 2 + S.alpha 3 + S.alpha 4 := by
  have h45 := Paper9.prop_45 S (by rw [hq]; norm_num : 2 ≤ S.q)
  rw [hq] at h45
  have ha0 := GeneralQ4Reductions.alpha_zero_ns S (by omega)
  have ha1 := alpha_one_four S hq hconc hk
  rw [h45.1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [ha0, ha1]

/-- The exact Wilf formula for any concentrated `K = 4` semigroup. -/
lemma W_formula (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) :
    S.W = 60 + (S.rho : ℤ) + 6 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) -
      4 * (S.alpha 4 : ℤ) +
      ((S.mult : ℤ) - (5 + (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) +
        (S.alpha 4 : ℤ))) *
        (12 + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ)) := by
  have hW0 := W0_formula S hq hconc hk
  have hW := Paper9.prop_22 S
  rw [hq, L_card_formula S hq hconc hk] at hW
  have hpadd := S.p_q_add_dq
  rw [hq] at hpadd
  have hpZ : (S.p 4 : ℤ) = (S.mult : ℤ) - (S.dq : ℤ) := by
    have hpaddZ : (S.p 4 : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
      exact_mod_cast hpadd
    linarith
  rw [hpZ, dq_formula S hq hconc hk, hW0] at hW
  rw [hW]
  push_cast
  ring

/-- The exact identities in a clean `K = 4` near-miss. -/
theorem cor_K4near_identities (S : NS) (hclean : CleanQ4 S)
    (hK : (Delta S).card = 4) (hN : CleanNumerics S) (hneg : S.W0 < 0) :
    S.L.card = 26 ∧ S.dq = 15 + S.alpha 4 ∧
      S.p 4 = S.mult - 15 - S.alpha 4 ∧
      S.W0 = 70 - 4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) ∧
      S.W = 70 - 4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) +
        22 * ((S.mult : ℤ) - 15 - (S.alpha 4 : ℤ)) := by
  have hn := (cor_K4near_of_cleanregion S hclean hK hN).mp hneg
  rcases hn with ⟨ha2, ha3, hw, hrho⟩
  have hq := hclean.1.1
  have hconc := hclean.1.2
  have hk := pleft_card_five_of_delta S hconc hK
  have hL := L_card_formula S hq hconc hk
  rw [ha2, ha3] at hL
  norm_num at hL
  have hd := dq_formula S hq hconc hk
  rw [ha2, ha3] at hd
  have hd' : S.dq = 15 + S.alpha 4 := by omega
  have hpadd := S.p_q_add_dq
  rw [hq, hd'] at hpadd
  have hp : S.p 4 = S.mult - 15 - S.alpha 4 := by omega
  have hW0 := W0_formula S hq hconc hk
  rw [ha2, ha3] at hW0
  have hW0' : S.W0 = 70 - 4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) := by
    norm_num at hW0 ⊢
    linarith
  have hW := W_formula S hq hconc hk
  rw [ha2, ha3] at hW
  refine ⟨hL, hd', hp, hW0', ?_⟩
  rw [hW]
  push_cast
  ring

/-- The clean `m ≤ 54` box excludes every clean near-miss in that range. -/
theorem clean_W0_nonneg_of_box (hbox : K4CleanBoxCheck) (S : NS)
    (hclean : CleanQ4 S) (hK : (Delta S).card = 4) (hm : S.mult ≤ 54) :
    0 ≤ S.W0 := by
  have hvalid := concentratedQ4_validData S hclean.1.1 hclean.1.2
  have hdata := (cleanQ4_iff_dataClean hclean.1).mp hclean
  have hb := hbox S.mult S.rho (Delta S) hvalid hK hdata hm
  have heq : S = cleanNSOfData S.mult S.rho (Delta S) hvalid := by
    simpa [cleanNSOfData] using concentratedQ4_eq_cleanNS S hclean.1.1 hclean.1.2
  rw [← heq] at hb
  exact hb

/-- Nonnegative `W₀` implies nonnegative Wilf number in the `K = 4` case. -/
theorem wilf_nonneg_of_W0_nonneg (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5)
    (h0 : 0 ≤ S.W0) : 0 ≤ S.W := by
  have hW := Paper9.prop_22 S
  rw [hq, L_card_formula S hq hconc hk] at hW
  have hnat : 4 ≤ 16 + 2 * S.alpha 2 + S.alpha 3 := by omega
  have hnatZ : (4 : ℤ) ≤ ((16 + 2 * S.alpha 2 + S.alpha 3 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  have hp : (0 : ℤ) ≤ S.p 4 := by positivity
  have hprod : 0 ≤ (S.p 4 : ℤ) *
      (((16 + 2 * S.alpha 2 + S.alpha 3 : ℕ) : ℤ) - 4) :=
    mul_nonneg hp (by linarith)
  rw [hW]
  exact add_nonneg h0 hprod

/-- Each of the six signatures has strictly positive Wilf number for `m ≥ 37`. -/
theorem wilf_pos_of_signature (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5)
    (hm : 37 ≤ S.mult) (hsig : Signature (S.alpha 2) (S.alpha 3) (S.alpha 4)) :
    0 < S.W := by
  have hform := W_formula S hq hconc hk
  have hmZ : (37 : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast hm
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  rcases hsig with ⟨ha2, ha3, ha4⟩ | ⟨ha2, ha3, ha4⟩ | ⟨ha2, ha3, ha4⟩ |
    ⟨ha2, ha3, ha4⟩ | ⟨ha2, ha3, ha4⟩ | ⟨ha2, ha3, ha4⟩
  all_goals
    rw [ha2, ha3, ha4] at hform
    norm_num at hform
    rw [hform]
    nlinarith

/-- The large-`m` part of `thm:K4all`, without any finite-box input. -/
theorem thm_K4all_large (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5)
    (hm : 37 ≤ S.mult) : 0 ≤ S.W := by
  by_cases h0 : 0 ≤ S.W0
  · exact wilf_nonneg_of_W0_nonneg S hq hconc hk h0
  · have hneg : S.W0 < 0 := lt_of_not_ge h0
    exact le_of_lt (wilf_pos_of_signature S hq hconc hk hm
      (thm_K4all_signatures S hq hconc hk hneg))

/-- Every concentrated `K = 4` semigroup is its valid-data model realization. -/
lemma eq_cleanNSOfData (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S = cleanNSOfData S.mult S.rho (Delta S)
      (concentratedQ4_validData S hq hconc) := by
  simpa [cleanNSOfData] using concentratedQ4_eq_cleanNS S hq hconc

/-- `thm:K4all`'s Wilf conclusion with the explicit `m ≤ 36` check as input. -/
theorem thm_K4all_of_box (hbox : K4AllBoxCheck) (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5) : 0 ≤ S.W := by
  by_cases hm : 37 ≤ S.mult
  · exact thm_K4all_large S hq hconc hk hm
  · have hvalid := concentratedQ4_validData S hq hconc
    have hb := hbox S.mult S.rho (Delta S) hvalid (delta_card_four S hconc hk)
      (by omega : S.mult ≤ 36)
    have heq := eq_cleanNSOfData S hq hconc
    rw [← heq] at hb
    exact hb.2

/-- `cor:K4cleanWilf` follows from the clean bounds and the all-`K4` box. -/
theorem cor_K4cleanWilf_of_box (hbox : K4AllBoxCheck) (S : NS)
    (hclean : CleanQ4 S) (hK : (Delta S).card = 4) (hN : CleanNumerics S) :
    (37 ≤ S.mult → 0 < S.W) ∧ 0 ≤ S.W := by
  rcases hN with ⟨ha2, ha3, ha4, hU, hW⟩
  have hW20 : w S ≤ 20 := le_trans hW (r2_le_twenty hU)
  have hq := hclean.1.1
  have hconc := hclean.1.2
  have hk := pleft_card_five_of_delta S hconc hK
  constructor
  · intro hm
    by_cases h0 : 0 ≤ S.W0
    · have hW22 := Paper9.prop_22 S
      rw [hq, L_card_formula S hq hconc hk, ha2, ha3] at hW22
      have hdq := dq_formula S hq hconc hk
      have hdqle : S.dq ≤ 35 := by rw [hdq, ha2, ha3, ha4]; omega
      have hpadd := S.p_q_add_dq
      rw [hq] at hpadd
      have hpposNat : 0 < S.p 4 := by omega
      have hppos : (0 : ℤ) < S.p 4 := by exact_mod_cast hpposNat
      have hfactor : (0 : ℤ) < ((16 + 2 * 0 + u S : ℕ) : ℤ) - 4 := by
        norm_num
        omega
      have hprod := mul_pos hppos hfactor
      rw [hW22]
      norm_num at hprod ⊢
      linarith
    · exact wilf_pos_of_signature S hq hconc hk hm
        (thm_K4all_signatures S hq hconc hk (lt_of_not_ge h0))
  · exact thm_K4all_of_box hbox S hq hconc hk

end K4
end Paper10
end NumericalSemigroup

