import NumericalSemigroup.MacaulayReal.Condensed
import NumericalSemigroup.GeneralQ4

/-!
# Instantiations of the condensed Macaulay interfaces

* Wrappers for the three consequences (2.1)-(2.3) of the q=4 proof.
* The concentrated Theorem C conditional only on integer Macaulay
  inequalities for the three explicit quotient Hilbert functions.
-/

set_option maxHeartbeats 1000000

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose CondensedMacaulay BinomialNormalForms)

/-- Consequence (2.1): `h_2 ≤ C(h_1 + 1, 2)`. -/
theorem consequence_2_1 {h : ℕ → ℕ} (hM : IntegerMacaulay h) :
    h 2 ≤ Nat.choose (h 1 + 1) 2 := by
  have hMc := condensedMacaulay_of_integerMacaulay hM
  have hN := binomialNormalForms_of_nonneg (h := fun r => (h r : ℝ)) (fun r => by positivity)
  have h1 := hMc
  have hbound := GeneralQ4Infrastructure.degree_two_upper hMc (by positivity)
  -- hbound : (h 2 : ℝ) ≤ realChoose ((h 1 : ℝ) + 1) 2
  have hcast : realChoose ((h 1 : ℝ) + 1) 2 = ((Nat.choose (h 1 + 1) 2 : ℕ) : ℝ) := by
    rw [natCast_choose_eq_realChoose]
    push_cast
    ring
  rw [hcast] at hbound
  exact_mod_cast hbound

/-- Consequence (2.2): `3 h_3 ≤ (h_1 + 2) h_2`. -/
theorem consequence_2_2 {h : ℕ → ℕ} (hM : IntegerMacaulay h) :
    3 * h 3 ≤ (h 1 + 2) * h 2 :=
  GeneralQ4Infrastructure.three_mul_le_nat h
    (condensedMacaulay_of_integerMacaulay hM)
    (binomialNormalForms_of_nonneg (fun r => by positivity))

/-- Consequence (2.3): `4 h_4 ≤ (h_1 + 1)(h_2 + h_3)` when `h_1 ≥ 1`. -/
theorem consequence_2_3 {h : ℕ → ℕ} (hM : IntegerMacaulay h) (hh1 : 1 ≤ h 1) :
    4 * h 4 ≤ (h 1 + 1) * (h 2 + h 3) :=
  GeneralQ4Infrastructure.four_mul_le_nat h
    (condensedMacaulay_of_integerMacaulay hM)
    (binomialNormalForms_of_nonneg (fun r => by positivity)) hh1

/-- Band inequality at degree `d`: `d h_d ≤ (h_1 + d - 1) h_{d-1}`. -/
theorem band_inequality {h : ℕ → ℕ} (hM : IntegerMacaulay h) :
    ∀ d : ℕ, 1 ≤ d → d * h d ≤ (h 1 + (d - 1)) * h (d - 1) :=
  band_of_integerMacaulay hM

end MacaulayReal

namespace GeneralQ4Infrastructure

open NumericalSemigroup
open NumericalSemigroup.Section5

/-- Concentrated Theorem C numerical interface from integer Macaulay for the
three explicit quotient sequences `(1,k-1,α₂,v,z)`,
`(1,k-1,α₂+u,v+w,z)`, `(1,k-1,α₂,v-ov₃,z-ov₄)`. -/
theorem macaulayBoundsFor_of_integerMacaulay (S : NS) (hk : 4 ≤ S.Pleft.card)
    (M1 : MacaulayReal.IntegerMacaulay (lemmaOneH S))
    (M2 : MacaulayReal.IntegerMacaulay (lemmaTwoH S))
    (M3 : MacaulayReal.IntegerMacaulay (lemmaThreeH S)) :
    NumericalSemigroup.Section5.MacaulayBoundsFor S :=
  macaulayBoundsFor_of_condensed S hk
    (MacaulayReal.condensedMacaulay_of_integerMacaulay M1)
    (MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity))
    (MacaulayReal.condensedMacaulay_of_integerMacaulay M2)
    (MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity))
    (MacaulayReal.condensedMacaulay_of_integerMacaulay M3)
    (MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity))

/-- Concentrated Theorem C with only the integer Macaulay inequalities assumed. -/
theorem theorem_C_of_integerMacaulay (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card)
    (M1 : MacaulayReal.IntegerMacaulay (lemmaOneH S))
    (M2 : MacaulayReal.IntegerMacaulay (lemmaTwoH S))
    (M3 : MacaulayReal.IntegerMacaulay (lemmaThreeH S)) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (R S.Pleft.card : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) :=
  theorem_C_of_condensed S hq hconc hk
    (MacaulayReal.condensedMacaulay_of_integerMacaulay M1)
    (MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity))
    (MacaulayReal.condensedMacaulay_of_integerMacaulay M2)
    (MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity))
    (MacaulayReal.condensedMacaulay_of_integerMacaulay M3)
    (MacaulayReal.binomialNormalForms_of_nonneg (fun r => by positivity))

end GeneralQ4Infrastructure

namespace NumericalSemigroup.GeneralQ4

open GeneralQ4Infrastructure

/-- Condensed Macaulay interfaces for the general-profile quotient Hilbert
function `H1Card` from integer Macaulay. -/
theorem condensedMacaulay_H1Card {S : NS} {A : Finset ℕ}
    (hM : MacaulayReal.IntegerMacaulay (H1Card S A)) :
    CondensedMacaulay (fun j => (H1Card S A j : ℝ)) :=
  MacaulayReal.condensedMacaulay_of_integerMacaulay hM

/-- Condensed Macaulay interfaces for the general-profile quotient Hilbert
function `H1'Card` from integer Macaulay. -/
theorem condensedMacaulay_H1'Card {S : NS} {A : Finset ℕ}
    (hM : MacaulayReal.IntegerMacaulay (H1'Card S A)) :
    CondensedMacaulay (fun j => (H1'Card S A j : ℝ)) :=
  MacaulayReal.condensedMacaulay_of_integerMacaulay hM

/-- Condensed Macaulay interfaces for the general-profile quotient Hilbert
function `H2Card` from integer Macaulay. -/
theorem condensedMacaulay_H2Card {S : NS} {A : Finset ℕ}
    (hM : MacaulayReal.IntegerMacaulay (H2Card S A)) :
    CondensedMacaulay (fun j => (H2Card S A j : ℝ)) :=
  MacaulayReal.condensedMacaulay_of_integerMacaulay hM

end NumericalSemigroup.GeneralQ4
