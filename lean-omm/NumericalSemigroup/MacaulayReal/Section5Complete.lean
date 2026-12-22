import NumericalSemigroup.MacaulayReal.StandardGradedMacaulay
import NumericalSemigroup.MacaulayReal.QuotientInstantiation
import NumericalSemigroup.MacaulayReal.GeneralQuotientInstantiation

/-!
# Section 5 of Eliahou (2018): complete formalization summary

This file records the end-to-end Section 5 chain now proved in Lean 4:
* Proposition 5.3 (binomial representations): `NumericalSemigroup.Macaulay`
  in `BinomRepBase.lean`.
* Lemma 5.6, Lemma 5.7, Proposition 5.8, Theorem 5.9: `MacaulayReal/*`.
* The numerical inequality Theorem 1 of Ábrego–Fernández-Merchant–Llano and
  the monomial shadow theorem (Eliahou's Theorem 5.5 combinatorial core):
  `kmShadow_add_ge_aux`, `card_mshadow_ge_kmShadow`,
  `card_divShadow_ge_kmShadow`.
* Integer Macaulay (Eliahou Theorem 5.5) for Hilbert functions of standard
  graded algebras generated in degree 1:
  `integerMacaulay_of_gradedQuotient`, `integerMacaulay_of_standardGraded`.
* Condensed Macaulay (Theorem 5.10) and binomial normal forms for those
  Hilbert functions: `condensedMacaulay_of_standardGraded`,
  `condensed_package_of_standardGraded`.
* Concrete quotient Hilbert functions: concentrated depth-four
  (`Q4Bands.integerMacaulay_lemmaOneH/TwoH/ThreeH`), general-profile
  depth-four (`GeneralQ4.integerMacaulay_H1Card/H1'Card/H2Card`), and
  depth-five bands (`Q5Bands.integerMacaulay_bandSurvivors`).
-/

namespace NumericalSemigroup.Macaulay

open scoped BigOperators

/-- Eliahou Theorem 5.5 (integer Macaulay) for any standard graded Hilbert
function. -/
theorem eliahou_theorem_5_5 {h : ℕ → ℕ}
    (hh : IsStandardGradedHilbertFunction h) : MacaulayReal.IntegerMacaulay h :=
  integerMacaulay_of_standardGraded hh

/-- Eliahou Theorem 5.10 (condensed Macaulay) plus Lemma 5.6 normal forms for
any standard graded Hilbert function. -/
theorem eliahou_theorem_5_10 {h : ℕ → ℕ}
    (hh : IsStandardGradedHilbertFunction h) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun r => (h r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms (fun r => (h r : ℝ)) :=
  condensed_package_of_standardGraded hh

/-- Band consequence of Theorems 5.5/5.10 for standard graded Hilbert
functions. -/
theorem eliahou_band_inequality {h : ℕ → ℕ}
    (hh : IsStandardGradedHilbertFunction h) :
    ∀ d : ℕ, 1 ≤ d → d * h d ≤ (h 1 + (d - 1)) * h (d - 1) :=
  MacaulayReal.band_of_integerMacaulay (integerMacaulay_of_standardGraded hh)

end NumericalSemigroup.Macaulay
