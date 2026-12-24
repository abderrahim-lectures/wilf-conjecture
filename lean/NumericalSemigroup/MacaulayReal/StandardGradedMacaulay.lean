import NumericalSemigroup.MacaulayReal.MacaulayRaise
import NumericalSemigroup.HilbertBand
import NumericalSemigroup.MacaulayReal.Condensed

/-!
# Macaulay's theorem for Hilbert functions of standard graded quotients

For a field `K`, `s` variables and homogeneous subspaces
`I d ≤ V K s d = (MonD s d →₀ K)` closed under multiplication by variables,
the Hilbert function `h d = finrank K (V K s d ⧸ I d)` satisfies the integer
Macaulay inequality `h (i+1) ≤ h i ^<i>` for `i ≥ 1`, provided `h 0 ≥ 1`.

This yields `MacaulayReal.IntegerMacaulay h`, and hence Eliahou's condensed
Macaulay Theorem 5.10 and binomial normal forms for such Hilbert functions.
-/

namespace NumericalSemigroup.Macaulay

open scoped BigOperators

/-- Integer Macaulay for the Hilbert function of a graded quotient presented by
homogeneous subspaces closed under multiplication by variables. -/
theorem integerMacaulay_of_gradedQuotient
    {K : Type*} [Field K] {s : ℕ}
    (I : ∀ d, Submodule K (NumericalSemigroup.HilbertBand.V K s d))
    (hI : ∀ d (i : Fin s) (f : NumericalSemigroup.HilbertBand.V K s d),
      f ∈ I d → NumericalSemigroup.HilbertBand.mulVar K s d i f ∈ I (d + 1))
    (h0 : 1 ≤ Module.finrank K (NumericalSemigroup.HilbertBand.V K s 0 ⧸ I 0)) :
    MacaulayReal.IntegerMacaulay
      (fun d => Module.finrank K (NumericalSemigroup.HilbertBand.V K s d ⧸ I d)) := by
  classical
  refine ⟨h0, ?_⟩
  intro i hi
  -- degree condition on the standard monomials in degree i+1
  have hdeg : ∀ a ∈ (NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).image
      NumericalSemigroup.HilbertBand.MonD.val,
      NumericalSemigroup.LocalLYM.deg a = i + 1 := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
    exact a0.2
  have hshadow := card_divShadow_ge_kmShadow (s := s) (d := i + 1)
    ((NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).image
      NumericalSemigroup.HilbertBand.MonD.val) hdeg
  have himg_card : ((NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).image
      NumericalSemigroup.HilbertBand.MonD.val).card =
      (NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact NumericalSemigroup.HilbertBand.MonD.ext hxy
  have himg_card_i : ((NumericalSemigroup.HilbertBand.stdSet s i I).image
      NumericalSemigroup.HilbertBand.MonD.val).card =
      (NumericalSemigroup.HilbertBand.stdSet s i I).card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact NumericalSemigroup.HilbertBand.MonD.ext hxy
  have hsub := NumericalSemigroup.HilbertBand.divShadow_stdSet_subset
    (K := K) s i I hI
  have hcard_le : (NumericalSemigroup.LocalLYM.divShadow
      ((NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).image
        NumericalSemigroup.HilbertBand.MonD.val)).card ≤
      (NumericalSemigroup.HilbertBand.stdSet s i I).card := by
    have h := Finset.card_le_card hsub
    rwa [himg_card_i] at h
  have hstd1 := NumericalSemigroup.HilbertBand.card_stdSet_eq_finrank (K := K) s (i + 1) I
  have hstd0 := NumericalSemigroup.HilbertBand.card_stdSet_eq_finrank (K := K) s i I
  have hkm : kmShadow (i + 1)
      (Module.finrank K (NumericalSemigroup.HilbertBand.V K s (i + 1) ⧸ I (i + 1))) ≤
      Module.finrank K (NumericalSemigroup.HilbertBand.V K s i ⧸ I i) := by
    calc kmShadow (i + 1)
          (Module.finrank K (NumericalSemigroup.HilbertBand.V K s (i + 1) ⧸ I (i + 1)))
        = kmShadow (i + 1) (NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).card := by
            rw [hstd1]
      _ = kmShadow (i + 1) (((NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).image
            NumericalSemigroup.HilbertBand.MonD.val)).card := by
            rw [himg_card]
      _ ≤ (NumericalSemigroup.LocalLYM.divShadow
            ((NumericalSemigroup.HilbertBand.stdSet s (i + 1) I).image
              NumericalSemigroup.HilbertBand.MonD.val)).card := hshadow
      _ ≤ (NumericalSemigroup.HilbertBand.stdSet s i I).card := hcard_le
      _ = Module.finrank K (NumericalSemigroup.HilbertBand.V K s i ⧸ I i) := by
            rw [hstd0]
  exact (kmShadow_le_iff_le_macaulayRaise i hi
    (Module.finrank K (NumericalSemigroup.HilbertBand.V K s i ⧸ I i))
    (Module.finrank K (NumericalSemigroup.HilbertBand.V K s (i + 1) ⧸ I (i + 1)))).mp hkm

/-- Condensed Macaulay (Theorem 5.10) for the Hilbert function of a graded quotient. -/
theorem condensedMacaulay_of_gradedQuotient
    {K : Type*} [Field K] {s : ℕ}
    (I : ∀ d, Submodule K (NumericalSemigroup.HilbertBand.V K s d))
    (hI : ∀ d (i : Fin s) (f : NumericalSemigroup.HilbertBand.V K s d),
      f ∈ I d → NumericalSemigroup.HilbertBand.mulVar K s d i f ∈ I (d + 1))
    (h0 : 1 ≤ Module.finrank K (NumericalSemigroup.HilbertBand.V K s 0 ⧸ I 0)) :
    GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (Module.finrank K
        (NumericalSemigroup.HilbertBand.V K s r ⧸ I r) : ℝ)) :=
  MacaulayReal.condensedMacaulay_of_integerMacaulay
    (integerMacaulay_of_gradedQuotient I hI h0)

/-- Full condensed package (Theorem 5.10 plus Lemma 5.6 normal forms) for the
Hilbert function of a graded quotient. -/
theorem condensed_package_of_gradedQuotient
    {K : Type*} [Field K] {s : ℕ}
    (I : ∀ d, Submodule K (NumericalSemigroup.HilbertBand.V K s d))
    (hI : ∀ d (i : Fin s) (f : NumericalSemigroup.HilbertBand.V K s d),
      f ∈ I d → NumericalSemigroup.HilbertBand.mulVar K s d i f ∈ I (d + 1))
    (h0 : 1 ≤ Module.finrank K (NumericalSemigroup.HilbertBand.V K s 0 ⧸ I 0)) :
    GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (Module.finrank K
          (NumericalSemigroup.HilbertBand.V K s r ⧸ I r) : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (Module.finrank K
          (NumericalSemigroup.HilbertBand.V K s r ⧸ I r) : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_of_gradedQuotient I hI h0)


/-- Predicate: `h` is the Hilbert function of a standard graded algebra over a
field, generated in degree 1 by `s` elements (presented as a quotient of the
free graded algebra by homogeneous subspaces closed under multiplication by
variables). -/
def IsStandardGradedHilbertFunction (h : ℕ → ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (s : ℕ)
    (I : ∀ d, Submodule K (NumericalSemigroup.HilbertBand.V K s d)),
    (∀ d (i : Fin s) (f : NumericalSemigroup.HilbertBand.V K s d),
      f ∈ I d → NumericalSemigroup.HilbertBand.mulVar K s d i f ∈ I (d + 1)) ∧
    (1 ≤ Module.finrank K (NumericalSemigroup.HilbertBand.V K s 0 ⧸ I 0)) ∧
    (∀ d, h d = Module.finrank K
      (NumericalSemigroup.HilbertBand.V K s d ⧸ I d))

/-- **Theorem 5.5 (integer Macaulay)** for Hilbert functions of standard graded
algebras over a field generated in degree 1. -/
theorem integerMacaulay_of_standardGraded {h : ℕ → ℕ}
    (hh : IsStandardGradedHilbertFunction h) : MacaulayReal.IntegerMacaulay h := by
  rcases hh with ⟨K, hK, s, I, hI, h0, hEq⟩
  letI : Field K := hK
  have hM := integerMacaulay_of_gradedQuotient I hI h0
  refine ⟨?_, ?_⟩
  · rw [hEq 0]; exact h0
  · intro i hi
    have := hM.macaulay i hi
    rwa [← hEq i, ← hEq (i + 1)] at this

/-- Condensed Macaulay (Theorem 5.10) for any standard graded Hilbert function. -/
theorem condensedMacaulay_of_standardGraded {h : ℕ → ℕ}
    (hh : IsStandardGradedHilbertFunction h) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun r => (h r : ℝ)) :=
  MacaulayReal.condensedMacaulay_of_integerMacaulay
    (integerMacaulay_of_standardGraded hh)

/-- Full condensed package for any standard graded Hilbert function. -/
theorem condensed_package_of_standardGraded {h : ℕ → ℕ}
    (hh : IsStandardGradedHilbertFunction h) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun r => (h r : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms (fun r => (h r : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_of_standardGraded hh)

end NumericalSemigroup.Macaulay

