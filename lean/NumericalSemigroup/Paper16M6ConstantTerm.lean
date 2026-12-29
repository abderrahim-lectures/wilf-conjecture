import NumericalSemigroup.Paper16M6Unitary

open scoped BigOperators PowerSeries LaurentSeries

namespace NumericalSemigroup
namespace Paper16
namespace Unitary

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The constant term of a Laurent series. -/
def constantTerm (f : ℚ⸨X⸩) : ℚ := f.coeff 0

/-- `A_S(z⁻¹)` as a finite Laurent series. -/
def aperyInversePolynomial (S : NS) : ℚ⸨X⸩ :=
  ∑ w ∈ S.apery, HahnSeries.single (-(w : ℤ)) (1 : ℚ)

/-- Multiplying by `A_S(z⁻¹)` and taking the constant term picks out exactly
the coefficients in Apéry degrees. -/
theorem constantTerm_mul_aperyInversePolynomial (S : NS) (F : ℚ⟦X⟧) :
    constantTerm ((F : ℚ⸨X⸩) * aperyInversePolynomial S) =
      ∑ w ∈ S.apery, PowerSeries.coeff w F := by
  unfold constantTerm aperyInversePolynomial
  rw [Finset.mul_sum, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have heq : (0 : ℤ) = (w : ℤ) + (-(w : ℤ)) := by ring
  rw [heq, HahnSeries.coeff_mul_single_add,
    LaurentSeries.coeff_coe_powerSeries]
  simp

/-- The reduced Möbius value, written with the finite carrier `Q = Ap \ {0}`. -/
def reducedMu (S : NS) : ℤ :=
  -1 - ∑ w ∈ S.apery.erase 0, muS S w

lemma reducedMu_eq_neg_sum_apery (S : NS) :
    reducedMu S = -∑ w ∈ S.apery, muS S w := by
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsum := Finset.sum_erase_add S.apery (fun w => muS S w) h0
  rw [muS_zero] at hsum
  unfold reducedMu
  rw [← hsum]
  ring

/-- **Theorem `thm:constantterm`.**  The reduced Möbius value is both the
negative Apéry Möbius sum and the negative constant term of
`F_S(z) A_S(z⁻¹)`. -/
theorem thm_constantterm (S : NS) :
    reducedMu S = -∑ w ∈ S.apery, muS S w ∧
    (reducedMu S : ℚ) =
      -constantTerm (((hilbertSeries S)⁻¹ : ℚ⟦X⟧) * aperyInversePolynomial S) := by
  refine ⟨reducedMu_eq_neg_sum_apery S, ?_⟩
  rw [constantTerm_mul_aperyInversePolynomial]
  simp_rw [coeff_inverseHilbertSeries]
  exact_mod_cast reducedMu_eq_neg_sum_apery S

end
end Unitary
end Paper16
end NumericalSemigroup
