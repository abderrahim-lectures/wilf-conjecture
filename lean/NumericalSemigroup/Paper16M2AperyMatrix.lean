import NumericalSemigroup.Paper16M2AperyMobius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The inverse zeta matrix of the Apéry poset -/

namespace NumericalSemigroup.NS

open Finset IncidenceAlgebra

/-- `Q(S)` is finite: its elements are bounded by `c+m`. -/
noncomputable instance (S : NS) : Fintype (QPoint S) := by
  classical
  apply Fintype.ofInjective
    (fun x : QPoint S =>
      (⟨x.1.1, S.apery_lt_conductor_add_mult ((S.mem_apery).1 x.2.1)⟩ :
        Fin (S.conductor + S.mult)))
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact Fin.ext_iff.mp hxy

/-- The matrix associated to an element of an incidence algebra. -/
def incidenceMatrix {𝕜 α : Type*} [Zero 𝕜] [LE α]
    (f : IncidenceAlgebra 𝕜 α) : Matrix α α 𝕜 := fun a b => f a b

lemma incidenceMatrix_mul {𝕜 α : Type*} [Ring 𝕜]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Fintype α]
    (f g : IncidenceAlgebra 𝕜 α) :
    incidenceMatrix (f * g) = incidenceMatrix f * incidenceMatrix g := by
  classical
  ext a b
  simp only [incidenceMatrix]
  rw [Matrix.mul_apply, IncidenceAlgebra.mul_apply]
  apply sum_subset (subset_univ (Icc a b))
  intro x _ hx
  by_cases hax : a ≤ x
  · by_cases hxb : x ≤ b
    · exact False.elim (hx (mem_Icc.mpr ⟨hax, hxb⟩))
    · rw [apply_eq_zero_of_not_le hxb g, mul_zero]
  · rw [apply_eq_zero_of_not_le hax f, zero_mul]

lemma incidenceMatrix_one {𝕜 α : Type*} [Ring 𝕜]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Fintype α] :
    incidenceMatrix (1 : IncidenceAlgebra 𝕜 α) = (1 : Matrix α α 𝕜) := by
  classical
  ext a b
  by_cases h : a = b
  · subst b; simp [incidenceMatrix]
  · simp [incidenceMatrix, h]

/-- The zeta matrix of `Q(S)`. -/
noncomputable def zetaMatrix (S : NS) : Matrix (QPoint S) (QPoint S) ℤ :=
  incidenceMatrix (zeta ℤ)

/-- The difference Möbius matrix.  The explicit support condition is necessary
for a matrix over `ℕ`: without it, truncated subtraction would make every
reversed pair look like the diagonal. -/
noncomputable def diffMuMatrix (S : NS) : Matrix (QPoint S) (QPoint S) ℤ :=
  fun x y => if x ≤ y then muS S (y.1.1 - x.1.1) else 0

lemma diffMuMatrix_eq_mu (S : NS) :
    diffMuMatrix S = incidenceMatrix (mu ℤ : IncidenceAlgebra ℤ (QPoint S)) := by
  classical
  ext x y
  by_cases h : x ≤ y
  · simp only [diffMuMatrix, incidenceMatrix, if_pos h]
    exact (mu_QPoint S x y h).symm
  · simp only [diffMuMatrix, incidenceMatrix, if_neg h]
    exact ((mu ℤ : IncidenceAlgebra ℤ (QPoint S)).eq_zero_of_not_le' h).symm

lemma zetaMatrix_mul_diffMuMatrix (S : NS) : zetaMatrix S * diffMuMatrix S = 1 := by
  classical
  rw [diffMuMatrix_eq_mu, zetaMatrix, ← incidenceMatrix_mul, zeta_mul_mu,
    incidenceMatrix_one]

lemma diffMuMatrix_mul_zetaMatrix (S : NS) : diffMuMatrix S * zetaMatrix S = 1 := by
  classical
  rw [diffMuMatrix_eq_mu, zetaMatrix, ← incidenceMatrix_mul, mu_mul_zeta,
    incidenceMatrix_one]

/-- **Paper 16, Theorem `thm:submatrix`.** -/
theorem zetaMatrix_inv (S : NS) : (zetaMatrix S)⁻¹ = diffMuMatrix S :=
  Matrix.inv_eq_left_inv (diffMuMatrix_mul_zetaMatrix S)

theorem zetaMatrix_inv_apply (S : NS) (x y : QPoint S) :
    (zetaMatrix S)⁻¹ x y = if x ≤ y then muS S (y.1.1 - x.1.1) else 0 := by
  rw [zetaMatrix_inv]
  rfl

theorem zetaMatrix_inv_apply_of_le (S : NS) {x y : QPoint S} (hxy : x ≤ y) :
    (zetaMatrix S)⁻¹ x y = muS S (y.1.1 - x.1.1) := by
  rw [zetaMatrix_inv_apply, if_pos hxy]

end NumericalSemigroup.NS
