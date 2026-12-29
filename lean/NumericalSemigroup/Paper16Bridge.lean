import NumericalSemigroup.Paper16Structure
import NumericalSemigroup.Paper16M1FinitePoset
import NumericalSemigroup.Paper16M2AperyMatrix
import NumericalSemigroup.Paper16M2AperyHilbert
import NumericalSemigroup.Paper16M6Unitary

open scoped BigOperators PowerSeries
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Bridge between the two semigroup Möbius definitions -/

lemma muS_NS_eq (S : NS) (d : ℕ) : NS.muS S d = muS S d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d ∈ S
    · rw [NS.muS_of_mem (S := S) hd]
      by_cases hd0 : d = 0
      · subst d
        rw [muS_zero]
        have hself := IncidenceAlgebra.mu_self (𝕜 := ℤ) (α := NS.Elem S) (0 : NS.Elem S)
        have h0eq : (0 : NS.Elem S) = (⟨0, hd⟩ : NS.Elem S) := Subtype.ext rfl
        simpa [h0eq] using hself
      · have hne : (0 : NS.Elem S) ≠ (⟨d, hd⟩ : NS.Elem S) := by
          intro h
          have h' := congrArg Subtype.val h
          simp at h'
          exact hd0 h'.symm
        rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne]
        let T : Finset (NS.Elem S) :=
          Finset.Ico (0 : NS.Elem S) (⟨d, hd⟩ : NS.Elem S)
        let R : Finset ℕ := (Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S)
        have hT : T.image (fun z : NS.Elem S => z.1) = R := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
            have hz' := (@Finset.mem_Ico (NS.Elem S) _ _ (a := (0 : NS.Elem S))
              (b := (⟨d, hd⟩ : NS.Elem S)) (x := z)).mp hz
            have hne' : z ≠ (⟨d, hd⟩ : NS.Elem S) := hz'.2.ne
            have hle : z.1 ≤ d := NS.sLe_nat_le hz'.2.le
            have hlt : z.1 < d := lt_of_le_of_ne hle (fun h => hne' (Subtype.ext h))
            have hmem : z.1 ∈ S := z.2
            have hsub : d - z.1 ∈ S := (NS.sLe_iff (S := S) (x := z.1) (y := d)).mp hz'.2.le |>.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem, hsub⟩
          · intro hx
            have hx' := Finset.mem_filter.mp hx
            have hxlt : x < d := Finset.mem_range.mp hx'.1
            have hxS : x ∈ S := hx'.2.1
            have hdxS : d - x ∈ S := hx'.2.2
            let z : NS.Elem S := ⟨x, hxS⟩
            have hzT : z ∈ T := by
              apply (@Finset.mem_Ico (NS.Elem S) _ _ (a := (0 : NS.Elem S))
                (b := (⟨d, hd⟩ : NS.Elem S)) (x := z)).mpr
              refine ⟨NS.sLe_zero hxS, ?_⟩
              have hzle : z ≤ (⟨d, hd⟩ : NS.Elem S) :=
                (NS.sLe_iff (S := S) (x := x) (y := d)).mpr ⟨by omega, hdxS⟩
              have hzne : z ≠ (⟨d, hd⟩ : NS.Elem S) := by
                intro heq
                have hv : z.1 = d := congrArg Subtype.val heq
                have hzx : z.1 = x := rfl
                omega
              exact lt_of_le_of_ne hzle hzne
            exact Finset.mem_image.mpr ⟨z, hzT, rfl⟩
        have hsum : (∑ z ∈ T, NS.muS S z.1) = ∑ z ∈ R, muS S z := by
          have hinj : Set.InjOn (fun z : NS.Elem S => z.1) (T : Set (NS.Elem S)) := by
            intro a _ b _ h
            exact Subtype.ext h
          rw [← hT, Finset.sum_image hinj]
          apply Finset.sum_congr rfl
          intro z hz
          have hz' := (@Finset.mem_Ico (NS.Elem S) _ _ (a := (0 : NS.Elem S))
            (b := (⟨d, hd⟩ : NS.Elem S)) (x := z)).mp hz
          have hne' : z ≠ (⟨d, hd⟩ : NS.Elem S) := hz'.2.ne
          have hlt : z.1 < d := lt_of_le_of_ne (NS.sLe_nat_le hz'.2.le)
            (fun h => hne' (Subtype.ext h))
          exact ih z.1 hlt
        have hmu : (∑ z ∈ T, (IncidenceAlgebra.mu ℤ) (0 : NS.Elem S) z) =
            ∑ z ∈ T, NS.muS S z.1 := by
          apply Finset.sum_congr rfl
          intro z hz
          rcases z with ⟨a, ha⟩
          simpa using (NS.muS_of_mem (S := S) (d := a) ha).symm
        rw [hmu, hsum, muS_eq_neg_sum_range hd hd0]
    · rw [NS.muS_of_not_mem (S := S) hd, muS_of_not_mem hd]


/-! ## Theorem `thm:submatrix` -/

/-- The zeta matrix of `Q(S)` on the type `QType S`. -/
noncomputable def zetaMatrixQ (S : NS) : Matrix (QType S) (QType S) ℤ :=
  fun x y => if x ≤ y then 1 else 0

/-- The difference Möbius matrix on `QType S`. -/
noncomputable def diffMuMatrixQ (S : NS) : Matrix (QType S) (QType S) ℤ :=
  fun x y => if x ≤ y then muS S (y.1 - x.1) else 0

lemma zetaMatrixQ_mul_diff (S : NS) : zetaMatrixQ S * diffMuMatrixQ S = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  rw [Matrix.one_apply]
  have hterm : ∀ z : QType S,
      zetaMatrixQ S x z * diffMuMatrixQ S z y =
        if x ≤ z ∧ z ≤ y then muS S (y.1 - z.1) else 0 := by
    intro z
    unfold zetaMatrixQ diffMuMatrixQ
    by_cases hxz : x ≤ z <;> by_cases hzy : z ≤ y <;> simp [hxz, hzy]
  rw [Finset.sum_congr rfl (fun z _ => hterm z)]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter (fun z : QType S => x ≤ z ∧ z ≤ y)) =
      Finset.Icc x y := by
    ext z; simp [Finset.mem_Icc]
  rw [hset]
  have hm : ∀ z ∈ Finset.Icc x y, muS S (y.1 - z.1) = muQ S z y := by
    intro z hz
    have hzy : z ≤ y := (Finset.mem_Icc.mp hz).2
    exact (thm_mobius S z y hzy).symm
  rw [Finset.sum_congr rfl hm]
  rw [muQ_sum_Icc_left]

lemma diffMuMatrixQ_mul_zeta (S : NS) : diffMuMatrixQ S * zetaMatrixQ S = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  rw [Matrix.one_apply]
  have hterm : ∀ z : QType S,
      diffMuMatrixQ S x z * zetaMatrixQ S z y =
        if x ≤ z ∧ z ≤ y then muS S (z.1 - x.1) else 0 := by
    intro z
    unfold diffMuMatrixQ zetaMatrixQ
    by_cases hxz : x ≤ z <;> by_cases hzy : z ≤ y <;> simp [hxz, hzy]
  rw [Finset.sum_congr rfl (fun z _ => hterm z)]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter (fun z : QType S => x ≤ z ∧ z ≤ y)) =
      Finset.Icc x y := by
    ext z; simp [Finset.mem_Icc]
  rw [hset]
  have hm : ∀ z ∈ Finset.Icc x y, muS S (z.1 - x.1) = muQ S x z := by
    intro z hz
    have hxz : x ≤ z := (Finset.mem_Icc.mp hz).1
    exact (thm_mobius S x z hxz).symm
  rw [Finset.sum_congr rfl hm]
  rw [muQ_sum_Icc_right]

/-- **Paper 16, `thm:submatrix`**: the inverse zeta matrix has entries
`μ_S(y-x)`. -/
theorem thm_submatrix (S : NS) : (zetaMatrixQ S)⁻¹ = diffMuMatrixQ S :=
  Matrix.inv_eq_left_inv (diffMuMatrixQ_mul_zeta S)

theorem thm_submatrix_apply (S : NS) (x y : QType S) :
    (zetaMatrixQ S)⁻¹ x y = if x ≤ y then muS S (y.1 - x.1) else 0 := by
  rw [thm_submatrix]; rfl

theorem thm_submatrix_apply_of_le (S : NS) {x y : QType S} (hxy : x ≤ y) :
    (zetaMatrixQ S)⁻¹ x y = muS S (y.1 - x.1) := by
  rw [thm_submatrix_apply, if_pos hxy]

/-! ## Theorem `thm:hilbert` -/

/-- The Hilbert series `H_S(z) = ∑_{s∈S} z^s`, with rational coefficients. -/
noncomputable def HSeries (S : NS) : ℚ⟦X⟧ := NS.hilbertSeries S

/-- The Apéry polynomial `A(z) = ∑_{w∈X} z^w`. -/
noncomputable def ASeries (S : NS) : ℚ⟦X⟧ := NS.aperySeries S

/-- The semigroup Möbius series `M(z) = ∑_d μ_S(d) z^d`. -/
noncomputable def MSeries (S : NS) : ℚ⟦X⟧ :=
  PowerSeries.mk fun d => (muS S d : ℚ)

lemma MSeries_eq_NS (S : NS) : MSeries S = NS.moebiusSeries S := by
  ext d
  simp [MSeries, NS.moebiusSeries, muS_NS_eq]

/-- **Paper 16, `thm:hilbert`**: `M(z) = 1/H_S(z) = (1-z^m)/A(z)`. -/
theorem thm_hilbert (S : NS) :
    MSeries S = (HSeries S)⁻¹ ∧
    MSeries S = (1 - PowerSeries.X ^ S.mult) * (ASeries S)⁻¹ := by
  constructor
  · rw [MSeries_eq_NS]
    exact NS.moebiusSeries_eq_inv_hilbertSeries S
  · rw [MSeries_eq_NS]
    exact NS.moebiusSeries_eq_one_sub_X_pow_mul_inv_aperySeries S

end

end Paper16
end NumericalSemigroup
