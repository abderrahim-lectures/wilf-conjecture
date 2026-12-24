import NumericalSemigroup.MacaulayReal.StandardGradedMacaulay

/-!
# Integer Macaulay for quotients of `MvPolynomial (Fin s) K` by homogeneous ideals

For a homogeneous ideal `J` in `MvPolynomial (Fin s) K`, the graded pieces of
the quotient are `H_d ⧸ (J ∩ H_d)`; their dimensions satisfy
`IntegerMacaulay` (assuming `h 0 ≥ 1`, which holds for proper `J`).
-/

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Macaulay

open scoped BigOperators
open NumericalSemigroup.HilbertBand

variable {K : Type*} [Field K] {s : ℕ}

/-- `Finsupp.degree` agrees with `LocalLYM.deg` through `equivFunOnFinite`. -/
lemma deg_equivFunOnFinite (m : Fin s →₀ ℕ) :
    LocalLYM.deg (Finsupp.equivFunOnFinite m) = Finsupp.degree m := by
  classical
  unfold LocalLYM.deg
  have h : (∑ i : Fin s, (Finsupp.equivFunOnFinite m) i) =
      ∑ i ∈ m.support, m i := by
    rw [← Finset.sum_subset (Finset.subset_univ m.support)]
    · apply Finset.sum_congr rfl
      intro i _
      simp
    · intro i _ hi
      have hzero : m i = 0 := by
        by_contra h
        exact hi (Finsupp.mem_support_iff.mpr h)
      simp [Finsupp.equivFunOnFinite, hzero]
  rw [h, Finsupp.degree_apply]

lemma degree_toFinsupp (a : MonD s d) : Finsupp.degree (MonD.toFinsupp a) = d := by
  classical
  have h := deg_equivFunOnFinite (MonD.toFinsupp a)
  have hleft : LocalLYM.deg (Finsupp.equivFunOnFinite (MonD.toFinsupp a)) = d := by
    simpa [MonD.toFinsupp] using a.2
  exact h.symm.trans hleft

/-- `MonD s d` is equivalent to degree-`d` finitely supported exponent vectors. -/
noncomputable def monDEquivDegreeSubtype (s d : ℕ) :
    MonD s d ≃ {m : Fin s →₀ ℕ // Finsupp.degree m = d} where
  toFun a := ⟨MonD.toFinsupp a, degree_toFinsupp a⟩
  invFun m := ⟨Finsupp.equivFunOnFinite m.1, by
    rw [deg_equivFunOnFinite]
    exact m.2⟩
  left_inv a := by
    apply MonD.ext
    simp [MonD.toFinsupp]
  right_inv m := by
    ext1
    simp [MonD.toFinsupp]

/-- Restriction of an equivalence to submodules related by `comap`. -/
noncomputable def submoduleComapEquiv {V H : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    (e : V ≃ₗ[K] H) (J : Submodule K H) :
    J.comap e.toLinearMap ≃ₗ[K] J where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by
    change e (e.symm y.1) ∈ J
    simp⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply Subtype.ext
    simp
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

/-- `V K s d` is linearly equivalent to functions supported on degree-`d`
exponent vectors. -/
noncomputable def VEquivSupported (s d : ℕ) (K : Type*) [Field K] :
    V K s d ≃ₗ[K] Finsupp.supported K K {m : Fin s →₀ ℕ | Finsupp.degree m = d} := by
  classical
  exact (Finsupp.domLCongr (monDEquivDegreeSubtype s d)).trans
    (Finsupp.supportedEquivFinsupp (R := K) (M := K)
      {m : Fin s →₀ ℕ | Finsupp.degree m = d}).symm

lemma VEquivSupported_single (a : MonD s d) (c : K) :
    ((VEquivSupported s d K (Finsupp.single a c) :
        (Fin s →₀ ℕ) →₀ K)) = Finsupp.single a.toFinsupp c := by
  classical
  unfold VEquivSupported
  rw [LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single (R := K)
    (s := {m : Fin s →₀ ℕ | Finsupp.degree m = d}) (monDEquivDegreeSubtype s d a) c

/-- The supported functions on degree-`d` exponent vectors are linearly
equivalent to the degree-`d` homogeneous submodule of `MvPolynomial`. -/
noncomputable def SupportedEquivHomogeneous (s d : ℕ) (K : Type*) [Field K] :
    Finsupp.supported K K {m : Fin s →₀ ℕ | Finsupp.degree m = d} ≃ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin s) K d := by
  classical
  let e0 : MvPolynomial (Fin s) K ≃ₗ[K] (Fin s →₀ ℕ) →₀ K :=
    AddMonoidAlgebra.coeffLinearEquiv K
  have heq : MvPolynomial.homogeneousSubmodule (Fin s) K d =
      (Finsupp.supported K K {m : Fin s →₀ ℕ | Finsupp.degree m = d}).comap
        e0.toLinearMap := by
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    rfl
  exact (submoduleComapEquiv e0
      (Finsupp.supported K K {m : Fin s →₀ ℕ | Finsupp.degree m = d})).symm.trans
    (LinearEquiv.ofEq _ _ heq.symm)

lemma SupportedEquivHomogeneous_coeff
    (x : Finsupp.supported K K {m : Fin s →₀ ℕ | Finsupp.degree m = d})
    (m : Fin s →₀ ℕ) :
    (((SupportedEquivHomogeneous s d K x :
        MvPolynomial.homogeneousSubmodule (Fin s) K d) : MvPolynomial (Fin s) K)).coeff m =
      (x : (Fin s →₀ ℕ) →₀ K) m := by
  classical
  change (((AddMonoidAlgebra.coeffLinearEquiv K).symm
    (x : (Fin s →₀ ℕ) →₀ K))).coeff m = (x : (Fin s →₀ ℕ) →₀ K) m
  rw [show (AddMonoidAlgebra.coeffLinearEquiv K).symm (x : (Fin s →₀ ℕ) →₀ K) =
      AddMonoidAlgebra.ofCoeff (x : (Fin s →₀ ℕ) →₀ K) from rfl]

/-- Linear equivalence between `V K s d` and the degree-`d` homogeneous
submodule of `MvPolynomial (Fin s) K`. -/
noncomputable def VEquivHomogeneous (s d : ℕ) (K : Type*) [Field K] :
    V K s d ≃ₗ[K] MvPolynomial.homogeneousSubmodule (Fin s) K d :=
  (VEquivSupported s d K).trans (SupportedEquivHomogeneous s d K)

lemma VEquivHomogeneous_single (a : MonD s d) (c : K) :
    ((VEquivHomogeneous s d K) (Finsupp.single a c) : MvPolynomial (Fin s) K) =
      MvPolynomial.monomial a.toFinsupp c := by
  classical
  change ((SupportedEquivHomogeneous s d K (VEquivSupported s d K (Finsupp.single a c)) :
      MvPolynomial.homogeneousSubmodule (Fin s) K d) : MvPolynomial (Fin s) K) = _
  apply AddMonoidAlgebra.coeff_injective
  ext m
  rw [SupportedEquivHomogeneous_coeff, VEquivSupported_single]
  simp [MvPolynomial.monomial]

/-- Multiplication by `X i` on homogeneous pieces. -/
noncomputable def mulXHom (i : Fin s) :
    MvPolynomial.homogeneousSubmodule (Fin s) K d →
      MvPolynomial.homogeneousSubmodule (Fin s) K (d + 1) :=
  fun p => ⟨MvPolynomial.X i * (p : MvPolynomial (Fin s) K), by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have hX : (MvPolynomial.X i : MvPolynomial (Fin s) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X (R := K) i
    have hp : ((p : MvPolynomial (Fin s) K)).IsHomogeneous d := p.2
    have hmul := hX.mul hp
    simpa [Nat.add_comm] using hmul⟩

lemma VEquivHomogeneous_mulVar (f : V K s d) (i : Fin s) :
    VEquivHomogeneous s (d + 1) K (mulVar K s d i f) =
      mulXHom (K := K) (d := d) i (VEquivHomogeneous s d K f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
      apply Subtype.ext
      simp [mulVar, mulXHom]
  | add f g hf hg =>
      apply Subtype.ext
      simp [map_add, hf, hg, mulXHom, mul_add]
  | single a c =>
      apply Subtype.ext
      have hmul := VEquivHomogeneous_single (s := s) (d := d) (K := K) a c
      have hsingle : mulVar K s d i (Finsupp.single a c) =
          Finsupp.single (addUnit i a) c := by simp [mulVar_single]
      rw [hsingle]
      show ((VEquivHomogeneous s (d + 1) K) (Finsupp.single (addUnit i a) c) :
          MvPolynomial (Fin s) K) = _
      rw [VEquivHomogeneous_single (addUnit i a) c]
      simp only [mulXHom]
      have htoF : (addUnit i a).toFinsupp = a.toFinsupp + Finsupp.single i 1 :=
        toFinsupp_addUnit i a
      rw [htoF]
      show MvPolynomial.monomial (a.toFinsupp + Finsupp.single i 1) c =
        MvPolynomial.X i * ((VEquivHomogeneous s d K (Finsupp.single a c) :
          MvPolynomial.homogeneousSubmodule (Fin s) K d) : MvPolynomial (Fin s) K)
      rw [hmul, add_comm]
      have hms := MvPolynomial.monomial_single_add (s := a.toFinsupp) (n := i) (e := 1) (a := c)
      simp only [pow_one] at hms
      exact hms

/-- The intersection `J ∩ H_d` as a subspace of `H_d`. -/
noncomputable def homogeneousIdealPart (J : Ideal (MvPolynomial (Fin s) K)) (d : ℕ) :
    Submodule K (MvPolynomial.homogeneousSubmodule (Fin s) K d) :=
  (J.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin s) K d).subtype

lemma finrank_quotient_comap_linearEquiv {V H : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    (e : V ≃ₗ[K] H) (J : Submodule K H) :
    Module.finrank K (V ⧸ J.comap e.toLinearMap) = Module.finrank K (H ⧸ J) := by
  classical
  let f : V →ₗ[K] H ⧸ J := J.mkQ.comp e.toLinearMap
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective J y
    refine ⟨e.symm h, ?_⟩
    simp [f]
  have hker : LinearMap.ker f = J.comap e.toLinearMap := by
    ext v
    simp [f, LinearMap.mem_ker, Submodule.mem_comap]
  have heq : (V ⧸ LinearMap.ker f) ≃ₗ[K] (H ⧸ J) :=
    LinearMap.quotKerEquivOfSurjective f hsurj
  have hfin := LinearEquiv.finrank_eq heq
  rwa [hker] at hfin

/-- **Integer Macaulay (Theorem 5.5)** for quotients of `MvPolynomial (Fin s) K`
by homogeneous ideals. -/
theorem integerMacaulay_of_homogeneousIdeal
    (J : Ideal (MvPolynomial (Fin s) K))
    (h0 : 1 ≤ Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin s) K 0 ⧸ homogeneousIdealPart J 0)) :
    MacaulayReal.IntegerMacaulay (fun d => Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin s) K d ⧸ homogeneousIdealPart J d)) := by
  classical
  let I : ∀ d, Submodule K (V K s d) := fun d =>
    (homogeneousIdealPart J d).comap (VEquivHomogeneous s d K).toLinearMap
  have hI : ∀ d (i : Fin s) (f : V K s d), f ∈ I d → mulVar K s d i f ∈ I (d + 1) := by
    intro d i f hf
    change ((VEquivHomogeneous s (d + 1) K (mulVar K s d i f) :
        MvPolynomial.homogeneousSubmodule (Fin s) K (d + 1)) : MvPolynomial (Fin s) K) ∈ J
    have hmul := VEquivHomogeneous_mulVar (d := d) (K := K) f i
    have hcoe : ((VEquivHomogeneous s (d + 1) K (mulVar K s d i f) :
          MvPolynomial.homogeneousSubmodule (Fin s) K (d + 1)) : MvPolynomial (Fin s) K) =
        MvPolynomial.X i * ((VEquivHomogeneous s d K f :
          MvPolynomial.homogeneousSubmodule (Fin s) K d) : MvPolynomial (Fin s) K) := by
      rw [hmul]
      rfl
    rw [hcoe]
    exact Ideal.mul_mem_left J (MvPolynomial.X i) hf
  have h0I : 1 ≤ Module.finrank K (V K s 0 ⧸ I 0) := by
    rw [finrank_quotient_comap_linearEquiv (VEquivHomogeneous s 0 K) (homogeneousIdealPart J 0)]
    exact h0
  have hM := integerMacaulay_of_gradedQuotient (K := K) I hI h0I
  refine ⟨?_, ?_⟩
  · rw [← finrank_quotient_comap_linearEquiv (VEquivHomogeneous s 0 K) (homogeneousIdealPart J 0)]
    exact hM.h0
  · intro i hi
    have hMi := hM.macaulay i hi
    have hq_i : Module.finrank K (V K s i ⧸ I i) =
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin s) K i ⧸
          homogeneousIdealPart J i) :=
      finrank_quotient_comap_linearEquiv (VEquivHomogeneous s i K) (homogeneousIdealPart J i)
    have hq_i1 : Module.finrank K (V K s (i + 1) ⧸ I (i + 1)) =
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin s) K (i + 1) ⧸
          homogeneousIdealPart J (i + 1)) :=
      finrank_quotient_comap_linearEquiv (VEquivHomogeneous s (i + 1) K)
        (homogeneousIdealPart J (i + 1))
    rw [hq_i, hq_i1] at hMi
    exact hMi

/-- Condensed Macaulay and binomial normal forms for quotients by homogeneous ideals. -/
theorem condensed_package_of_homogeneousIdeal
    (J : Ideal (MvPolynomial (Fin s) K))
    (h0 : 1 ≤ Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin s) K 0 ⧸ homogeneousIdealPart J 0)) :
    GeneralQ4Infrastructure.CondensedMacaulay
        (fun r => (Module.finrank K
          (MvPolynomial.homogeneousSubmodule (Fin s) K r ⧸ homogeneousIdealPart J r) : ℝ)) ∧
      GeneralQ4Infrastructure.BinomialNormalForms
        (fun r => (Module.finrank K
          (MvPolynomial.homogeneousSubmodule (Fin s) K r ⧸ homogeneousIdealPart J r) : ℝ)) :=
  MacaulayReal.condensed_package_of_integerMacaulay
    (integerMacaulay_of_homogeneousIdeal (s := s) (K := K) J h0)


end NumericalSemigroup.Macaulay
