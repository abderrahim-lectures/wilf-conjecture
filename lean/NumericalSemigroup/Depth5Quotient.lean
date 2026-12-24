import NumericalSemigroup.Depth5Bands
import NumericalSemigroup.MonomialQuotient

/-!
# Actual monoid-algebra quotients for the depth-five bands

`Depth5Bands` proves the monomial ideal and survivor-count combinatorics.
Here we instantiate D3's generic monomial-quotient construction, obtaining a
genuine quotient of an additive monoid algebra and a canonical survivor basis.
-/

namespace NumericalSemigroup
namespace Depth5Quotient

open Section5
open Depth5Bands

/-- Good monomials of the band-`w` quotient in the cumulative monoid. -/
def bandGood (S : NS) (w : ℕ) : Set (monSubmonoid (firstLevelPrims S)) :=
  {p | ¬ bandBad S (firstLevelPrims S) w p.1.1 p.1.2}

/-- Closure of the bad monomials under arbitrary monoid-algebra multiplication. -/
theorem bandGood_factor (S : NS) (w : ℕ)
    {a b : monSubmonoid (firstLevelPrims S)}
    (hab : a + b ∈ bandGood S w) : b ∈ bandGood S w := by
  intro hbad
  apply hab
  let A := firstLevelPrims S
  have hA : ∀ x ∈ A, x ∈ S := firstLevelPrims_subset_S S
  have hApos : ∀ x ∈ A, S.mult ≤ x := firstLevelPrims_ge_mult S
  have hbIdeal : monIdeal A (IGenBand S A w) b.1 :=
    (mem_band_ideal_iff hA hApos b.2).2 hbad
  have habIdeal : monIdeal A (IGenBand S A w) (a + b).1 := by
    change monIdeal A (IGenBand S A w) (a.1 + b.1)
    rw [add_comm]
    exact monIdeal_add hbIdeal a.2
  exact (mem_band_ideal_iff hA hApos (a + b).2).1 habIdeal

/-- Reindex good monomials by degree and the finite survivor sets. -/
noncomputable def bandGoodEquiv (S : NS) (w : ℕ) :
    (Σ r : ℕ, {x : ℕ // x ∈ bandSurvivors S w r}) ≃
      {p : monSubmonoid (firstLevelPrims S) // p ∈ bandGood S w} where
  toFun x :=
    let h := (mem_bandSurvivors).1 x.2.2
    ⟨⟨(x.1, x.2.1), h.1⟩, h.2⟩
  invFun p := ⟨p.1.1.1, ⟨p.1.1.2, (mem_bandSurvivors).2 ⟨p.1.2, p.2⟩⟩⟩
  left_inv x := by
    rcases x with ⟨r, x, hx⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨p, hpmon⟩, hp⟩
    cases p
    rfl

/-- The actual band Apéry quotient algebra over an arbitrary field `K`. -/
noncomputable abbrev BandAperyAlgebra (K : Type*) [Field K] (S : NS) (w : ℕ) :=
  AddMonoidAlgebra K (monSubmonoid (firstLevelPrims S)) ⧸
    MonomialQuotient.badIdeal (K := K) (bandGood S w)

/-- Its canonical basis, indexed by all survivor values with their degrees. -/
noncomputable def bandAperyBasis (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Module.Basis (Σ r : ℕ, {x : ℕ // x ∈ bandSurvivors S w r}) K
      (BandAperyAlgebra K S w) :=
  (MonomialQuotient.quotientBasis (bandGood S w) (fun {_ _} hab =>
    bandGood_factor S w hab)).reindex (bandGoodEquiv S w).symm

/-- Degree-one images generating the cumulative quotient. -/
def bandDegreeOneGenerators (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Set (BandAperyAlgebra K S w) :=
  {x | ∃ p : monSubmonoid (firstLevelPrims S), p.1.1 = 1 ∧
    x = Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))}

lemma band_zero_power_mem_adjoin (K : Type*) [Field K] (S : NS) (w : ℕ) (j : ℕ) :
    Submodule.Quotient.mk (AddMonoidAlgebra.single
      (⟨(j, 0), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩ :
        monSubmonoid (firstLevelPrims S)) (1 : K)) ∈
      Algebra.adjoin K (bandDegreeOneGenerators K S w) := by
  induction j with
  | zero =>
      have hs : AddMonoidAlgebra.single
          (⟨(0, 0), Mon_zero (firstLevelPrims S)⟩ :
            monSubmonoid (firstLevelPrims S)) (1 : K) =
          (1 : AddMonoidAlgebra K (monSubmonoid (firstLevelPrims S))) := by
        change AddMonoidAlgebra.single (0 : monSubmonoid (firstLevelPrims S)) (1 : K) = 1
        exact AddMonoidAlgebra.one_def.symm
      rw [hs]
      exact (Algebra.adjoin K (bandDegreeOneGenerators K S w)).one_mem
  | succ j ih =>
      let A := firstLevelPrims S
      let p : monSubmonoid A := ⟨(j, 0), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩
      let q : monSubmonoid A := ⟨(1, 0), by
        exact show Mon A (1, 0) from by
          unfold Mon
          rw [mem_sumLe]
          exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩
      let cur : monSubmonoid A := ⟨(j + 1, 0), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨0, by omega, mem_sumExact_zero.mpr rfl⟩⟩
      have hpq : p + q = cur := by
        apply Subtype.ext
        rfl
      change Submodule.Quotient.mk (AddMonoidAlgebra.single cur (1 : K)) ∈
        Algebra.adjoin K (bandDegreeOneGenerators K S w)
      have hs : AddMonoidAlgebra.single cur (1 : K) =
          AddMonoidAlgebra.single p 1 * AddMonoidAlgebra.single q 1 := by
        rw [AddMonoidAlgebra.single_mul_single]
        simpa using congrArg (fun m : monSubmonoid A =>
          AddMonoidAlgebra.single m (1 : K)) hpq.symm
      rw [hs]
      change (Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))) *
        (Submodule.Quotient.mk (AddMonoidAlgebra.single q (1 : K))) ∈
          Algebra.adjoin K (bandDegreeOneGenerators K S w)
      apply Subalgebra.mul_mem
      · exact ih
      · apply Algebra.subset_adjoin
        exact ⟨q, rfl, rfl⟩

lemma single_sumExact_band_mem_adjoin (K : Type*) [Field K] (S : NS) (w : ℕ)
    {r j ν : ℕ} (hr : r ≤ j) (hν : ν ∈ sumExact (firstLevelPrims S) r) :
    Submodule.Quotient.mk (AddMonoidAlgebra.single
      (⟨(j, ν), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨r, hr, hν⟩⟩ : monSubmonoid (firstLevelPrims S)) (1 : K)) ∈
      Algebra.adjoin K (bandDegreeOneGenerators K S w) := by
  induction r generalizing j ν with
  | zero =>
      have hν0 : ν = 0 := mem_sumExact_zero.mp hν
      subst ν
      exact band_zero_power_mem_adjoin K S w j
  | succ r ih =>
      rw [mem_sumExact_succ] at hν
      rcases hν with ⟨x, hx, a, ha, hsum⟩
      obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hpnew : ν ∈ sumExact (firstLevelPrims S) (r + 1) := by
        rw [mem_sumExact_succ]
        exact ⟨x, hx, a, ha, hsum⟩
      let cur : monSubmonoid (firstLevelPrims S) := ⟨(J + 1, ν), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨r + 1, by omega, hpnew⟩⟩
      let p : monSubmonoid (firstLevelPrims S) := ⟨(J, x), by
        change _ ∈ sumLe _ _
        rw [mem_sumLe]
        exact ⟨r, by omega, hx⟩⟩
      let q : monSubmonoid (firstLevelPrims S) := ⟨(1, a), by
        exact show Mon (firstLevelPrims S) (1, a) from by
          unfold Mon
          rw [mem_sumLe]
          exact ⟨1, le_rfl, mem_sumExact_one.mpr ha⟩⟩
      have hpq : p + q = cur := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact hsum
      change Submodule.Quotient.mk (AddMonoidAlgebra.single cur (1 : K)) ∈
        Algebra.adjoin K (bandDegreeOneGenerators K S w)
      have hs : AddMonoidAlgebra.single cur (1 : K) =
          AddMonoidAlgebra.single p 1 * AddMonoidAlgebra.single q 1 := by
        rw [AddMonoidAlgebra.single_mul_single]
        simpa using congrArg (fun m : monSubmonoid (firstLevelPrims S) =>
          AddMonoidAlgebra.single m (1 : K)) hpq.symm
      rw [hs]
      change (Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))) *
        (Submodule.Quotient.mk (AddMonoidAlgebra.single q (1 : K))) ∈
          Algebra.adjoin K (bandDegreeOneGenerators K S w)
      apply Subalgebra.mul_mem
      · exact ih (j := J) (ν := x) (by omega) hx
      · apply Algebra.subset_adjoin
        exact ⟨q, rfl, rfl⟩

/-- Every monomial in the cumulative quotient lies in the subalgebra
generated in degree one. -/
lemma single_band_mem_adjoin (K : Type*) [Field K] (S : NS) (w : ℕ)
    (p : monSubmonoid (firstLevelPrims S)) :
    Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K)) ∈
      Algebra.adjoin K (bandDegreeOneGenerators K S w) := by
  rcases p with ⟨⟨j, ν⟩, hp⟩
  change ν ∈ sumLe (firstLevelPrims S) j at hp
  rw [mem_sumLe] at hp
  rcases hp with ⟨r, hr, hν⟩
  exact single_sumExact_band_mem_adjoin K S w hr hν

/-- The cumulative Apéry quotient is generated in degree one. -/
theorem bandQuotient_generated_in_degree_one (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Algebra.adjoin K (bandDegreeOneGenerators K S w) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
      induction f using AddMonoidAlgebra.induction_on with
      | of m =>
          rw [AddMonoidAlgebra.of_apply]
          exact single_band_mem_adjoin K S w m
      | add f g hf hg =>
          rw [Submodule.Quotient.mk_add]
          exact Subalgebra.add_mem _ hf hg
      | smul c f hf =>
          rw [Submodule.Quotient.mk_smul]
          exact Subalgebra.smul_mem _ hf c




#print axioms Depth5Quotient.bandQuotient_generated_in_degree_one

#print axioms Depth5Quotient.bandGood_factor
#print axioms Depth5Quotient.bandAperyBasis

end Depth5Quotient
end NumericalSemigroup
