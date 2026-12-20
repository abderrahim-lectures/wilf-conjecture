import NumericalSemigroup.Basic
import NumericalSemigroup.Prop45
import NumericalSemigroup.Section5
import NumericalSemigroup.Depth5Phi

/-!
# Checked bridge between the project's two numerical-semigroup bases

`NumericalSemigroup.NS` is the proper-semigroup presentation used by
`Section5.lean`. `AddSubmonoid ℕ` with TauCeti's `IsNumericalSemigroup` is the
axioms-first presentation. This file constructs the forward translation and
proves that the invariants occurring in Theorem C are preserved.

TauCeti also admits `⊤`; the reverse translation therefore needs a non-top
hypothesis. This causes no problem at depths four and five.
-/

namespace NumericalSemigroup
namespace NS

/-- Package a project `NS` as Mathlib's additive submonoid of `ℕ`. -/
def toAddSubmonoid (S : NS) : AddSubmonoid ℕ where
  carrier := S.carrier
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem

@[simp] lemma mem_toAddSubmonoid {S : NS} {n : ℕ} :
    n ∈ S.toAddSubmonoid ↔ n ∈ S := Iff.rfl

lemma isNumericalSemigroup_toAddSubmonoid (S : NS) :
    S.toAddSubmonoid.IsNumericalSemigroup := by
  exact S.finite_compl

@[simp] lemma mult_toAddSubmonoid (S : NS) :
    TauCetiPath.mult S.toAddSubmonoid = S.mult := rfl

lemma conductor_toAddSubmonoid (S : NS) :
    TauCetiPath.conductor S.toAddSubmonoid = S.conductor := by
  apply le_antisymm
  · apply (AddSubmonoid.numericalConductor_le_iff
      (S.isNumericalSemigroup_toAddSubmonoid)).2
    intro n hn
    exact S.mem_of_conductor_le hn
  · unfold NS.conductor
    apply Nat.succ_le_of_lt
    by_contra hnot
    have hle : TauCetiPath.conductor S.toAddSubmonoid ≤ S.frob := by omega
    have hmem := AddSubmonoid.mem_of_numericalConductor_le
      S.isNumericalSemigroup_toAddSubmonoid hle
    exact S.frob_not_mem hmem

@[simp] lemma frob_toAddSubmonoid (S : NS) :
    TauCetiPath.frob S.toAddSubmonoid = (S.frob : ℤ) := by
  unfold TauCetiPath.frob AddSubmonoid.numericalFrobenius
  change (TauCetiPath.conductor S.toAddSubmonoid : ℤ) - 1 = (S.frob : ℤ)
  rw [conductor_toAddSubmonoid]
  unfold NS.conductor
  push_cast
  ring

@[simp] lemma q_toAddSubmonoid (S : NS) :
    TauCetiPath.q S.toAddSubmonoid = S.q := by
  unfold TauCetiPath.q NS.q
  rw [conductor_toAddSubmonoid, mult_toAddSubmonoid]

@[simp] lemma rho_toAddSubmonoid (S : NS) :
    TauCetiPath.rho S.toAddSubmonoid = S.rho := by
  unfold TauCetiPath.rho NS.rho
  rw [q_toAddSubmonoid, mult_toAddSubmonoid, conductor_toAddSubmonoid]

lemma L_toAddSubmonoid (S : NS) :
    TauCetiPath.L S.toAddSubmonoid = S.L := by
  classical
  ext n
  rw [TauCetiPath.mem_L_iff, NS.mem_L, mem_toAddSubmonoid,
    conductor_toAddSubmonoid]

lemma isPrimitive_toAddSubmonoid {S : NS} {x : ℕ} :
    TauCetiPath.IsPrimitive S.toAddSubmonoid x ↔ S.IsPrimitive x := Iff.rfl

lemma primitives_toAddSubmonoid (S : NS) :
    TauCetiPath.primitives S.toAddSubmonoid = S.primitives := by
  classical
  unfold TauCetiPath.primitives NS.primitives
  rw [conductor_toAddSubmonoid, mult_toAddSubmonoid]
  rfl

lemma Pleft_toAddSubmonoid (S : NS) :
    TauCetiPath.Pleft S.toAddSubmonoid = S.Pleft := by
  classical
  unfold TauCetiPath.Pleft NS.Pleft
  rw [primitives_toAddSubmonoid, conductor_toAddSubmonoid]

lemma inLevel_toAddSubmonoid {S : NS} {j n : ℕ} :
    TauCetiPath.inLevel S.toAddSubmonoid j n ↔ S.inLevel j n := by
  unfold TauCetiPath.inLevel NS.inLevel
  rw [mult_toAddSubmonoid, rho_toAddSubmonoid]

lemma isApery_iff_mem_aperySet {S : NS} {x : ℕ} :
    x ∈ S.toAddSubmonoid.aperySet S.mult ↔ S.IsApery x := by
  rw [AddSubmonoid.mem_aperySet_iff_sub_notMem]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    by_cases hlt : x < S.mult
    · exact Or.inl hlt
    · exact Or.inr (h (Nat.le_of_not_gt hlt))
  · rintro ⟨hx, hlt | hnot⟩
    · refine ⟨hx, fun hle => (Nat.not_le_of_gt hlt hle).elim⟩
    · exact ⟨hx, fun _ => hnot⟩

lemma apery_toAddSubmonoid (S : NS) :
    TauCetiPath.apery S.toAddSubmonoid S.mult = S.apery := by
  classical
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  ext x
  rw [TauCetiPath.mem_apery_finset _ hS, NS.mem_apery]
  exact isApery_iff_mem_aperySet

lemma Xlevel_toAddSubmonoid (S : NS) (j : ℕ) :
    TauCetiPath.Xlevel S.toAddSubmonoid j = S.Xlevel j := by
  classical
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  ext x
  rw [TauCetiPath.mem_Xlevel' _ hS, NS.mem_Xlevel]
  change (x ∈ S.toAddSubmonoid.aperySet S.mult ∧ _ ↔ _)
  rw [isApery_iff_mem_aperySet, inLevel_toAddSubmonoid]
  exact and_congr (NS.mem_apery.symm) Iff.rfl

lemma levelFinset_toAddSubmonoid (S : NS) (j : ℕ) :
    TauCetiPath.Slevel S.toAddSubmonoid j = S.levelFinset j := by
  classical
  ext x
  rw [TauCetiPath.mem_Slevel, TauCetiPath.mem_levelIco,
    NS.mem_levelFinset]
  change (x ∈ S ∧ _ ↔ x ∈ S ∧ S.inLevel j x)
  exact and_congr Iff.rfl inLevel_toAddSubmonoid

lemma Plevel_toAddSubmonoid (S : NS) (j : ℕ) :
    TauCetiPath.Plevel S.toAddSubmonoid j = S.Plevel j := by
  classical
  ext x
  rw [TauCetiPath.mem_Plevel, NS.mem_Plevel]
  rw [isPrimitive_toAddSubmonoid]
  have hx : x ∈ TauCetiPath.Slevel S.toAddSubmonoid j ↔
      x ∈ S ∧ S.inLevel j x := by
    rw [levelFinset_toAddSubmonoid]
    exact NS.mem_levelFinset
  rw [hx, NS.mem_primitives]
  tauto

lemma alpha_toAddSubmonoid (S : NS) (i : ℕ) :
    TauCetiPath.alpha S.toAddSubmonoid i = S.alpha i := by
  classical
  unfold TauCetiPath.alpha NS.alpha NS.XqMinusP
  rw [q_toAddSubmonoid]
  split_ifs with hi hqi
  · rw [Xlevel_toAddSubmonoid]
  · subst i
    congr 1
    ext x
    simp only [Finset.mem_filter]
    rw [Xlevel_toAddSubmonoid]
    rw [isPrimitive_toAddSubmonoid, NS.mem_primitives]
  · rfl

lemma dq_toAddSubmonoid (S : NS) :
    TauCetiPath.dq S.toAddSubmonoid = S.dq := by
  classical
  unfold TauCetiPath.dq NS.dq NS.Dq
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico]
  rw [q_toAddSubmonoid, mult_toAddSubmonoid, rho_toAddSubmonoid]
  change ((_ ∧ x ∈ S ∧ ¬ TauCetiPath.IsPrimitive S.toAddSubmonoid x) ↔ _)
  rw [isPrimitive_toAddSubmonoid]
  rw [NS.mem_levelFinset]
  rw [NS.mem_primitives]
  unfold NS.inLevel
  tauto

lemma W_toAddSubmonoid (S : NS) :
    TauCetiPath.W S.toAddSubmonoid = S.W := by
  unfold TauCetiPath.W NS.W NS.embeddingDim
  rw [primitives_toAddSubmonoid, L_toAddSubmonoid, conductor_toAddSubmonoid]

lemma W0_toAddSubmonoid (S : NS) :
    TauCetiPath.W0 S.toAddSubmonoid = S.W0 := by
  unfold TauCetiPath.W0 NS.W0
  rw [Pleft_toAddSubmonoid, L_toAddSubmonoid, q_toAddSubmonoid,
    dq_toAddSubmonoid, rho_toAddSubmonoid]

lemma concentrated_toAddSubmonoid (S : NS) :
    TauCetiPath.Pleft S.toAddSubmonoid =
        insert (TauCetiPath.mult S.toAddSubmonoid)
          (TauCetiPath.Xlevel S.toAddSubmonoid 1) ↔
      S.Pleft = Section5.firstLevelPrims S := by
  rw [Pleft_toAddSubmonoid, mult_toAddSubmonoid, Xlevel_toAddSubmonoid]
  rfl

#print axioms NS.conductor_toAddSubmonoid
#print axioms NS.alpha_toAddSubmonoid
#print axioms NS.W0_toAddSubmonoid
#print axioms NS.concentrated_toAddSubmonoid

end NS

namespace TauCetiPath

open AddSubmonoid

/-- A proper TauCeti numerical semigroup gives a project `NS`.  Properness is
needed because `NS.exists_gap` excludes `⊤`, unlike TauCeti's base definition. -/
noncomputable def toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : NS where
  carrier := S
  zero_mem := S.zero_mem
  add_mem := S.add_mem
  finite_compl := hS
  exists_gap := ⟨S.numericalFrobenius.toNat,
    AddSubmonoid.numericalFrobenius_toNat_notMem hS hproper⟩

@[simp] lemma toAddSubmonoid_toNS (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    (toNS S hS hproper).toAddSubmonoid = S := by
  ext n
  rfl

/-- Depth at least two rules out `⊤`, so it supplies the properness hypothesis
needed by `toNS` automatically. -/
lemma ne_top_of_two_le_q (S : AddSubmonoid ℕ) (hq : 2 ≤ q S) : S ≠ ⊤ := by
  intro htop
  subst S
  norm_num [q, conductor, mult] at hq

lemma q_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : (toNS S hS hproper).q = q S := by
  simpa using (NS.q_toAddSubmonoid (toNS S hS hproper)).symm

lemma rho_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : (toNS S hS hproper).rho = rho S := by
  simpa using (NS.rho_toAddSubmonoid (toNS S hS hproper)).symm

lemma Pleft_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : (toNS S hS hproper).Pleft = Pleft S := by
  simpa using (NS.Pleft_toAddSubmonoid (toNS S hS hproper)).symm

lemma Xlevel_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j : ℕ) :
    (toNS S hS hproper).Xlevel j = Xlevel S j := by
  simpa using (NS.Xlevel_toAddSubmonoid (toNS S hS hproper) j).symm

lemma alpha_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (i : ℕ) :
    (toNS S hS hproper).alpha i = alpha S i := by
  simpa using (NS.alpha_toAddSubmonoid (toNS S hS hproper) i).symm

lemma W0_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : (toNS S hS hproper).W0 = W0 S := by
  simpa using (NS.W0_toAddSubmonoid (toNS S hS hproper)).symm

lemma firstLevelPrims_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    Section5.firstLevelPrims (toNS S hS hproper) = insert (mult S) (Xlevel S 1) := by
  unfold Section5.firstLevelPrims
  rw [show (toNS S hS hproper).mult = mult S by
    simpa using (NS.mult_toAddSubmonoid (toNS S hS hproper)).symm]
  rw [Xlevel_toNS]

lemma concentrated_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤)
    (hconc : Pleft S = insert (mult S) (Xlevel S 1)) :
    (toNS S hS hproper).Pleft = Section5.firstLevelPrims (toNS S hS hproper) := by
  rw [Pleft_toNS, firstLevelPrims_toNS]
  exact hconc

/-- The conditional concentrated Theorem C, stated with the Hilbert/profile
invariants on the axioms-first `AddSubmonoid ℕ` base.  The remaining algebraic
input is still `MacaulayBoundsFor`; this theorem supplies the base transfer,
not Macaulay's theorem. -/
theorem theorem_C_concentrated_of_exists_macaulayBounds
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hq : q S = 4)
    (hconc : Pleft S = insert (mult S) (Xlevel S 1))
    (hM : ∃ hproper : S ≠ ⊤,
      Section5.MacaulayBoundsFor (toNS S hS hproper)) :
    (4 : ℤ) * (alpha S 4 : ℤ) ≤ (Section5.R (Pleft S).card : ℤ) +
      (2 * ((Pleft S).card : ℤ) - 4) * (alpha S 2 : ℤ) +
      (((Pleft S).card : ℤ) - 4) * (alpha S 3 : ℤ) := by
  rcases hM with ⟨hproper, hM⟩
  have hqNS : (toNS S hS hproper).q = 4 := by rw [q_toNS, hq]
  have hconcNS := concentrated_toNS S hS hproper hconc
  have h := Section5.theorem_C_concentrated hqNS hconcNS hM
  simpa only [Pleft_toNS, alpha_toNS] using h

/-- Proposition 4.5's last-level decomposable count is the same count used in
`TauCetiPath.W0`. -/
lemma dqT_eq_dq (S : AddSubmonoid ℕ) : dqT S = dq S := by
  classical
  unfold dqT Dq dq Slevel levelIco
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico]
  tauto

/-- Proposition 4.5(4) restated directly for the `dq` occurring in `W0`. -/
theorem proposition_4_5_dq_for_W0 (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ q S) :
    dq S = ∑ i ∈ Finset.range (q S + 1), alpha S i := by
  rw [← dqT_eq_dq]
  exact proposition_4_5_dq S hS hq

/-- Profile entry on the axioms-first base.  `Prop45.lean` supplied `Plevel`
but did not yet expose the profile functions themselves. -/
noncomputable def p (S : AddSubmonoid ℕ) (j : ℕ) : ℕ := (Plevel S j).card

/-- The profile `(p₁, …, p_{q-1})`. -/
noncomputable def profile (S : AddSubmonoid ℕ) : Fin (q S - 1) → ℕ :=
  fun i => p S (i.1 + 1)

/-- Vanishing of precisely the higher entries in a concentrated profile. -/
def ZeroHigherProfile (S : AddSubmonoid ℕ) : Prop :=
  ∀ j, 2 ≤ j → j < q S → p S j = 0

/-- Exact target proposition for the paper's Theorem C, including both the
alpha inequality and the equivalent `W₀ - ρ` bound.  This is a definition of
the statement to be proved, not an assertion of the missing theorem. -/
def TheoremCStatement (S : AddSubmonoid ℕ) : Prop :=
  q S = 4 → ZeroHigherProfile S → 4 ≤ nLeft S →
    ((4 : ℤ) * (alpha S 4 : ℤ) ≤ (Section5.R (Pleft S).card : ℤ) +
      (2 * ((Pleft S).card : ℤ) - 4) * (alpha S 2 : ℤ) +
      (((Pleft S).card : ℤ) - 4) * (alpha S 3 : ℤ)) ∧
    W0 S - (rho S : ℤ) ≥ -((nLeft S).choose 3 : ℤ)

/-- Exact target proposition for concentrated depth five.  Rational comparison
avoids truncated integer division in `n(n-1)^2/2`; `Depth5P4.phi` uses the
paper's literal `-C(n,4) - n(n-1)^2/2` formulation. -/
def Depth5ConcentratedStatement (S : AddSubmonoid ℕ) : Prop :=
  q S = 5 → ZeroHigherProfile S →
    ((W0 S - (rho S : ℤ) : ℤ) : ℚ) ≥ Depth5P4.phi (nLeft S)

#print axioms TauCetiPath.toNS
#print axioms TauCetiPath.ne_top_of_two_le_q
#print axioms TauCetiPath.W0_toNS
#print axioms TauCetiPath.concentrated_toNS
#print axioms TauCetiPath.theorem_C_concentrated_of_exists_macaulayBounds
#print axioms TauCetiPath.dqT_eq_dq
#print axioms TauCetiPath.proposition_4_5_dq_for_W0
#print axioms TauCetiPath.TheoremCStatement
#print axioms TauCetiPath.Depth5ConcentratedStatement

end TauCetiPath
end NumericalSemigroup
