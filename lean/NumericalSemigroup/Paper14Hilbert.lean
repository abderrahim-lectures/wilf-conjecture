import NumericalSemigroup.GeneralProfileQuotients
import NumericalSemigroup.MacaulayReal.GeneralQuotientInstantiation
import NumericalSemigroup.Paper14Macaulay

/-!
# Paper 14, Lemma `lem:hilbert`

The three quotients attached to `A = S.Pleft` are represented by their
standard-degree monomial algebras. Their Hilbert functions are the numbers of
surviving monomials in each degree; the canonical bases used for this
identification are `generalJApBasis`, `generalJApHiBasis`, and
`cumulativeGeneralBasis`. This file packages the degree-one generation and
the degreewise basis-cardinality formulas in the form used in Section 7.2 of
`papers/wilf-general-q4.tex`.
-/

namespace NumericalSemigroup.Paper14

open Section5
open GeneralQ4

/-- Paper 14, Lemma `lem:hilbert`.

For each of `H₁`, `H₁'`, and `H₂`, the first conjunct says that the quotient
is generated in degree one. The second gives its Hilbert function as the
cardinality of its canonical monomial basis in every degree. No central-case
profile restriction is needed: the proved statement holds for every depth-four
semigroup, hence in particular in the central case considered in the paper.
-/
theorem lem_hilbert (K : Type*) [Field K] {S : NS} (hq : S.q = 4) :
    Algebra.adjoin K (exactDegreeOneGenerators K S.Pleft (apBad S)) = ⊤ ∧
      (∀ j : ℕ, (exactSurvivors S.Pleft (apBad S) j).card =
        H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
          (zCount S S.Pleft) j) ∧
    Algebra.adjoin K
        (exactDegreeOneGenerators K S.Pleft (highTwoBad S S.Pleft)) = ⊤ ∧
      (∀ j : ℕ, (exactSurvivors S.Pleft (highTwoBad S S.Pleft) j).card =
        H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j) ∧
    Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S S.Pleft) = ⊤ ∧
      (∀ j : ℕ, (cumSurvivors S S.Pleft j).card =
        H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
          (b4Count S S.Pleft) j) := by
  exact ⟨generalJAp_generated_in_degree_one K S,
    generalJAp_survivor_card hq,
    generalJApHi_generated_in_degree_one K S,
    generalJApHi_survivor_card hq,
    cumulativeGeneral_generated_in_degree_one K S S.Pleft,
    generalCumulative_survivor_card hq⟩

/-- The `H₁` part of Lemma `lem:hilbert`, including its canonical graded
basis. -/
theorem lem_hilbert_H1 (K : Type*) [Field K] {S : NS} (hq : S.q = 4) :
    Nonempty (Module.Basis
      (Σ j : ℕ, {ν : ℕ // ν ∈ exactSurvivors S.Pleft (apBad S) j}) K
      (GeneralJApAlgebra K S)) ∧
    Algebra.adjoin K (exactDegreeOneGenerators K S.Pleft (apBad S)) = ⊤ ∧
    ∀ j : ℕ, (exactSurvivors S.Pleft (apBad S) j).card =
      H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) j := by
  exact ⟨⟨generalJApBasis K S⟩,
    generalJAp_generated_in_degree_one K S,
    generalJAp_survivor_card hq⟩

/-- The `H₁'` part of Lemma `lem:hilbert`, including its canonical graded
basis. -/
theorem lem_hilbert_H1prime (K : Type*) [Field K] {S : NS} (hq : S.q = 4) :
    Nonempty (Module.Basis
      (Σ j : ℕ, {ν : ℕ // ν ∈ exactSurvivors S.Pleft (highTwoBad S S.Pleft) j}) K
      (GeneralJApHiAlgebra K S)) ∧
    Algebra.adjoin K
      (exactDegreeOneGenerators K S.Pleft (highTwoBad S S.Pleft)) = ⊤ ∧
    ∀ j : ℕ, (exactSurvivors S.Pleft (highTwoBad S S.Pleft) j).card =
      H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j := by
  exact ⟨⟨generalJApHiBasis K S⟩,
    generalJApHi_generated_in_degree_one K S,
    generalJApHi_survivor_card hq⟩

/-- The `H₂` part of Lemma `lem:hilbert`, including its canonical graded
basis. -/
theorem lem_hilbert_H2 (K : Type*) [Field K] {S : NS} (hq : S.q = 4) :
    Nonempty (Module.Basis
      (Σ j : ℕ, {ν : ℕ // ν ∈ cumSurvivors S S.Pleft j}) K
      (CumulativeGeneralAlgebra K S S.Pleft)) ∧
    Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S S.Pleft) = ⊤ ∧
    ∀ j : ℕ, (cumSurvivors S S.Pleft j).card =
      H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) j := by
  exact ⟨⟨cumulativeGeneralBasis K S S.Pleft (Pleft_subset_S S)
      (fun _ ha => Pleft_ge_mult ha)⟩,
    cumulativeGeneral_generated_in_degree_one K S S.Pleft,
    generalCumulative_survivor_card hq⟩



/-! ## Graded pieces and the standard-graded Hilbert-function predicate -/

/-- The degree-`j` piece of a monomial quotient: the image under the
canonical linear equivalence with functions on surviving monomials of the
coordinate subspace supported on the degree-`j` good monomials in `S`. -/
noncomputable def monomialDegreePiece (K : Type*) [Field K] {M : Type*} [AddCommMonoid M]
    (Good : Set M) (hGood : ∀ {a b : M}, a + b ∈ Good → b ∈ Good)
    (S : Finset {m : M // m ∈ Good}) :
    Submodule K (AddMonoidAlgebra K M ⧸ MonomialQuotient.badIdeal (K := K) Good) :=
  Submodule.map (MonomialQuotient.quotientLinearEquiv (K := K) Good hGood).symm.toLinearMap
    (Finsupp.supported K K (S : Set {m : M // m ∈ Good}))

/-- The dimension of a degree piece is the number of surviving monomials of
that degree. -/
lemma monomialDegreePiece_finrank (K : Type*) [Field K] {M : Type*} [AddCommMonoid M]
    (Good : Set M) (hGood : ∀ {a b : M}, a + b ∈ Good → b ∈ Good)
    (S : Finset {m : M // m ∈ Good}) :
    Module.finrank K (monomialDegreePiece K Good hGood S) = S.card := by
  classical
  unfold monomialDegreePiece
  -- Push the linear equivalence aside.
  rw [LinearEquiv.finrank_map_eq]
  let s : Set {m : M // m ∈ Good} := (S : Set _)
  -- Replace the supported subspace by finitely supported functions on `s`.
  have h1 : Module.finrank K (Finsupp.supported K K s) = Module.finrank K (s →₀ K) := by
    let e := Finsupp.supportedEquivFinsupp (R := K) (M := K) s
    exact e.finrank_eq
  -- The finrank of `s →₀ K` is the cardinality of `s`, hence of `S`.
  have h2 : Module.finrank K (s →₀ K) = S.card := by
    rw [Module.finrank_eq_card_basis (Finsupp.basisSingleOne (R := K) (ι := s))]
    simp [s]
  rw [h1, h2]

/-- The good exact-degree monomials in degree `j`, as a finset indexed by
`exactSubmonoid A` with the exact-goodness predicate. -/
noncomputable def exactDegreeFinset (A : Finset ℕ) (bad : ℕ → ℕ → Prop) (j : ℕ) :
    Finset {m : exactSubmonoid A // m ∈ exactGood A bad} :=
  (exactSurvivors A bad j).attach.image (fun ν =>
    ⟨⟨(j, ν.1), (mem_exactSurvivors.mp ν.2).1⟩, (mem_exactSurvivors.mp ν.2).2⟩)

lemma exactDegreeFinset_card (A : Finset ℕ) (bad : ℕ → ℕ → Prop) (j : ℕ) :
    (exactDegreeFinset A bad j).card = (exactSurvivors A bad j).card := by
  classical
  unfold exactDegreeFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    apply Subtype.ext
    have h := congrArg (fun z : {m : exactSubmonoid A // m ∈ exactGood A bad} =>
      z.1.1.2) hxy
    simpa using h

/-- The degree-`j` piece of an exact-degree monomial quotient. -/
noncomputable def exactDegreePiece (K : Type*) [Field K] (A : Finset ℕ)
    (bad : ℕ → ℕ → Prop) (hGood : ∀ {a b : exactSubmonoid A},
      a + b ∈ exactGood A bad → b ∈ exactGood A bad) (j : ℕ) :
    Submodule K (ExactMonomialQuotient K A bad) :=
  monomialDegreePiece K (exactGood A bad) hGood (exactDegreeFinset A bad j)

/-- The dimension of the degree-`j` piece of an exact monomial quotient is
the number of surviving exact-degree monomials of degree `j`. -/
lemma exactDegreePiece_finrank (K : Type*) [Field K] (A : Finset ℕ)
    (bad : ℕ → ℕ → Prop) (hGood : ∀ {a b : exactSubmonoid A},
      a + b ∈ exactGood A bad → b ∈ exactGood A bad) (j : ℕ) :
    Module.finrank K (exactDegreePiece K A bad hGood j) =
      (exactSurvivors A bad j).card := by
  rw [exactDegreePiece, monomialDegreePiece_finrank, exactDegreeFinset_card]

/-- The good cumulative monomials in degree `j`. -/
noncomputable def cumulativeDegreeFinset (S : NS) (A : Finset ℕ) (j : ℕ) :
    Finset {m : monSubmonoid A // m ∈ cumulativeGoodFor S A} :=
  (cumSurvivors S A j).attach.image (fun ν =>
    ⟨⟨(j, ν.1), (mem_cumSurvivors.mp ν.2).1⟩, (mem_cumSurvivors.mp ν.2).2⟩)

lemma cumulativeDegreeFinset_card (S : NS) (A : Finset ℕ) (j : ℕ) :
    (cumulativeDegreeFinset S A j).card = (cumSurvivors S A j).card := by
  classical
  unfold cumulativeDegreeFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    apply Subtype.ext
    have h := congrArg (fun z : {m : monSubmonoid A // m ∈ cumulativeGoodFor S A} =>
      z.1.1.2) hxy
    simpa using h

/-- The degree-`j` piece of the general cumulative monomial quotient. -/
noncomputable def cumulativeDegreePiece (K : Type*) [Field K] (S : NS) (A : Finset ℕ)
    (hGood : ∀ {a b : monSubmonoid A}, a + b ∈ cumulativeGoodFor S A →
      b ∈ cumulativeGoodFor S A) (j : ℕ) :
    Submodule K (CumulativeGeneralAlgebra K S A) :=
  monomialDegreePiece K (cumulativeGoodFor S A) hGood (cumulativeDegreeFinset S A j)

/-- The dimension of the degree-`j` piece of the cumulative quotient is
`|cumSurvivors S A j|`. -/
lemma cumulativeDegreePiece_finrank (K : Type*) [Field K] (S : NS) (A : Finset ℕ)
    (hGood : ∀ {a b : monSubmonoid A}, a + b ∈ cumulativeGoodFor S A →
      b ∈ cumulativeGoodFor S A) (j : ℕ) :
    Module.finrank K (cumulativeDegreePiece K S A hGood j) =
      (cumSurvivors S A j).card := by
  rw [cumulativeDegreePiece, monomialDegreePiece_finrank, cumulativeDegreeFinset_card]

/-- A value-evaluation family of good values gives a standard graded Hilbert
function: the graded quotient is `V ℚ s d ⧸ ker (evalGood gen Good d)`, whose
degree-`d` dimension is `|Good d|`. -/
theorem isStandardGradedHilbertFunction_of_good {s : ℕ} (gen : Fin s → ℕ)
    (Good : ℕ → Finset ℕ)
    (hsurj : ∀ d ν, ν ∈ Good d → ∃ a : HilbertBand.MonD s d,
      ValueBand.monValue gen a = ν)
    (hclosed : ∀ d (a : HilbertBand.MonD s d) (i : Fin s),
      ValueBand.monValue gen a + gen i ∈ Good (d + 1) →
        ValueBand.monValue gen a ∈ Good d)
    (h0 : 1 ≤ (Good 0).card) :
    StandardGradedHilbertFunction (fun d => (Good d).card) := by
  refine ⟨ℚ, inferInstance, s,
    fun d => LinearMap.ker (ValueBand.evalGood (K := ℚ) gen Good d), ?_, ?_, ?_⟩
  · intro d i f hf
    exact ValueBand.evalGood_ker_mulVar gen Good hclosed d i hf
  · rw [ValueBand.finrank_quotient_evalGood gen Good hsurj 0]
    exact h0
  · intro d
    rw [ValueBand.finrank_quotient_evalGood gen Good hsurj d]

/-- **Paper 14, `lem:hilbert`, strengthened graded form**: for every field
`K` and every depth-four numerical semigroup `S`, each of the three monomial
quotients of Lemma 7.1 is generated in degree one, its degree-`j` piece has
dimension the corresponding surviving-monomial count (hence the stated
Hilbert function), and the three Hilbert sequences are standard graded
Hilbert functions in the sense of `StandardGradedHilbertFunction`. -/
theorem lem_hilbert_graded (K : Type*) [Field K] {S : NS} (hq : S.q = 4) :
    (Algebra.adjoin K (exactDegreeOneGenerators K S.Pleft (apBad S)) = ⊤ ∧
      (∀ j : ℕ, Module.finrank K
        (exactDegreePiece K S.Pleft (apBad S)
          (fun {_ _} hab => exactGood_factor (apBad_add (Pleft_subset_S S)) hab) j) =
        H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
          (zCount S S.Pleft) j) ∧
      StandardGradedHilbertFunction
        (H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
          (zCount S S.Pleft))) ∧
    (Algebra.adjoin K
        (exactDegreeOneGenerators K S.Pleft (highTwoBad S S.Pleft)) = ⊤ ∧
      (∀ j : ℕ, Module.finrank K
        (exactDegreePiece K S.Pleft (highTwoBad S S.Pleft)
          (fun {_ _} hab => exactGood_factor (highTwoBad_add (Pleft_subset_S S)) hab) j) =
        H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j) ∧
      StandardGradedHilbertFunction
        (H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
          (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft))) ∧
    (Algebra.adjoin K (cumulativeDegreeOneGeneratorsFor K S S.Pleft) = ⊤ ∧
      (∀ j : ℕ, Module.finrank K
        (cumulativeDegreePiece K S S.Pleft
          (fun {_ _} hab => cumulativeGoodFor_factor S (Pleft_subset_S S)
            (fun _ ha => Pleft_ge_mult ha) hab) j) =
        H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
          (b4Count S S.Pleft) j) ∧
      StandardGradedHilbertFunction
        (H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
          (b4Count S S.Pleft))) := by
  -- The `H₁` part: generation, degree pieces, and standard grading.
  have hH1piece : ∀ j : ℕ, Module.finrank K
      (exactDegreePiece K S.Pleft (apBad S)
        (fun {_ _} hab => exactGood_factor (apBad_add (Pleft_subset_S S)) hab) j) =
      H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) j := by
    intro j
    rw [exactDegreePiece_finrank, generalJAp_survivor_card hq j]
  have hH1seq : (fun d => (ordinarySurvivors S S.Pleft d).card) =
      H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft) := by
    funext d
    exact H1Card_eq_H1Seq hq d
  have hH1std : StandardGradedHilbertFunction
      (H1Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (b2Count S S.Pleft) (vCount S S.Pleft) (wCount S S.Pleft)
        (zCount S S.Pleft)) := by
    rw [← hH1seq]
    exact isStandardGradedHilbertFunction_of_good (NumericalSemigroup.genOf S.Pleft)
      (fun d => ordinarySurvivors S S.Pleft d)
      (H1_hsurj S S.Pleft) (H1_hclosed S S.Pleft (Pleft_subset_S S))
      (by rw [ordinarySurvivors_zero]; simp)
  -- The `H₁'` part.
  have hH1'piece : ∀ j : ℕ, Module.finrank K
      (exactDegreePiece K S.Pleft (highTwoBad S S.Pleft)
        (fun {_ _} hab => exactGood_factor (highTwoBad_add (Pleft_subset_S S)) hab) j) =
      H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) j := by
    intro j
    rw [exactDegreePiece_finrank, generalJApHi_survivor_card hq j]
  have hH1'seq : (fun d => (goodH1' S S.Pleft d).card) =
      H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft) := by
    funext d
    exact H1'Card_eq_H1'Seq hq d
  have hH1'std : StandardGradedHilbertFunction
      (H1'Seq S.Pleft.card (aCount S S.Pleft) (uCount S S.Pleft)
        (vCount S S.Pleft) (wCount S S.Pleft) (zCount S S.Pleft)) := by
    rw [← hH1'seq]
    exact isStandardGradedHilbertFunction_of_good (NumericalSemigroup.genOf S.Pleft)
      (fun d => goodH1' S S.Pleft d)
      (H1'_hsurj S S.Pleft) (H1'_hclosed S S.Pleft (Pleft_subset_S S))
      (by
        unfold goodH1'
        rw [ordinarySurvivors_zero]
        simp [highTwoMultiple])
  -- The `H₂` part.
  have hH2piece : ∀ j : ℕ, Module.finrank K
      (cumulativeDegreePiece K S S.Pleft
        (fun {_ _} hab => cumulativeGoodFor_factor S (Pleft_subset_S S)
          (fun _ ha => Pleft_ge_mult ha) hab) j) =
      H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) j := by
    intro j
    rw [cumulativeDegreePiece_finrank, generalCumulative_survivor_card hq j]
  have hH2seq : (fun d => (cumSurvivors S S.Pleft d).card) =
      H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft) := by
    funext d
    exact H2Card_eq_H2Seq hq d
  have hH2std : StandardGradedHilbertFunction
      (H2Seq (S.p 1) (aCount S S.Pleft) (rCount S S.Pleft)
        (b4Count S S.Pleft)) := by
    rw [← hH2seq]
    exact isStandardGradedHilbertFunction_of_good (NumericalSemigroup.genOf S.Pleft)
      (fun d => cumSurvivors S S.Pleft d)
      (H2_hsurj S S.Pleft)
      (H2_hclosed S S.Pleft (Pleft_subset_S S) (fun _ ha => Pleft_ge_mult ha))
      (by rw [cumSurvivors_zero]; simp)
  exact ⟨⟨generalJAp_generated_in_degree_one K S, hH1piece, hH1std⟩,
    ⟨generalJApHi_generated_in_degree_one K S, hH1'piece, hH1'std⟩,
    ⟨cumulativeGeneral_generated_in_degree_one K S S.Pleft, hH2piece, hH2std⟩⟩


end NumericalSemigroup.Paper14
