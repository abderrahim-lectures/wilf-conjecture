import NumericalSemigroup.TauCetiTransport
import NumericalSemigroup.GeneralProfileQuotients
import NumericalSemigroup.MacaulayReal.Instantiate
import NumericalSemigroup.Q4Bands

/-!
# TauCeti-base transport of the general depth-four quotient layer

This file mirrors the quotient predicates/counts of `GeneralQ4` and
`GeneralProfileQuotients` natively on `AddSubmonoid ℕ`, proves their equality
with the project-`NS` versions under `TauCetiPath.toNS`, and supplies the
TauCeti versions of the `H₁`, `H₁'`, `H₂` Hilbert-function identities.
-/

open scoped BigOperators

set_option maxHeartbeats 800000

namespace NumericalSemigroup
namespace TauCetiQuotients

open AddSubmonoid TauCetiPath Section5

/-! ## 1. Native TauCeti quotient data -/

/-- `X_4 \ P` on the TauCeti base. -/
noncomputable def X4DTC (S : AddSubmonoid ℕ) : Finset ℕ :=
  (TauCetiPath.Xlevel S 4).filter (fun x => x ∉ TauCetiPath.primitives S)

/-- `a = |X₂ ∩ 2A|`. -/
noncomputable def aCountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 2 ∩ sumExact A 2).card

/-- `u = |X₃ ∩ 2A|`. -/
noncomputable def uCountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 3 ∩ sumExact A 2).card

/-- `r = |X₃ ∩ (3A \ 2A)|`. -/
noncomputable def rCountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 3 ∩ (sumExact A 3 \ sumExact A 2)).card

/-- `b₂ = |Y ∩ 2A|`, where `Y = X₄ ∩ D`. -/
noncomputable def b2CountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (X4DTC S ∩ sumExact A 2).card

/-- `b₃ = |Y ∩ (3A \ 2A)|`. -/
noncomputable def b3CountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (X4DTC S ∩ (sumExact A 3 \ sumExact A 2)).card

/-- `b₄ = |Y ∩ (4A \ 3A~)|`. -/
noncomputable def b4CountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (X4DTC S ∩ (sumExact A 4 \ sumLe A 3)).card

/-- `v = |X₃ ∩ 3A|`. -/
noncomputable def vCountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 3 ∩ sumExact A 3).card

/-- `w = |Y ∩ 3A|`. -/
noncomputable def wCountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (X4DTC S ∩ sumExact A 3).card

/-- `z = |Y ∩ 4A|`. -/
noncomputable def zCountTC (S : AddSubmonoid ℕ) (A : Finset ℕ) : ℕ :=
  (X4DTC S ∩ sumExact A 4).card

/-- Apéry monomials of exact degree `j` in the ordinary algebra, on the
TauCeti base. -/
noncomputable def ordinarySurvivorsTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j : ℕ) :
    Finset ℕ := by
  classical
  exact (sumExact A j).filter (fun ν => ν ∈ S.aperySet (TauCetiPath.mult S))

/-- Multiples of high degree-two monomials, on the TauCeti base. -/
def highTwoMultipleTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  2 ≤ j ∧ ∃ μ ∈ sumExact A 2, TauCetiPath.conductor S ≤ μ ∧
    ∃ γ ∈ sumExact A (j - 2), μ + γ = ν

/-- `H₁` as a survivor cardinality on the TauCeti base. -/
noncomputable def H1CardTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j : ℕ) : ℕ :=
  (ordinarySurvivorsTC S A j).card

/-- `H₁'` as a survivor cardinality on the TauCeti base. -/
noncomputable def H1'CardTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j : ℕ) : ℕ := by
  classical
  exact ((ordinarySurvivorsTC S A j).filter
    (fun ν => ¬ highTwoMultipleTC S A j ν)).card

/-- The three bad conditions for the cumulative quotient, on the TauCeti base. -/
def cumBadTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) ∨
  (TauCetiPath.mult S ≤ ν ∧ ν - TauCetiPath.mult S ∈ S) ∨
  (1 ≤ j ∧ ν ∈ sumExact A j ∧
    j * TauCetiPath.mult S + (TauCetiPath.mult S - TauCetiPath.rho S) ≤ ν)

/-- Cumulative survivors on the TauCeti base. -/
noncomputable def cumSurvivorsTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j : ℕ) :
    Finset ℕ := by
  classical
  exact (sumLe A j).filter (fun ν => ¬ cumBadTC S A j ν)

/-- `H₂` as a cumulative survivor cardinality on the TauCeti base. -/
noncomputable def H2CardTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j : ℕ) : ℕ :=
  (cumSurvivorsTC S A j).card

/-- `J_Ap` badness on the TauCeti base. -/
def apBadTC (S : AddSubmonoid ℕ) (j ν : ℕ) : Prop :=
  TauCetiPath.mult S ≤ ν ∧ ν - TauCetiPath.mult S ∈ S

/-! ## 2. Equality with the `NS` versions -/

lemma X4DTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    X4DTC S = Section5.X4D (TauCetiPath.toNS S hS hproper) := by
  classical
  ext x
  unfold X4DTC Section5.X4D
  simp only [Finset.mem_filter]
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 4]
  have hprim : TauCetiPath.primitives S =
      (TauCetiPath.toNS S hS hproper).primitives := by
    have h := NS.primitives_toAddSubmonoid (TauCetiPath.toNS S hS hproper)
    rwa [TauCetiPath.toAddSubmonoid_toNS] at h
  rw [hprim]

lemma X4DTC_eq' (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    Section5.X4D (TauCetiPath.toNS S hS hproper) = X4DTC S :=
  (X4DTC_eq S hS hproper).symm

lemma aCountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    aCountTC S A = GeneralQ4.aCount (TauCetiPath.toNS S hS hproper) A := by
  unfold aCountTC GeneralQ4.aCount
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 2]

lemma uCountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    uCountTC S A = GeneralQ4.uCount (TauCetiPath.toNS S hS hproper) A := by
  unfold uCountTC GeneralQ4.uCount
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 3]

lemma rCountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    rCountTC S A = GeneralQ4.rCount (TauCetiPath.toNS S hS hproper) A := by
  unfold rCountTC GeneralQ4.rCount
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 3]

lemma b2CountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    b2CountTC S A = GeneralQ4.b2Count (TauCetiPath.toNS S hS hproper) A := by
  unfold b2CountTC GeneralQ4.b2Count
  rw [X4DTC_eq' S hS hproper]

lemma b3CountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    b3CountTC S A = GeneralQ4.b3Count (TauCetiPath.toNS S hS hproper) A := by
  unfold b3CountTC GeneralQ4.b3Count
  rw [X4DTC_eq' S hS hproper]

lemma b4CountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    b4CountTC S A = GeneralQ4.b4Count (TauCetiPath.toNS S hS hproper) A := by
  unfold b4CountTC GeneralQ4.b4Count
  rw [X4DTC_eq' S hS hproper]

lemma vCountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    vCountTC S A = GeneralQ4.vCount (TauCetiPath.toNS S hS hproper) A := by
  unfold vCountTC GeneralQ4.vCount
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 3]

lemma wCountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    wCountTC S A = GeneralQ4.wCount (TauCetiPath.toNS S hS hproper) A := by
  unfold wCountTC GeneralQ4.wCount
  rw [X4DTC_eq' S hS hproper]

lemma zCountTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    zCountTC S A = GeneralQ4.zCount (TauCetiPath.toNS S hS hproper) A := by
  unfold zCountTC GeneralQ4.zCount
  rw [X4DTC_eq' S hS hproper]

lemma ordinarySurvivorsTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    ordinarySurvivorsTC S A j =
      GeneralQ4.ordinarySurvivors (TauCetiPath.toNS S hS hproper) A j := by
  classical
  ext ν
  unfold ordinarySurvivorsTC GeneralQ4.ordinarySurvivors
  simp only [Finset.mem_filter]
  have hmul : (TauCetiPath.toNS S hS hproper).mult = TauCetiPath.mult S :=
    TauCetiTransport.mult_toNS S hS hproper
  have hap : ν ∈ S.aperySet (TauCetiPath.mult S) ↔
      (TauCetiPath.toNS S hS hproper).IsApery ν := by
    have h := NS.isApery_iff_mem_aperySet
      (S := TauCetiPath.toNS S hS hproper) (x := ν)
    rw [TauCetiPath.toAddSubmonoid_toNS] at h
    rw [hmul] at h
    exact h
  rw [hap]

lemma highTwoMultipleTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j ν : ℕ) :
    highTwoMultipleTC S A j ν ↔
      GeneralQ4.highTwoMultiple (TauCetiPath.toNS S hS hproper) A j ν := by
  unfold highTwoMultipleTC GeneralQ4.highTwoMultiple
  rw [TauCetiTransport.conductor_toNS S hS hproper]

lemma H1CardTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    H1CardTC S A j = GeneralQ4.H1Card (TauCetiPath.toNS S hS hproper) A j := by
  unfold H1CardTC GeneralQ4.H1Card
  rw [ordinarySurvivorsTC_eq S hS hproper A j]

lemma H1'CardTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    H1'CardTC S A j = GeneralQ4.H1'Card (TauCetiPath.toNS S hS hproper) A j := by
  classical
  unfold H1'CardTC GeneralQ4.H1'Card
  rw [ordinarySurvivorsTC_eq S hS hproper A j]
  congr 1
  ext ν
  simp only [Finset.mem_filter]
  rw [highTwoMultipleTC_eq S hS hproper A j ν]

lemma cumBadTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j ν : ℕ) :
    cumBadTC S A j ν ↔
      Section5.cumBad (TauCetiPath.toNS S hS hproper) A j ν := by
  unfold cumBadTC Section5.cumBad
  rw [TauCetiTransport.mult_toNS S hS hproper, TauCetiPath.rho_toNS S hS hproper]
  rfl

lemma cumSurvivorsTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    cumSurvivorsTC S A j =
      Section5.cumSurvivors (TauCetiPath.toNS S hS hproper) A j := by
  classical
  ext ν
  unfold cumSurvivorsTC Section5.cumSurvivors
  simp only [Finset.mem_filter]
  rw [cumBadTC_eq S hS hproper A j ν]

lemma H2CardTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    H2CardTC S A j = GeneralQ4.H2Card (TauCetiPath.toNS S hS hproper) A j := by
  unfold H2CardTC GeneralQ4.H2Card
  rw [cumSurvivorsTC_eq S hS hproper A j]

lemma apBadTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j ν : ℕ) :
    apBadTC S j ν ↔ Section5.apBad
      (TauCetiPath.toNS S hS hproper) j ν := by
  unfold apBadTC Section5.apBad
  rw [TauCetiTransport.mult_toNS S hS hproper]
  rfl

/-! ## 3. TauCeti Hilbert-function identities -/

theorem H1Card_eq_H1Seq_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (hq : TauCetiPath.q S = 4) (j : ℕ) :
    H1CardTC S (TauCetiPath.Pleft S) j =
      GeneralQ4.H1Seq (TauCetiPath.Pleft S).card
        (aCountTC S (TauCetiPath.Pleft S)) (uCountTC S (TauCetiPath.Pleft S))
        (b2CountTC S (TauCetiPath.Pleft S)) (vCountTC S (TauCetiPath.Pleft S))
        (wCountTC S (TauCetiPath.Pleft S)) (zCountTC S (TauCetiPath.Pleft S)) j := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have h := GeneralQ4.H1Card_eq_H1Seq (S := T) hqT j
  have hP : T.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS hproper
  rw [hP] at h
  rw [H1CardTC_eq S hS hproper,
    aCountTC_eq S hS hproper, uCountTC_eq S hS hproper,
    b2CountTC_eq S hS hproper, vCountTC_eq S hS hproper,
    wCountTC_eq S hS hproper, zCountTC_eq S hS hproper]
  exact h

theorem H1'Card_eq_H1'Seq_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (hq : TauCetiPath.q S = 4) (j : ℕ) :
    H1'CardTC S (TauCetiPath.Pleft S) j =
      GeneralQ4.H1'Seq (TauCetiPath.Pleft S).card
        (aCountTC S (TauCetiPath.Pleft S)) (uCountTC S (TauCetiPath.Pleft S))
        (vCountTC S (TauCetiPath.Pleft S)) (wCountTC S (TauCetiPath.Pleft S))
        (zCountTC S (TauCetiPath.Pleft S)) j := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have h := GeneralQ4.H1'Card_eq_H1'Seq (S := T) hqT j
  have hP : T.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS hproper
  rw [hP] at h
  rw [H1'CardTC_eq S hS hproper,
    aCountTC_eq S hS hproper, uCountTC_eq S hS hproper,
    vCountTC_eq S hS hproper, wCountTC_eq S hS hproper,
    zCountTC_eq S hS hproper]
  exact h

theorem H2Card_eq_H2Seq_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (hq : TauCetiPath.q S = 4) (j : ℕ) :
    H2CardTC S (TauCetiPath.Pleft S) j =
      GeneralQ4.H2Seq (TauCetiPath.p S 1)
        (aCountTC S (TauCetiPath.Pleft S)) (rCountTC S (TauCetiPath.Pleft S))
        (b4CountTC S (TauCetiPath.Pleft S)) j := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have h := GeneralQ4.H2Card_eq_H2Seq (S := T) hqT j
  have hP : T.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS hproper
  have hp1 : T.p 1 = TauCetiPath.p S 1 := (FinalConditional.p_toNS S hS hproper 1).symm
  rw [hP] at h
  rw [hp1] at h
  rw [H2CardTC_eq S hS hproper,
    aCountTC_eq S hS hproper, rCountTC_eq S hS hproper,
    b4CountTC_eq S hS hproper]
  exact h


/-! ## 4. Quotient bases and degree-one generation on the TauCeti base -/

/-- `H₁'` badness on the TauCeti base. -/
def highTwoBadTC (S : AddSubmonoid ℕ) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  apBadTC S j ν ∨ highTwoMultipleTC S A j ν

lemma exactSurvivors_apBadTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    Section5.exactSurvivors A (apBadTC S) j =
      Section5.exactSurvivors A (Section5.apBad (TauCetiPath.toNS S hS hproper)) j := by
  classical
  ext ν
  simp only [Section5.mem_exactSurvivors]
  rw [apBadTC_eq S hS hproper j ν]

lemma highTwoBadTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j ν : ℕ) :
    highTwoBadTC S A j ν ↔
      GeneralQ4.highTwoBad (TauCetiPath.toNS S hS hproper) A j ν := by
  unfold highTwoBadTC GeneralQ4.highTwoBad
  rw [apBadTC_eq S hS hproper j ν, highTwoMultipleTC_eq S hS hproper A j ν]

lemma exactSurvivors_highTwoBadTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) (j : ℕ) :
    Section5.exactSurvivors A (highTwoBadTC S A) j =
      Section5.exactSurvivors A
        (GeneralQ4.highTwoBad (TauCetiPath.toNS S hS hproper) A) j := by
  classical
  ext ν
  simp only [Section5.mem_exactSurvivors]
  rw [highTwoBadTC_eq S hS hproper A j ν]

theorem generalJAp_survivor_card_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hq : TauCetiPath.q S = 4) (j : ℕ) :
    (Section5.exactSurvivors (TauCetiPath.Pleft S) (apBadTC S) j).card =
      GeneralQ4.H1Seq (TauCetiPath.Pleft S).card
        (aCountTC S (TauCetiPath.Pleft S)) (uCountTC S (TauCetiPath.Pleft S))
        (b2CountTC S (TauCetiPath.Pleft S)) (vCountTC S (TauCetiPath.Pleft S))
        (wCountTC S (TauCetiPath.Pleft S)) (zCountTC S (TauCetiPath.Pleft S)) j := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have h := GeneralQ4.generalJAp_survivor_card (S := T) hqT j
  dsimp only [T] at h
  rw [TauCetiPath.Pleft_toNS] at h
  rw [exactSurvivors_apBadTC_eq S hS hproper,
    aCountTC_eq S hS hproper, uCountTC_eq S hS hproper,
    b2CountTC_eq S hS hproper, vCountTC_eq S hS hproper,
    wCountTC_eq S hS hproper, zCountTC_eq S hS hproper]
  exact h

theorem generalJApHi_survivor_card_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hq : TauCetiPath.q S = 4) (j : ℕ) :
    (Section5.exactSurvivors (TauCetiPath.Pleft S)
      (highTwoBadTC S (TauCetiPath.Pleft S)) j).card =
      GeneralQ4.H1'Seq (TauCetiPath.Pleft S).card
        (aCountTC S (TauCetiPath.Pleft S)) (uCountTC S (TauCetiPath.Pleft S))
        (vCountTC S (TauCetiPath.Pleft S)) (wCountTC S (TauCetiPath.Pleft S))
        (zCountTC S (TauCetiPath.Pleft S)) j := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have h := GeneralQ4.generalJApHi_survivor_card (S := T) hqT j
  dsimp only [T] at h
  rw [TauCetiPath.Pleft_toNS] at h
  rw [exactSurvivors_highTwoBadTC_eq S hS hproper,
    aCountTC_eq S hS hproper, uCountTC_eq S hS hproper,
    vCountTC_eq S hS hproper, wCountTC_eq S hS hproper,
    zCountTC_eq S hS hproper]
  exact h

theorem generalCumulative_survivor_card_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hq : TauCetiPath.q S = 4) (j : ℕ) :
    (cumSurvivorsTC S (TauCetiPath.Pleft S) j).card =
      GeneralQ4.H2Seq (TauCetiPath.p S 1)
        (aCountTC S (TauCetiPath.Pleft S)) (rCountTC S (TauCetiPath.Pleft S))
        (b4CountTC S (TauCetiPath.Pleft S)) j := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have h := GeneralQ4.generalCumulative_survivor_card (S := T) hqT j
  dsimp only [T] at h
  rw [TauCetiPath.Pleft_toNS] at h
  have hp1 : (TauCetiPath.toNS S hS hproper).p 1 = TauCetiPath.p S 1 :=
    (FinalConditional.p_toNS S hS hproper 1).symm
  rw [hp1] at h
  rw [cumSurvivorsTC_eq S hS hproper,
    aCountTC_eq S hS hproper, rCountTC_eq S hS hproper,
    b4CountTC_eq S hS hproper]
  exact h

theorem generalJAp_generated_in_degree_one_tauCeti (K : Type*) [Field K]
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    Algebra.adjoin K (Section5.exactDegreeOneGenerators K
      (TauCetiPath.Pleft S) (apBadTC S)) = ⊤ := by
  let T := TauCetiPath.toNS S hS hproper
  have h := GeneralQ4.generalJAp_generated_in_degree_one K T
  have hbad : apBadTC S = Section5.apBad (TauCetiPath.toNS S hS hproper) := by
    funext j ν
    exact propext (apBadTC_eq S hS hproper j ν)
  dsimp only [T] at h
  rw [TauCetiPath.Pleft_toNS] at h
  rw [hbad]
  exact h

theorem generalJApHi_generated_in_degree_one_tauCeti (K : Type*) [Field K]
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    Algebra.adjoin K (Section5.exactDegreeOneGenerators K
      (TauCetiPath.Pleft S) (highTwoBadTC S (TauCetiPath.Pleft S))) = ⊤ := by
  let T := TauCetiPath.toNS S hS hproper
  have h := GeneralQ4.generalJApHi_generated_in_degree_one K T
  have hbad : highTwoBadTC S (TauCetiPath.Pleft S) =
      GeneralQ4.highTwoBad (TauCetiPath.toNS S hS hproper) (TauCetiPath.Pleft S) := by
    funext j ν
    exact propext (highTwoBadTC_eq S hS hproper (TauCetiPath.Pleft S) j ν)
  dsimp only [T] at h
  rw [TauCetiPath.Pleft_toNS] at h
  rw [hbad]
  exact h

/-! ### The general cumulative quotient -/

/-- Good monomials of the general cumulative quotient on the TauCeti base. -/
noncomputable def cumulativeGoodForTC (S : AddSubmonoid ℕ) (A : Finset ℕ) :
    Set (monSubmonoid A) :=
  {p | ¬ cumBadTC S A p.1.1 p.1.2}

/-- The general cumulative quotient algebra over `K` on the TauCeti base. -/
noncomputable abbrev CumulativeGeneralAlgebraTC (K : Type*) [Field K]
    (S : AddSubmonoid ℕ) (A : Finset ℕ) :=
  AddMonoidAlgebra K (monSubmonoid A) ⧸
    MonomialQuotient.badIdeal (K := K) (cumulativeGoodForTC S A)

/-- Degree-one generators of the general cumulative quotient on the TauCeti base. -/
noncomputable def cumulativeDegreeOneGeneratorsForTC (K : Type*) [Field K]
    (S : AddSubmonoid ℕ) (A : Finset ℕ) :
    Set (CumulativeGeneralAlgebraTC K S A) :=
  {x | ∃ p : monSubmonoid A, p.1.1 = 1 ∧
    x = Submodule.Quotient.mk (AddMonoidAlgebra.single p (1 : K))}

lemma cumulativeGoodForTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (A : Finset ℕ) :
    cumulativeGoodForTC S A =
      GeneralQ4.cumulativeGoodFor (TauCetiPath.toNS S hS hproper) A := by
  ext p
  simp only [cumulativeGoodForTC, GeneralQ4.cumulativeGoodFor, Set.mem_ofPred_eq]
  rw [cumBadTC_eq S hS hproper A p.1.1 p.1.2]

#print axioms X4DTC_eq
#print axioms H1Card_eq_H1Seq_tauCeti
#print axioms H1'Card_eq_H1'Seq_tauCeti
#print axioms H2Card_eq_H2Seq_tauCeti
#print axioms generalJAp_survivor_card_tauCeti
#print axioms generalJApHi_survivor_card_tauCeti
#print axioms generalCumulative_survivor_card_tauCeti
#print axioms generalJAp_generated_in_degree_one_tauCeti
#print axioms generalJApHi_generated_in_degree_one_tauCeti

/-! ## 5. Concentrated counts and the integer-Macaulay instantiation -/

/-- `u = |X₃ ∩ 2X₁|` on the TauCeti base (concentrated notation). -/
noncomputable def uTC (S : AddSubmonoid ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 3 ∩ sumExact (TauCetiPath.Xlevel S 1) 2).card

/-- `v = |X₃ ∩ 3X₁|` on the TauCeti base. -/
noncomputable def vTC (S : AddSubmonoid ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 3 ∩ sumExact (TauCetiPath.Xlevel S 1) 3).card

/-- `w = |X₄ ∩ D ∩ 3X₁|` on the TauCeti base. -/
noncomputable def wTC (S : AddSubmonoid ℕ) : ℕ :=
  (X4DTC S ∩ sumExact (TauCetiPath.Xlevel S 1) 3).card

/-- `z = |X₄ ∩ D ∩ 4X₁|` on the TauCeti base. -/
noncomputable def zTC (S : AddSubmonoid ℕ) : ℕ :=
  (X4DTC S ∩ sumExact (TauCetiPath.Xlevel S 1) 4).card

/-- `ov₃ = |X₃ ∩ 2X₁ ∩ 3X₁|` on the TauCeti base. -/
noncomputable def ov3TC (S : AddSubmonoid ℕ) : ℕ :=
  (TauCetiPath.Xlevel S 3 ∩ sumExact (TauCetiPath.Xlevel S 1) 2 ∩
    sumExact (TauCetiPath.Xlevel S 1) 3).card

/-- `ov₄ = |X₄ ∩ D ∩ 3X₁ ∩ 4X₁|` on the TauCeti base. -/
noncomputable def ov4TC (S : AddSubmonoid ℕ) : ℕ :=
  (X4DTC S ∩ sumExact (TauCetiPath.Xlevel S 1) 3 ∩
    sumExact (TauCetiPath.Xlevel S 1) 4).card

lemma uTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    uTC S = Section5.u (TauCetiPath.toNS S hS hproper) := by
  unfold uTC Section5.u
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 3,
    ← TauCetiPath.Xlevel_toNS S hS hproper 1]

lemma vTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    vTC S = Section5.v (TauCetiPath.toNS S hS hproper) := by
  unfold vTC Section5.v
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 3,
    ← TauCetiPath.Xlevel_toNS S hS hproper 1]

lemma wTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    wTC S = Section5.w (TauCetiPath.toNS S hS hproper) := by
  unfold wTC Section5.w
  rw [X4DTC_eq' S hS hproper, ← TauCetiPath.Xlevel_toNS S hS hproper 1]

lemma zTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    zTC S = Section5.z (TauCetiPath.toNS S hS hproper) := by
  unfold zTC Section5.z
  rw [X4DTC_eq' S hS hproper, ← TauCetiPath.Xlevel_toNS S hS hproper 1]

lemma ov3TC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    ov3TC S = Section5.ov3 (TauCetiPath.toNS S hS hproper) := by
  unfold ov3TC Section5.ov3
  rw [← TauCetiPath.Xlevel_toNS S hS hproper 3,
    ← TauCetiPath.Xlevel_toNS S hS hproper 1]

lemma ov4TC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    ov4TC S = Section5.ov4 (TauCetiPath.toNS S hS hproper) := by
  unfold ov4TC Section5.ov4
  rw [X4DTC_eq' S hS hproper, ← TauCetiPath.Xlevel_toNS S hS hproper 1]

/-- `(1,k-1,α₂,v,z,0,...)` on the TauCeti base. -/
noncomputable def lemmaOneHTC (S : AddSubmonoid ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => (TauCetiPath.Pleft S).card - 1
  | 2 => TauCetiPath.alpha S 2
  | 3 => vTC S
  | 4 => zTC S
  | _ => 0

/-- `(1,k-1,α₂+u,v+w,z,0,...)` on the TauCeti base. -/
noncomputable def lemmaTwoHTC (S : AddSubmonoid ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => (TauCetiPath.Pleft S).card - 1
  | 2 => TauCetiPath.alpha S 2 + uTC S
  | 3 => vTC S + wTC S
  | 4 => zTC S
  | _ => 0

/-- `(1,k-1,α₂,v-ov₃,z-ov₄,0,...)` on the TauCeti base. -/
noncomputable def lemmaThreeHTC (S : AddSubmonoid ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => (TauCetiPath.Pleft S).card - 1
  | 2 => TauCetiPath.alpha S 2
  | 3 => vTC S - ov3TC S
  | 4 => zTC S - ov4TC S
  | _ => 0

lemma lemmaOneHTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    lemmaOneHTC S = GeneralQ4Infrastructure.lemmaOneH
      (TauCetiPath.toNS S hS hproper) := by
  funext j
  by_cases hj : j < 5
  · interval_cases j <;>
      simp [lemmaOneHTC, GeneralQ4Infrastructure.lemmaOneH,
        TauCetiPath.Pleft_toNS, TauCetiPath.alpha_toNS,
        vTC_eq S hS hproper, zTC_eq S hS hproper]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
    simp [lemmaOneHTC, GeneralQ4Infrastructure.lemmaOneH]

lemma lemmaTwoHTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    lemmaTwoHTC S = GeneralQ4Infrastructure.lemmaTwoH
      (TauCetiPath.toNS S hS hproper) := by
  funext j
  by_cases hj : j < 5
  · interval_cases j <;>
      simp [lemmaTwoHTC, GeneralQ4Infrastructure.lemmaTwoH,
        TauCetiPath.Pleft_toNS, TauCetiPath.alpha_toNS,
        uTC_eq S hS hproper, vTC_eq S hS hproper,
        wTC_eq S hS hproper, zTC_eq S hS hproper]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
    simp [lemmaTwoHTC, GeneralQ4Infrastructure.lemmaTwoH]

lemma lemmaThreeHTC_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    lemmaThreeHTC S = GeneralQ4Infrastructure.lemmaThreeH
      (TauCetiPath.toNS S hS hproper) := by
  funext j
  by_cases hj : j < 5
  · interval_cases j <;>
      simp [lemmaThreeHTC, GeneralQ4Infrastructure.lemmaThreeH,
        TauCetiPath.Pleft_toNS, TauCetiPath.alpha_toNS,
        vTC_eq S hS hproper, zTC_eq S hS hproper,
        ov3TC_eq S hS hproper, ov4TC_eq S hS hproper]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
    simp [lemmaThreeHTC, GeneralQ4Infrastructure.lemmaThreeH]

/-- Concentrated Theorem C from integer Macaulay for the three explicit
quotient sequences, on the TauCeti base. -/
theorem theorem_C_of_integerMacaulay_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hq : TauCetiPath.q S = 4) (hconc : TauCetiPath.IsConcentrated S)
    (hk : 4 ≤ TauCetiPath.nLeft S)
    (M1 : MacaulayReal.IntegerMacaulay (lemmaOneHTC S))
    (M2 : MacaulayReal.IntegerMacaulay (lemmaTwoHTC S))
    (M3 : MacaulayReal.IntegerMacaulay (lemmaThreeHTC S)) :
    (4 : ℤ) * (TauCetiPath.alpha S 4 : ℤ) ≤
      (Section5.R (TauCetiPath.Pleft S).card : ℤ) +
        (2 * ((TauCetiPath.Pleft S).card : ℤ) - 4) * (TauCetiPath.alpha S 2 : ℤ) +
        (((TauCetiPath.Pleft S).card : ℤ) - 4) * (TauCetiPath.alpha S 3 : ℤ) := by
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 4 := by
    dsimp only [T]; rw [TauCetiPath.q_toNS]; exact hq
  have hconcT : T.Pleft = Section5.firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hkT : 4 ≤ T.Pleft.card := by
    dsimp only [T]; rw [TauCetiPath.Pleft_toNS]; exact hk
  have M1' : MacaulayReal.IntegerMacaulay (GeneralQ4Infrastructure.lemmaOneH T) := by
    dsimp only [T]
    rw [← lemmaOneHTC_eq S hS hproper]
    exact M1
  have M2' : MacaulayReal.IntegerMacaulay (GeneralQ4Infrastructure.lemmaTwoH T) := by
    dsimp only [T]
    rw [← lemmaTwoHTC_eq S hS hproper]
    exact M2
  have M3' : MacaulayReal.IntegerMacaulay (GeneralQ4Infrastructure.lemmaThreeH T) := by
    dsimp only [T]
    rw [← lemmaThreeHTC_eq S hS hproper]
    exact M3
  have h := GeneralQ4Infrastructure.theorem_C_of_integerMacaulay T
    hqT hconcT hkT M1' M2' M3'
  dsimp only [T] at h
  simpa [TauCetiPath.alpha_toNS, TauCetiPath.Pleft_toNS] using h

theorem condensedMacaulay_H1Card_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) (A : Finset ℕ)
    (hM : MacaulayReal.IntegerMacaulay (H1CardTC S A)) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun j => (H1CardTC S A j : ℝ)) := by
  have hfun : H1CardTC S A = GeneralQ4.H1Card (TauCetiPath.toNS S hS hproper) A :=
    funext (fun j => H1CardTC_eq S hS hproper A j)
  have hM' : MacaulayReal.IntegerMacaulay
      (GeneralQ4.H1Card (TauCetiPath.toNS S hS hproper) A) := by
    rwa [← hfun]
  have h := NumericalSemigroup.GeneralQ4.condensedMacaulay_H1Card
    (S := TauCetiPath.toNS S hS hproper) (A := A) hM'
  simpa [hfun] using h

theorem condensedMacaulay_H1'Card_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) (A : Finset ℕ)
    (hM : MacaulayReal.IntegerMacaulay (H1'CardTC S A)) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun j => (H1'CardTC S A j : ℝ)) := by
  have hfun : H1'CardTC S A = GeneralQ4.H1'Card (TauCetiPath.toNS S hS hproper) A :=
    funext (fun j => H1'CardTC_eq S hS hproper A j)
  have hM' : MacaulayReal.IntegerMacaulay
      (GeneralQ4.H1'Card (TauCetiPath.toNS S hS hproper) A) := by
    rwa [← hfun]
  have h := NumericalSemigroup.GeneralQ4.condensedMacaulay_H1'Card
    (S := TauCetiPath.toNS S hS hproper) (A := A) hM'
  simpa [hfun] using h

theorem condensedMacaulay_H2Card_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) (A : Finset ℕ)
    (hM : MacaulayReal.IntegerMacaulay (H2CardTC S A)) :
    GeneralQ4Infrastructure.CondensedMacaulay (fun j => (H2CardTC S A j : ℝ)) := by
  have hfun : H2CardTC S A = GeneralQ4.H2Card (TauCetiPath.toNS S hS hproper) A :=
    funext (fun j => H2CardTC_eq S hS hproper A j)
  have hM' : MacaulayReal.IntegerMacaulay
      (GeneralQ4.H2Card (TauCetiPath.toNS S hS hproper) A) := by
    rwa [← hfun]
  have h := NumericalSemigroup.GeneralQ4.condensedMacaulay_H2Card
    (S := TauCetiPath.toNS S hS hproper) (A := A) hM'
  simpa [hfun] using h

#print axioms theorem_C_of_integerMacaulay_tauCeti
#print axioms condensedMacaulay_H1Card_tauCeti
#print axioms condensedMacaulay_H1'Card_tauCeti
#print axioms condensedMacaulay_H2Card_tauCeti

end TauCetiQuotients
end NumericalSemigroup
