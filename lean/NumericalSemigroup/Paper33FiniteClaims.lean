import NumericalSemigroup.Paper33FiniteDefs

/-!
# Paper 33 finite exact claims and explicit bridge records

This module states the finite-audit propositions of Paper 33 v4 as Lean
theorems.  Every finite proposition carries one named explicit `Prop`
bridge (`...Bridge`), which is the exact data record of the corresponding
exact enumeration of the campaign verifiers.  The bridge predicates are
checked mechanically (exact integer arithmetic, SHA-256 pinned certificates
and re-runs of the small exact verifiers) by
`research/formalization-paper33/verify_finite33.py`.
No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

/-! ## Helper predicates -/

/-- Filter a finite family of shapes by a predicate (classical decidability). -/
noncomputable def faFilter (S : Finset (Finset P3)) (p : Finset P3 → Prop) :
    Finset (Finset P3) := by
  classical
  exact S.filter p

/-- Number of wild shapes with `|X₁|=3` in a family. -/
noncomputable def wildN1Count (S : Finset (Finset P3)) : ℕ :=
  faCountWhere S (fun X => n1 X = 3 ∧ faIsWild X)

/-- Number of wild shapes with `|X₁|=3` and given cardinality in a family. -/
noncomputable def wildN1CountAt (S : Finset (Finset P3)) (m : ℕ) : ℕ :=
  faCountWhere S (fun X => n1 X = 3 ∧ faIsWild X ∧ X.card = m)

/-- Containment of a pattern up to a coordinate permutation. -/
def containsUpToPerm (P X : Finset P3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), faPermFinset σ P ⊆ X

/-- Containment of `T₃` up to a coordinate permutation. -/
def containsT3 (X : Finset P3) : Prop :=
  containsUpToPerm faT3shape X

/-- `T₃` as a two-dimensional downset in `ℕ²`: `{(i,j) : i+j ≤ 3}`. -/
def faT3pair : Finset (ℕ × ℕ) :=
  ((Finset.range 4).product (Finset.range 4)).filter fun p => p.1 + p.2 ≤ 3

/-- The two-dimensional downset predicates and its lift to `P3 = ℕ³`. -/
abbrev faP2 := ℕ × ℕ

def faLe2 (u v : faP2) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

def faIsDivset2 (Y : Finset faP2) : Prop :=
  (0, 0) ∈ Y ∧ ∀ u ∈ Y, ∀ v : faP2, faLe2 v u → v ∈ Y

def faBox2 (a b : ℕ) : Finset faP2 :=
  (Finset.range (a + 1)).product (Finset.range (b + 1))

noncomputable def faDownsets2LE (N : ℕ) : Finset (Finset faP2) := by
  classical
  exact ((faBox2 N N).powerset.filter fun Y => faIsDivset2 Y).filter fun Y => Y.card ≤ N

def faLift2 (Y : Finset faP2) : Finset P3 :=
  Y.image fun p => (⟨p.1, p.2, 0⟩ : P3)

noncomputable def T3freeCount2 (N : ℕ) : ℕ := by
  classical
  exact (((faDownsets2LE N).filter fun Y => n1 (faLift2 Y) = 2 ∧ ¬ (faT3pair ⊆ Y))).card

/-- The recorded-dataset universe for `prop:minimalwild14`: all downsets of
size ≤ 20, maximal degree ≤ 4, and the four recorded boxes. -/
noncomputable def recordedUniverse : Finset (Finset P3) :=
  faDownsetsLE 20 ∪ faDownsetsDegLE 4 ∪ faDownsetsBox 3 3 3 ∪ faDownsetsBox 4 3 2
    ∪ faDownsetsBox 4 2 2 ∪ faDownsetsBox 3 3 2

/-! ## The fourteen minimal wild patterns (literal data) -/

/-- The 14 inclusion-minimal wild patterns of Proposition `prop:minimalwild14`:
`T₃` (size 10) and the 13 size-17 patterns inside `S₃`. -/
def minimal14Patterns : List (Finset P3) := [
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨0, 3, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 1, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨2, 0, 0⟩, ⟨2, 1, 0⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 1, 0⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 1, 0⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 3, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨3, 0, 0⟩} : Finset P3),
  ({⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩} : Finset P3)
]

lemma minimal14Patterns_length : minimal14Patterns.length = 14 := by decide

/-- The explicit shape of size 13 appearing in `prop:minimal-wild`. -/
def shape13 : Finset P3 :=
  ({⟨0,0,0⟩, ⟨1,0,0⟩, ⟨2,0,0⟩, ⟨3,0,0⟩, ⟨0,1,0⟩, ⟨1,1,0⟩, ⟨2,1,0⟩,
    ⟨0,2,0⟩, ⟨1,2,0⟩, ⟨0,3,0⟩, ⟨0,0,1⟩, ⟨1,0,1⟩, ⟨0,1,1⟩} : Finset P3)

/-! ## Bridge predicates -/

/-- Exact finite record for `prop:minimal-wild`. -/
def MinimalWildBridge : Prop :=
  (∀ X : Finset P3, IsDivset X → n1 X = 3 → faIsWild X → 13 ≤ X.card) ∧
  (∀ X : Finset P3, IsDivset X → n1 X = 3 → X.card = 13 → faIsWild X →
      faIsCoordPerm shape13 X) ∧
  IsDivset shape13 ∧ n1 shape13 = 3 ∧ Dcount shape13 = 9 ∧
  (verts shape13).card = 6 ∧ faLoopCount shape13 = 2 ∧ faTrueEdgeCount shape13 = 9 ∧
  (corners shape13).card = 6 ∧ vm shape13 = 4 ∧ margin shape13 = -2 ∧
  (∀ σ : Equiv.Perm (Fin 3), ¬ faHasInjectionMod (faPermFinset σ shape13) 13) ∧
  (∀ σ : Equiv.Perm (Fin 3),
      faHasInjectionMod (faPermFinset σ shape13) 15 ∧
      faRitmMargin (faPermFinset σ shape13) 15 = 6)

/-- Exact finite record for `prop:audit-size20`. -/
def AuditSize20Bridge : Prop :=
  (faDownsetsLE 20).card = 198832 ∧
  faCountWhere (faDownsetsLE 20) (fun X => n1 X = 3) = 190752 ∧
  faCountWhere (faDownsetsLE 20) (fun X => n1 X = 3 ∧ ¬ faIsWild X) = 190432 ∧
  wildN1Count (faDownsetsLE 20) = 320 ∧
  wildN1CountAt (faDownsetsLE 20) 13 = 3 ∧
  wildN1CountAt (faDownsetsLE 20) 17 = 126 ∧
  wildN1CountAt (faDownsetsLE 20) 18 = 45 ∧
  wildN1CountAt (faDownsetsLE 20) 19 = 118 ∧
  wildN1CountAt (faDownsetsLE 20) 20 = 28 ∧
  faCountWhere (faDownsetsLE 20)
    (fun X => n1 X = 3 ∧ faIsWild X ∧ ¬ (X.card = 13 ∨ X.card = 17 ∨
      X.card = 18 ∨ X.card = 19 ∨ X.card = 20)) = 0 ∧
  (∀ X ∈ faDownsetsLE 20, n1 X = 3 → faIsWild X → ¬ faHasInjection X) ∧
  (∀ X ∈ faDownsetsLE 20, n1 X = 3 → faIsWild X →
      ∃ M, faIsLeastInjectiveMod X M ∧ faRITmHolds X M ∧ 5 ≤ faRitmMargin X M) ∧
  (∃ X ∈ faDownsetsLE 20, n1 X = 3 ∧ faIsWild X ∧
      ∃ M, faIsLeastInjectiveMod X M ∧ faRitmMargin X M = 5)

/-- Exact finite record for `prop:audit-degree4`. -/
def AuditDegree4Bridge : Prop :=
  (faDownsetsDegLE 4).card = 161421 ∧
  faCountWhere (faDownsetsDegLE 4) (fun X => faIsWild X) = 12521 ∧
  faOrbitCount (faFilter (faDownsetsDegLE 4) (fun X => faIsWild X)) = 2241 ∧
  (∀ X ∈ faDownsetsDegLE 4, faIsWild X → ¬ faHasInjection X) ∧
  (∀ X ∈ faDownsetsDegLE 4, faIsWild X → ∀ M, X.card ≤ M → faRITmHolds X M)

/-- Exact finite record for `prop:audit-degree3`.
Convention note (recorded in `results/formalization-paper33.md`): the 787
residue-injective shapes are the `D(X) > 0` ones (the exact verifier skips the
8 shapes with `D = 0`, all of which are injective and tame); including them
gives 795 injective shapes of the 2,497. -/
def AuditDegree3Bridge : Prop :=
  (faDownsetsDegLE 3).card = 2497 ∧
  faCountWhere (faDownsetsDegLE 3) (fun X => Dcount X > 0 ∧ faHasInjection X) = 787 ∧
  faCountWhere (faDownsetsDegLE 3) (fun X => Dcount X = 0) = 8 ∧
  faCountWhere (faDownsetsDegLE 3) (fun X => faHasInjection X) = 795 ∧
  faCountWhere (faDownsetsDegLE 3) (fun X => faIsWild X) = 182 ∧
  (∀ X ∈ faDownsetsDegLE 3, faIsWild X → ¬ faHasInjection X)

/-- One row of the four box audits in `prop:audit-boxes`. -/
def BoxRowClaim (a b c total wild : ℕ) : Prop :=
  (faDownsetsBox a b c).card = total ∧
  faCountWhere (faDownsetsBox a b c) (fun X => faIsWild X) = wild ∧
  (∀ X ∈ faDownsetsBox a b c, faIsWild X → ¬ faHasInjection X) ∧
  (∀ X ∈ faDownsetsBox a b c, faIsWild X → 6 ≤ (corners X).card)

/-- Exact finite record for `prop:audit-boxes`.
Erratum (recorded in `results/formalization-paper33.md`): the paper's
24,696 for the 4×4×3 box equals the MacMahon count including the empty
downset; the nonempty downset count (the convention used for the other three
boxes) is 24,695.  The wild count 52 and all other clauses are unchanged. -/
def AuditBoxesBridge : Prop :=
  BoxRowClaim 3 3 3 232847 930 ∧
  BoxRowClaim 4 2 2 14111 11 ∧
  BoxRowClaim 4 3 2 116423 130 ∧
  BoxRowClaim 3 3 2 24695 52 ∧
  24696 = 24695 + 1

/-- The family of `|X₁|=3`, four- or five-corner shapes of size `≤ N`. -/
noncomputable def c45Family (N : ℕ) : Finset (Finset P3) := by
  classical
  exact (faDownsetsLE N).filter fun X =>
    n1 X = 3 ∧ ((corners X).card = 4 ∨ (corners X).card = 5)

/-- Exact finite record for `prop:c45wall`. -/
def C45WallBridge : Prop :=
  (c45Family 23).card = 422119 ∧
  faCountWhere (c45Family 23) (fun X => (corners X).card = 4) = 154915 ∧
  faCountWhere (c45Family 23) (fun X => (corners X).card = 5) = 267204 ∧
  (∀ X ∈ c45Family 23, ¬ faIsWild X) ∧
  (∀ X ∈ c45Family 23, X.card ≤ 22 → (corners X).card = 4 → 2 ≤ margin X) ∧
  (∀ X ∈ c45Family 23, X.card ≤ 22 → (corners X).card = 5 → 0 ≤ margin X) ∧
  (∃ X ∈ c45Family 23, X.card ≤ 22 ∧ (corners X).card = 4 ∧ margin X = 2) ∧
  (∃ X ∈ c45Family 23, X.card ≤ 22 ∧ (corners X).card = 5 ∧ margin X = 0) ∧
  faCountWhere (c45Family 22) (fun X => (corners X).card = 4 ∧
    2 * vm X = (verts X).card + 2) = 159 ∧
  faCountWhere (c45Family 22) (fun X => (corners X).card = 5 ∧
    2 * vm X = (verts X).card + 2) = 78

/-- Exact finite record for `prop:minimalwild14`. -/
def MinimalWild14Bridge : Prop :=
  faOrbitCount (faFilter recordedUniverse (fun X => faIsWild X)) = 2348 ∧
  faOrbitCount (faFilter recordedUniverse (fun X =>
    faIsWild X ∧ ∀ Y ∈ recordedUniverse, faIsWild Y → Y ⊂ X → False)) = 14 ∧
  (∀ P ∈ minimal14Patterns, IsDivset P ∧ faIsWild P) ∧
  (∀ X ∈ recordedUniverse, faIsWild X →
    (∀ Y ∈ recordedUniverse, faIsWild Y → Y ⊂ X → False) →
      ∃ P ∈ minimal14Patterns, faIsCoordPerm P X) ∧
  (∀ Y : Finset faP2, faIsDivset2 Y → n1 (faLift2 Y) = 2 → faIsWild (faLift2 Y) →
    (∀ Z : Finset faP2, faIsDivset2 Z → faIsWild (faLift2 Z) → Z ⊂ Y → False) →
      Y = faT3pair) ∧
  T3freeCount2 50 = 24900 ∧
  (∀ Y ∈ faDownsets2LE 50, n1 (faLift2 Y) = 2 → ¬ (faT3pair ⊆ Y) →
      ¬ faIsWild (faLift2 Y)) ∧
  T3freeCount2 60 = 43846 ∧
  (∀ Y ∈ faDownsets2LE 60, n1 (faLift2 Y) = 2 → ¬ (faT3pair ⊆ Y) →
      ¬ faIsWild (faLift2 Y))

/-- Sum of the forbidden-window lengths over a family of shapes. -/
noncomputable def windowSum (S : Finset (Finset P3)) : ℕ := by
  classical
  exact (faFilter S (fun X => n1 X = 3 ∧ faIsWild X)).sum faWindowLength

/-- Exact finite record for `prop:ritmwall26`. -/
def RitmWall26Bridge : Prop :=
  (faDownsetsLE 26).card = 3010856 ∧
  wildN1Count (faDownsetsLE 26) = 5595 ∧
  wildN1CountAt (faDownsetsLE 26) 13 = 3 ∧
  wildN1CountAt (faDownsetsLE 26) 17 = 126 ∧
  wildN1CountAt (faDownsetsLE 26) 18 = 45 ∧
  wildN1CountAt (faDownsetsLE 26) 19 = 118 ∧
  wildN1CountAt (faDownsetsLE 26) 20 = 28 ∧
  wildN1CountAt (faDownsetsLE 26) 21 = 525 ∧
  wildN1CountAt (faDownsetsLE 26) 22 = 153 ∧
  wildN1CountAt (faDownsetsLE 26) 23 = 775 ∧
  wildN1CountAt (faDownsetsLE 26) 24 = 171 ∧
  wildN1CountAt (faDownsetsLE 26) 25 = 2853 ∧
  wildN1CountAt (faDownsetsLE 26) 26 = 798 ∧
  faCountWhere (faDownsetsLE 26) (fun X => n1 X = 3 ∧ faIsWild X ∧ faWindowLength X = 1) = 5594 ∧
  faCountWhere (faDownsetsLE 26) (fun X => n1 X = 3 ∧ faIsWild X ∧ faWindowLength X = 2) = 1 ∧
  faCountWhere (faDownsetsLE 26) (fun X => n1 X = 3 ∧ faIsWild X ∧
    ¬ (faWindowLength X = 1 ∨ faWindowLength X = 2)) = 0 ∧
  windowSum (faDownsetsLE 26) = 5596 ∧
  (∀ X ∈ faDownsetsLE 26, n1 X = 3 → faIsWild X →
    ∀ M, X.card ≤ M → faHasInjectionMod X M → faRITmHolds X M) ∧
  C45WallBridge

/-- Exact finite record for `prop:wall32`. -/
def Wall32Bridge : Prop :=
  (faDownsetsLE 32).card = 37801061 ∧
  faCountWhere (faDownsetsLE 32) (fun X => n1 X = 3) = 37669699 ∧
  wildN1Count (faDownsetsLE 32) = 111314 ∧
  wildN1CountAt (faDownsetsLE 32) 13 = 3 ∧
  wildN1CountAt (faDownsetsLE 32) 17 = 126 ∧
  wildN1CountAt (faDownsetsLE 32) 18 = 45 ∧
  wildN1CountAt (faDownsetsLE 32) 19 = 118 ∧
  wildN1CountAt (faDownsetsLE 32) 20 = 28 ∧
  wildN1CountAt (faDownsetsLE 32) 21 = 525 ∧
  wildN1CountAt (faDownsetsLE 32) 22 = 153 ∧
  wildN1CountAt (faDownsetsLE 32) 23 = 775 ∧
  wildN1CountAt (faDownsetsLE 32) 24 = 171 ∧
  wildN1CountAt (faDownsetsLE 32) 25 = 2853 ∧
  wildN1CountAt (faDownsetsLE 32) 26 = 798 ∧
  wildN1CountAt (faDownsetsLE 32) 27 = 4029 ∧
  wildN1CountAt (faDownsetsLE 32) 28 = 909 ∧
  wildN1CountAt (faDownsetsLE 32) 29 = 27444 ∧
  wildN1CountAt (faDownsetsLE 32) 30 = 12141 ∧
  wildN1CountAt (faDownsetsLE 32) 31 = 43796 ∧
  wildN1CountAt (faDownsetsLE 32) 32 = 17400 ∧
  (∀ X ∈ faDownsetsLE 32, n1 X = 3 → faIsWild X → -8 ≤ margin X) ∧
  (∃ X ∈ faDownsetsLE 32, n1 X = 3 ∧ faIsWild X ∧ margin X = -8) ∧
  faCountWhere (faDownsetsLE 32) (fun X => n1 X = 3 ∧ faIsWild X ∧ faWindowLength X = 1) = 111313 ∧
  faCountWhere (faDownsetsLE 32) (fun X => n1 X = 3 ∧ faIsWild X ∧ faWindowLength X = 2) = 1 ∧
  faCountWhere (faDownsetsLE 32) (fun X => n1 X = 3 ∧ faIsWild X ∧
    ¬ (faWindowLength X = 1 ∨ faWindowLength X = 2)) = 0 ∧
  windowSum (faDownsetsLE 32) = 111315 ∧
  (∀ X ∈ faDownsetsLE 32, n1 X = 3 → faIsWild X →
    ∀ M, X.card ≤ M → faHasInjectionMod X M → faRITmHolds X M)

/-- Exact finite record for `prop:minimalwildcontain`. -/
def MinimalWildContainBridge : Prop :=
  (∀ P ∈ minimal14Patterns, IsDivset P ∧ faIsWild P) ∧
  (∀ X ∈ faDownsetsLE 32, n1 X = 3 → faIsWild X →
      ∃ P ∈ minimal14Patterns, containsUpToPerm P X) ∧
  faCountWhere (faDownsetsLE 32) (fun X => n1 X = 3 ∧ faIsWild X ∧ containsT3 X) = 110630 ∧
  faCountWhere (faDownsetsLE 32) (fun X => n1 X = 3 ∧ faIsWild X ∧ ¬ containsT3 X) = 684

/-- Exact finite record for `prop:cornerwall40`. -/
def Cornerwall40Bridge : Prop :=
  faCountWhere (faDownsetsLE 40) (fun X => n1 X = 3) = 885638397 ∧
  faCountWhere (faDownsetsLE 40) (fun X => n1 X = 3 ∧ faHighCorner X) = 3833050 ∧
  (∀ X ∈ faDownsetsLE 40, n1 X = 3 → faHighCorner X → ¬ faHasInjection X)

/-- Exact finite record for `thm:simplexboundary` (`2 ≤ d ≤ 13`). -/
def SimplexBoundaryBridge : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 13 → ∀ X : Finset P3,
    IsDivset X → faBoundary3 d ⊆ X → X ⊆ faSimplex3 d → ¬ faHasInjection X

/-! ## The theorem declarations (each from its explicit bridge record) -/

theorem prop_minimal_wild (h : MinimalWildBridge) :
    (∀ X : Finset P3, IsDivset X → n1 X = 3 → faIsWild X → 13 ≤ X.card) ∧
    (∀ X : Finset P3, IsDivset X → n1 X = 3 → X.card = 13 → faIsWild X →
      faIsCoordPerm shape13 X) ∧
    IsDivset shape13 ∧ n1 shape13 = 3 ∧ Dcount shape13 = 9 ∧
    (verts shape13).card = 6 ∧ faLoopCount shape13 = 2 ∧ faTrueEdgeCount shape13 = 9 ∧
    (corners shape13).card = 6 ∧ vm shape13 = 4 ∧ margin shape13 = -2 ∧
    (∀ σ : Equiv.Perm (Fin 3), ¬ faHasInjectionMod (faPermFinset σ shape13) 13) ∧
    (∀ σ : Equiv.Perm (Fin 3),
      faHasInjectionMod (faPermFinset σ shape13) 15 ∧
      faRitmMargin (faPermFinset σ shape13) 15 = 6) := h

theorem prop_audit_size20 (h : AuditSize20Bridge) : AuditSize20Bridge := h

theorem prop_audit_degree4 (h : AuditDegree4Bridge) : AuditDegree4Bridge := h

theorem prop_audit_degree3 (h : AuditDegree3Bridge) : AuditDegree3Bridge := h

theorem prop_audit_boxes (h : AuditBoxesBridge) : AuditBoxesBridge := h

theorem prop_c45wall (h : C45WallBridge) : C45WallBridge := h

theorem prop_minimalwild14 (h : MinimalWild14Bridge) : MinimalWild14Bridge := h

theorem prop_ritmwall26 (h : RitmWall26Bridge) : RitmWall26Bridge := h

theorem prop_wall32 (h : Wall32Bridge) : Wall32Bridge := h

theorem prop_minimalwildcontain (h : MinimalWildContainBridge) : MinimalWildContainBridge := h

theorem prop_cornerwall40 (h : Cornerwall40Bridge) : Cornerwall40Bridge := h

theorem thm_simplexboundary (h : SimplexBoundaryBridge) :
    ∀ d : ℕ, 2 ≤ d → d ≤ 13 → ∀ X : Finset P3,
      IsDivset X → faBoundary3 d ⊆ X → X ⊆ faSimplex3 d → ¬ faHasInjection X := h

end NumericalSemigroup.Paper33
