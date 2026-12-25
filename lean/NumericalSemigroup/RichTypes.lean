import Mathlib
import NumericalSemigroup.Q6CheckerCore

/-!
# Rich multiset types for the `q = 6` LP model

`Q6Checker.typesOf` stores only `(r, lo, hi, cap)` for each multiset type.
For the semigroup-to-LP feasibility proof we also need the level count
vector `(c1,c2,c3,c4)` of each type.  This file defines the enriched list
`richTypes p c` (same order, same filter as `Q6Checker.typesOf`) and proves
that its `.info` projection is exactly `Q6Checker.typesOf p c`.
-/

open GeneralProfilesQ6

namespace Q6LP

/-- Enriched multiset type: multiplicity capacity plus its level count
vector `(c1,c2,c3,c4)`. -/
structure Rich where
  r : Nat
  S : Nat
  n1 : Nat
  cap : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  deriving Repr, DecidableEq

/-- The product of binomial factors `c_τ = ∏_u C(b_u + c_u - 1, c_u)`
using the checker's `capFactor` (which handles `c_u = 0` and `b_u = 0`). -/
def cvCap (p : List Nat) (c1 c2 c3 c4 : Nat) : Nat :=
  capFactor (bCount p 1) c1 * capFactor (bCount p 2) c2 *
    capFactor (bCount p 3) c3 * capFactor (bCount p 4) c4

/-- The raw list of rich multiset states, in the exact order of
`Q6Checker.rawStates`. -/
def rawRich (p : List Nat) : List Rich :=
  countVectors.filterMap (fun (r, c1, c2, c3, c4) =>
    let cap := cvCap p c1 c2 c3 c4
    if cap = 0 then none
    else some ⟨r, c1 + 2 * c2 + 3 * c3 + 4 * c4, c1, cap, c1, c2, c3, c4⟩)

/-- Cast a rich state to the raw tuple of `Q6Checker`. -/
def Rich.toRaw (R : Rich) : Nat × Nat × Nat × Nat := (R.r, R.S, R.n1, R.cap)

/-- `rawStates p` is the projection of `rawRich p`. -/
lemma rawStates_eq_rawRich (p : List Nat) :
    rawStates p = (rawRich p).map Rich.toRaw := by
  unfold rawStates rawRich cvCap Rich.toRaw
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  intro x hx
  rcases x with ⟨r, c1, c2, c3, c4⟩
  simp only [Function.comp, Option.map]
  split_ifs <;> rfl

/-- A rich surviving type: a raw rich state with the cell-dependent
interval info attached. -/
structure RichType where
  raw : Rich
  info : TypeInfo

/-- Surviving rich types for profile `p` in cell `c`, in the same order
as `Q6Checker.typesOf p c`. -/
def richTypes (p : List Nat) (c : Cell) : List RichType :=
  (rawRich p).filterMap (fun R =>
    match finishType c R.r R.S R.n1 R.cap with
    | some info => some ⟨R, info⟩
    | none => none)

/-- `typesFromRaw` over a list of rich states is the filterMap by
`finishType` of their info records. -/
lemma typesFromRaw_map_toRaw (c : Cell) (l : List Rich) :
    typesFromRaw c (l.map Rich.toRaw) =
      l.filterMap (fun R =>
        match finishType c R.r R.S R.n1 R.cap with
        | some info => some info
        | none => none) := by
  induction l with
  | nil => rfl
  | cons R rest ih =>
      simp only [List.map_cons, List.filterMap_cons, Rich.toRaw]
      simp only [typesFromRaw]
      rw [ih]
      cases finishType c R.r R.S R.n1 R.cap <;> rfl

/-- The `.info` projection of `richTypes p c` equals `typesOf p c`. -/
lemma typesOf_eq_richTypes (p : List Nat) (c : Cell) :
    typesOf p c = (richTypes p c).map (fun RT => RT.info) := by
  unfold typesOf richTypes
  rw [rawStates_eq_rawRich, typesFromRaw_map_toRaw]
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  intro R hR
  simp only [Function.comp, Option.map]
  cases finishType c R.r R.S R.n1 R.cap <;> rfl

end Q6LP
