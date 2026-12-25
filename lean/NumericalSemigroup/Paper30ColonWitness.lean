import NumericalSemigroup.Paper30ColonCore

/-!
# Paper 30 `prop:colon-wall`: explicit witnesses

The two witnesses of `prop:colon-wall` are certified at the level of the
exact monomial ideal engine (`Paper30ColonCore`).  All computations are
concrete, exact and kernel-checked by `decide`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace NumericalSemigroup
namespace Paper30ColonWall

open Paper30Census

/-! ## Witness 1: `S = {0,4,5,6,8,9,...}`, gaps `{1,2,3,7}` -/

def w1m : Nat := 4
def w1k : List Nat := [1, 1, 2]
def w1c : Nat := 8
def w1q : Nat := 2
def w1rho : Nat := 0
def w1A : List Nat := [4, 5, 6]
def w1B : List Nat := [5, 6]
def w1maxA : Nat := 6
def w1R : Nat := 5
def w1gapMask : Nat := gapMaskOf 4 [1, 1, 2]
def w1tmasks : List Nat := sumMasks (0 :: w1A) w1R
def w1rmasks : List Nat := sumMasks w1A w1R

lemma w1_basic :
    maxL (codeXTail 4 0 [1, 1, 2]) - 4 + 1 = 8 ∧
    (8 + 4 - 1) / 4 = 2 ∧
    2 * 4 - 8 = 0 ∧
    w1gapMask = (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 7) := by
  decide

def w1I (nu r : Nat) : Bool :=
  killedI 4 1 0 w1gapMask w1tmasks w1rmasks nu r

def w1Ig : List (Nat × Nat) :=
  minGensFromPred w1tmasks w1maxA 3 w1I

def w1I2g : List (Nat × Nat) :=
  productGens w1tmasks w1Ig w1Ig

def w1Col : List (Nat × Nat) :=
  minGensFromPred w1tmasks w1maxA 3
    (fun nu r => killedI 4 1 0 w1gapMask w1tmasks w1rmasks (nu + 5) (r + 1))

def w1I2yb : List (Nat × Nat) :=
  colonGens w1tmasks w1maxA 5 w1I2g 5

def w1Col2 : List (Nat × Nat) :=
  productGens w1tmasks w1Col w1Col

def w1ICol : List (Nat × Nat) :=
  productGens w1tmasks w1Ig w1Col

def w1Lhs : Nat :=
  countLhs 4 1 0 w1gapMask w1tmasks w1rmasks w1maxA 2 5

/-- Exact generator lists and quotient count for the first witness. -/
lemma w1_lists :
    w1Ig = [(1, 0), (1, 4), (2, 12)] ∧
    w1I2g = [(4, 24), (3, 16), (2, 8), (2, 4), (2, 0)] ∧
    w1Col = [(1, 0), (1, 4), (1, 5), (2, 12)] ∧
    w1I2yb = [(2, 0), (2, 4), (2, 5), (2, 8), (2, 9), (2, 11), (4, 24)] ∧
    w1Col2 = [(4, 24), (3, 17), (2, 10), (2, 9), (2, 8), (2, 5), (2, 4), (2, 0)] ∧
    w1ICol = [(4, 24), (3, 17), (3, 16), (2, 9), (2, 8), (2, 5), (2, 4), (2, 0)] ∧
    w1Lhs = 2 := by
  decide

lemma w1_bad_in_I2yb :
    divByGens w1tmasks w1I2yb (2, 11) = true := by
  rw [w1_lists.2.2.2.1]
  decide

lemma w1_bad_not_in_ICol :
    divByGens w1tmasks w1ICol (2, 11) = false := by
  rw [w1_lists.2.2.2.2.2.1]
  decide

lemma w1_bad_not_in_Col2 :
    divByGens w1tmasks w1Col2 (2, 11) = false := by
  rw [w1_lists.2.2.2.2.1]
  decide

/-- First witness: `I^2:y ≠ I(I:y)` and `I^2:y ⊄ (I:y)^2`, witnessed by
`(11,2)` (exponent 11, degree 2). -/
theorem witness_m4 :
    w1Ig = [(1, 0), (1, 4), (2, 12)] ∧
    divByGens w1tmasks w1I2yb (2, 11) = true ∧
    divByGens w1tmasks w1ICol (2, 11) = false ∧
    divByGens w1tmasks w1Col2 (2, 11) = false ∧
    w1Lhs = 2 := by
  refine ⟨w1_lists.1, ?_, ?_, ?_, w1_lists.2.2.2.2.2.2⟩
  · exact w1_bad_in_I2yb
  · exact w1_bad_not_in_ICol
  · exact w1_bad_not_in_Col2

/-! ## Witness 2: `S = <5,6,7,8> ∪ [10,∞)`, gaps `{1,2,3,4,9}` -/

def w2m : Nat := 5
def w2k : List Nat := [1, 1, 1, 2]
def w2c : Nat := 10
def w2q : Nat := 2
def w2rho : Nat := 0
def w2A : List Nat := [5, 6, 7, 8]
def w2B : List Nat := [6, 7, 8]
def w2maxA : Nat := 8
def w2R : Nat := 5
def w2gapMask : Nat := gapMaskOf 5 [1, 1, 1, 2]
def w2tmasks : List Nat := sumMasks (0 :: w2A) w2R
def w2rmasks : List Nat := sumMasks w2A w2R

lemma w2_basic :
    maxL (codeXTail 5 0 [1, 1, 1, 2]) - 5 + 1 = 10 ∧
    (10 + 5 - 1) / 5 = 2 ∧
    2 * 5 - 10 = 0 ∧
    w2gapMask = (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 9) := by
  decide

def w2I (nu r : Nat) : Bool :=
  killedI 5 1 0 w2gapMask w2tmasks w2rmasks nu r

def w2Ig : List (Nat × Nat) :=
  minGensFromPred w2tmasks w2maxA 3 w2I

def w2I2g : List (Nat × Nat) :=
  productGens w2tmasks w2Ig w2Ig

def w2Col : List (Nat × Nat) :=
  minGensFromPred w2tmasks w2maxA 3
    (fun nu r => killedI 5 1 0 w2gapMask w2tmasks w2rmasks (nu + 7) (r + 1))

def w2I2yb : List (Nat × Nat) :=
  colonGens w2tmasks w2maxA 5 w2I2g 7

def w2Col2 : List (Nat × Nat) :=
  productGens w2tmasks w2Col w2Col

def w2Lhs : Nat :=
  countLhs 5 1 0 w2gapMask w2tmasks w2rmasks w2maxA 2 7

def w2Rhs : Nat :=
  countRhs w2tmasks w2maxA 2 w2Col2 w2I2yb

lemma w2_lists :
    w2Ig = [(1, 0), (1, 5), (2, 15), (2, 16)] ∧
    w2Col = [(1, 0), (1, 5), (1, 6), (1, 8)] ∧
    gensSubset w2tmasks w2I2yb w2Col2 = true ∧
    w2Lhs = 3 ∧
    w2Rhs = 2 := by
  decide

/-- Second witness: containment `I^2:y ⊆ (I:y)^2` holds but the length
inequality fails: `3 = ell(R/(I+(y))) > ell((I:y)^2/(I^2:y)) = 2`. -/
theorem witness_m5 :
    w2Col = [(1, 0), (1, 5), (1, 6), (1, 8)] ∧
    gensSubset w2tmasks w2I2yb w2Col2 = true ∧
    w2Lhs = 3 ∧ w2Rhs = 2 := by
  refine ⟨w2_lists.2.1, w2_lists.2.2.1, w2_lists.2.2.2.1,
    w2_lists.2.2.2.2⟩


/-- Invariants of the `m=4` witness as computed by the Kunz/row engine. -/
lemma w1_invariants :
    rowOf 4 [1, 1, 2] =
      { m := 4, c := 8, q := 2, rho := 0, e := 3, n := 3, ell := 4,
        dq := 4, pq := 0, W := 4, W0 := 4 } := by
  decide

/-- `A = P ∩ L = {4,5,6}`, `B = A \ {4} = {5,6}` for the first witness. -/
lemma w1_AB_eq :
    (let c := maxL (codeXTail 4 0 [1, 1, 2]) - 4 + 1
     let prims := primFilter (codeXTail 4 0 [1, 1, 2])
     (List.range c).filter (fun x => (x == 4) || prims.contains x)) = [4, 5, 6] ∧
    ((let c := maxL (codeXTail 4 0 [1, 1, 2]) - 4 + 1
      let prims := primFilter (codeXTail 4 0 [1, 1, 2])
      (List.range c).filter (fun x => (x == 4) || prims.contains x)).filter
        (fun x => x != 4)) = [5, 6] := by
  decide

/-- Invariants of the `m=5` witness as computed by the Kunz/row engine. -/
lemma w2_invariants :
    rowOf 5 [1, 1, 1, 2] =
      { m := 5, c := 10, q := 2, rho := 0, e := 4, n := 4, ell := 5,
        dq := 5, pq := 0, W := 10, W0 := 10 } := by
  decide

/-- `A = P ∩ L = {5,6,7,8}`, `B = A \ {5} = {6,7,8}` for the second witness. -/
lemma w2_AB_eq :
    (let c := maxL (codeXTail 5 0 [1, 1, 1, 2]) - 5 + 1
     let prims := primFilter (codeXTail 5 0 [1, 1, 1, 2])
     (List.range c).filter (fun x => (x == 5) || prims.contains x)) = [5, 6, 7, 8] ∧
    ((let c := maxL (codeXTail 5 0 [1, 1, 1, 2]) - 5 + 1
      let prims := primFilter (codeXTail 5 0 [1, 1, 1, 2])
      (List.range c).filter (fun x => (x == 5) || prims.contains x)).filter
        (fun x => x != 5)) = [6, 7, 8] := by
  decide

end Paper30ColonWall
end NumericalSemigroup
