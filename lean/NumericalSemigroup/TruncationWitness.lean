import Mathlib

/-!
Direct generator-level native certificates for the two numerical examples in
`TruncationArithmetic.lean` and in `proof.md`.

`build` computes additive reachability below the supplied cap in increasing
order.  For `S = <A> union [c,infty)`, generated and stipulated-tail elements
agree below `c`.  In the top strip, a tail element plus a nonzero summand is
outside the strip, so decomposable top elements can be computed from `build`
alone.  Every operation uses `Nat`/`Int` and exact native decision.
-/

namespace ConcentratedTruncationWitness

def mem (r : Array Bool) (x : Nat) : Bool := x < r.size && r[x]!

def build (gens : List Nat) (cap : Nat) : Array Bool := Id.run do
  let mut r := Array.replicate cap false
  if cap == 0 then return r
  r := r.set! 0 true
  for v in [:cap] do
    if r[v]! then
      for a in gens do
        if v + a < cap then r := r.set! (v + a) true
  return r

def decomp (r : Array Bool) (m x : Nat) : Bool := Id.run do
  if x < 2 * m then return false
  for a in [m : x - m + 1] do
    if mem r a && mem r (x - a) then return true
  return false

def countMem (r : Array Bool) (lo hi : Nat) : Nat := Id.run do
  let mut ans := 0
  for x in [lo : hi] do if mem r x then ans := ans + 1
  return ans

def countD (r : Array Bool) (m lo hi : Nat) : Nat := Id.run do
  let mut ans := 0
  for x in [lo : hi] do if mem r x && decomp r m x then ans := ans + 1
  return ans

def apCount (r : Array Bool) (m lo hi : Nat) (onlyD : Bool) : Nat := Id.run do
  let mut ans := 0
  for x in [lo : hi] do
    if mem r x && !mem r (x - m) && (!onlyD || decomp r m x) then ans := ans + 1
  return ans

def alphaList (A : List Nat) (m q rho : Nat) : List Nat :=
  let c := q * m - rho
  let r := build A (c + m)
  (List.range (q + 1)).map (fun j => if j == 0 then 1 else
    apCount r m (j * m - rho) ((j + 1) * m - rho) (j == q))

def primitiveOK (r : Array Bool) (m c : Nat) (gens : List Nat) : Bool := Id.run do
  for x in [m : c] do
    let isP := mem r x && !decomp r m x
    if isP != gens.contains x then return false
  return true

def ell (A : List Nat) (m q rho : Nat) : Nat :=
  let c := q * m - rho
  countMem (build A (c + m)) 0 c

def dq (A : List Nat) (m q rho : Nat) : Nat :=
  let c := q * m - rho
  countD (build A (c + m)) m c (c + m)

def F (A : List Nat) (n m q rho : Nat) : Int :=
  (n : Int) * (ell A m q rho) - (q : Int) * (dq A m q rho)

def conductorAndProfileOK (A : List Nat) (m q rho : Nat) : Bool :=
  let c := q * m - rho
  let r := build A (c + m)
  !mem r (c - 1) && primitiveOK r m c A

/-- All data for the conjectural nonnegativity of the one-step defect. -/
def q5ObstructionChecks : Bool :=
  conductorAndProfileOK [7, 12] 7 5 0 &&
  conductorAndProfileOK [7, 12] 7 4 0 &&
  alphaList [7, 12] 7 5 0 == [1, 1, 0, 1, 0, 1] &&
  alphaList [7, 12] 7 4 0 == [1, 1, 0, 1, 0] &&
  ell [7, 12] 7 5 0 == 11 && ell [7, 12] 7 4 0 == 8 &&
  dq [7, 12] 7 5 0 == 4 && dq [7, 12] 7 4 0 == 3 &&
  F [7, 12] 2 7 5 0 == 2 && F [7, 12] 2 7 4 0 == 4

/-- Exact generator-level counterexample to `R_q >= 0` at `q=5`: `R_5=-1`. -/
theorem q5_obstruction : q5ObstructionChecks = true ∧
    F [7, 12] 2 7 5 0 - F [7, 12] 2 7 4 0 + (Nat.choose 4 4 : Int) = -1 := by
  native_decide

/-- Generator-level checks for the shifted extremal truncation at `q=8,n=3`. -/
def shiftedChecks : Bool :=
  conductorAndProfileOK [57, 64, 65] 57 8 43 &&
  conductorAndProfileOK [57, 64, 65] 57 7 43 &&
  alphaList [57, 64, 65] 57 8 43 == [1, 2, 0, 3, 4, 5, 6, 7, 8] &&
  alphaList [57, 64, 65] 57 7 43 == [1, 2, 0, 3, 4, 5, 6, 7] &&
  ell [57, 64, 65] 57 8 43 == 87 && ell [57, 64, 65] 57 7 43 == 59 &&
  dq [57, 64, 65] 57 8 43 == 36 && dq [57, 64, 65] 57 7 43 == 28 &&
  F [57, 64, 65] 3 57 8 43 == -27 && F [57, 64, 65] 3 57 7 43 == -19

/-- The sharp shifted family has exactly zero one-step defect. -/
theorem shifted_q8_zero_defect : shiftedChecks = true ∧
    F [57, 64, 65] 3 57 8 43 - F [57, 64, 65] 3 57 7 43 +
      (Nat.choose 8 7 : Int) = 0 := by
  native_decide

#print axioms q5_obstruction
#print axioms shifted_q8_zero_defect

end ConcentratedTruncationWitness
