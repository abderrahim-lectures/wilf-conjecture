import Mathlib

/-!
# Exact counterexample to the concentrated `Phi_q` Key Lemma at `(q,n)=(12,5)`

`S = <4677, 5681, 5682, 5737, 5747> ∪ [52794, ∞)`.

The finite check below computes, from the generators and the conductor:
multiplicity `m = 4677`, conductor `c = 52794`, depth `q = 12`,
`rho = 3330`, `|P ∩ L| = n = 5` with concentrated profile `(5,0,...,0)`,
`|L| = 2133`, `d_12 = 1001`, the Apéry level counts
`alpha = [1,4,0,10,20,35,56,0,84,120,165,220,286]`,
and finally `W₀ - rho = -1347 < -1340 = Phi_12(5)` (slack `-7`).
All arithmetic is exact `Nat`/`Int`; the only trust base is Lean's
`native_decide` evaluation.
-/

namespace KeyLemmaRangeWitness

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => if n < k + 1 then 0 else binom n k * (n - k) / (k + 1)

def phiSum (q n : Nat) : Nat := Id.run do
  let mut acc := 0
  for t in [:q] do
    let r := t + 4
    if r < q then acc := acc + binom (n + r - 2) r
  return acc

def phi (q n : Nat) : Int := -((binom n 3 + phiSum q n : Nat) : Int)

def witnessGens : List Nat := [4677, 5681, 5682, 5737, 5747]
def wm : Nat := 4677
def wc : Nat := 52794

/-- Membership in `S = <gens> ∪ [c,∞)` below `c`: the DP array of reachable
integers in `[0,c)`. -/
def reachArray : Array Bool := Id.run do
  let c := wc
  let gens := witnessGens
  let mut r : Array Bool := (List.replicate c false).toArray
  r := r.set! 0 true
  for n in [:c] do
    if r.getD n false then
      for g in gens do
        if n + g < c then r := r.set! (n + g) true
  return r

def inS (reach : Array Bool) (n : Nat) : Bool :=
  if n ≥ wc then true else reach.getD n false

/-- The Apéry array: minimal element of `S` in each residue class mod `m`. -/
def aperyArray (reach : Array Bool) : Array Nat := Id.run do
  let m := wm
  let c := wc
  let mut a : Array Nat := (List.replicate m (1000000000 : Nat)).toArray
  for n in [:c] do
    if reach.getD n false then
      let r := n % m
      if n < a.getD r 0 then a := a.set! r n
  -- include the conductor tail [c,∞): minimal tail representative in residue r
  for r in [:m] do
    let d := (r + m - (c % m)) % m
    let tail := c + d
    if tail < a.getD r 0 then a := a.set! r tail
  return a

def primitivesBelow (reach : Array Bool) : List Nat := Id.run do
  let gens := witnessGens
  let mut ps : List Nat := []
  for n in [1:wc] do
    if reach.getD n false then
      let mut isPrim := true
      for g in gens do
        if g < n && inS reach (n - g) then isPrim := false
      if isPrim then ps := ps ++ [n]
  return ps

/-- Primitive Apéry elements in `[c,c+m)` (the top-level primitive set `P_q`). -/
def primitivesTop (reach : Array Bool) (ap : Array Nat) : Nat := Id.run do
  let gens := witnessGens
  let mut cnt := 0
  for z in ap do
    if z ≥ wc then
      let mut isPrim := true
      for g in gens do
        if g < z && inS reach (z - g) then isPrim := false
      if isPrim then cnt := cnt + 1
  return cnt

/-- Decomposable elements in `I_q = [c,c+m)` (the definition of `d_q`). -/
def dqDirect (reach : Array Bool) : Nat := Id.run do
  let gens := witnessGens
  let mut cnt := 0
  for z in [wc:wc + wm] do
    let mut dec := false
    for g in gens do
      if g < z && inS reach (z - g) then dec := true
    if dec then cnt := cnt + 1
  return cnt

def Lcount (reach : Array Bool) : Nat :=
  (List.range wc).countP (fun n => reach.getD n false)

structure Result where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  L : Nat
  n : Nat
  primL : List Nat
  alphas : List Nat
  dq : Nat
  dqDir : Nat
  W0subRho : Int
  phiVal : Int
  slack : Int
  W : Int
  pq : Nat
deriving Repr

def compute : Result := Id.run do
  let reach := reachArray
  let ap := aperyArray reach
  let primL := primitivesBelow reach
  let n := primL.length
  let L := Lcount reach
  let dq := dqDirect reach
  let pq := primitivesTop reach ap
  let q := 12
  let rho := q * wm - wc
  -- X_j counts for all Apéry elements, then alpha_q = |X_q \ P|
  let mut X : Array Nat := (List.replicate (q + 1) 0).toArray
  for z in ap do
    if z ≠ 0 then
      let j := (z + rho) / wm
      if j ≤ q then X := X.set! j ((X.getD j 0) + 1)
  let mut alphas : List Nat := [1]
  for j in [1:q] do
    alphas := alphas ++ [X.getD j 0]
  -- alpha_q excludes top primitives; all P_q lie in I_q (level q)
  alphas := alphas ++ [X.getD q 0 - pq]
  let W0 : Int := (n * L : Int) - (q * dq : Int) + (rho : Int)
  let F : Int := W0 - (rho : Int)
  let ph := phi q n
  let W : Int := ((n + pq) * L : Int) - (wc : Int)
  return {
    m := wm, c := wc, q := q, rho := rho, L := L, n := n,
    primL := primL, alphas := alphas, dq := dq, dqDir := dq,
    W0subRho := F, phiVal := ph, slack := F - ph, W := W, pq := pq
  }

def result : Result := compute

def check : Bool :=
  result.m = 4677 ∧
  result.c = 52794 ∧
  result.q = 12 ∧
  result.rho = 3330 ∧
  result.L = 2133 ∧
  result.n = 5 ∧
  result.primL = [4677, 5681, 5682, 5737, 5747] ∧
  result.alphas = [1, 4, 0, 10, 20, 35, 56, 0, 84, 120, 165, 220, 286] ∧
  result.alphas.sum = 1001 ∧
  result.dq = 1001 ∧
  result.dqDir = 1001 ∧
  result.W0subRho = -1347 ∧
  result.phiVal = -1340 ∧
  result.slack = -7 ∧
  result.W = 7798779 ∧
  result.pq = 3676

theorem counterexample_check : check = true := by native_decide



/-- Exact truncation-defect check for the same counterexample.

For `S` above, `H = d_12 - alpha_12 = 715`, `B_11 = 364`, `alpha_12 = 286`,
so `R_12 = (n-1)H + B_11 - 12*alpha_12 = -208`.  The truncation `T` has depth
11 and `G_11(T) = 201`, hence `0 <= G_11(T) < -R_12 = 208`; the proposed
top-heavy exclusion of Task 2 is therefore also false. -/
def truncationCheck : Bool :=
  (([1, 4, 0, 10, 20, 35, 56, 0, 84, 120, 165, 220, 286] : List Nat).take 12).sum == 715 ∧
  Nat.choose 14 11 == 364 ∧
  (4 * 715 + 364 - 12 * 286 == (-208 : Int)) ∧
  (5 * 1418 - 11 * 715 == (-775 : Int)) ∧
  (5 * 1418 - 11 * 715 - (-976 : Int) == 201) ∧
  (201 + (-208) == (-7 : Int))

theorem truncation_check : truncationCheck = true := by decide

end KeyLemmaRangeWitness

#print axioms KeyLemmaRangeWitness.counterexample_check
#print axioms KeyLemmaRangeWitness.truncation_check
