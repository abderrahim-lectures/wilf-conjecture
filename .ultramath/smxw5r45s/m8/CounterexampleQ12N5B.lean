import Mathlib

/-!
# Exact strong-form failure at `(q,n)=(12,5)` with `rho = 3074`

`S = <4153, 5025, 5028, 5083, 5091> ∪ [46762, ∞)`.

The finite check below computes from the generators and conductor:
multiplicity `m = 4153`, conductor `c = 46762`, depth `q = 12`,
`rho = 12*4153 - 46762 = 3074`, `|P ∩ L| = n = 4` with concentrated profile
`(4,0,...,0)`, `|L| = 2133`, `d_12 = 1001`, the Apéry level counts
`alpha = [1,4,0,10,20,35,56,0,84,120,165,220,286]`,
and finally `W₀ - rho = -1347 < -1340 = Phi_12(5)` (slack `-7`).
All arithmetic is exact `Nat`/`Int`; the only trust base is Lean's
`native_decide` evaluation.
-/

namespace KeyLemmaCounterexampleQ12N5B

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

def witnessGens : List Nat := [4153, 5025, 5028, 5083, 5091]
def wm : Nat := 4153
def wc : Nat := 46762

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

def aperyArray (reach : Array Bool) : Array Nat := Id.run do
  let m := wm
  let c := wc
  let mut a : Array Nat := (List.replicate m (1000000000 : Nat)).toArray
  for n in [:c] do
    if reach.getD n false then
      let r := n % m
      if n < a.getD r 0 then a := a.set! r n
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
  let mut X : Array Nat := (List.replicate (q + 1) 0).toArray
  for z in ap do
    if z ≠ 0 then
      let j := (z + rho) / wm
      if j ≤ q then X := X.set! j ((X.getD j 0) + 1)
  let mut alphas : List Nat := [1]
  for j in [1:q] do
    alphas := alphas ++ [X.getD j 0]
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
  result.m = 4153 ∧
  result.c = 46762 ∧
  result.q = 12 ∧
  result.rho = 3074 ∧
  result.L = 2133 ∧
  result.n = 5 ∧
  result.primL = [4153, 5025, 5028, 5083, 5091] ∧
  result.alphas = [1, 4, 0, 10, 20, 35, 56, 0, 84, 120, 165, 220, 286] ∧
  result.dq = 1001 ∧
  result.dqDir = 1001 ∧
  result.W0subRho = -1347 ∧
  result.phiVal = -1340 ∧
  result.slack = -7 ∧
  result.W = 6687119 ∧
  result.pq = 3152

theorem counterexample_q12_n5_3074_check : check = true := by native_decide

end KeyLemmaCounterexampleQ12N5B

#print axioms KeyLemmaCounterexampleQ12N5B.counterexample_q12_n5_3074_check
