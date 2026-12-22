import Mathlib

/-!
# Gap-J report certificates (member m2, swarm smxwagqtv)

Exact `Nat`/`Int` certificates computed from the definitions:

* three depth-4 sharpness witnesses in the three regions
  `2 alpha < m`, `2 alpha >= m` with `2 beta >= m + alpha`, and
  `2 alpha < m` with `2 beta >= m`;
* the Delgado family `S^(p) = <mu, gamma, gamma+1>_{p mu}` for
  `p = 4, 6, ..., 14`: Apéry level profile, `|L|`, `d_q`, `W_0`,
  exact gap lengths `1, 3, 4, ..., p/2 + 1`, `p_q`, and `W`.

Only trust base: Lean's `native_decide`.
-/

namespace GapJReport

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => if n < k + 1 then 0 else choose n k * (n - k) / (k + 1)

/-- Reachability below `c` for `T = <gens> cap [0,c) union [c,inf)`. -/
def reachOf (gens : List Nat) (c : Nat) : Array Bool := Id.run do
  let mut r : Array Bool := (List.replicate c false).toArray
  r := r.set! 0 true
  for n in [:c] do
    if r.getD n false then
      for g in gens do
        if n + g < c then r := r.set! (n + g) true
  return r

def inS (reach : Array Bool) (c : Nat) (n : Nat) : Bool :=
  if n ≥ c then true else reach.getD n false

/-- Apéry array wrt `m` (requires `m` in `gens`, `c` the conductor). -/
def aperyOf (m c : Nat) (reach : Array Bool) : Array Nat := Id.run do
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

/-- Minimal generators: `m` plus nonzero Apéry elements that are not sums of two
nonzero Apéry elements (Lemma 1.2 of the report). -/
def primitives (m c : Nat) (ap : Array Nat) (reach : Array Bool) : List Nat := Id.run do
  let mut ps : List Nat := [m]
  let nz := ap.toList.filter (fun x => x ≠ 0)
  for x in nz do
    let mut prim := true
    for y in nz do
      if y < x && y ≠ 0 && inS reach c (x - y) then prim := false
    if prim then ps := ps ++ [x]
  return ps

/-- Normalized top-strip covering `C` inside `W_0 = [-rho, m-rho)`. -/
def covering (m q rho : Nat) (ap : Array Nat) (P : List Nat) : List Int := Id.run do
  let mut C : List Int := []
  for x in ap do
    let j := (x + rho) / m
    if x == 0 then
      C := C ++ [0]
    else if j < q then
      C := C ++ [((x : Int) - (j : Int) * (m : Int))]
    else if j == q && !(P.contains x) then
      C := C ++ [((x : Int) - (q : Int) * (m : Int))]
  return C.mergeSort (· ≤ ·)

structure Data where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  L : Nat
  n : Nat
  pq : Nat
  dq : Nat
  alphas : List Nat
  W0 : Int
  W : Int
  covering : List Int
  gaps : List (Int × Int)
  deriving Repr

/-- Maximal gaps of `C` in `W_0 = [-rho, m-rho)`. -/
def gapsOf (C : List Int) (m rho : Nat) : List (Int × Int) := Id.run do
  let W0set := (List.range m).map (fun t => (t : Int) - (rho : Int))
  let absent := W0set.filter (fun a => !(C.contains a))
  let mut out : List (Int × Int) := []
  let mut cur : Option (Int × Int) := none
  for a in absent do
    match cur with
    | none => cur := some (a, a)
    | some (s, e) =>
      if a == e + 1 then cur := some (s, a)
      else
        out := out ++ [(s, e)]
        cur := some (a, a)
  match cur with
  | none => pure ()
  | some p => out := out ++ [p]
  return out

def analyze (m c : Nat) (gens : List Nat) : Data := Id.run do
  let reach := reachOf gens c
  let ap := aperyOf m c reach
  let P := primitives m c ap reach
  let q := (c + m - 1) / m
  let rho := q * m - c
  -- level counts
  let mut X : Array Nat := (List.replicate (q + 2) 0).toArray
  for x in ap do
    let j := (x + rho) / m
    X := X.set! j (X.getD j 0 + 1)
  let mut alphas : List Nat := [1]
  let mut dq : Nat := 1
  for j in [1:q] do
    alphas := alphas ++ [X.getD j 0]
    dq := dq + X.getD j 0
  let pq := (P.filter (fun x => x ≥ c && x < c + m)).length
  -- alpha_q = |X_q \ P| = |X_q| - p_q
  alphas := alphas ++ [X.getD q 0 - pq]
  -- d_q = m - p_q (also equals 1 + sum alpha_j + alpha_q)
  let dqDir := m - pq
  let L := (List.range c).countP (fun v => reach.getD v false)
  let nP := P.filter (fun x => x < c)
  let n := nP.length
  let W0 : Int := (n : Int) * (L : Int) - (q : Int) * (dqDir : Int) + (rho : Int)
  let W : Int := ((n + pq : Nat) : Int) * (L : Int) - (c : Int)
  let C := covering m q rho ap P
  let gaps := gapsOf C m rho
  return {
    m := m, c := c, q := q, rho := rho, L := L, n := n, pq := pq,
    dq := dqDir, alphas := alphas, W0 := W0, W := W,
    covering := C, gaps := gaps
  }

def gapLengths (d : Data) : List Nat :=
  d.gaps.map (fun (a, b) => Int.toNat (b - a + 1))

-- ---------------------------------------------------------------------
-- Sharpness witnesses
-- ---------------------------------------------------------------------

def wA : Data := analyze 7 27 [7, 9, 11]
def wB : Data := analyze 11 44 [11, 17, 18, 20]
def wC : Data := analyze 7 27 [7, 10, 11]

def checkWitnesses : Bool :=
  wA.m == 7 && wA.c == 27 && wA.q == 4 && wA.rho == 1 &&
    wA.L == 12 && wA.n == 3 && wA.pq == 0 && wA.W0 == 9 && wA.W == 9 &&
    wA.alphas == [1, 2, 0, 2, 2] && wA.gaps == [] &&
  wB.m == 11 && wB.c == 44 && wB.q == 4 && wB.rho == 0 &&
    wB.L == 18 && wB.n == 4 && wB.pq == 0 && wB.W0 == 28 && wB.W == 28 &&
    wB.alphas == [1, 3, 0, 5, 2] && wB.gaps == [] &&
  wC.m == 7 && wC.c == 27 && wC.q == 4 && wC.rho == 1 &&
    wC.L == 12 && wC.n == 3 && wC.pq == 0 && wC.W0 == 9 && wC.W == 9 &&
    wC.alphas == [1, 2, 0, 2, 2] &&
    -- the interval J0 = (2 beta - m, alpha) = {2} is hit by level 4:
    wC.covering.contains 2

theorem witnesses_check : checkWitnesses = true := by native_decide

-- ---------------------------------------------------------------------
-- Delgado family
-- ---------------------------------------------------------------------

def delgadoData (p : Nat) : Data :=
  let mu := p * p / 4 + 2 * p + 2
  let gam := 2 * mu - p / 2 - 4
  analyze mu (p * mu) [mu, gam, gam + 1]

def delgadoOkay (p : Nat) : Bool :=
  let d := delgadoData p
  let r := p / 2
  let mu := p * p / 4 + 2 * p + 2
  let expectedAlpha :=
    [1] ++ (List.range (p - 1)).map (fun t =>
        let j := t + 1
        if j % 2 == 1 then (j + 3) / 2 else 0) ++ [r + 2]
  -- expected |L| = (p^3 + 9 p^2 + 26 p)/24, d_q = (p^2 + 10p + 24)/8
  let Lexp := (p ^ 3 + 9 * p ^ 2 + 26 * p) / 24
  let dqExp := (p ^ 2 + 10 * p + 24) / 8
  -- gap lengths: 1, 3, 4, ..., r+1
  let gapsExp := [1] ++ (List.range (r + 2)).filter (fun t => t ≥ 3)
  -- W = (p^5 + 15 p^4 + 48 p^3 - 84 p^2 + 32 p)/192, use Int
  let Wexp : Int :=
    ((p ^ 5 : Int) + 15 * (p ^ 4 : Int) + 48 * (p ^ 3 : Int)
      - 84 * (p ^ 2 : Int) + 32 * (p : Int)) / 192
  d.m == mu && d.c == p * mu && d.q == p && d.rho == 0 &&
    d.alphas == expectedAlpha && d.L == Lexp && d.dq == dqExp &&
    d.W0 == -((r : Int) * ((r : Int) - 1) / 2) &&
    (gapLengths d).mergeSort (· ≤ ·) == gapsExp &&
    d.pq == ((r + 1) * (r + 2)) / 2 - 2 &&
    d.W == Wexp && d.W > 0

def checkDelgado : Bool :=
  [4, 6, 8, 10, 12, 14].all delgadoOkay

theorem delgado_check : checkDelgado = true := by native_decide

end GapJReport

#print axioms GapJReport.witnesses_check
#print axioms GapJReport.delgado_check
