/-!
# Paper 30: executable Kunz-vector census data

This file is pure core Lean (no Mathlib import).  It contains the
kernel-reducible Kunz-vector enumeration and the exact invariant formulas used
to certify the finite census of `prop:d1-census` and `prop:census-walls`.

Kunz coordinates `x_1,...,x_{m-1}` are encoded in four-bit fields of a `Nat`
(`x_i` sits in bits `4*i .. 4*i+3`; `x_0 = 0`).  Since the enumerated genus is
at most 13, every coordinate is at most 13 and fits in four bits.
-/

namespace NumericalSemigroup.Paper30.CensusData

/-- Extract the four-bit field `i` of a packed Kunz code. -/
def xget (code : Nat) (i : Nat) : Nat :=
  (code >>> (4 * i)) &&& 15

/-- The `r`-th Apéry representative `r + m * x_r` from a packed Kunz code. -/
def wv (m code r : Nat) : Nat :=
  r + m * xget code r

/-- Bit mask whose bit `w_r` is set for `1 ≤ r < m`. -/
def apMask (m code : Nat) : Nat :=
  (List.range (m - 1)).foldl (fun acc i0 =>
    let i := i0 + 1
    acc ||| (1 <<< wv m code i)) 0

/-- `w_r` is primitive iff it is not the sum of two nonzero Apéry
representatives.  This is the standard Apéry-set characterization of minimal
generators. -/
def primAt (m code mask r : Nat) : Bool :=
  let wr := wv m code r
  let bad := (List.range (m - 1)).any fun i0 =>
    let i := i0 + 1
    let wi := wv m code i
    if wi < wr then
      decide (((mask >>> (wr - wi)) &&& 1) == 1)
    else false
  !bad

/-- Computed semigroup invariants attached to a Kunz code. -/
structure Stats where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  e : Nat
  n : Nat
  ell : Nat
  pq : Nat
  dq : Nat
deriving DecidableEq, Repr, Inhabited

/-- Maximum Apéry representative `max_{0 ≤ r < m} (r + m x_r)`. -/
def maxW (m code : Nat) : Nat :=
  (List.range m).foldl (fun acc r => max acc (wv m code r)) 0

/-- Exact invariant computation from Kunz coordinates. -/
def statsFromKunz (m code : Nat) : Stats :=
  let mask := apMask m code
  let c := maxW m code - m + 1
  let q := (c + m - 1) / m
  let rho := q * m - c
  let primR := ((List.range (m - 1)).map (fun i0 => i0 + 1)).filter (fun r =>
    primAt m code mask r)
  let e := 1 + primR.length
  let n := (if m < c then 1 else 0) +
    (primR.filter (fun r => decide (wv m code r < c))).length
  let pq := (if c ≤ m then 1 else 0) +
    (primR.filter (fun r =>
      decide (c ≤ wv m code r ∧ wv m code r < c + m))).length
  let ellList := (List.range c).filter (fun x =>
    decide (wv m code (x % m) ≤ x))
  let ell := ellList.length
  { m := m, c := c, q := q, rho := rho, e := e, n := n, ell := ell,
    pq := pq, dq := m - pq }

/-- Incremental Kunz inequality test for appending `x_i = v` to a partial code.
It checks
* `x_i ≤ x_a + x_{i-a}` for `1 ≤ a < i`,
* `x_{i+j-m} ≤ x_i + x_j + 1` for `1 ≤ j ≤ i` with `m < i + j`. -/
def checkAdd (m code i v : Nat) : Bool :=
  let c1 := (List.range (i - 1)).all fun a0 =>
    let a := a0 + 1
    decide (v ≤ xget code a + xget code (i - a))
  let c2 := (List.range i).all fun j0 =>
    let j := j0 + 1
    if m < i + j then
      decide (xget code (i + j - m) ≤ v +
        (if j = i then v else xget code j) + 1)
    else true
  c1 && c2

/-- Enumerate all valid positive Kunz coordinate rows of length `m-1` with sum
at most `budget`, as pairs `(m, code)`. -/
def allPairs : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | m, 0, _, code => [(m, code)]
  | m, rem + 1, budget, code =>
      let i := m - rem - 1
      (List.range budget).flatMap fun v0 =>
        let v := v0 + 1
        if checkAdd m code i v then
          allPairs m rem (budget - v) (code + v * 16 ^ i)
        else []

/-- All `(m, code)` pairs with `2 ≤ m` and genus sum at most `maxg`. -/
def censusPairs (maxg : Nat) : List (Nat × Nat) :=
  (List.range maxg).flatMap fun m0 =>
    let m := m0 + 2
    allPairs m (m - 1) maxg 0

/-- Statistics of a `(m, code)` pair. -/
def statsOfPair (p : Nat × Nat) : Stats :=
  statsFromKunz p.1 p.2

/-- The tally of all census predicates needed by Paper 30. -/
structure Tally where
  cnt : Nat
  ell1 : Nat
  cEqM : Nat
  smooth : Nat
  eEqM : Nat
  wNeg : Nat
  wZero : Nat
  failA : Nat
  failB : Nat
  failC : Nat
  failD : Nat
deriving DecidableEq, Repr, Inhabited

/-- Accumulate one statistics record into a tally. -/
def tallyOne (s : Stats) (t : Tally) : Tally :=
  { cnt := t.cnt + 1
    ell1 := t.ell1 + (if s.ell = 1 then 1 else 0)
    cEqM := t.cEqM + (if s.c = s.m then 1 else 0)
    smooth := t.smooth + (if s.n = 0 then 1 else 0)
    eEqM := t.eEqM + (if s.e = s.m then 1 else 0)
    wNeg := t.wNeg + (if s.e * s.ell < s.c then 1 else 0)
    wZero := t.wZero + (if s.e * s.ell = s.c then 1 else 0)
    failA := t.failA + (if s.e < (s.n - 1) * s.dq then 1 else 0)
    failB := t.failB + (if 2 * s.e < s.dq then 1 else 0)
    failC := t.failC + (if s.e * s.ell < s.n * s.dq then 1 else 0)
    failD := t.failD + (if s.e * s.ell < (s.n - 1) * s.dq then 1 else 0) }

/-- Zero tally. -/
def zeroTally : Tally :=
  { cnt := 0, ell1 := 0, cEqM := 0, smooth := 0, eEqM := 0, wNeg := 0,
    wZero := 0, failA := 0, failB := 0, failC := 0, failD := 0 }

/-- Tally a list of statistics records. -/
def tallyStats (l : List Stats) : Tally :=
  l.foldl (fun t s => tallyOne s t) zeroTally

/-- Tally all census pairs with multiplicity `m` and genus at most 13. -/
def tallyM (m : Nat) : Tally :=
  tallyStats ((allPairs m (m - 1) 13 0).map statsOfPair)

/-- All census pairs with genus at most 13. -/
def census13Pairs : List (Nat × Nat) := censusPairs 13

/-- Tallies added componentwise. -/
def tallyAdd (a b : Tally) : Tally :=
  { cnt := a.cnt + b.cnt
    ell1 := a.ell1 + b.ell1
    cEqM := a.cEqM + b.cEqM
    smooth := a.smooth + b.smooth
    eEqM := a.eEqM + b.eEqM
    wNeg := a.wNeg + b.wNeg
    wZero := a.wZero + b.wZero
    failA := a.failA + b.failA
    failB := a.failB + b.failB
    failC := a.failC + b.failC
    failD := a.failD + b.failD }

/-- The total census tally over multiplicities `2..14`. -/
def totalTally13 : Tally :=
  tallyAdd (tallyM 2) (tallyAdd (tallyM 3) (tallyAdd (tallyM 4)
    (tallyAdd (tallyM 5) (tallyAdd (tallyM 6) (tallyAdd (tallyM 7)
      (tallyAdd (tallyM 8) (tallyAdd (tallyM 9) (tallyAdd (tallyM 10)
        (tallyAdd (tallyM 11) (tallyAdd (tallyM 12)
          (tallyAdd (tallyM 13) (tallyM 14))))))))))))

/-- Expected total tally (2,413 semigroups of genus ≤ 13). -/
def expectedTotal13 : Tally :=
  { cnt := 2413, ell1 := 13, cEqM := 13, smooth := 13, eEqM := 398,
    wNeg := 0, wZero := 50, failA := 2023, failB := 8, failC := 332,
    failD := 129 }

end NumericalSemigroup.Paper30.CensusData
