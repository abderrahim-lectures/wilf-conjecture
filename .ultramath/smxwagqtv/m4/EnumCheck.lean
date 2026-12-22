import Mathlib

/-!
# Machine-checked finite enumeration: concentrated depth-4 `n = 3` semigroups
(member m4, swarm smxwagqtv)

`allOK M` loops over all `m ≤ M`, `rho < m`, and all pairs
`m < x₁ < x₂ < 2m - rho`; forms `S = <m, x₁, x₂> ∪ [c, ∞)` with
`c = 4m - rho`; checks that the conductor is exactly `c` and the profile is
concentrated; and verifies that every `W_0 < 0` case satisfies the
interval-region equality classification:
`rho = 0`, `|L| = 13`, `d_4 = 10`, `2α ≥ m`, `2β < m + α`
(`α = x₁ - m`, `β = x₂ - m`), and `W = 9m - 91 > 0`.
-/

namespace EnumCheck

def INF : Nat := 1000000

/-- Bellman–Ford shortest paths in `Z/mZ` from `0` with steps `gens`. -/
def shortest (m : Nat) (gens : List Nat) : Array Nat := Id.run do
  let mut d := Array.replicate m INF
  d := d.set! 0 0
  for _ in [:m] do
    for r in [:m] do
      let dr := d[r]!
      if dr < INF then
        for g in gens do
          let nr := (r + g) % m
          let nd := dr + g
          if nd < d[nr]! then d := d.set! nr nd
  return d

/-- Apéry vector of `S = <gens> ∪ [c, ∞)` (multiplicity `m`). -/
def aperyS (m c : Nat) (gens : List Nat) : Array Nat := Id.run do
  let d := shortest m gens
  let mut w := Array.replicate m 0
  for r in [:m] do
    let t := c + (r + m - c % m) % m
    w := w.set! r (min d[r]! t)
  return w

def maxArr (w : Array Nat) : Nat := Id.run do
  let mut mx := 0
  for x in w do
    if x > mx then mx := x
  return mx

/-- `L = |S ∩ [0,c)|`. -/
def countL (w : Array Nat) (c : Nat) : Nat := Id.run do
  let mut s := 0
  for x in [:c] do
    if x ≥ w[x % w.size]! then s := s + 1
  return s

/-- Decomposability threshold `Dmin[r]`: smallest element of `S* + S*`
congruent to `r` mod `m` (with `A[0] = m`, `A[r] = w[r]`). -/
def dmin (w : Array Nat) (m : Nat) : Array Nat := Id.run do
  let mut A := w
  A := A.set! 0 m
  let mut dm := Array.replicate m INF
  for i in [:m] do
    for j in [:m] do
      let r := (i + j) % m
      let s := A[i]! + A[j]!
      if s < dm[r]! then dm := dm.set! r s
  return dm

/-- One candidate `(m, rho, x₁, x₂)`: returns `true` unless the
classification claim fails. -/
def candidateOK (m rho x1 x2 : Nat) : Bool :=
  let c := 4 * m - rho
  let w := aperyS m c [x1, x2]
  let dm := dmin w m
  if maxArr w - m + 1 ≠ c then true  -- conductor differs: not a depth-4-conductor semigroup
  else
    -- concentrated profile: no primitive in [2m-rho, c)
    let conc := Id.run do
      let mut ok := true
      for r in [1:m] do
        let x := w[r]!
        if 2 * m - rho ≤ x && x < c && x < dm[r]! then ok := false
      return ok
    if !conc then true
    else
      let L := countL w c
      let pq := Id.run do
        let mut s := 0
        for x in [c : c + m] do
          if x < dm[x % m]! then s := s + 1
        return s
      let dq := m - pq
      let W0 : Int := 3 * (L : Int) - 4 * (dq : Int) + rho
      let W : Int := (3 + (pq : Int)) * L - c
      if W0 < 0 then
        -- claim: rigid equality configuration, in the interval region
        decide (rho = 0 ∧ L = 13 ∧ dq = 10 ∧
          2 * (x1 - m) ≥ m ∧ 2 * (x2 - m) < m + (x1 - m) ∧
          W = 9 * m - 91 ∧ 0 < W)
      else true

/-- Loop over all `m ≤ M`, `rho < m`, `m < x₁ < x₂ < 2m - rho`. -/
def allOK (M : Nat) : Bool := Id.run do
  let mut ok := true
  for m in [2:M+1] do
    for rho in [:m] do
      let hi := 2 * m - rho
      for x1 in [m+1:hi] do
        for x2 in [x1+1:hi] do
          if !candidateOK m rho x1 x2 then ok := false
  return ok

/-- Same enumeration, counting the `W_0 < 0` cases. -/
def nearMissOf (m rho x1 x2 : Nat) : Bool :=
  let c := 4 * m - rho
  let w := aperyS m c [x1, x2]
  let dm := dmin w m
  if maxArr w - m + 1 ≠ c then false
  else
    let conc := Id.run do
      let mut ok := true
      for r in [1:m] do
        let x := w[r]!
        if 2 * m - rho ≤ x && x < c && x < dm[r]! then ok := false
      return ok
    if !conc then false
    else
      let L := countL w c
      let pq := Id.run do
        let mut s := 0
        for x in [c : c + m] do
          if x < dm[x % m]! then s := s + 1
        return s
      let dq := m - pq
      let W0 : Int := 3 * (L : Int) - 4 * (dq : Int) + rho
      decide (W0 < 0)

def countNearMiss (M : Nat) : Nat := Id.run do
  let mut s := 0
  for m in [2:M+1] do
    for rho in [:m] do
      let hi := 2 * m - rho
      for x1 in [m+1:hi] do
        for x2 in [x1+1:hi] do
          if nearMissOf m rho x1 x2 then s := s + 1
  return s

/-- 70 concentrated depth-4 `n=3` near-misses with `m ≤ 32`
(reproduces the recorded count of `results/wilf-completion.md` §4). -/
theorem count_M32 : countNearMiss 32 = 70 := by native_decide

theorem check_M30 : allOK 30 = true := by native_decide

end EnumCheck
