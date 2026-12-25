import NumericalSemigroup.Paper30KunzBase

/-!
# Paper 30 `prop:colon-wall`: finite monomial-ideal engine

Computable monomial model of the semigroup ring
`R = k[t^nu u^r : nu in tilde[r]]` with `tilde[r]` the sums of `r` elements
of `{0} ∪ A`, where `A = P ∩ L` is obtained from the Kunz code of `S`.
This file provides the exact analytic engine for the genus ≤ 9 scan of
`prop:colon-wall`.  All operations are pure kernel-reducible `Nat`/`List`
computations.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NumericalSemigroup
namespace Paper30ColonWall

open Paper30Census

/-! ## Monomial support masks -/

/-- Bit `i` of `mask`. -/
def bitTest (mask i : Nat) : Bool :=
  ((mask >>> i) &&& 1) == 1

/-- Shift `mask` by all offsets in `B` and take bitwise union. -/
def stepMask (mask : Nat) (B : List Nat) : Nat :=
  B.foldl (fun acc a => acc ||| (mask <<< a)) 0

/-- Masks of `r`-fold sumsets of `B` for degrees `0..R`, starting at degree 0
with bit 0 set. -/
def sumMasksAux (B : List Nat) (mask : Nat) : Nat → List Nat
  | 0 => [mask]
  | r + 1 => mask :: sumMasksAux B (stepMask mask B) r

def sumMasks (B : List Nat) (R : Nat) : List Nat :=
  sumMasksAux B 1 R

/-- `n`-th element of a list with default `0`. -/
def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, r + 1 => nthN t r

/-- All exponents `nu` of degree-`r` monomials in `tilde[r]`, bounded by
`r * maxA`. -/
def monomialValues (tmasks : List Nat) (maxA r : Nat) : List Nat :=
  let mask := nthN tmasks r
  if mask == 0 then []
  else (List.range (r * maxA + 1)).filter (fun nu => bitTest mask nu)

/-- Maximum of a list of naturals (0 on empty). -/
def maxList : List Nat → Nat
  | [] => 0
  | a :: t => t.foldl (fun acc x => max acc x) a

/-- Gaps bitmask of the numerical semigroup with Kunz code `(m, k)`. -/
def gapMaskOf (m : Nat) (k : List Nat) : Nat :=
  (List.range (m - 1)).foldl (fun acc i0 =>
    let r := i0 + 1
    let ki := nthDef k i0
    (List.range ki).foldl (fun acc t => acc ||| (1 <<< (r + m * t))) acc) 0

/-- Semigroup membership (complement of the gap bitmask). -/
def inSMask (gapMask x : Nat) : Bool :=
  !bitTest gapMask x

/-! ## Monomial divisibility and ideal generators -/

/-- `g` divides `x` in the semigroup ring monoid, i.e. `x = g + q` for a
monomial `q` of `R`.  Pairs are `(degree, exponent)`. -/
def dividesMon (tmasks : List Nat) (g x : Nat × Nat) : Bool :=
  if g.1 ≤ x.1 && g.2 ≤ x.2 then
    bitTest (nthN tmasks (x.1 - g.1)) (x.2 - g.2)
  else false

/-- Monomial ideal membership through a finite generating list. -/
def divByGens (tmasks : List Nat) (gens : List (Nat × Nat)) (x : Nat × Nat) : Bool :=
  gens.any (fun g => dividesMon tmasks g x)

/-- Add a generator to an antichain, removing multiples of it. -/
def addGen (tmasks : List Nat) (g : Nat × Nat) (gens : List (Nat × Nat)) :
    List (Nat × Nat) :=
  if divByGens tmasks gens g then gens
  else g :: gens.filter (fun h => !dividesMon tmasks g h)

/-- Minimal monomial generators of the ideal defined by `pred`, scanning
degrees `0..maxDeg`. -/
def minGensFromPred (tmasks : List Nat) (maxA maxDeg : Nat)
    (pred : Nat → Nat → Bool) : List (Nat × Nat) :=
  (List.range (maxDeg + 1)).foldl (fun gens r =>
    (monomialValues tmasks maxA r).foldl (fun gens nu =>
      let x := (r, nu)
      if pred nu r && !(divByGens tmasks gens x) then gens ++ [x] else gens
    ) gens) []

/-- Generator list of a product of two monomial ideals. -/
def productGens (tmasks : List Nat) (G H : List (Nat × Nat)) :
    List (Nat × Nat) :=
  let sums := G.flatMap (fun g => H.map (fun h => (g.1 + h.1, g.2 + h.2)))
  sums.foldl (fun gens g => addGen tmasks g gens) []

/-- Minimal generators of `(G : y)` for `y = (1,b)`, scanning degrees up to
`maxDeg`. -/
def colonGens (tmasks : List Nat) (maxA maxDeg : Nat)
    (G : List (Nat × Nat)) (b : Nat) : List (Nat × Nat) :=
  minGensFromPred tmasks maxA maxDeg
    (fun nu r => divByGens tmasks G (r + 1, nu + b))

/-- Ideal containment on generating lists. -/
def gensSubset (tmasks : List Nat) (G H : List (Nat × Nat)) : Bool :=
  G.all (fun g => divByGens tmasks H g)

/-- Ideal equality on generating lists. -/
def gensEqual (tmasks : List Nat) (G H : List (Nat × Nat)) : Bool :=
  gensSubset tmasks G H && gensSubset tmasks H G

/-! ## The cumulative Apéry ideal `I^(w)` -/

/-- Membership predicate for `I^(w)` on monomials `(r, nu)` (`nu` = exponent).
Matches `killed_I` of the exact verifier:
* `r ≥ 1` and `nu ∈ tilde[r-1]` (factor `u`);
* `nu - m ∈ S` (the `J_Ap` ideal);
* `nu ∈ rA` and `nu ≥ (r+w)m - rho` (the high band ideal).
-/
def killedI (m w rho gapMask : Nat) (tmasks rmasks : List Nat)
    (nu r : Nat) : Bool :=
  if r = 0 then false
  else
    bitTest (nthN tmasks (r - 1)) nu ||
    (decide (m ≤ nu) && inSMask gapMask (nu - m)) ||
    (bitTest (nthN rmasks r) nu && decide ((r + w) * m - rho ≤ nu))

/-- Divisibility by `y = t^b u = (b,1)` in `R`. -/
def yDiv (tmasks : List Nat) (b r nu : Nat) : Bool :=
  if r = 0 then false
  else decide (b ≤ nu) && bitTest (nthN tmasks (r - 1)) (nu - b)

/-- `ell(R / (I + (y)))`: count surviving monomials of degree `≤ q` not
divisible by `y`. -/
def countLhs (m w rho gapMask : Nat) (tmasks rmasks : List Nat)
    (maxA q b : Nat) : Nat :=
  (List.range (q + 1)).foldl (fun acc r =>
    (monomialValues tmasks maxA r).foldl (fun acc nu =>
      if killedI m w rho gapMask tmasks rmasks nu r || yDiv tmasks b r nu
      then acc else acc + 1) acc) 0

/-- `ell((I:y)^2 / (I^2:y))`: count monomials of degree `≤ 2q+1` in
`(I:y)^2` and not in `I^2:y`. -/
def countRhs (tmasks : List Nat) (maxA q : Nat)
    (col2 I2yb : List (Nat × Nat)) : Nat :=
  (List.range (2 * q + 2)).foldl (fun acc r =>
    (monomialValues tmasks maxA r).foldl (fun acc nu =>
      let x := (r, nu)
      if divByGens tmasks col2 x && !(divByGens tmasks I2yb x)
      then acc + 1 else acc) acc) 0

/-! ## Tally structure -/

structure Tally where
  total : Nat
  eqFail : Nat
  subFail : Nat
  holds : Nat
  ineqFail : Nat
deriving DecidableEq, Repr, Inhabited

def zeroTally : Tally := ⟨0, 0, 0, 0, 0⟩

def b2n (b : Bool) : Nat := if b then 1 else 0

def tallyCase (eq sub holds : Bool) (t : Tally) : Tally :=
  { total := t.total + 1
    eqFail := t.eqFail + b2n (!eq)
    subFail := t.subFail + b2n (!sub)
    holds := t.holds + b2n (sub && holds)
    ineqFail := t.ineqFail + b2n (sub && !holds) }

/-! ## Case analysis -/

/-- Analyse one `(code,w,b)` case given precomputed masks and generators. -/
def analyzeOne (m w rho gapMask : Nat) (tmasks rmasks : List Nat)
    (maxA q b : Nat) (Ig I2g : List (Nat × Nat)) : Bool × Bool × Bool :=
  let Colg := minGensFromPred tmasks maxA (q + 1)
    (fun nu r => killedI m w rho gapMask tmasks rmasks (nu + b) (r + 1))
  let Col2g := productGens tmasks Colg Colg
  let I_Colg := productGens tmasks Ig Colg
  let I2yb := colonGens tmasks maxA (2 * q + 1) I2g b
  let eq := gensEqual tmasks I2yb I_Colg
  let sub := gensSubset tmasks I2yb Col2g
  let lhs := countLhs m w rho gapMask tmasks rmasks maxA q b
  let holds := sub && decide (lhs ≤ countRhs tmasks maxA q Col2g I2yb)
  (eq, sub, holds)

/-- Tally all `(w,b)` cases for one Kunz code `(m,k)`, assuming `n = |A| ≥ 2`.
`A` is `P ∩ L`, computed from the primitive Apéry elements below the
conductor. -/
def tallyCode (m : Nat) (k : List Nat) : Tally :=
  let c := maxL (codeXTail m 0 k) - m + 1
  let q := (c + m - 1) / m
  let rho := q * m - c
  let prims := primFilter (codeXTail m 0 k)
  let A := (List.range c).filter (fun x => (x == m) || prims.contains x)
  let B := A.filter (fun x => x != m)
  if A.length < 2 then zeroTally
  else
    let maxA := maxList A
    let R := 2 * q + 2
    let tmasks := sumMasks (0 :: A) R
    let rmasks := sumMasks A R
    let gapMask := gapMaskOf m k
    (List.range q).foldl (fun t w0 =>
      let w := w0 + 1
      let Ig := minGensFromPred tmasks maxA (q + 1)
        (fun nu r => killedI m w rho gapMask tmasks rmasks nu r)
      let I2g := productGens tmasks Ig Ig
      B.foldl (fun t b =>
        let res := analyzeOne m w rho gapMask tmasks rmasks maxA q b Ig I2g
        tallyCase res.1 res.2.1 res.2.2 t) t) zeroTally

/-- Positive compositions of `B` into `n` positive parts (exact sum). -/
def posCompsExact : Nat → Nat → List (List Nat)
  | 0, B => if B = 0 then [[]] else []
  | n + 1, B =>
      (List.range B).flatMap fun v0 =>
        let v := v0 + 1
        (posCompsExact n (B - v)).map (fun t => v :: t)

/-- Positive compositions with sum at most `B`. -/
def posCompsLe (n B : Nat) : List (List Nat) :=
  (List.range (B + 1)).flatMap fun b => posCompsExact n b

/-- All valid Kunz codes of genus at most 9 (multiplicity 2..10). -/
def codes9 : List (Nat × List Nat) :=
  (List.range 9).flatMap fun m0 =>
    let m := m0 + 2
    (posCompsLe (m - 1) 9).filter (fun k => validKunz m k) |>.map (fun k => (m, k))

/-- Exact scan tally of `prop:colon-wall` over all genus ≤ 9 semigroups with
`n ≥ 2`, all `1 ≤ w ≤ q` and all `b ∈ B`. -/
def scan9Tally : Tally :=
  codes9.foldl (fun t p => let r := tallyCode p.1 p.2;
    { total := t.total + r.total
      eqFail := t.eqFail + r.eqFail
      subFail := t.subFail + r.subFail
      holds := t.holds + r.holds
      ineqFail := t.ineqFail + r.ineqFail }) zeroTally

end Paper30ColonWall
end NumericalSemigroup
