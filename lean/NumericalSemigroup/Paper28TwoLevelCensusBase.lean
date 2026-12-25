/-!
# Kernel-checked computation of the two-level face census

This is a pure-core Lean (no Mathlib) computable specification and implementation
of the exact two-level census used in `Proposition prop:twolevelcensus` of
`papers/wilf-cross-domain-obstructions.tex`.

The conventions match `research/cross-domain-connections/m5-kunz-polytope/verify.py`:
for `m ≥ 3` a two-level subset is a nonempty proper `A ⊂ {1,...,m-1}`;
with `B` its complement, `L = max A`, `h = m + L`,
* `R(A) = {k ∈ B : ∃ a,b ∈ A, (a+b) mod m = k}`, `s(A) = |R(A)|`,
  `e = m - s(A)`;
* `U(A) = {a ∈ A : ∃ b ∈ A, (a+b) mod m ∈ B}`, `t = m - 1 - |U(A)|`;
* the face is bad when `e ≤ t` and `2e < m`;
* `g = ((2m-2-|A|) h)/m - (m-1)/2`,
  `c = 2h - m + 1` (here `h = m + L`),
  `W = e(c-g)-c`; `W < 0` is tested as
  `2 m (e-1) c < e * (2 (2m-2-|A|) h - m(m-1))`.

The enumeration is exact:
* residues `1..m-1` are represented by bits `1..m-1` of a `Nat` (bit 0 unused);
* `enumFrom` recursively enumerates all subsets of the remaining residues, carrying
  the current subset `A` and its cyclic sumset `P = (A+A) mod m`; adding a residue
  `r` updates `P` by one cyclic rotation of `A ∪ {r}`;
* the left-hand side set `U(A)` is computed only for subsets with `2e < m`;
* to parallelise kernel checking, prefixes of `k` residues are fixed separately
  (`chunkResult m k code`), and `twoLevelCensus` sums over all `2^k` prefix codes.
  Every subset has a unique prefix code, so the chunks partition the enumeration.
-/

namespace WilfCrossDomainCensus

/-- Population count of a `Nat` below `2^32` by the standard SWAR masks.
Only numbers with at most `18` bits are used in the census. -/
def popc32 (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& 0x55555555)
  let x := (x &&& 0x33333333) + ((x >>> 2) &&& 0x33333333)
  let x := (x &&& 0x0F0F0F0F) + ((x >>> 4) &&& 0x0F0F0F0F)
  ((x * 0x01010101) &&& 0xFFFFFFFF) >>> 24

/-- Cyclic left rotation of an `m`-bit mask by `b` positions. -/
def rotl (fullMask m : Nat) (x b : Nat) : Nat :=
  (((x <<< b) ||| (x >>> (m - b))) &&& fullMask)

/-- Accumulate `U(A)` by looping over the elements `b ∈ A`:
`pre = B` rotated right by `b`, intersected with `A`. -/
def loopU (m fullMask : Nat) (A B : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, U => U
  | rem+1, b, U =>
      if (A &&& (1 <<< b)) = 0 then
        loopU m fullMask A B rem (b+1) U
      else
        let pre := (rotl fullMask m B (m - b)) &&& A
        loopU m fullMask A B rem (b+1) (U ||| pre)

/-- Process one complete subset `A` at a leaf of the enumeration tree.
`A` is a mask on bits `1..m-1`; `P` is the cyclic sumset `(A+A) mod m`
(bits `0..m-1`); `L = max A`. -/
def leaf (m n fullMask fullNonzero : Nat) (A P L : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if A = 0 then acc
  else if A = fullNonzero then acc
  else
    let B := fullNonzero ^^^ A
    let R := P &&& B
    let e := m - popc32 R
    if 2 * e < m then
      let U := loopU m fullMask A B (m - 1) 1 0
      let t := n - popc32 U
      if e ≤ t then
        let h := m + L
        let c := m + 2 * L + 1
        let a := popc32 A
        let Gnum := 2 * (2 * m - 2 - a) * h - m * (m - 1)
        let bad := acc.1 + 1
        let neg := if 2 * m * (e - 1) * c < e * Gnum then acc.2 + 1 else acc.2
        (bad, neg)
      else acc
    else acc

/-- Recursive enumeration over `rem` remaining residues starting at residue `r`.
`A`, `P`, `L` encode the subset fixed so far. -/
def enumFrom (m n fullMask fullNonzero : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, A, P, L, acc => leaf m n fullMask fullNonzero A P L acc
  | rem+1, r, A, P, L, acc =>
      let acc1 := enumFrom m n fullMask fullNonzero rem (r+1) A P L acc
      let A' := A ||| (1 <<< r)
      let P' := P ||| rotl fullMask m A' r
      enumFrom m n fullMask fullNonzero rem (r+1) A' P' r acc1

/-- Build the state `(A,P,L)` after fixing the first `k` residues; bit `(r-1)` of
`code` says whether residue `r` is included. -/
def buildPrefixAux (m fullMask code : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, A, P, L => (A, P, L)
  | rem+1, r, A, P, L =>
      if (code &&& (1 <<< (r - 1))) = 0 then
        buildPrefixAux m fullMask code rem (r+1) A P L
      else
        let A' := A ||| (1 <<< r)
        let P' := P ||| rotl fullMask m A' r
        buildPrefixAux m fullMask code rem (r+1) A' P' r

def buildPrefix (m fullMask k code : Nat) : Nat × Nat × Nat :=
  buildPrefixAux m fullMask code k 1 0 0 0

/-- Contribution of all subsets whose first `k` residues are fixed by `code`. -/
def chunkResult (m k code : Nat) : Nat × Nat :=
  let n := m - 1
  let fullMask := (1 <<< m) - 1
  let fullNonzero := fullMask - 1
  let (A, P, L) := buildPrefix m fullMask k code
  enumFrom m n fullMask fullNonzero (n - k) (k + 1) A P L (0, 0)

/-- Pair addition for accumulating census counters. -/
def pairAdd (p q : Nat × Nat) : Nat × Nat :=
  (p.1 + q.1, p.2 + q.2)

/-- Sum of a list of census pairs. -/
def pairSum : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | p :: ps => pairAdd p (pairSum ps)

/-- All `2^k` chunk results for a given `m,k`. -/
def chunkList (m k : Nat) : List (Nat × Nat) :=
  (List.range (1 <<< k)).map (fun c => chunkResult m k c)

/-- Splitting depth chosen for each multiplicity `5 ≤ m ≤ 18` (see `twoLevelCensus`). -/
def splitFor (m : Nat) : Nat :=
  if m ≤ 13 then 0
  else if m = 14 then 1
  else if m = 15 then 2
  else if m = 16 then 2
  else if m = 17 then 3
  else 4

/-- Exact two-level census: returns `(number of bad two-level faces,
number among them with W < 0)`. -/
def twoLevelCensus (m : Nat) : Nat × Nat :=
  pairSum (chunkList m (splitFor m))

end WilfCrossDomainCensus
