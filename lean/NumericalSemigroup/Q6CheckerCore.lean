import Init
set_option maxRecDepth 12000

/-!
# `q = 6`, `p_5 = 0`: exact rational LP dual-certificate checker

This file defines the finite LP relaxation used in `lem:d6lp` of
`papers/wilf-general-profiles.tex` (q = 6, p_5 = 0, 2 ≤ n ≤ 6, the 20
alpha-cells determined by breakpoints k/d with d ≤ 5) and an exact
integer-scaled kernel-checked dual certificate verifier.

All arithmetic in `checkRecord` is on `Nat` and `Int`; there is no
floating point and no `native_decide`.  A record stores the common
denominator `L` of the rational dual vector and its integer-scaled
coefficients.
-/


/-- Core-only copy of `nchoose` (identical recursion equations).
Used so that the checker compiles without importing Mathlib. -/
def nchoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nchoose n k + nchoose n (k + 1)

namespace GeneralProfilesQ6

/-- Cell of the `α = ρ / m` partition.  `ln/ld` is the left endpoint `λ`
of the cell (used for the linear objective), `mn/md` is the point `α`
used for the level bounds (`μ` for open cells, the breakpoint for point
cells), and `en/ed` is the open-cell rounding correction (`0` for point
cells). -/
structure Cell where
  isOpen : Bool
  ln : Nat
  ld : Nat
  mn : Nat
  md : Nat
  en : Nat
  ed : Nat
  /-- Precomputed `ceil(k * mn / md)` for `k = 1,…,5`. -/
  ce1 : Nat
  ce2 : Nat
  ce3 : Nat
  ce4 : Nat
  ce5 : Nat
  /-- Precomputed `r - 1 - floor((r-1) * mn / md)` for `r = 2,…,6`. -/
  to2 : Nat
  to3 : Nat
  to4 : Nat
  to5 : Nat
  to6 : Nat
  deriving Repr, DecidableEq

/-- The 20 cells of `[0,1)` determined by `{k/d : 1 ≤ d ≤ 5}`:
10 open intervals followed by the 10 point cells, in the order of
`research/general-profiles/q6_lp_certs.json`. -/
def cells : List Cell :=
  [ { isOpen := true, ln := 0, ld := 1, mn := 1, md := 10, en := 1, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5 },
    { isOpen := true, ln := 1, ld := 5, mn := 9, md := 40, en := 1, ed := 5, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 4 },
    { isOpen := true, ln := 1, ld := 4, mn := 7, md := 24, en := 1, ed := 4, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 2, ce5 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 3, to6 := 4 },
    { isOpen := true, ln := 1, ld := 3, mn := 11, md := 30, en := 1, ed := 3, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 2, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 4 },
    { isOpen := true, ln := 2, ld := 5, mn := 9, md := 20, en := 1, ed := 5, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 3, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 3 },
    { isOpen := true, ln := 1, ld := 2, mn := 11, md := 20, en := 1, ed := 2, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 3, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 3 },
    { isOpen := true, ln := 3, ld := 5, mn := 19, md := 30, en := 1, ed := 5, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 4, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 2 },
    { isOpen := true, ln := 2, ld := 3, mn := 17, md := 24, en := 1, ed := 3, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 3, ce5 := 4, to2 := 1, to3 := 1, to4 := 1, to5 := 2, to6 := 2 },
    { isOpen := true, ln := 3, ld := 4, mn := 31, md := 40, en := 1, ed := 4, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 4, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 2 },
    { isOpen := true, ln := 4, ld := 5, mn := 9, md := 10, en := 1, ed := 5, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1 },
    { isOpen := false, ln := 0, ld := 1, mn := 0, md := 1, en := 0, ed := 1, ce1 := 0, ce2 := 0, ce3 := 0, ce4 := 0, ce5 := 0, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5 },
    { isOpen := false, ln := 1, ld := 5, mn := 1, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 4 },
    { isOpen := false, ln := 1, ld := 4, mn := 1, md := 4, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 3, to6 := 4 },
    { isOpen := false, ln := 1, ld := 3, mn := 1, md := 3, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 2, ce5 := 2, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 4 },
    { isOpen := false, ln := 2, ld := 5, mn := 2, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 2, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 3 },
    { isOpen := false, ln := 1, ld := 2, mn := 1, md := 2, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 3, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 3 },
    { isOpen := false, ln := 3, ld := 5, mn := 3, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 3, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 2 },
    { isOpen := false, ln := 2, ld := 3, mn := 2, md := 3, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 4, to2 := 1, to3 := 1, to4 := 1, to5 := 2, to6 := 2 },
    { isOpen := false, ln := 3, ld := 4, mn := 3, md := 4, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 3, ce5 := 4, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 2 },
{ isOpen := false, ln := 4, ld := 5, mn := 4, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 4, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1 } ]

/-- Default cell (unused for valid cell indices `< 20`). -/
def defaultCell : Cell :=
  { isOpen := false, ln := 0, ld := 1, mn := 0, md := 1, en := 0, ed := 1,
    ce1 := 0, ce2 := 0, ce3 := 0, ce4 := 0, ce5 := 0,
    to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5 }

/-- Cell lookup by index. -/
def cellAt (i : Nat) : Cell := cells.getD i defaultCell

/-- Number `n = p_1 + p_2 + p_3 + p_4` from a 4-entry profile list. -/
def nOf (p : List Nat) : Nat :=
  p.getD 0 0 + p.getD 1 0 + p.getD 2 0 + p.getD 3 0

/-- Level count `b_u` of `B = Pleft \ {m}`: `b_1 = p_1 - 1`, `b_u = p_u`
for `u = 2, 3, 4`. -/
def bCount (p : List Nat) (u : Nat) : Nat :=
  if u = 1 then p.getD 0 0 - 1
  else if u ≤ 4 then p.getD (u - 1) 0 else 0

/-- A multiset-type variable block: its exact length `r`, allowable level
interval `[lo,hi]`, and multiplicity capacity `cap = c_τ`. -/
structure TypeInfo where
  r : Nat
  lo : Nat
  hi : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- Factor `C(b+c-1, c)` in the multiset capacity (with value `1` if
`c = 0`, and `0` if `b = 0 < c`). -/
def capFactor (b c : Nat) : Nat :=
  if c = 0 then 1 else if b = 0 then 0 else nchoose (b + c - 1) c

/-- All count vectors `(r,c1,c2,c3,c4)` with `r ∈ {2,…,6}` and
`c1+c2+c3+c4 = r`, ordered by `r` and then lexicographically (i.e. with
`c1` descending, then `c2`, then `c3`).  This is the exact order of
`itertools.combinations_with_replacement` on the levels `1,2,3,4`. -/
def countVectors : List (Nat × Nat × Nat × Nat × Nat) := [
  (2,2,0,0,0),
  (2,1,1,0,0),
  (2,1,0,1,0),
  (2,1,0,0,1),
  (2,0,2,0,0),
  (2,0,1,1,0),
  (2,0,1,0,1),
  (2,0,0,2,0),
  (2,0,0,1,1),
  (2,0,0,0,2),
  (3,3,0,0,0),
  (3,2,1,0,0),
  (3,2,0,1,0),
  (3,2,0,0,1),
  (3,1,2,0,0),
  (3,1,1,1,0),
  (3,1,1,0,1),
  (3,1,0,2,0),
  (3,1,0,1,1),
  (3,1,0,0,2),
  (3,0,3,0,0),
  (3,0,2,1,0),
  (3,0,2,0,1),
  (3,0,1,2,0),
  (3,0,1,1,1),
  (3,0,1,0,2),
  (3,0,0,3,0),
  (3,0,0,2,1),
  (3,0,0,1,2),
  (3,0,0,0,3),
  (4,4,0,0,0),
  (4,3,1,0,0),
  (4,3,0,1,0),
  (4,3,0,0,1),
  (4,2,2,0,0),
  (4,2,1,1,0),
  (4,2,1,0,1),
  (4,2,0,2,0),
  (4,2,0,1,1),
  (4,2,0,0,2),
  (4,1,3,0,0),
  (4,1,2,1,0),
  (4,1,2,0,1),
  (4,1,1,2,0),
  (4,1,1,1,1),
  (4,1,1,0,2),
  (4,1,0,3,0),
  (4,1,0,2,1),
  (4,1,0,1,2),
  (4,1,0,0,3),
  (4,0,4,0,0),
  (4,0,3,1,0),
  (4,0,3,0,1),
  (4,0,2,2,0),
  (4,0,2,1,1),
  (4,0,2,0,2),
  (4,0,1,3,0),
  (4,0,1,2,1),
  (4,0,1,1,2),
  (4,0,1,0,3),
  (4,0,0,4,0),
  (4,0,0,3,1),
  (4,0,0,2,2),
  (4,0,0,1,3),
  (4,0,0,0,4),
  (5,5,0,0,0),
  (5,4,1,0,0),
  (5,4,0,1,0),
  (5,4,0,0,1),
  (5,3,2,0,0),
  (5,3,1,1,0),
  (5,3,1,0,1),
  (5,3,0,2,0),
  (5,3,0,1,1),
  (5,3,0,0,2),
  (5,2,3,0,0),
  (5,2,2,1,0),
  (5,2,2,0,1),
  (5,2,1,2,0),
  (5,2,1,1,1),
  (5,2,1,0,2),
  (5,2,0,3,0),
  (5,2,0,2,1),
  (5,2,0,1,2),
  (5,2,0,0,3),
  (5,1,4,0,0),
  (5,1,3,1,0),
  (5,1,3,0,1),
  (5,1,2,2,0),
  (5,1,2,1,1),
  (5,1,2,0,2),
  (5,1,1,3,0),
  (5,1,1,2,1),
  (5,1,1,1,2),
  (5,1,1,0,3),
  (5,1,0,4,0),
  (5,1,0,3,1),
  (5,1,0,2,2),
  (5,1,0,1,3),
  (5,1,0,0,4),
  (5,0,5,0,0),
  (5,0,4,1,0),
  (5,0,4,0,1),
  (5,0,3,2,0),
  (5,0,3,1,1),
  (5,0,3,0,2),
  (5,0,2,3,0),
  (5,0,2,2,1),
  (5,0,2,1,2),
  (5,0,2,0,3),
  (5,0,1,4,0),
  (5,0,1,3,1),
  (5,0,1,2,2),
  (5,0,1,1,3),
  (5,0,1,0,4),
  (5,0,0,5,0),
  (5,0,0,4,1),
  (5,0,0,3,2),
  (5,0,0,2,3),
  (5,0,0,1,4),
  (5,0,0,0,5),
  (6,6,0,0,0),
  (6,5,1,0,0),
  (6,5,0,1,0),
  (6,5,0,0,1),
  (6,4,2,0,0),
  (6,4,1,1,0),
  (6,4,1,0,1),
  (6,4,0,2,0),
  (6,4,0,1,1),
  (6,4,0,0,2),
  (6,3,3,0,0),
  (6,3,2,1,0),
  (6,3,2,0,1),
  (6,3,1,2,0),
  (6,3,1,1,1),
  (6,3,1,0,2),
  (6,3,0,3,0),
  (6,3,0,2,1),
  (6,3,0,1,2),
  (6,3,0,0,3),
  (6,2,4,0,0),
  (6,2,3,1,0),
  (6,2,3,0,1),
  (6,2,2,2,0),
  (6,2,2,1,1),
  (6,2,2,0,2),
  (6,2,1,3,0),
  (6,2,1,2,1),
  (6,2,1,1,2),
  (6,2,1,0,3),
  (6,2,0,4,0),
  (6,2,0,3,1),
  (6,2,0,2,2),
  (6,2,0,1,3),
  (6,2,0,0,4),
  (6,1,5,0,0),
  (6,1,4,1,0),
  (6,1,4,0,1),
  (6,1,3,2,0),
  (6,1,3,1,1),
  (6,1,3,0,2),
  (6,1,2,3,0),
  (6,1,2,2,1),
  (6,1,2,1,2),
  (6,1,2,0,3),
  (6,1,1,4,0),
  (6,1,1,3,1),
  (6,1,1,2,2),
  (6,1,1,1,3),
  (6,1,1,0,4),
  (6,1,0,5,0),
  (6,1,0,4,1),
  (6,1,0,3,2),
  (6,1,0,2,3),
  (6,1,0,1,4),
  (6,1,0,0,5),
  (6,0,6,0,0),
  (6,0,5,1,0),
  (6,0,5,0,1),
  (6,0,4,2,0),
  (6,0,4,1,1),
  (6,0,4,0,2),
  (6,0,3,3,0),
  (6,0,3,2,1),
  (6,0,3,1,2),
  (6,0,3,0,3),
  (6,0,2,4,0),
  (6,0,2,3,1),
  (6,0,2,2,2),
  (6,0,2,1,3),
  (6,0,2,0,4),
  (6,0,1,5,0),
  (6,0,1,4,1),
  (6,0,1,3,2),
  (6,0,1,2,3),
  (6,0,1,1,4),
  (6,0,1,0,5),
  (6,0,0,6,0),
  (6,0,0,5,1),
  (6,0,0,4,2),
  (6,0,0,3,3),
  (6,0,0,2,4),
  (6,0,0,1,5),
  (6,0,0,0,6)
]

/-- Raw multiset-type data `(r, S_τ, n_1(τ), c_τ)` for profile `p`,
before cell-dependent level bounds.  Count vectors with `c_τ = 0` (an
unsupported level used with positive multiplicity) are discarded. -/
def rawStates (p : List Nat) : List (Nat × Nat × Nat × Nat) :=
  countVectors.filterMap (fun (r, c1, c2, c3, c4) =>
    let cap := capFactor (bCount p 1) c1 * capFactor (bCount p 2) c2 *
      capFactor (bCount p 3) c3 * capFactor (bCount p 4) c4
    if cap = 0 then none
    else some (r, c1 + 2 * c2 + 3 * c3 + 4 * c4, c1, cap))

/-- Precomputed ceiling factor `ceil(k * mn / md)`, `k = 1,…,5`. -/
def ceilMult (c : Cell) : Nat → Nat
  | 1 => c.ce1
  | 2 => c.ce2
  | 3 => c.ce3
  | 4 => c.ce4
  | _ => c.ce5

/-- Precomputed `r - 1 - floor((r-1) * mn / md)`, `r = 2,…,6`. -/
def tmaxOff (c : Cell) : Nat → Nat
  | 2 => c.to2
  | 3 => c.to3
  | 4 => c.to4
  | 5 => c.to5
  | _ => c.to6

/-- Finish one multiset type: compute the valid level interval
`[max(r, t_min), min(6, t_max)]` and keep the type if nonempty.  Since
`mn/md ∈ [0,1)` we have `t_min = S` when `n_1 + 1 ≥ r`, and otherwise
`t_min = S - ceil((r - n_1 - 1) mn/md)`; also
`t_max = S + r - 1 - floor((r-1) mn/md)`.  The divisions are precomputed
in the cell fields. -/
def finishType (c : Cell) (r S n1 cap : Nat) : Option TypeInfo :=
  let tmin : Nat :=
    if n1 + 1 ≥ r then S else S - ceilMult c (r - (n1 + 1))
  let tmax : Nat := S + tmaxOff c r
  let lo := max r tmin
  let hi := min 6 tmax
  if lo ≤ hi then
    some { r := r, lo := lo, hi := hi, cap := cap }
  else none

/-- Finish all raw states for a fixed cell (direct structural recursion,
avoiding the generic `List.filterMap`). -/
def typesFromRaw (c : Cell) : List (Nat × Nat × Nat × Nat) → List TypeInfo
  | [] => []
  | (r, S, n1, cap) :: rest =>
      match finishType c r S n1 cap with
      | none => typesFromRaw c rest
      | some t => t :: typesFromRaw c rest

/-- The exact multiset-type list of the `q = 6` LP model for profile `p`
and cell `c`, in the order used by `q6_lp_exact.py`. -/
def typesOf (p : List Nat) (c : Cell) : List TypeInfo :=
  typesFromRaw c (rawStates p)

/-- `h_1^{(w)} = ∑_{j ≤ min(w,4)} p_j - 1` (with `p_5 = 0`). -/
def H1 (p : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => match p with | p1 :: _ => p1 - 1 | _ => 0
  | 2 => match p with | p1 :: p2 :: _ => p1 + p2 - 1 | _ => 0
  | 3 => match p with | p1 :: p2 :: p3 :: _ => p1 + p2 + p3 - 1 | _ => 0
  | _ => match p with | p1 :: p2 :: p3 :: p4 :: _ => p1 + p2 + p3 + p4 - 1 | _ => 0

/-- `K_6(n) = 5 n (n-1) + C(n+4,5) - n^2 = 5 n (n-1) - Φ_6(n)`. -/
def Kfun (n : Nat) : Int :=
  Int.ofNat (n * (n - 1) * 5) + Int.ofNat (nchoose (n + 4) 5) -
    Int.ofNat (n * n)

/-- `L_p = ∑_{j=1}^4 (j-1) p_j = p_2 + 2 p_3 + 3 p_4`. -/
def LpFun (p : List Nat) : Nat :=
  p.getD 1 0 + 2 * p.getD 2 0 + 3 * p.getD 3 0

/-- Split the `h`-row contribution to a variable of type length `r` at
level `j` into its positive and negative parts (absolute weights):
`pos = ∑_{rr=r, active} r * hN`, `neg = ∑_{rr=r+1, active} (H1(w)+r) * hN`.
The scaled dual coefficient is `neg - pos - typeN - rsumN`. -/
def hPosNeg (p : List Nat) (hW : List (List (Nat × Nat))) (r j : Nat) :
    Nat × Nat :=
  let posGrp := hW.getD (r - 2) []
  let negGrp := hW.getD (r - 1) []
  let pos := posGrp.foldl (fun acc (w, h) =>
    if j ≤ min 6 (r + w - 1) then acc + r * h else acc) 0
  let neg := negGrp.foldl (fun acc (w, h) =>
    if j ≤ min 6 (r + w - 1) then acc + (H1 p w + r) * h else acc) 0
  (pos, neg)

/-- Recursive check of all levels `j₀, …, j₀+k-1` of one type block,
using only `Nat` arithmetic.  The scaled dual feasibility inequality
`ld * (W_t + W_r + W_h) ≤ L * (ld * (n(6-j)-6) + ln)` with nonpositive
weights `W = -N` is equivalent to
`ld * (neg + 6L) ≤ ld * (pos + typeN + rsumN + L n (6-j)) + L ln`. -/
def checkLevels (p : List Nat) (n : Nat) (c : Cell) (L : Nat)
    (hW : List (List (Nat × Nat))) (r : Nat) (base : Nat)
    (j : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let (pos, neg) := hPosNeg p hW r j
      let lhs : Nat := c.ld * (neg + 6 * L)
      let rhs : Nat := c.ld * (pos + base + L * n * (6 - j)) + L * c.ln
      (lhs ≤ rhs) && checkLevels p n c L hW r base (j + 1) k

/-- Scaled dual feasibility check for one type block: for every allowed
level `j`, the nonnegative `Nat` inequality above holds. -/
def checkTypeBlock (p : List Nat) (n : Nat) (c : Cell) (L : Nat)
    (rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (t : TypeInfo) (tw : Nat) : Bool :=
  let rw := rsumW.getD (t.r - 2) 0
  checkLevels p n c L hW t.r (tw + rw) t.lo (t.hi + 1 - t.lo)

/-- Check all type blocks in parallel with their aligned dense weights. -/
def checkTypes (p : List Nat) (n : Nat) (c : Cell) (L : Nat)
    (rsumW : List Nat) (hW : List (List (Nat × Nat))) :
    List TypeInfo → List Nat → Bool
  | [], [] => true
  | t :: ts, w :: ws =>
      checkTypeBlock p n c L rsumW hW t w &&
        checkTypes p n c L rsumW hW ts ws
  | _, _ => false

/-- Scaled absolute dual objective `L * (-∑_i y_i b_i) = ∑ N_i b_i`. -/
def dualAbsScaled (p : List Nat) (n : Nat) (types : List TypeInfo)
    (typeW : List Nat) (rsumW : List Nat) (hW : List (List (Nat × Nat))) : Nat :=
  let rec foldTypes : List TypeInfo → List Nat → Nat
    | [], [] => 0
    | t :: ts, w :: ws => w * t.cap + foldTypes ts ws
    | _, _ => 0
  let capPart := foldTypes types typeW
  let rPart := (List.range 5).foldl (fun acc i =>
    let r := i + 2
    acc + rsumW.getD i 0 * nchoose (n + r - 2) r) 0
  let hPart := (hW.getD 0 []).foldl (fun acc (w, h) =>
    let h1 := H1 p w
    acc + h * ((h1 + 1) * h1)) 0
  capPart + rPart + hPart

/-- Compact certificate record extracted from `q6_lp_certs.json`.
`typeW`, `rsumW` are dense nonnegative absolute scaled dual weights,
`hW` is grouped by `rr = 2,…,6` with entries `(w, hN)`. -/
structure Rec where
  p : List Nat
  cell : Nat
  L : Nat
  typeW : List Nat
  rsumW : List Nat
  hW : List (List (Nat × Nat))
  lowN : Int
  lowD : Nat
  deriving Repr

/-- Boolean verifier of one dual certificate against a raw-state list. -/
def checkRecWithRaw (p : List Nat) (raw : List (Nat × Nat × Nat × Nat))
    (r : Rec) : Bool :=
  let c := cellAt r.cell
  let n := nOf p
  let types := typesFromRaw c raw
  let L := r.L
  (r.cell < 20) &&
  (p.length == 4) &&
  (0 < L) &&
  (0 < r.lowD) &&
  (types.length == r.typeW.length) &&
  (r.rsumW.length == 5) &&
  checkTypes p n c L r.rsumW r.hW types r.typeW &&
  (let dualAbs := dualAbsScaled p n types r.typeW r.rsumW r.hW
   let leftNum : Int :=
     (Kfun n - Int.ofNat (n * LpFun p)) * Int.ofNat (c.ld * L) +
       Int.ofNat (c.ln * n * L) - Int.ofNat (dualAbs * c.ld)
   (leftNum * Int.ofNat r.lowD == r.lowN * Int.ofNat (c.ld * L)) &&
   (0 < leftNum * Int.ofNat c.ed + Int.ofNat (c.en * c.ld * L) +
        Int.ofNat (c.ed * c.ld * L)))

/-- A profile block: the profile `p`, its precomputed raw multiset states,
and the 20 cell certificates for that profile. -/
structure ProfileBlock where
  p : List Nat
  raw : List (Nat × Nat × Nat × Nat)
  recs : List Rec
  deriving Repr

/-- Check a whole profile block: first verify that `raw` is exactly the
raw multiset state list of `p`, then check all its cell certificates
using that list. -/
def checkBlock (b : ProfileBlock) : Bool :=
  (b.p.length == 4) &&
  (b.raw == rawStates b.p) &&
  (b.recs.length == 20) &&
  (b.recs.all (fun r => checkRecWithRaw b.p b.raw r))

/-- Boolean verifier of one dual certificate (computing the raw states
of its profile directly). -/
def checkRecord (r : Rec) : Bool :=
  checkRecWithRaw r.p (rawStates r.p) r

end GeneralProfilesQ6
