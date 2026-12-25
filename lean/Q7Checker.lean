
/-!
# `q = 7`, `p_6 = 0`: exact rational LP dual-certificate checker

This file defines the finite LP relaxation used in `lem:d7n267` and
`lem:d7n345` of `papers/wilf-general-profiles.tex` for `q = 7`, `p_6 = 0`
(the 24 alpha-cells determined by the breakpoints `{k/d : 1 <= d <= 6}`),
and an exact integer-scaled kernel-checked dual certificate verifier.

All arithmetic in the checker is on `Nat` and `Int`; there is no
floating point and no `native_decide`.  A record stores the common
denominator `L` of the rational dual vector and the nonnegative absolute
integer-scaled coefficients of the dual weights.
-/

namespace GeneralProfilesD7

/-- Pascal rows `n = 0,...,14` of binomial coefficients, for fast kernel
lookup.  All binomial coefficients used by the checker have `n <= 12`. -/
def binomRow : Nat → List Nat
  | 0 => [1]
  | 1 => [1, 1]
  | 2 => [1, 2, 1]
  | 3 => [1, 3, 3, 1]
  | 4 => [1, 4, 6, 4, 1]
  | 5 => [1, 5, 10, 10, 5, 1]
  | 6 => [1, 6, 15, 20, 15, 6, 1]
  | 7 => [1, 7, 21, 35, 35, 21, 7, 1]
  | 8 => [1, 8, 28, 56, 70, 56, 28, 8, 1]
  | 9 => [1, 9, 36, 84, 126, 126, 84, 36, 9, 1]
  | 10 => [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1]
  | 11 => [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1]
  | 12 => [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1]
  | 13 => [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1]
  | 14 => [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1]
  | _ => []

/-- Binomial coefficient `n` choose `k` (matches `Nat.choose` on the range
used by the checker), in core so the checker needs no Mathlib. -/
def binom (n k : Nat) : Nat := (binomRow n).getD k 0

/-- Cell of the `alpha = rho / m` partition.  `ln/ld` is the left endpoint
`lambda` of the cell (used for the linear objective), `mn/md` is the point
`alpha` used for the level bounds (`mu` for open cells, the breakpoint for
point cells), and `en/ed` is the open-cell rounding correction (`0` for
point cells).  The `ce*` and `to*` fields are the precomputed ceiling and
floor offsets used in the type level bounds. -/
structure Cell where
  isOpen : Bool
  ln : Nat
  ld : Nat
  mn : Nat
  md : Nat
  en : Nat
  ed : Nat
  ce1 : Nat
  ce2 : Nat
  ce3 : Nat
  ce4 : Nat
  ce5 : Nat
  ce6 : Nat
  to2 : Nat
  to3 : Nat
  to4 : Nat
  to5 : Nat
  to6 : Nat
  to7 : Nat
  deriving Repr, DecidableEq

/-- The 24 cells of `[0,1)` determined by `{k/d : 1 <= d <= 6}`:
12 open intervals followed by the 12 point cells, in the order of
`research/general-profiles/q7_n67_lp_certs.json`. -/
def cells : List Cell :=
  [ { isOpen := true, ln := 0, ld := 1, mn := 1, md := 12, en := 1, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, ce6 := 1, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 6 },
    { isOpen := true, ln := 1, ld := 6, mn := 11, md := 60, en := 1, ed := 6, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 5 },
    { isOpen := true, ln := 1, ld := 5, mn := 9, md := 40, en := 1, ed := 5, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 2, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 4, to7 := 5 },
    { isOpen := true, ln := 1, ld := 4, mn := 7, md := 24, en := 1, ed := 4, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 2, ce5 := 2, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 3, to6 := 4, to7 := 5 },
    { isOpen := true, ln := 1, ld := 3, mn := 11, md := 30, en := 1, ed := 3, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 2, ce6 := 3, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 4, to7 := 4 },
    { isOpen := true, ln := 2, ld := 5, mn := 9, md := 20, en := 1, ed := 5, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 3, ce6 := 3, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 3, to7 := 4 },
    { isOpen := true, ln := 1, ld := 2, mn := 11, md := 20, en := 1, ed := 2, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 3, ce6 := 4, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 3, to7 := 3 },
    { isOpen := true, ln := 3, ld := 5, mn := 19, md := 30, en := 1, ed := 5, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 4, ce6 := 4, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 2, to7 := 3 },
    { isOpen := true, ln := 2, ld := 3, mn := 17, md := 24, en := 1, ed := 3, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 3, ce5 := 4, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 2, to6 := 2, to7 := 2 },
    { isOpen := true, ln := 3, ld := 4, mn := 31, md := 40, en := 1, ed := 4, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 4, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 2, to7 := 2 },
    { isOpen := true, ln := 4, ld := 5, mn := 49, md := 60, en := 1, ed := 5, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 2 },
    { isOpen := true, ln := 5, ld := 6, mn := 11, md := 12, en := 1, ed := 6, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, ce6 := 6, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 1 },
    { isOpen := false, ln := 0, ld := 1, mn := 0, md := 1, en := 0, ed := 1, ce1 := 0, ce2 := 0, ce3 := 0, ce4 := 0, ce5 := 0, ce6 := 0, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 6 },
    { isOpen := false, ln := 1, ld := 6, mn := 1, md := 6, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, ce6 := 1, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 5 },
    { isOpen := false, ln := 1, ld := 5, mn := 1, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 4, to7 := 5 },
    { isOpen := false, ln := 1, ld := 4, mn := 1, md := 4, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 2, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 3, to6 := 4, to7 := 5 },
    { isOpen := false, ln := 1, ld := 3, mn := 1, md := 3, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 2, ce5 := 2, ce6 := 2, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 4, to7 := 4 },
    { isOpen := false, ln := 2, ld := 5, mn := 2, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 2, ce6 := 3, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 3, to7 := 4 },
    { isOpen := false, ln := 1, ld := 2, mn := 1, md := 2, en := 0, ed := 1, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 3, ce6 := 3, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 3, to7 := 3 },
    { isOpen := false, ln := 3, ld := 5, mn := 3, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 3, ce6 := 4, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 2, to7 := 3 },
    { isOpen := false, ln := 2, ld := 3, mn := 2, md := 3, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 4, ce6 := 4, to2 := 1, to3 := 1, to4 := 1, to5 := 2, to6 := 2, to7 := 2 },
    { isOpen := false, ln := 3, ld := 4, mn := 3, md := 4, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 3, ce5 := 4, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 2, to7 := 2 },
    { isOpen := false, ln := 4, ld := 5, mn := 4, md := 5, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 4, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 2 },
    { isOpen := false, ln := 5, ld := 6, mn := 5, md := 6, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 1 } ]

/-- Default cell (unused for valid cell indices `< 24`). -/
def defaultCell : Cell :=
  { isOpen := false, ln := 0, ld := 1, mn := 0, md := 1, en := 0, ed := 1,
    ce1 := 0, ce2 := 0, ce3 := 0, ce4 := 0, ce5 := 0, ce6 := 0,
    to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 6 }

/-- Cell lookup by index. -/
def cellAt (i : Nat) : Cell := cells.getD i defaultCell

/-- Number `n = p_1 + ... + p_5` from a 5-entry profile list. -/
def nOf (p : List Nat) : Nat :=
  p.getD 0 0 + p.getD 1 0 + p.getD 2 0 + p.getD 3 0 + p.getD 4 0

/-- Level count `b_u` of `B = Pleft \ {m}`: `b_1 = p_1 - 1`, `b_u = p_u`
for `u = 2,...,5`. -/
def bCount (p : List Nat) (u : Nat) : Nat :=
  if u = 1 then p.getD 0 0 - 1
  else if u ≤ 5 then p.getD (u - 1) 0 else 0

/-- Supported levels of `B` (those with positive `b_u`). -/
def supp (p : List Nat) : List Nat :=
  ([1,2,3,4,5]).filter (fun u => 0 < bCount p u)

/-- All nondecreasing length-`k` combinations with repetition from `levels`,
in lexicographic order. -/
def enumCWR : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | u :: us, k + 1 =>
      (List.range (k + 2)).flatMap (fun i =>
        let c := k + 1 - i
        (enumCWR us (k + 1 - c)).map (fun rest => List.replicate c u ++ rest))

/-- Capacity `c_tau = prod_u C(b_u + n_u - 1, n_u)` of a multiset type `cu`. -/
def capOf (p : List Nat) (cu : List Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    let u := i + 1
    let k := cu.count u
    if k = 0 then acc
    else acc * binom (bCount p u + k - 1) k) 1

/-- All count vectors `(r, c1, c2, c3, c4, c5)` with `r in {2,...,7}` and
`c1 + ... + c5 = r`, ordered by `r` and then lexicographically in the order
of `itertools.combinations_with_replacement` on the levels `1,...,5`. -/
def countVecs5 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
[
  (2, 2, 0, 0, 0, 0), (2, 1, 1, 0, 0, 0), (2, 1, 0, 1, 0, 0), (2, 1, 0, 0, 1, 0),
  (2, 1, 0, 0, 0, 1), (2, 0, 2, 0, 0, 0), (2, 0, 1, 1, 0, 0), (2, 0, 1, 0, 1, 0),
  (2, 0, 1, 0, 0, 1), (2, 0, 0, 2, 0, 0), (2, 0, 0, 1, 1, 0), (2, 0, 0, 1, 0, 1),
  (2, 0, 0, 0, 2, 0), (2, 0, 0, 0, 1, 1), (2, 0, 0, 0, 0, 2), (3, 3, 0, 0, 0, 0),
  (3, 2, 1, 0, 0, 0), (3, 2, 0, 1, 0, 0), (3, 2, 0, 0, 1, 0), (3, 2, 0, 0, 0, 1),
  (3, 1, 2, 0, 0, 0), (3, 1, 1, 1, 0, 0), (3, 1, 1, 0, 1, 0), (3, 1, 1, 0, 0, 1),
  (3, 1, 0, 2, 0, 0), (3, 1, 0, 1, 1, 0), (3, 1, 0, 1, 0, 1), (3, 1, 0, 0, 2, 0),
  (3, 1, 0, 0, 1, 1), (3, 1, 0, 0, 0, 2), (3, 0, 3, 0, 0, 0), (3, 0, 2, 1, 0, 0),
  (3, 0, 2, 0, 1, 0), (3, 0, 2, 0, 0, 1), (3, 0, 1, 2, 0, 0), (3, 0, 1, 1, 1, 0),
  (3, 0, 1, 1, 0, 1), (3, 0, 1, 0, 2, 0), (3, 0, 1, 0, 1, 1), (3, 0, 1, 0, 0, 2),
  (3, 0, 0, 3, 0, 0), (3, 0, 0, 2, 1, 0), (3, 0, 0, 2, 0, 1), (3, 0, 0, 1, 2, 0),
  (3, 0, 0, 1, 1, 1), (3, 0, 0, 1, 0, 2), (3, 0, 0, 0, 3, 0), (3, 0, 0, 0, 2, 1),
  (3, 0, 0, 0, 1, 2), (3, 0, 0, 0, 0, 3), (4, 4, 0, 0, 0, 0), (4, 3, 1, 0, 0, 0),
  (4, 3, 0, 1, 0, 0), (4, 3, 0, 0, 1, 0), (4, 3, 0, 0, 0, 1), (4, 2, 2, 0, 0, 0),
  (4, 2, 1, 1, 0, 0), (4, 2, 1, 0, 1, 0), (4, 2, 1, 0, 0, 1), (4, 2, 0, 2, 0, 0),
  (4, 2, 0, 1, 1, 0), (4, 2, 0, 1, 0, 1), (4, 2, 0, 0, 2, 0), (4, 2, 0, 0, 1, 1),
  (4, 2, 0, 0, 0, 2), (4, 1, 3, 0, 0, 0), (4, 1, 2, 1, 0, 0), (4, 1, 2, 0, 1, 0),
  (4, 1, 2, 0, 0, 1), (4, 1, 1, 2, 0, 0), (4, 1, 1, 1, 1, 0), (4, 1, 1, 1, 0, 1),
  (4, 1, 1, 0, 2, 0), (4, 1, 1, 0, 1, 1), (4, 1, 1, 0, 0, 2), (4, 1, 0, 3, 0, 0),
  (4, 1, 0, 2, 1, 0), (4, 1, 0, 2, 0, 1), (4, 1, 0, 1, 2, 0), (4, 1, 0, 1, 1, 1),
  (4, 1, 0, 1, 0, 2), (4, 1, 0, 0, 3, 0), (4, 1, 0, 0, 2, 1), (4, 1, 0, 0, 1, 2),
  (4, 1, 0, 0, 0, 3), (4, 0, 4, 0, 0, 0), (4, 0, 3, 1, 0, 0), (4, 0, 3, 0, 1, 0),
  (4, 0, 3, 0, 0, 1), (4, 0, 2, 2, 0, 0), (4, 0, 2, 1, 1, 0), (4, 0, 2, 1, 0, 1),
  (4, 0, 2, 0, 2, 0), (4, 0, 2, 0, 1, 1), (4, 0, 2, 0, 0, 2), (4, 0, 1, 3, 0, 0),
  (4, 0, 1, 2, 1, 0), (4, 0, 1, 2, 0, 1), (4, 0, 1, 1, 2, 0), (4, 0, 1, 1, 1, 1),
  (4, 0, 1, 1, 0, 2), (4, 0, 1, 0, 3, 0), (4, 0, 1, 0, 2, 1), (4, 0, 1, 0, 1, 2),
  (4, 0, 1, 0, 0, 3), (4, 0, 0, 4, 0, 0), (4, 0, 0, 3, 1, 0), (4, 0, 0, 3, 0, 1),
  (4, 0, 0, 2, 2, 0), (4, 0, 0, 2, 1, 1), (4, 0, 0, 2, 0, 2), (4, 0, 0, 1, 3, 0),
  (4, 0, 0, 1, 2, 1), (4, 0, 0, 1, 1, 2), (4, 0, 0, 1, 0, 3), (4, 0, 0, 0, 4, 0),
  (4, 0, 0, 0, 3, 1), (4, 0, 0, 0, 2, 2), (4, 0, 0, 0, 1, 3), (4, 0, 0, 0, 0, 4),
  (5, 5, 0, 0, 0, 0), (5, 4, 1, 0, 0, 0), (5, 4, 0, 1, 0, 0), (5, 4, 0, 0, 1, 0),
  (5, 4, 0, 0, 0, 1), (5, 3, 2, 0, 0, 0), (5, 3, 1, 1, 0, 0), (5, 3, 1, 0, 1, 0),
  (5, 3, 1, 0, 0, 1), (5, 3, 0, 2, 0, 0), (5, 3, 0, 1, 1, 0), (5, 3, 0, 1, 0, 1),
  (5, 3, 0, 0, 2, 0), (5, 3, 0, 0, 1, 1), (5, 3, 0, 0, 0, 2), (5, 2, 3, 0, 0, 0),
  (5, 2, 2, 1, 0, 0), (5, 2, 2, 0, 1, 0), (5, 2, 2, 0, 0, 1), (5, 2, 1, 2, 0, 0),
  (5, 2, 1, 1, 1, 0), (5, 2, 1, 1, 0, 1), (5, 2, 1, 0, 2, 0), (5, 2, 1, 0, 1, 1),
  (5, 2, 1, 0, 0, 2), (5, 2, 0, 3, 0, 0), (5, 2, 0, 2, 1, 0), (5, 2, 0, 2, 0, 1),
  (5, 2, 0, 1, 2, 0), (5, 2, 0, 1, 1, 1), (5, 2, 0, 1, 0, 2), (5, 2, 0, 0, 3, 0),
  (5, 2, 0, 0, 2, 1), (5, 2, 0, 0, 1, 2), (5, 2, 0, 0, 0, 3), (5, 1, 4, 0, 0, 0),
  (5, 1, 3, 1, 0, 0), (5, 1, 3, 0, 1, 0), (5, 1, 3, 0, 0, 1), (5, 1, 2, 2, 0, 0),
  (5, 1, 2, 1, 1, 0), (5, 1, 2, 1, 0, 1), (5, 1, 2, 0, 2, 0), (5, 1, 2, 0, 1, 1),
  (5, 1, 2, 0, 0, 2), (5, 1, 1, 3, 0, 0), (5, 1, 1, 2, 1, 0), (5, 1, 1, 2, 0, 1),
  (5, 1, 1, 1, 2, 0), (5, 1, 1, 1, 1, 1), (5, 1, 1, 1, 0, 2), (5, 1, 1, 0, 3, 0),
  (5, 1, 1, 0, 2, 1), (5, 1, 1, 0, 1, 2), (5, 1, 1, 0, 0, 3), (5, 1, 0, 4, 0, 0),
  (5, 1, 0, 3, 1, 0), (5, 1, 0, 3, 0, 1), (5, 1, 0, 2, 2, 0), (5, 1, 0, 2, 1, 1),
  (5, 1, 0, 2, 0, 2), (5, 1, 0, 1, 3, 0), (5, 1, 0, 1, 2, 1), (5, 1, 0, 1, 1, 2),
  (5, 1, 0, 1, 0, 3), (5, 1, 0, 0, 4, 0), (5, 1, 0, 0, 3, 1), (5, 1, 0, 0, 2, 2),
  (5, 1, 0, 0, 1, 3), (5, 1, 0, 0, 0, 4), (5, 0, 5, 0, 0, 0), (5, 0, 4, 1, 0, 0),
  (5, 0, 4, 0, 1, 0), (5, 0, 4, 0, 0, 1), (5, 0, 3, 2, 0, 0), (5, 0, 3, 1, 1, 0),
  (5, 0, 3, 1, 0, 1), (5, 0, 3, 0, 2, 0), (5, 0, 3, 0, 1, 1), (5, 0, 3, 0, 0, 2),
  (5, 0, 2, 3, 0, 0), (5, 0, 2, 2, 1, 0), (5, 0, 2, 2, 0, 1), (5, 0, 2, 1, 2, 0),
  (5, 0, 2, 1, 1, 1), (5, 0, 2, 1, 0, 2), (5, 0, 2, 0, 3, 0), (5, 0, 2, 0, 2, 1),
  (5, 0, 2, 0, 1, 2), (5, 0, 2, 0, 0, 3), (5, 0, 1, 4, 0, 0), (5, 0, 1, 3, 1, 0),
  (5, 0, 1, 3, 0, 1), (5, 0, 1, 2, 2, 0), (5, 0, 1, 2, 1, 1), (5, 0, 1, 2, 0, 2),
  (5, 0, 1, 1, 3, 0), (5, 0, 1, 1, 2, 1), (5, 0, 1, 1, 1, 2), (5, 0, 1, 1, 0, 3),
  (5, 0, 1, 0, 4, 0), (5, 0, 1, 0, 3, 1), (5, 0, 1, 0, 2, 2), (5, 0, 1, 0, 1, 3),
  (5, 0, 1, 0, 0, 4), (5, 0, 0, 5, 0, 0), (5, 0, 0, 4, 1, 0), (5, 0, 0, 4, 0, 1),
  (5, 0, 0, 3, 2, 0), (5, 0, 0, 3, 1, 1), (5, 0, 0, 3, 0, 2), (5, 0, 0, 2, 3, 0),
  (5, 0, 0, 2, 2, 1), (5, 0, 0, 2, 1, 2), (5, 0, 0, 2, 0, 3), (5, 0, 0, 1, 4, 0),
  (5, 0, 0, 1, 3, 1), (5, 0, 0, 1, 2, 2), (5, 0, 0, 1, 1, 3), (5, 0, 0, 1, 0, 4),
  (5, 0, 0, 0, 5, 0), (5, 0, 0, 0, 4, 1), (5, 0, 0, 0, 3, 2), (5, 0, 0, 0, 2, 3),
  (5, 0, 0, 0, 1, 4), (5, 0, 0, 0, 0, 5), (6, 6, 0, 0, 0, 0), (6, 5, 1, 0, 0, 0),
  (6, 5, 0, 1, 0, 0), (6, 5, 0, 0, 1, 0), (6, 5, 0, 0, 0, 1), (6, 4, 2, 0, 0, 0),
  (6, 4, 1, 1, 0, 0), (6, 4, 1, 0, 1, 0), (6, 4, 1, 0, 0, 1), (6, 4, 0, 2, 0, 0),
  (6, 4, 0, 1, 1, 0), (6, 4, 0, 1, 0, 1), (6, 4, 0, 0, 2, 0), (6, 4, 0, 0, 1, 1),
  (6, 4, 0, 0, 0, 2), (6, 3, 3, 0, 0, 0), (6, 3, 2, 1, 0, 0), (6, 3, 2, 0, 1, 0),
  (6, 3, 2, 0, 0, 1), (6, 3, 1, 2, 0, 0), (6, 3, 1, 1, 1, 0), (6, 3, 1, 1, 0, 1),
  (6, 3, 1, 0, 2, 0), (6, 3, 1, 0, 1, 1), (6, 3, 1, 0, 0, 2), (6, 3, 0, 3, 0, 0),
  (6, 3, 0, 2, 1, 0), (6, 3, 0, 2, 0, 1), (6, 3, 0, 1, 2, 0), (6, 3, 0, 1, 1, 1),
  (6, 3, 0, 1, 0, 2), (6, 3, 0, 0, 3, 0), (6, 3, 0, 0, 2, 1), (6, 3, 0, 0, 1, 2),
  (6, 3, 0, 0, 0, 3), (6, 2, 4, 0, 0, 0), (6, 2, 3, 1, 0, 0), (6, 2, 3, 0, 1, 0),
  (6, 2, 3, 0, 0, 1), (6, 2, 2, 2, 0, 0), (6, 2, 2, 1, 1, 0), (6, 2, 2, 1, 0, 1),
  (6, 2, 2, 0, 2, 0), (6, 2, 2, 0, 1, 1), (6, 2, 2, 0, 0, 2), (6, 2, 1, 3, 0, 0),
  (6, 2, 1, 2, 1, 0), (6, 2, 1, 2, 0, 1), (6, 2, 1, 1, 2, 0), (6, 2, 1, 1, 1, 1),
  (6, 2, 1, 1, 0, 2), (6, 2, 1, 0, 3, 0), (6, 2, 1, 0, 2, 1), (6, 2, 1, 0, 1, 2),
  (6, 2, 1, 0, 0, 3), (6, 2, 0, 4, 0, 0), (6, 2, 0, 3, 1, 0), (6, 2, 0, 3, 0, 1),
  (6, 2, 0, 2, 2, 0), (6, 2, 0, 2, 1, 1), (6, 2, 0, 2, 0, 2), (6, 2, 0, 1, 3, 0),
  (6, 2, 0, 1, 2, 1), (6, 2, 0, 1, 1, 2), (6, 2, 0, 1, 0, 3), (6, 2, 0, 0, 4, 0),
  (6, 2, 0, 0, 3, 1), (6, 2, 0, 0, 2, 2), (6, 2, 0, 0, 1, 3), (6, 2, 0, 0, 0, 4),
  (6, 1, 5, 0, 0, 0), (6, 1, 4, 1, 0, 0), (6, 1, 4, 0, 1, 0), (6, 1, 4, 0, 0, 1),
  (6, 1, 3, 2, 0, 0), (6, 1, 3, 1, 1, 0), (6, 1, 3, 1, 0, 1), (6, 1, 3, 0, 2, 0),
  (6, 1, 3, 0, 1, 1), (6, 1, 3, 0, 0, 2), (6, 1, 2, 3, 0, 0), (6, 1, 2, 2, 1, 0),
  (6, 1, 2, 2, 0, 1), (6, 1, 2, 1, 2, 0), (6, 1, 2, 1, 1, 1), (6, 1, 2, 1, 0, 2),
  (6, 1, 2, 0, 3, 0), (6, 1, 2, 0, 2, 1), (6, 1, 2, 0, 1, 2), (6, 1, 2, 0, 0, 3),
  (6, 1, 1, 4, 0, 0), (6, 1, 1, 3, 1, 0), (6, 1, 1, 3, 0, 1), (6, 1, 1, 2, 2, 0),
  (6, 1, 1, 2, 1, 1), (6, 1, 1, 2, 0, 2), (6, 1, 1, 1, 3, 0), (6, 1, 1, 1, 2, 1),
  (6, 1, 1, 1, 1, 2), (6, 1, 1, 1, 0, 3), (6, 1, 1, 0, 4, 0), (6, 1, 1, 0, 3, 1),
  (6, 1, 1, 0, 2, 2), (6, 1, 1, 0, 1, 3), (6, 1, 1, 0, 0, 4), (6, 1, 0, 5, 0, 0),
  (6, 1, 0, 4, 1, 0), (6, 1, 0, 4, 0, 1), (6, 1, 0, 3, 2, 0), (6, 1, 0, 3, 1, 1),
  (6, 1, 0, 3, 0, 2), (6, 1, 0, 2, 3, 0), (6, 1, 0, 2, 2, 1), (6, 1, 0, 2, 1, 2),
  (6, 1, 0, 2, 0, 3), (6, 1, 0, 1, 4, 0), (6, 1, 0, 1, 3, 1), (6, 1, 0, 1, 2, 2),
  (6, 1, 0, 1, 1, 3), (6, 1, 0, 1, 0, 4), (6, 1, 0, 0, 5, 0), (6, 1, 0, 0, 4, 1),
  (6, 1, 0, 0, 3, 2), (6, 1, 0, 0, 2, 3), (6, 1, 0, 0, 1, 4), (6, 1, 0, 0, 0, 5),
  (6, 0, 6, 0, 0, 0), (6, 0, 5, 1, 0, 0), (6, 0, 5, 0, 1, 0), (6, 0, 5, 0, 0, 1),
  (6, 0, 4, 2, 0, 0), (6, 0, 4, 1, 1, 0), (6, 0, 4, 1, 0, 1), (6, 0, 4, 0, 2, 0),
  (6, 0, 4, 0, 1, 1), (6, 0, 4, 0, 0, 2), (6, 0, 3, 3, 0, 0), (6, 0, 3, 2, 1, 0),
  (6, 0, 3, 2, 0, 1), (6, 0, 3, 1, 2, 0), (6, 0, 3, 1, 1, 1), (6, 0, 3, 1, 0, 2),
  (6, 0, 3, 0, 3, 0), (6, 0, 3, 0, 2, 1), (6, 0, 3, 0, 1, 2), (6, 0, 3, 0, 0, 3),
  (6, 0, 2, 4, 0, 0), (6, 0, 2, 3, 1, 0), (6, 0, 2, 3, 0, 1), (6, 0, 2, 2, 2, 0),
  (6, 0, 2, 2, 1, 1), (6, 0, 2, 2, 0, 2), (6, 0, 2, 1, 3, 0), (6, 0, 2, 1, 2, 1),
  (6, 0, 2, 1, 1, 2), (6, 0, 2, 1, 0, 3), (6, 0, 2, 0, 4, 0), (6, 0, 2, 0, 3, 1),
  (6, 0, 2, 0, 2, 2), (6, 0, 2, 0, 1, 3), (6, 0, 2, 0, 0, 4), (6, 0, 1, 5, 0, 0),
  (6, 0, 1, 4, 1, 0), (6, 0, 1, 4, 0, 1), (6, 0, 1, 3, 2, 0), (6, 0, 1, 3, 1, 1),
  (6, 0, 1, 3, 0, 2), (6, 0, 1, 2, 3, 0), (6, 0, 1, 2, 2, 1), (6, 0, 1, 2, 1, 2),
  (6, 0, 1, 2, 0, 3), (6, 0, 1, 1, 4, 0), (6, 0, 1, 1, 3, 1), (6, 0, 1, 1, 2, 2),
  (6, 0, 1, 1, 1, 3), (6, 0, 1, 1, 0, 4), (6, 0, 1, 0, 5, 0), (6, 0, 1, 0, 4, 1),
  (6, 0, 1, 0, 3, 2), (6, 0, 1, 0, 2, 3), (6, 0, 1, 0, 1, 4), (6, 0, 1, 0, 0, 5),
  (6, 0, 0, 6, 0, 0), (6, 0, 0, 5, 1, 0), (6, 0, 0, 5, 0, 1), (6, 0, 0, 4, 2, 0),
  (6, 0, 0, 4, 1, 1), (6, 0, 0, 4, 0, 2), (6, 0, 0, 3, 3, 0), (6, 0, 0, 3, 2, 1),
  (6, 0, 0, 3, 1, 2), (6, 0, 0, 3, 0, 3), (6, 0, 0, 2, 4, 0), (6, 0, 0, 2, 3, 1),
  (6, 0, 0, 2, 2, 2), (6, 0, 0, 2, 1, 3), (6, 0, 0, 2, 0, 4), (6, 0, 0, 1, 5, 0),
  (6, 0, 0, 1, 4, 1), (6, 0, 0, 1, 3, 2), (6, 0, 0, 1, 2, 3), (6, 0, 0, 1, 1, 4),
  (6, 0, 0, 1, 0, 5), (6, 0, 0, 0, 6, 0), (6, 0, 0, 0, 5, 1), (6, 0, 0, 0, 4, 2),
  (6, 0, 0, 0, 3, 3), (6, 0, 0, 0, 2, 4), (6, 0, 0, 0, 1, 5), (6, 0, 0, 0, 0, 6),
  (7, 7, 0, 0, 0, 0), (7, 6, 1, 0, 0, 0), (7, 6, 0, 1, 0, 0), (7, 6, 0, 0, 1, 0),
  (7, 6, 0, 0, 0, 1), (7, 5, 2, 0, 0, 0), (7, 5, 1, 1, 0, 0), (7, 5, 1, 0, 1, 0),
  (7, 5, 1, 0, 0, 1), (7, 5, 0, 2, 0, 0), (7, 5, 0, 1, 1, 0), (7, 5, 0, 1, 0, 1),
  (7, 5, 0, 0, 2, 0), (7, 5, 0, 0, 1, 1), (7, 5, 0, 0, 0, 2), (7, 4, 3, 0, 0, 0),
  (7, 4, 2, 1, 0, 0), (7, 4, 2, 0, 1, 0), (7, 4, 2, 0, 0, 1), (7, 4, 1, 2, 0, 0),
  (7, 4, 1, 1, 1, 0), (7, 4, 1, 1, 0, 1), (7, 4, 1, 0, 2, 0), (7, 4, 1, 0, 1, 1),
  (7, 4, 1, 0, 0, 2), (7, 4, 0, 3, 0, 0), (7, 4, 0, 2, 1, 0), (7, 4, 0, 2, 0, 1),
  (7, 4, 0, 1, 2, 0), (7, 4, 0, 1, 1, 1), (7, 4, 0, 1, 0, 2), (7, 4, 0, 0, 3, 0),
  (7, 4, 0, 0, 2, 1), (7, 4, 0, 0, 1, 2), (7, 4, 0, 0, 0, 3), (7, 3, 4, 0, 0, 0),
  (7, 3, 3, 1, 0, 0), (7, 3, 3, 0, 1, 0), (7, 3, 3, 0, 0, 1), (7, 3, 2, 2, 0, 0),
  (7, 3, 2, 1, 1, 0), (7, 3, 2, 1, 0, 1), (7, 3, 2, 0, 2, 0), (7, 3, 2, 0, 1, 1),
  (7, 3, 2, 0, 0, 2), (7, 3, 1, 3, 0, 0), (7, 3, 1, 2, 1, 0), (7, 3, 1, 2, 0, 1),
  (7, 3, 1, 1, 2, 0), (7, 3, 1, 1, 1, 1), (7, 3, 1, 1, 0, 2), (7, 3, 1, 0, 3, 0),
  (7, 3, 1, 0, 2, 1), (7, 3, 1, 0, 1, 2), (7, 3, 1, 0, 0, 3), (7, 3, 0, 4, 0, 0),
  (7, 3, 0, 3, 1, 0), (7, 3, 0, 3, 0, 1), (7, 3, 0, 2, 2, 0), (7, 3, 0, 2, 1, 1),
  (7, 3, 0, 2, 0, 2), (7, 3, 0, 1, 3, 0), (7, 3, 0, 1, 2, 1), (7, 3, 0, 1, 1, 2),
  (7, 3, 0, 1, 0, 3), (7, 3, 0, 0, 4, 0), (7, 3, 0, 0, 3, 1), (7, 3, 0, 0, 2, 2),
  (7, 3, 0, 0, 1, 3), (7, 3, 0, 0, 0, 4), (7, 2, 5, 0, 0, 0), (7, 2, 4, 1, 0, 0),
  (7, 2, 4, 0, 1, 0), (7, 2, 4, 0, 0, 1), (7, 2, 3, 2, 0, 0), (7, 2, 3, 1, 1, 0),
  (7, 2, 3, 1, 0, 1), (7, 2, 3, 0, 2, 0), (7, 2, 3, 0, 1, 1), (7, 2, 3, 0, 0, 2),
  (7, 2, 2, 3, 0, 0), (7, 2, 2, 2, 1, 0), (7, 2, 2, 2, 0, 1), (7, 2, 2, 1, 2, 0),
  (7, 2, 2, 1, 1, 1), (7, 2, 2, 1, 0, 2), (7, 2, 2, 0, 3, 0), (7, 2, 2, 0, 2, 1),
  (7, 2, 2, 0, 1, 2), (7, 2, 2, 0, 0, 3), (7, 2, 1, 4, 0, 0), (7, 2, 1, 3, 1, 0),
  (7, 2, 1, 3, 0, 1), (7, 2, 1, 2, 2, 0), (7, 2, 1, 2, 1, 1), (7, 2, 1, 2, 0, 2),
  (7, 2, 1, 1, 3, 0), (7, 2, 1, 1, 2, 1), (7, 2, 1, 1, 1, 2), (7, 2, 1, 1, 0, 3),
  (7, 2, 1, 0, 4, 0), (7, 2, 1, 0, 3, 1), (7, 2, 1, 0, 2, 2), (7, 2, 1, 0, 1, 3),
  (7, 2, 1, 0, 0, 4), (7, 2, 0, 5, 0, 0), (7, 2, 0, 4, 1, 0), (7, 2, 0, 4, 0, 1),
  (7, 2, 0, 3, 2, 0), (7, 2, 0, 3, 1, 1), (7, 2, 0, 3, 0, 2), (7, 2, 0, 2, 3, 0),
  (7, 2, 0, 2, 2, 1), (7, 2, 0, 2, 1, 2), (7, 2, 0, 2, 0, 3), (7, 2, 0, 1, 4, 0),
  (7, 2, 0, 1, 3, 1), (7, 2, 0, 1, 2, 2), (7, 2, 0, 1, 1, 3), (7, 2, 0, 1, 0, 4),
  (7, 2, 0, 0, 5, 0), (7, 2, 0, 0, 4, 1), (7, 2, 0, 0, 3, 2), (7, 2, 0, 0, 2, 3),
  (7, 2, 0, 0, 1, 4), (7, 2, 0, 0, 0, 5), (7, 1, 6, 0, 0, 0), (7, 1, 5, 1, 0, 0),
  (7, 1, 5, 0, 1, 0), (7, 1, 5, 0, 0, 1), (7, 1, 4, 2, 0, 0), (7, 1, 4, 1, 1, 0),
  (7, 1, 4, 1, 0, 1), (7, 1, 4, 0, 2, 0), (7, 1, 4, 0, 1, 1), (7, 1, 4, 0, 0, 2),
  (7, 1, 3, 3, 0, 0), (7, 1, 3, 2, 1, 0), (7, 1, 3, 2, 0, 1), (7, 1, 3, 1, 2, 0),
  (7, 1, 3, 1, 1, 1), (7, 1, 3, 1, 0, 2), (7, 1, 3, 0, 3, 0), (7, 1, 3, 0, 2, 1),
  (7, 1, 3, 0, 1, 2), (7, 1, 3, 0, 0, 3), (7, 1, 2, 4, 0, 0), (7, 1, 2, 3, 1, 0),
  (7, 1, 2, 3, 0, 1), (7, 1, 2, 2, 2, 0), (7, 1, 2, 2, 1, 1), (7, 1, 2, 2, 0, 2),
  (7, 1, 2, 1, 3, 0), (7, 1, 2, 1, 2, 1), (7, 1, 2, 1, 1, 2), (7, 1, 2, 1, 0, 3),
  (7, 1, 2, 0, 4, 0), (7, 1, 2, 0, 3, 1), (7, 1, 2, 0, 2, 2), (7, 1, 2, 0, 1, 3),
  (7, 1, 2, 0, 0, 4), (7, 1, 1, 5, 0, 0), (7, 1, 1, 4, 1, 0), (7, 1, 1, 4, 0, 1),
  (7, 1, 1, 3, 2, 0), (7, 1, 1, 3, 1, 1), (7, 1, 1, 3, 0, 2), (7, 1, 1, 2, 3, 0),
  (7, 1, 1, 2, 2, 1), (7, 1, 1, 2, 1, 2), (7, 1, 1, 2, 0, 3), (7, 1, 1, 1, 4, 0),
  (7, 1, 1, 1, 3, 1), (7, 1, 1, 1, 2, 2), (7, 1, 1, 1, 1, 3), (7, 1, 1, 1, 0, 4),
  (7, 1, 1, 0, 5, 0), (7, 1, 1, 0, 4, 1), (7, 1, 1, 0, 3, 2), (7, 1, 1, 0, 2, 3),
  (7, 1, 1, 0, 1, 4), (7, 1, 1, 0, 0, 5), (7, 1, 0, 6, 0, 0), (7, 1, 0, 5, 1, 0),
  (7, 1, 0, 5, 0, 1), (7, 1, 0, 4, 2, 0), (7, 1, 0, 4, 1, 1), (7, 1, 0, 4, 0, 2),
  (7, 1, 0, 3, 3, 0), (7, 1, 0, 3, 2, 1), (7, 1, 0, 3, 1, 2), (7, 1, 0, 3, 0, 3),
  (7, 1, 0, 2, 4, 0), (7, 1, 0, 2, 3, 1), (7, 1, 0, 2, 2, 2), (7, 1, 0, 2, 1, 3),
  (7, 1, 0, 2, 0, 4), (7, 1, 0, 1, 5, 0), (7, 1, 0, 1, 4, 1), (7, 1, 0, 1, 3, 2),
  (7, 1, 0, 1, 2, 3), (7, 1, 0, 1, 1, 4), (7, 1, 0, 1, 0, 5), (7, 1, 0, 0, 6, 0),
  (7, 1, 0, 0, 5, 1), (7, 1, 0, 0, 4, 2), (7, 1, 0, 0, 3, 3), (7, 1, 0, 0, 2, 4),
  (7, 1, 0, 0, 1, 5), (7, 1, 0, 0, 0, 6), (7, 0, 7, 0, 0, 0), (7, 0, 6, 1, 0, 0),
  (7, 0, 6, 0, 1, 0), (7, 0, 6, 0, 0, 1), (7, 0, 5, 2, 0, 0), (7, 0, 5, 1, 1, 0),
  (7, 0, 5, 1, 0, 1), (7, 0, 5, 0, 2, 0), (7, 0, 5, 0, 1, 1), (7, 0, 5, 0, 0, 2),
  (7, 0, 4, 3, 0, 0), (7, 0, 4, 2, 1, 0), (7, 0, 4, 2, 0, 1), (7, 0, 4, 1, 2, 0),
  (7, 0, 4, 1, 1, 1), (7, 0, 4, 1, 0, 2), (7, 0, 4, 0, 3, 0), (7, 0, 4, 0, 2, 1),
  (7, 0, 4, 0, 1, 2), (7, 0, 4, 0, 0, 3), (7, 0, 3, 4, 0, 0), (7, 0, 3, 3, 1, 0),
  (7, 0, 3, 3, 0, 1), (7, 0, 3, 2, 2, 0), (7, 0, 3, 2, 1, 1), (7, 0, 3, 2, 0, 2),
  (7, 0, 3, 1, 3, 0), (7, 0, 3, 1, 2, 1), (7, 0, 3, 1, 1, 2), (7, 0, 3, 1, 0, 3),
  (7, 0, 3, 0, 4, 0), (7, 0, 3, 0, 3, 1), (7, 0, 3, 0, 2, 2), (7, 0, 3, 0, 1, 3),
  (7, 0, 3, 0, 0, 4), (7, 0, 2, 5, 0, 0), (7, 0, 2, 4, 1, 0), (7, 0, 2, 4, 0, 1),
  (7, 0, 2, 3, 2, 0), (7, 0, 2, 3, 1, 1), (7, 0, 2, 3, 0, 2), (7, 0, 2, 2, 3, 0),
  (7, 0, 2, 2, 2, 1), (7, 0, 2, 2, 1, 2), (7, 0, 2, 2, 0, 3), (7, 0, 2, 1, 4, 0),
  (7, 0, 2, 1, 3, 1), (7, 0, 2, 1, 2, 2), (7, 0, 2, 1, 1, 3), (7, 0, 2, 1, 0, 4),
  (7, 0, 2, 0, 5, 0), (7, 0, 2, 0, 4, 1), (7, 0, 2, 0, 3, 2), (7, 0, 2, 0, 2, 3),
  (7, 0, 2, 0, 1, 4), (7, 0, 2, 0, 0, 5), (7, 0, 1, 6, 0, 0), (7, 0, 1, 5, 1, 0),
  (7, 0, 1, 5, 0, 1), (7, 0, 1, 4, 2, 0), (7, 0, 1, 4, 1, 1), (7, 0, 1, 4, 0, 2),
  (7, 0, 1, 3, 3, 0), (7, 0, 1, 3, 2, 1), (7, 0, 1, 3, 1, 2), (7, 0, 1, 3, 0, 3),
  (7, 0, 1, 2, 4, 0), (7, 0, 1, 2, 3, 1), (7, 0, 1, 2, 2, 2), (7, 0, 1, 2, 1, 3),
  (7, 0, 1, 2, 0, 4), (7, 0, 1, 1, 5, 0), (7, 0, 1, 1, 4, 1), (7, 0, 1, 1, 3, 2),
  (7, 0, 1, 1, 2, 3), (7, 0, 1, 1, 1, 4), (7, 0, 1, 1, 0, 5), (7, 0, 1, 0, 6, 0),
  (7, 0, 1, 0, 5, 1), (7, 0, 1, 0, 4, 2), (7, 0, 1, 0, 3, 3), (7, 0, 1, 0, 2, 4),
  (7, 0, 1, 0, 1, 5), (7, 0, 1, 0, 0, 6), (7, 0, 0, 7, 0, 0), (7, 0, 0, 6, 1, 0),
  (7, 0, 0, 6, 0, 1), (7, 0, 0, 5, 2, 0), (7, 0, 0, 5, 1, 1), (7, 0, 0, 5, 0, 2),
  (7, 0, 0, 4, 3, 0), (7, 0, 0, 4, 2, 1), (7, 0, 0, 4, 1, 2), (7, 0, 0, 4, 0, 3),
  (7, 0, 0, 3, 4, 0), (7, 0, 0, 3, 3, 1), (7, 0, 0, 3, 2, 2), (7, 0, 0, 3, 1, 3),
  (7, 0, 0, 3, 0, 4), (7, 0, 0, 2, 5, 0), (7, 0, 0, 2, 4, 1), (7, 0, 0, 2, 3, 2),
  (7, 0, 0, 2, 2, 3), (7, 0, 0, 2, 1, 4), (7, 0, 0, 2, 0, 5), (7, 0, 0, 1, 6, 0),
  (7, 0, 0, 1, 5, 1), (7, 0, 0, 1, 4, 2), (7, 0, 0, 1, 3, 3), (7, 0, 0, 1, 2, 4),
  (7, 0, 0, 1, 1, 5), (7, 0, 0, 1, 0, 6), (7, 0, 0, 0, 7, 0), (7, 0, 0, 0, 6, 1),
  (7, 0, 0, 0, 5, 2), (7, 0, 0, 0, 4, 3), (7, 0, 0, 0, 3, 4), (7, 0, 0, 0, 2, 5),
  (7, 0, 0, 0, 1, 6), (7, 0, 0, 0, 0, 7)
]

/-- Factor `C(b + c - 1, c)` in the multiset capacity (`1` if `c = 0`,
`0` if `b = 0 < c`). -/
def capFactor (b c : Nat) : Nat :=
  if c = 0 then 1 else binom (b + c - 1) c

/-- Raw multiset-type data `(r, S_tau, n_1(tau), c_tau)` for profile `p`,
before cell-dependent level bounds.  Count vectors with `c_tau = 0` (an
unsupported level used with positive multiplicity) are discarded. -/
def rawStates (p : List Nat) : List (Nat × Nat × Nat × Nat) :=
  let b1 := bCount p 1
  let b2 := bCount p 2
  let b3 := bCount p 3
  let b4 := bCount p 4
  let b5 := bCount p 5
  countVecs5.filterMap (fun (r, c1, c2, c3, c4, c5) =>
    let cap := capFactor b1 c1 * capFactor b2 c2 * capFactor b3 c3 *
      capFactor b4 c4 * capFactor b5 c5
    if cap = 0 then none
    else some (r, c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5, c1, cap))

/-- Precomputed ceiling factor `ceil(k * mn / md)`, `k = 1,...,6`. -/
def ceilMult (c : Cell) : Nat → Nat
  | 1 => c.ce1
  | 2 => c.ce2
  | 3 => c.ce3
  | 4 => c.ce4
  | 5 => c.ce5
  | _ => c.ce6

/-- Precomputed `r - 1 - floor((r-1) * mn / md)`, `r = 2,...,7`. -/
def tmaxOff (c : Cell) : Nat → Nat
  | 2 => c.to2
  | 3 => c.to3
  | 4 => c.to4
  | 5 => c.to5
  | 6 => c.to6
  | _ => c.to7

/-- A multiset-type variable block: length `r`, allowable levels `[lo,hi]`,
and multiplicity capacity `cap`. -/
structure TypeInfo where
  r : Nat
  lo : Nat
  hi : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- Finish all raw states for a fixed cell (direct structural recursion,
avoiding `Option` and `filterMap` for faster kernel reduction).  Since
`mn/md in [0,1)` we have `t_min = S` when `n_1 + 1 >= r`, and otherwise
`t_min = S - ceil((r - n_1 - 1) mn/md)`; also
`t_max = S + r - 1 - floor((r-1) mn/md)`. -/
def typesFromRaw (c : Cell) : List (Nat × Nat × Nat × Nat) → List TypeInfo
  | [] => []
  | (r, S, n1, cap) :: rest =>
      let tmin : Nat :=
        if n1 + 1 ≥ r then S else S - ceilMult c (r - (n1 + 1))
      let tmax : Nat := S + tmaxOff c r
      let lo : Nat := if r ≤ tmin then tmin else r
      let hi : Nat := if tmax ≤ 7 then tmax else 7
      if lo ≤ hi then
        { r := r, lo := lo, hi := hi, cap := cap } :: typesFromRaw c rest
      else typesFromRaw c rest

/-- The exact multiset-type list of the `q = 7` LP model for profile `p`
and cell `c`. -/
def typesOf (p : List Nat) (c : Cell) : List TypeInfo :=
  typesFromRaw c (rawStates p)

/-- `h_1^{(w)} = sum_{j <= min(w,5)} p_j - 1` (with `p_6 = 0`). -/
def H1 (p : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => match p with | p1 :: _ => p1 - 1 | _ => 0
  | 2 => match p with | p1 :: p2 :: _ => p1 + p2 - 1 | _ => 0
  | 3 => match p with | p1 :: p2 :: p3 :: _ => p1 + p2 + p3 - 1 | _ => 0
  | 4 => match p with | p1 :: p2 :: p3 :: p4 :: _ => p1 + p2 + p3 + p4 - 1 | _ => 0
  | _ => match p with | p1 :: p2 :: p3 :: p4 :: p5 :: _ => p1 + p2 + p3 + p4 + p5 - 1 | _ => 0

/-- `K_7(n) = 6 n(n-1) + C(n+5,6) - n^2`. -/
def Kfun (n : Nat) : Nat :=
  n * (n - 1) * 6 + binom (n + 5) 6 - n * n

/-- `L_p = sum_{j=1}^5 (j-1) p_j`. -/
def LpFun (p : List Nat) : Nat :=
  (List.range 5).foldl (fun acc i => acc + i * p.getD i 0) 0

/-- Positive `h`-row contribution to a variable of type length `r` at level
`j`: `sum_{rr = r, active} r * hN`. -/
def hPosSum (r j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, h) :: rest =>
      (if j ≤ r + w - 1 then r * h else 0) + hPosSum r j rest

/-- Negative `h`-row contribution to a variable of type length `r` at level
`j`: `sum_{rr = r+1, active} (H1(w)+r) * hN`. -/
def hNegSum (p : List Nat) (r j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, h) :: rest =>
      (if j ≤ r + w - 1 then (H1 p w + r) * h else 0) + hNegSum p r j rest

/-- Recursive check of all levels `j0, ..., j0+k-1` of one type block,
using only `Nat` arithmetic.  The scaled dual feasibility inequality
`ld * (W_t + W_r + W_h) <= L * (ld * (n(7-j)-7) + ln)` with nonpositive
weights `W = -N` is equivalent to
`ld * (neg + 7L) <= ld * (pos + base + L n (7-j)) + L ln`. -/
def checkLevels (p : List Nat) (n : Nat) (c : Cell) (L : Nat)
    (hW : List (List (Nat × Nat))) (r : Nat) (base : Nat)
    (j : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let pos := hPosSum r j (hW.getD (r - 2) [])
      let neg := hNegSum p r j (hW.getD (r - 1) [])
      let lhs : Nat := c.ld * (neg + 7 * L)
      let rhs : Nat := c.ld * (pos + base + L * n * (7 - j)) + L * c.ln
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

/-- Scaled absolute dual objective `L * (-sum_i y_i b_i) = sum N_i b_i`. -/
def dualAbsScaled (p : List Nat) (n : Nat) (types : List TypeInfo)
    (typeW : List Nat) (rsumW : List Nat)
    (hW : List (List (Nat × Nat))) : Nat :=
  let rec foldTypes : List TypeInfo → List Nat → Nat
    | [], [] => 0
    | t :: ts, w :: ws => w * t.cap + foldTypes ts ws
    | _, _ => 0
  let capPart := foldTypes types typeW
  let rPart := (List.range 6).foldl (fun acc i =>
    let r := i + 2
    acc + rsumW.getD i 0 * binom (n + r - 2) r) 0
  let hPart := (hW.getD 0 []).foldl (fun acc (w, h) =>
    let h1 := H1 p w
    acc + h * ((h1 + 1) * h1)) 0
  capPart + rPart + hPart

/-- Compact certificate record: common denominator `L`, dense nonnegative
absolute type weights `typeW`, dense `r`-sum weights `rsumW` (for
`r = 2,...,7`), and grouped `h` weights `hW` indexed by `rr - 2` with
entries `(w, hN)`.  `lowN/lowD` is the exact rational value of the dual
lower bound `const + dual`. -/
structure Rec where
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
  (r.cell < 24) &&
  (p.length == 5) &&
  (0 < L) &&
  (0 < r.lowD) &&
  (types.length == r.typeW.length) &&
  (r.rsumW.length == 6) &&
  (r.hW.length == 6) &&
  checkTypes p n c L r.rsumW r.hW types r.typeW &&
  (let dualAbs := dualAbsScaled p n types r.typeW r.rsumW r.hW
   let K0 : Nat := Kfun n - n * LpFun p
   let leftNum : Int :=
     Int.ofNat (K0 * c.ld * L) + Int.ofNat (n * c.ln * L) -
       Int.ofNat (dualAbs * c.ld)
   (leftNum * Int.ofNat r.lowD == r.lowN * Int.ofNat (c.ld * L)) &&
   (dualAbs * (c.ld * c.ed) <
      (K0 + 1) * (c.ld * L * c.ed) + c.en * c.ld * L +
        n * c.ln * L * c.ed))

/-- Boolean verifier of one dual certificate (computing the raw states of
its profile directly). -/
def checkRecord (p : List Nat) (r : Rec) : Bool :=
  checkRecWithRaw p (rawStates p) r

/-- A profile block: the profile `p`, its depth, its precomputed raw
multiset states, and the 24 cell certificates for that profile. -/
structure ProfileBlock where
  n : Nat
  p : List Nat
  raw : List (Nat × Nat × Nat × Nat)
  recs : List Rec
  deriving Repr

/-- Check a whole profile block: verify that `raw` is exactly the raw
multiset state list of `p`, that the 24 cells occur in order, and that
every cell certificate passes. -/
def checkBlock (b : ProfileBlock) : Bool :=
  (b.p.length == 5) &&
  (1 ≤ b.p.getD 0 0) &&
  (b.n == nOf b.p) &&
  ((b.n == 6) || (b.n == 7)) &&
  (b.raw == rawStates b.p) &&
  (b.recs.length == 24) &&
  (b.recs.map (fun r => r.cell) == List.range 24) &&
  b.recs.all (fun r => checkRecWithRaw b.p b.raw r)

end GeneralProfilesD7
