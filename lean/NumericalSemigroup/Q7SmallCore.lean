/-!
# `q = 7`, `n = 3,4,5`: exact certificate checker core

Pure kernel-checkable checker for the exact rational band/type/carry
relaxation of Lemma `lem:d7n345` of `papers/wilf-general-profiles.tex`.
All arithmetic is `Nat`/`Int`; there is no floating point, no `native_decide`,
no `sorry`, and no axiom beyond Lean's standard kernel axioms.

The checker mirrors `research/general-profiles/q7_small_lp_exact.py`.
Data are supplied by the chunk files `Q7SmallData_s*.lean`; the final
assembly and lookup interface live in `Q7SmallCert.lean`.
-/

namespace GeneralProfilesQ7Small

/-! ## Binomial coefficients (small lookup table) -/

/-- Pascal rows `0,1,...,21` of binomial coefficients. -/
def binomTable : List (List Nat) := [
  [1],
  [1,1],
  [1,2,1],
  [1,3,3,1],
  [1,4,6,4,1],
  [1,5,10,10,5,1],
  [1,6,15,20,15,6,1],
  [1,7,21,35,35,21,7,1],
  [1,8,28,56,70,56,28,8,1],
  [1,9,36,84,126,126,84,36,9,1],
  [1,10,45,120,210,252,210,120,45,10,1],
  [1,11,55,165,330,462,462,330,165,55,11,1],
  [1,12,66,220,495,792,924,792,495,220,66,12,1],
  [1,13,78,286,715,1287,1716,1716,1287,715,286,78,13,1],
  [1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1],
  [1,15,105,455,1365,3003,5005,6435,6435,5005,3003,1365,455,105,15,1],
  [1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1],
  [1,17,136,680,2380,6188,12376,19448,24310,24310,19448,12376,6188,2380,680,136,17,1],
  [1,18,153,816,3060,8568,18564,31824,43758,48620,43758,31824,18564,8568,3060,816,153,18,1],
  [1,19,171,969,3876,11628,27132,50388,75582,92378,92378,75582,50388,27132,11628,3876,969,171,19,1],
  [1,20,190,1140,4845,15504,38760,77520,125970,167960,184756,167960,125970,77520,38760,15504,4845,1140,190,20,1],
  [1,21,210,1330,5985,20349,54264,116280,203490,293930,352716,352716,293930,203490,116280,54264,20349,5985,1330,210,21,1]
]

/-- `binom n k`, for the small arguments (`n ≤ 17`) used by the checker. -/
def binom (n k : Nat) : Nat := (binomTable.getD n []).getD k 0

/-! ## Exact `α = ρ/m` cells -/

/-- A cell of the `α = ρ/m` partition.  `ln/ld` is the left endpoint `λ`
(used for the linear objective and for `tmax`), `mn/md` is the point `μ`
used for `tmin` (right endpoint for open cells, the breakpoint for point
cells), and `en/ed` is the open-cell rounding correction.  The `ce*` and
`to*` fields are the precomputed ceilings `ceil(k * μ)` and
`r - 1 - floor((r-1) * λ)`. -/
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

/-- The 24 cells: the 12 open intervals between consecutive breakpoints in
`{k/d : 1 ≤ d ≤ 6}`, followed by the 12 point cells at the breakpoints
below 1.  This is the exact order used by the data chunks. -/
def cells : List Cell := [
  { isOpen := true, ln := 0, ld := 1, mn := 1, md := 6, en := 1, ed := 1, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, ce6 := 1, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 6 },
  { isOpen := true, ln := 1, ld := 6, mn := 1, md := 5, en := 1, ed := 6, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 1, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 5 },
  { isOpen := true, ln := 1, ld := 5, mn := 1, md := 4, en := 1, ed := 5, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 1, ce5 := 2, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 4, to7 := 5 },
  { isOpen := true, ln := 1, ld := 4, mn := 1, md := 3, en := 1, ed := 4, ce1 := 1, ce2 := 1, ce3 := 1, ce4 := 2, ce5 := 2, ce6 := 2, to2 := 1, to3 := 2, to4 := 3, to5 := 3, to6 := 4, to7 := 5 },
  { isOpen := true, ln := 1, ld := 3, mn := 2, md := 5, en := 1, ed := 3, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 2, ce6 := 3, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 4, to7 := 4 },
  { isOpen := true, ln := 2, ld := 5, mn := 1, md := 2, en := 1, ed := 5, ce1 := 1, ce2 := 1, ce3 := 2, ce4 := 2, ce5 := 3, ce6 := 3, to2 := 1, to3 := 2, to4 := 2, to5 := 3, to6 := 3, to7 := 4 },
  { isOpen := true, ln := 1, ld := 2, mn := 3, md := 5, en := 1, ed := 2, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 3, ce6 := 4, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 3, to7 := 3 },
  { isOpen := true, ln := 3, ld := 5, mn := 2, md := 3, en := 1, ed := 5, ce1 := 1, ce2 := 2, ce3 := 2, ce4 := 3, ce5 := 4, ce6 := 4, to2 := 1, to3 := 1, to4 := 2, to5 := 2, to6 := 2, to7 := 3 },
  { isOpen := true, ln := 2, ld := 3, mn := 3, md := 4, en := 1, ed := 3, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 3, ce5 := 4, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 2, to6 := 2, to7 := 2 },
  { isOpen := true, ln := 3, ld := 4, mn := 4, md := 5, en := 1, ed := 4, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 4, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 2, to7 := 2 },
  { isOpen := true, ln := 4, ld := 5, mn := 5, md := 6, en := 1, ed := 5, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 2 },
  { isOpen := true, ln := 5, ld := 6, mn := 1, md := 1, en := 1, ed := 6, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, ce6 := 6, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 1 },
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
  { isOpen := false, ln := 5, ld := 6, mn := 5, md := 6, en := 0, ed := 1, ce1 := 1, ce2 := 2, ce3 := 3, ce4 := 4, ce5 := 5, ce6 := 5, to2 := 1, to3 := 1, to4 := 1, to5 := 1, to6 := 1, to7 := 1 }
]

/-- Default cell (only a fallback; valid indices are `< 24`). -/
def defaultCell : Cell :=
  { isOpen := false, ln := 0, ld := 1, mn := 0, md := 1, en := 0, ed := 1,
    ce1 := 0, ce2 := 0, ce3 := 0, ce4 := 0, ce5 := 0, ce6 := 0,
    to2 := 1, to3 := 2, to4 := 3, to5 := 4, to6 := 5, to7 := 6 }

def cellAt (i : Nat) : Cell := cells.getD i defaultCell

/-- Precomputed `ceil(k * μ)`, `k = 1,…,6`. -/
def ceilMult (c : Cell) : Nat → Nat
  | 1 => c.ce1
  | 2 => c.ce2
  | 3 => c.ce3
  | 4 => c.ce4
  | 5 => c.ce5
  | _ => c.ce6

/-- Precomputed `r - 1 - floor((r-1) * λ)`, `r = 2,…,7`. -/
def tmaxOff (c : Cell) : Nat → Nat
  | 2 => c.to2
  | 3 => c.to3
  | 4 => c.to4
  | 5 => c.to5
  | 6 => c.to6
  | _ => c.to7

/-! ## Profiles, multiset types and raw states -/

def nOf5 (p1 p2 p3 p4 p5 : Nat) : Nat := p1 + p2 + p3 + p4 + p5

/-- `b_1 = p_1 - 1`, `b_u = p_u` for `2 ≤ u ≤ 5`. -/
def bCount5 (p1 p2 p3 p4 p5 : Nat) : Nat → Nat
  | 1 => p1 - 1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | _ => p5

/-- `L_p = ∑_{j=1}^5 (j-1) p_j = p_2 + 2 p_3 + 3 p_4 + 4 p_5`. -/
def Lp5 (p1 p2 p3 p4 p5 : Nat) : Nat := p2 + 2 * p3 + 3 * p4 + 4 * p5

/-- `h_1^{(w)} = ∑_{j=1}^{min(w,5)} p_j - 1`. -/
def H1 (p1 p2 p3 p4 p5 : Nat) : Nat → Nat
  | 0 => 0
  | 1 => p1 - 1
  | 2 => p1 + p2 - 1
  | 3 => p1 + p2 + p3 - 1
  | 4 => p1 + p2 + p3 + p4 - 1
  | _ => p1 + p2 + p3 + p4 + p5 - 1

/-- `K_7(n) = 6 n (n-1) + C(n+5,6) - n^2`. -/
def Kfun (n : Nat) : Nat :=
  6 * n * (n - 1) + binom (n + 5) 6 - n * n

/-- `∑_{r=2}^7 C(n+r-2, r)`, the big-`M` base. -/
def sumBr (n : Nat) : Nat :=
  binom n 2 + binom (n + 1) 3 + binom (n + 2) 4 +
    binom (n + 3) 5 + binom (n + 4) 6 + binom (n + 5) 7

/-- `C(b+c-1, c)` with the convention `C(b+c-1,c)=0` when `b=0<c`. -/
def capFactor (b c : Nat) : Nat :=
  match c with
  | 0 => 1
  | c' + 1 =>
      match b with
      | 0 => 0
      | b' + 1 => binom (b' + c' + 1) (c' + 1)

/-- All count vectors `(r,c1,c2,c3,c4,c5)` with `2 ≤ r ≤ 7` and
`c1+⋯+c5 = r`, ordered by `r` and then by `c1,c2,c3,c4` descending.
This is the exact order of `itertools.combinations_with_replacement` on
the levels `1,2,3,4,5`. -/
def countVectors5 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (2,2,0,0,0,0), (2,1,1,0,0,0), (2,1,0,1,0,0), (2,1,0,0,1,0), (2,1,0,0,0,1), (2,0,2,0,0,0), (2,0,1,1,0,0), (2,0,1,0,1,0),
  (2,0,1,0,0,1), (2,0,0,2,0,0), (2,0,0,1,1,0), (2,0,0,1,0,1), (2,0,0,0,2,0), (2,0,0,0,1,1), (2,0,0,0,0,2), (3,3,0,0,0,0),
  (3,2,1,0,0,0), (3,2,0,1,0,0), (3,2,0,0,1,0), (3,2,0,0,0,1), (3,1,2,0,0,0), (3,1,1,1,0,0), (3,1,1,0,1,0), (3,1,1,0,0,1),
  (3,1,0,2,0,0), (3,1,0,1,1,0), (3,1,0,1,0,1), (3,1,0,0,2,0), (3,1,0,0,1,1), (3,1,0,0,0,2), (3,0,3,0,0,0), (3,0,2,1,0,0),
  (3,0,2,0,1,0), (3,0,2,0,0,1), (3,0,1,2,0,0), (3,0,1,1,1,0), (3,0,1,1,0,1), (3,0,1,0,2,0), (3,0,1,0,1,1), (3,0,1,0,0,2),
  (3,0,0,3,0,0), (3,0,0,2,1,0), (3,0,0,2,0,1), (3,0,0,1,2,0), (3,0,0,1,1,1), (3,0,0,1,0,2), (3,0,0,0,3,0), (3,0,0,0,2,1),
  (3,0,0,0,1,2), (3,0,0,0,0,3), (4,4,0,0,0,0), (4,3,1,0,0,0), (4,3,0,1,0,0), (4,3,0,0,1,0), (4,3,0,0,0,1), (4,2,2,0,0,0),
  (4,2,1,1,0,0), (4,2,1,0,1,0), (4,2,1,0,0,1), (4,2,0,2,0,0), (4,2,0,1,1,0), (4,2,0,1,0,1), (4,2,0,0,2,0), (4,2,0,0,1,1),
  (4,2,0,0,0,2), (4,1,3,0,0,0), (4,1,2,1,0,0), (4,1,2,0,1,0), (4,1,2,0,0,1), (4,1,1,2,0,0), (4,1,1,1,1,0), (4,1,1,1,0,1),
  (4,1,1,0,2,0), (4,1,1,0,1,1), (4,1,1,0,0,2), (4,1,0,3,0,0), (4,1,0,2,1,0), (4,1,0,2,0,1), (4,1,0,1,2,0), (4,1,0,1,1,1),
  (4,1,0,1,0,2), (4,1,0,0,3,0), (4,1,0,0,2,1), (4,1,0,0,1,2), (4,1,0,0,0,3), (4,0,4,0,0,0), (4,0,3,1,0,0), (4,0,3,0,1,0),
  (4,0,3,0,0,1), (4,0,2,2,0,0), (4,0,2,1,1,0), (4,0,2,1,0,1), (4,0,2,0,2,0), (4,0,2,0,1,1), (4,0,2,0,0,2), (4,0,1,3,0,0),
  (4,0,1,2,1,0), (4,0,1,2,0,1), (4,0,1,1,2,0), (4,0,1,1,1,1), (4,0,1,1,0,2), (4,0,1,0,3,0), (4,0,1,0,2,1), (4,0,1,0,1,2),
  (4,0,1,0,0,3), (4,0,0,4,0,0), (4,0,0,3,1,0), (4,0,0,3,0,1), (4,0,0,2,2,0), (4,0,0,2,1,1), (4,0,0,2,0,2), (4,0,0,1,3,0),
  (4,0,0,1,2,1), (4,0,0,1,1,2), (4,0,0,1,0,3), (4,0,0,0,4,0), (4,0,0,0,3,1), (4,0,0,0,2,2), (4,0,0,0,1,3), (4,0,0,0,0,4),
  (5,5,0,0,0,0), (5,4,1,0,0,0), (5,4,0,1,0,0), (5,4,0,0,1,0), (5,4,0,0,0,1), (5,3,2,0,0,0), (5,3,1,1,0,0), (5,3,1,0,1,0),
  (5,3,1,0,0,1), (5,3,0,2,0,0), (5,3,0,1,1,0), (5,3,0,1,0,1), (5,3,0,0,2,0), (5,3,0,0,1,1), (5,3,0,0,0,2), (5,2,3,0,0,0),
  (5,2,2,1,0,0), (5,2,2,0,1,0), (5,2,2,0,0,1), (5,2,1,2,0,0), (5,2,1,1,1,0), (5,2,1,1,0,1), (5,2,1,0,2,0), (5,2,1,0,1,1),
  (5,2,1,0,0,2), (5,2,0,3,0,0), (5,2,0,2,1,0), (5,2,0,2,0,1), (5,2,0,1,2,0), (5,2,0,1,1,1), (5,2,0,1,0,2), (5,2,0,0,3,0),
  (5,2,0,0,2,1), (5,2,0,0,1,2), (5,2,0,0,0,3), (5,1,4,0,0,0), (5,1,3,1,0,0), (5,1,3,0,1,0), (5,1,3,0,0,1), (5,1,2,2,0,0),
  (5,1,2,1,1,0), (5,1,2,1,0,1), (5,1,2,0,2,0), (5,1,2,0,1,1), (5,1,2,0,0,2), (5,1,1,3,0,0), (5,1,1,2,1,0), (5,1,1,2,0,1),
  (5,1,1,1,2,0), (5,1,1,1,1,1), (5,1,1,1,0,2), (5,1,1,0,3,0), (5,1,1,0,2,1), (5,1,1,0,1,2), (5,1,1,0,0,3), (5,1,0,4,0,0),
  (5,1,0,3,1,0), (5,1,0,3,0,1), (5,1,0,2,2,0), (5,1,0,2,1,1), (5,1,0,2,0,2), (5,1,0,1,3,0), (5,1,0,1,2,1), (5,1,0,1,1,2),
  (5,1,0,1,0,3), (5,1,0,0,4,0), (5,1,0,0,3,1), (5,1,0,0,2,2), (5,1,0,0,1,3), (5,1,0,0,0,4), (5,0,5,0,0,0), (5,0,4,1,0,0),
  (5,0,4,0,1,0), (5,0,4,0,0,1), (5,0,3,2,0,0), (5,0,3,1,1,0), (5,0,3,1,0,1), (5,0,3,0,2,0), (5,0,3,0,1,1), (5,0,3,0,0,2),
  (5,0,2,3,0,0), (5,0,2,2,1,0), (5,0,2,2,0,1), (5,0,2,1,2,0), (5,0,2,1,1,1), (5,0,2,1,0,2), (5,0,2,0,3,0), (5,0,2,0,2,1),
  (5,0,2,0,1,2), (5,0,2,0,0,3), (5,0,1,4,0,0), (5,0,1,3,1,0), (5,0,1,3,0,1), (5,0,1,2,2,0), (5,0,1,2,1,1), (5,0,1,2,0,2),
  (5,0,1,1,3,0), (5,0,1,1,2,1), (5,0,1,1,1,2), (5,0,1,1,0,3), (5,0,1,0,4,0), (5,0,1,0,3,1), (5,0,1,0,2,2), (5,0,1,0,1,3),
  (5,0,1,0,0,4), (5,0,0,5,0,0), (5,0,0,4,1,0), (5,0,0,4,0,1), (5,0,0,3,2,0), (5,0,0,3,1,1), (5,0,0,3,0,2), (5,0,0,2,3,0),
  (5,0,0,2,2,1), (5,0,0,2,1,2), (5,0,0,2,0,3), (5,0,0,1,4,0), (5,0,0,1,3,1), (5,0,0,1,2,2), (5,0,0,1,1,3), (5,0,0,1,0,4),
  (5,0,0,0,5,0), (5,0,0,0,4,1), (5,0,0,0,3,2), (5,0,0,0,2,3), (5,0,0,0,1,4), (5,0,0,0,0,5), (6,6,0,0,0,0), (6,5,1,0,0,0),
  (6,5,0,1,0,0), (6,5,0,0,1,0), (6,5,0,0,0,1), (6,4,2,0,0,0), (6,4,1,1,0,0), (6,4,1,0,1,0), (6,4,1,0,0,1), (6,4,0,2,0,0),
  (6,4,0,1,1,0), (6,4,0,1,0,1), (6,4,0,0,2,0), (6,4,0,0,1,1), (6,4,0,0,0,2), (6,3,3,0,0,0), (6,3,2,1,0,0), (6,3,2,0,1,0),
  (6,3,2,0,0,1), (6,3,1,2,0,0), (6,3,1,1,1,0), (6,3,1,1,0,1), (6,3,1,0,2,0), (6,3,1,0,1,1), (6,3,1,0,0,2), (6,3,0,3,0,0),
  (6,3,0,2,1,0), (6,3,0,2,0,1), (6,3,0,1,2,0), (6,3,0,1,1,1), (6,3,0,1,0,2), (6,3,0,0,3,0), (6,3,0,0,2,1), (6,3,0,0,1,2),
  (6,3,0,0,0,3), (6,2,4,0,0,0), (6,2,3,1,0,0), (6,2,3,0,1,0), (6,2,3,0,0,1), (6,2,2,2,0,0), (6,2,2,1,1,0), (6,2,2,1,0,1),
  (6,2,2,0,2,0), (6,2,2,0,1,1), (6,2,2,0,0,2), (6,2,1,3,0,0), (6,2,1,2,1,0), (6,2,1,2,0,1), (6,2,1,1,2,0), (6,2,1,1,1,1),
  (6,2,1,1,0,2), (6,2,1,0,3,0), (6,2,1,0,2,1), (6,2,1,0,1,2), (6,2,1,0,0,3), (6,2,0,4,0,0), (6,2,0,3,1,0), (6,2,0,3,0,1),
  (6,2,0,2,2,0), (6,2,0,2,1,1), (6,2,0,2,0,2), (6,2,0,1,3,0), (6,2,0,1,2,1), (6,2,0,1,1,2), (6,2,0,1,0,3), (6,2,0,0,4,0),
  (6,2,0,0,3,1), (6,2,0,0,2,2), (6,2,0,0,1,3), (6,2,0,0,0,4), (6,1,5,0,0,0), (6,1,4,1,0,0), (6,1,4,0,1,0), (6,1,4,0,0,1),
  (6,1,3,2,0,0), (6,1,3,1,1,0), (6,1,3,1,0,1), (6,1,3,0,2,0), (6,1,3,0,1,1), (6,1,3,0,0,2), (6,1,2,3,0,0), (6,1,2,2,1,0),
  (6,1,2,2,0,1), (6,1,2,1,2,0), (6,1,2,1,1,1), (6,1,2,1,0,2), (6,1,2,0,3,0), (6,1,2,0,2,1), (6,1,2,0,1,2), (6,1,2,0,0,3),
  (6,1,1,4,0,0), (6,1,1,3,1,0), (6,1,1,3,0,1), (6,1,1,2,2,0), (6,1,1,2,1,1), (6,1,1,2,0,2), (6,1,1,1,3,0), (6,1,1,1,2,1),
  (6,1,1,1,1,2), (6,1,1,1,0,3), (6,1,1,0,4,0), (6,1,1,0,3,1), (6,1,1,0,2,2), (6,1,1,0,1,3), (6,1,1,0,0,4), (6,1,0,5,0,0),
  (6,1,0,4,1,0), (6,1,0,4,0,1), (6,1,0,3,2,0), (6,1,0,3,1,1), (6,1,0,3,0,2), (6,1,0,2,3,0), (6,1,0,2,2,1), (6,1,0,2,1,2),
  (6,1,0,2,0,3), (6,1,0,1,4,0), (6,1,0,1,3,1), (6,1,0,1,2,2), (6,1,0,1,1,3), (6,1,0,1,0,4), (6,1,0,0,5,0), (6,1,0,0,4,1),
  (6,1,0,0,3,2), (6,1,0,0,2,3), (6,1,0,0,1,4), (6,1,0,0,0,5), (6,0,6,0,0,0), (6,0,5,1,0,0), (6,0,5,0,1,0), (6,0,5,0,0,1),
  (6,0,4,2,0,0), (6,0,4,1,1,0), (6,0,4,1,0,1), (6,0,4,0,2,0), (6,0,4,0,1,1), (6,0,4,0,0,2), (6,0,3,3,0,0), (6,0,3,2,1,0),
  (6,0,3,2,0,1), (6,0,3,1,2,0), (6,0,3,1,1,1), (6,0,3,1,0,2), (6,0,3,0,3,0), (6,0,3,0,2,1), (6,0,3,0,1,2), (6,0,3,0,0,3),
  (6,0,2,4,0,0), (6,0,2,3,1,0), (6,0,2,3,0,1), (6,0,2,2,2,0), (6,0,2,2,1,1), (6,0,2,2,0,2), (6,0,2,1,3,0), (6,0,2,1,2,1),
  (6,0,2,1,1,2), (6,0,2,1,0,3), (6,0,2,0,4,0), (6,0,2,0,3,1), (6,0,2,0,2,2), (6,0,2,0,1,3), (6,0,2,0,0,4), (6,0,1,5,0,0),
  (6,0,1,4,1,0), (6,0,1,4,0,1), (6,0,1,3,2,0), (6,0,1,3,1,1), (6,0,1,3,0,2), (6,0,1,2,3,0), (6,0,1,2,2,1), (6,0,1,2,1,2),
  (6,0,1,2,0,3), (6,0,1,1,4,0), (6,0,1,1,3,1), (6,0,1,1,2,2), (6,0,1,1,1,3), (6,0,1,1,0,4), (6,0,1,0,5,0), (6,0,1,0,4,1),
  (6,0,1,0,3,2), (6,0,1,0,2,3), (6,0,1,0,1,4), (6,0,1,0,0,5), (6,0,0,6,0,0), (6,0,0,5,1,0), (6,0,0,5,0,1), (6,0,0,4,2,0),
  (6,0,0,4,1,1), (6,0,0,4,0,2), (6,0,0,3,3,0), (6,0,0,3,2,1), (6,0,0,3,1,2), (6,0,0,3,0,3), (6,0,0,2,4,0), (6,0,0,2,3,1),
  (6,0,0,2,2,2), (6,0,0,2,1,3), (6,0,0,2,0,4), (6,0,0,1,5,0), (6,0,0,1,4,1), (6,0,0,1,3,2), (6,0,0,1,2,3), (6,0,0,1,1,4),
  (6,0,0,1,0,5), (6,0,0,0,6,0), (6,0,0,0,5,1), (6,0,0,0,4,2), (6,0,0,0,3,3), (6,0,0,0,2,4), (6,0,0,0,1,5), (6,0,0,0,0,6),
  (7,7,0,0,0,0), (7,6,1,0,0,0), (7,6,0,1,0,0), (7,6,0,0,1,0), (7,6,0,0,0,1), (7,5,2,0,0,0), (7,5,1,1,0,0), (7,5,1,0,1,0),
  (7,5,1,0,0,1), (7,5,0,2,0,0), (7,5,0,1,1,0), (7,5,0,1,0,1), (7,5,0,0,2,0), (7,5,0,0,1,1), (7,5,0,0,0,2), (7,4,3,0,0,0),
  (7,4,2,1,0,0), (7,4,2,0,1,0), (7,4,2,0,0,1), (7,4,1,2,0,0), (7,4,1,1,1,0), (7,4,1,1,0,1), (7,4,1,0,2,0), (7,4,1,0,1,1),
  (7,4,1,0,0,2), (7,4,0,3,0,0), (7,4,0,2,1,0), (7,4,0,2,0,1), (7,4,0,1,2,0), (7,4,0,1,1,1), (7,4,0,1,0,2), (7,4,0,0,3,0),
  (7,4,0,0,2,1), (7,4,0,0,1,2), (7,4,0,0,0,3), (7,3,4,0,0,0), (7,3,3,1,0,0), (7,3,3,0,1,0), (7,3,3,0,0,1), (7,3,2,2,0,0),
  (7,3,2,1,1,0), (7,3,2,1,0,1), (7,3,2,0,2,0), (7,3,2,0,1,1), (7,3,2,0,0,2), (7,3,1,3,0,0), (7,3,1,2,1,0), (7,3,1,2,0,1),
  (7,3,1,1,2,0), (7,3,1,1,1,1), (7,3,1,1,0,2), (7,3,1,0,3,0), (7,3,1,0,2,1), (7,3,1,0,1,2), (7,3,1,0,0,3), (7,3,0,4,0,0),
  (7,3,0,3,1,0), (7,3,0,3,0,1), (7,3,0,2,2,0), (7,3,0,2,1,1), (7,3,0,2,0,2), (7,3,0,1,3,0), (7,3,0,1,2,1), (7,3,0,1,1,2),
  (7,3,0,1,0,3), (7,3,0,0,4,0), (7,3,0,0,3,1), (7,3,0,0,2,2), (7,3,0,0,1,3), (7,3,0,0,0,4), (7,2,5,0,0,0), (7,2,4,1,0,0),
  (7,2,4,0,1,0), (7,2,4,0,0,1), (7,2,3,2,0,0), (7,2,3,1,1,0), (7,2,3,1,0,1), (7,2,3,0,2,0), (7,2,3,0,1,1), (7,2,3,0,0,2),
  (7,2,2,3,0,0), (7,2,2,2,1,0), (7,2,2,2,0,1), (7,2,2,1,2,0), (7,2,2,1,1,1), (7,2,2,1,0,2), (7,2,2,0,3,0), (7,2,2,0,2,1),
  (7,2,2,0,1,2), (7,2,2,0,0,3), (7,2,1,4,0,0), (7,2,1,3,1,0), (7,2,1,3,0,1), (7,2,1,2,2,0), (7,2,1,2,1,1), (7,2,1,2,0,2),
  (7,2,1,1,3,0), (7,2,1,1,2,1), (7,2,1,1,1,2), (7,2,1,1,0,3), (7,2,1,0,4,0), (7,2,1,0,3,1), (7,2,1,0,2,2), (7,2,1,0,1,3),
  (7,2,1,0,0,4), (7,2,0,5,0,0), (7,2,0,4,1,0), (7,2,0,4,0,1), (7,2,0,3,2,0), (7,2,0,3,1,1), (7,2,0,3,0,2), (7,2,0,2,3,0),
  (7,2,0,2,2,1), (7,2,0,2,1,2), (7,2,0,2,0,3), (7,2,0,1,4,0), (7,2,0,1,3,1), (7,2,0,1,2,2), (7,2,0,1,1,3), (7,2,0,1,0,4),
  (7,2,0,0,5,0), (7,2,0,0,4,1), (7,2,0,0,3,2), (7,2,0,0,2,3), (7,2,0,0,1,4), (7,2,0,0,0,5), (7,1,6,0,0,0), (7,1,5,1,0,0),
  (7,1,5,0,1,0), (7,1,5,0,0,1), (7,1,4,2,0,0), (7,1,4,1,1,0), (7,1,4,1,0,1), (7,1,4,0,2,0), (7,1,4,0,1,1), (7,1,4,0,0,2),
  (7,1,3,3,0,0), (7,1,3,2,1,0), (7,1,3,2,0,1), (7,1,3,1,2,0), (7,1,3,1,1,1), (7,1,3,1,0,2), (7,1,3,0,3,0), (7,1,3,0,2,1),
  (7,1,3,0,1,2), (7,1,3,0,0,3), (7,1,2,4,0,0), (7,1,2,3,1,0), (7,1,2,3,0,1), (7,1,2,2,2,0), (7,1,2,2,1,1), (7,1,2,2,0,2),
  (7,1,2,1,3,0), (7,1,2,1,2,1), (7,1,2,1,1,2), (7,1,2,1,0,3), (7,1,2,0,4,0), (7,1,2,0,3,1), (7,1,2,0,2,2), (7,1,2,0,1,3),
  (7,1,2,0,0,4), (7,1,1,5,0,0), (7,1,1,4,1,0), (7,1,1,4,0,1), (7,1,1,3,2,0), (7,1,1,3,1,1), (7,1,1,3,0,2), (7,1,1,2,3,0),
  (7,1,1,2,2,1), (7,1,1,2,1,2), (7,1,1,2,0,3), (7,1,1,1,4,0), (7,1,1,1,3,1), (7,1,1,1,2,2), (7,1,1,1,1,3), (7,1,1,1,0,4),
  (7,1,1,0,5,0), (7,1,1,0,4,1), (7,1,1,0,3,2), (7,1,1,0,2,3), (7,1,1,0,1,4), (7,1,1,0,0,5), (7,1,0,6,0,0), (7,1,0,5,1,0),
  (7,1,0,5,0,1), (7,1,0,4,2,0), (7,1,0,4,1,1), (7,1,0,4,0,2), (7,1,0,3,3,0), (7,1,0,3,2,1), (7,1,0,3,1,2), (7,1,0,3,0,3),
  (7,1,0,2,4,0), (7,1,0,2,3,1), (7,1,0,2,2,2), (7,1,0,2,1,3), (7,1,0,2,0,4), (7,1,0,1,5,0), (7,1,0,1,4,1), (7,1,0,1,3,2),
  (7,1,0,1,2,3), (7,1,0,1,1,4), (7,1,0,1,0,5), (7,1,0,0,6,0), (7,1,0,0,5,1), (7,1,0,0,4,2), (7,1,0,0,3,3), (7,1,0,0,2,4),
  (7,1,0,0,1,5), (7,1,0,0,0,6), (7,0,7,0,0,0), (7,0,6,1,0,0), (7,0,6,0,1,0), (7,0,6,0,0,1), (7,0,5,2,0,0), (7,0,5,1,1,0),
  (7,0,5,1,0,1), (7,0,5,0,2,0), (7,0,5,0,1,1), (7,0,5,0,0,2), (7,0,4,3,0,0), (7,0,4,2,1,0), (7,0,4,2,0,1), (7,0,4,1,2,0),
  (7,0,4,1,1,1), (7,0,4,1,0,2), (7,0,4,0,3,0), (7,0,4,0,2,1), (7,0,4,0,1,2), (7,0,4,0,0,3), (7,0,3,4,0,0), (7,0,3,3,1,0),
  (7,0,3,3,0,1), (7,0,3,2,2,0), (7,0,3,2,1,1), (7,0,3,2,0,2), (7,0,3,1,3,0), (7,0,3,1,2,1), (7,0,3,1,1,2), (7,0,3,1,0,3),
  (7,0,3,0,4,0), (7,0,3,0,3,1), (7,0,3,0,2,2), (7,0,3,0,1,3), (7,0,3,0,0,4), (7,0,2,5,0,0), (7,0,2,4,1,0), (7,0,2,4,0,1),
  (7,0,2,3,2,0), (7,0,2,3,1,1), (7,0,2,3,0,2), (7,0,2,2,3,0), (7,0,2,2,2,1), (7,0,2,2,1,2), (7,0,2,2,0,3), (7,0,2,1,4,0),
  (7,0,2,1,3,1), (7,0,2,1,2,2), (7,0,2,1,1,3), (7,0,2,1,0,4), (7,0,2,0,5,0), (7,0,2,0,4,1), (7,0,2,0,3,2), (7,0,2,0,2,3),
  (7,0,2,0,1,4), (7,0,2,0,0,5), (7,0,1,6,0,0), (7,0,1,5,1,0), (7,0,1,5,0,1), (7,0,1,4,2,0), (7,0,1,4,1,1), (7,0,1,4,0,2),
  (7,0,1,3,3,0), (7,0,1,3,2,1), (7,0,1,3,1,2), (7,0,1,3,0,3), (7,0,1,2,4,0), (7,0,1,2,3,1), (7,0,1,2,2,2), (7,0,1,2,1,3),
  (7,0,1,2,0,4), (7,0,1,1,5,0), (7,0,1,1,4,1), (7,0,1,1,3,2), (7,0,1,1,2,3), (7,0,1,1,1,4), (7,0,1,1,0,5), (7,0,1,0,6,0),
  (7,0,1,0,5,1), (7,0,1,0,4,2), (7,0,1,0,3,3), (7,0,1,0,2,4), (7,0,1,0,1,5), (7,0,1,0,0,6), (7,0,0,7,0,0), (7,0,0,6,1,0),
  (7,0,0,6,0,1), (7,0,0,5,2,0), (7,0,0,5,1,1), (7,0,0,5,0,2), (7,0,0,4,3,0), (7,0,0,4,2,1), (7,0,0,4,1,2), (7,0,0,4,0,3),
  (7,0,0,3,4,0), (7,0,0,3,3,1), (7,0,0,3,2,2), (7,0,0,3,1,3), (7,0,0,3,0,4), (7,0,0,2,5,0), (7,0,0,2,4,1), (7,0,0,2,3,2),
  (7,0,0,2,2,3), (7,0,0,2,1,4), (7,0,0,2,0,5), (7,0,0,1,6,0), (7,0,0,1,5,1), (7,0,0,1,4,2), (7,0,0,1,3,3), (7,0,0,1,2,4),
  (7,0,0,1,1,5), (7,0,0,1,0,6), (7,0,0,0,7,0), (7,0,0,0,6,1), (7,0,0,0,5,2), (7,0,0,0,4,3), (7,0,0,0,3,4), (7,0,0,0,2,5),
  (7,0,0,0,1,6), (7,0,0,0,0,7)
]

/-- Raw multiset states `(r, S_τ, n_1(τ), c_τ)` for profile `p`, with
zero-capacity count vectors omitted. -/
def rawStatesAux (b1 b2 b3 b4 b5 : Nat) :
    List (Nat × Nat × Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [] => []
  | (r, c1, c2, c3, c4, c5) :: rest =>
      let cap := capFactor b1 c1 * capFactor b2 c2 * capFactor b3 c3 *
        capFactor b4 c4 * capFactor b5 c5
      if cap = 0 then rawStatesAux b1 b2 b3 b4 b5 rest
      else (r, c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5, c1, cap) ::
        rawStatesAux b1 b2 b3 b4 b5 rest

def rawStates (p1 p2 p3 p4 p5 : Nat) : List (Nat × Nat × Nat × Nat) :=
  rawStatesAux (p1 - 1) p2 p3 p4 p5 countVectors5

/-- A multiset-type variable block: exact length `r`, allowed level interval
`[lo,hi]`, and multiplicity capacity `cap = c_τ`. -/
structure TypeInfo where
  r : Nat
  lo : Nat
  hi : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- The type list of profile `p` in cell `c`, in the exact order of the
Python model. -/
def typesFromRawAux (c : Cell) :
    List (Nat × Nat × Nat × Nat) → List TypeInfo
  | [] => []
  | (r, S, n1, cap) :: rest =>
      let tmin :=
        if n1 + 1 ≥ r then S else S - ceilMult c (r - (n1 + 1))
      let tmax := S + tmaxOff c r
      let lo := max r tmin
      let hi := min 7 tmax
      if lo ≤ hi then
        { r := r, lo := lo, hi := hi, cap := cap } ::
          typesFromRawAux c rest
      else typesFromRawAux c rest

def typesFromRaw (c : Cell) (raw : List (Nat × Nat × Nat × Nat)) :
    List TypeInfo :=
  typesFromRawAux c raw

/-! ## Sparse `h`-row contribution sums -/

def hPosSum (r j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, N) :: rest =>
      (if j ≤ r + w - 1 then r * N else 0) + hPosSum r j rest

def hNegSum (p1 p2 p3 p4 p5 r j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, N) :: rest =>
      (if j ≤ r + w - 1 then (H1 p1 p2 p3 p4 p5 w + r) * N else 0) +
        hNegSum p1 p2 p3 p4 p5 r j rest

/-- Individual dual feasibility check for levels `j, …, j+k-1` of one type. -/
def checkLevels (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L : Nat)
    (r : Nat) (base : Nat) (posGrp negGrp : List (Nat × Nat))
    (j : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let pos := hPosSum r j posGrp
      let neg := hNegSum p1 p2 p3 p4 p5 r j negGrp
      let lhs : Nat := c.ld * (neg + 7 * L)
      let rhs : Nat := c.ld * (pos + base + L * n * (7 - j)) + L * c.ln
      (lhs ≤ rhs) &&
        checkLevels p1 p2 p3 p4 p5 n c L r base posGrp negGrp (j + 1) k

def checkTypeBlock (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L : Nat)
    (rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (t : TypeInfo) (tw : Nat) : Bool :=
  let rw := rsumW.getD (t.r - 2) 0
  let posGrp := hW.getD (t.r - 2) []
  let negGrp := hW.getD (t.r - 1) []
  checkLevels p1 p2 p3 p4 p5 n c L t.r (tw + rw) posGrp negGrp
    t.lo (t.hi + 1 - t.lo)

def checkTypes (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L : Nat)
    (rsumW : List Nat) (hW : List (List (Nat × Nat))) :
    List TypeInfo → List Nat → Bool
  | [], [] => true
  | t :: ts, w :: ws =>
      checkTypeBlock p1 p2 p3 p4 p5 n c L rsumW hW t w &&
        checkTypes p1 p2 p3 p4 p5 n c L rsumW hW ts ws
  | _, _ => false

def validHGroup : List (Nat × Nat) → Bool
  | [] => true
  | (w, _) :: rest => (1 ≤ w) && (w ≤ 6) && validHGroup rest

def validHList : List (List (Nat × Nat)) → Bool
  | [] => true
  | g :: gs => validHGroup g && validHList gs

def typeCapSum : List TypeInfo → List Nat → Nat
  | [], [] => 0
  | t :: ts, w :: ws => w * t.cap + typeCapSum ts ws
  | _, _ => 0

def rsumCap (n : Nat) (rsumW : List Nat) : Nat :=
  rsumW.getD 0 0 * binom n 2 +
  rsumW.getD 1 0 * binom (n + 1) 3 +
  rsumW.getD 2 0 * binom (n + 2) 4 +
  rsumW.getD 3 0 * binom (n + 3) 5 +
  rsumW.getD 4 0 * binom (n + 4) 6 +
  rsumW.getD 5 0 * binom (n + 5) 7

def h2CapAux (p1 p2 p3 p4 p5 : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, N) :: rest =>
      let h := H1 p1 p2 p3 p4 p5 w
      N * ((h + 1) * h) + h2CapAux p1 p2 p3 p4 p5 rest

def h2Cap (p1 p2 p3 p4 p5 : Nat)
    (hW : List (List (Nat × Nat))) : Nat :=
  h2CapAux p1 p2 p3 p4 p5 (hW.getD 0 [])

/-- Integer-scaled strict margin `lower + 1 > 0`, with all terms moved to
`Nat`. -/
def marginOK (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L dualAbs : Nat) : Bool :=
  let lp := Lp5 p1 p2 p3 p4 p5
  let k := Kfun n
  dualAbs * c.ld * c.ed + n * lp * c.ld * L * c.ed <
    (k + 1) * c.ld * L * c.ed + c.en * c.ld * L + c.ln * n * L * c.ed

/-- Direct LP dual certificate check (the `'lp'` cases). -/
def checkLP (p1 p2 p3 p4 p5 : Nat) (c : Cell) (types : List TypeInfo)
    (L : Nat) (typeW rsumW : List Nat)
    (hW : List (List (Nat × Nat))) : Bool :=
  let n := nOf5 p1 p2 p3 p4 p5
  (0 < L) &&
  (typeW.length == types.length) &&
  (rsumW.length == 6) &&
  (hW.length == 6) &&
  validHList hW &&
  checkTypes p1 p2 p3 p4 p5 n c L rsumW hW types typeW &&
  marginOK p1 p2 p3 p4 p5 n c L
    (typeCapSum types typeW + rsumCap n rsumW + h2Cap p1 p2 p3 p4 p5 hW)

/-! ## Support-branch trees for the pairwise capacity constraints -/

def anyTypeAt (r j : Nat) : List TypeInfo → Bool
  | [] => false
  | t :: ts =>
      ((t.r == r) && (t.lo ≤ j) && (j ≤ t.hi)) || anyTypeAt r j ts

def pairsForR (types : List TypeInfo) (r : Nat) : List (Nat × Nat) :=
  (List.range (8 - r)).filterMap (fun k =>
    let j := r + k
    if anyTypeAt r j types then some (r, j) else none)

/-- The pairs `(r,j)` carrying at least one variable `x_{τ,j}` of length
`r`, ordered by `r` then `j`. -/
def pairsOf (types : List TypeInfo) : List (Nat × Nat) :=
  (List.range 6).flatMap (fun i => pairsForR types (i + 2))

/-- A stratum of the capacity constraint list: a fixed `r=1` stratum with
size `b_u`, or a variable stratum attached to the support variable `pid`. -/
inductive Stratum where
  | fixed (u size : Nat)
  | var (u r pid : Nat)
  deriving Repr, DecidableEq

def Stratum.au : Stratum → Nat
  | fixed u _ => u
  | var u _ _ => u

def Stratum.ar : Stratum → Nat
  | fixed _ _ => 1
  | var _ r _ => r

def Stratum.asize : Stratum → Nat
  | fixed _ sz => sz
  | var _ _ _ => 0

def Stratum.apid : Stratum → Nat
  | fixed _ _ => 0
  | var _ _ p => p

def fixedStrata (p1 p2 p3 p4 p5 : Nat) : List Stratum :=
  (if 0 < p1 - 1 then [Stratum.fixed 1 (p1 - 1)] else []) ++
  (if 0 < p2 then [Stratum.fixed 2 p2] else []) ++
  (if 0 < p3 then [Stratum.fixed 3 p3] else []) ++
  (if 0 < p4 then [Stratum.fixed 4 p4] else []) ++
  (if 0 < p5 then [Stratum.fixed 5 p5] else [])

def varStrataAux : List (Nat × Nat) → Nat → List Stratum
  | [], _ => []
  | (r, j) :: rest, k => Stratum.var j r k :: varStrataAux rest (k + 1)

def strataOf (p1 p2 p3 p4 p5 : Nat)
    (pairs : List (Nat × Nat)) : List Stratum :=
  fixedStrata p1 p2 p3 p4 p5 ++ varStrataAux pairs 0

def getStratumD : List Stratum → Nat → Stratum
  | [], _ => Stratum.fixed 0 0
  | s :: _, 0 => s
  | _ :: ss, k + 1 => getStratumD ss k

/-- Dual certificate for one tree leaf: sparse absolute weights on the
`h` rows, plus dense weights on type rows, `r`-sum rows, support rows
`β_{r,j} ≤ B_r z_{r,j}`, `z ≤ 1` rows, and sparse weights on pair rows. -/
structure Leaf where
  L : Nat
  typeW : List Nat
  rsumW : List Nat
  hW : List (List (Nat × Nat))
  betaW : List Nat
  zW : List Nat
  pairW : List (Nat × Nat × Nat)
  deriving Repr

inductive Tree where
  | leaf (lf : Leaf)
  | branch (z : Nat) (left right : Tree)
  deriving Repr

def isFixed : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (k', _) :: rest, k => (k' == k) || isFixed rest k

def fixedVal (fixed : List (Nat × Nat)) (k : Nat) : Nat :=
  let rec go : List (Nat × Nat) → Nat
    | [] => 0
    | (k', v) :: rest => if k' == k then v else go rest
  go fixed

/-- Coefficient of a variable of length `r` at level `j` in the capacity
pair row indexed by strata `(ia,ib)`. -/
def pairCoeffX (strata : List Stratum) (ia ib r j : Nat) : Nat :=
  let sa := getStratumD strata ia
  let sb := getStratumD strata ib
  let u := sa.au
  let ra := sa.ar
  let v := sb.au
  let s := sb.ar
  let t := ra + s
  (if r == t && t ≤ j && j ≤ u + v - 2 then 1 else 0) +
  (if 2 ≤ ra && r == ra && j == u then 1 else 0) +
  (if 2 ≤ s && r == s && j == v then 1 else 0)

def pairXSum (strata : List Stratum) :
    List (Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (ia, ib, N) :: rest, r, j =>
      pairCoeffX strata ia ib r j * N + pairXSum strata rest r j

/-- Weight of the `β_{r,j} ≤ B_r z_{r,j}` row at pair `(r,j)`; zero if
absent (absent entries only make the check stricter). -/
def betaAt (r j : Nat) : List (Nat × Nat) → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | (r', j') :: ps, w :: ws =>
      if r' == r && j' == j then w else betaAt r j ps ws

def validPairW (S : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (ia, ib, _) :: rest =>
      (ia ≤ ib) && (ib < S) && validPairW S rest

def checkLeafVar (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L : Nat)
    (strata : List Stratum) (pairs : List (Nat × Nat))
    (lf : Leaf) (r : Nat) (tw rw : Nat) (j : Nat) : Bool :=
  let beta := betaAt r j pairs lf.betaW
  let pairX := pairXSum strata lf.pairW r j
  let pos := hPosSum r j (lf.hW.getD (r - 2) [])
  let neg := hNegSum p1 p2 p3 p4 p5 r j (lf.hW.getD (r - 1) [])
  let lhs : Nat := c.ld * (neg + 7 * L)
  let rhs : Nat :=
    c.ld * (pos + tw + rw + beta + pairX + L * n * (7 - j)) + L * c.ln
  lhs ≤ rhs

def checkLeafLevels (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L : Nat)
    (strata : List Stratum) (pairs : List (Nat × Nat))
    (lf : Leaf) (r : Nat) (tw rw : Nat) (j : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      checkLeafVar p1 p2 p3 p4 p5 n c L strata pairs lf r tw rw j &&
        checkLeafLevels p1 p2 p3 p4 p5 n c L strata pairs lf r tw rw
          (j + 1) k

def checkLeafTypes (p1 p2 p3 p4 p5 n : Nat) (c : Cell) (L : Nat)
    (strata : List Stratum) (pairs : List (Nat × Nat))
    (lf : Leaf) : List TypeInfo → List Nat → Bool
  | [], [] => true
  | t :: ts, tw :: tws =>
      let rw := lf.rsumW.getD (t.r - 2) 0
      checkLeafLevels p1 p2 p3 p4 p5 n c L strata pairs lf t.r tw rw
          t.lo (t.hi + 1 - t.lo) &&
        checkLeafTypes p1 p2 p3 p4 p5 n c L strata pairs lf ts tws
  | _, _ => false

/-- Sum of `Mbig`-weights of pair rows touching support variable `k`. -/
def pairOccSum (strata : List Stratum) :
    List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (ia, ib, N) :: rest, k =>
      let sa := getStratumD strata ia
      let sb := getStratumD strata ib
      let oa := if 2 ≤ sa.ar && sa.apid == k then 1 else 0
      let ob := if 2 ≤ sb.ar && sb.apid == k then 1 else 0
      (oa + ob) * N + pairOccSum strata rest k

def checkLeafZ (n Mbig : Nat) (strata : List Stratum)
    (fixed : List (Nat × Nat)) (pairW : List (Nat × Nat × Nat)) :
    Nat → List (Nat × Nat) → List Nat → List Nat → Bool
  | _, [], [], [] => true
  | k, (r, _) :: ps, b :: bs, z :: zs =>
      (if isFixed fixed k then true
       else binom (n + r - 2) r * b ≤ z + Mbig * pairOccSum strata pairW k) &&
        checkLeafZ n Mbig strata fixed pairW (k + 1) ps bs zs
  | _, _, _, _ => false

/-- Objective contribution of the support rows `β ≤ B z` and `z ≤ 1`. -/
def betaZObj (n : Nat) (fixed : List (Nat × Nat)) :
    Nat → List (Nat × Nat) → List Nat → List Nat → Nat
  | _, [], [], [] => 0
  | k, (r, _) :: ps, b :: bs, z :: zs =>
      let fv := fixedVal fixed k
      binom (n + r - 2) r * b * fv + z * (1 - fv) +
        betaZObj n fixed (k + 1) ps bs zs
  | _, _, _, _ => 0

/-- Objective contribution of the capacity pair rows. -/
def pairObjAux (n Mbig : Nat) (strata : List Stratum)
    (fixed : List (Nat × Nat)) :
    List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (ia, ib, N) :: rest =>
      let sa := getStratumD strata ia
      let sb := getStratumD strata ib
      let u := sa.au
      let ra := sa.ar
      let v := sb.au
      let s := sb.ar
      let t := ra + s
      let Bt := binom (n + t - 2) t
      let cb := (if ra == 1 then sa.asize else 0) +
        (if s == 1 then sb.asize else 0)
      let nz := (if 2 ≤ ra then 1 else 0) + (if 2 ≤ s then 1 else 0)
      let fva := if 2 ≤ ra then fixedVal fixed sa.apid else 0
      let fvb := if 2 ≤ s then fixedVal fixed sb.apid else 0
      let adj := Bt + 1 - cb + nz * Mbig - Mbig * (fva + fvb)
      N * adj + pairObjAux n Mbig strata fixed rest

/-- Vertical `u`-level of stratum (unused helper kept for readability). -/
def leafBaseObj (p1 p2 p3 p4 p5 : Nat) (types : List TypeInfo)
    (lf : Leaf) (n : Nat) : Nat :=
  typeCapSum types lf.typeW + rsumCap n lf.rsumW +
    h2Cap p1 p2 p3 p4 p5 lf.hW

def checkLeaf (p1 p2 p3 p4 p5 : Nat) (c : Cell) (types : List TypeInfo)
    (pairs : List (Nat × Nat)) (strata : List Stratum) (Mbig : Nat)
    (fixed : List (Nat × Nat)) (lf : Leaf) : Bool :=
  let n := nOf5 p1 p2 p3 p4 p5
  let S := strata.length
  (0 < lf.L) &&
  (lf.typeW.length == types.length) &&
  (lf.rsumW.length == 6) &&
  (lf.hW.length == 6) &&
  validHList lf.hW &&
  (lf.betaW.length == pairs.length) &&
  (lf.zW.length == pairs.length) &&
  validPairW S lf.pairW &&
  checkLeafTypes p1 p2 p3 p4 p5 n c lf.L strata pairs lf types lf.typeW &&
  checkLeafZ n Mbig strata fixed lf.pairW 0 pairs lf.betaW lf.zW &&
  marginOK p1 p2 p3 p4 p5 n c lf.L
    (leafBaseObj p1 p2 p3 p4 p5 types lf n +
      betaZObj n fixed 0 pairs lf.betaW lf.zW +
      pairObjAux n Mbig strata fixed lf.pairW)

def checkTree (p1 p2 p3 p4 p5 : Nat) (c : Cell)
    (types : List TypeInfo) (pairs : List (Nat × Nat))
    (strata : List Stratum) (Mbig : Nat) :
    Tree → List (Nat × Nat) → Bool
  | Tree.leaf lf, fixed => checkLeaf p1 p2 p3 p4 p5 c types pairs strata Mbig fixed lf
  | Tree.branch z l r, fixed =>
      (!isFixed fixed z) && (z < pairs.length) &&
      checkTree p1 p2 p3 p4 p5 c types pairs strata Mbig l ((z, 0) :: fixed) &&
      checkTree p1 p2 p3 p4 p5 c types pairs strata Mbig r ((z, 1) :: fixed)

/-- One case certificate: direct LP dual, or a support-branch tree with
leaf duals. -/
inductive Cert where
  | lp (L : Nat) (typeW rsumW : List Nat)
      (hW : List (List (Nat × Nat)))
  | tree (root : Tree)
  deriving Repr

def checkCert (p1 p2 p3 p4 p5 : Nat)
    (raw : List (Nat × Nat × Nat × Nat)) (c : Cell) : Cert → Bool
  | Cert.lp L typeW rsumW hW =>
      let types := typesFromRaw c raw
      checkLP p1 p2 p3 p4 p5 c types L typeW rsumW hW
  | Cert.tree root =>
      let types := typesFromRaw c raw
      let pairs := pairsOf types
      let strata := strataOf p1 p2 p3 p4 p5 pairs
      let Mbig := sumBr (nOf5 p1 p2 p3 p4 p5) + nOf5 p1 p2 p3 p4 p5 + 9
      checkTree p1 p2 p3 p4 p5 c types pairs strata Mbig root []

def checkCerts (p1 p2 p3 p4 p5 : Nat)
    (raw : List (Nat × Nat × Nat × Nat)) :
    List Cell → List Cert → Bool
  | [], [] => true
  | c :: cs, cert :: rest =>
      checkCert p1 p2 p3 p4 p5 raw c cert &&
        checkCerts p1 p2 p3 p4 p5 raw cs rest
  | _, _ => false

/-- A profile block: profile `p`, its precomputed raw multiset states
(checked against `rawStates p`), and its 24 cell certificates in the exact
order of `cells`. -/
structure Block where
  p : List Nat
  raw : List (Nat × Nat × Nat × Nat)
  certs : List Cert
  deriving Repr

def checkBlock (b : Block) : Bool :=
  match b.p with
  | [p1, p2, p3, p4, p5] =>
      let n := nOf5 p1 p2 p3 p4 p5
      (1 ≤ p1) && (n = 3 || n = 4 || n = 5) &&
      (b.raw == rawStates p1 p2 p3 p4 p5) &&
      (b.certs.length == 24) &&
      checkCerts p1 p2 p3 p4 p5 b.raw cells b.certs
  | _ => false

end GeneralProfilesQ7Small
