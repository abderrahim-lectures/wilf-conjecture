import Mathlib
import NumericalSemigroup.Depth7Capacity
import NumericalSemigroup.GeneralProfileBands

/-!
# Finite model for the depth-seven `n = 3,4,5` relaxation (`lem:d7n345`)

This file mirrors the exact LP model of
`research/general-profiles/q7_small_lp_exact.py`:

* the 24 exact rational `α = ρ/m` cells;
* the 120 profiles with `n ∈ {3,4,5}`;
* the multiset-type variables `x_{τ,j}`, support variables `z_{r,j}`;
* the exact row families (type capacities, exact-length caps, Macaulay band
  rows, big-`M` support rows, `z ≤ 1`, and pairwise sumset-capacity rows);
* the semantic certificate predicates `DirectDualOK` and `SupportTreeOK`
  used by the soundness proof.

All definitions are `Nat`/`Int` or exact rationals; no floating point.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-! ## 1. Rational cells -/

/-- A cell of the `α`-partition.  For an open cell `(λ, μ)` we store both
endpoints `ln/ld = λ < μ = rn/rd`; for a point cell `λ = μ`.
`en/ed` is the open-cell rounding correction (`0` on point cells). -/
structure Cell where
  isOpen : Bool
  ln : Nat
  ld : Nat
  rn : Nat
  rd : Nat
  en : Nat
  ed : Nat
  deriving Repr, DecidableEq

/-- The 24 exact cells of `[0,1)`, in the order used by
`research/general-profiles/q7_small_lp_exact.py`. -/
def cells : List Cell :=
  [ { isOpen := false, ln := 0, ld := 1, rn := 0, rd := 1, en := 0, ed := 1 },
    { isOpen := true,  ln := 0, ld := 1, rn := 1, rd := 6, en := 1, ed := 1 },
    { isOpen := false, ln := 1, ld := 6, rn := 1, rd := 6, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 6, rn := 1, rd := 5, en := 1, ed := 6 },
    { isOpen := false, ln := 1, ld := 5, rn := 1, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 5, rn := 1, rd := 4, en := 1, ed := 5 },
    { isOpen := false, ln := 1, ld := 4, rn := 1, rd := 4, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 4, rn := 1, rd := 3, en := 1, ed := 4 },
    { isOpen := false, ln := 1, ld := 3, rn := 1, rd := 3, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 3, rn := 2, rd := 5, en := 1, ed := 3 },
    { isOpen := false, ln := 2, ld := 5, rn := 2, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 2, ld := 5, rn := 1, rd := 2, en := 1, ed := 5 },
    { isOpen := false, ln := 1, ld := 2, rn := 1, rd := 2, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 2, rn := 3, rd := 5, en := 1, ed := 2 },
    { isOpen := false, ln := 3, ld := 5, rn := 3, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 3, ld := 5, rn := 2, rd := 3, en := 1, ed := 5 },
    { isOpen := false, ln := 2, ld := 3, rn := 2, rd := 3, en := 0, ed := 1 },
    { isOpen := true,  ln := 2, ld := 3, rn := 3, rd := 4, en := 1, ed := 3 },
    { isOpen := false, ln := 3, ld := 4, rn := 3, rd := 4, en := 0, ed := 1 },
    { isOpen := true,  ln := 3, ld := 4, rn := 4, rd := 5, en := 1, ed := 4 },
    { isOpen := false, ln := 4, ld := 5, rn := 4, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 4, ld := 5, rn := 5, rd := 6, en := 1, ed := 5 },
    { isOpen := false, ln := 5, ld := 6, rn := 5, rd := 6, en := 0, ed := 1 },
    { isOpen := true,  ln := 5, ld := 6, rn := 1, rd := 1, en := 1, ed := 6 } ]

def cellAt (i : Nat) : Cell :=
  cells.getD i { isOpen := false, ln := 0, ld := 1, rn := 0, rd := 1, en := 0, ed := 1 }

/-- Rational left endpoint `λ = ln/ld`. -/
def Cell.lam (c : Cell) : ℚ := (c.ln : ℚ) / (c.ld : ℚ)
/-- Rational right endpoint `μ = rn/rd`. -/
def Cell.mu (c : Cell) : ℚ := (c.rn : ℚ) / (c.rd : ℚ)
/-- Open-cell rounding correction `extra = en/ed`. -/
def Cell.extra (c : Cell) : ℚ := (c.en : ℚ) / (c.ed : ℚ)

/-- Membership of `α = ρ/m` in a cell, written without rationals. -/
def Cell.Contains (c : Cell) (ρ m : Nat) : Prop :=
  if c.isOpen then c.ln * m < ρ * c.ld ∧ ρ * c.rd < c.rn * m
  else ρ * c.ld = c.ln * m

/-- Computable boolean version of `Cell.Contains`. -/
def Cell.containsB (c : Cell) (ρ m : Nat) : Bool :=
  if c.isOpen then decide (c.ln * m < ρ * c.ld ∧ ρ * c.rd < c.rn * m)
  else decide (ρ * c.ld = c.ln * m)

lemma Cell.containsB_iff (c : Cell) (ρ m : Nat) :
    c.containsB ρ m = true ↔ c.Contains ρ m := by
  cases c
  simp only [Cell.containsB, Cell.Contains]
  split <;> simp

/-- Every `α = ρ/m ∈ [0,1)` lies in one of the 24 cells. -/
theorem cells_cover (ρ m : Nat) (hm : 0 < m) (hρ : ρ < m) :
    ∃ c ∈ cells, c.Contains ρ m := by
  have hany : cells.any (fun c => c.containsB ρ m) = true := by
    simp only [cells, List.any_cons, List.any_nil, Cell.containsB,
      Bool.or_eq_true, Bool.false_eq_true, ite_true, ite_false,
      decide_eq_true_eq]
    omega
  exact List.any_eq_true.mp hany |>.imp (fun c hc => ⟨hc.1, (Cell.containsB_iff c ρ m).mp hc.2⟩)

/-- Basic arithmetic facts about all cells (checked by kernel `decide`). -/
lemma cells_ld_pos : ∀ c ∈ cells, 0 < c.ld := by decide
lemma cells_rd_pos : ∀ c ∈ cells, 0 < c.rd := by decide
lemma cells_ed_pos : ∀ c ∈ cells, 0 < c.ed := by decide
lemma cells_ln_lt_ld : ∀ c ∈ cells, c.ln < c.ld := by decide
lemma cells_extra_open : ∀ c ∈ cells, c.isOpen = true → c.en = 1 ∧ c.ed = c.ld := by decide
lemma cells_extra_point : ∀ c ∈ cells, c.isOpen = false → c.en = 0 := by decide
lemma cells_point_eq : ∀ c ∈ cells, c.isOpen = false → c.rn = c.ln ∧ c.rd = c.ld := by decide
lemma cells_lam_le_mu : ∀ c ∈ cells, c.ln * c.rd ≤ c.rn * c.ld := by decide

/-! ## 2. Profiles, multiset types, strata and supports -/

/-- Sum of the five profile entries. -/
def nOf (p : List Nat) : Nat :=
  p.getD 0 0 + p.getD 1 0 + p.getD 2 0 + p.getD 3 0 + p.getD 4 0

/-- Level count `b_u` of `B = Pleft \\ {m}` from the 5-entry profile `p`. -/
def bCount (p : List Nat) (u : Nat) : Nat :=
  if u = 1 then p.getD 0 0 - 1
  else if u ≤ 5 then p.getD (u - 1) 0 else 0

/-- Supported levels of `B` (those with positive `b_u`). -/
def supp (p : List Nat) : List Nat :=
  ([1,2,3,4,5]).filter (fun u => 0 < bCount p u)

/-- All nondecreasing length-`k` combinations with repetition from
`levels`, in lexicographic order. -/
def enumCWR : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | u :: us, k + 1 =>
      (List.range (k + 2)).flatMap (fun i =>
        let c := k + 1 - i
        (enumCWR us (k + 1 - c)).map (fun rest => List.replicate c u ++ rest))

/-- Capacity `c_τ = ∏_u C(b_u + n_u - 1, n_u)` of a multiset type `cu`. -/
def capOf (p : List Nat) (cu : List Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    let u := i + 1
    let k := cu.count u
    if k = 0 then acc
    else acc * Nat.choose (bCount p u + k - 1) k) 1

/-- Floor of `c * num/den` for a signed integer `c` and naturals. -/
def floorMul (num den : Nat) (c : Int) : Int :=
  if c ≥ 0 then Int.ofNat ((c.toNat * num) / den)
  else - Int.ofNat ((((-c).toNat * num + den - 1) / den))

/-- Ceiling of the nonnegative rational `num/den`. -/
def ceilPos (num den : Nat) : Nat := (num + den - 1) / den

/-- A multiset-type variable block: its sorted level multiset `cu`, length
`r`, allowable level interval `[lo,hi]`, and multiplicity capacity `cap`. -/
structure TypeInfo where
  cu : List Nat
  r : Nat
  lo : Nat
  hi : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- Lower level cutoff (as an `Int`) for a type `(r,cu)` in cell `c`. -/
def typeLoInt (p : List Nat) (c : Cell) (r : Nat) (cu : List Nat) : Int :=
  let n1 := cu.count 1
  let S := cu.sum
  let c1 : Int := Int.ofNat n1 + 1 - Int.ofNat r
  let tmin : Int := Int.ofNat S +
    (if c1 ≥ 0 then floorMul c.ln c.ld c1 else floorMul c.rn c.rd c1)
  max (max (Int.ofNat r) tmin) 2

/-- Upper level cutoff (as an `Int`) for a type `(r,cu)` in cell `c`. -/
def typeHiInt (p : List Nat) (c : Cell) (r : Nat) (cu : List Nat) : Int :=
  let S := cu.sum
  let tmax : Int := Int.ofNat S +
    Int.ofNat (ceilPos (r * c.ld - (r - 1) * c.ln) c.ld) - 1
  min 7 tmax

/-- Construct the type block for a level multiset `cu` of length `r`,
or `none` if its capacity is zero or its allowable level interval is empty. -/
def mkType (p : List Nat) (c : Cell) (r : Nat) (cu : List Nat) : Option TypeInfo :=
  let cap := capOf p cu
  if cap = 0 then none
  else if typeLoInt p c r cu ≤ typeHiInt p c r cu then
    some { cu := cu, r := r, lo := (typeLoInt p c r cu).toNat,
           hi := (typeHiInt p c r cu).toNat, cap := cap }
  else none

/-- The exact type list of the `q = 7` model for profile `p` and cell `c`. -/
def typesOf (p : List Nat) (c : Cell) : List TypeInfo :=
  (List.range 6).flatMap (fun i =>
    (enumCWR (supp p) (i + 2)).filterMap (mkType p c (i + 2)))

/-- `h_1^{(w)} = ∑_{1 ≤ j ≤ min(w,5)} b_j`. -/
def H1 (p : List Nat) (w : Nat) : Nat :=
  let limit := min w 5
  (List.range limit).foldl (fun acc i => acc + bCount p (i + 1)) 0

/-- `K_7(n) = 6 n(n-1) + C(n+5,6) - n^2`. -/
def Kfun (n : Nat) : Int :=
  (n * (n - 1) * 6 : Nat) + Nat.choose (n + 5) 6 - (n * n : Nat)

/-- `L_p = ∑_{j=1}^5 (j-1) p_j`. -/
def LpFun (p : List Nat) : Nat :=
  (List.range 5).foldl (fun acc i => acc + i * p.getD i 0) 0

/-- The big-`M` constant used in the support rows. -/
def Mbig (n : Nat) : Nat :=
  Nat.choose n 2 + Nat.choose (n + 1) 3 + Nat.choose (n + 2) 4 +
    Nat.choose (n + 3) 5 + Nat.choose (n + 4) 6 + Nat.choose (n + 5) 7 +
    (n - 1) + 10

/-- `B_r = C(n+r-2, r)`. -/
def Br (p : List Nat) (r : Nat) : Nat := Nat.choose (nOf p + r - 2) r

/-- Does a type list have a variable at length `r`, level `j`? -/
def bvNonempty (types : List TypeInfo) (r j : Nat) : Bool :=
  types.any (fun t => t.r == r && t.lo ≤ j && j ≤ t.hi)

/-- Active `β`-pairs `(r,j)` in the order `r = 2..7`, `j = r..7`. -/
def pairsOf (p : List Nat) (c : Cell) : List (Nat × Nat) :=
  (List.range 6).flatMap (fun i =>
    let r := i + 2
    (List.range (8 - r)).filterMap (fun k =>
      let j := r + k
      if bvNonempty (typesOf p c) r j then some (r, j) else none))

/-- Stratum labels `(u, r)`: primitive strata `(u,1)` with `b_u > 0`,
followed by active `β`-pairs. -/
def strataOf (p : List Nat) (c : Cell) : List (Nat × Nat) :=
  ((supp p).map (fun u => (u, 1))) ++
    ((pairsOf p c).map (fun pr => (pr.2, pr.1)))

/-- All profiles `[p1,p2,p3,p4,p5]` with `p1 ≥ 1` and `p1+...+p5 = n`. -/
def profilesOf (n : Nat) : List (List Nat) :=
  (List.range (n + 1)).flatMap (fun p1 =>
   (List.range (n + 1)).flatMap (fun p2 =>
    (List.range (n + 1)).flatMap (fun p3 =>
     (List.range (n + 1)).flatMap (fun p4 =>
      (List.range (n + 1)).filterMap (fun p5 =>
        if 1 ≤ p1 ∧ p1 + p2 + p3 + p4 + p5 = n then
          some [p1, p2, p3, p4, p5]
        else none)))))

/-- Membership of a concrete five-entry profile in `profilesOf n`. -/
lemma mem_profilesOf_of {n p1 p2 p3 p4 p5 : Nat} (h1 : 1 ≤ p1)
    (hsum : p1 + p2 + p3 + p4 + p5 = n) :
    [p1, p2, p3, p4, p5] ∈ profilesOf n := by
  simp only [profilesOf, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  refine ⟨p1, by omega, p2, by omega, p3, by omega, p4, by omega, p5, by omega, ?_⟩
  simp [h1, hsum]

/-! ## 3. LP model: variables, rows, coefficients, objective -/

/-- Number of types `τ` in the model. -/
def numTypes (p : List Nat) (c : Cell) : Nat := (typesOf p c).length

/-- The `ti`-th type block. -/
def typeAt (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) : TypeInfo :=
  (typesOf p c).get ti

/-- The `x_{τ,j}` variables: a type index and a level `j ∈ [lo, hi]`. -/
abbrev XVar (p : List Nat) (c : Cell) :=
  { q : Fin (numTypes p c) × Fin 8 //
    (typeAt p c q.1).lo ≤ q.2.val ∧ q.2.val ≤ (typeAt p c q.1).hi }

/-- Number of support variables `z_{r,j}`. -/
def numPairs (p : List Nat) (c : Cell) : Nat := (pairsOf p c).length

/-- The support variables `z_{r,j}`, indexed by `(r,j) ∈ pairsOf p c`. -/
abbrev ZVar (p : List Nat) (c : Cell) := Fin (numPairs p c)

/-- All primal columns of the capacity model: `x`-variables and `z`-variables. -/
abbrev Col (p : List Nat) (c : Cell) := XVar p c ⊕ ZVar p c

/-- The type block of an `x`-variable. -/
def xType (p : List Nat) (c : Cell) (x : XVar p c) : TypeInfo :=
  typeAt p c x.val.1

/-- The level of an `x`-variable. -/
def xLevel (p : List Nat) (c : Cell) (x : XVar p c) : Nat := x.val.2.val

/-- The `k`-th active `β`-pair. -/
def pairAt (p : List Nat) (c : Cell) (k : Fin (numPairs p c)) : Nat × Nat :=
  (pairsOf p c).get k

/-- The `i`-th stratum label `(u,r)`. -/
def strataAt (p : List Nat) (c : Cell) (i : Fin (strataOf p c).length) : Nat × Nat :=
  (strataOf p c).get i

/-- Bool: is there a type of length `r`? -/
def hasTypeR (p : List Nat) (c : Cell) (r : Nat) : Bool :=
  (typesOf p c).any (fun t => t.r == r)

/-- Bool: is there a variable of length `r` at level `j`? -/
def hasXVar (p : List Nat) (c : Cell) (r j : Nat) : Bool :=
  (typesOf p c).any (fun t => t.r == r && decide (t.lo ≤ j ∧ j ≤ t.hi))

/-- Bool: is `h_r^{(w)}` nonempty in the band variables? -/
def hasXBand (p : List Nat) (c : Cell) (r w : Nat) : Bool :=
  (List.range 8).any (fun j =>
    hasXVar p c r j && decide (r ≤ j ∧ j ≤ min 7 (r + w - 1)))

/-- Bool: the band row `(w,r)` is present in the Python model. -/
def bandActive (p : List Nat) (c : Cell) (w r : Nat) : Bool :=
  if r = 2 then hasXBand p c 2 w
  else hasXBand p c r w || hasXBand p c (r - 1) w

/-- Row tags for the base (capacity-free) model. -/
abbrev Row0Tag (p : List Nat) (c : Cell) :=
  Fin (numTypes p c) ⊕ (Fin 6 ⊕ (Fin 6 × Fin 6))

/-- Active base rows: type rows, exact-length rows, and Macaulay band rows. -/
def row0Active (p : List Nat) (c : Cell) (tag : Row0Tag p c) : Bool :=
  match tag with
  | Sum.inl _ => true
  | Sum.inr (Sum.inl ri) => hasTypeR p c (ri.val + 2)
  | Sum.inr (Sum.inr (wi, ri)) => bandActive p c (wi.val + 1) (ri.val + 2)

/-- The base (no-capacity) row index type. -/
abbrev Row0 (p : List Nat) (c : Cell) :=
  { tag : Row0Tag p c // row0Active p c tag = true }

/-- Row tags for the capacity-supported model. -/
abbrev ExtraTag (p : List Nat) (c : Cell) :=
  Fin (numPairs p c) ⊕
    (Fin (numPairs p c) ⊕ (Fin (strataOf p c).length × Fin (strataOf p c).length))

/-- Bool: the pairwise capacity row `(ia,ib)` is nonempty in the Python model. -/
def capRowNonempty (p : List Nat) (c : Cell)
    (ia ib : Fin (strataOf p c).length) : Bool :=
  let st := strataOf p c
  let (u, r) := st.get ia
  let (v, s) := st.get ib
  if ia.val > ib.val then false
  else if 2 ≤ r ∨ 2 ≤ s then true
  else
    (List.range 8).any (fun l =>
      decide (r + s ≤ l ∧ l ≤ min 7 (u + v - 2)) &&
        bvNonempty (typesOf p c) (r + s) l)

/-- Active extra rows: pair-support rows, `z ≤ 1` rows, capacity rows. -/
def extraActive (p : List Nat) (c : Cell) (tag : ExtraTag p c) : Bool :=
  match tag with
  | Sum.inl _ => true
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr (ia, ib)) => capRowNonempty p c ia ib

/-- Extra row index type (capacity rows present). -/
abbrev RowExtra (p : List Nat) (c : Cell) :=
  { tag : ExtraTag p c // extraActive p c tag = true }

/-- Full row index type of the capacity-supported model. -/
abbrev RowC (p : List Nat) (c : Cell) := Row0 p c ⊕ RowExtra p c

/-- Contribution of a capacity row for strata `(u,r),(v,s)` to an `x`-column. -/
def capXCoeff (p : List Nat) (c : Cell) (u r v s : Nat) (x : XVar p c) : ℚ :=
  (if (xType p c x).r = r + s ∧ r + s ≤ xLevel p c x ∧
        xLevel p c x ≤ min 7 (u + v - 2) then 1 else 0) +
    (if 2 ≤ r ∧ (xType p c x).r = r ∧ xLevel p c x = u then 1 else 0) +
    (if 2 ≤ s ∧ (xType p c x).r = s ∧ xLevel p c x = v then 1 else 0)

/-- Contribution of a capacity row for strata `(u,r),(v,s)` to a `z`-column. -/
def capZCoeff (p : List Nat) (c : Cell) (u r v s : Nat)
    (k : Fin (numPairs p c)) : ℚ :=
  (if 2 ≤ r ∧ pairAt p c k = (r, u) then (Mbig (nOf p) : ℚ) else 0) +
    (if 2 ≤ s ∧ pairAt p c k = (s, v) then (Mbig (nOf p) : ℚ) else 0)

/-- Right-hand side of a capacity row for strata `(u,r),(v,s)`. -/
def capRhs (p : List Nat) (c : Cell) (u r v s : Nat) : ℚ :=
  let cb : Nat := (if r = 1 then bCount p u else 0) +
    (if s = 1 then bCount p v else 0)
  let nz : Nat := (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0)
  ((((Br p (r + s) : Nat) : ℤ) + 1 - (cb : ℤ) +
      ((nz * Mbig (nOf p) : Nat) : ℤ) : ℤ) : ℚ)

/-- Coefficient of a base row on an `x`-variable. -/
def coef0 (p : List Nat) (c : Cell) (row : Row0 p c) (x : XVar p c) : ℚ :=
  match row.val with
  | Sum.inl ti =>
      if x.val.1 = ti then 1 else 0
  | Sum.inr (Sum.inl ri) =>
      if (xType p c x).r = ri.val + 2 then 1 else 0
  | Sum.inr (Sum.inr (wi, ri)) =>
      let w := wi.val + 1
      let r := ri.val + 2
      if r = 2 then
        (if (xType p c x).r = 2 ∧ 2 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (2 + w - 1) then 2 else 0)
      else
        ((if (xType p c x).r = r ∧ r ≤ xLevel p c x ∧
              xLevel p c x ≤ min 7 (r + w - 1) then (r : ℚ) else 0) -
          (if (xType p c x).r = r - 1 ∧ r - 1 ≤ xLevel p c x ∧
              xLevel p c x ≤ min 7 ((r - 1) + w - 1)
           then ((H1 p w + r - 1 : Nat) : ℚ) else 0))

/-- Right-hand side of a base row. -/
def rhs0 (p : List Nat) (c : Cell) (row : Row0 p c) : ℚ :=
  match row.val with
  | Sum.inl ti => ((typeAt p c ti).cap : ℚ)
  | Sum.inr (Sum.inl ri) => (Br p (ri.val + 2) : ℚ)
  | Sum.inr (Sum.inr (wi, ri)) =>
      let w := wi.val + 1
      let r := ri.val + 2
      if r = 2 then ((H1 p w + 1) * H1 p w : Nat)
      else 0

/-- Coefficient of an extra row on a full column. -/
def coefExtra (p : List Nat) (c : Cell) (row : RowExtra p c) (col : Col p c) : ℚ :=
  match row.val with
  | Sum.inl k =>
      match col with
      | Sum.inl x =>
          if (xType p c x).r = (pairAt p c k).1 ∧ xLevel p c x = (pairAt p c k).2
          then 1 else 0
      | Sum.inr k' =>
          if k' = k then -((Br p (pairAt p c k).1 : Nat) : ℚ) else 0
  | Sum.inr (Sum.inl k) =>
      match col with
      | Sum.inl _ => 0
      | Sum.inr k' => if k' = k then 1 else 0
  | Sum.inr (Sum.inr (ia, ib)) =>
      let (u, r) := strataAt p c ia
      let (v, s) := strataAt p c ib
      match col with
      | Sum.inl x => capXCoeff p c u r v s x
      | Sum.inr k' => capZCoeff p c u r v s k'

/-- Right-hand side of an extra row. -/
def rhsExtra (p : List Nat) (c : Cell) (row : RowExtra p c) : ℚ :=
  match row.val with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (ia, ib)) =>
      let (u, r) := strataAt p c ia
      let (v, s) := strataAt p c ib
      capRhs p c u r v s

/-- Coefficient of a row of the capacity model on a full column. -/
def coefC (p : List Nat) (c : Cell) (row : RowC p c) (col : Col p c) : ℚ :=
  match row with
  | Sum.inl r0 =>
      match col with
      | Sum.inl x => coef0 p c r0 x
      | Sum.inr _ => 0
  | Sum.inr re => coefExtra p c re col

/-- Right-hand side of a row of the capacity model. -/
def rhsC (p : List Nat) (c : Cell) (row : RowC p c) : ℚ :=
  match row with
  | Sum.inl r0 => rhs0 p c r0
  | Sum.inr re => rhsExtra p c re

/-- Objective coefficient of an `x`-variable:
`n(7-j) - 7 + λ`. -/
def objX (p : List Nat) (c : Cell) (x : XVar p c) : ℚ :=
  ((((nOf p : ℤ) * ((7 - xLevel p c x : Nat) : ℤ) - 7 : ℤ) : ℚ) + c.lam)

/-- Objective coefficient of a full column (`z`-columns have coefficient `0`). -/
def objC (p : List Nat) (c : Cell) (col : Col p c) : ℚ :=
  match col with
  | Sum.inl x => objX p c x
  | Sum.inr _ => 0

/-- Constant term of the relaxation objective for profile `p` and cell `c`:
`K_7(n) - n L_p + λ n + extra`. -/
def constQ (p : List Nat) (c : Cell) : ℚ :=
  (Kfun (nOf p) : ℚ) - (nOf p : ℚ) * (LpFun p : ℚ) +
    c.lam * (nOf p : ℚ) + c.extra

/-! ## 4. Semantic dual-certificate predicates -/

/-- A fixed-assignment map for support variables. -/
abbrev Fixed (p : List Nat) (c : Cell) := Fin (numPairs p c) → Option Bool

/-- Truth value of a fixed `z` variable (`0` if unset or false). -/
def fixedVal {p : List Nat} {c : Cell} (f : Fixed p c) (k : Fin (numPairs p c)) : ℚ :=
  match f k with
  | some true => 1
  | _ => 0

/-- Row right-hand side after substituting fixed support values. -/
def fixedRhsC (p : List Nat) (c : Cell) (f : Fixed p c) (i : RowC p c) : ℚ :=
  rhsC p c i - ∑ k : Fin (numPairs p c),
    if (f k).isSome then coefC p c i (Sum.inr k) * fixedVal f k else 0

/-- A direct dual certificate (capacity-free relaxation): nonpositive dual
weights, dual feasibility on all `x`-columns, and lower bound `> -1`. -/
def DirectOK (p : List Nat) (c : Cell) : Prop :=
  ∃ y : Row0 p c → ℚ,
    (∀ i, y i ≤ 0) ∧
    (∀ x : XVar p c, ∑ i : Row0 p c, y i * coef0 p c i x ≤ objX p c x) ∧
    (-1 : ℚ) < constQ p c + ∑ i : Row0 p c, y i * rhs0 p c i

/-- A leaf certificate on the capacity model with fixed supports: dual
feasibility on all remaining columns and lower bound `> -1`. -/
def LeafValid (p : List Nat) (c : Cell) (f : Fixed p c)
    (y : RowC p c → ℚ) : Prop :=
  (∀ i, y i ≤ 0) ∧
  (∀ x : XVar p c,
      ∑ i : RowC p c, y i * coefC p c i (Sum.inl x) ≤ objX p c x) ∧
  (∀ k : Fin (numPairs p c), f k = none →
      ∑ i : RowC p c, y i * coefC p c i (Sum.inr k) ≤ 0) ∧
  (-1 : ℚ) < constQ p c + ∑ i : RowC p c, y i * fixedRhsC p c f i

/-- Binary support-branch trees with leaf dual certificates. -/
inductive CertTree (p : List Nat) (c : Cell) where
  | leaf (y : RowC p c → ℚ) : CertTree p c
  | branch (k : Fin (numPairs p c)) (t0 t1 : CertTree p c) : CertTree p c

/-- Semantic validity of a branch tree relative to a partial fixed support. -/
def TreeValid (p : List Nat) (c : Cell) (f : Fixed p c) : CertTree p c → Prop
  | CertTree.leaf y => LeafValid p c f y
  | CertTree.branch k t0 t1 =>
      f k = none ∧
      TreeValid p c (Function.update f k (some false)) t0 ∧
      TreeValid p c (Function.update f k (some true)) t1

/-- A support-branch-tree certificate for `(p,c)`. -/
def SupportTreeOK (p : List Nat) (c : Cell) : Prop :=
  ∃ t : CertTree p c, TreeValid p c (fun _ => none) t

/-- Either a direct dual certificate or a support-branch tree settles `(p,c)`. -/
def CaseCertified (p : List Nat) (c : Cell) : Prop :=
  DirectOK p c ∨ SupportTreeOK p c

/-- The certificate-coverage hypothesis for all profiles and cells of
`n ∈ {3,4,5}`. -/
def Q7SmallCoverage : Prop :=
  ∀ n : Nat, (n = 3 ∨ n = 4 ∨ n = 5) →
    ∀ p ∈ profilesOf n, ∀ c ∈ cells, CaseCertified p c


end

end Q7Small
end GeneralProfilesD7
