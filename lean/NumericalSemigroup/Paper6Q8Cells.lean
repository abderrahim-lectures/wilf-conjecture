import Mathlib
import NumericalSemigroup.GeneralProfileBands

/-!
# Cells and exact cell arithmetic for the depth-eight `q8lp` relaxation

This module defines the 36 cells of `[0,1)` cut out by the Farey
breakpoints `{a/b : 1 <= b <= 7}` for Paper 6, Lemma `lem:q8lp`.
It provides:
* the `Cell` record with exact natural-number endpoints `ln/ld`,
  `un/ud`, a midpoint `mn/md` and the rounding correction `en/ed`;
* the kernel-checked list `cells36` (18 points and 18 open intervals);
* the Boolean arithmetic predicate `cellSound` and its verified
  extraction lemmas (`floor` and `ceil` constancy on each cell);
* a coverage theorem: every `α ∈ [0,1)` lies in one of the `36` cells.

All finite checks are on `Nat` arithmetic only, so they are reduced by
the kernel via `decide` (no `native_decide`).  Rational statements are
derived from the `Nat` data by explicit cast/side-condition lemmas.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q8LP

noncomputable section

/-! ## Rational cell record -/

/-- One cell of the `α = ρ / m` partition.  `isOpen` distinguishes an
open interval from a closed point.  `ln/ld` and `un/ud` are the left and
right endpoints, `mn/md` is an interior midpoint (equal to the endpoint
on a point cell), and `en/ed` is the exact rounding correction `ε`. -/
structure Cell where
  isOpen : Bool
  ln : Nat
  ld : Nat
  un : Nat
  ud : Nat
  mn : Nat
  md : Nat
  en : Nat
  ed : Nat
  deriving Repr, DecidableEq

/-- The left endpoint `λ = ln / ld` of a cell. -/
def Cell.lam (c : Cell) : ℚ := (c.ln : ℚ) / (c.ld : ℚ)

/-- The right endpoint `μ = un / ud` of a cell. -/
def Cell.upper (c : Cell) : ℚ := (c.un : ℚ) / (c.ud : ℚ)

/-- The midpoint used for the type level bounds (`λ` on point cells). -/
def Cell.mu (c : Cell) : ℚ := (c.mn : ℚ) / (c.md : ℚ)

/-- The open-cell rounding correction `ε = en / ed`. -/
def Cell.extra (c : Cell) : ℚ := (c.en : ℚ) / (c.ed : ℚ)

/-! ## Exact natural-number arithmetic checks -/

/-- Test whether the truncated natural quotient `x / d` is the exact
floor of `x / d` as a rational, by verifying its defining inequalities. -/
def floorNatOK (x d : Nat) : Bool :=
  let q := x / d
  decide (q * d ≤ x) && decide (x < (q + 1) * d)

/-- Check the floor invariance facts for one multiplier `k`:
the floors of `k*λ` and `k*mid` agree, and `k*upper` is at most that
floor plus one.  This is the exact finite arithmetic content needed for
the floor/ceil constancy lemmas on the cell. -/
def floorAgreeFor (c : Cell) (k : Nat) : Bool :=
  let fl := (k * c.ln) / c.ld
  floorNatOK (k * c.ln) c.ld &&
    floorNatOK (k * c.mn) c.md &&
    ((k * c.mn) / c.md == fl) &&
    (k * c.un ≤ (fl + 1) * c.ud)

/-- Boolean arithmetic soundness predicate for a cell: positive
denominators, correct strict endpoint/midpoint inequalities, correct
rounding correction, and the floor agreement checks for `k = 1,...,7`. -/
def cellSound (c : Cell) : Bool :=
  (0 < c.ld) && (0 < c.ud) && (0 < c.md) && (0 < c.ed) &&
  (c.en * c.ed ≤ c.en * c.ed) &&
  (List.range 7).all (fun i => floorAgreeFor c (i + 1)) &&
  (if c.isOpen then
     decide (c.ln * c.ud < c.un * c.ld) &&
     decide (c.ln * c.md < c.mn * c.ld) &&
     decide (c.mn * c.ud < c.un * c.md) &&
     (c.en == 1) && (c.ed == c.ld)
   else
     (c.un == c.ln) && (c.ud == c.ld) &&
     (c.mn == c.ln) && (c.md == c.ld) &&
     (c.en == 0) && (c.ed == 1))

/-! ## The breakpoint list and the 36 cells -/

/-- The 19 Farey breakpoints of order 7 in `[0,1]`, as reduced pairs
`(numerator, positive denominator)`. -/
def breakpointsN : List (Nat × Nat) :=
  [(0,1),(1,7),(1,6),(1,5),(1,4),(2,7),(1,3),(2,5),(3,7),(1,2),
   (4,7),(3,5),(2,3),(5,7),(3,4),(4,5),(5,6),(6,7),(1,1)]

/-- The rational value of a reduced pair. -/
def pairRat (p : Nat × Nat) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)

/-- Strict comparison of two nonnegative rational pairs by cross
multiplication (all denominators in `breakpointsN` are positive). -/
def pairLt (a b : Nat × Nat) : Bool := a.1 * b.2 < b.1 * a.2

/-- Boolean local sortedness of a list of pairs. -/
def sortedPairs : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => pairLt a b && sortedPairs (b :: rest)

/-- Point cell at a breakpoint pair. -/
def mkPointN (a : Nat × Nat) : Cell :=
  { isOpen := false, ln := a.1, ld := a.2, un := a.1, ud := a.2,
    mn := a.1, md := a.2, en := 0, ed := 1 }

/-- Open interval cell between two breakpoint pairs.  The midpoint uses
the unreduced fraction `(a1*b2 + b1*a2)/(2*a2*b2)`; positivity of the
denominator and the rational value are all that later proofs use. -/
def mkOpenN (a b : Nat × Nat) : Cell :=
  { isOpen := true, ln := a.1, ld := a.2, un := b.1, ud := b.2,
    mn := a.1 * b.2 + b.1 * a.2, md := 2 * a.2 * b.2,
    en := 1, ed := a.2 }

/-- Build the point and open cells consecutively from a sorted
breakpoint list. -/
def cellsFromN : List (Nat × Nat) → List Cell
  | [] => []
  | [_] => []
  | a :: b :: rest => mkPointN a :: mkOpenN a b :: cellsFromN (b :: rest)

/-- The 36 cells of `[0,1)` cut out by the order-7 breakpoints, in the
same order as the Python certificate packages (`point a`, then
`open (a,b)`, for consecutive breakpoints). -/
def cells36 : List Cell := cellsFromN breakpointsN

/-- Cell lookup by index (with a harmless default outside `0..35`). -/
def defaultCell : Cell :=
  { isOpen := false, ln := 0, ld := 1, un := 0, ud := 1,
    mn := 0, md := 1, en := 0, ed := 1 }

/-- The cell at index `i` in `cells36`. -/
def cellAt (i : Nat) : Cell := cells36.getD i defaultCell

/-! ## Kernel checks of the concrete finite data -/

/-- Kernel check: the breakpoint list has strictly increasing adjacent
rational values (checked via cross products in `Nat`). -/
theorem breakpoints_sorted : sortedPairs breakpointsN = true := by
  decide

/-- Kernel check: the first breakpoint is `0` and the last is `1`. -/
theorem breakpoints_head_last :
    breakpointsN.head? = some (0,1) ∧ breakpointsN.getLast? = some (1,1) := by
  decide

/-- Kernel check: every one of the 36 cells satisfies `cellSound`. -/
theorem cells36_sound_all : cells36.all cellSound = true := by
  decide

/-- Kernel check: there are exactly 36 cells. -/
theorem cells36_length : cells36.length = 36 := by
  decide

/-- Membership form of the kernel cell check. -/
theorem cellSound_of_mem_cells36 {c : Cell} (hc : c ∈ cells36) :
    cellSound c = true :=
  (List.all_eq_true.mp cells36_sound_all) c hc

/-- The positive-denominator facts extracted for any cell in `cells36`. -/
theorem cells36_pos {c : Cell} (hc : c ∈ cells36) :
    0 < c.ld ∧ 0 < c.ud ∧ 0 < c.md ∧ 0 < c.ed := by
  have hs := cellSound_of_mem_cells36 hc
  unfold cellSound at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-! ## Rational extraction from `Nat` division -/

/-- The truncated `Nat` quotient `a / b` is the exact rational floor of
`a / b` (for `b > 0`). -/
lemma nat_div_eq_floor (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℤ) = Int.floor ((a : ℚ) / (b : ℚ)) := by
  -- Prove the symmetric equality `floor (a/b) = a/b` via its characterization.
  symm
  rw [Int.floor_eq_iff]
  constructor
  · -- Lower bound: `(a/b) * b <= a`.
    have h := Nat.div_mul_le_self a b
    have hQ : ((a / b : Nat) : ℚ) * (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast h
    rw [Int.cast_natCast]
    rw [le_div_iff₀ (by exact_mod_cast hb)]
    exact hQ
  · -- Upper bound: `a < (a/b + 1) * b`.
    have hmod := Nat.mod_lt a hb
    have h1 : a = (a / b) * b + a % b := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt : a < (a / b + 1) * b := by
      calc a = (a / b) * b + a % b := h1
        _ < (a / b) * b + b := Nat.add_lt_add_left hmod _
        _ = (a / b + 1) * b := by ring
    have hQ : (a : ℚ) < (((a / b : Nat) : ℚ) + 1) * (b : ℚ) := by
      exact_mod_cast hlt
    rw [Int.cast_natCast]
    rw [div_lt_iff₀ (by exact_mod_cast hb)]
    exact hQ

/-- The `Nat` ceiling quotient `(a + b - 1) / b` is the exact rational
ceiling of `a / b` (for `b > 0`). -/
lemma nat_ceil_div_eq_ceil (a b : Nat) (hb : 0 < b) :
    (((a + b - 1) / b : Nat) : ℤ) = Int.ceil ((a : ℚ) / (b : ℚ)) := by
  symm
  rw [Int.ceil_eq_iff]
  set q : Nat := (a + b - 1) / b with hqdef
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hlow : q * b ≤ a + b - 1 := Nat.div_mul_le_self _ _
  have hhigh : a + b - 1 < (q + 1) * b := by
    have h1 : a + b - 1 = q * b + (a + b - 1) % b := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    calc a + b - 1 = q * b + (a + b - 1) % b := h1
      _ < q * b + b := Nat.add_lt_add_left hmod _
      _ = (q + 1) * b := by ring
  constructor
  · -- Lower inequality `q - 1 < a / b`.
    rcases q with _ | q'
    · -- `q = 0`: the lower bound is `-1 < a/b`, which follows from nonnegativity.
      have hnonneg : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := by positivity
      simp only [Nat.cast_zero, Int.cast_zero]
      linarith
    · -- `q = q' + 1`: from `(q'+1)*b <= a + b - 1`.
      have hnat : q' * b < a := by
        have h := hlow
        have h2 : (q' + 1) * b = q' * b + b := by ring
        rw [h2] at h
        omega
      have hQ : ((q' : ℕ) : ℚ) * (b : ℚ) < (a : ℚ) := by exact_mod_cast hnat
      have hcast : ((((q' + 1 : Nat) : ℤ)) : ℚ) - 1 = (q' : ℚ) := by
        push_cast; norm_num
      push_cast at hcast ⊢
      rw [hcast]
      rw [lt_div_iff₀ (by exact_mod_cast hb)]
      simpa [mul_comm] using hQ
  · -- Upper inequality `a / b <= q`.
    have hnat : a ≤ q * b := by
      have h := hhigh
      have h2 : (q + 1) * b = q * b + b := by ring
      omega
    have hQ : (a : ℚ) ≤ (q : ℚ) * (b : ℚ) := by exact_mod_cast hnat
    rw [Int.cast_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    exact hQ

/-! ## The `CellContains` predicate -/

/-- The exact containment predicate for `α = ρ/m` in a cell. -/
def CellContains (c : Cell) (α : ℚ) : Prop :=
  if c.isOpen then c.lam < α ∧ α < c.upper else α = c.lam

/-- Helper: extraction of the `List.range 7` floor-agreement check for a
specific multiplier `k ∈ {1,...,7}`. -/
lemma cells36_floorAgreeFor {c : Cell} (hc : c ∈ cells36) {k : Nat}
    (hk1 : 1 <= k) (hk7 : k <= 7) :
    floorAgreeFor c k = true := by
  -- Unfold the soundness predicate and find the range-check conjunct.
  have hs := cellSound_of_mem_cells36 hc
  unfold cellSound at hs
  have hall : (List.range 7).all (fun i => floorAgreeFor c (i + 1)) = true := by
    simp only [Bool.and_eq_true] at hs
    tauto
  have hmem : k - 1 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp hall) (k - 1) hmem
  simpa [show k - 1 + 1 = k by omega] using h

/-- For an open cell in `cells36`: the strict interval inequalities,
midpoint inequalities, and the rounding correction `ε = 1 / ld`. -/
theorem cells36_open_spec {c : Cell} (hc : c ∈ cells36)
    (hopen : c.isOpen = true) :
    c.lam < c.upper ∧ c.lam < c.mu ∧ c.mu < c.upper ∧
      c.en = 1 ∧ c.ed = c.ld ∧ c.extra = 1 / (c.ld : ℚ) := by
  have hs := cellSound_of_mem_cells36 hc
  unfold cellSound at hs
  have hpos := cells36_pos hc
  have hbranch : (decide (c.ln * c.ud < c.un * c.ld) &&
      decide (c.ln * c.md < c.mn * c.ld) &&
      decide (c.mn * c.ud < c.un * c.md) &&
      (c.en == 1) && (c.ed == c.ld)) = true := by
    simp only [hopen, Bool.and_eq_true, List.all_eq_true] at hs
    tauto
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
  have hcross1 : c.ln * c.ud < c.un * c.ld := by tauto
  have hcross2 : c.ln * c.md < c.mn * c.ld := by tauto
  have hcross3 : c.mn * c.ud < c.un * c.md := by tauto
  have hen1 : c.en = 1 := by tauto
  have hed : c.ed = c.ld := by tauto
  -- Convert each cross-product inequality to a rational inequality.
  have hldpos : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast hpos.1
  have hudpos : (0 : ℚ) < (c.ud : ℚ) := by exact_mod_cast hpos.2.1
  have hmdpos : (0 : ℚ) < (c.md : ℚ) := by exact_mod_cast hpos.2.2.1
  have hlam_upper : c.lam < c.upper := by
    unfold Cell.lam Cell.upper
    rw [div_lt_div_iff₀ hldpos hudpos]
    exact_mod_cast hcross1
  have hlam_mu : c.lam < c.mu := by
    unfold Cell.lam Cell.mu
    rw [div_lt_div_iff₀ hldpos hmdpos]
    exact_mod_cast hcross2
  have hmu_upper : c.mu < c.upper := by
    unfold Cell.mu Cell.upper
    rw [div_lt_div_iff₀ hmdpos hudpos]
    exact_mod_cast hcross3
  have hex : c.extra = 1 / (c.ld : ℚ) := by
    unfold Cell.extra
    rw [hen1, hed]
    norm_num
  exact ⟨hlam_upper, hlam_mu, hmu_upper, hen1, hed, hex⟩

/-- For a closed point cell in `cells36`: all endpoints and the midpoint
coincide, and the rounding correction is zero. -/
theorem cells36_point_spec {c : Cell} (hc : c ∈ cells36)
    (hclosed : c.isOpen = false) :
    c.un = c.ln ∧ c.ud = c.ld ∧ c.mn = c.ln ∧ c.md = c.ld ∧
      c.en = 0 ∧ c.ed = 1 ∧ c.lam = c.upper ∧ c.lam = c.mu ∧ c.extra = 0 := by
  have hs := cellSound_of_mem_cells36 hc
  unfold cellSound at hs
  have hbranch : ((c.un == c.ln) && (c.ud == c.ld) &&
      (c.mn == c.ln) && (c.md == c.ld) &&
      (c.en == 0) && (c.ed == 1)) = true := by
    simp only [hclosed, Bool.and_eq_true, List.all_eq_true] at hs
    tauto
  simp only [Bool.and_eq_true, beq_iff_eq] at hbranch
  have hun : c.un = c.ln := by tauto
  have hud : c.ud = c.ld := by tauto
  have hmn : c.mn = c.ln := by tauto
  have hmd : c.md = c.ld := by tauto
  have hen0 : c.en = 0 := by tauto
  have hed1 : c.ed = 1 := by tauto
  have hlamu : c.lam = c.upper := by
    unfold Cell.lam Cell.upper; rw [hun, hud]
  have hlamm : c.lam = c.mu := by
    unfold Cell.lam Cell.mu; rw [hmn, hmd]
  have hex : c.extra = 0 := by
    unfold Cell.extra; rw [hen0, hed1]; norm_num
  exact ⟨hun, hud, hmn, hmd, hen0, hed1, hlamu, hlamm, hex⟩

/-- The floor of `k * lam` and of `k * mu` are equal to the natural
quotient `(k * ln) / ld` on every cell of `cells36`, for `1 <= k <= 7`. -/
theorem cells36_floor_lam_mu {c : Cell} (hc : c ∈ cells36) {k : Nat}
    (hk1 : 1 <= k) (hk7 : k <= 7) :
    Int.floor ((k : ℚ) * c.lam) = ((k * c.ln / c.ld : Nat) : ℤ) ∧
      Int.floor ((k : ℚ) * c.mu) = ((k * c.ln / c.ld : Nat) : ℤ) := by
  have hpos := cells36_pos hc
  have hFA := cells36_floorAgreeFor hc hk1 hk7
  unfold floorAgreeFor at hFA
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFA
  have hOKl : floorNatOK (k * c.ln) c.ld = true := by tauto
  have hOKm : floorNatOK (k * c.mn) c.md = true := by tauto
  have heq : (k * c.mn) / c.md = (k * c.ln) / c.ld := by tauto
  constructor
  · -- Rewrite `k * (ln/ld)` as `(k*ln)/ld`.
    rw [show (k : ℚ) * c.lam = ((k * c.ln : Nat) : ℚ) / (c.ld : ℚ) by
      unfold Cell.lam; push_cast; ring]
    exact (nat_div_eq_floor (k * c.ln) c.ld hpos.1).symm
  · rw [show (k : ℚ) * c.mu = ((k * c.mn : Nat) : ℚ) / (c.md : ℚ) by
      unfold Cell.mu; push_cast; ring]
    rw [← nat_div_eq_floor (k * c.mn) c.md hpos.2.2.1]
    rw [heq]

/-- On every cell of `cells36`, `k * upper` is at most the common floor
of `k * lam` plus one. -/
theorem cells36_upper_le {c : Cell} (hc : c ∈ cells36) {k : Nat}
    (hk1 : 1 <= k) (hk7 : k <= 7) :
    (k : ℚ) * c.upper ≤ (((k * c.ln / c.ld : Nat) : ℚ) + 1) := by
  have hpos := cells36_pos hc
  have hFA := cells36_floorAgreeFor hc hk1 hk7
  unfold floorAgreeFor at hFA
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFA
  have hub : k * c.un ≤ ((k * c.ln / c.ld) + 1) * c.ud := by tauto
  have hudpos : (0 : ℚ) < (c.ud : ℚ) := by exact_mod_cast hpos.2.1
  have hQ : (k : ℚ) * (c.un : ℚ) ≤
      (((k * c.ln / c.ld : Nat) : ℚ) + 1) * (c.ud : ℚ) := by
    exact_mod_cast hub
  unfold Cell.upper
  rw [← mul_div_assoc, div_le_iff₀ hudpos]
  nlinarith [hQ]

/-- The exact `Nat` ceiling computation used for the type level lower
bound equals `ceil(k * mu)` on every cell. -/
theorem cells36_ceil_mu_eq {c : Cell} (hc : c ∈ cells36) {k : Nat}
    (hk : 1 <= k) :
    (((k * c.mn + c.md - 1) / c.md : Nat) : ℤ) =
      Int.ceil ((k : ℚ) * c.mu) := by
  have hpos := cells36_pos hc
  rw [show (k : ℚ) * c.mu = ((k * c.mn : Nat) : ℚ) / (c.md : ℚ) by
    unfold Cell.mu; push_cast; ring]
  exact nat_ceil_div_eq_ceil (k * c.mn) c.md hpos.2.2.1

/-- On a cell of `cells36` containing `α`, the floor and ceiling of
`k * α` agree with those of `k * mu` for every `1 <= k <= 7`. -/
theorem cells36_floor_ceil_alpha {c : Cell} (hc : c ∈ cells36) {α : ℚ}
    (hcont : CellContains c α) {k : Nat} (hk1 : 1 <= k) (hk7 : k <= 7) :
    Int.floor ((k : ℚ) * α) = Int.floor ((k : ℚ) * c.mu) ∧
      Int.ceil ((k : ℚ) * α) = Int.ceil ((k : ℚ) * c.mu) := by
  have hpos := cells36_pos hc
  have hfmu := cells36_floor_lam_mu hc hk1 hk7
  have hup := cells36_upper_le hc hk1 hk7
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  -- Name the common natural floor `q = (k * ln) / ld`.
  set q : Nat := k * c.ln / c.ld with hqdef
  have hfloorMu : Int.floor ((k : ℚ) * c.mu) = (q : ℤ) := by
    rw [hqdef]; exact hfmu.2
  have hfloorLam : Int.floor ((k : ℚ) * c.lam) = (q : ℤ) := by
    rw [hqdef]; exact hfmu.1
  have hup' : (k : ℚ) * c.upper ≤ (q : ℚ) + 1 := by
    rw [hqdef]; exact hup
  cases hio : c.isOpen with
  | false =>
      -- Point cell: `α = lam = mu`, so both equalities are immediate.
      have hpt := cells36_point_spec hc hio
      have hα : α = c.lam := by simpa [CellContains, hio] using hcont
      rw [hα, ← hpt.2.2.2.2.2.2.2.1]
      exact ⟨rfl, rfl⟩
  | true =>
      -- Open cell: we sandwich `k * α` strictly between the common floor
      -- `q` and `q + 1`.
      have hopen := cells36_open_spec hc hio
      have hcont' : c.lam < α ∧ α < c.upper := by
        simpa [CellContains, hio] using hcont
      -- `q <= k * lam < k * α`.
      have hq_le_klam : (q : ℚ) ≤ (k : ℚ) * c.lam := by
        have h := Int.floor_le ((k : ℚ) * c.lam)
        rw [hfloorLam] at h
        exact_mod_cast h
      have hq_le : (q : ℚ) ≤ (k : ℚ) * α := by
        have h2 : (k : ℚ) * c.lam < (k : ℚ) * α :=
          mul_lt_mul_of_pos_left hcont'.1 hkpos
        linarith
      have hq_lt : (q : ℚ) < (k : ℚ) * α := by
        have h2 : (k : ℚ) * c.lam < (k : ℚ) * α :=
          mul_lt_mul_of_pos_left hcont'.1 hkpos
        linarith
      -- `k * α < k * upper <= q + 1`.
      have hlt_q1 : (k : ℚ) * α < (q : ℚ) + 1 := by
        have h1 : (k : ℚ) * α < (k : ℚ) * c.upper :=
          mul_lt_mul_of_pos_left hcont'.2 hkpos
        linarith
      -- Floor of `k * α` is `q`.
      have hfloorAlpha : Int.floor ((k : ℚ) * α) = (q : ℤ) := by
        apply Int.floor_eq_iff.mpr
        constructor
        · exact_mod_cast hq_le
        · have hcast : (((q : Nat) : ℤ) : ℚ) = (q : ℚ) := by push_cast; ring
          rw [hcast]; exact hlt_q1
      -- Ceiling of `k * α` is `q + 1`.
      have hceilQ : Int.ceil ((k : ℚ) * α) = (q : ℤ) + 1 := by
        apply Int.ceil_eq_iff.mpr
        constructor
        · have hcast : ((((q : Nat) : ℤ) + 1 : ℤ) : ℚ) - 1 = (q : ℚ) := by push_cast; ring
          rw [hcast]; exact hq_lt
        · have hcast : ((((q : Nat) : ℤ) + 1 : ℤ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
          rw [hcast]; exact le_of_lt hlt_q1
      -- Ceiling of `k * mu` is also `q + 1`.
      have hceilMu : Int.ceil ((k : ℚ) * c.mu) = (q : ℤ) + 1 := by
        have hmu_gt : (q : ℚ) < (k : ℚ) * c.mu := by
          have h2 : (k : ℚ) * c.lam < (k : ℚ) * c.mu :=
            mul_lt_mul_of_pos_left hopen.2.1 hkpos
          linarith
        have hmu_lt : (k : ℚ) * c.mu < (q : ℚ) + 1 := by
          have hlt := Int.lt_floor_add_one ((k : ℚ) * c.mu)
          rw [hfloorMu] at hlt
          have hcast : (((q : Nat) : ℤ) : ℚ) = (q : ℚ) := by push_cast; ring
          rw [hcast] at hlt
          exact hlt
        apply Int.ceil_eq_iff.mpr
        constructor
        · have hcast : ((((q : Nat) : ℤ) + 1 : ℤ) : ℚ) - 1 = (q : ℚ) := by push_cast; ring
          rw [hcast]; exact hmu_gt
        · have hcast : ((((q : Nat) : ℤ) + 1 : ℤ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
          rw [hcast]; exact le_of_lt hmu_lt
      exact ⟨hfloorAlpha.trans hfloorMu.symm, hceilQ.trans hceilMu.symm⟩

/-! ## Generic coverage of `[0,1)` by a sorted breakpoint list -/

/-- Rational strict comparison from the Boolean cross-product test. -/
lemma pairLt_iff {a b : Nat × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    pairLt a b = true ↔ pairRat a < pairRat b := by
  unfold pairLt pairRat
  have haQ : (0 : ℚ) < (a.2 : ℚ) := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < (b.2 : ℚ) := by exact_mod_cast hb
  rw [decide_eq_true_eq, div_lt_div_iff₀ haQ hbQ]
  constructor <;> intro h <;> exact_mod_cast h

/-- The rational value of a pair is nonnegative if its denominator is positive. -/
lemma pairRat_nonneg {p : Nat × Nat} (hp : 0 < p.2) : 0 ≤ pairRat p := by
  unfold pairRat
  positivity

/-- Generic coverage lemma: for a nonempty strictly increasing list of
positive-denominator pairs ending at `(1,1)`, every `α` at least the first
pair's rational value and below `1` lies in one of the point/open cells
generated by `cellsFromN`. -/
lemma exists_cell_from_list : ∀ (a : Nat × Nat) (rest : List (Nat × Nat)),
    sortedPairs (a :: rest) = true →
    (∀ p ∈ a :: rest, 0 < p.2) →
    (a :: rest).getLast? = some (1,1) →
    ∀ α : ℚ, pairRat a ≤ α → α < 1 →
    ∃ c ∈ cellsFromN (a :: rest), CellContains c α := by
  intro a rest
  induction rest generalizing a with
  | nil =>
      -- A one-element list ending at `(1,1)` cannot contain `α < 1`.
      intro _ _ hlast α hle hlt
      have ha : a = (1,1) := by simpa using hlast
      subst ha
      simp [pairRat] at hle hlt
      linarith
  | cons b rest' ih =>
      intro hsort hpos hlast α hle hlt
      -- Extract the adjacent comparison `a < b` from sortedness.
      have hpair : pairLt a b = true := by
        unfold sortedPairs at hsort
        simp only [Bool.and_eq_true] at hsort
        exact hsort.1
      have hsort' : sortedPairs (b :: rest') = true := by
        unfold sortedPairs at hsort
        simp only [Bool.and_eq_true] at hsort
        exact hsort.2
      have hapos : 0 < a.2 := hpos a (by simp)
      have hbpos : 0 < b.2 := hpos b (by simp)
      have hlt_ab : pairRat a < pairRat b := (pairLt_iff hapos hbpos).mp hpair
      have hpos' : ∀ p ∈ b :: rest', 0 < p.2 := by
        intro p hp
        exact hpos p (by simp [hp])
      have hlast' : (b :: rest').getLast? = some (1,1) := by
        simpa using hlast
      by_cases hαb : α < pairRat b
      · -- `α` lies in the current point or open interval.
        by_cases hαa : α = pairRat a
        · -- Point cell at `a`.
          refine ⟨mkPointN a, ?_, ?_⟩
          · simp [cellsFromN]
          · change α = pairRat a
            exact hαa
        · -- Open cell `(a,b)`.
          have hgt : pairRat a < α := lt_of_le_of_ne hle (Ne.symm hαa)
          refine ⟨mkOpenN a b, ?_, ?_⟩
          · simp [cellsFromN]
          · change pairRat a < α ∧ α < pairRat b
            exact ⟨hgt, hαb⟩
      · -- Otherwise recurse into the tail starting at `b`.
        have hbα : pairRat b ≤ α := le_of_not_gt hαb
        obtain ⟨c, hc, hcont⟩ := ih b hsort' hpos' hlast' α hbα hlt
        refine ⟨c, ?_, hcont⟩
        simp only [cellsFromN]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)

/-- **Cell coverage.**  Every `α ∈ [0,1)` belongs to one of the 36
cells `cells36`. -/
theorem exists_cell_cells36 {α : ℚ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ c ∈ cells36, CellContains c α := by
  have hsort : sortedPairs breakpointsN = true := breakpoints_sorted
  have hpos : ∀ p ∈ breakpointsN, 0 < p.2 := by
    intro p hp
    -- `breakpointsN` is an explicit list; the kernel check is `decide`.
    have hall : breakpointsN.all (fun q => decide (0 < q.2)) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)
  have hlast : breakpointsN.getLast? = some (1,1) := breakpoints_head_last.2
  have hle : pairRat (0,1) ≤ α := by
    have : pairRat (0,1) = 0 := by unfold pairRat; norm_num
    linarith
  -- Unfold the first cons cell of `breakpointsN`.
  have hres := exists_cell_from_list (0,1) breakpointsN.tail
    (by simpa [breakpointsN] using hsort)
    (by
      intro p hp
      apply hpos p
      simp [breakpointsN] at hp ⊢
      exact hp)
    (by simpa [breakpointsN] using hlast)
    α hle h1
  simpa [cells36, cellsFromN, breakpointsN] using hres

/-- The exact natural ceiling multiplier `ceil(k * mu)` computed from
the cell midpoint fields. -/
def ceilMult (c : Cell) (k : Nat) : Nat :=
  (k * c.mn + c.md - 1) / c.md

/-- The exact natural floor multiplier `floor(k * mu)` computed from
the cell midpoint fields. -/
def floorMult (c : Cell) (k : Nat) : Nat :=
  (k * c.mn) / c.md

/-- Every midpoint of a cell in `cells36` is strictly below `1`, which
makes the type level bounds natural-number safe. -/
theorem cells36_mid_lt_one {c : Cell} (hc : c ∈ cells36) :
    c.mu < 1 := by
  -- Finite kernel check on the natural fields.
  have hall : cells36.all (fun z : Cell => decide (z.mn < z.md)) = true := by
    decide
  have hlt : c.mn < c.md := of_decide_eq_true ((List.all_eq_true.mp hall) c hc)
  have hpos := cells36_pos hc
  unfold Cell.mu
  rw [div_lt_one (by exact_mod_cast hpos.2.2.1)]
  exact_mod_cast hlt

/-- The midpoint of a cell in `cells36` is nonnegative. -/
theorem cells36_mid_nonneg {c : Cell} (hc : c ∈ cells36) :
    0 ≤ c.mu := by
  have hpos := cells36_pos hc
  unfold Cell.mu
  positivity

end

end Q8LP
