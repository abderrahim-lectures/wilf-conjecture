import Mathlib


/-!
# Paper 32 audit: finite Kunz-box definitions and exact evaluators

This file defines the finite audit objects used for Paper 32
(`papers/wilf-etame-matching.tex`, Section 3, Propositions
`prop:audit-boxes`, `prop:audit-boundary`, `prop:audit-equality`).

A Kunz vector `k = (k_1, ..., k_{m-1})` is represented as a `List ℕ`.
The definitions below are exact Boolean-computable mirrors of the checkers
`research/etame-matching/m1_audit/audit_kunz.cpp` and
`research/cross-domain-connections/m1-divsets-graph/semigroup_tame_kunz.cpp`:
Kunz validity, special/general depth boxes, tight Apéry edges, their target set
`X ∩ D`, vertex set, loopy matching number `vm`, embedding dimension
`e = m - |X ∩ D|` and margin `e * vm - 2 * |X ∩ D|`.

No `native_decide`, no axioms, exact integer arithmetic.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup.Paper32Audit

/-! ## Small list helpers -/

/-- All lists of length `n` with entries in `{0, ..., q-1}`. -/
def allVecsRange (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
      (List.range q).flatMap
        (fun a => (allVecsRange q n).map (fun t => a :: t))

/-- All Kunz coordinate lists of length `n` with entries in `{1, ..., q}`. -/
def allKunzVecs (q : Nat) (n : Nat) : List (List Nat) :=
  (allVecsRange q n).map (fun t => t.map (fun a => a + 1))

/-- Pointwise update of a `List ℕ` at index `i`. -/
def listUpd : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listUpd xs i v

def pow2 (i : Nat) : Nat := 2 ^ i

def bitAt (mask i : Nat) : Nat := (mask / pow2 i) % 2

def firstSetBit (nV mask : Nat) : Nat :=
  ((List.range nV).find? (fun i => bitAt mask i == 1)).getD 0

/-- Exact vertex-subset DP for the maximum number of vertices covered by a
loopy matching on `nV` vertices (`loop a` marks a loop at `a`, `adj a b`
marks a true edge). -/
def vmDP (nV : Nat) (loop : Nat → Bool) (adj : Nat → Nat → Bool) : Nat :=
  let size := pow2 nV
  let init : List Nat := List.replicate size 0
  let arr := (List.range size).foldl
    (fun arr mask =>
      if mask == 0 then arr
      else
        let i := firstSetBit nV mask
        let rest := mask - pow2 i
        let base := arr.getD rest 0
        let b0 := if loop i then base + 1 else base
        let b1 := (List.range nV).foldl
          (fun best j =>
            if bitAt rest j == 1 && adj i j then
              max best (2 + arr.getD (rest - pow2 j) 0)
            else best)
          b0
        listUpd arr mask b1)
    init
  arr.getD (size - 1) 0

/-- Weighted true-edge matching DP: maximum number of covered non-loopy
endpoints (the reduction used by the original program, with baseline loops). -/
def weightedDP (nV : Nat) (loop : Nat → Bool) (adj : Nat → Nat → Bool) : Nat :=
  let size := pow2 nV
  let init : List Nat := List.replicate size 0
  let arr := (List.range size).foldl
    (fun arr mask =>
      if mask == 0 then arr
      else
        let i := firstSetBit nV mask
        let rest := mask - pow2 i
        let best0 := arr.getD rest 0
        let wi := if loop i then 0 else 1
        let best := (List.range nV).foldl
          (fun best j =>
            if bitAt rest j == 1 && adj i j then
              let wj := if loop j then 0 else 1
              max best (wi + wj + arr.getD (rest - pow2 j) 0)
            else best)
          best0
        listUpd arr mask best)
    init
  arr.getD (size - 1) 0

/-! ## Kunz vectors, validity, tight edges and the audit margin -/

def coord (k : List Nat) (i : Nat) : Nat := k.getD (i - 1) 0

/-- The index range `{1, ..., m-1}`. -/
def kunzRange (m : Nat) : List Nat :=
  (List.range (m - 1)).map (fun x => x + 1)

def kunzMax (k : List Nat) : Nat :=
  k.foldl (fun a x => max a x) 0

def kunzBounds (m q : Nat) (k : List Nat) : Bool :=
  k.length == m - 1 &&
  (kunzRange m).all
    (fun i => decide (1 ≤ coord k i) && decide (coord k i ≤ q))

/-- Kunz inequality for the pair `(i,j)` in the `ε` form used in the paper. -/
def kunzIneq (m : Nat) (k : List Nat) (i j : Nat) : Bool :=
  let s := i + j
  let r := s % m
  if r == 0 then true
  else
    let eps := if m ≤ s then 1 else 0
    decide (coord k r ≤ coord k i + coord k j + eps)

def kunzValid (m q : Nat) (k : List Nat) : Bool :=
  kunzBounds m q k &&
  (kunzRange m).all
    (fun i => (kunzRange m).all
      (fun j => (!decide (i ≤ j)) || kunzIneq m k i j))

def kunzSpecial (m q : Nat) (k : List Nat) : Bool :=
  kunzValid m q k && (coord k (m - 1) == q)

def kunzGeneral (m q : Nat) (k : List Nat) : Bool :=
  kunzValid m q k && (kunzMax k == q)

/-- Apéry value `w_i = i + m k_i` (with `w_0 = 0`). -/
def aperyW (m : Nat) (k : List Nat) (i : Nat) : Nat :=
  if i == 0 then 0 else i + m * coord k i

/-- Direct value-closure validity, as in the independent audit program. -/
def kunzValidOrig (m q : Nat) (k : List Nat) : Bool :=
  kunzBounds m q k &&
  (kunzRange m).all
    (fun i => (kunzRange m).all
      (fun j =>
        let r := (i + j) % m
        decide (aperyW m k r ≤ aperyW m k i + aperyW m k j)))

def kunzSpecialOrig (m q : Nat) (k : List Nat) : Bool :=
  kunzValidOrig m q k && (coord k (m - 1) == q)

def kunzGeneralOrig (m q : Nat) (k : List Nat) : Bool :=
  kunzValidOrig m q k && (kunzMax k == q)

/-- Tight edge `{i,j}` with target `r = i+j mod m ≠ 0`, in Kunz form. -/
def kunzEdge (m : Nat) (k : List Nat) (i j : Nat) : Bool :=
  let s := i + j
  let r := s % m
  if r == 0 then false
  else
    let eps := if m ≤ s then 1 else 0
    decide (coord k r = coord k i + coord k j + eps)

/-- Tight edge detected by the direct Apéry-value equality `w_i + w_j = w_r`. -/
def kunzEdgeOrig (m : Nat) (k : List Nat) (i j : Nat) : Bool :=
  let r := (i + j) % m
  if r == 0 then false
  else decide (aperyW m k i + aperyW m k j = aperyW m k r)

/-- Endpoints of edges of the Kunz graph for a given edge predicate. -/
def edgeVertices (m : Nat) (edge : Nat → Nat → Bool) : List Nat :=
  (kunzRange m).filter
    (fun i => (kunzRange m).any (fun j => edge i j || edge j i))

/-- The set `X ∩ D` as a list of target residues. -/
def edgeTargets (m : Nat) (edge : Nat → Nat → Bool) : List Nat :=
  (kunzRange m).filter
    (fun r =>
      (kunzRange m).any
        (fun i => (kunzRange m).any
          (fun j => decide (i ≤ j) && edge i j && decide ((i + j) % m = r))))

def edgeD (m : Nat) (edge : Nat → Nat → Bool) : Nat :=
  (edgeTargets m edge).length

def edgeE (m : Nat) (edge : Nat → Nat → Bool) : Nat :=
  m - edgeD m edge

def edgeVM (m : Nat) (edge : Nat → Nat → Bool) : Nat :=
  let V := edgeVertices m edge
  let nV := V.length
  vmDP nV
    (fun a => edge (V.getD a 0) (V.getD a 0))
    (fun a b => edge (V.getD a 0) (V.getD b 0))

def edgeVMOrig (m : Nat) (edge : Nat → Nat → Bool) : Nat :=
  let V := edgeVertices m edge
  let nV := V.length
  let loop : Nat → Bool := fun a => edge (V.getD a 0) (V.getD a 0)
  let adj : Nat → Nat → Bool := fun a b => edge (V.getD a 0) (V.getD b 0)
  let loopCount :=
    (List.range nV).foldl (fun c a => if loop a then c + 1 else c) 0
  loopCount + weightedDP nV loop adj

def edgeMargin (m : Nat) (edge : Nat → Nat → Bool) : Int :=
  (edgeE m edge : Int) * (edgeVM m edge : Int) - 2 * (edgeD m edge : Int)

def kunzD (m : Nat) (k : List Nat) : Nat :=
  edgeD m (fun i j => kunzEdge m k i j)

def kunzE (m : Nat) (k : List Nat) : Nat :=
  edgeE m (fun i j => kunzEdge m k i j)

def kunzVM (m : Nat) (k : List Nat) : Nat :=
  edgeVM m (fun i j => kunzEdge m k i j)

def kunzVMOrig (m : Nat) (k : List Nat) : Nat :=
  edgeVMOrig m (fun i j => kunzEdgeOrig m k i j)

def kunzMargin (m : Nat) (k : List Nat) : Int :=
  edgeMargin m (fun i j => kunzEdge m k i j)

def kunzMarginOrig (m : Nat) (k : List Nat) : Int :=
  edgeMargin m (fun i j => kunzEdgeOrig m k i j)

/-! ## Cells and summaries -/

/-- A cell is `(special mode, depth q, multiplicity m)`. -/
structure CellSpec where
  special : Bool
  q : Nat
  m : Nat
deriving DecidableEq, Repr

/-- All valid Kunz vectors enumerated in one audit cell. -/
def cellAllVecs (special : Bool) (q m : Nat) : List (List Nat) :=
  (allKunzVecs q (m - 1)).filter
    (fun k => if special then kunzSpecial m q k else kunzGeneral m q k)

def cellAllVecsOrig (special : Bool) (q m : Nat) : List (List Nat) :=
  (allKunzVecs q (m - 1)).filter
    (fun k => if special then kunzSpecialOrig m q k else kunzGeneralOrig m q k)

/-- The exact summary of one cell. -/
structure AuditCellSummary where
  total : Nat
  bad : Nat
  eq : Nat
  minMarg : Int
  d0 : Nat
  dpos : Nat
  nontrivial : Nat
deriving DecidableEq, Repr

/-- A certificate row for one enumerated cell. -/
structure AuditCellRow where
  special : Bool
  q : Nat
  m : Nat
  total : Nat
  bad : Nat
  eq : Nat
  minMarg : Int
  d0 : Nat
  dpos : Nat
  nontrivial : Nat
deriving DecidableEq, Repr

def AuditCellRow.spec (r : AuditCellRow) : CellSpec :=
  ⟨r.special, r.q, r.m⟩

def AuditCellRow.summary (r : AuditCellRow) : AuditCellSummary :=
  ⟨r.total, r.bad, r.eq, r.minMarg, r.d0, r.dpos, r.nontrivial⟩

/-- A certificate row for one audit box. -/
structure AuditBoxRow where
  special : Bool
  q : Nat
  mlo : Nat
  mhi : Nat
  total : Nat
  eq : Nat
  bad : Nat
  minMarg : Int
deriving DecidableEq, Repr

def listMinInt : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl (fun a b => min a b) x

def cellSummary (special : Bool) (q m : Nat) : AuditCellSummary :=
  let v := cellAllVecs special q m
  let margins := v.map (fun k => kunzMargin m k)
  ⟨v.length,
   (v.filter (fun k => decide (kunzMargin m k < 0))).length,
   (v.filter (fun k => decide (kunzMargin m k = 0))).length,
   listMinInt margins,
   (v.filter (fun k => kunzD m k == 0)).length,
   (v.filter (fun k => decide (0 < kunzD m k))).length,
   (v.filter (fun k => decide (kunzMargin m k = 0) && decide (0 < kunzD m k))).length⟩

/-- Original-program-style summary (direct value closure and weighted matching
reduction). -/
def cellSummaryOrig (special : Bool) (q m : Nat) : AuditCellSummary :=
  let v := cellAllVecsOrig special q m
  let margins := v.map (fun k => kunzMarginOrig m k)
  ⟨v.length,
   (v.filter (fun k => decide (kunzMarginOrig m k < 0))).length,
   (v.filter (fun k => decide (kunzMarginOrig m k = 0))).length,
   listMinInt margins,
   (v.filter (fun k => kunzD m k == 0)).length,
   (v.filter (fun k => decide (0 < kunzD m k))).length,
   (v.filter (fun k => decide (kunzMarginOrig m k = 0) && decide (0 < kunzD m k))).length⟩

/-! ## The ten Kunz boxes -/

def boxRange (special : Bool) (q mlo mhi : Nat) : List CellSpec :=
  (List.range (mhi - mlo + 1)).map (fun d => ⟨special, q, mlo + d⟩)

/-- The 109 cells of the ten audit boxes, in the order of `audit_cells.tsv`. -/
def tenBoxCells : List CellSpec :=
  boxRange true 2 3 15 ++
  boxRange true 3 3 15 ++
  boxRange true 4 3 15 ++
  boxRange true 5 3 12 ++
  boxRange true 6 3 12 ++
  boxRange false 2 3 15 ++
  boxRange false 3 3 12 ++
  boxRange false 4 3 12 ++
  boxRange false 5 3 11 ++
  boxRange false 6 3 10

/-- The three boundary cells of Proposition `prop:audit-boundary`. -/
def boundaryCells : List CellSpec :=
  [⟨true, 2, 16⟩, ⟨false, 2, 16⟩, ⟨false, 6, 11⟩]

def AuditBoxRow.cellSpecs (r : AuditBoxRow) : List CellSpec :=
  boxRange r.special r.q r.mlo r.mhi

/-! ## Equality type table -/

/-- One of the twelve non-trivial zero-margin types. -/
structure EqTypeRow where
  e : Nat
  D : Nat
  vm : Nat
  count : Nat
  exSpecial : Bool
  exQ : Nat
  exM : Nat
  exK : List Nat
deriving DecidableEq, Repr

def eqTypeMargin (t : EqTypeRow) : Int :=
  (t.e : Int) * (t.vm : Int) - 2 * (t.D : Int)

/-- The number of zero-margin vectors with `D > 0` and given `(e,D,vm)` in a
cell. -/
def cellTypeCount (special : Bool) (q m e D vm : Nat) : Nat :=
  ((cellAllVecs special q m).filter
    (fun k => decide (kunzMargin m k = 0) && decide (0 < kunzD m k) &&
      decide (kunzE m k = e) && decide (kunzD m k = D) &&
      decide (kunzVM m k = vm))).length

def tenTypeCount (e D vm : Nat) : Nat :=
  (tenBoxCells.map (fun c => cellTypeCount c.special c.q c.m e D vm)).sum

def boundaryTypeCount (e D vm : Nat) : Nat :=
  (boundaryCells.map (fun c => cellTypeCount c.special c.q c.m e D vm)).sum

end NumericalSemigroup.Paper32Audit


/-! Generated compact exact certificate data for Paper 32 audit.
Generated by `.ultramath/smy2ufe3t/m6/gen_cert.py` from the SHA-pinned
saved data under `research/etame-matching/m1_audit/` and
`research/cross-domain-connections/m1-divsets-graph/run_output.txt`.
Do not edit by hand. -/

namespace NumericalSemigroup.Paper32Audit

/-- 109 exact cell summaries of the ten Kunz boxes. -/
def certCells : List AuditCellRow := [
  ⟨true, 2, 3, 2, 0, 2, 0, 1, 1, 1⟩,
  ⟨true, 2, 4, 4, 0, 2, 0, 2, 2, 0⟩,
  ⟨true, 2, 5, 8, 0, 2, 0, 2, 6, 0⟩,
  ⟨true, 2, 6, 16, 0, 5, 0, 5, 11, 0⟩,
  ⟨true, 2, 7, 32, 0, 4, 0, 4, 28, 0⟩,
  ⟨true, 2, 8, 64, 0, 11, 0, 11, 53, 0⟩,
  ⟨true, 2, 9, 128, 0, 10, 0, 10, 118, 0⟩,
  ⟨true, 2, 10, 256, 0, 21, 0, 21, 235, 0⟩,
  ⟨true, 2, 11, 512, 0, 22, 0, 22, 490, 0⟩,
  ⟨true, 2, 12, 1024, 0, 51, 0, 51, 973, 0⟩,
  ⟨true, 2, 13, 2048, 0, 40, 0, 40, 2008, 0⟩,
  ⟨true, 2, 14, 4096, 0, 106, 0, 106, 3990, 0⟩,
  ⟨true, 2, 15, 8192, 0, 103, 0, 103, 8089, 0⟩,
  ⟨true, 3, 3, 2, 0, 2, 0, 2, 0, 0⟩,
  ⟨true, 3, 4, 7, 0, 6, 0, 5, 2, 1⟩,
  ⟨true, 3, 5, 14, 0, 8, 0, 8, 6, 0⟩,
  ⟨true, 3, 6, 50, 0, 23, 0, 22, 28, 1⟩,
  ⟨true, 3, 7, 96, 0, 38, 0, 38, 58, 0⟩,
  ⟨true, 3, 8, 343, 0, 87, 0, 84, 259, 3⟩,
  ⟨true, 3, 9, 667, 0, 167, 0, 167, 500, 0⟩,
  ⟨true, 3, 10, 2249, 0, 371, 0, 367, 1882, 4⟩,
  ⟨true, 3, 11, 4513, 0, 650, 0, 650, 3863, 0⟩,
  ⟨true, 3, 12, 15349, 0, 1560, 0, 1551, 13798, 9⟩,
  ⟨true, 3, 13, 28897, 0, 2857, 0, 2857, 26040, 0⟩,
  ⟨true, 3, 14, 100425, 0, 5946, 0, 5939, 94486, 7⟩,
  ⟨true, 3, 15, 197268, 0, 12038, 0, 12038, 185230, 0⟩,
  ⟨true, 4, 3, 3, 0, 3, 0, 2, 1, 1⟩,
  ⟨true, 4, 4, 11, 0, 8, 0, 8, 3, 0⟩,
  ⟨true, 4, 5, 31, 0, 15, 0, 14, 17, 1⟩,
  ⟨true, 4, 6, 122, 0, 58, 0, 57, 65, 1⟩,
  ⟨true, 4, 7, 319, 0, 96, 0, 96, 223, 0⟩,
  ⟨true, 4, 8, 1210, 0, 384, 0, 375, 835, 9⟩,
  ⟨true, 4, 9, 3446, 0, 702, 0, 702, 2744, 0⟩,
  ⟨true, 4, 10, 11859, 0, 2424, 0, 2420, 9439, 4⟩,
  ⟨true, 4, 11, 33477, 0, 4591, 0, 4591, 28886, 0⟩,
  ⟨true, 4, 12, 122602, 0, 16613, 0, 16576, 106026, 37⟩,
  ⟨true, 4, 13, 326120, 0, 29930, 0, 29930, 296190, 0⟩,
  ⟨true, 4, 14, 1146191, 0, 105704, 0, 105651, 1040540, 53⟩,
  ⟨true, 4, 15, 3327962, 0, 204792, 0, 204792, 3123170, 0⟩,
  ⟨true, 5, 3, 3, 0, 3, 0, 3, 0, 0⟩,
  ⟨true, 5, 4, 16, 0, 12, 0, 12, 4, 0⟩,
  ⟨true, 5, 5, 42, 0, 31, 0, 31, 11, 0⟩,
  ⟨true, 5, 6, 241, 0, 131, 0, 130, 111, 1⟩,
  ⟨true, 5, 7, 629, 0, 319, 0, 319, 310, 0⟩,
  ⟨true, 5, 8, 3251, 0, 1262, 0, 1256, 1995, 6⟩,
  ⟨true, 5, 9, 9359, 0, 3479, 0, 3478, 5881, 1⟩,
  ⟨true, 5, 10, 45180, 0, 12103, 0, 12096, 33084, 7⟩,
  ⟨true, 5, 11, 123943, 0, 33542, 0, 33542, 90401, 0⟩,
  ⟨true, 5, 12, 636627, 0, 124992, 0, 124904, 511723, 88⟩,
  ⟨true, 6, 3, 4, 0, 4, 0, 3, 1, 1⟩,
  ⟨true, 6, 4, 22, 0, 18, 0, 17, 5, 1⟩,
  ⟨true, 6, 5, 77, 0, 42, 0, 42, 35, 0⟩,
  ⟨true, 6, 6, 440, 0, 251, 0, 250, 190, 1⟩,
  ⟨true, 6, 7, 1487, 0, 630, 0, 629, 858, 1⟩,
  ⟨true, 6, 8, 7956, 0, 3324, 0, 3314, 4642, 10⟩,
  ⟨true, 6, 9, 29549, 0, 9396, 0, 9395, 20154, 1⟩,
  ⟨true, 6, 10, 143912, 0, 45554, 0, 45527, 98385, 27⟩,
  ⟨true, 6, 11, 522840, 0, 123943, 0, 123943, 398897, 0⟩,
  ⟨true, 6, 12, 2699190, 0, 640830, 0, 640644, 2058546, 186⟩,
  ⟨false, 2, 3, 3, 0, 3, 0, 2, 1, 1⟩,
  ⟨false, 2, 4, 7, 0, 4, 0, 4, 3, 0⟩,
  ⟨false, 2, 5, 15, 0, 6, 0, 6, 9, 0⟩,
  ⟨false, 2, 6, 31, 0, 11, 0, 11, 20, 0⟩,
  ⟨false, 2, 7, 63, 0, 15, 0, 15, 48, 0⟩,
  ⟨false, 2, 8, 127, 0, 26, 0, 26, 101, 0⟩,
  ⟨false, 2, 9, 255, 0, 36, 0, 36, 219, 0⟩,
  ⟨false, 2, 10, 511, 0, 57, 0, 57, 454, 0⟩,
  ⟨false, 2, 11, 1023, 0, 79, 0, 79, 944, 0⟩,
  ⟨false, 2, 12, 2047, 0, 130, 0, 130, 1917, 0⟩,
  ⟨false, 2, 13, 4095, 0, 170, 0, 170, 3925, 0⟩,
  ⟨false, 2, 14, 8191, 0, 276, 0, 276, 7915, 0⟩,
  ⟨false, 2, 15, 16383, 0, 379, 0, 379, 16004, 0⟩,
  ⟨false, 3, 3, 4, 0, 4, 0, 3, 1, 1⟩,
  ⟨false, 3, 4, 15, 0, 11, 0, 10, 5, 1⟩,
  ⟨false, 3, 5, 44, 0, 19, 0, 19, 25, 0⟩,
  ⟨false, 3, 6, 138, 0, 58, 0, 56, 82, 2⟩,
  ⟨false, 3, 7, 372, 0, 100, 0, 100, 272, 0⟩,
  ⟨false, 3, 8, 1087, 0, 255, 0, 250, 837, 5⟩,
  ⟨false, 3, 9, 2841, 0, 483, 0, 483, 2358, 0⟩,
  ⟨false, 3, 10, 7931, 0, 1109, 0, 1101, 6830, 8⟩,
  ⟨false, 3, 11, 20375, 0, 2039, 0, 2039, 18336, 0⟩,
  ⟨false, 3, 12, 56099, 0, 4814, 0, 4796, 51303, 18⟩,
  ⟨false, 4, 3, 5, 0, 5, 0, 4, 1, 1⟩,
  ⟨false, 4, 4, 25, 0, 17, 0, 17, 8, 0⟩,
  ⟨false, 4, 5, 87, 0, 46, 0, 45, 42, 1⟩,
  ⟨false, 4, 6, 370, 0, 165, 0, 164, 206, 1⟩,
  ⟨false, 4, 7, 1160, 0, 391, 0, 391, 769, 0⟩,
  ⟨false, 4, 8, 4463, 0, 1282, 0, 1264, 3199, 18⟩,
  ⟨false, 4, 9, 13955, 0, 3151, 0, 3151, 10804, 0⟩,
  ⟨false, 4, 10, 49614, 0, 9110, 0, 9094, 40520, 16⟩,
  ⟨false, 4, 11, 150052, 0, 22249, 0, 22249, 127803, 0⟩,
  ⟨false, 4, 12, 536091, 0, 65202, 0, 65086, 471005, 116⟩,
  ⟨false, 5, 3, 6, 0, 6, 0, 5, 1, 1⟩,
  ⟨false, 5, 4, 37, 0, 28, 0, 27, 10, 1⟩,
  ⟨false, 5, 5, 148, 0, 88, 0, 87, 61, 1⟩,
  ⟨false, 5, 6, 785, 0, 400, 0, 397, 388, 3⟩,
  ⟨false, 5, 7, 2838, 0, 1166, 0, 1166, 1672, 0⟩,
  ⟨false, 5, 8, 13263, 0, 4705, 0, 4678, 8585, 27⟩,
  ⟨false, 5, 9, 48865, 0, 14216, 0, 14214, 34651, 2⟩,
  ⟨false, 5, 10, 207832, 0, 51176, 0, 51135, 156697, 41⟩,
  ⟨false, 5, 11, 734359, 0, 151480, 0, 151480, 582879, 0⟩,
  ⟨false, 6, 3, 7, 0, 7, 0, 6, 1, 1⟩,
  ⟨false, 6, 4, 51, 0, 40, 0, 39, 12, 1⟩,
  ⟨false, 6, 5, 236, 0, 149, 0, 148, 88, 1⟩,
  ⟨false, 6, 6, 1471, 0, 819, 0, 815, 656, 4⟩,
  ⟨false, 6, 7, 6087, 0, 2840, 0, 2839, 3248, 1⟩,
  ⟨false, 6, 8, 33536, 0, 13589, 0, 13544, 19992, 45⟩,
  ⟨false, 6, 9, 141795, 0, 49108, 0, 49104, 92691, 4⟩,
  ⟨false, 6, 10, 702458, 0, 210016, 0, 209933, 492525, 83⟩,
]

/-- 10 exact box summaries. -/
def certBoxes : List AuditBoxRow := [
  ⟨true, 2, 3, 15, 16382, 379, 0, 0⟩,
  ⟨true, 3, 3, 15, 349880, 23753, 0, 0⟩,
  ⟨true, 4, 3, 15, 4973353, 365320, 0, 0⟩,
  ⟨true, 5, 3, 12, 819291, 175874, 0, 0⟩,
  ⟨true, 6, 3, 12, 3405477, 823992, 0, 0⟩,
  ⟨false, 2, 3, 15, 32751, 1192, 0, 0⟩,
  ⟨false, 3, 3, 12, 88906, 8892, 0, 0⟩,
  ⟨false, 4, 3, 12, 755822, 101618, 0, 0⟩,
  ⟨false, 5, 3, 11, 1008133, 223265, 0, 0⟩,
  ⟨false, 6, 3, 10, 885641, 276568, 0, 0⟩,
]

/-- 3 boundary cell summaries. -/
def certBoundary : List AuditCellRow := [
  ⟨true, 2, 16, 16384, 0, 200, 0, 200, 16184, 0⟩,
  ⟨false, 2, 16, 32767, 0, 579, 0, 579, 32188, 0⟩,
  ⟨false, 6, 11, 2860441, 0, 735000, 0, 735000, 2125441, 0⟩,
]

/-- 12 nonzero zero-margin types with counts and first examples. -/
def eqTypeTable : List EqTypeRow := [
  ⟨2, 1, 1, 8, true, 2, 3, [1, 2]⟩,
  ⟨2, 2, 2, 5, true, 3, 4, [1, 2, 3]⟩,
  ⟨2, 3, 3, 4, true, 4, 5, [1, 2, 3, 4]⟩,
  ⟨2, 4, 4, 2, true, 5, 6, [1, 2, 3, 4, 5]⟩,
  ⟨2, 5, 5, 2, true, 6, 7, [1, 2, 3, 4, 5, 6]⟩,
  ⟨3, 3, 2, 12, true, 3, 6, [1, 2, 3, 2, 3]⟩,
  ⟨3, 6, 4, 8, true, 5, 9, [1, 2, 3, 4, 5, 3, 4, 5]⟩,
  ⟨4, 4, 2, 123, true, 3, 8, [1, 2, 3, 1, 2, 2, 3]⟩,
  ⟨4, 8, 4, 11, true, 5, 12, [1, 2, 3, 4, 5, 1, 2, 3, 3, 4, 5]⟩,
  ⟨5, 5, 2, 190, true, 3, 10, [1, 2, 3, 2, 3, 1, 2, 2, 3]⟩,
  ⟨6, 6, 2, 443, true, 3, 12, [1, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3]⟩,
  ⟨7, 7, 2, 60, true, 3, 14, [1, 2, 3, 2, 3, 2, 3, 1, 2, 1, 2, 2, 3]⟩,
]

end NumericalSemigroup.Paper32Audit



/-!
# Paper 32 audit: compact exact certificates and the three audit propositions

This module states the compact certificate checks for
`prop:audit-boxes`, `prop:audit-boundary`, `prop:audit-equality` and proves
them from explicit bridge hypotheses `AuditBoxesBridge`,
`BoundaryBridge`, `AuditEqualityBridge` connecting the Lean evaluators to the
saved data of `research/etame-matching/m1_audit/`.

The certificate checks themselves are decided in the Lean kernel.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup.Paper32Audit

/-! ## List/filter helpers -/

theorem filter_length_pos_of_mem_true {α : Type*} (p : α → Bool) (l : List α)
    {x : α} (hx : x ∈ l) (hp : p x = true) : 0 < (l.filter p).length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [List.filter, hp]
      · have hpos := ih hx
        cases hpa : p a
        · simpa [List.filter, hpa] using hpos
        · simp [List.filter, hpa]

theorem filter_length_zero_forall {α : Type*} (p : α → Bool) (l : List α)
    (h : (l.filter p).length = 0) : ∀ x ∈ l, p x = false := by
  intro x hx
  cases hp : p x
  · rfl
  · exfalso
    have hpos := filter_length_pos_of_mem_true p l hx hp
    omega

theorem filter_length_pos_exists {α : Type*} (p : α → Bool) (l : List α)
    (h : 0 < (l.filter p).length) : ∃ x ∈ l, p x = true := by
  revert h
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
      intro h
      cases hpa : p a
      · simp [List.filter, hpa] at h
        obtain ⟨x, hx, hpx⟩ := h
        exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
      · exact ⟨a, by simp, hpa⟩

/-! ## Summary consequences -/

theorem cellSummary_bad_zero_forall {special : Bool} {q m : Nat}
    (h : (cellSummary special q m).bad = 0) :
    ∀ k ∈ cellAllVecs special q m, 0 ≤ kunzMargin m k := by
  intro k hk
  have hlen : ((cellAllVecs special q m).filter
      (fun k => decide (kunzMargin m k < 0))).length = 0 := by
    simpa [cellSummary] using h
  have hfalse := filter_length_zero_forall _ _ hlen k hk
  have hnot : ¬ kunzMargin m k < 0 := by
    intro hlt
    have : decide (kunzMargin m k < 0) = true := decide_eq_true hlt
    rw [this] at hfalse
    exact Bool.noConfusion hfalse
  omega

theorem cellSummary_eq_pos_exists {special : Bool} {q m : Nat}
    (h : 0 < (cellSummary special q m).eq) :
    ∃ k ∈ cellAllVecs special q m, kunzMargin m k = 0 := by
  have hlen : 0 < ((cellAllVecs special q m).filter
      (fun k => decide (kunzMargin m k = 0))).length := by
    simpa [cellSummary] using h
  obtain ⟨k, hk, hp⟩ := filter_length_pos_exists
    (fun k => decide (kunzMargin m k = 0)) (cellAllVecs special q m) hlen
  have hdec : decide (kunzMargin m k = 0) = true := hp
  exact ⟨k, hk, of_decide_eq_true hdec⟩

/-- `D(k) = 0` forces the graph to be empty; every edge has a nonzero target. -/
theorem kunzEdge_symm (m : Nat) (k : List Nat) (i j : Nat) :
    kunzEdge m k i j = kunzEdge m k j i := by
  unfold kunzEdge
  rw [Nat.add_comm i j]
  have hcoord : coord k i + coord k j = coord k j + coord k i := Nat.add_comm _ _
  rw [hcoord]

theorem edgeTargets_nil_of_edge_aux (m : Nat) (edge : Nat → Nat → Bool)
    (hsym : ∀ i j, edge i j = edge j i)
    (hzero : ∀ i j, (i + j) % m = 0 → edge i j = false)
    (h : edgeTargets m edge = [])
    {i j : Nat} (hi : i ∈ kunzRange m) (hj : j ∈ kunzRange m)
    (he : edge i j = true) : False := by
  -- order the pair
  have hsym' : edge j i = true := by rw [← hsym]; exact he
  have hcases : (i ≤ j ∧ edge i j = true) ∨ (j ≤ i ∧ edge j i = true) := by
    rcases le_total i j with hle | hle
    · exact Or.inl ⟨hle, he⟩
    · exact Or.inr ⟨hle, hsym'⟩
  have hrange : i ∈ kunzRange m ∧ j ∈ kunzRange m := ⟨hi, hj⟩
  have hri : i ∈ kunzRange m := hi
  have hrj : j ∈ kunzRange m := hj
  -- show r = (i+j)%m is in kunzRange and passes the target filter
  have hi1 : 1 ≤ i ∧ i ≤ m - 1 := by
    unfold kunzRange at hi
    rw [List.mem_map] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    rw [List.mem_range] at hx
    omega
  have hj1 : 1 ≤ j ∧ j ≤ m - 1 := by
    unfold kunzRange at hj
    rw [List.mem_map] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    rw [List.mem_range] at hx
    omega
  have hrmodlt : (i + j) % m < m := Nat.mod_lt _ (by omega)
  have hr0 : (i + j) % m ≠ 0 := by
    intro h0
    have hfalse := hzero i j h0
    rw [he] at hfalse
    exact Bool.noConfusion hfalse
  have hrpos : 1 ≤ (i + j) % m := by omega
  have hrmem : (i + j) % m ∈ kunzRange m := by
    unfold kunzRange
    rw [List.mem_map]
    refine ⟨(i + j) % m - 1, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · omega
  have htarget : (List.filter (fun r => (kunzRange m).any (fun i =>
      (kunzRange m).any (fun j => decide (i ≤ j) && edge i j &&
        decide ((i + j) % m = r)))) (kunzRange m)).length ≠ 0 := by
    -- directly use filter membership / length positive
    apply Nat.ne_of_gt
    apply filter_length_pos_of_mem_true
    · exact hrmem
    · rw [List.any_eq_true]
      rcases hcases with ⟨hle, hE⟩ | ⟨hle, hE⟩
      · refine ⟨i, ?_, ?_⟩
        · exact hi
        · rw [List.any_eq_true]
          refine ⟨j, hj, ?_⟩
          simp [hle, hE, Nat.mod_eq_of_lt hrmodlt]
      · refine ⟨j, ?_, ?_⟩
        · exact hj
        · rw [List.any_eq_true]
          refine ⟨i, hi, ?_⟩
          simp [hle, hE, Nat.mod_eq_of_lt hrmodlt, Nat.add_comm]
  change (edgeTargets m edge).length ≠ 0 at htarget
  rw [h] at htarget
  exact htarget rfl

/-! ## Certificate predicates -/

def rowGood (r : AuditCellRow) : Bool :=
  (r.bad == 0) && (r.minMarg == 0) && decide (0 < r.eq) &&
  (r.eq == r.d0 + r.nontrivial) && (r.total == r.d0 + r.dpos) &&
  decide (r.nontrivial ≤ r.eq)

def boxSpecs : List (Bool × Nat × Nat × Nat) :=
  [(true, 2, 3, 15), (true, 3, 3, 15), (true, 4, 3, 15),
   (true, 5, 3, 12), (true, 6, 3, 12),
   (false, 2, 3, 15), (false, 3, 3, 12), (false, 4, 3, 12),
   (false, 5, 3, 11), (false, 6, 3, 10)]

def boxGood (cells : List AuditCellRow) (b : AuditBoxRow) : Bool :=
  let sel := cells.filter (fun r =>
    r.special == b.special && r.q == b.q &&
    decide (b.mlo ≤ r.m) && decide (r.m ≤ b.mhi))
  (sel.map (fun r => r.total)).sum == b.total &&
  (sel.map (fun r => r.eq)).sum == b.eq &&
  b.bad == 0 && b.minMarg == 0

def auditBoxesCertCheck (cells : List AuditCellRow) (boxes : List AuditBoxRow) : Bool :=
  (cells.length == 109) &&
  (cells.map AuditCellRow.spec == tenBoxCells) &&
  cells.all rowGood &&
  (cells.map (fun r => r.total)).sum == 12335636 &&
  (cells.map (fun r => r.eq)).sum == 2000853 &&
  (cells.map (fun r => r.d0)).sum == 1999985 &&
  (cells.map (fun r => r.nontrivial)).sum == 868 &&
  (boxes.length == 10) &&
  (boxes.map (fun b => (b.special, b.q, b.mlo, b.mhi)) == boxSpecs) &&
  boxes.all (boxGood cells)

def boundaryCertCheck (cells : List AuditCellRow) : Bool :=
  (cells.length == 3) &&
  (cells.map AuditCellRow.spec == boundaryCells) &&
  cells.all rowGood &&
  (cells.map (fun r => r.total)).sum == 2909592 &&
  (cells.map (fun r => r.bad)).sum == 0

def eqTypeRowGood (t : EqTypeRow) : Bool :=
  decide (0 < t.D) && decide (0 < t.count) && (eqTypeMargin t == 0) &&
  kunzSpecial t.exM t.exQ t.exK &&
  (kunzE t.exM t.exK == t.e) &&
  (kunzD t.exM t.exK == t.D) &&
  (kunzVM t.exM t.exK == t.vm) &&
  (kunzMargin t.exM t.exK == 0) &&
  decide (t.exM ≥ 3) && decide (t.exM ≤ 15) &&
  decide (t.exQ ≥ 2) && decide (t.exQ ≤ 6)

def eqTypeTableCheck (types : List EqTypeRow) : Bool :=
  (types.length == 12) &&
  types.all eqTypeRowGood &&
  (types.map (fun t => t.count)).sum == 868

/-! ## Kernel certificate checks -/

theorem auditBoxesCertCheck_true :
    auditBoxesCertCheck certCells certBoxes = true := by
  decide

theorem boundaryCertCheck_true :
    boundaryCertCheck certBoundary = true := by
  decide

theorem eqTypeTableCheck_true :
    eqTypeTableCheck eqTypeTable = true := by
  decide

theorem certCells_spec : certCells.map AuditCellRow.spec = tenBoxCells := by decide

theorem certCells_all_rowGood : certCells.all rowGood = true := by decide

theorem certCells_total_sum :
    (certCells.map (fun r => r.total)).sum = 12335636 := by decide

theorem certCells_eq_sum :
    (certCells.map (fun r => r.eq)).sum = 2000853 := by decide

theorem certCells_d0_sum :
    (certCells.map (fun r => r.d0)).sum = 1999985 := by decide

theorem certCells_nontrivial_sum :
    (certCells.map (fun r => r.nontrivial)).sum = 868 := by decide

theorem certBoxes_length : certBoxes.length = 10 := by decide

theorem certBoxes_specs :
    certBoxes.map (fun b => (b.special, b.q, b.mlo, b.mhi)) = boxSpecs := by decide

theorem certBoxes_all_good : certBoxes.all (boxGood certCells) = true := by decide

theorem certBoundary_spec :
    certBoundary.map AuditCellRow.spec = boundaryCells := by decide

theorem certBoundary_all_rowGood : certBoundary.all rowGood = true := by decide

theorem certBoundary_total_sum :
    (certBoundary.map (fun r => r.total)).sum = 2909592 := by decide

theorem certBoundary_bad_sum :
    (certBoundary.map (fun r => r.bad)).sum = 0 := by decide

theorem eqTypeTable_length : eqTypeTable.length = 12 := by decide

theorem eqTypeTable_all_good : eqTypeTable.all eqTypeRowGood = true := by decide

theorem eqTypeTable_count_sum :
    (eqTypeTable.map (fun t => t.count)).sum = 868 := by decide

/-- The twelve listed equality types have pairwise distinct `(e,D,vm)` data. -/
theorem eqTypeTable_types_nodup :
    (eqTypeTable.map (fun t => (t.e, t.D, t.vm))).Nodup := by decide

theorem tenBoxCells_first_mem : (⟨true, 2, 3⟩ : CellSpec) ∈ tenBoxCells := by decide

/-! ## Bridge predicates and statements -/

def CellSummaryMatches (r : AuditCellRow) : Prop :=
  cellSummary r.special r.q r.m = r.summary

def CellSummaryOrigMatches (r : AuditCellRow) : Prop :=
  cellSummaryOrig r.special r.q r.m = r.summary

def BoxSummaryMatches (b : AuditBoxRow) : Prop :=
  let specs := b.cellSpecs
  (specs.map (fun c => (cellSummary c.special c.q c.m).total)).sum = b.total ∧
  (specs.map (fun c => (cellSummary c.special c.q c.m).eq)).sum = b.eq

def AuditBoxesBridge (cells : List AuditCellRow) (boxes : List AuditBoxRow) : Prop :=
  (cells.map AuditCellRow.spec = tenBoxCells) ∧
  (boxes.length = 10) ∧
  (∀ r ∈ cells, CellSummaryMatches r ∧ CellSummaryOrigMatches r) ∧
  (∀ b ∈ boxes, BoxSummaryMatches b)

def BoundaryBridge (cells : List AuditCellRow) : Prop :=
  (cells.map AuditCellRow.spec = boundaryCells) ∧
  (∀ r ∈ cells, CellSummaryMatches r)

def AuditEqualityBridge (cells : List AuditCellRow) (types : List EqTypeRow) : Prop :=
  (∀ t ∈ types, tenTypeCount t.e t.D t.vm = t.count) ∧
  (∀ c ∈ tenBoxCells, ∀ k ∈ cellAllVecs c.special c.q c.m,
    kunzMargin c.m k = 0 → 0 < kunzD c.m k →
      ∃ t ∈ types, t.e = kunzE c.m k ∧ t.D = kunzD c.m k ∧
        t.vm = kunzVM c.m k)

/-! ## Extracting cell properties from the certificate -/

theorem rowGood_bad_eq_zero {r : AuditCellRow} (h : rowGood r = true) : r.bad = 0 := by
  unfold rowGood at h
  simp at h
  exact h.1.1.1.1.1

theorem rowGood_minMarg_eq_zero {r : AuditCellRow} (h : rowGood r = true) :
    r.minMarg = 0 := by
  unfold rowGood at h
  simp at h
  exact h.1.1.1.1.2

theorem rowGood_eq_pos {r : AuditCellRow} (h : rowGood r = true) : 0 < r.eq := by
  unfold rowGood at h
  simp at h
  exact h.1.1.1.2

theorem map_spec_mem_iff {cells : List AuditCellRow} {c : CellSpec}
    (hspec : cells.map AuditCellRow.spec = tenBoxCells) (hc : c ∈ tenBoxCells) :
    ∃ r ∈ cells, r.special = c.special ∧ r.q = c.q ∧ r.m = c.m := by
  rw [← hspec] at hc
  rw [List.mem_map] at hc
  obtain ⟨r, hr, hreq⟩ := hc
  exact ⟨r, hr, by simpa [AuditCellRow.spec] using congrArg CellSpec.special hreq,
    by simpa [AuditCellRow.spec] using congrArg CellSpec.q hreq,
    by simpa [AuditCellRow.spec] using congrArg CellSpec.m hreq⟩

theorem tenBox_summary_bad_zero
    (hspec : certCells.map AuditCellRow.spec = tenBoxCells)
    (hmatch : ∀ r ∈ certCells, CellSummaryMatches r)
    (hgood : certCells.all rowGood = true) :
    ∀ c ∈ tenBoxCells, (cellSummary c.special c.q c.m).bad = 0 := by
  intro c hc
  obtain ⟨r, hr, hs, hq, hm⟩ := map_spec_mem_iff hspec hc
  have hcell := hmatch r hr
  unfold CellSummaryMatches at hcell
  have hbad := rowGood_bad_eq_zero ((List.all_eq_true.mp hgood) r hr)
  rw [← hs, ← hq, ← hm]
  rw [hcell]
  exact hbad

theorem tenBox_summary_eq_pos
    (hspec : certCells.map AuditCellRow.spec = tenBoxCells)
    (hmatch : ∀ r ∈ certCells, CellSummaryMatches r)
    (hgood : certCells.all rowGood = true) :
    ∀ c ∈ tenBoxCells, 0 < (cellSummary c.special c.q c.m).eq := by
  intro c hc
  obtain ⟨r, hr, hs, hq, hm⟩ := map_spec_mem_iff hspec hc
  have hcell := hmatch r hr
  unfold CellSummaryMatches at hcell
  have heq := rowGood_eq_pos ((List.all_eq_true.mp hgood) r hr)
  rw [← hs, ← hq, ← hm, hcell]
  exact heq

theorem sum_over_cert_eq_tenBox (cells : List AuditCellRow)
    (hspec : cells.map AuditCellRow.spec = tenBoxCells)
    (f : CellSpec → Nat) :
    (cells.map (fun r => f r.spec)).sum = (tenBoxCells.map f).sum := by
  rw [← hspec, List.map_map]
  rfl

theorem tenBox_summary_field_sum {cells : List AuditCellRow}
    (hspec : cells.map AuditCellRow.spec = tenBoxCells)
    (hmatch : ∀ r ∈ cells, CellSummaryMatches r)
    (f : AuditCellSummary → Nat) :
    (tenBoxCells.map (fun c => f (cellSummary c.special c.q c.m))).sum =
      (cells.map (fun r => f r.summary)).sum := by
  rw [← hspec, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have h := hmatch r hr
  unfold CellSummaryMatches at h
  change f (cellSummary r.special r.q r.m) = f r.summary
  exact congrArg f h

def tenBoxTotalCount : Nat :=
  (tenBoxCells.map (fun c => (cellSummary c.special c.q c.m).total)).sum

def tenBoxBadCount : Nat :=
  (tenBoxCells.map (fun c => (cellSummary c.special c.q c.m).bad)).sum

def tenBoxEqCount : Nat :=
  (tenBoxCells.map (fun c => (cellSummary c.special c.q c.m).eq)).sum

def tenBoxD0Count : Nat :=
  (tenBoxCells.map (fun c => (cellSummary c.special c.q c.m).d0)).sum

def tenBoxNontrivialCount : Nat :=
  (tenBoxCells.map (fun c => (cellSummary c.special c.q c.m).nontrivial)).sum

def boundaryTotalCount : Nat :=
  (boundaryCells.map (fun c => (cellSummary c.special c.q c.m).total)).sum

theorem prop_audit_boxes
    (hbridge : AuditBoxesBridge certCells certBoxes) :
    (tenBoxTotalCount = 12335636) ∧
    (tenBoxBadCount = 0) ∧
    (tenBoxEqCount = 2000853) ∧
    (tenBoxD0Count = 1999985) ∧
    (tenBoxNontrivialCount = 868) ∧
    (∀ c ∈ tenBoxCells,
      ∀ k ∈ cellAllVecs c.special c.q c.m, 0 ≤ kunzMargin c.m k) ∧
    (∃ c ∈ tenBoxCells,
      ∃ k ∈ cellAllVecs c.special c.q c.m, kunzMargin c.m k = 0) ∧
    (∀ r ∈ certCells, CellSummaryOrigMatches r) := by
  obtain ⟨hspec, _hlen, hmatchAll, _hboxes⟩ := hbridge
  have hmatch : ∀ r ∈ certCells, CellSummaryMatches r :=
    fun r hr => (hmatchAll r hr).1
  have hgood := certCells_all_rowGood
  have htotal : tenBoxTotalCount = 12335636 := by
    unfold tenBoxTotalCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.total)]
    exact certCells_total_sum
  have hbad : tenBoxBadCount = 0 := by
    unfold tenBoxBadCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.bad)]
    have : (certCells.map (fun r => r.summary.bad)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact rowGood_bad_eq_zero ((List.all_eq_true.mp hgood) r hr)
    simpa using this
  have heq : tenBoxEqCount = 2000853 := by
    unfold tenBoxEqCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.eq)]
    exact certCells_eq_sum
  have hd0 : tenBoxD0Count = 1999985 := by
    unfold tenBoxD0Count
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.d0)]
    exact certCells_d0_sum
  have hnt : tenBoxNontrivialCount = 868 := by
    unfold tenBoxNontrivialCount
    rw [tenBox_summary_field_sum hspec hmatch (fun s => s.nontrivial)]
    exact certCells_nontrivial_sum
  have hnonneg : ∀ c ∈ tenBoxCells,
      ∀ k ∈ cellAllVecs c.special c.q c.m, 0 ≤ kunzMargin c.m k := by
    intro c hc k hk
    exact cellSummary_bad_zero_forall
      (tenBox_summary_bad_zero hspec hmatch hgood c hc) k hk
  have hmin : ∃ c ∈ tenBoxCells,
      ∃ k ∈ cellAllVecs c.special c.q c.m, kunzMargin c.m k = 0 := by
    have hex := cellSummary_eq_pos_exists
      (tenBox_summary_eq_pos hspec hmatch hgood ⟨true, 2, 3⟩ tenBoxCells_first_mem)
    obtain ⟨k, hk, hzero⟩ := hex
    exact ⟨⟨true, 2, 3⟩, tenBoxCells_first_mem, k, hk, hzero⟩
  exact ⟨htotal, hbad, heq, hd0, hnt, hnonneg, hmin, fun r hr => (hmatchAll r hr).2⟩

end NumericalSemigroup.Paper32Audit
