import NumericalSemigroup.Paper30CensusMain
import NumericalSemigroup.Paper30CensusSemantics
import NumericalSemigroup.Paper30CensusNS
import NumericalSemigroup.Paper30OneVar

/-!
# Paper 31: genus-≤-13 census for the universal and fractional bounds

This module formalizes `prop:genus-census` and `prop:source-fractional-census`
of `papers/wilf-universal-genus.tex` (v2, 2026-12-24).

All finite computations are exact integer computations on the existing packed
Kunz-coordinate census `censusPairs 13` of `Paper30CensusData` (the 2,413
proper numerical semigroups of genus at most 13).  The kernel `decide` proofs
are performed per multiplicity `m = 2..14`, following `Paper30CensusTally`.

The predicates added over the Paper 30 census are:
* the maximum minimal generator `maxPCode`, computed from the Kunz/Apéry code;
* the universal slack `Δ_U = (q-2)m + e + 1 - ρ - ℓ`;
* the equality criterion `F ≤ 2m-1 ∧ maxP ≤ 2m-1`;
* the cross-multiplied fractional inequality `(g-1)(e-1) ≥ (m-2)e`.

## Audit note on `prop:source-fractional-census`

The literal sentence in the paper "holds with equality only for ⟨2,3⟩" is
false: over the genus-≤-13 census the fractional inequality holds with
equality for **67** semigroups (66 with `F > m`, plus the ordinary
`⟨2,3⟩` with `m = 2`), of which 65 have `e = m - 1`, one has
`(m,e) = (3,2)`, and one has `(m,e) = (2,2)`.  The formalization below proves
the corrected exact statement: 2,400 rows have `F > m` and all satisfy the
inequality; 12 rows have `F < m` and `m ≥ 3` and all strictly fail it; the
unique equality row with `F < m` is the ordinary multiplicity-two semigroup
`⟨2,3⟩`; equality holds for 67 rows in total, 66 of them with `F > m`.
The negation of the literal equality-only claim is recorded as a theorem.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NumericalSemigroup.Paper31.Census

open NumericalSemigroup
open NumericalSemigroup.Paper30.CensusData
open NumericalSemigroup.Paper30Walls
open NumericalSemigroup.Paper30OneVar

/-! ## Computable invariants and predicates on the census -/

/-- Maximum minimal generator computed from a packed Kunz/Apéry code.
The loop starts at `m` (the multiplicity is always primitive) and scans the
primitive Apéry representatives in residues `1, ..., m-1`. -/
def maxPCode (m code : Nat) : Nat :=
  let mask := apMask m code
  ((List.range (m - 1)).map (fun i0 => i0 + 1)).foldl
    (fun acc r => if primAt m code mask r then max acc (wv m code r) else acc) m

/-- Genus `g = c - ℓ` computed from a census statistics record. -/
def genusCode (s : Stats) : Nat := s.c - s.ell

/-- Universal slack `Δ_U = (q-2)m + e + 1 - ρ - ℓ` as an integer. -/
def deltaUCode (s : Stats) : Int :=
  ((s.q : Int) - 2) * (s.m : Int) + (s.e : Int) + 1 - (s.rho : Int) - (s.ell : Int)

/-- Equality criterion `F ≤ 2m-1 ∧ maxP ≤ 2m-1` in code form:
`c ≤ 2m` and `maxP < 2m`. -/
def eqCritCode (s : Stats) (maxP : Nat) : Bool :=
  decide (s.c ≤ 2 * s.m) && decide (maxP < 2 * s.m)

/-- Bool equality of the universal equality and the equality criterion. -/
def eqIffCritCode (s : Stats) (maxP : Nat) : Bool :=
  decide ((deltaUCode s = 0) ↔ (eqCritCode s maxP = true))

/-- Existence of a minimal generator at least `2m`. -/
def genGe2mCode (s : Stats) (maxP : Nat) : Bool :=
  decide (2 * s.m ≤ maxP)

/-- Cross-multiplied fractional bound `(g-1)(e-1) ≥ (m-2)e`. -/
def fracLHS (s : Stats) : Int :=
  ((s.c : Int) - (s.ell : Int) - 1) * ((s.e : Int) - 1)

def fracRHS (s : Stats) : Int :=
  ((s.m : Int) - 2) * (s.e : Int)

def fracHoldsCode (s : Stats) : Bool := decide (fracRHS s ≤ fracLHS s)
def fracFailCode (s : Stats) : Bool := decide (fracLHS s < fracRHS s)
def fracEqCode (s : Stats) : Bool := decide (fracLHS s = fracRHS s)

/-- `F > m`, `F < m` and `F = m` in code form (`F = c - 1`). -/
def frobGtMultCode (s : Stats) : Bool := decide (s.m + 1 < s.c)
def frobLtMultCode (s : Stats) : Bool := decide (s.c ≤ s.m)
def frobEqMCode (s : Stats) : Bool := decide (s.m + 1 = s.c)

/-- The invariant quadruple of the ordinary multiplicity-two semigroup
`⟨2,3⟩ = {0} ∪ [2,∞)`: `m = 2`, `c = 2`, `e = 2`, `g = 1`. -/
def goodCode (s : Stats) : Bool :=
  decide (s.m = 2 ∧ s.c = 2 ∧ s.e = 2 ∧ genusCode s = 1)

/-! ## The Paper 31 census tally -/

/-- Tally of all predicates used by the two Paper 31 census propositions. -/
structure Tally31 where
  cnt : Nat
  univFail : Nat
  eqCount : Nat
  critCount : Nat
  eqIffCritFail : Nat
  qGe3SlackLt1 : Nat
  qGe3SlackEq1 : Nat
  genGe2mCount : Nat
  fracFail : Nat
  fracEqCount : Nat
  fracGtMCount : Nat
  fracGtMFail : Nat
  fracLtMCount : Nat
  fracLtMMge3Count : Nat
  fracLtMMge3Ok : Nat
  fracEqGtMCount : Nat
  fracEqLtMCount : Nat
  fracEqLtMBad : Nat
  frobEqMCount : Nat
deriving DecidableEq, Repr, Inhabited

def tallyAdd (a b : Tally31) : Tally31 :=
  { cnt := a.cnt + b.cnt
    univFail := a.univFail + b.univFail
    eqCount := a.eqCount + b.eqCount
    critCount := a.critCount + b.critCount
    eqIffCritFail := a.eqIffCritFail + b.eqIffCritFail
    qGe3SlackLt1 := a.qGe3SlackLt1 + b.qGe3SlackLt1
    qGe3SlackEq1 := a.qGe3SlackEq1 + b.qGe3SlackEq1
    genGe2mCount := a.genGe2mCount + b.genGe2mCount
    fracFail := a.fracFail + b.fracFail
    fracEqCount := a.fracEqCount + b.fracEqCount
    fracGtMCount := a.fracGtMCount + b.fracGtMCount
    fracGtMFail := a.fracGtMFail + b.fracGtMFail
    fracLtMCount := a.fracLtMCount + b.fracLtMCount
    fracLtMMge3Count := a.fracLtMMge3Count + b.fracLtMMge3Count
    fracLtMMge3Ok := a.fracLtMMge3Ok + b.fracLtMMge3Ok
    fracEqGtMCount := a.fracEqGtMCount + b.fracEqGtMCount
    fracEqLtMCount := a.fracEqLtMCount + b.fracEqLtMCount
    fracEqLtMBad := a.fracEqLtMBad + b.fracEqLtMBad
    frobEqMCount := a.frobEqMCount + b.frobEqMCount }

def zeroTally31 : Tally31 :=
  { cnt := 0, univFail := 0, eqCount := 0, critCount := 0, eqIffCritFail := 0,
    qGe3SlackLt1 := 0, qGe3SlackEq1 := 0, genGe2mCount := 0, fracFail := 0,
    fracEqCount := 0, fracGtMCount := 0, fracGtMFail := 0, fracLtMCount := 0,
    fracLtMMge3Count := 0, fracLtMMge3Ok := 0, fracEqGtMCount := 0,
    fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }

def tally31One (s : Stats) (mp : Nat) (t : Tally31) : Tally31 :=
  { cnt := t.cnt + 1
    univFail := t.univFail + (if deltaUCode s < 0 then 1 else 0)
    eqCount := t.eqCount + (if deltaUCode s = 0 then 1 else 0)
    critCount := t.critCount + (if eqCritCode s mp then 1 else 0)
    eqIffCritFail := t.eqIffCritFail + (if eqIffCritCode s mp then 0 else 1)
    qGe3SlackLt1 := t.qGe3SlackLt1 +
      (if (decide (3 ≤ s.q) && decide (deltaUCode s < 1)) then 1 else 0)
    qGe3SlackEq1 := t.qGe3SlackEq1 +
      (if (decide (3 ≤ s.q) && decide (deltaUCode s = 1)) then 1 else 0)
    genGe2mCount := t.genGe2mCount + (if genGe2mCode s mp then 1 else 0)
    fracFail := t.fracFail + (if fracFailCode s then 1 else 0)
    fracEqCount := t.fracEqCount + (if fracEqCode s then 1 else 0)
    fracGtMCount := t.fracGtMCount + (if frobGtMultCode s then 1 else 0)
    fracGtMFail := t.fracGtMFail +
      (if (frobGtMultCode s && fracFailCode s) then 1 else 0)
    fracLtMCount := t.fracLtMCount + (if frobLtMultCode s then 1 else 0)
    fracLtMMge3Count := t.fracLtMMge3Count +
      (if (frobLtMultCode s && decide (3 ≤ s.m)) then 1 else 0)
    fracLtMMge3Ok := t.fracLtMMge3Ok +
      (if (frobLtMultCode s && decide (3 ≤ s.m) && fracHoldsCode s) then 1 else 0)
    fracEqGtMCount := t.fracEqGtMCount +
      (if (frobGtMultCode s && fracEqCode s) then 1 else 0)
    fracEqLtMCount := t.fracEqLtMCount +
      (if (frobLtMultCode s && fracEqCode s) then 1 else 0)
    fracEqLtMBad := t.fracEqLtMBad +
      (if (frobLtMultCode s && fracEqCode s && !goodCode s) then 1 else 0)
    frobEqMCount := t.frobEqMCount + (if frobEqMCode s then 1 else 0) }

/-- Tally a list of packed Kunz pairs. -/
def tally31List (l : List (Nat × Nat)) : Tally31 :=
  l.foldl (fun t p => tally31One (statsOfPair p) (maxPCode p.1 p.2) t) zeroTally31

/-- Tally all census rows of a fixed multiplicity. -/
def tally31M (m : Nat) : Tally31 :=
  tally31List (allPairs m (m - 1) 13 0)

private def e31_2 : Tally31 := { cnt := 13, univFail := 0, eqCount := 1, critCount := 1, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 0, genGe2mCount := 12, fracFail := 0, fracEqCount := 1, fracGtMCount := 12, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 0, fracLtMMge3Ok := 0, fracEqGtMCount := 0, fracEqLtMCount := 1, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_2 : tally31M 2 = e31_2 := by decide
private def e31_3 : Tally31 := { cnt := 38, univFail := 0, eqCount := 2, critCount := 2, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 1, genGe2mCount := 35, fracFail := 1, fracEqCount := 1, fracGtMCount := 37, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 1, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_3 : tally31M 3 = e31_3 := by decide
private def e31_4 : Tally31 := { cnt := 107, univFail := 0, eqCount := 3, critCount := 3, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 2, genGe2mCount := 101, fracFail := 1, fracEqCount := 2, fracGtMCount := 106, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 2, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_4 : tally31M 4 = e31_4 := by decide
private def e31_5 : Tally31 := { cnt := 164, univFail := 0, eqCount := 6, critCount := 6, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 3, genGe2mCount := 151, fracFail := 1, fracEqCount := 3, fracGtMCount := 163, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 3, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_5 : tally31M 5 = e31_5 := by decide
private def e31_6 : Tally31 := { cnt := 298, univFail := 0, eqCount := 10, critCount := 10, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 7, genGe2mCount := 273, fracFail := 1, fracEqCount := 4, fracGtMCount := 297, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 4, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_6 : tally31M 6 = e31_6 := by decide
private def e31_7 : Tally31 := { cnt := 356, univFail := 0, eqCount := 20, critCount := 20, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 13, genGe2mCount := 309, fracFail := 1, fracEqCount := 5, fracGtMCount := 355, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 5, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_7 : tally31M 7 = e31_7 := by decide
private def e31_8 : Tally31 := { cnt := 434, univFail := 0, eqCount := 37, critCount := 37, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 25, genGe2mCount := 351, fracFail := 1, fracEqCount := 6, fracGtMCount := 433, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 6, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_8 : tally31M 8 = e31_8 := by decide
private def e31_9 : Tally31 := { cnt := 408, univFail := 0, eqCount := 73, critCount := 73, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 44, genGe2mCount := 281, fracFail := 1, fracEqCount := 7, fracGtMCount := 407, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 7, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_9 : tally31M 9 = e31_9 := by decide
private def e31_10 : Tally31 := { cnt := 324, univFail := 0, eqCount := 128, critCount := 128, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 30, genGe2mCount := 164, fracFail := 1, fracEqCount := 8, fracGtMCount := 323, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 8, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_10 : tally31M 10 = e31_10 := by decide
private def e31_11 : Tally31 := { cnt := 189, univFail := 0, eqCount := 120, critCount := 120, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 9, genGe2mCount := 60, fracFail := 1, fracEqCount := 9, fracGtMCount := 188, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 9, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_11 : tally31M 11 = e31_11 := by decide
private def e31_12 : Tally31 := { cnt := 68, univFail := 0, eqCount := 55, critCount := 55, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 1, genGe2mCount := 12, fracFail := 1, fracEqCount := 10, fracGtMCount := 67, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 10, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_12 : tally31M 12 = e31_12 := by decide
private def e31_13 : Tally31 := { cnt := 13, univFail := 0, eqCount := 12, critCount := 12, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 0, genGe2mCount := 1, fracFail := 1, fracEqCount := 11, fracGtMCount := 12, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 11, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_13 : tally31M 13 = e31_13 := by decide
private def e31_14 : Tally31 := { cnt := 1, univFail := 0, eqCount := 1, critCount := 1, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 0, genGe2mCount := 0, fracFail := 1, fracEqCount := 0, fracGtMCount := 0, fracGtMFail := 0, fracLtMCount := 1, fracLtMMge3Count := 1, fracLtMMge3Ok := 0, fracEqGtMCount := 0, fracEqLtMCount := 0, fracEqLtMBad := 0, frobEqMCount := 0 }
private theorem tally31M_14 : tally31M 14 = e31_14 := by decide

/-- Expected total tally over all 2,413 census rows. -/
private def expectedTally31 : Tally31 := { cnt := 2413, univFail := 0, eqCount := 468, critCount := 468, eqIffCritFail := 0, qGe3SlackLt1 := 0, qGe3SlackEq1 := 135, genGe2mCount := 1750, fracFail := 12, fracEqCount := 67, fracGtMCount := 2400, fracGtMFail := 0, fracLtMCount := 13, fracLtMMge3Count := 12, fracLtMMge3Ok := 0, fracEqGtMCount := 66, fracEqLtMCount := 1, fracEqLtMBad := 0, frobEqMCount := 0 }

/-- The total census tally over multiplicities `2..14`. -/
def totalTally31 : Tally31 :=
  tallyAdd (tally31M 2) (tallyAdd (tally31M 3) (tallyAdd (tally31M 4)
    (tallyAdd (tally31M 5) (tallyAdd (tally31M 6) (tallyAdd (tally31M 7)
      (tallyAdd (tally31M 8) (tallyAdd (tally31M 9) (tallyAdd (tally31M 10)
        (tallyAdd (tally31M 11) (tallyAdd (tally31M 12)
          (tallyAdd (tally31M 13) (tally31M 14))))))))))))

theorem totalTally31_eq_expected : totalTally31 = expectedTally31 := by
  unfold totalTally31
  rw [tally31M_2, tally31M_3, tally31M_4, tally31M_5, tally31M_6, tally31M_7,
    tally31M_8, tally31M_9, tally31M_10, tally31M_11, tally31M_12, tally31M_13,
    tally31M_14]
  rfl


/-! ## Tally algebra and field extraction -/

lemma tallyAdd_zero_right (t : Tally31) : tallyAdd t zeroTally31 = t := by
  cases t; rfl

lemma tallyAdd_zero_left (t : Tally31) : tallyAdd zeroTally31 t = t := by
  cases t; simp [tallyAdd, zeroTally31]

lemma tallyAdd_comm (a b : Tally31) : tallyAdd a b = tallyAdd b a := by
  cases a; cases b; simp [tallyAdd, Nat.add_comm]

lemma tallyAdd_assoc (a b c : Tally31) :
    tallyAdd (tallyAdd a b) c = tallyAdd a (tallyAdd b c) := by
  cases a; cases b; cases c; simp [tallyAdd, Nat.add_assoc]

lemma tallyAdd_tally31One_left (s : Stats) (mp : Nat) (a b : Tally31) :
    tallyAdd (tally31One s mp a) b =
      tallyAdd a (tallyAdd (tally31One s mp zeroTally31) b) := by
  cases a; cases b
  simp [tallyAdd, tally31One, zeroTally31, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

lemma foldl_tally31One_eq (l : List (Nat × Nat)) (t : Tally31) :
    l.foldl (fun acc p => tally31One (statsOfPair p) (maxPCode p.1 p.2) acc) t =
      tallyAdd t (tally31List l) := by
  induction l generalizing t with
  | nil => simp [tally31List, tallyAdd_zero_right]
  | cons p l ih =>
      have hcons : tally31List (p :: l) =
          tallyAdd (tally31One (statsOfPair p) (maxPCode p.1 p.2) zeroTally31)
            (tally31List l) := by
        unfold tally31List
        rw [List.foldl_cons,
          ih (tally31One (statsOfPair p) (maxPCode p.1 p.2) zeroTally31)]
        rfl
      rw [hcons, List.foldl_cons,
        ih (tally31One (statsOfPair p) (maxPCode p.1 p.2) t),
        tallyAdd_tally31One_left]

lemma tally31List_cons (p : Nat × Nat) (l : List (Nat × Nat)) :
    tally31List (p :: l) =
      tallyAdd (tally31One (statsOfPair p) (maxPCode p.1 p.2) zeroTally31)
        (tally31List l) := by
  unfold tally31List
  rw [List.foldl_cons, foldl_tally31One_eq]
  rfl

lemma tally31List_append (l1 l2 : List (Nat × Nat)) :
    tally31List (l1 ++ l2) = tallyAdd (tally31List l1) (tally31List l2) := by
  unfold tally31List
  rw [List.foldl_append,
    foldl_tally31One_eq l2 (List.foldl (fun t p => tally31One (statsOfPair p) (maxPCode p.1 p.2) t) zeroTally31 l1)]
  rfl

lemma tally31List_censusPairs :
    tally31List (censusPairs 13) = totalTally31 := by
  unfold totalTally31
  have hflat : censusPairs 13 =
      (List.range 13).flatMap (fun m0 =>
        allPairs (m0 + 2) (m0 + 2 - 1) 13 0) := rfl
  rw [hflat]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [tally31List_append]
  rw [show tally31List (allPairs 2 1 13 0) = tally31M 2 from rfl,
    show tally31List (allPairs 3 2 13 0) = tally31M 3 from rfl,
    show tally31List (allPairs 4 3 13 0) = tally31M 4 from rfl,
    show tally31List (allPairs 5 4 13 0) = tally31M 5 from rfl,
    show tally31List (allPairs 6 5 13 0) = tally31M 6 from rfl,
    show tally31List (allPairs 7 6 13 0) = tally31M 7 from rfl,
    show tally31List (allPairs 8 7 13 0) = tally31M 8 from rfl,
    show tally31List (allPairs 9 8 13 0) = tally31M 9 from rfl,
    show tally31List (allPairs 10 9 13 0) = tally31M 10 from rfl,
    show tally31List (allPairs 11 10 13 0) = tally31M 11 from rfl,
    show tally31List (allPairs 12 11 13 0) = tally31M 12 from rfl,
    show tally31List (allPairs 13 12 13 0) = tally31M 13 from rfl,
    show tally31List (allPairs 14 13 13 0) = tally31M 14 from rfl]

lemma tally31List_cnt (l : List (Nat × Nat)) :
    (tally31List l).cnt = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, Nat.add_comm]

lemma tally31List_univFail (l : List (Nat × Nat)) :
    (tally31List l).univFail =
      l.countP (fun p => decide (deltaUCode (statsOfPair p) < 0)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_eqCount (l : List (Nat × Nat)) :
    (tally31List l).eqCount =
      l.countP (fun p => decide (deltaUCode (statsOfPair p) = 0)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_critCount (l : List (Nat × Nat)) :
    (tally31List l).critCount =
      l.countP (fun p => eqCritCode (statsOfPair p) (maxPCode p.1 p.2)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_eqIffCritFail (l : List (Nat × Nat)) :
    (tally31List l).eqIffCritFail =
      l.countP (fun p => !eqIffCritCode (statsOfPair p) (maxPCode p.1 p.2)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp only [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons]
      cases h : eqIffCritCode (statsOfPair p) (maxPCode p.1 p.2) <;>
        simp [h, Nat.add_comm]

lemma tally31List_qGe3SlackLt1 (l : List (Nat × Nat)) :
    (tally31List l).qGe3SlackLt1 =
      l.countP (fun p => decide (3 ≤ (statsOfPair p).q) &&
        decide (deltaUCode (statsOfPair p) < 1)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_qGe3SlackEq1 (l : List (Nat × Nat)) :
    (tally31List l).qGe3SlackEq1 =
      l.countP (fun p => decide (3 ≤ (statsOfPair p).q) &&
        decide (deltaUCode (statsOfPair p) = 1)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_genGe2mCount (l : List (Nat × Nat)) :
    (tally31List l).genGe2mCount =
      l.countP (fun p => genGe2mCode (statsOfPair p) (maxPCode p.1 p.2)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracFail (l : List (Nat × Nat)) :
    (tally31List l).fracFail =
      l.countP (fun p => fracFailCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracEqCount (l : List (Nat × Nat)) :
    (tally31List l).fracEqCount =
      l.countP (fun p => fracEqCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracGtMCount (l : List (Nat × Nat)) :
    (tally31List l).fracGtMCount =
      l.countP (fun p => frobGtMultCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracGtMFail (l : List (Nat × Nat)) :
    (tally31List l).fracGtMFail =
      l.countP (fun p => frobGtMultCode (statsOfPair p) &&
        fracFailCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracLtMCount (l : List (Nat × Nat)) :
    (tally31List l).fracLtMCount =
      l.countP (fun p => frobLtMultCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracLtMMge3Count (l : List (Nat × Nat)) :
    (tally31List l).fracLtMMge3Count =
      l.countP (fun p => frobLtMultCode (statsOfPair p) &&
        decide (3 ≤ (statsOfPair p).m)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracLtMMge3Ok (l : List (Nat × Nat)) :
    (tally31List l).fracLtMMge3Ok =
      l.countP (fun p => frobLtMultCode (statsOfPair p) &&
        decide (3 ≤ (statsOfPair p).m) && fracHoldsCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracEqGtMCount (l : List (Nat × Nat)) :
    (tally31List l).fracEqGtMCount =
      l.countP (fun p => frobGtMultCode (statsOfPair p) &&
        fracEqCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracEqLtMCount (l : List (Nat × Nat)) :
    (tally31List l).fracEqLtMCount =
      l.countP (fun p => frobLtMultCode (statsOfPair p) &&
        fracEqCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_fracEqLtMBad (l : List (Nat × Nat)) :
    (tally31List l).fracEqLtMBad =
      l.countP (fun p => frobLtMultCode (statsOfPair p) &&
        fracEqCode (statsOfPair p) && !goodCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]

lemma tally31List_frobEqMCount (l : List (Nat × Nat)) :
    (tally31List l).frobEqMCount =
      l.countP (fun p => frobEqMCode (statsOfPair p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [tally31List_cons]
      simp [tallyAdd, tally31One, zeroTally31, ih, List.countP_cons, Nat.add_comm]


/-! ## Semantic bridge from the census codes to `NS` invariants -/

/-- The minimum-generator code value is a true primitive element and bounds
all primitive elements. -/
lemma foldMax_init_le (f : Nat → Nat) (cond : Nat → Bool) (init : Nat) :
    ∀ l : List Nat,
      init ≤ l.foldl (fun acc x => if cond x then max acc (f x) else acc) init := by
  intro l
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      rw [List.foldl_cons]
      have hstep : init ≤ (if cond a then max init (f a) else init) := by
        by_cases h : cond a = true
        · simp [h]
        · simp [h]
      exact le_trans hstep (ih _)

lemma foldMax_of_mem (f : Nat → Nat) (cond : Nat → Bool) (init : Nat) :
    ∀ (l : List Nat) (x : Nat), x ∈ l → cond x = true →
      f x ≤ l.foldl (fun acc y => if cond y then max acc (f y) else acc) init := by
  intro l
  induction l generalizing init with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
      intro x hx hc
      rw [List.foldl_cons]
      by_cases hxa : x = a
      · subst hxa
        have hstep : f x ≤ (if cond x then max init (f x) else init) := by
          simp [hc]
        exact le_trans hstep (foldMax_init_le f cond _ l)
      · have hx' : x ∈ l := by
          simp only [List.mem_cons] at hx
          exact hx.resolve_left hxa
        exact ih _ x hx' hc

lemma foldMax_mem_of (f : Nat → Nat) (cond : Nat → Bool) (init : Nat)
    (P : Nat → Prop) :
    ∀ (l : List Nat), P init → (∀ x ∈ l, cond x = true → P (f x)) →
      P (l.foldl (fun acc y => if cond y then max acc (f y) else acc) init) := by
  intro l
  induction l generalizing init with
  | nil => intro h _; exact h
  | cons a l ih =>
      intro hinit hstep
      rw [List.foldl_cons]
      apply ih
      · by_cases hc : cond a = true
        · simp only [hc, ite_true]
          rcases le_total init (f a) with hle | hle
          · rw [Nat.max_eq_right hle]; exact hstep a (List.mem_cons_self) hc
          · rw [Nat.max_eq_left hle]; exact hinit
        · simp [hc]; exact hinit
      · intro x hx hc
        exact hstep x (List.mem_cons_of_mem a hx) hc

lemma maxPCode_kunzCode_spec (S : NS) (hg : S.genus ≤ 13) :
    maxPCode S.mult (kunzCode S) ∈ S.primitives ∧
      ∀ x ∈ S.primitives, x ≤ maxPCode S.mult (kunzCode S) := by
  classical
  let cond : Nat → Bool := fun r => primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r
  let f : Nat → Nat := fun r => wv S.mult (kunzCode S) r
  have hmax : maxPCode S.mult (kunzCode S) =
      ((List.range (S.mult - 1)).map (fun i0 => i0 + 1)).foldl
        (fun acc r => if cond r then max acc (f r) else acc) S.mult := rfl
  constructor
  · rw [hmax]
    apply foldMax_mem_of f cond S.mult (fun x => x ∈ S.primitives)
    · rw [primitives_eq_insert_mult_apery_prim S]
      exact Finset.mem_insert_self _ _
    · intro x hx hc
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i0, hi0, rfl⟩
      have hxlt : i0 + 1 < S.mult := by omega
      have hxne : (⟨i0 + 1, hxlt⟩ : Fin S.mult).1 ≠ 0 := by simp
      have hprim : S.IsPrimitive (S.aperyRep ⟨i0 + 1, hxlt⟩) :=
        (primAt_kunzCode_iff S hg ⟨i0 + 1, hxlt⟩ hxne).mp hc
      change wv S.mult (kunzCode S) (i0 + 1) ∈ S.primitives
      rw [wv_kunzCode S hg hxlt]
      rw [primitives_eq_insert_mult_apery_prim S]
      apply Finset.mem_insert_of_mem
      unfold primApery
      rw [Finset.mem_filter]
      exact ⟨(S.mem_apery).2 (S.aperyRep_apery ⟨i0 + 1, hxlt⟩), hprim⟩
  · intro x hx
    rw [hmax]
    rw [primitives_eq_insert_mult_apery_prim S] at hx
    rcases Finset.mem_insert.mp hx with hxm | hxap
    · subst hxm
      exact foldMax_init_le f cond S.mult _
    · unfold primApery at hxap
      rw [Finset.mem_filter] at hxap
      rcases hxap with ⟨hxapery, hxprim⟩
      let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
      have hxrep : x = S.aperyRep r := S.eq_aperyRep_of_mem_apery hxapery
      have hrne : r.1 ≠ 0 := by
        intro hr0
        have hreq : r = ⟨0, S.mult_pos⟩ := Fin.ext hr0
        have hx0 : x = 0 := by rw [hxrep, hreq, S.aperyRep_zero]
        have hpos : 0 < x := hxprim.2.1
        omega
      have hrlt : r.1 < S.mult := r.2
      have hcond : cond r.1 = true := by
        rw [show cond r.1 =
          primAt S.mult (kunzCode S) (apMask S.mult (kunzCode S)) r.1 from rfl]
        exact (primAt_kunzCode_iff S hg r hrne).mpr (by rw [← hxrep]; exact hxprim)
      have hfx : f r.1 = x := by
        rw [show f r.1 = wv S.mult (kunzCode S) r.1 from rfl, wv_kunzCode S hg hrlt]
        exact hxrep.symm
      have hmem : r.1 ∈ (List.range (S.mult - 1)).map (fun i0 => i0 + 1) := by
        rw [List.mem_map]
        refine ⟨r.1 - 1, List.mem_range.mpr (by omega), by omega⟩
      have hle := foldMax_of_mem f cond S.mult _ r.1 hmem hcond
      simpa [hfx] using hle

lemma genusCode_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    genusCode (statsFromKunz S.mult (kunzCode S)) = S.genus := by
  unfold genusCode
  rw [statsFromKunz_kunzCode S hg]
  exact (S.genus_eq_conductor_sub_card_L).symm

lemma deltaUCode_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    deltaUCode (statsFromKunz S.mult (kunzCode S)) =
      (S.embeddingDim : Int) + (S.genus : Int) - 2 * (S.mult : Int) + 1 := by
  unfold deltaUCode
  rw [statsFromKunz_kunzCode S hg]
  have hc : (S.conductor : Int) + (S.rho : Int) = (S.q : Int) * (S.mult : Int) := by
    exact_mod_cast S.conductor_add_rho
  have hgl : (S.conductor : Int) = (S.genus : Int) + (S.L.card : Int) := by
    exact_mod_cast S.conductor_eq_genus_add_card_L
  ring_nf
  linarith

lemma two_mul_sub_one_cast (S : NS) :
    ((2 * S.mult - 1 : Nat) : Int) = 2 * (S.mult : Int) - 1 := by
  have h := S.two_le_mult
  omega

lemma eq_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
      deltaUCode (statsFromKunz S.mult (kunzCode S)) = 0 := by
  rw [deltaUCode_kunzCode S hg]
  have hcast := two_mul_sub_one_cast S
  constructor
  · intro h
    have h' : (S.embeddingDim : Int) + (S.genus : Int) = 2 * (S.mult : Int) - 1 := by
      rw [← hcast]; exact_mod_cast h
    omega
  · intro h
    have h' : (S.embeddingDim : Int) + (S.genus : Int) = ((2 * S.mult - 1 : Nat) : Int) := by
      rw [hcast]; omega
    exact_mod_cast h'

lemma univFail_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    deltaUCode (statsFromKunz S.mult (kunzCode S)) < 0 ↔
      ¬ (2 * S.mult - 1 ≤ S.embeddingDim + S.genus) := by
  rw [deltaUCode_kunzCode S hg]
  have hcast := two_mul_sub_one_cast S
  constructor
  · intro h hle
    have hleI : ((2 * S.mult - 1 : Nat) : Int) ≤
        (S.embeddingDim : Int) + (S.genus : Int) := by
      exact_mod_cast hle
    omega
  · intro hnot
    have hlt : ¬ (((2 * S.mult - 1 : Nat) : Int) ≤
        (S.embeddingDim : Int) + (S.genus : Int)) := by
      intro hle
      exact hnot (by exact_mod_cast hle)
    omega

lemma frob_eq_conductor_sub_one (S : NS) : S.frob = S.conductor - 1 := by
  unfold NS.conductor
  omega

lemma frobGtMultCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    frobGtMultCode (statsFromKunz S.mult (kunzCode S)) = true ↔ S.mult < S.frob := by
  unfold frobGtMultCode
  rw [statsFromKunz_kunzCode S hg]
  simp only [decide_eq_true_eq]
  have hc := frob_eq_conductor_sub_one S
  have hcpos := S.conductor_pos
  omega

lemma frobLtMultCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    frobLtMultCode (statsFromKunz S.mult (kunzCode S)) = true ↔ S.frob < S.mult := by
  unfold frobLtMultCode
  rw [statsFromKunz_kunzCode S hg]
  simp only [decide_eq_true_eq]
  have hc := frob_eq_conductor_sub_one S
  have hcpos := S.conductor_pos
  omega

lemma frobEqMCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    frobEqMCode (statsFromKunz S.mult (kunzCode S)) = true ↔ S.frob = S.mult := by
  unfold frobEqMCode
  rw [statsFromKunz_kunzCode S hg]
  simp only [decide_eq_true_eq]
  have hc := frob_eq_conductor_sub_one S
  have hcpos := S.conductor_pos
  omega

lemma eqCritCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    eqCritCode (statsFromKunz S.mult (kunzCode S)) (maxPCode S.mult (kunzCode S)) = true ↔
      S.frob ≤ 2 * S.mult - 1 ∧ ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1 := by
  unfold eqCritCode
  rw [statsFromKunz_kunzCode S hg]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hmp⟩
    have hF : S.frob ≤ 2 * S.mult - 1 := by
      have hc' : S.conductor ≤ 2 * S.mult := hc
      have hc1 := frob_eq_conductor_sub_one S
      have hcpos := S.conductor_pos
      omega
    refine ⟨hF, ?_⟩
    intro x hx
    have hxle : x ≤ maxPCode S.mult (kunzCode S) := (maxPCode_kunzCode_spec S hg).2 x hx
    have hmp' : maxPCode S.mult (kunzCode S) ≤ 2 * S.mult - 1 := by omega
    omega
  · rintro ⟨hF, hall⟩
    have hc : S.conductor ≤ 2 * S.mult := by
      have hc1 := frob_eq_conductor_sub_one S
      have hcpos := S.conductor_pos
      have hmpos := S.mult_pos
      omega
    refine ⟨hc, ?_⟩
    have hmem := (maxPCode_kunzCode_spec S hg).1
    have hle := hall _ hmem
    have hmpos := S.mult_pos
    omega

lemma eqIffCritCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    eqIffCritCode (statsFromKunz S.mult (kunzCode S)) (maxPCode S.mult (kunzCode S)) = true ↔
      (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
        S.frob ≤ 2 * S.mult - 1 ∧ ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1) := by
  unfold eqIffCritCode
  rw [decide_eq_true_eq, ← eq_kunzCode_iff S hg, ← eqCritCode_kunzCode_iff S hg]

lemma genGe2mCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    genGe2mCode (statsFromKunz S.mult (kunzCode S)) (maxPCode S.mult (kunzCode S)) = true ↔
      ∃ x ∈ S.primitives, 2 * S.mult ≤ x := by
  unfold genGe2mCode
  rw [statsFromKunz_kunzCode S hg]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨maxPCode S.mult (kunzCode S), (maxPCode_kunzCode_spec S hg).1, h⟩
  · rintro ⟨x, hx, hle⟩
    exact le_trans hle ((maxPCode_kunzCode_spec S hg).2 x hx)

/-! ### Fractional bound and Frobenius comparison -/

noncomputable def FracLHS (S : NS) : Int :=
  ((S.genus : Int) - 1) * ((S.embeddingDim : Int) - 1)

noncomputable def FracRHS (S : NS) : Int :=
  ((S.mult : Int) - 2) * (S.embeddingDim : Int)

/-- Cross-multiplied fractional inequality `(g-1)(e-1) ≥ (m-2)e`. -/
abbrev FracIneq (S : NS) : Prop := FracRHS S ≤ FracLHS S

/-- Equality in the cross-multiplied fractional inequality. -/
abbrev FracEq (S : NS) : Prop := FracLHS S = FracRHS S

/-- The invariant quadruple of the ordinary multiplicity-two semigroup
`⟨2,3⟩ = {0} ∪ [2,∞)`. -/
abbrev IsTwoThree (S : NS) : Prop :=
  S.mult = 2 ∧ S.conductor = 2 ∧ S.embeddingDim = 2 ∧ S.genus = 1

lemma fracLHS_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    fracLHS (statsFromKunz S.mult (kunzCode S)) = FracLHS S := by
  unfold fracLHS FracLHS
  rw [statsFromKunz_kunzCode S hg]
  have hcl : (S.conductor : Int) - (S.L.card : Int) = (S.genus : Int) := by
    have hgl : (S.conductor : Int) = (S.genus : Int) + (S.L.card : Int) := by
      exact_mod_cast S.conductor_eq_genus_add_card_L
    linarith
  rw [hcl]

lemma fracRHS_kunzCode (S : NS) (hg : S.genus ≤ 13) :
    fracRHS (statsFromKunz S.mult (kunzCode S)) = FracRHS S := by
  unfold fracRHS FracRHS
  rw [statsFromKunz_kunzCode S hg]

lemma fracHoldsCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    fracHoldsCode (statsFromKunz S.mult (kunzCode S)) = true ↔ FracIneq S := by
  unfold fracHoldsCode FracIneq
  rw [fracRHS_kunzCode S hg, fracLHS_kunzCode S hg]
  simp only [decide_eq_true_eq]

lemma fracFailCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    fracFailCode (statsFromKunz S.mult (kunzCode S)) = true ↔ ¬ FracIneq S := by
  unfold fracFailCode FracIneq
  rw [fracRHS_kunzCode S hg, fracLHS_kunzCode S hg]
  simp only [decide_eq_true_eq]
  constructor <;> omega

lemma fracEqCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    fracEqCode (statsFromKunz S.mult (kunzCode S)) = true ↔ FracEq S := by
  unfold fracEqCode FracEq
  rw [fracRHS_kunzCode S hg, fracLHS_kunzCode S hg]
  simp only [decide_eq_true_eq]

lemma goodCode_kunzCode_iff (S : NS) (hg : S.genus ≤ 13) :
    goodCode (statsFromKunz S.mult (kunzCode S)) = true ↔ IsTwoThree S := by
  unfold goodCode IsTwoThree
  rw [statsFromKunz_kunzCode S hg]
  unfold genusCode
  rw [show S.conductor - S.L.card = S.genus from (S.genus_eq_conductor_sub_card_L).symm]
  simp only [decide_eq_true_eq]

lemma isTwoThree_eq_ordinaryNS (S : NS) (h : IsTwoThree S) :
    S = NS.ordinaryNS 2 (by norm_num) := by
  have hcm : S.conductor = S.mult := by rw [h.2.1, h.1]
  have hord : IsOrdinary S := (S.conductor_eq_mult_iff_isOrdinary).mp hcm
  apply ns_ext
  rw [S.isOrdinary_carrier_eq_ordinaryCarrier hord, h.1]
  exact (NS.ordinaryNS_carrier 2 (by norm_num)).symm

/-! ### Bool-level code / NS comparison lemmas -/

lemma bool_eq_decide_of_iff {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    b = decide P := by
  cases b <;> simp_all

lemma deltaU_lt_one_iff (S : NS) (hg : S.genus ≤ 13) :
    deltaUCode (statsFromKunz S.mult (kunzCode S)) < 1 ↔
      S.embeddingDim + S.genus < 2 * S.mult := by
  rw [deltaUCode_kunzCode S hg]
  have hcast := two_mul_sub_one_cast S
  omega

lemma deltaU_eq_one_iff (S : NS) (hg : S.genus ≤ 13) :
    deltaUCode (statsFromKunz S.mult (kunzCode S)) = 1 ↔
      S.embeddingDim + S.genus = 2 * S.mult := by
  rw [deltaUCode_kunzCode S hg]
  have hcast := two_mul_sub_one_cast S
  omega

lemma univFail_code_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    decide (deltaUCode (statsFromKunz S.mult (kunzCode S)) < 0) =
      decide (S.embeddingDim + S.genus < 2 * S.mult - 1) := by
  rw [decide_eq_decide, univFail_kunzCode_iff S hg]
  exact not_le

lemma eqCount_code_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    decide (deltaUCode (statsFromKunz S.mult (kunzCode S)) = 0) =
      decide (S.embeddingDim + S.genus = 2 * S.mult - 1) := by
  rw [decide_eq_decide]
  exact (eq_kunzCode_iff S hg).symm

lemma critCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    eqCritCode (statsFromKunz S.mult (kunzCode S)) (maxPCode S.mult (kunzCode S)) =
      decide (S.frob ≤ 2 * S.mult - 1 ∧ ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1) := by
  exact bool_eq_decide_of_iff (eqCritCode_kunzCode_iff S hg)

lemma eqIffCritFail_code_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    (!eqIffCritCode (statsFromKunz S.mult (kunzCode S)) (maxPCode S.mult (kunzCode S))) =
      !decide (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
        S.frob ≤ 2 * S.mult - 1 ∧ ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1) := by
  rw [bool_eq_decide_of_iff (eqIffCritCode_kunzCode_iff S hg)]

lemma qGe3SlackLt1_code_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    (decide (3 ≤ (statsFromKunz S.mult (kunzCode S)).q) &&
      decide (deltaUCode (statsFromKunz S.mult (kunzCode S)) < 1)) =
      (decide (3 ≤ S.q) && decide (S.embeddingDim + S.genus < 2 * S.mult)) := by
  rw [q_kunzCode S hg, decide_eq_decide.mpr (deltaU_lt_one_iff S hg)]

lemma qGe3SlackEq1_code_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    (decide (3 ≤ (statsFromKunz S.mult (kunzCode S)).q) &&
      decide (deltaUCode (statsFromKunz S.mult (kunzCode S)) = 1)) =
      (decide (3 ≤ S.q) && decide (S.embeddingDim + S.genus = 2 * S.mult)) := by
  rw [q_kunzCode S hg, decide_eq_decide.mpr (deltaU_eq_one_iff S hg)]

lemma genGe2mCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    genGe2mCode (statsFromKunz S.mult (kunzCode S)) (maxPCode S.mult (kunzCode S)) =
      decide (∃ x ∈ S.primitives, 2 * S.mult ≤ x) := by
  exact bool_eq_decide_of_iff (genGe2mCode_kunzCode_iff S hg)

lemma fracFailCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    fracFailCode (statsFromKunz S.mult (kunzCode S)) = decide (¬ FracIneq S) := by
  exact bool_eq_decide_of_iff (fracFailCode_kunzCode_iff S hg)

lemma fracEqCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    fracEqCode (statsFromKunz S.mult (kunzCode S)) = decide (FracEq S) := by
  exact bool_eq_decide_of_iff (fracEqCode_kunzCode_iff S hg)

lemma fracHoldsCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    fracHoldsCode (statsFromKunz S.mult (kunzCode S)) = decide (FracIneq S) := by
  exact bool_eq_decide_of_iff (fracHoldsCode_kunzCode_iff S hg)

lemma frobGtMultCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    frobGtMultCode (statsFromKunz S.mult (kunzCode S)) = decide (S.mult < S.frob) := by
  exact bool_eq_decide_of_iff (frobGtMultCode_kunzCode_iff S hg)

lemma frobLtMultCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    frobLtMultCode (statsFromKunz S.mult (kunzCode S)) = decide (S.frob < S.mult) := by
  exact bool_eq_decide_of_iff (frobLtMultCode_kunzCode_iff S hg)

lemma frobEqMCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    frobEqMCode (statsFromKunz S.mult (kunzCode S)) = decide (S.frob = S.mult) := by
  exact bool_eq_decide_of_iff (frobEqMCode_kunzCode_iff S hg)

lemma goodCode_eq_decide (S : NS) (hg : S.genus ≤ 13) :
    goodCode (statsFromKunz S.mult (kunzCode S)) = decide (IsTwoThree S) := by
  exact bool_eq_decide_of_iff (goodCode_kunzCode_iff S hg)

/-! ## Lifting tally counts to `censusNSList` -/

lemma censusNSList_countP31 (Q : NS → Bool) (P : Stats → Nat → Bool)
    (h : ∀ p (hp : p ∈ censusPairs 13),
      Q (nsOfPair p hp) = P (statsOfPair p) (maxPCode p.1 p.2)) :
    censusNSList.countP Q =
      (censusPairs 13).countP (fun p => P (statsOfPair p) (maxPCode p.1 p.2)) := by
  unfold censusNSList
  rw [List.countP_map]
  apply List.countP_congr
  intro p hp
  have hpt : pairToNS p = nsOfPair p hp := pairToNS_of_mem hp
  rw [Function.comp_apply, hpt, h p hp]

lemma statsOfPair_eq_code_ns {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    statsOfPair p =
      statsFromKunz (nsOfPair p hp).mult (kunzCode (nsOfPair p hp)) := by
  unfold statsOfPair
  rw [nsOfPair_mult hp, kunzCode_nsOfPair hp]

lemma maxPCode_pair_eq_ns {p : Nat × Nat} (hp : p ∈ censusPairs 13) :
    maxPCode p.1 p.2 = maxPCode (nsOfPair p hp).mult (kunzCode (nsOfPair p hp)) := by
  rw [nsOfPair_mult hp, kunzCode_nsOfPair hp]

lemma censusNSList_countP_of_code {Q : NS → Bool} {P : Stats → Nat → Bool} {E : Nat}
    (hbridge : ∀ p (hp : p ∈ censusPairs 13),
      Q (nsOfPair p hp) = P (statsOfPair p) (maxPCode p.1 p.2))
    (hcount : (censusPairs 13).countP
      (fun p => P (statsOfPair p) (maxPCode p.1 p.2)) = E) :
    censusNSList.countP Q = E := by
  rw [censusNSList_countP31 Q P hbridge, hcount]

/-! ### The exact census counts -/

lemma census_count_univFail :
    censusNSList.countP
      (fun S => decide (S.embeddingDim + S.genus < 2 * S.mult - 1)) = 0 := by
  apply censusNSList_countP_of_code (P := fun s _ => decide (deltaUCode s < 0))
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (univFail_code_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_univFail (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_eq :
    censusNSList.countP
      (fun S => decide (S.embeddingDim + S.genus = 2 * S.mult - 1)) = 468 := by
  apply censusNSList_countP_of_code (P := fun s _ => decide (deltaUCode s = 0))
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (eqCount_code_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_eqCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_crit :
    censusNSList.countP
      (fun S => decide (S.frob ≤ 2 * S.mult - 1 ∧
        ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1)) = 468 := by
  apply censusNSList_countP_of_code (P := fun s mp => eqCritCode s mp)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (critCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_critCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_eqIffCritFail :
    censusNSList.countP
      (fun S => !decide (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
        S.frob ≤ 2 * S.mult - 1 ∧ ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1)) = 0 := by
  apply censusNSList_countP_of_code (P := fun s mp => !eqIffCritCode s mp)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (eqIffCritFail_code_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_eqIffCritFail (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_qGe3SlackLt1 :
    censusNSList.countP
      (fun S => decide (3 ≤ S.q) &&
        decide (S.embeddingDim + S.genus < 2 * S.mult)) = 0 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => decide (3 ≤ s.q) && decide (deltaUCode s < 1))
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (qGe3SlackLt1_code_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_qGe3SlackLt1 (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_qGe3SlackEq1 :
    censusNSList.countP
      (fun S => decide (3 ≤ S.q) &&
        decide (S.embeddingDim + S.genus = 2 * S.mult)) = 135 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => decide (3 ≤ s.q) && decide (deltaUCode s = 1))
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (qGe3SlackEq1_code_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_qGe3SlackEq1 (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_genGe2m :
    censusNSList.countP
      (fun S => decide (∃ x ∈ S.primitives, 2 * S.mult ≤ x)) = 1750 := by
  apply censusNSList_countP_of_code (P := fun s mp => genGe2mCode s mp)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (genGe2mCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_genGe2mCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracFail :
    censusNSList.countP (fun S => decide (¬ FracIneq S)) = 12 := by
  apply censusNSList_countP_of_code (P := fun s _ => fracFailCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (fracFailCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_fracFail (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracEq :
    censusNSList.countP (fun S => decide (FracEq S)) = 67 := by
  apply censusNSList_countP_of_code (P := fun s _ => fracEqCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (fracEqCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_fracEqCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracGtM :
    censusNSList.countP (fun S => decide (S.mult < S.frob)) = 2400 := by
  apply censusNSList_countP_of_code (P := fun s _ => frobGtMultCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (frobGtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_fracGtMCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracGtMFail :
    censusNSList.countP
      (fun S => decide (S.mult < S.frob) && decide (¬ FracIneq S)) = 0 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => frobGtMultCode s && fracFailCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    rw [frobGtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp),
      fracFailCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)]
  · have h := tally31List_fracGtMFail (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracLtM :
    censusNSList.countP (fun S => decide (S.frob < S.mult)) = 13 := by
  apply censusNSList_countP_of_code (P := fun s _ => frobLtMultCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (frobLtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_fracLtMCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracLtMMge3 :
    censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (3 ≤ S.mult)) = 12 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => frobLtMultCode s && decide (3 ≤ s.m))
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    rw [frobLtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)]
    rfl
  · have h := tally31List_fracLtMMge3Count (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracLtMMge3Ok :
    censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (3 ≤ S.mult) &&
        decide (FracIneq S)) = 0 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => frobLtMultCode s && decide (3 ≤ s.m) && fracHoldsCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    rw [frobLtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp),
      fracHoldsCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)]
    rfl
  · have h := tally31List_fracLtMMge3Ok (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracEqGtM :
    censusNSList.countP
      (fun S => decide (S.mult < S.frob) && decide (FracEq S)) = 66 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => frobGtMultCode s && fracEqCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    rw [frobGtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp),
      fracEqCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)]
  · have h := tally31List_fracEqGtMCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracEqLtM :
    censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (FracEq S)) = 1 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => frobLtMultCode s && fracEqCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    rw [frobLtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp),
      fracEqCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)]
  · have h := tally31List_fracEqLtMCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_fracEqLtMBad :
    censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (FracEq S) &&
        !decide (IsTwoThree S)) = 0 := by
  apply censusNSList_countP_of_code
    (P := fun s _ => frobLtMultCode s && fracEqCode s && !goodCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    rw [frobLtMultCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp),
      fracEqCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp),
      goodCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)]
  · have h := tally31List_fracEqLtMBad (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

lemma census_count_frobEqM :
    censusNSList.countP (fun S => decide (S.frob = S.mult)) = 0 := by
  apply censusNSList_countP_of_code (P := fun s _ => frobEqMCode s)
  · intro p hp
    rw [statsOfPair_eq_code_ns hp]
    try rw [maxPCode_pair_eq_ns hp]
    exact (frobEqMCode_eq_decide (nsOfPair p hp) (nsOfPair_genus_le hp)).symm
  · have h := tally31List_frobEqMCount (censusPairs 13)
    rw [tally31List_censusPairs, totalTally31_eq_expected] at h
    simpa [expectedTally31] using h.symm

/-! ## Extracting the stated consequences -/

lemma false_of_countP_eq_zero {α : Type*} {l : List α} {p : α → Bool}
    (h : l.countP p = 0) {x : α} (hx : x ∈ l) : p x = false := by
  have hnot := (List.countP_eq_zero.mp h) x hx
  cases hp : p x with
  | false => rfl
  | true => exact absurd hp hnot

lemma exists_mem_of_countP_pos {α : Type*} {l : List α} {p : α → Bool}
    (h : 0 < l.countP p) : ∃ x ∈ l, p x = true := by
  by_contra hnone
  push_neg at hnone
  have hzero : l.countP p = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    have hx' : p x ≠ true := hnone x hx
    cases hp : p x with
    | false => simp
    | true => exact absurd hp hx'
  omega

lemma decide_eq_true_of_not_bool_false {P : Prop} [Decidable P]
    (h : (!decide P) = false) : P := by
  have hd : decide P = true := by
    cases hd : decide P with
    | true => rfl
    | false => simp [hd] at h
  exact of_decide_eq_true hd

lemma univ_bound_of_genus_le (S : NS) (hg : S.genus ≤ 13) :
    2 * S.mult - 1 ≤ S.embeddingDim + S.genus := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hfalse := false_of_countP_eq_zero census_count_univFail hmem
  have hnot : ¬ (S.embeddingDim + S.genus < 2 * S.mult - 1) := of_decide_eq_false hfalse
  omega

lemma eq_iff_crit_of_genus_le (S : NS) (hg : S.genus ≤ 13) :
    S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
      S.frob ≤ 2 * S.mult - 1 ∧ ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1 := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hbad := false_of_countP_eq_zero census_count_eqIffCritFail hmem
  exact decide_eq_true_of_not_bool_false hbad

lemma qGe3_slack_ge_one (S : NS) (hg : S.genus ≤ 13) (hq : 3 ≤ S.q) :
    2 * S.mult ≤ S.embeddingDim + S.genus := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hbad := false_of_countP_eq_zero census_count_qGe3SlackLt1 hmem
  have hqdec : decide (3 ≤ S.q) = true := decide_eq_true hq
  have hd : decide (S.embeddingDim + S.genus < 2 * S.mult) = false := by
    simpa [hqdec] using hbad
  have hnot : ¬ (S.embeddingDim + S.genus < 2 * S.mult) := of_decide_eq_false hd
  omega

lemma fracIneq_of_frob_gt_mult (S : NS) (hg : S.genus ≤ 13)
    (hgt : S.mult < S.frob) : FracIneq S := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hbad := false_of_countP_eq_zero census_count_fracGtMFail hmem
  have hgtdec : decide (S.mult < S.frob) = true := decide_eq_true hgt
  have hd : decide (¬ FracIneq S) = false := by
    simpa [hgtdec] using hbad
  by_contra hnot
  exact (of_decide_eq_false hd) hnot

lemma not_fracIneq_of_frob_lt_mult (S : NS) (hg : S.genus ≤ 13)
    (hlt : S.frob < S.mult) (hm3 : 3 ≤ S.mult) : ¬ FracIneq S := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hbad := false_of_countP_eq_zero census_count_fracLtMMge3Ok hmem
  have h1 : decide (S.frob < S.mult) = true := decide_eq_true hlt
  have h2 : decide (3 ≤ S.mult) = true := decide_eq_true hm3
  have hd : decide (FracIneq S) = false := by
    simpa [h1, h2] using hbad
  exact of_decide_eq_false hd

lemma isTwoThree_of_frob_lt_mult_of_fracEq (S : NS) (hg : S.genus ≤ 13)
    (hlt : S.frob < S.mult) (heq : FracEq S) : IsTwoThree S := by
  have hmem : S ∈ censusNSList := (mem_censusNSList_iff S).mpr hg
  have hbad := false_of_countP_eq_zero census_count_fracEqLtMBad hmem
  have h1 : decide (S.frob < S.mult) = true := decide_eq_true hlt
  have h2 : decide (FracEq S) = true := decide_eq_true heq
  have h3 : (!decide (IsTwoThree S)) = false := by
    simpa [h1, h2] using hbad
  exact decide_eq_true_of_not_bool_false h3

lemma exists_census_qGe3_slack_eq_one :
    ∃ S : NS, S.genus ≤ 13 ∧ 3 ≤ S.q ∧
      S.embeddingDim + S.genus = 2 * S.mult := by
  have hpos : 0 < censusNSList.countP
      (fun S => decide (3 ≤ S.q) &&
        decide (S.embeddingDim + S.genus = 2 * S.mult)) := by
    rw [census_count_qGe3SlackEq1]; norm_num
  rcases exists_mem_of_countP_pos hpos with ⟨S, hS, hstrue⟩
  have hSg : S.genus ≤ 13 := (mem_censusNSList_iff S).mp hS
  have h1 : decide (3 ≤ S.q) = true := ((Bool.and_eq_true _ _).mp hstrue).1
  have h2 : decide (S.embeddingDim + S.genus = 2 * S.mult) = true :=
    ((Bool.and_eq_true _ _).mp hstrue).2
  exact ⟨S, hSg, of_decide_eq_true h1, of_decide_eq_true h2⟩

lemma exists_census_fracEq_frob_gt_mult :
    ∃ S : NS, S.genus ≤ 13 ∧ S.mult < S.frob ∧ FracEq S := by
  have hpos : 0 < censusNSList.countP
      (fun S => decide (S.mult < S.frob) && decide (FracEq S)) := by
    rw [census_count_fracEqGtM]; norm_num
  rcases exists_mem_of_countP_pos hpos with ⟨S, hS, hstrue⟩
  have hSg : S.genus ≤ 13 := (mem_censusNSList_iff S).mp hS
  have h1 : decide (S.mult < S.frob) = true := ((Bool.and_eq_true _ _).mp hstrue).1
  have h2 : decide (FracEq S) = true := ((Bool.and_eq_true _ _).mp hstrue).2
  exact ⟨S, hSg, of_decide_eq_true h1, of_decide_eq_true h2⟩

lemma exists_census_fracEq_frob_lt_mult :
    ∃ S : NS, S.genus ≤ 13 ∧ S.frob < S.mult ∧ FracEq S ∧ IsTwoThree S := by
  have hpos : 0 < censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (FracEq S)) := by
    rw [census_count_fracEqLtM]; norm_num
  rcases exists_mem_of_countP_pos hpos with ⟨S, hS, hstrue⟩
  have hSg : S.genus ≤ 13 := (mem_censusNSList_iff S).mp hS
  have h1 : decide (S.frob < S.mult) = true := ((Bool.and_eq_true _ _).mp hstrue).1
  have h2 : decide (FracEq S) = true := ((Bool.and_eq_true _ _).mp hstrue).2
  have hlt : S.frob < S.mult := of_decide_eq_true h1
  have heq : FracEq S := of_decide_eq_true h2
  exact ⟨S, hSg, hlt, heq, isTwoThree_of_frob_lt_mult_of_fracEq S hSg hlt heq⟩

/-- Negation of the paper's literal "equality only for `⟨2,3⟩`" sentence:
there are 66 equality rows with `F > m` in the census. -/
theorem not_fractional_equality_only_two_three :
    ¬ (∀ S : NS, S.genus ≤ 13 → FracEq S → IsTwoThree S) := by
  intro h
  rcases exists_census_fracEq_frob_gt_mult with ⟨S, hg, hgt, heq⟩
  have h2 := h S hg heq
  rcases h2 with ⟨hm, hc, _, _⟩
  have hf := frob_eq_conductor_sub_one S
  omega

/-! ## The two census propositions -/

/-- `prop:genus-census`: all 2,413 semigroups of genus at most 13 satisfy
`e+g ≥ 2m-1`; equality holds for 468 of them, exactly for those with
`F ≤ 2m-1` and `max P ≤ 2m-1`; the minimum slack for `q ≥ 3` is 1
(exactly 135 rows have `q ≥ 3` and slack 1); and 1,750 semigroups have a
minimal generator at least `2m`. -/
theorem prop_genus_census :
    censusNSList.length = 2413 ∧
    (∀ S : NS, S.genus ≤ 13 → 2 * S.mult - 1 ≤ S.embeddingDim + S.genus) ∧
    censusNSList.countP
      (fun S => decide (S.embeddingDim + S.genus = 2 * S.mult - 1)) = 468 ∧
    (∀ S : NS, S.genus ≤ 13 →
      (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
        S.frob ≤ 2 * S.mult - 1 ∧
          ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1)) ∧
    censusNSList.countP
      (fun S => decide (S.frob ≤ 2 * S.mult - 1 ∧
        ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1)) = 468 ∧
    (∀ S : NS, S.genus ≤ 13 → 3 ≤ S.q →
      2 * S.mult ≤ S.embeddingDim + S.genus) ∧
    censusNSList.countP
      (fun S => decide (3 ≤ S.q) &&
        decide (S.embeddingDim + S.genus = 2 * S.mult)) = 135 ∧
    (∃ S : NS, S.genus ≤ 13 ∧ 3 ≤ S.q ∧
      S.embeddingDim + S.genus = 2 * S.mult) ∧
    censusNSList.countP
      (fun S => decide (∃ x ∈ S.primitives, 2 * S.mult ≤ x)) = 1750 := by
  refine ⟨censusNSList_length, fun S hg => univ_bound_of_genus_le S hg,
    census_count_eq, fun S hg => eq_iff_crit_of_genus_le S hg,
    census_count_crit, fun S hg hq => qGe3_slack_ge_one S hg hq,
    census_count_qGe3SlackEq1, exists_census_qGe3_slack_eq_one,
    census_count_genGe2m⟩

/-- `prop:source-fractional-census` (corrected equality clause):
over the genus-≤-13 census, the cross-multiplied fractional inequality
`(g-1)(e-1) ≥ (m-2)e` holds for all 2,400 rows with `F > m`, fails for all
12 rows with `F < m` and `m ≥ 3`, and has 67 equality rows in total:
66 with `F > m` and the unique row with `F < m` is the ordinary
multiplicity-two semigroup `⟨2,3⟩` (`m=2, c=2, e=2, g=1`).
The paper's literal clause that equality holds only for `⟨2,3⟩` is false;
its negation is `not_fractional_equality_only_two_three`. -/
theorem prop_source_fractional_census :
    censusNSList.countP (fun S => decide (S.mult < S.frob)) = 2400 ∧
    (∀ S : NS, S.genus ≤ 13 → S.mult < S.frob → FracIneq S) ∧
    censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (3 ≤ S.mult)) = 12 ∧
    (∀ S : NS, S.genus ≤ 13 → S.frob < S.mult → 3 ≤ S.mult → ¬ FracIneq S) ∧
    censusNSList.countP (fun S => decide (FracEq S)) = 67 ∧
    censusNSList.countP
      (fun S => decide (S.mult < S.frob) && decide (FracEq S)) = 66 ∧
    censusNSList.countP
      (fun S => decide (S.frob < S.mult) && decide (FracEq S)) = 1 ∧
    (∀ S : NS, S.genus ≤ 13 → S.frob < S.mult → FracEq S → IsTwoThree S) ∧
    (∀ S : NS, S.genus ≤ 13 → S.frob < S.mult → FracEq S →
      S = NS.ordinaryNS 2 (by norm_num)) ∧
    (∃ S : NS, S.genus ≤ 13 ∧ S.frob < S.mult ∧ FracEq S ∧
      S = NS.ordinaryNS 2 (by norm_num)) ∧
    censusNSList.countP (fun S => decide (S.frob = S.mult)) = 0 ∧
    censusNSList.countP (fun S => decide (¬ FracIneq S)) = 12 ∧
    ¬ (∀ S : NS, S.genus ≤ 13 → FracEq S → IsTwoThree S) := by
  refine ⟨census_count_fracGtM, fun S hg hgt => fracIneq_of_frob_gt_mult S hg hgt,
    census_count_fracLtMMge3,
    fun S hg hlt hm3 => not_fracIneq_of_frob_lt_mult S hg hlt hm3,
    census_count_fracEq, census_count_fracEqGtM, census_count_fracEqLtM,
    fun S hg hlt heq => isTwoThree_of_frob_lt_mult_of_fracEq S hg hlt heq,
    fun S hg hlt heq => isTwoThree_eq_ordinaryNS S
      (isTwoThree_of_frob_lt_mult_of_fracEq S hg hlt heq),
    ?_, census_count_frobEqM, census_count_fracFail,
    not_fractional_equality_only_two_three⟩
  rcases exists_census_fracEq_frob_lt_mult with ⟨S, hg, hlt, heq, ht⟩
  exact ⟨S, hg, hlt, heq, isTwoThree_eq_ordinaryNS S ht⟩

end NumericalSemigroup.Paper31.Census
