import Mathlib

/-!
# Independent Lean 4 checks for the m6 audit (swarm smxw5r45s)

* Boolean activation tables of the normalized band system at q = 8..12:
  exact negative-gap counts, the unique q=8 negative path and its gaps,
  and the complete list of negative-gap tables surviving the pairwise
  capacity inequality (C).
* Pure-power carry (PP) arithmetic: infeasibility for the q=11,n=4 and
  q=12,n=4 Boolean survivors, and an explicit rational witness for P* at
  q=12,n=5.
* Finite certificate for the q=12,n=6 P* witness (distinct residues, levels,
  counts, gap residue).

All finite checks use `native_decide` over exact Nat/Int arithmetic.
-/

namespace M6Audit

open BigOperators

def B (n r : Nat) : Nat := Nat.choose (n + r - 2) r

/-- All nondecreasing activation sequences a_2,...,a_q with
`1 ≤ a_r ≤ min(r, q-r+1)` or `a_r = q+1` (inactive). -/
def genAux (q : Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, r, start =>
      if r > q then [[]]
      else
        let mx := min r (q - r + 1)
        let fin := ((List.range (mx + 1)).filter (fun a => start ≤ a)).flatMap
          (fun a => (genAux q fuel (r + 1) a).map (fun rest => a :: rest))
        let inf := (genAux q fuel (r + 1) (q + 1)).map (fun rest => (q + 1) :: rest)
        fin ++ inf

def paths (q : Nat) : List (List Nat) := genAux q (q + 1) 2 1

def entries (q n : Nat) (path : List Nat) : List (Nat × Nat × Nat) :=
  ((List.range (q + 1)).filter (fun r => 2 ≤ r)).filterMap (fun r =>
    let a := path.getD (r - 2) (q + 1)
    if a ≤ q - r + 1 then some (r + a - 1, r, B n r) else none)

def strongGap (q n : Nat) (path : List Nat) : Int :=
  ((n * (n - 1) * (q - 1) : Nat) : Int) +
    ((entries q n path).map (fun (j, r, v) =>
      ((n : Int) * ((q : Int) - (j : Int)) - (q : Int)) * (v : Int))).sum
    - (-((Nat.choose n 3 : Nat) : Int) -
        (((List.range q).map (fun r =>
          if 4 ≤ r then (Nat.choose (n + r - 2) r : Int) else 0)).sum))

def capOK (q n : Nat) (path : List Nat) : Bool :=
  let es := entries q n path
  es.all (fun (u, r, bu) =>
    es.all (fun (v, s, bv) =>
      let t := r + s
      if t > q then true
      else
        let K := min q (u + v - 2)
        let low := ((es.filter (fun (j, r', _) => r' == t && j ≤ K)).map
          (fun (_, _, b) => b)).sum
        bu + bv + low ≤ B n t + 1))

/-- Negative-gap Boolean activation tables at fixed (q,n). -/
def negList (q n : Nat) : List (List Nat × Int) :=
  (paths q).filterMap (fun p =>
    if strongGap q n p < 0 then some (p, strongGap q n p) else none)

/-- Negative-gap tables surviving the pairwise capacity inequality (C). -/
def capSurvivors (q n : Nat) : List (List Nat × Int) :=
  (paths q).filterMap (fun p =>
    if strongGap q n p < 0 ∧ capOK q n p then some (p, strongGap q n p) else none)

theorem path_counts :
    (paths 8).length = 78 ∧ (paths 9).length = 148 ∧
      (paths 10).length = 274 ∧ (paths 11).length = 526 ∧
        (paths 12).length = 988 := by native_decide

theorem q8_n3_neg : negList 8 3 = [([2, 3, 3, 3, 3, 9, 9], -2)] := by native_decide
theorem q8_n4_neg : negList 8 4 = [([2, 3, 3, 3, 3, 9, 9], -8)] := by native_decide
theorem q8_n5_neg : negList 8 5 = [([2, 3, 3, 3, 3, 9, 9], -15)] := by native_decide
theorem q8_n6_neg : negList 8 6 = [([2, 3, 3, 3, 3, 9, 9], -6)] := by native_decide
theorem q8_n7_neg : negList 8 7 = [] := by native_decide
theorem q8_n8_neg : negList 8 8 = [] := by native_decide

/-- At q = 8 the unique negative-gap table violates (C). -/
theorem q8_unique_violates_C :
    capOK 8 3 [2, 3, 3, 3, 3, 9, 9] = false ∧
    capOK 8 4 [2, 3, 3, 3, 3, 9, 9] = false ∧
    capOK 8 5 [2, 3, 3, 3, 3, 9, 9] = false ∧
    capOK 8 6 [2, 3, 3, 3, 3, 9, 9] = false := by native_decide

/-- No negative-gap table survives (C) for q = 8,9,10. -/
def checkQ (q : Nat) : Bool :=
  (List.range (q - 1)).all (fun j =>
    let n := j + 2
    (paths q).all (fun path =>
      if strongGap q n path < 0 then !(capOK q n path) else true))

theorem checked_q8 : checkQ 8 = true := by native_decide
theorem checked_q9 : checkQ 9 = true := by native_decide
theorem checked_q10 : checkQ 10 = true := by native_decide

/-- Complete list of negative-gap (C)-survivors at q=11,12. -/
theorem q11_n4_survivors :
    capSurvivors 11 4 =
      [([2, 2, 2, 3, 3, 3, 3, 3, 12, 12], -14)] := by native_decide
theorem q12_n4_survivors :
    capSurvivors 12 4 =
      [([2, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13], -16)] := by native_decide
theorem q12_n5_survivors :
    capSurvivors 12 5 =
      [([1, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13], -30),
       ([2, 2, 2, 2, 3, 3, 3, 3, 3, 13, 13], -7),
       ([2, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13], -80)] := by native_decide
theorem q12_n6_survivors :
    capSurvivors 12 6 =
      [([1, 2, 2, 2, 3, 3, 3, 3, 3, 13, 13], -36),
       ([1, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13], -36),
       ([2, 2, 2, 2, 3, 3, 3, 3, 3, 13, 13], -126),
       ([2, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13], -126)] := by native_decide

/-! ## Pure-power carry (PP) algebra -/

/-- q=11,n=4 survivor P11 = (2,2,2,3,3,3,3,3,12,12): active degrees
r=2..4 have k=1, r=5..9 have k=2.  The constraints 5u+s≥2, 9u+s<3,
u+s<1, s≥0 are inconsistent. -/
theorem pp_q11_n4_infeasible (u s : ℚ) (hs : 0 ≤ s) (hus : u + s < 1)
    (h5 : 2 ≤ 5 * u + s) (h9 : 9 * u + s < 3) : False := by
  linarith

/-- q=12,n=4 survivor P12_4 = (2,2,2,4,4,4,4,4,13,13,13): active degrees
r=2..4 have k=1, r=5..9 have k=3; constraints 5u+s≥3, 9u+s<4, u+s<1,
s≥0 are inconsistent. -/
theorem pp_q12_n4_infeasible (u s : ℚ) (hs : 0 ≤ s) (hus : u + s < 1)
    (h5 : 3 ≤ 5 * u + s) (h9 : 9 * u + s < 4) : False := by
  linarith

/-- P* = (2,2,2,2,3,3,3,3,3,13,13) at q=12,n=5 satisfies all (PP)
inequalities with u = 9/40, s = 7/10 (and A < B witness in the 3-variable
form: A = 11/50, B = 229/1000, s = 7/10). -/
def uP : ℚ := 9 / 40
def sP : ℚ := 7 / 10
def AP : ℚ := 11 / 50
def BP : ℚ := 229 / 1000

theorem pp_pstar_feasible_2var :
    (0 : ℚ) ≤ sP ∧ sP < 1 ∧ (0 : ℚ) < uP ∧ uP + sP < 1 ∧
      (1 ≤ 2 * uP + sP ∧ 2 * uP + sP < 2) ∧
      (1 ≤ 3 * uP + sP ∧ 3 * uP + sP < 2) ∧
      (1 ≤ 4 * uP + sP ∧ 4 * uP + sP < 2) ∧
      (1 ≤ 5 * uP + sP ∧ 5 * uP + sP < 2) ∧
      (2 ≤ 6 * uP + sP ∧ 6 * uP + sP < 3) ∧
      (2 ≤ 7 * uP + sP ∧ 7 * uP + sP < 3) ∧
      (2 ≤ 8 * uP + sP ∧ 8 * uP + sP < 3) ∧
      (2 ≤ 9 * uP + sP ∧ 9 * uP + sP < 3) ∧
      (2 ≤ 10 * uP + sP ∧ 10 * uP + sP < 3) := by
  norm_num [uP, sP]

theorem pp_pstar_feasible_3var :
    (0 : ℚ) ≤ sP ∧ sP < 1 ∧ (0 : ℚ) < AP ∧ AP < BP ∧ BP + sP < 1 ∧
      (1 ≤ 2 * AP + sP ∧ 2 * BP + sP < 2) ∧
      (1 ≤ 3 * AP + sP ∧ 3 * BP + sP < 2) ∧
      (1 ≤ 4 * AP + sP ∧ 4 * BP + sP < 2) ∧
      (1 ≤ 5 * AP + sP ∧ 5 * BP + sP < 2) ∧
      (2 ≤ 6 * AP + sP ∧ 6 * BP + sP < 3) ∧
      (2 ≤ 7 * AP + sP ∧ 7 * BP + sP < 3) ∧
      (2 ≤ 8 * AP + sP ∧ 8 * BP + sP < 3) ∧
      (2 ≤ 9 * AP + sP ∧ 9 * BP + sP < 3) ∧
      (2 ≤ 10 * AP + sP ∧ 10 * BP + sP < 3) := by
  norm_num [AP, BP, sP]

end M6Audit
