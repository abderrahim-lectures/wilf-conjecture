import Mathlib

/-!
# Exact Boolean-table check of the pairwise level-capacity strengthening

For q = 8,...,12 and n = 2,...,q, enumerate every Boolean activation table of
the normalized band system and check the pairwise capacity inequality (C):

  beta_{u,r} + beta_{v,s} - 1 + sum_{j = r+s}^{min(q,u+v-2)} beta_{j,r+s}
    <= B_{r+s},   B_t = C(n+t-2,t),

for all positive source entries.  The computation is exact Nat/Int arithmetic
by `native_decide`.  It records that no negative-gap Boolean table survives (C)
for q <= 10, and that the first surviving negative-gap table is at q=11, n=4.
-/

namespace KeyLemmaBoolean

def B (n r : Nat) : Nat := Nat.choose (n + r - 2) r

/-- All nondecreasing activation sequences for degrees 2,...,q.  The value
`q+1` represents infinity (no active width). -/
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

/-- Nonzero `beta` entries `(j, r, value)` of a Boolean activation table. -/
def entries (q n : Nat) (path : List Nat) : List (Nat × Nat × Nat) :=
  ((List.range (q + 1)).filter (fun r => 2 ≤ r)).filterMap (fun r =>
    let a := path.getD (r - 2) (q + 1)
    if a ≤ q - r + 1 then some (r + a - 1, r, B n r) else none)

def val (q n : Nat) (path : List Nat) : Int :=
  ((n * (n - 1) * (q - 1) : Nat) : Int) +
    ((entries q n path).map (fun (j, r, v) =>
      ((n : Int) * ((q : Int) - (j : Int)) - (q : Int)) * (v : Int))).sum

def phi (q n : Nat) : Int :=
  -((Nat.choose n 3 : Nat) : Int) -
    (((List.range q).map (fun r =>
      if 4 ≤ r then (Nat.choose (n + r - 2) r : Int) else 0)).sum)

def gap (q n : Nat) (path : List Nat) : Int := val q n path - phi q n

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

/-- For a fixed q and all n=2..q, every negative-gap Boolean activation table
violates the pairwise capacity inequality (C). -/
def checkQ (q : Nat) : Bool :=
  (List.range (q - 1)).all (fun j =>
    let n := j + 2
    (paths q).all (fun path =>
      if gap q n path < 0 then !(capOK q n path) else true))

theorem checked_q8 : checkQ 8 = true := by native_decide
theorem checked_q9 : checkQ 9 = true := by native_decide
theorem checked_q10 : checkQ 10 = true := by native_decide

/-- The first negative-gap Boolean table surviving (C) is at q=11, n=4. -/
theorem first_survivor :
    capOK 11 4 [2, 2, 2, 3, 3, 3, 3, 3, 12, 12] = true ∧
      gap 11 4 [2, 2, 2, 3, 3, 3, 3, 3, 12, 12] = -14 := by native_decide

/-- At q=12 there are also negative-gap Boolean survivors of (C). -/
theorem survivor_q12 :
    capOK 12 4 [2, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13] = true ∧
      gap 12 4 [2, 2, 2, 4, 4, 4, 4, 4, 13, 13, 13] = -16 := by native_decide

/-- Counts of activation tables. -/
theorem path_counts :
    (paths 8).length = 78 ∧ (paths 9).length = 148 ∧
      (paths 10).length = 274 ∧ (paths 11).length = 526 ∧
        (paths 12).length = 988 := by native_decide

end KeyLemmaBoolean

#print axioms KeyLemmaBoolean.checked_q8
#print axioms KeyLemmaBoolean.checked_q9
#print axioms KeyLemmaBoolean.checked_q10
#print axioms KeyLemmaBoolean.survivor_q12
#print axioms KeyLemmaBoolean.first_survivor
#print axioms KeyLemmaBoolean.path_counts
