import Mathlib

/-!
# Exact finite checks for concentrated profiles with `n = 2`

A path records the levels `ℓ 1, ..., ℓ K` of the successive multiples of the
unique non-`m` generator in the first Apéry level. The entries of `steps`
are `false` for a level increment `1` and `true` for increment `2`.
This file checks the arithmetic path theorem for every path with
`8 ≤ q ≤ 12`. The all-depth proof is in `report.md`.
-/

namespace N2Paths

/-- Extend a level sequence by increments one or two. -/
def extend (cur : ℕ) : List Bool → List ℕ
  | [] => [cur]
  | b :: bs => cur :: extend (cur + if b then 2 else 1) bs

/-- The path determined by a list of increments; its first level is `1`. -/
def levels (steps : List Bool) : List ℕ := extend 1 steps

/-- All binary lists of a given length. -/
def bitLists : (n : ℕ) → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitLists n).flatMap (fun s => [false::s, true::s])

/-- `ℓ r`, where the list stores `ℓ 1` at index zero. -/
def lev (p : List ℕ) (r : ℕ) : ℕ := p.getD (r - 1) 0

/-- Every level is at most `q`, and the superadditivity inequality holds. -/
def valid (q : ℕ) (steps : List Bool) : Bool :=
  let p := levels steps
  let K := p.length
  p.all (fun j => decide (j ≤ q)) &&
  (List.range (K + 1)).all (fun r =>
    if 1 ≤ r then
      (List.range (K + 1 - r)).all (fun s =>
        if 1 ≤ s ∧ r + s ≤ K then
          decide (lev p r + lev p s ≤ lev p (r + s) + 1)
        else true)
    else true)

/-- `W₀ - ρ` in the concentrated `n = 2` case. -/
def value (q : ℕ) (steps : List Bool) : ℤ :=
  let p := levels steps
  let K := p.length
  2 * (q : ℤ) - 2 +
    ((List.range (K + 1)).map (fun r =>
      (if 2 ≤ r ∧ r ≤ K then (q : ℤ) - 2 * (lev p r : ℤ) else 0))).sum

/-- Every valid path of terminal index at most `Q` satisfies the path bound. -/
def check (Q : ℕ) : Bool :=
  (List.range (Q + 1)).all (fun q =>
    if 8 ≤ q ∧ q ≤ 12 then
      (List.range (q + 1)).all (fun K =>
        if 1 ≤ K ∧ K ≤ q then
          (bitLists (K - 1)).all (fun steps =>
            if valid q steps then decide (4 - (q : ℤ) ≤ value q steps) else true)
        else true)
    else true)

/-- The finite certificate used in the report, checked by native compilation. -/
theorem check_8_12 : check 12 = true := by native_decide

/-- The path objective without superadditivity has a counterexample at `q=9`.
The displayed levels are `1,3,5,6,7,8,9`, with value `-6 < -5`. -/
def obstructionSteps : List Bool :=
  [true, true, false, false, false, false]

theorem unobstructed_steps_only_counterexample :
    levels obstructionSteps = [1,3,5,6,7,8,9] ∧
    value 9 obstructionSteps = -6 ∧ valid 9 obstructionSteps = false := by
  native_decide

#print axioms check_8_12
#print axioms unobstructed_steps_only_counterexample

end N2Paths
