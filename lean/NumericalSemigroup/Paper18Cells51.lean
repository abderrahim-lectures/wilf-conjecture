import NumericalSemigroup.Paper18Core

/-!
# Paper 18: the 51 residual depth-nine cells

`cells51` is the exact residual support-`{1,2}` cell list of
`research/depth9-all-profiles/residual51.json`.  The theorem `cor_51cells`
is conditional on the explicit finite certificate `Residual51Certificate`,
whose truth is checked by `verify_cells51.py` using the 48 witnesses in
`research/corrected-general-q10/realizability/data/residual51_witnesses.json`
and the three top-fill witnesses of
`research/realisability-additive/verify_topfill_witnesses.py`.
-/

set_option linter.unusedVariables false
open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.Paper18Cells51

/-- One residual depth-nine support-`{1,2}` cell: profile `(p1,p2,0^6)` and a
Farey cell `[lam,mu]` (closed) or `(lam,mu)` (open) with denominators dividing
the coordinates below. -/
structure Cell9 where
  p1 : ℕ
  p2 : ℕ
  lamN : ℕ
  lamD : ℕ
  muN : ℕ
  muD : ℕ
  op : Bool
deriving DecidableEq, Repr

/-- The exact 51 residual cells. -/
def cells51 : List Cell9 := [
  ⟨6, 1, 0, 1, 1, 8, true⟩,
  ⟨5, 1, 0, 1, 1, 8, true⟩,
  ⟨5, 1, 0, 1, 0, 1, false⟩,
  ⟨6, 1, 0, 1, 0, 1, false⟩,
  ⟨4, 1, 0, 1, 1, 8, true⟩,
  ⟨4, 2, 0, 1, 1, 8, true⟩,
  ⟨5, 1, 1, 8, 1, 8, false⟩,
  ⟨5, 1, 1, 8, 1, 7, true⟩,
  ⟨4, 1, 0, 1, 0, 1, false⟩,
  ⟨5, 2, 0, 1, 1, 8, true⟩,
  ⟨4, 1, 1, 8, 1, 8, false⟩,
  ⟨4, 1, 1, 8, 1, 7, true⟩,
  ⟨3, 2, 0, 1, 1, 8, true⟩,
  ⟨4, 1, 1, 7, 1, 7, false⟩,
  ⟨4, 1, 1, 7, 1, 6, true⟩,
  ⟨4, 1, 1, 6, 1, 6, false⟩,
  ⟨4, 1, 1, 6, 1, 5, true⟩,
  ⟨3, 1, 0, 1, 1, 8, true⟩,
  ⟨4, 1, 1, 5, 1, 5, false⟩,
  ⟨4, 1, 1, 5, 1, 4, true⟩,
  ⟨3, 1, 1, 8, 1, 8, false⟩,
  ⟨3, 1, 1, 8, 1, 7, true⟩,
  ⟨3, 1, 1, 7, 1, 7, false⟩,
  ⟨3, 1, 0, 1, 0, 1, false⟩,
  ⟨3, 1, 1, 7, 1, 6, true⟩,
  ⟨2, 2, 0, 1, 1, 8, true⟩,
  ⟨3, 1, 1, 6, 1, 6, false⟩,
  ⟨3, 1, 1, 6, 1, 5, true⟩,
  ⟨3, 2, 1, 8, 1, 8, false⟩,
  ⟨3, 2, 1, 8, 1, 7, true⟩,
  ⟨3, 1, 1, 5, 1, 5, false⟩,
  ⟨3, 1, 1, 5, 1, 4, true⟩,
  ⟨3, 1, 1, 4, 2, 7, true⟩,
  ⟨3, 2, 1, 7, 1, 7, false⟩,
  ⟨3, 2, 1, 7, 1, 6, true⟩,
  ⟨3, 1, 1, 4, 1, 4, false⟩,
  ⟨2, 2, 1, 8, 1, 8, false⟩,
  ⟨2, 1, 0, 1, 1, 8, true⟩,
  ⟨2, 1, 1, 8, 1, 8, false⟩,
  ⟨2, 1, 1, 8, 1, 7, true⟩,
  ⟨2, 1, 1, 7, 1, 7, false⟩,
  ⟨2, 1, 1, 7, 1, 6, true⟩,
  ⟨2, 1, 1, 6, 1, 6, false⟩,
  ⟨2, 1, 1, 6, 1, 5, true⟩,
  ⟨2, 1, 1, 4, 2, 7, true⟩,
  ⟨2, 1, 1, 5, 1, 5, false⟩,
  ⟨2, 1, 1, 5, 1, 4, true⟩,
  ⟨2, 1, 2, 7, 2, 7, false⟩,
  ⟨2, 1, 2, 7, 1, 3, true⟩,
  ⟨2, 1, 1, 4, 1, 4, false⟩,
  ⟨2, 1, 0, 1, 0, 1, false⟩,
]

/-- Membership of `rho/m` in the cell described by `c`. -/
def CellMatch (c : Cell9) (rho m : ℕ) : Prop :=
  0 < c.lamD ∧ 0 < c.muD ∧
  if c.op then
    c.lamN * m < rho * c.lamD ∧ rho * c.muD < c.muN * m
  else
    c.lamN * m = rho * c.lamD ∧ c.muN * m = rho * c.muD

/-- Support-`{1,2}` profile `(p1,p2,0^6)` at depth nine. -/
def IsSupport12At9 (S : NS) (p1 p2 : ℕ) : Prop :=
  S.q = 9 ∧ S.p 1 = p1 ∧ S.p 2 = p2 ∧
    ∀ j : ℕ, 3 ≤ j → j < 9 → S.p j = 0

/-- Every listed cell has a semigroup witness with matching profile and
Farey cell. -/
def Residual51Realised : Prop :=
  ∀ c ∈ cells51, ∃ S : NS, IsSupport12At9 S c.p1 c.p2 ∧
    CellMatch c S.rho S.mult

/-- Exact finite certificate for `cor:51cells`. -/
def Residual51Certificate : Prop :=
  cells51.length = 51 ∧ cells51.Nodup ∧ Residual51Realised

/-- **Paper 18 `cor:51cells`**. -/
theorem cor_51cells (h : Residual51Certificate) :
    cells51.length = 51 ∧
    ∀ c ∈ cells51, ∃ S : NS, IsSupport12At9 S c.p1 c.p2 ∧
      CellMatch c S.rho S.mult := by
  exact ⟨h.1, h.2.2⟩

end NumericalSemigroup.Paper18Cells51
