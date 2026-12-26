import NumericalSemigroup.Paper6Q8LP
import NumericalSemigroup.Paper6Q8Cells

/-!
# Paper 6: Farey cell coverage for the `Paper6Q8` predicate

We bridge the exact `Nat`-encoded 36-cell list `Q8LP.cells36` of
`Paper6Q8Cells.lean` (which carries the kernel-checked floor/ceil
invariance statements and the coverage theorem `exists_cell_cells36`) to
the rational cell structure `Paper6Q8.Cell` used in `Paper6Q8LP.lean`.
-/

open scoped BigOperators

namespace Paper6Q8

/-- Map a `Q8LP.Cell` (natural endpoints and midpoint) to the rational cell
structure used by `Paper6Q8.Q8Feasible`; the right endpoint is `upper`. -/
def ofQ8Cell (c : Q8LP.Cell) : Paper6Q8.Cell :=
  { lam := c.lam, mu := c.upper, eps := c.extra, isOpen := c.isOpen }

/-- The 36 rational cells of `Paper6Q8.cells` are exactly the images of the
36 `Nat`-encoded cells of `Q8LP.cells36`, in the same order. -/
lemma cells_map_eq : Q8LP.cells36.map ofQ8Cell = cells := by
  unfold Q8LP.cells36 Q8LP.breakpointsN cells
  simp only [Q8LP.cellsFromN, List.map_cons, List.map_nil, ofQ8Cell,
    Q8LP.mkPointN, Q8LP.mkOpenN, Q8LP.Cell.lam, Q8LP.Cell.upper,
    Q8LP.Cell.extra]
  norm_num

/-- Containment of `α` in a rational cell (used in the semantic reduction). -/
def CellContains (c : Cell) (α : ℚ) : Prop :=
  if c.isOpen then c.lam < α ∧ α < c.mu else α = c.lam

/-- Every `c ∈ Q8LP.cells36` maps to a cell of `Paper6Q8.cells`. -/
lemma ofQ8Cell_mem_cells {c : Q8LP.Cell} (hc : c ∈ Q8LP.cells36) :
    ofQ8Cell c ∈ cells := by
  rw [← cells_map_eq]
  exact List.mem_map.mpr ⟨c, hc, rfl⟩

/-- Containment transfers through the cell map. -/
lemma cellContains_ofQ8Cell {c : Q8LP.Cell} {α : ℚ}
    (h : Q8LP.CellContains c α) : CellContains (ofQ8Cell c) α := by
  unfold Q8LP.CellContains CellContains ofQ8Cell at *
  cases hio : c.isOpen <;> simp [hio] at h ⊢
  · exact h
  · exact h

/-- **Cell coverage for `Paper6Q8.cells`**: every `α ∈ [0,1)` lies in one of
the 36 cells. -/
lemma exists_cell_contains {α : ℚ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ c ∈ cells, CellContains c α := by
  obtain ⟨c, hc, hcont⟩ := Q8LP.exists_cell_cells36 h0 h1
  exact ⟨ofQ8Cell c, ofQ8Cell_mem_cells hc, cellContains_ofQ8Cell hcont⟩

end Paper6Q8
