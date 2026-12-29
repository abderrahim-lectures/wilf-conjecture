import Mathlib

/-!
# Finite input predicates and closed witnesses for Paper 16

This file deliberately separates executable finite data from the numerical-
semigroup semantics.  `KunzRow` is the input predicate for the Python
certificates.  A separate bridge theorem must construct
`NumericalSemigroup.NS` from such a row and identify its Apéry poset and
invariants; no such semantic bridge is silently assumed here.

The closed depth-two witnesses are checked by kernel `decide`, not by
`native_decide`.  There are no proof holes or new axioms.
-/

namespace NumericalSemigroup
namespace Paper16
namespace Finite

/-- A list `x = [x_1, ..., x_{m-1}]` satisfying the Kunz inequalities and
with entries in `[1,q]`.  The bounded quantifiers make this decidable. -/
def KunzRow (m q : ℕ) (x : List ℕ) : Prop :=
  x.length = m - 1 ∧
    (∀ v ∈ x, 1 ≤ v ∧ v ≤ q) ∧
    ∀ a ∈ List.range m, ∀ b ∈ List.range m, 1 ≤ a → a ≤ b →
      if a + b < m then
        x.getD (a + b - 1) 0 ≤ x.getD (a - 1) 0 + x.getD (b - 1) 0
      else if m < a + b then
        x.getD (a + b - m - 1) 0 ≤ x.getD (a - 1) 0 + x.getD (b - 1) 0 + 1
      else
        True

/-- The depth-two vector indexed by `1, ..., N+rho`, with `x_i=2` precisely
on `[1,N] \ U`. -/
def q2Vector (N rho : ℕ) (U : Finset ℕ) : List ℕ :=
  (List.range (N + rho)).map fun i =>
    let a := i + 1
    if a ≤ N ∧ a ∉ U then 2 else 1

@[simp] theorem q2Vector_length (N rho : ℕ) (U : Finset ℕ) :
    (q2Vector N rho U).length = N + rho := by
  simp [q2Vector]

/-- The parameter restriction `U ⊆ {1,...,N-1}` used by the dictionary. -/
def Q2Parameters (N _rho : ℕ) (U : Finset ℕ) : Prop :=
  ∀ u ∈ U, 1 ≤ u ∧ u < N

/-- The complement `V = [1,N] \ U`. -/
def q2V (N : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun a => a ∉ U

/-- The unordered sumset `U+U`, represented without repetition. -/
def q2Sumset (U : Finset ℕ) : Finset ℕ :=
  (U.product U).image fun p => p.1 + p.2

/-- `α = |V ∩ (U+U)|`. -/
def q2Alpha (N : ℕ) (U : Finset ℕ) : ℕ :=
  ((q2V N U) ∩ (q2Sumset U)).card

/-- `T = # {(u,v) ∈ U×U : u+v ∈ V}` (ordered pairs). -/
def q2T (N : ℕ) (U : Finset ℕ) : ℕ :=
  ((U.product U).filter fun p => p.1 + p.2 ∈ q2V N U).card

/-- The integer `G` for which `W_0 + μhat = 2*rho - G`. -/
def q2G (N : ℕ) (U : Finset ℕ) : ℤ :=
  (q2T N U : ℤ) + 2 * (q2Alpha N U : ℤ) -
    ((U.card * U.card + U.card + N - 1 : ℕ) : ℤ)

/-- The Kunz vector of the `m=33` counterexample is valid binary data. -/
theorem kunz_c1_witness : KunzRow 33 2 (q2Vector 32 0 {4, 5, 7, 13, 15, 16}) := by
  unfold KunzRow q2Vector
  decide

/-- Its depth-two defect is `G=1`, hence the margin at `rho=0` is `-1`. -/
theorem q2G_c1_witness : q2G 32 {4, 5, 7, 13, 15, 16} = 1 := by
  decide

/-- The first strong-equality witness has `G=0`. -/
theorem q2G_equality_witness :
    q2G 30 {2, 3, 7, 8, 12, 13, 15} = 0 := by
  decide

/-- The second `N=30` strong-equality witness also has `G=0`. -/
theorem q2G_equality_witness_reflected :
    q2G 30 {1, 4, 6, 9, 11, 14, 15} = 0 := by
  decide

#print axioms kunz_c1_witness
#print axioms q2G_c1_witness
#print axioms q2G_equality_witness
#print axioms q2G_equality_witness_reflected

end Finite
end Paper16
end NumericalSemigroup
