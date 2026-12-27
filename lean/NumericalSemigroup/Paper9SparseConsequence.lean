import NumericalSemigroup.Paper9Core

/-!
# Paper 9, Section `sec:sparse`: the sparse-range consequence

This module keeps the paper's `thm:sparse` statement as the explicit
predicate `SparseWilfPred` for reference.  The theorem `thm_sparse` itself
and the unconditional-from-`SparseFiniteCheck` corollary
`cor_sparseconsequence` are now proved in `Paper9SparseBridge.lean`,
which does not assume `SparseWilfPred`.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- The sparse-range statement proved in `thm:sparse`, as an explicit
predicate.  It is kept here for comparison; `Paper9SparseBridge.thm_sparse`
proves this statement from `SparseFiniteCheck` and `Paper31.RecKliem`. -/
def SparseWilfPred : Prop :=
  ∀ S : NS, 4 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 3 * S.q - 1 → 0 ≤ S.W

end Paper9
end NumericalSemigroup
