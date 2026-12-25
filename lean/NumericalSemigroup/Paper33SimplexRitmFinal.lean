import NumericalSemigroup.Paper33SimplexRitm
import NumericalSemigroup.Paper33FivePow

/-!
# Paper 33 — `thm:ritmsimplices` with the `FivePowNoSolution` bridge discharged

`Paper33SimplexRitm.thm_ritmsimplices` carries the arithmetic bridge
`FivePowNoSolution` for the `Y_d` clause.  `Paper33FivePow.fivePowNoSolution_prop`
proves that bridge unconditionally, so this wrapper states the paper theorem
with only the two finite residue-search bridges
(`SimplexSmallNonInjective`, `SimplexWindowNonInjective`) remaining explicit.
-/

namespace NumericalSemigroup.Paper33

/-- Paper 33, Theorem `thm:ritmsimplices`, with the `FivePowNoSolution`
arithmetic bridge discharged unconditionally.  The two remaining explicit
bridges are the finite exact residue searches `SimplexSmallNonInjective`
(d = 2,3,4,5 at m_d) and `SimplexWindowNonInjective` (d = 3,4,5 at m_d+1),
checked by `research/formalization-paper33/verify_simplex33.py`. -/
theorem thm_ritmsimplices_unconditional
    (hSmall : SimplexSmallNonInjective) (hWindow : SimplexWindowNonInjective) :
    (∀ D : ℕ, 2 ≤ D → ∀ M : ℕ, simplexCard D ≤ M →
      RitmHolds (simplex D) M) ∧
    (∀ d : ℕ, Odd d → 3 ≤ d → ∀ M : ℕ, (Yd (d + 1)).card ≤ M →
      RitmHolds (Yd (d + 1)) M) :=
  thm_ritmsimplices hSmall hWindow fivePowNoSolution_prop

#print axioms NumericalSemigroup.Paper33.thm_ritmsimplices_unconditional

end NumericalSemigroup.Paper33
