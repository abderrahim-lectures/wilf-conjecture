import NumericalSemigroup.Paper5Witnesses
import NumericalSemigroup.Depth5Formal

/-!
# Bridge for `prop:d5strong`

`Paper5Witnesses.PropD5Strong.prop_d5strong` states the strong-form failure
at depth five using the integer polynomial `Depth5Formal.Phi5Int`.  This
short module rewrites the bound as `FinalConditional.Phi 5 n`, the uniform
`Phi_q` used everywhere else in the Paper 5 formalization.
-/

open NumericalSemigroup

namespace NumericalSemigroup.PropD5Strong

/-- Paper `prop:d5strong` with the uniform `FinalConditional.Phi` and the
literal profile `(1,n-1,0,0)`. -/
theorem prop_d5strong_paper (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : NS, S.q = 5 ∧ S.p 1 = 1 ∧ S.p 2 = n - 1 ∧
      S.p 3 = 0 ∧ S.p 4 = 0 ∧ S.Pleft.card = n ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi 5 n := by
  obtain ⟨S, hq, hcard, hp1, hp2, hp3, hp4, hlt⟩ := prop_d5strong n hn
  refine ⟨S, hq, hp1, hp2, hp3, hp4, hcard, ?_⟩
  rw [Depth5Formal.Phi5Int_eq_FinalConditional n]
  linarith

end NumericalSemigroup.PropD5Strong
