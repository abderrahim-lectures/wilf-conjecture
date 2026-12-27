import NumericalSemigroup.Paper11Core
import NumericalSemigroup.Paper11BandMin
import NumericalSemigroup.Paper11Strict
import NumericalSemigroup.Paper11Concentrated

/-!
# Paper 11: non-theorem remarks and the sharpness example

Paper 11's `ex:sharp7` and remarks `rem:attained`, `rem:bandminreal`,
`rem:pq1`, `rem:correction`, `rem:boundary2q12`, `rem:profile460open` are not
theorem-like results of the coverage contract.  We state the useful ones as
`Prop` definitions (none is assumed, and none is counted as an own theorem in
the coverage table); the numerical values are also checked by
`research/formalization-paper11/verify_arith_11.py`.
-/

open NumericalSemigroup

namespace NumericalSemigroup.Paper11

/-- Paper 11 Example `ex:sharp7`: at `(q,n)=(7,2)` a concentrated depth-7
semigroup with `rho=5` has `W0-rho=-3` and shifted band margin `+1`. -/
def Sharp7Statement : Prop :=
  ∃ S : NS, S.q = 7 ∧ S.rho = 5 ∧ S.p 1 = 2 ∧
    (∀ j : ℕ, 2 ≤ j → S.p j = 0) ∧
    S.Pleft.card = 2 ∧ S.W0 - (S.rho : ℤ) = -3 ∧
    Bq 7 2 = -4 ∧
    S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) *
      (GeneralProfileBands.Lp S : ℤ) - Bq S.q S.Pleft.card = 1

/-- Paper 11 Remark `rem:attained`: at `q=6,n=3` the non-concentrated
profile `(1,2,0,0,0)` reaches the band bound. -/
def AttainedRemarkStatement : Prop :=
  ∃ S : NS, S.q = 6 ∧ S.p 1 = 1 ∧ S.p 2 = 2 ∧
    (∀ j : ℕ, 3 ≤ j → S.p j = 0) ∧ S.Pleft.card = 3 ∧
    S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) *
      (GeneralProfileBands.Lp S : ℤ) = Bq 6 3

/-- Paper 11 Remark `rem:bandminreal`: the displayed values at `(7,2)` and
`(10,3)`, and the open realization question when `L_q(n) < Phi_q(n)`. -/
def BandMinRealRemarkStatement : Prop :=
  Bq 7 2 = -4 ∧ Lq 7 2 = -3 ∧
  Bq 10 3 = -81 ∧ Lq 10 3 = -63 ∧
    FinalConditional.Phi 10 3 = -46

/-- Paper 11 Remark `rem:pq1`: for `p_q=1`, `e=n+1`, and a minimal-depth
counterexample with `q>n+1` satisfies `q alpha_q > n^2-1`. -/
def PQ1RemarkStatement : Prop :=
  ∀ S : NS, S.W < 0 → S.p S.q = 1 →
    S.q > S.Pleft.card + 1 →
    (S.q : ℤ) * (S.alpha S.q : ℤ) > (S.Pleft.card : ℤ) ^ 2 - 1

/-- Paper 11 Remark `rem:profile460open`: the still-open general profile
bound beyond the proved range `q <= 24` for the profile `(4,6,0,...)`. -/
def Profile460Beyond24Question : Prop :=
  ∀ S : NS, 25 ≤ S.q → S.p 1 = 4 → S.p 2 = 6 →
    (∀ j : ℕ, 3 ≤ j → S.p j = 0) →
    Bq S.q 10 ≤ S.W0

end NumericalSemigroup.Paper11
