import Mathlib
import NumericalSemigroup.Q6CheckerCore

/-!
# Bridge: `nchoose` agrees with `Nat.choose`

`Q6CheckerCore` replaces `Nat.choose` by the core-only recursive function
`nchoose` with identical recursion equations, so that the certificate
checker and data compile without importing Mathlib.  This file proves that
`nchoose` is pointwise equal to `Nat.choose` for all arguments.
-/

namespace GeneralProfilesQ6

/-- `nchoose n k = Nat.choose n k` for all `n, k`. -/
theorem nchoose_eq_natChoose : ∀ n k : Nat, nchoose n k = Nat.choose n k
  | 0, 0 => rfl
  | n + 1, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, k + 1 => by
      show nchoose n k + nchoose n (k + 1) =
        Nat.choose n k + Nat.choose n (k + 1)
      rw [nchoose_eq_natChoose n k, nchoose_eq_natChoose n (k + 1)]

/-- The core-only capacity factor agrees with the version using `Nat.choose`. -/
theorem capFactor_eq_natChoose (b c : Nat) :
    capFactor b c =
      (if c = 0 then 1 else if b = 0 then 0 else Nat.choose (b + c - 1) c) := by
  unfold capFactor
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hb : b = 0
    · simp [hc, hb]
    · simp [hc, hb, nchoose_eq_natChoose]

end GeneralProfilesQ6
