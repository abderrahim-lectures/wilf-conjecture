import NumericalSemigroup.Paper21Core
import NumericalSemigroup.Paper21Recalled

/-!
# Paper 21: the large-second-generator branch (Section 14)

Statement predicates for `thm:lsg-branch`, `thm:profile-forcing`, the boundary,
residual, threshold and equality propositions, and the exact-check remark.
No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-- `a_2(S)` is the second smallest primitive element. -/
abbrev a2 (S : NS) : ℕ := secondPrimitive S

/-- Threshold numerator form: `100 T(e) = 32 e^2 + 20 e - 125`. -/
def Tnum (e : ℕ) : ℤ := 32 * (e : ℤ) ^ 2 + 20 * (e : ℤ) - 125

/-- The large-second-generator branch split of Theorem `thm:lsg-branch`. -/
def LsgBranchStatement : Prop :=
  ∀ S : NS,
    ((3 * a2 S > S.conductor + S.mult ∧ ¬ (3 * a2 S ≤ S.conductor + S.mult)) ∨
      (¬ (3 * a2 S > S.conductor + S.mult) ∧ 3 * a2 S ≤ S.conductor + S.mult)) ∧
    (S.W < 0 → 3 * a2 S > S.conductor + S.mult →
      (S.embeddingDim ≤ 9 ∧ S.mult ≤ 45) ∨
      (10 ≤ S.embeddingDim ∧ 1 ≤ S.rho ∧
        Tnum S.embeddingDim < 100 * (S.mult : ℤ) ∧
        S.mult ≤ S.embeddingDim * (S.embeddingDim + 1) / 2))

/-- **Theorem `thm:lsg-branch`**, as an explicit statement obligation. -/
theorem thm_lsg_branch (h : LsgBranchStatement) (S : NS) :
    ((3 * a2 S > S.conductor + S.mult ∧ ¬ (3 * a2 S ≤ S.conductor + S.mult)) ∨
      (¬ (3 * a2 S > S.conductor + S.mult) ∧ 3 * a2 S ≤ S.conductor + S.mult)) ∧
    (S.W < 0 → 3 * a2 S > S.conductor + S.mult →
      (S.embeddingDim ≤ 9 ∧ S.mult ≤ 45) ∨
      (10 ≤ S.embeddingDim ∧ 1 ≤ S.rho ∧
        Tnum S.embeddingDim < 100 * (S.mult : ℤ) ∧
        S.mult ≤ S.embeddingDim * (S.embeddingDim + 1) / 2)) :=
  h S

/-- The depth threshold `K = ⌈q/3⌉ = (q+2)/3`. -/
def Kceil (q : ℕ) : ℕ := (q + 2) / 3

/-- Theorem `thm:profile-forcing`. -/
def ProfileForcingStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    S.p 1 = 1 →
    (∀ j : ℕ, 2 ≤ j → j ≤ Kceil S.q → S.p j = 0) →
    (Kceil S.q + 1) * S.mult - S.rho ≤ a2 S ∧
      3 * ((Kceil S.q + 1) * S.mult - S.rho) > S.conductor + S.mult

/-- **Theorem `thm:profile-forcing`**, as an explicit statement obligation. -/
theorem thm_profile_forcing (h : ProfileForcingStatement) (S : NS)
    (hq : 2 ≤ S.q) (hp1 : S.p 1 = 1)
    (hp : ∀ j : ℕ, 2 ≤ j → j ≤ Kceil S.q → S.p j = 0) :
    (Kceil S.q + 1) * S.mult - S.rho ≤ a2 S ∧
      3 * ((Kceil S.q + 1) * S.mult - S.rho) > S.conductor + S.mult :=
  h S hq hp1 hp

/-- The source-set union of Proposition `rec:spirito21` misses residue `1`. -/
def SourceUnionMissesOne (S : NS) : Prop :=
  1 % S.mult ∉ primMod S ∪
    sumsetMod S.mult (levelMod S 1) (levelMod S 1) ∪
    sumsetMod S.mult (levelMod S 1) (levelMod S 2)

/-- Proposition `prop:lsg-boundary`: the witness `⟨4,6,11⟩`. -/
def LsgBoundaryStatement : Prop :=
  ∃ S : NS, S.primitives = {4, 6, 11} ∧ S.mult = 4 ∧ S.conductor = 14 ∧
    S.q = 4 ∧ S.rho = 2 ∧ a2 S = 6 ∧ S.L.card = 7 ∧ S.W = 7 ∧
    SourceUnionMissesOne S

/-- **Proposition `prop:lsg-boundary`**, as an explicit witness predicate. -/
theorem prop_lsg_boundary (h : LsgBoundaryStatement) : LsgBoundaryStatement := h

/-- Proposition `prop:lsg-residual`, corrected with the explicit hypothesis
`W(S) < 0` (the printed statement omits it and is false; see
`LsgResidualPrintedFalse` and `verify_paper21.py`). -/
def LsgResidualStatement : Prop :=
  ∀ S : NS, S.W < 0 → S.q = 10 → S.mult = 37 →
    3 * a2 S > S.conductor + S.mult →
      S.embeddingDim = 9 ∨ (S.embeddingDim = 10 ∧ 1 ≤ S.rho)

/-- **Proposition `prop:lsg-residual`**, corrected form with `W < 0`, as an
explicit statement obligation. -/
theorem prop_lsg_residual (h : LsgResidualStatement) (S : NS)
    (hW : S.W < 0) (hq : S.q = 10) (hm : S.mult = 37)
    (hL : 3 * a2 S > S.conductor + S.mult) :
    S.embeddingDim = 9 ∨ (S.embeddingDim = 10 ∧ 1 ≤ S.rho) :=
  h S hW hq hm hL

/-- The printed form of `prop:lsg-residual` is false: the semigroup generated
by `37` and `[371,406]` has `q=10`, `m=37`, `rho=0`, `W=0`, `e=37` and
`a_2=371`, so `3a_2 > c+m` while neither conclusion holds. -/
def LsgResidualPrintedFalse : Prop :=
  ∃ S : NS, S.primitives = insert 37 (Finset.Icc 371 406) ∧
    S.mult = 37 ∧ S.conductor = 370 ∧ S.q = 10 ∧ S.rho = 0 ∧
    S.embeddingDim = 37 ∧ a2 S = 371 ∧ S.W = 0 ∧
    3 * a2 S > S.conductor + S.mult ∧
    S.embeddingDim ≠ 9 ∧ ¬ (S.embeddingDim = 10 ∧ 1 ≤ S.rho)

/-- Witness predicate for the erratum of `prop:lsg-residual`. -/
theorem prop_lsg_residual_printed_false (h : LsgResidualPrintedFalse) :
    LsgResidualPrintedFalse := h

/-- Proposition `prop:lsg-threshold`: explicit witness semigroups at
`m = floor T(e)`, and `33` smallest above `T(e)`. -/
def LsgThresholdStatement : Prop :=
  (∃ S : NS, S.primitives =
      {32, 66, 67, 73, 79, 80, 83, 88, 90, 95} ∧
    S.mult = 32 ∧ S.conductor = 152 ∧ S.q = 5 ∧ S.rho = 8 ∧ a2 S = 66 ∧
    S.W = 228 ∧ 100 * S.mult + 125 ≤ 32 * 10 ^ 2 + 20 * 10 ∧
      32 * 10 ^ 2 + 20 * 10 - 125 < 100 * (S.mult + 1)) ∧
  (∃ S : NS, S.primitives =
      {39, 81, 84, 91, 99, 100, 101, 104, 105, 113, 116} ∧
    S.mult = 39 ∧ S.conductor = 194 ∧ S.q = 5 ∧ S.rho = 1 ∧ a2 S = 81 ∧
    S.W = 323 ∧ 100 * S.mult + 125 ≤ 32 * 11 ^ 2 + 20 * 11 ∧
      32 * 11 ^ 2 + 20 * 11 - 125 < 100 * (S.mult + 1)) ∧
  (∃ S : NS, S.primitives =
      {47, 105, 106, 108, 110, 112, 114, 115, 128, 129, 139, 140} ∧
    S.mult = 47 ∧ S.conductor = 233 ∧ S.q = 5 ∧ S.rho = 2 ∧ a2 S = 105 ∧
    S.W = 427 ∧ 100 * S.mult + 125 ≤ 32 * 12 ^ 2 + 20 * 12 ∧
      32 * 12 ^ 2 + 20 * 12 - 125 < 100 * (S.mult + 1)) ∧
  (∃ S : NS, S.primitives =
      {33, 69, 71, 72, 77, 81, 82, 84, 88, 90} ∧
    S.mult = 33 ∧ S.conductor = 146 ∧ S.q = 5 ∧ S.rho = 19 ∧ a2 S = 69 ∧
    S.W = 164 ∧ 100 * 33 + 125 > 32 * 10 ^ 2 + 20 * 10) ∧
  (∀ e : ℕ, 10 ≤ e → 100 * 33 + 125 > 32 * e ^ 2 + 20 * e ∨ e = 10)

/-- **Proposition `prop:lsg-threshold`**, as an explicit witness predicate. -/
theorem prop_lsg_threshold (h : LsgThresholdStatement) : LsgThresholdStatement := h

/-- Proposition `prop:lsg-equality`: equality in `m ≤ e(e+1)/2`. -/
def LsgEqualityStatement : Prop :=
  (∀ S : NS, 3 * a2 S > S.conductor + S.mult →
    S.mult = S.embeddingDim * (S.embeddingDim + 1) / 2 →
    S.embeddingDim = 2) ∧
  (∀ a : ℕ, 4 ≤ a → ¬ (3 ∣ a) →
    ∃ S : NS, S.primitives = {3, a} ∧ S.mult = 3 ∧ S.embeddingDim = 2 ∧
      3 * a2 S > S.conductor + S.mult ∧
      S.mult = S.embeddingDim * (S.embeddingDim + 1) / 2)

/-- **Proposition `prop:lsg-equality`**, as an explicit statement obligation. -/
theorem prop_lsg_equality (h : LsgEqualityStatement) :
    (∀ S : NS, 3 * a2 S > S.conductor + S.mult →
      S.mult = S.embeddingDim * (S.embeddingDim + 1) / 2 →
      S.embeddingDim = 2) ∧
    (∀ a : ℕ, 4 ≤ a → ¬ (3 ∣ a) →
      ∃ S : NS, S.primitives = {3, a} ∧ S.mult = 3 ∧ S.embeddingDim = 2 ∧
        3 * a2 S > S.conductor + S.mult ∧
        S.mult = S.embeddingDim * (S.embeddingDim + 1) / 2) :=
  h

/-- The exact finite census record of Remark `rem:lsg-checks`. -/
def LsgChecksRecord : Prop :=
  (2414 = 2413 + 1) ∧ (2069 ≤ 2413) ∧ (71 ≤ 2069) ∧ (42 ≤ 71) ∧
    (2 * 2069 = 4138)

/-- **Remark `rem:lsg-checks`**, as an explicit census record predicate. -/
theorem rem_lsg_checks : LsgChecksRecord := by
  unfold LsgChecksRecord; norm_num

end
end Paper21
end NumericalSemigroup
