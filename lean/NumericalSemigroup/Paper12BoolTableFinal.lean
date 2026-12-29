import NumericalSemigroup.Paper12BoolBoundary
import NumericalSemigroup.Paper12BoolTableData

namespace Paper12Boolean

/-- The only remaining external finite input for `prop:booltable`: the exact
small-`n` hold lists for `61 ≤ q ≤ 200`. The interval, large-`n`, and boundary
assertions are proved in `Paper12BooleanBoundary`. -/
def BoolTableSmallNCheck (smallHolds : ℕ → List ℕ) : Prop :=
  ∀ q ∈ Finset.Icc 61 200, ∀ n ∈ Finset.Icc 2 (q + 5),
    n < (q + 3) / 2 → (BoolCondition q n ↔ n ∈ smallHolds q)

/-- `prop:booltable` with only its genuinely tabular finite premise. -/
theorem prop_booltable_of_small_n_check
    (smallHolds : ℕ → List ℕ) (hsmall : BoolTableSmallNCheck smallHolds) :
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 → ∀ n : ℕ,
      (q + 3) / 2 ≤ n → n ≤ q - 2 → BoolCondition q n) ∧
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 → ∀ n : ℕ,
      q + 1 ≤ n → n ≤ q + 5 → BoolCondition q n) ∧
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 →
      ¬ BoolCondition q (q - 1) ∧ ¬ BoolCondition q q) ∧
    (∀ q : ℕ, 61 ≤ q → q ≤ 200 → ∀ n : ℕ,
      2 ≤ n → n ≤ q + 5 → n < (q + 3) / 2 →
        (BoolCondition q n ↔ n ∈ smallHolds q)) ∧
    boolTableScanCellCount = 18830 := by
  refine ⟨prop_booltable_structural.1, prop_booltable_structural.2, ?_, ?_,
    boolTableScanCellCount_eq⟩
  · intro q hq _
    exact booltable_boundary_unconditional hq
  · intro q hq hq200 n hn2 hnq hnsmall
    exact hsmall q (Finset.mem_Icc.mpr ⟨hq, hq200⟩) n
      (Finset.mem_Icc.mpr ⟨hn2, hnq⟩) hnsmall

/-- The generated data have the intended specialized table statement. This is
still conditional on the externally checked `BoolTableSmallNCheck`; no assumption
or theorem asserting that finite check is introduced here. -/
def GeneratedBoolTableStatement : Prop :=
  BoolTableSmallNCheck boolTableSmallHolds →
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 → ∀ n : ℕ,
      (q + 3) / 2 ≤ n → n ≤ q - 2 → BoolCondition q n) ∧
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 → ∀ n : ℕ,
      q + 1 ≤ n → n ≤ q + 5 → BoolCondition q n) ∧
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 →
      ¬ BoolCondition q (q - 1) ∧ ¬ BoolCondition q q) ∧
    (∀ q : ℕ, 61 ≤ q → q ≤ 200 → ∀ n : ℕ,
      2 ≤ n → n ≤ q + 5 → n < (q + 3) / 2 →
        (BoolCondition q n ↔ n ∈ boolTableSmallHolds q)) ∧
    boolTableScanCellCount = 18830

theorem generated_boolTableStatement : GeneratedBoolTableStatement := by
  intro h
  exact prop_booltable_of_small_n_check boolTableSmallHolds h

#print axioms Paper12Boolean.prop_booltable_of_small_n_check
#print axioms Paper12Boolean.generated_boolTableStatement

end Paper12Boolean
