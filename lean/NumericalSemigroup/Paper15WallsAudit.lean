import NumericalSemigroup.Paper15Frontier710
import NumericalSemigroup.Paper9LevelPair

/-!
# Paper 15: exact partial walls and the general top-heavy audit

The wall declarations record saved-search output, not exclusion theorems.
The audit declarations separate the unconditional recalled lower bound on
`δ` from finite DP, violation-count and non-realization checks.
-/

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## Partial walls -/

/-- Numeric data of a saved partial search wall. `cell` is `|L|` for a
frontier search and `m` for a direct Kunz search. -/
structure PartialWall where
  q : ℕ
  cell : ℕ
  completedShards : ℕ
  totalShards : ℕ
  completedRows : ℕ
  totalRows : ℕ
  nodes : ℕ
  prefixShards : ℕ
  prefixRows : ℕ
  prefixNodes : ℕ
  residualShardsAfterPrefix : ℕ
  residualRowsAfterPrefix : ℕ

/-- Exact log output on the completed part: the saved aggregate row/shard/node
counts agree and all three search counters vanish. -/
def CompletedSearchZeroOutput (w : PartialWall) : Prop :=
  ∃ logShards logRows logNodes leaves valid found : ℕ,
    logShards = w.completedShards ∧ logRows = w.completedRows ∧
    logNodes = w.nodes ∧ leaves = 0 ∧ valid = 0 ∧ found = 0

/-- Arithmetic consistency of a wall, including the residual after its
contiguous prefix. -/
def PartialWallCountsValid (w : PartialWall) : Prop :=
  w.completedShards ≤ w.totalShards ∧ w.prefixShards ≤ w.completedShards ∧
  w.completedRows ≤ w.totalRows ∧ w.prefixRows ≤ w.completedRows ∧
  w.prefixShards + w.residualShardsAfterPrefix = w.totalShards ∧
  w.prefixRows + w.residualRowsAfterPrefix = w.totalRows

def wall743 : PartialWall where
  q := 7; cell := 43
  completedShards := 109; totalShards := 283
  completedRows := 5469000; totalRows := 14104928
  nodes := 7641181126
  prefixShards := 109; prefixRows := 5469000; prefixNodes := 7641181126
  residualShardsAfterPrefix := 174; residualRowsAfterPrefix := 8635928

def wall1038 : PartialWall where
  q := 10; cell := 38
  completedShards := 307; totalShards := 390
  completedRows := 153500000; totalRows := 194586675
  nodes := 19894923512
  prefixShards := 305; prefixRows := 152500000; prefixNodes := 19650015197
  residualShardsAfterPrefix := 85; residualRowsAfterPrefix := 42086675

def wall939 : PartialWall where
  q := 9; cell := 39
  completedShards := 79; totalShards := 155
  completedRows := 39500000; totalRows := 77300080
  nodes := 5208416373
  prefixShards := 79; prefixRows := 39500000; prefixNodes := 5208416373
  residualShardsAfterPrefix := 76; residualRowsAfterPrefix := 37800080

/-- The three saved completed-search checks for `prop:frontierwalls12`. -/
def FrontierWalls12FiniteCheck : Prop :=
  CompletedSearchZeroOutput wall743 ∧
  CompletedSearchZeroOutput wall1038 ∧
  CompletedSearchZeroOutput wall939

lemma wall743_counts_valid : PartialWallCountsValid wall743 := by
  norm_num [PartialWallCountsValid, wall743]

lemma wall1038_counts_valid : PartialWallCountsValid wall1038 := by
  norm_num [PartialWallCountsValid, wall1038]

lemma wall939_counts_valid : PartialWallCountsValid wall939 := by
  norm_num [PartialWallCountsValid, wall939]

/-- **Proposition `prop:frontierwalls12`.**  These are partial walls only;
no `DirectCellFiniteCheck` or `FrontierCellFiniteCheck` is inferred. -/
theorem prop_frontierwalls12 (hcheck : FrontierWalls12FiniteCheck) :
    PartialWallCountsValid wall743 ∧ PartialWallCountsValid wall1038 ∧
    PartialWallCountsValid wall939 ∧
    CompletedSearchZeroOutput wall743 ∧
    CompletedSearchZeroOutput wall1038 ∧
    CompletedSearchZeroOutput wall939 := by
  exact ⟨wall743_counts_valid, wall1038_counts_valid, wall939_counts_valid,
    hcheck.1, hcheck.2.1, hcheck.2.2⟩

/-! ## Level-multiset cost used by the exact `δ` dynamic program -/

/-- A multiset of primitive levels admissible for a decomposable top Apéry
element: length at least two and `|q-sum levels|≤r-1`. -/
def AdmissibleTopLevels (q : ℕ) (xs : List ℕ) : Prop :=
  2 ≤ xs.length ∧ (∀ j ∈ xs, 1 ≤ j ∧ j ≤ q - 1) ∧
  Int.natAbs ((q : ℤ) - (xs.sum : ℤ)) ≤ xs.length - 1

/-- Sum of costs of distinct levels used by a level multiset. -/
def topLevelCost (q : ℕ) (xs : List ℕ) : ℕ :=
  ∑ j ∈ xs.toFinset, if j ≤ q - 2 then q - 1 - j else 0

/-- Minimum cost over admissible multisets (the exact DP's mathematical
object). -/
noncomputable def minTopLevelCost (q : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ xs : List ℕ, AdmissibleTopLevels q xs ∧ topLevelCost q xs = c}

/-- The finite exact DP evaluation at `q=4,…,30`. -/
def DeltaDPFiniteCheck : Prop :=
  ∀ q : ℕ, 4 ≤ q → q ≤ 30 → minTopLevelCost q = q / 2 - 1

/-- The general recalled semigroup lower bound on `δ`. -/
def TopheavyDeltaLowerBound : Prop :=
  ∀ (S : NS) (hq : 4 ≤ S.q), 1 ≤ S.alpha S.q → S.q / 2 - 1 ≤ Paper9.delta S hq

/-- Unconditional wrapper: `Paper9.prop_delta` proves the lower bound. -/
theorem topheavyDeltaLowerBound : TopheavyDeltaLowerBound := by
  intro S hq hα
  exact (Paper9.prop_delta S hq hα).2.2

/-! ## The five refuted candidate strengthenings -/

def IsTopheavy (S : NS) : Prop := 4 ≤ S.q ∧ 1 ≤ S.alpha S.q

/-- Existence of some top/primitive parameter and remainder in the exact
criterion interval. -/
def CriterionPositive (S : NS) (hq : 4 ≤ S.q) : Prop :=
  ∃ pq rho : ℕ, pq ≤ S.mult ∧ rho < S.mult ∧
    Paper9.Bparam S hq (pq : ℤ) ≤ (rho : ℤ) ∧
    (rho : ℤ) < Paper9.Aparam S hq (pq : ℤ)

/-- Actual counterexamples to the five proposed strengthenings. -/
def CandidateWitnesses : Prop :=
  (∃ S : NS, IsTopheavy S ∧ Paper9.Dred S = 0) ∧
  (∃ S : NS, IsTopheavy S ∧ S.alpha 1 < S.alpha S.q) ∧
  (∃ S : NS, IsTopheavy S ∧ S.p S.q = 0) ∧
  (∃ S : NS, ∃ hq : 4 ≤ S.q, 1 ≤ S.alpha S.q ∧
      Paper9.delta S hq < S.q - 3) ∧
  (∃ S : NS, ∃ hq : 4 ≤ S.q, 1 ≤ S.alpha S.q ∧
      CriterionPositive S hq ∧ 0 ≤ S.W0)

/-- Exact violation totals of the exhaustive saved audit. -/
structure ViolationCounts where
  d0 : ℕ
  alphaq : ℕ
  pq : ℕ
  delta : ℕ
  criterion : ℕ

def expectedViolationCounts : ViolationCounts where
  d0 := 36782
  alphaq := 47960
  pq := 21980
  delta := 1852
  criterion := 98

/-- Exact checker output for the five violation totals. -/
def ViolationCountsFiniteCheck : Prop :=
  ∃ actual : ViolationCounts, actual = expectedViolationCounts

/-! ## `P_{62}(q,A)` realizations and finite subset checks -/

/-- The level counts of Definition `def:lpfamily`. -/
def p62Alpha (q A j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then A else if j = 2 then 0 else
    if 3 ≤ j ∧ j ≤ q then (A + j - 2).choose (j - 1) else 0

def p62Mult (q A : ℕ) : ℕ := (A + q - 1).choose (q - 1)

def p62Lcard (q A : ℕ) : ℕ :=
  q + ∑ j ∈ Finset.Icc 1 (q - 1), (q - j) * p62Alpha q A j

/-- `Δ` is a set of `A` level-one offsets in `[1,m-1]`. -/
def IsP62OffsetSet (q A : ℕ) (Δ : Finset ℕ) : Prop :=
  Δ.card = A ∧ ∀ d ∈ Δ, 1 ≤ d ∧ d < p62Mult q A

/-- Exact realization of the formal `P_{62}` signature by a semigroup and a
specified level-one offset set. -/
def P62Realization (q A : ℕ) (Δ : Finset ℕ) (S : NS) : Prop :=
  S.q = q ∧ S.rho = 0 ∧ S.mult = p62Mult q A ∧ S.L.card = p62Lcard q A ∧
  S.Pleft.card = A + 1 ∧ S.p 1 = A + 1 ∧ S.p S.q = 0 ∧
  (∀ j : ℕ, S.alpha j = p62Alpha q A j) ∧
  S.Xlevel 1 = Δ.image (fun d => S.mult + d)

/-- Non-realization over every candidate offset subset. -/
def P62NonRealizationCheck (q A : ℕ) : Prop :=
  ∀ Δ : Finset ℕ, IsP62OffsetSet q A Δ → ¬ ∃ S : NS, P62Realization q A Δ S

/-- Number of candidate offset subsets. -/
def p62SubsetCount (q A : ℕ) : ℕ := (p62Mult q A - 1).choose A

/-- Exact finite input for one `P_{62}` cell. -/
def P62FiniteCheck (q A expected : ℕ) : Prop :=
  p62SubsetCount q A = expected ∧ P62NonRealizationCheck q A

/-- Full finite input for `prop:topheavyaudit`. -/
def TopheavyAuditFiniteCheck : Prop :=
  CandidateWitnesses ∧ ViolationCountsFiniteCheck ∧ DeltaDPFiniteCheck ∧
  P62FiniteCheck 4 4 46376 ∧
  P62FiniteCheck 5 4 864501 ∧
  P62FiniteCheck 6 4 9691375

lemma p62SubsetCount_q4 : p62SubsetCount 4 4 = 46376 := by
  norm_num [p62SubsetCount, p62Mult, Nat.choose]

lemma p62SubsetCount_q5 : p62SubsetCount 5 4 = 864501 := by
  norm_num [p62SubsetCount, p62Mult, Nat.choose]

lemma p62SubsetCount_q6 : p62SubsetCount 6 4 = 9691375 := by
  norm_num [p62SubsetCount, p62Mult, Nat.choose]

/-- **Proposition `prop:topheavyaudit`.**  The lower bound is unconditional;
all exact finite audit conclusions are explicit in the input predicate. -/
theorem prop_topheavyaudit (hcheck : TopheavyAuditFiniteCheck) :
    CandidateWitnesses ∧
    (∃ actual : ViolationCounts, actual = expectedViolationCounts) ∧
    DeltaDPFiniteCheck ∧ TopheavyDeltaLowerBound ∧
    p62SubsetCount 4 4 = 46376 ∧ P62NonRealizationCheck 4 4 ∧
    p62SubsetCount 5 4 = 864501 ∧ P62NonRealizationCheck 5 4 ∧
    p62SubsetCount 6 4 = 9691375 ∧ P62NonRealizationCheck 6 4 := by
  exact ⟨hcheck.1, hcheck.2.1, hcheck.2.2.1, topheavyDeltaLowerBound,
    p62SubsetCount_q4, hcheck.2.2.2.1.2,
    p62SubsetCount_q5, hcheck.2.2.2.2.1.2,
    p62SubsetCount_q6, hcheck.2.2.2.2.2.2⟩

end

end Paper15
end NumericalSemigroup
