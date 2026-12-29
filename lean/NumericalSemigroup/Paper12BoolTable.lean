import NumericalSemigroup.Paper12BoolData

/-!
# Paper 12: Boolean asymptotic statements, small-`n` checks, and the table

The exact integer functions are in `Paper12BooleanData`. This module keeps
finite external computations as explicit `Prop` predicates. The middle and
large-`n` structural parts of the table are proved unconditionally from that
core. `BoolAsympStatement` is an audit target, not a proved theorem.
-/

namespace Paper12Boolean

open scoped BigOperators
open Finset Filter Asymptotics Topology

/-- The Boolean truncation-defect condition (BT), exactly as an integer
inequality. -/
def BoolCondition (q n : ℕ) : Prop :=
  max (maxF q n) (noB q n) ≤ Slack q n

lemma boolCondition_iff_holdsBool (q n : ℕ) :
    BoolCondition q n ↔ holdsBool q n = true := by
  simp [BoolCondition, holdsBool]

/-- The 32 finite cells used at `n = 3`, namely `4 ≤ q ≤ 35`. -/
def BoolSmallNFailure3 : Prop :=
  ∀ q ∈ Finset.Icc 4 35, ¬ BoolCondition q 3

/-- The 177 finite cells used at `n = 4`, namely `4 ≤ q ≤ 180`. -/
def BoolSmallNFailure4 : Prop :=
  ∀ q ∈ Finset.Icc 4 180, ¬ BoolCondition q 4

/-- The infinite `n = 3` tail in the paper's proof. This is not finite. -/
def BoolSmallNTail3 : Prop :=
  ∀ q : ℕ, 36 ≤ q → ¬ BoolCondition q 3

/-- The infinite `n = 4` tail in the paper's proof. -/
def BoolSmallNTail4 : Prop :=
  ∀ q : ℕ, 181 ≤ q → ¬ BoolCondition q 4

/-- Exact statement of `thm:boolsmalln`. -/
def BoolSmallNStatement : Prop :=
  (∀ q : ℕ, 4 ≤ q → ¬ BoolCondition q 3) ∧
    (∀ q : ℕ, 4 ≤ q → ¬ BoolCondition q 4)

/-- Assembly of `thm:boolsmalln` from its finite scans and analytic tails. -/
theorem thm_boolsmalln_of_finite_and_tails
    (h3 : BoolSmallNFailure3) (h4 : BoolSmallNFailure4)
    (h3tail : BoolSmallNTail3) (h4tail : BoolSmallNTail4) :
    BoolSmallNStatement := by
  constructor
  · intro q hq
    by_cases hq35 : q ≤ 35
    · exact h3 q (Finset.mem_Icc.mpr ⟨hq, hq35⟩)
    · exact h3tail q (by omega)
  · intro q hq
    by_cases hq180 : q ≤ 180
    · exact h4 q (Finset.mem_Icc.mpr ⟨hq, hq180⟩)
    · exact h4tail q (by omega)

/-- Number of cells in the full scan `61 ≤ q ≤ 200`, `2 ≤ n ≤ q+5`. -/
def boolTableScanCellCount : ℕ :=
  ∑ q ∈ Finset.Icc 61 200, (q + 4)

/-- The scan has exactly 18,830 cells. -/
theorem boolTableScanCellCount_eq : boolTableScanCellCount = 18830 := by
  set_option maxRecDepth 100000 in
    decide

/-- Exact finite input behind `prop:booltable`.

For `q ≥ 61`, `smallHolds q` is the full list of small `n` (those below
`ceil((q+2)/2)`, encoded by `(q+3)/2`) at which (BT) holds. Every quantifier
is bounded by a finite `Finset.Icc`. -/
def BoolTableCheck (smallHolds : ℕ → List ℕ) : Prop :=
  (∀ q ∈ Finset.Icc 17 200, ∀ n ∈ Finset.Icc ((q + 3) / 2) (q - 2),
      BoolCondition q n) ∧
  (∀ q ∈ Finset.Icc 17 200, ∀ n ∈ Finset.Icc (q + 1) (q + 5),
      BoolCondition q n) ∧
  (∀ q ∈ Finset.Icc 17 200,
      ¬ BoolCondition q (q - 1) ∧ ¬ BoolCondition q q) ∧
  (∀ q ∈ Finset.Icc 61 200, ∀ n ∈ Finset.Icc 2 (q + 5),
      n < (q + 3) / 2 → (BoolCondition q n ↔ n ∈ smallHolds q))

/-- The middle-interval part of the table is structural, not a finite check. -/
theorem booltable_interval_unconditional {q n : ℕ} (hq : 17 ≤ q)
    (hnlo : (q + 3) / 2 ≤ n) (hnhi : n ≤ q - 2) : BoolCondition q n := by
  exact (boolCondition_iff_holdsBool q n).mpr
    (middle_interval_holds q n hq hnlo hnhi)

/-- The large-`n` part of the table is valid for every `q ≥ 5` and `n ≥ q+1`. -/
theorem booltable_large_unconditional {q n : ℕ} (hq : 5 ≤ q)
    (hn : q + 1 ≤ n) : BoolCondition q n := by
  exact (boolCondition_iff_holdsBool q n).mpr (large_n_holds q n hq hn)

/-- Conditional finite-table bridge for `prop:booltable`. -/
theorem prop_booltable (smallHolds : ℕ → List ℕ)
    (hcheck : BoolTableCheck smallHolds) :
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
  rcases hcheck with ⟨hmid, hlarge, hboundary, hsmall⟩
  refine ⟨?_, ?_, ?_, ?_, boolTableScanCellCount_eq⟩
  · intro q hq hq200 n hnlo hnhi
    exact hmid q (Finset.mem_Icc.mpr ⟨hq, hq200⟩) n
      (Finset.mem_Icc.mpr ⟨hnlo, hnhi⟩)
  · intro q hq hq200 n hnlo hnhi
    exact hlarge q (Finset.mem_Icc.mpr ⟨hq, hq200⟩) n
      (Finset.mem_Icc.mpr ⟨hnlo, hnhi⟩)
  · intro q hq hq200
    exact hboundary q (Finset.mem_Icc.mpr ⟨hq, hq200⟩)
  · intro q hq hq200 n hn2 hnq hnsmall
    exact hsmall q (Finset.mem_Icc.mpr ⟨hq, hq200⟩) n
      (Finset.mem_Icc.mpr ⟨hn2, hnq⟩) hnsmall

/-- The interval and large-`n` conjuncts need no external certificate. -/
theorem prop_booltable_structural :
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 → ∀ n : ℕ,
      (q + 3) / 2 ≤ n → n ≤ q - 2 → BoolCondition q n) ∧
    (∀ q : ℕ, 17 ≤ q → q ≤ 200 → ∀ n : ℕ,
      q + 1 ≤ n → n ≤ q + 5 → BoolCondition q n) := by
  constructor
  · intro q hq _ n hnlo hnhi
    exact booltable_interval_unconditional hq hnlo hnhi
  · intro q hq _ n hnlo _
    exact booltable_large_unconditional (by omega) hnlo

/-- Leading coefficient of `Slack_q(n)` in `thm:boolasymp`. -/
noncomputable def boolSlackCoefficient (n : ℕ) : ℝ :=
  (((n - 1 : ℕ) : ℝ) ^ (n - 1)) /
    ((n : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ))

/-- Leading coefficient of `max_k F_q^(k)(n)` in `thm:boolasymp`. -/
noncomputable def boolMaxFCoefficient (n : ℕ) : ℝ :=
  (((n - 2 : ℕ) : ℝ) ^ (n - 2)) /
    (((n - 1 : ℕ) : ℝ) ^ (n - 1) * (Nat.factorial (n - 2) : ℝ))

/-- The limiting ratio `R_n` in `thm:boolasymp`. -/
noncomputable def boolAsymptoticRatio (n : ℕ) : ℝ :=
  (((n - 1 : ℕ) : ℝ) ^ (2 * n - 3)) /
    ((n : ℝ) ^ (n - 1) * ((n - 2 : ℕ) : ℝ) ^ (n - 2))

/-- Exact real-asymptotic statement of `thm:boolasymp` for a fixed `n`.
This is a statement-auditing definition, not a proved theorem. -/
def BoolAsympStatement (n : ℕ) : Prop :=
  (fun q : ℕ => (Slack q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolSlackCoefficient n * (q : ℝ) ^ (n - 1)) ∧
  (fun q : ℕ => (maxF q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolMaxFCoefficient n * (q : ℝ) ^ (n - 1)) ∧
  Tendsto (fun q : ℕ => (Slack q n : ℝ) / (maxF q n : ℝ)) atTop
      (𝓝 (boolAsymptoticRatio n)) ∧
  boolAsymptoticRatio n < 1 ∧
  ∀ᶠ q : ℕ in atTop, ¬ BoolCondition q n

/-- Exact quantified form of `thm:boolasymp`. -/
def BoolAsympTheoremStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → BoolAsympStatement n

#print axioms Paper12Boolean.thm_boolsmalln_of_finite_and_tails
#print axioms Paper12Boolean.boolTableScanCellCount_eq
#print axioms Paper12Boolean.booltable_interval_unconditional
#print axioms Paper12Boolean.booltable_large_unconditional
#print axioms Paper12Boolean.prop_booltable
#print axioms Paper12Boolean.prop_booltable_structural

end Paper12Boolean
