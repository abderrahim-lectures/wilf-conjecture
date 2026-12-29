import NumericalSemigroup.Paper15Direct
/-!
# Paper 15: minimal-depth frontiers at depths seven to ten

`FrontierCellFiniteCheck q l` is the exact semantic output of the finite
necessary-condition enumeration and level-freezing search at `(q,|L|)=(q,l)`.
No finite assertion is asserted as an axiom: every frontier theorem takes its
finite check as an explicit argument.
-/

open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Exclusion of one finite minimal-depth frontier cell. -/
def FrontierCellFiniteCheck (q l : ℕ) : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = q → S.L.card = l → False

/-- Exact finite input for `thm:frontier710`.  It includes both the searched
cells and the lower cells covered by the accepted sparse bounds. -/
def Frontier710FiniteCheck : Prop :=
  (∀ l : ℕ, l < 37 → FrontierCellFiniteCheck 7 l) ∧
  (∀ l : ℕ, l < 42 → FrontierCellFiniteCheck 8 l) ∧
  (∀ l : ℕ, l < 45 → FrontierCellFiniteCheck 9 l) ∧
  (∀ l : ℕ, l < 49 → FrontierCellFiniteCheck 10 l)

/-- Exact fifteen-cell incremental input for `thm:frontier710v12`. -/
def Frontier710V12FiniteCheck : Prop :=
  (∀ l : ℕ, 37 ≤ l → l ≤ 39 → FrontierCellFiniteCheck 7 l) ∧
  (∀ l : ℕ, 42 ≤ l → l ≤ 45 → FrontierCellFiniteCheck 8 l) ∧
  (∀ l : ℕ, 45 ≤ l → l ≤ 48 → FrontierCellFiniteCheck 9 l) ∧
  (∀ l : ℕ, 49 ≤ l → l ≤ 52 → FrontierCellFiniteCheck 10 l)

/-- Exact input for the additional `(7,40)` cell of `thm:frontier710v13`. -/
def Frontier710V13FiniteCheck : Prop := FrontierCellFiniteCheck 7 40

lemma frontier_lower_of_finiteCheck {q lower : ℕ}
    (h : ∀ l : ℕ, l < lower → FrontierCellFiniteCheck q l)
    (S : NS) (hS : IsMinimalDepthCounterexample S) (hq : S.q = q) :
    lower ≤ S.L.card := by
  by_contra hnot
  exact h S.L.card (by omega) S hS hq rfl

/-- **Theorem `thm:frontier710`.** -/
theorem thm_frontier710 (hcheck : Frontier710FiniteCheck)
    (S : NS) (hS : IsMinimalDepthCounterexample S) :
    (S.q = 7 → 37 ≤ S.L.card) ∧
    (S.q = 8 → 42 ≤ S.L.card) ∧
    (S.q = 9 → 45 ≤ S.L.card) ∧
    (S.q = 10 → 49 ≤ S.L.card) := by
  exact ⟨frontier_lower_of_finiteCheck hcheck.1 S hS,
    frontier_lower_of_finiteCheck hcheck.2.1 S hS,
    frontier_lower_of_finiteCheck hcheck.2.2.1 S hS,
    frontier_lower_of_finiteCheck hcheck.2.2.2 S hS⟩

/-- **Theorem `thm:frontier710v12`**, using the preceding frontier and only
its fifteen new finite cells. -/
theorem thm_frontier710v12 (hprev : Frontier710FiniteCheck)
    (hcheck : Frontier710V12FiniteCheck)
    (S : NS) (hS : IsMinimalDepthCounterexample S) :
    (S.q = 7 → 40 ≤ S.L.card) ∧
    (S.q = 8 → 46 ≤ S.L.card) ∧
    (S.q = 9 → 49 ≤ S.L.card) ∧
    (S.q = 10 → 53 ≤ S.L.card) := by
  have hold := thm_frontier710 hprev S hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq
    have h37 := hold.1 hq
    by_contra hnot
    exact hcheck.1 S.L.card (by omega) (by omega) S hS hq rfl
  · intro hq
    have h42 := hold.2.1 hq
    by_contra hnot
    exact hcheck.2.1 S.L.card (by omega) (by omega) S hS hq rfl
  · intro hq
    have h45 := hold.2.2.1 hq
    by_contra hnot
    exact hcheck.2.2.1 S.L.card (by omega) (by omega) S hS hq rfl
  · intro hq
    have h49 := hold.2.2.2 hq
    by_contra hnot
    exact hcheck.2.2.2 S.L.card (by omega) (by omega) S hS hq rfl

/-- **Theorem `thm:frontier710v13`**, using `thm:frontier710v12` and the
single additional cell `(7,40)`. -/
theorem thm_frontier710v13 (hprev : Frontier710FiniteCheck)
    (hprev12 : Frontier710V12FiniteCheck) (hcheck : Frontier710V13FiniteCheck)
    (S : NS) (hS : IsMinimalDepthCounterexample S) (hq : S.q = 7) :
    41 ≤ S.L.card := by
  have h40 := (thm_frontier710v12 hprev hprev12 S hS).1 hq
  by_contra hnot
  have hl : S.L.card = 40 := by omega
  exact hcheck S hS hq hl

end

end Paper15
end NumericalSemigroup
