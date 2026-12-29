import NumericalSemigroup.Paper12Core
import NumericalSemigroup.Paper11FullMac

/-!
# Paper 12: the cell-free type-window relaxation and the profile constants

This module fixes the finite type-window linear program of Section
`sec:q1112`/`sec:profile` (`thm:typewindow`, `thm:domination`).  The LP value
`C_T(p)` is defined as the infimum of the integer-cell-free objective over
all feasible rational type-count tables.  The semantic reduction from an
actual numerical semigroup and the domination comparison with `I_full` are
kept as explicit `Prop` inputs, never axioms.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12
namespace TypeWindow

noncomputable section

/-- A profile of a depth-`q` semigroup, padded by `p_q = 0`, indexed so
`u.1 = j-1` represents the paper's `p_j`. -/
abbrev Profile (q : ℕ) := Fin q → ℕ

/-- A multiplicity type: `τ u` counts summands of level `u+1`. -/
abbrev TypeVec (q : ℕ) := Fin q → Fin (q + 1)

/-- Profile sum `n = ∑_{j=1}^{q-1} p_j`. -/
def pSum {q : ℕ} (p : Profile q) : ℕ := ∑ u : Fin q, p u

/-- Profile weight `L_p = ∑_{j=1}^{q-1} (j-1) p_j`. -/
def pLp {q : ℕ} (p : Profile q) : ℕ := ∑ u : Fin q, u.1 * p u

/-- Number of available non-multiplicity primitives at level `u+1`. -/
def bOf {q : ℕ} (p : Profile q) (u : Fin q) : ℕ :=
  if u.1 = 0 then p u - 1 else if u.1 + 1 < q then p u else 0

/-- Total multiplicity `r(τ)`. -/
def tauR {q : ℕ} (τ : TypeVec q) : ℕ := ∑ u : Fin q, (τ u : ℕ)

/-- Level sum `S_τ = ∑ (u+1) τ_u`. -/
def tauS {q : ℕ} (τ : TypeVec q) : ℕ :=
  ∑ u : Fin q, (u.1 + 1) * (τ u : ℕ)

/-- Number of level-one summands in `τ`. -/
def tauN1 {q : ℕ} (τ : TypeVec q) : ℕ :=
  if h : 0 < q then (τ ⟨0, h⟩ : ℕ) else 0

/-- Correction `c_1 = n_1 + 1 - r`. -/
def tauC1 {q : ℕ} (τ : TypeVec q) : ℤ :=
  (tauN1 τ : ℤ) + 1 - (tauR τ : ℤ)

/-- Admissible types: size between two and `q`, supported on nonempty
primitive levels. -/
def IsType (q : ℕ) (p : Profile q) (τ : TypeVec q) : Prop :=
  2 ≤ tauR τ ∧ tauR τ ≤ q ∧ ∀ u : Fin q, 0 < (τ u : ℕ) → 0 < bOf p u

/-- Symmetric-power capacity `∏_u C(b_u + τ_u - 1, τ_u)`. -/
def cap (q : ℕ) (p : Profile q) (τ : TypeVec q) : ℕ :=
  ∏ u : Fin q, if (τ u : ℕ) = 0 then 1
    else Nat.choose (bOf p u + (τ u : ℕ) - 1) (τ u : ℕ)

/-- Cell-free lower endpoint `max(r, S_τ + min(0,c_1), 2)`. -/
def lo {q : ℕ} (τ : TypeVec q) : ℤ :=
  max (max (tauR τ : ℤ)
    ((tauS τ : ℤ) + min 0 (tauC1 τ))) 2

/-- Cell-free upper endpoint `min(q, S_τ + r - 1)`. -/
def hi (q : ℕ) (τ : TypeVec q) : ℤ :=
  min (q : ℤ) ((tauS τ : ℤ) + (tauR τ : ℤ) - 1)

/-- Membership in the cell-free window. -/
def levelOK (q : ℕ) (τ : TypeVec q) (j : ℕ) : Prop :=
  lo τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ hi q τ

/-- Degree-`r` count at level `j` from a type table `x`. -/
def beta (q : ℕ) (p : Profile q) (x : TypeVec q → ℕ → ℚ)
    (j r : ℕ) : ℚ := by
  classical
  exact ∑ τ : TypeVec q,
    if IsType q p τ ∧ tauR τ = r ∧ levelOK q τ j then x τ j else 0

/-- Degree-one band `h_1^{(w)} = ∑_{j≤min(w,q-1)} p_j - 1`. -/
def bandOne (q : ℕ) (p : Profile q) (w : ℕ) : ℚ :=
  (∑ u : Fin q,
    if u.1 + 1 ≤ min w (q - 1) then (p u : ℚ) else 0) - 1

/-- Band count `h_r^{(w)}` from a type table. -/
def band (q : ℕ) (p : Profile q) (x : TypeVec q → ℕ → ℚ)
    (r w : ℕ) : ℚ :=
  if r = 1 then bandOne q p w
  else ∑ j ∈ Finset.Icc r (min q (r + w - 1)), beta q p x j r

/-- The Paper-12 cell-free objective
`n(n-1)(q-1) - n L_p + ∑ (n(q-j)-q) x_{τ,j}`. -/
def L0 (q : ℕ) (p : Profile q) (x : TypeVec q → ℕ → ℚ) : ℚ :=
  ((pSum p : ℚ) * ((pSum p : ℚ) - 1) * ((q : ℚ) - 1)) - (pSum p : ℚ) * (pLp p : ℚ) +
    ∑ τ : TypeVec q, ∑ j ∈ Finset.Icc 2 q,
      (((pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) - (q : ℚ)) * x τ j)

/-- Feasibility for the cell-free type-window linear program. -/
def Feasible (q : ℕ) (p : Profile q)
    (x : TypeVec q → ℕ → ℚ) : Prop :=
  (∀ τ j, 0 ≤ x τ j) ∧
  (∀ τ j, ¬(IsType q p τ ∧ levelOK q τ j) → x τ j = 0) ∧
  (∀ τ, IsType q p τ →
    (∑ j ∈ Finset.range (q + 1), x τ j) ≤ (cap q p τ : ℚ)) ∧
  (∀ r ∈ Finset.Icc 2 q,
    (∑ j ∈ Finset.range (q + 1), beta q p x j r) ≤
      (Nat.choose (pSum p + r - 2) r : ℚ)) ∧
  (∀ r ∈ Finset.Icc 2 q, ∀ w ∈ Finset.Icc 1 q,
    (r : ℚ) * band q p x r w ≤
      (bandOne q p w + (r : ℚ) - 1) * band q p x (r - 1) w)

/-- The cell-free type-window LP value `C_T(p)`. -/
def CT (q : ℕ) (p : Profile q) : ℝ :=
  sInf {v : ℝ | ∃ x : TypeVec q → ℕ → ℚ, Feasible q p x ∧
    v = (L0 q p x : ℝ)}

/-- Profile vector of a numerical semigroup of depth `q`, with `p_q = 0`. -/
def pOf (S : NS) (q : ℕ) : Profile q :=
  fun u => if u.1 + 1 < q then S.p (u.1 + 1) else 0

/-- The semantic reduction from a numerical semigroup to a feasible
type-table with exact objective `W_0 - rho`.  This is an explicit hypothesis
of `thm:typewindow`, never an axiom. -/
def TypeWindowSemanticReduction : Prop :=
  ∀ (S : NS) (q : ℕ), S.q = q → 4 ≤ q → 2 ≤ S.Pleft.card →
    ∃ x : TypeVec q → ℕ → ℚ, Feasible q (pOf S q) x ∧
      ((S.W0 - (S.rho : ℤ) : ℤ) : ℝ) = (L0 q (pOf S q) x : ℝ)

/-- Explicit domination comparison between `C_T` and the full-Macaulay
profile constant `I_full`. -/
def TypeWindowDominatesFullMac : Prop :=
  ∀ (S : NS), 4 ≤ S.q → 2 ≤ S.Pleft.card →
    (Paper11.FullMac.I_full S : ℝ) -
        (S.Pleft.card : ℝ) * (GeneralProfileBands.Lp S : ℝ) ≤
      CT S.q (pOf S S.q)

/-- A coarse lower bound proving `sInf` is well-defined for every set in the
definition of `CT`. -/
lemma CT_bddBelow (q : ℕ) (p : Profile q) :
    BddBelow {v : ℝ | ∃ x : TypeVec q → ℕ → ℚ, Feasible q p x ∧
      v = (L0 q p x : ℝ)} := by
  classical
  refine ⟨(((pSum p : ℚ) * ((pSum p : ℚ) - 1) * ((q : ℚ) - 1)) -
      (pSum p : ℚ) * (pLp p : ℚ) -
      (q : ℚ) * ∑ τ : TypeVec q, (cap q p τ : ℚ) : ℚ), ?_⟩
  rintro v ⟨x, hx, rfl⟩
  rcases hx with ⟨hnonneg, hzero, hcap, -⟩
  have hterm : ∀ τ : TypeVec q, ∀ j ∈ Finset.Icc 2 q,
      -(q : ℚ) * x τ j ≤
        (((pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) - (q : ℚ)) * x τ j) := by
    intro τ j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjq⟩
    have hcoef : -((q : ℚ)) ≤
        (pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) - (q : ℚ) := by
      have hnj : (0 : ℚ) ≤ (pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) := by
        apply mul_nonneg (by positivity)
        have : (j : ℚ) ≤ (q : ℚ) := by exact_mod_cast hjq
        linarith
      linarith
    have hx0 : 0 ≤ x τ j := hnonneg τ j
    nlinarith
  have hsum_bound : ∀ τ : TypeVec q,
      (∑ j ∈ Finset.range (q + 1), x τ j) ≤ (cap q p τ : ℚ) := by
    intro τ
    by_cases hτ : IsType q p τ
    · exact hcap τ hτ
    · have hx0 : ∀ j, x τ j = 0 := by
        intro j
        exact hzero τ j (fun h => hτ h.1)
      simp [hx0]
  have hsum_nonneg : ∀ τ : TypeVec q, ∀ j ∈ Finset.Icc 2 q,
      (0 : ℚ) ≤ x τ j := fun τ j _ => hnonneg τ j
  -- Estimate the double sum term by term.
  have hlow : (∑ τ : TypeVec q, ∑ j ∈ Finset.Icc 2 q,
        (((pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) - (q : ℚ)) * x τ j)) ≥
      -(q : ℚ) * ∑ τ : TypeVec q, (cap q p τ : ℚ) := by
    have hinner : ∀ τ : TypeVec q,
        ∑ j ∈ Finset.Icc 2 q,
          (((pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) - (q : ℚ)) * x τ j) ≥
        -(q : ℚ) * ∑ j ∈ Finset.Icc 2 q, x τ j := by
      intro τ
      have hstep := Finset.sum_le_sum (fun j hj => hterm τ j hj)
      have hneg : (∑ j ∈ Finset.Icc 2 q, -(q : ℚ) * x τ j) =
          -(q : ℚ) * ∑ j ∈ Finset.Icc 2 q, x τ j := by
        rw [Finset.mul_sum]
      rw [hneg] at hstep
      exact hstep
    have hinner2 : ∀ τ : TypeVec q,
        (∑ j ∈ Finset.Icc 2 q, x τ j) ≤ (cap q p τ : ℚ) := by
      intro τ
      apply le_trans _ (hsum_bound τ)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · intro j _ _
        exact hnonneg τ j
    calc
      (∑ τ : TypeVec q, ∑ j ∈ Finset.Icc 2 q,
          (((pSum p : ℚ) * ((q : ℚ) - (j : ℚ)) - (q : ℚ)) * x τ j))
          ≥ ∑ τ : TypeVec q, -(q : ℚ) * ∑ j ∈ Finset.Icc 2 q, x τ j :=
        Finset.sum_le_sum (fun τ _ => hinner τ)
      _ ≥ ∑ τ : TypeVec q, -(q : ℚ) * (cap q p τ : ℚ) := by
        apply Finset.sum_le_sum
        intro τ _
        apply mul_le_mul_of_nonpos_left
        · exact hinner2 τ
        · have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
          linarith
      _ = -(q : ℚ) * ∑ τ : TypeVec q, (cap q p τ : ℚ) := by
        rw [Finset.mul_sum]
  -- Finish the bound in `ℚ`, then cast to `ℝ`.
  have hQ : (((pSum p : ℚ) * ((pSum p : ℚ) - 1) * ((q : ℚ) - 1)) -
      (pSum p : ℚ) * (pLp p : ℚ) -
      (q : ℚ) * ∑ τ : TypeVec q, (cap q p τ : ℚ)) ≤ L0 q p x := by
    unfold L0
    linarith [hlow]
  exact_mod_cast hQ

/-- **Theorem `thm:typewindow`** (conditional on the explicit semantic
reduction): for every semigroup `S` with `n ≥ 2`,
`W_0(S) - rho(S) ≥ C_T(p)`. -/
theorem thm_typewindow (hsem : TypeWindowSemanticReduction)
    (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    CT S.q (pOf S S.q) ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℝ) := by
  obtain ⟨x, hx, hobj⟩ := hsem S S.q rfl hq hn
  have hmem : ((S.W0 - (S.rho : ℤ) : ℤ) : ℝ) ∈
      {v : ℝ | ∃ x : TypeVec S.q → ℕ → ℚ, Feasible S.q (pOf S S.q) x ∧
        v = (L0 S.q (pOf S S.q) x : ℝ)} :=
    ⟨x, hx, hobj⟩
  exact csInf_le (CT_bddBelow S.q (pOf S S.q)) hmem

/-- **Theorem `thm:domination`** (conditional on the explicit comparison):
`C_T(p) ≥ I_full(p) - n L_p`. -/
theorem thm_domination (hdom : TypeWindowDominatesFullMac)
    (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (Paper11.FullMac.I_full S : ℝ) -
        (S.Pleft.card : ℝ) * (GeneralProfileBands.Lp S : ℝ) ≤
      CT S.q (pOf S S.q) :=
  hdom S hq hn

end

end TypeWindow
end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.TypeWindow.CT_bddBelow
#print axioms NumericalSemigroup.Paper12.TypeWindow.thm_typewindow
#print axioms NumericalSemigroup.Paper12.TypeWindow.thm_domination
