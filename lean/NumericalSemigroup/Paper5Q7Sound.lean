import Mathlib
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper5Assembly
import NumericalSemigroup.Depth7Capacity
import NumericalSemigroup.RationalLP

/-!
# Analytic soundness for the `q = 7` small-`n` relaxations of Paper 5

Deliverable of direction `d3` (member `m2`) of swarm `smy1hy0wy`
(`papers/wilf-general-profiles.tex`, Lemmas `lem:d7n267`, `lem:d7n345`
and the depth-seven assembly).

Contents:

1. **Linear-relaxation weak duality** (`lin_bound_of_dual`): if a primal
   vector satisfies the type-capacity, exact-length and condensed Macaulay
   constraints, and nonpositive dual weights satisfy the compressed dual
   inequalities, then the dual objective is a lower bound for the primal
   relaxation objective.
2. **Semigroup-side feasibility for `q = 7`, `p_6 = 0`** (`xOf_primal`):
   from a semigroup `S` and a cell satisfying the explicit arithmetic
   condition `CellGood`, the type counts `xOf S` (exact-length Apéry
   elements grouped by level-count type) form a primal-feasible point.
   This includes the exact multiset-type capacity bound (`capOf`), the
   `t`-multiset bound, and the Macaulay bands.
3. **Objective identity and cell rounding** (`linConst_add_primalObj_eq_gap`,
   `Pleft_card_add_Dtotal_le_mult`, `rounding_le_rho`): the relaxation
   objective plus the open-cell rounding correction is bounded above by
   `W_0 - Phi_7(n)`; `rounding_le_rho` proves the exact rational correction
   `lambda (n + D) + extra <= rho`.
4. **Concrete 24-cell arithmetic** (`cells24`,
   `cellGood_of_mem_cells24`, `exists_cell_of_mem`): the 24 breakpoint
   cells `{k/d : 1 <= d <= 6}` are defined explicitly, their boundary-free
   property is kernel-checked by `decide`, and every `alpha in [0,1)` is
   shown to lie in one of them with all floor/ceiling bounds of the LP.
5. **Soundness theorem** (`gap_nonneg_of_dual`,
   `lem_d7n267_n67_of_certCoverage`,
   `lem_d7n267_of_scaledCertCoverage`): a verified dual certificate with
   strict margin `> -1` proves `W_0(S) >= Phi_7(n)` for `n = 6,7`.
6. **Scaled-integer certificate interface** (`ScaledCert`,
   `ScaledCertCoverage`, `dualFeasible_of_scaled`,
   `scaled_hgt_of_margin`): exact `Nat`/`Int` dual data (common
   denominator `L`, nonnegative absolute weights and the two scaled
   inequalities checked by the data checker) imply the rational dual
   certificate and its strict margin.  `ScaledCertCoverage` is the precise
   coverage predicate that a `checkRecord`-style data verifier instantiates.
7. **Assembly** (`thm_depth7_of_scaledCertCoverage`,
   `thm_depth7_of_certCoverage`): depth-seven all-profile bound from the
   depth-six theorem, the `n = 3,4,5` input (direction `d2`) and the
   `n = 6,7` certificate coverage; `lem:d7n267` for `n = 2` is reused
   from `Paper5Assembly`.

All arithmetic is exact `ℕ`/`ℤ`/`ℚ`; there is no `native_decide`,
`sorry`, `admit`, or new axiom.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open scoped BigOperators
open NumericalSemigroup

namespace Paper5Q7Sound

noncomputable section

/-! ## 1. Linear-relaxation weak duality -/

structure Cell where
  isOpen : Bool
  ln : ℕ
  ld : ℕ
  un : ℕ
  ud : ℕ
  mn : ℕ
  md : ℕ
  en : ℕ
  ed : ℕ
  deriving Repr, DecidableEq

def Cell.lam (c : Cell) : ℚ := (c.ln : ℚ) / (c.ld : ℚ)
def Cell.upper (c : Cell) : ℚ := (c.un : ℚ) / (c.ud : ℚ)
def Cell.mu (c : Cell) : ℚ := (c.mn : ℚ) / (c.md : ℚ)
def Cell.extra (c : Cell) : ℚ := (c.en : ℚ) / (c.ed : ℚ)

def Jset : Finset ℕ := Finset.Icc 2 7

def H1Of (p : ℕ → ℕ) (w : ℕ) : ℕ :=
  (∑ j ∈ (Finset.Icc 1 (min w 5) : Finset ℕ), p j) - 1

def Bchoose (n r : ℕ) : ℕ := Nat.choose (n + r - 2) r

def hCoeff (H1 : ℕ → ℕ) (yH : ℕ → ℕ → ℚ) (r j : ℕ) : ℚ :=
  ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
    if j ≤ min 7 (r + w - 1) then
      (r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)
    else 0

/-- `h_r^{(w)}` as a function of a primal vector `x`. -/
def hVal {τ : Type*} [Fintype τ] (x : τ → ℕ → ℚ) (rOf : τ → ℕ)
    (w r : ℕ) : ℚ :=
  ∑ τ, ∑ j ∈ Jset,
    if rOf τ = r ∧ j ≤ min 7 (r + w - 1) then x τ j else 0

structure Primal (τ : Type*) [Fintype τ] (n : ℕ)
    (rOf : τ → ℕ) (loOf hiOf : τ → ℕ) (capOf : τ → ℕ)
    (H1 : ℕ → ℕ) (x : τ → ℕ → ℚ) : Prop where
  rOf_mem : ∀ τ, rOf τ ∈ (Finset.Icc 2 7 : Finset ℕ)
  nonneg : ∀ τ j, 0 ≤ x τ j
  support : ∀ τ j, j ∈ Jset → (j < loOf τ ∨ hiOf τ < j) → x τ j = 0
  cap : ∀ τ, (∑ j ∈ Jset, x τ j) ≤ (capOf τ : ℚ)
  rsum : ∀ r, r ∈ (Finset.Icc 2 7 : Finset ℕ) →
    (∑ τ, ∑ j ∈ Jset, if rOf τ = r then x τ j else 0) ≤
      (Bchoose n r : ℚ)
  band : ∀ w, w ∈ (Finset.Icc 1 7 : Finset ℕ) →
    ∀ r, r ∈ (Finset.Icc 2 7 : Finset ℕ) →
    (r : ℚ) * hVal x rOf w r ≤
      if r = 2 then ((H1 w + 1 : ℕ) : ℚ) * (H1 w : ℚ)
      else ((H1 w + r - 1 : ℕ) : ℚ) * hVal x rOf w (r - 1)

def DualFeasible {τ : Type*} [Fintype τ] (n : ℕ) (c : Cell)
    (rOf : τ → ℕ) (loOf hiOf : τ → ℕ) (H1 : ℕ → ℕ)
    (x : τ → ℕ → ℚ) (yType : τ → ℚ) (yR : ℕ → ℚ) (yH : ℕ → ℕ → ℚ) : Prop :=
  (∀ τ, yType τ ≤ 0) ∧ (∀ r, yR r ≤ 0) ∧
  (∀ w rr, yH w rr ≤ 0) ∧
  (∀ w rr, 8 ≤ rr → yH w rr = 0) ∧
  (∀ τ j, j ∈ Jset → loOf τ ≤ j → j ≤ hiOf τ → x τ j ≠ 0 →
    yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j ≤
      ((n : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam)

def linConst (n : ℕ) (Phi : ℤ) (p : ℕ → ℕ) (lam : ℚ) : ℚ :=
  (n : ℚ) * ((n : ℚ) - 1) * 6 - (Phi : ℚ) + lam * n -
    n * (∑ j ∈ (Finset.Icc 1 5 : Finset ℕ),
      (((j : ℚ) - 1) * (p j : ℚ)))

def dualObj {τ : Type*} [Fintype τ] (n : ℕ) (rOf : τ → ℕ)
    (capOf : τ → ℕ) (H1 : ℕ → ℕ) (yType : τ → ℚ) (yR : ℕ → ℚ)
    (yH : ℕ → ℕ → ℚ) : ℚ :=
  (∑ τ, yType τ * (capOf τ : ℚ)) +
  (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ), yR r * (Bchoose n r : ℚ)) +
  (∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
    yH w 2 * (((H1 w + 1 : ℕ) : ℚ) * (H1 w : ℚ)))

def primalObj {τ : Type*} [Fintype τ] (n : ℕ) (c : Cell)
    (x : τ → ℕ → ℚ) : ℚ :=
  ∑ τ, ∑ j ∈ Jset, (((n : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam) * x τ j

/-! ### Small summation helpers -/

private lemma sum_if_eq_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ℕ} {f : ι → ℕ} (hf : ∀ i, f i ∈ s) (g : ι → ℚ) :
    (∑ i, ∑ r ∈ s, if f i = r then g i else 0) = ∑ i, g i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro r hr hne
    rw [if_neg (Ne.symm hne)]
  · intro hnot
    exact False.elim (hnot (hf i))

private lemma sum_if_eq_mul_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ℕ} {f : ι → ℕ} {g : ι → ℚ} {h : ℕ → ℚ}
    (hf : ∀ i, f i ∈ s) :
    (∑ i, g i * h (f i)) =
      ∑ r ∈ s, (∑ i, if f i = r then g i else 0) * h r := by
  calc
    (∑ i, g i * h (f i))
        = ∑ i, (∑ r ∈ s, if f i = r then g i else 0) * h (f i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single (f i)]
          · simp
          · intro r hr hne
            rw [if_neg (Ne.symm hne)]
          · intro hnot; exact False.elim (hnot (hf i))
    _ = ∑ i, ∑ r ∈ s, (if f i = r then g i else 0) * h r := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          by_cases h : f i = r <;> simp [h]
    _ = ∑ r ∈ s, ∑ i, (if f i = r then g i else 0) * h r := by
          rw [Finset.sum_comm]
    _ = ∑ r ∈ s, (∑ i, if f i = r then g i else 0) * h r := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.sum_mul]

private lemma sum_Icc2_7 (f : ℕ → ℚ) :
    (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ), f r) =
      f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [show (7 : ℕ) = 6 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 6 + 1)]
  simp only [show (6 : ℕ) = 5 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 5 + 1)]
  simp only [show (5 : ℕ) = 4 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 4 + 1)]
  simp only [show (4 : ℕ) = 3 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 3 + 1)]
  simp only [show (3 : ℕ) = 2 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 2 + 1)]
  norm_num

private lemma sum_Icc3_7 (f : ℕ → ℚ) :
    (∑ r ∈ (Finset.Icc 3 7 : Finset ℕ), f r) =
      f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [show (7 : ℕ) = 6 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 6 + 1)]
  simp only [show (6 : ℕ) = 5 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 5 + 1)]
  simp only [show (5 : ℕ) = 4 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 4 + 1)]
  simp only [show (4 : ℕ) = 3 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 3 + 1)]
  norm_num

/-! ### Weak duality proof -/

theorem lin_bound_of_dual {τ : Type*} [Fintype τ] (n : ℕ) (c : Cell)
    (Phi : ℤ) (p : ℕ → ℕ) (rOf : τ → ℕ) (loOf hiOf capOf : τ → ℕ)
    (H1 : ℕ → ℕ) (x : τ → ℕ → ℚ) (yType : τ → ℚ) (yR : ℕ → ℚ)
    (yH : ℕ → ℕ → ℚ)
    (hx : Primal τ n rOf loOf hiOf capOf H1 x)
    (hdual : DualFeasible n c rOf loOf hiOf H1 x yType yR yH) :
    linConst n Phi p c.lam + dualObj n rOf capOf H1 yType yR yH ≤
      linConst n Phi p c.lam + primalObj n c x := by
  classical
  -- Termwise dual-feasibility step.
  have hterm : (∑ τ, ∑ j ∈ Jset,
      x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j)) ≤
      (∑ τ, ∑ j ∈ Jset,
        x τ j * (((n : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam)) := by
    apply Finset.sum_le_sum
    intro τ hτ
    apply Finset.sum_le_sum
    intro j hj
    by_cases hzero : x τ j = 0
    · simp [hzero]
    · have hpos : 0 < x τ j := lt_of_le_of_ne (hx.nonneg τ j) (Ne.symm hzero)
      have hnotsupp : ¬ (j < loOf τ ∨ hiOf τ < j) := by
        intro hsupp; exact hzero (hx.support τ j hj hsupp)
      have hlo : loOf τ ≤ j := by omega
      have hhi : j ≤ hiOf τ := by omega
      exact mul_le_mul_of_nonneg_left
        (hdual.2.2.2.2 τ j hj hlo hhi hzero) (le_of_lt hpos)
  -- Expand the LHS.
  have hexpand :
      (∑ τ, ∑ j ∈ Jset,
        x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j)) =
      (∑ τ, (yType τ) * (∑ j ∈ Jset, x τ j)) +
      (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) +
      (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) := by
    have h1 : (∑ τ, ∑ j ∈ Jset,
        x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j)) =
        (∑ τ, ∑ j ∈ Jset, x τ j * yType τ) +
        (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) +
        (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) := by
      have hA : (∑ τ, ∑ j ∈ Jset,
          x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j)) =
          ∑ τ, ((∑ j ∈ Jset, x τ j * yType τ) +
            (∑ j ∈ Jset, x τ j * yR (rOf τ)) +
            (∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j)) := by
        apply Finset.sum_congr rfl
        intro τ _
        have hpt : ∀ j, x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j) =
            x τ j * yType τ + x τ j * yR (rOf τ) +
              x τ j * hCoeff H1 yH (rOf τ) j := by
          intro j; ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hA, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have htype' : (∑ τ, ∑ j ∈ Jset, x τ j * yType τ) =
        ∑ τ, (yType τ) * (∑ j ∈ Jset, x τ j) := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1, htype']
  -- Type-capacity part.
  have htype : (∑ τ, yType τ * (capOf τ : ℚ)) ≤
      (∑ τ, yType τ * (∑ j ∈ Jset, x τ j)) := by
    apply Finset.sum_le_sum
    intro τ hτ
    exact mul_le_mul_of_nonpos_left (hx.cap τ) (hdual.1 τ)
  -- Exact-length part.
  have hrsum : (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ), yR r * (Bchoose n r : ℚ)) ≤
      (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) := by
    have hgroup :
        (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) =
        ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
          yR r * (∑ τ, ∑ j ∈ Jset, if rOf τ = r then x τ j else 0) := by
      have h1 : ∀ τ, (∑ j ∈ Jset, x τ j * yR (rOf τ)) =
          (∑ j ∈ Jset, x τ j) * yR (rOf τ) := by
        intro τ; rw [Finset.sum_mul]
      simp_rw [h1]
      have hswap := sum_if_eq_mul_swap (s := (Finset.Icc 2 7 : Finset ℕ))
        (f := rOf) (g := fun τ => ∑ j ∈ Jset, x τ j) (h := yR) hx.rOf_mem
      rw [hswap]
      apply Finset.sum_congr rfl
      intro r hr
      have hinner : (∑ τ, if rOf τ = r then (∑ j ∈ Jset, x τ j) else 0) =
          ∑ τ, ∑ j ∈ Jset, if rOf τ = r then x τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases h : rOf τ = r
        · simp [h]
        · simp [h]
      rw [hinner]
      ring
    rw [hgroup]
    apply Finset.sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonpos_left (hx.rsum r hr) (hdual.2.1 r)
  -- Macaulay / h-row part.
  have hh : (∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
      yH w 2 * (((H1 w + 1 : ℕ) : ℚ) * (H1 w : ℚ))) ≤
      (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) := by
    let F : τ → ℕ → ℕ → ℚ := fun τ j w =>
      if j ≤ min 7 (rOf τ + w - 1) then
        (rOf τ : ℚ) * yH w (rOf τ) -
          ((H1 w + rOf τ : ℕ) : ℚ) * yH w (rOf τ + 1)
      else 0
    have hExpandW :
        (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) =
        ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ), ∑ τ, ∑ j ∈ Jset, x τ j * F τ j w := by
      have h1 : ∀ τ j, x τ j * hCoeff H1 yH (rOf τ) j =
          ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ), x τ j * F τ j w := by
        intro τ j
        simp only [hCoeff, F]
        rw [Finset.mul_sum]
      simp_rw [h1]
      calc
        (∑ τ, ∑ j ∈ Jset, ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ), x τ j * F τ j w)
            = ∑ τ, ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ), ∑ j ∈ Jset, x τ j * F τ j w := by
              apply Finset.sum_congr rfl
              intro τ _
              exact Finset.sum_comm
        _ = ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ), ∑ τ, ∑ j ∈ Jset, x τ j * F τ j w := by
              exact Finset.sum_comm
    rw [hExpandW]
    apply Finset.sum_le_sum
    intro w hw
    -- For fixed w, group the inner sum by the radius `r = rOf τ`.
    have hInner :
        (∑ τ, ∑ j ∈ Jset, x τ j * F τ j w) =
        ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
          ((r : ℚ) * yH w r * hVal x rOf w r -
            ((H1 w + r : ℕ) : ℚ) * yH w (r + 1) * hVal x rOf w r) := by
      have hpt : ∀ τ j,
          x τ j * F τ j w =
          ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
            if rOf τ = r then
              x τ j * (if j ≤ min 7 (r + w - 1) then
                (r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)
               else 0)
            else 0 := by
        intro τ j
        rw [Finset.sum_eq_single (rOf τ)]
        · simp only [F, ite_true]
        · intro r hr hne
          rw [if_neg (Ne.symm hne)]
        · intro hnot
          exact False.elim (hnot (hx.rOf_mem τ))
      simp_rw [hpt]
      calc
        (∑ τ, ∑ j ∈ Jset, ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
            if rOf τ = r then
              x τ j * (if j ≤ min 7 (r + w - 1) then
                (r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)
               else 0)
            else 0)
            = ∑ τ, ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ), ∑ j ∈ Jset,
                if rOf τ = r then
                  x τ j * (if j ≤ min 7 (r + w - 1) then
                    (r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)
                   else 0)
                else 0 := by
              apply Finset.sum_congr rfl
              intro τ _
              exact Finset.sum_comm
        _ = ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ), ∑ τ, ∑ j ∈ Jset,
                if rOf τ = r then
                  x τ j * (if j ≤ min 7 (r + w - 1) then
                    (r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)
                   else 0)
                else 0 := by
              exact Finset.sum_comm
        _ = ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
              ((r : ℚ) * yH w r * hVal x rOf w r -
                ((H1 w + r : ℕ) : ℚ) * yH w (r + 1) * hVal x rOf w r) := by
              apply Finset.sum_congr rfl
              intro r hr
              have hfactor : ∀ τ j,
                  (if rOf τ = r then
                    x τ j * (if j ≤ min 7 (r + w - 1) then
                      (r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)
                     else 0)
                   else 0) =
                  ((r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)) *
                    (if rOf τ = r ∧ j ≤ min 7 (r + w - 1) then x τ j else 0) := by
                intro τ j
                by_cases h : rOf τ = r
                · by_cases hjw : j ≤ min 7 (r + w - 1)
                  · simp [h, hjw]; ring
                  · simp [h, hjw]
                · simp [h]
              simp_rw [hfactor]
              rw [hVal]
              have hfac :
                  (∑ τ, ∑ j ∈ Jset,
                    ((r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)) *
                      (if rOf τ = r ∧ j ≤ min 7 (r + w - 1) then x τ j else 0)) =
                  ((r : ℚ) * yH w r - ((H1 w + r : ℕ) : ℚ) * yH w (r + 1)) *
                    (∑ τ, ∑ j ∈ Jset,
                      if rOf τ = r ∧ j ≤ min 7 (r + w - 1) then x τ j else 0) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro τ _
                rw [Finset.mul_sum]
              rw [hfac]
              ring
    rw [hInner]
    -- Reindex the grouped sum by the row index `rr = r` (rather than the
    -- variable-type index).  The term for `rr = 2` is `yH w 2 * 2 h_2`;
    -- for `rr >= 3` it is `yH w rr * (rr h_rr - (H1+r-1) h_{r-1})`.
    have hReindex :
        (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
          ((r : ℚ) * yH w r * hVal x rOf w r -
            ((H1 w + r : ℕ) : ℚ) * yH w (r + 1) * hVal x rOf w r)) =
        yH w 2 * (2 * hVal x rOf w 2) +
          ∑ r ∈ (Finset.Icc 3 7 : Finset ℕ),
            yH w r * ((r : ℚ) * hVal x rOf w r -
              ((H1 w + r - 1 : ℕ) : ℚ) * hVal x rOf w (r - 1)) := by
      let h : ℕ → ℚ := fun r => hVal x rOf w r
      have h8 : yH w 8 = 0 := hdual.2.2.2.1 w 8 (by norm_num)
      -- Expand both finite sums to six/five terms.
      have hL := sum_Icc2_7 (fun r => (r : ℚ) * yH w r * h r -
        ((H1 w + r : ℕ) : ℚ) * yH w (r + 1) * h r)
      have hR := sum_Icc3_7 (fun r => yH w r * ((r : ℚ) * h r -
        ((H1 w + r - 1 : ℕ) : ℚ) * h (r - 1)))
      rw [hL, hR]
      have e3 : ((H1 w + 3 - 1 : ℕ) : ℚ) = ((H1 w + 2 : ℕ) : ℚ) := by
        rfl
      have e4 : ((H1 w + 4 - 1 : ℕ) : ℚ) = ((H1 w + 3 : ℕ) : ℚ) := by
        rfl
      have e5 : ((H1 w + 5 - 1 : ℕ) : ℚ) = ((H1 w + 4 : ℕ) : ℚ) := by
        rfl
      have e6 : ((H1 w + 6 - 1 : ℕ) : ℚ) = ((H1 w + 5 : ℕ) : ℚ) := by
        rfl
      have e7 : ((H1 w + 7 - 1 : ℕ) : ℚ) = ((H1 w + 6 : ℕ) : ℚ) := by
        rfl
      simp only [e3, e4, e5, e6, e7, h8]
      ring
    rw [hReindex]
    -- Bound the two pieces.
    have hpart2 : 0 ≤
        ∑ r ∈ (Finset.Icc 3 7 : Finset ℕ),
          yH w r * ((r : ℚ) * hVal x rOf w r -
            ((H1 w + r - 1 : ℕ) : ℚ) * hVal x rOf w (r - 1)) := by
      apply Finset.sum_nonneg
      intro r hr
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr7 : r ≤ 7 := (Finset.mem_Icc.mp hr).2
      have hb := hx.band w hw r (Finset.mem_Icc.mpr ⟨by omega, hr7⟩)
      have hbne : r ≠ 2 := by omega
      simp only [if_false, hbne] at hb
      have hrow : (r : ℚ) * hVal x rOf w r -
          ((H1 w + r - 1 : ℕ) : ℚ) * hVal x rOf w (r - 1) ≤ 0 := by
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (hdual.2.2.1 w r) hrow
    have hpart1 : yH w 2 * (((H1 w + 1 : ℕ) : ℚ) * (H1 w : ℚ)) ≤
        yH w 2 * (2 * hVal x rOf w 2) := by
      have hb := hx.band w hw 2 (by simp)
      have hb' : (2 : ℚ) * hVal x rOf w 2 ≤
          ((H1 w + 1 : ℕ) : ℚ) * (H1 w : ℚ) := by simpa using hb
      exact mul_le_mul_of_nonpos_left hb' (hdual.2.2.1 w 2)
    linarith
  -- Assemble the three lower bounds.
  have hsum : dualObj n rOf capOf H1 yType yR yH ≤
      (∑ τ, yType τ * (∑ j ∈ Jset, x τ j)) +
      (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) +
      (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) := by
    unfold dualObj
    linarith
  have hprimal : primalObj n c x =
      ∑ τ, ∑ j ∈ Jset, x τ j * (((n : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam) := by
    unfold primalObj
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcomb : (∑ τ, yType τ * (∑ j ∈ Jset, x τ j)) +
      (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) +
      (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) ≤
      primalObj n c x := by
    rw [hprimal]
    -- Insert `hexpand` and `hterm`.
    have hterm' : (∑ τ, ∑ j ∈ Jset,
        x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j)) ≤
        ∑ τ, ∑ j ∈ Jset, x τ j * (((n : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam) := hterm
    rw [hexpand] at hterm'
    exact hterm'
  linarith



abbrev Idx := Fin 5 → Fin 8

def idxSum (i : Idx) : ℕ := ∑ u : Fin 5, (i u : ℕ)
def ValidIdx (i : Idx) : Prop := idxSum i ∈ (Finset.Icc 2 7 : Finset ℕ)
abbrev TypeIdx := {i : Idx // ValidIdx i}

noncomputable instance typeIdxDecEq : DecidableEq TypeIdx := by
  classical exact inferInstance
noncomputable instance typeIdxFintype : Fintype TypeIdx := by
  classical exact Subtype.fintype _

def cnt (τ : TypeIdx) (u : Fin 5) : ℕ := (τ.1 u : ℕ)
def rOf (τ : TypeIdx) : ℕ := idxSum τ.1
def sumLev (τ : TypeIdx) : ℕ := ∑ u : Fin 5, (u.1 + 1) * cnt τ u
def n1Of (τ : TypeIdx) : ℕ := cnt τ 0

lemma rOf_mem (τ : TypeIdx) : rOf τ ∈ (Finset.Icc 2 7 : Finset ℕ) := τ.2
lemma rOf_le_seven (τ : TypeIdx) : rOf τ ≤ 7 := (Finset.mem_Icc.mp τ.2).2
lemma rOf_ge_two (τ : TypeIdx) : 2 ≤ rOf τ := (Finset.mem_Icc.mp τ.2).1

def bOf (S : NS) (u : Fin 5) : ℕ :=
  if u.1 = 0 then S.p 1 - 1 else S.p (u.1 + 1)

def capOf (S : NS) (τ : TypeIdx) : ℕ :=
  ∏ u : Fin 5, Nat.choose (bOf S u + cnt τ u - 1) (cnt τ u)

def Bset7 (S : NS) : Finset ℕ := S.Pleft.erase S.mult


noncomputable def BleJ (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (Bset7 S).filter (fun a => S.inLevel j a)

noncomputable def Ble (S : NS) (u : Fin 5) : Finset ℕ := BleJ S (u.1 + 1)

lemma mem_BleJ {S : NS} {j : ℕ} {a : ℕ} :
    a ∈ BleJ S j ↔ a ∈ Bset7 S ∧ S.inLevel j a := by
  classical
  unfold BleJ
  rw [Finset.mem_filter]

lemma mem_Ble {S : NS} {u : Fin 5} {a : ℕ} :
    a ∈ Ble S u ↔ a ∈ Bset7 S ∧ S.inLevel (u.1 + 1) a :=
  mem_BleJ

lemma mem_Bset7 {S : NS} {a : ℕ} :
    a ∈ Bset7 S ↔ a ∈ S.Pleft ∧ a ≠ S.mult := by
  classical
  unfold Bset7
  rw [Finset.mem_erase]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma mult_mem_Pleft7 {S : NS} (hq : S.q = 7) : S.mult ∈ S.Pleft := by
  have hprim : S.IsPrimitive S.mult := by
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, ?_⟩
  rw [S.conductor_eq_q_mul_sub_rho, hq]
  have := S.rho_lt_mult
  have := S.mult_pos
  omega

lemma Pleft_mem_S7 {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : a ∈ S :=
  ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

lemma Pleft_primitive7 {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1

lemma Pleft_lt_conductor7 {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

lemma Pleft_eq_biUnion_Plevel (S : NS) (hq : S.q = 7) :
    S.Pleft = (Finset.Icc 1 6).biUnion S.Plevel := by
  have h := GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S (by omega : 2 ≤ S.q)
  simpa [hq] using h

lemma exists_Fin5_ble {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) {a : ℕ}
    (ha : a ∈ Bset7 S) : ∃ u : Fin 5, a ∈ Ble S u := by
  classical
  have hP := (mem_Bset7.mp ha).1
  have hmem := Pleft_eq_biUnion_Plevel S hq ▸ hP
  rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, haj⟩
  have hj' := Finset.mem_Icc.mp hj
  have hj6 : j ≠ 6 := by
    intro h
    subst h
    have hpos : 0 < S.p 6 := by
      simpa [NS.p] using (Finset.card_pos.mpr ⟨a, haj⟩)
    omega
  have hj15 : j ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  let u : Fin 5 := ⟨j - 1, by omega⟩
  refine ⟨u, ?_⟩
  have hu : u.1 + 1 = j := by dsimp [u]; omega
  unfold Ble BleJ
  rw [hu]
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rw [mem_Bset7]
    refine ⟨?_, ?_⟩
    · exact hP
    · intro h
      exact (mem_Bset7.mp ha).2 h
  · exact ((S.mem_Plevel).1 haj).2.1

lemma BleJ_eq_Plevel_erase {S : NS} (hq : S.q = 7) {j : ℕ}
    (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    BleJ S j = (S.Plevel j).erase S.mult := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hlev⟩
    rcases mem_Bset7.mp hxB with ⟨hxP, hxne⟩
    have hprim := Pleft_primitive7 hxP
    have hxS := Pleft_mem_S7 hxP
    rw [Finset.mem_erase]
    refine ⟨hxne, ?_⟩
    exact (S.mem_Plevel).2 ⟨hxS, hlev, (S.mem_primitives).2 hprim⟩
  · intro hx
    unfold BleJ
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne, hxPle⟩
    rcases (S.mem_Plevel).1 hxPle with ⟨hxS, hlev, hprimMem⟩
    have hprim := (S.mem_primitives).1 hprimMem
    have hxltc : x < S.conductor :=
      GeneralProfileBands.Plevel_lt_conductor_gen (S := S) hj1 (by omega) hxPle
    rw [Finset.mem_filter]
    refine ⟨?_, hlev⟩
    rw [mem_Bset7]
    exact ⟨(S.mem_Pleft).2 ⟨hprimMem, hxltc⟩, hxne⟩

lemma Ble_card {S : NS} (hq : S.q = 7) (u : Fin 5) :
    (Ble S u).card = bOf S u := by
  classical
  have hu1 : 1 ≤ u.1 + 1 := by omega
  have hu5 : u.1 + 1 ≤ 5 := by omega
  change (BleJ S (u.1 + 1)).card = bOf S u
  rw [BleJ_eq_Plevel_erase hq hu1 hu5]
  unfold bOf
  have hlevelm : S.inLevel 1 S.mult := by
    unfold NS.inLevel
    have := S.rho_lt_mult; have := S.mult_pos; omega
  have hmultP1 : S.mult ∈ S.Plevel 1 := by
    refine (S.mem_Plevel).2 ⟨S.mult_mem, hlevelm, (S.mem_primitives).2 ?_⟩
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  by_cases hu0 : u.1 = 0
  · have hu : u.1 + 1 = 1 := by omega
    rw [hu]
    simp only [hu0, ite_true]
    rw [Finset.card_erase_of_mem hmultP1]
    rfl
  · have hu : u.1 + 1 ≥ 2 := by omega
    have hne : S.mult ∉ S.Plevel (u.1 + 1) := by
      intro hm
      have hlev := ((S.mem_Plevel).1 hm).2.1
      exact (by omega : u.1 + 1 ≠ 1) (Section5.inLevel_unique hlev hlevelm)
    rw [Finset.erase_eq_of_notMem hne]
    have hnot0 : ¬ (u.1 = 0) := hu0
    simp only [hnot0, ite_false]
    rfl


noncomputable def levelFilter (S : NS) (u : Fin 5) (M : Multiset ℕ) : Multiset ℕ := by
  classical
  exact Multiset.filter (fun a => S.inLevel (u.1 + 1) a) M

lemma mem_levelFilter {S : NS} {u : Fin 5} {M : Multiset ℕ} {a : ℕ} :
    a ∈ levelFilter S u M ↔ a ∈ M ∧ S.inLevel (u.1 + 1) a := by
  classical
  unfold levelFilter
  rw [Multiset.mem_filter]

noncomputable def symCount (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r) : ℕ := by
  classical
  exact Multiset.countP (fun a => S.inLevel (u.1 + 1) a) (m : Multiset ℕ)

lemma symCount_le_card (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r) :
    symCount S u m ≤ r := by
  classical
  unfold symCount
  exact (Multiset.countP_le_card _ _).trans_eq m.property

lemma symCount_lt8 (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r) (hr : r ≤ 7) :
    symCount S u m < 8 := by
  have := symCount_le_card S u m
  omega

noncomputable def idxOfSym (S : NS) {r : ℕ} (m : Sym ℕ r) : Idx :=
  fun u => if h : symCount S u m < 8 then ⟨symCount S u m, h⟩ else 0

lemma idxOfSym_apply (S : NS) {r : ℕ} (m : Sym ℕ r) (hr : r ≤ 7) (u : Fin 5) :
    (idxOfSym S m u : ℕ) = symCount S u m := by
  unfold idxOfSym
  simp [symCount_lt8 S u m hr]

lemma symCount_eq_sum_ble {S : NS} {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset7 S) (u : Fin 5) :
    symCount S u m = ∑ a ∈ Ble S u, Multiset.count a (m : Multiset ℕ) := by
  classical
  unfold symCount
  rw [Multiset.countP_eq_card_filter]
  let p : ℕ → Prop := fun a => S.inLevel (u.1 + 1) a
  have hmem : ∀ a ∈ Multiset.filter p (m : Multiset ℕ), a ∈ Ble S u := by
    intro a ha
    rw [Multiset.mem_filter] at ha
    rw [mem_Ble]
    exact ⟨hm a ha.1, ha.2⟩
  have hsum := Multiset.sum_count_eq_card (s := Ble S u)
    (m := Multiset.filter p (m : Multiset ℕ)) hmem
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro a ha
  have hpa : p a := (mem_Ble.mp ha).2
  rw [Multiset.count_filter]
  simp [hpa]

lemma sum_symCount_eq {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset7 S) :
    (∑ u : Fin 5, symCount S u m) = r := by
  classical
  simp_rw [symCount_eq_sum_ble m hm]
  -- union of `Ble S u` is `Bset7 S`
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun u => Ble S u) := by
    intro u _ v _ huv
    change Disjoint (Ble S u) (Ble S v)
    rw [Finset.disjoint_left]
    intro a hau hav
    have h1 := (mem_Ble.mp hau).2
    have h2 := (mem_Ble.mp hav).2
    have hlevel := Section5.inLevel_unique h1 h2
    apply huv
    exact Fin.ext (by omega)
  have hunion : (Finset.univ : Finset (Fin 5)).biUnion (fun u => Ble S u) = Bset7 S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
      exact (mem_Ble.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_Fin5_ble hq hp6 ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hsw : (∑ u : Fin 5, ∑ a ∈ Ble S u, Multiset.count a (m : Multiset ℕ)) =
      ∑ a ∈ Bset7 S, Multiset.count a (m : Multiset ℕ) := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  rw [hsw]
  have hcard := Multiset.sum_count_eq_card (s := Bset7 S) (m := (m : Multiset ℕ)) hm
  rw [hcard]
  exact m.property

lemma sym_cast_val {α : Type*} {n m : ℕ} (h : n = m) (s : Sym α n) :
    ((h ▸ s : Sym α m) : Multiset α) = (s : Multiset α) := by
  subst h
  rfl

noncomputable def splitMultiset (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset7 S) : Multiset ↥(Ble S u) := by
  classical
  let p : ℕ → Prop := fun a => S.inLevel (u.1 + 1) a
  refine Multiset.pmap
    (fun a (ha : a ∈ Multiset.filter p (m : Multiset ℕ)) => ?_)
    (Multiset.filter p (m : Multiset ℕ)) (fun a ha => ha)
  rw [Multiset.mem_filter] at ha
  refine ⟨a, ?_⟩
  rw [mem_Ble]
  exact ⟨hm a ha.1, ha.2⟩

lemma splitMultiset_map_val (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset7 S) :
    Multiset.map Subtype.val (splitMultiset S u m hm) =
      levelFilter S u (m : Multiset ℕ) := by
  classical
  unfold splitMultiset levelFilter
  rw [Multiset.map_pmap]
  change Multiset.pmap (fun a (_ : a ∈ Multiset.filter (fun a => S.inLevel (u.1 + 1) a) (m : Multiset ℕ)) => a) _ _ = _
  rw [Multiset.pmap_eq_map]
  exact Multiset.map_id _

lemma splitMultiset_card (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset7 S) :
    (splitMultiset S u m hm).card = symCount S u m := by
  classical
  unfold splitMultiset symCount
  rw [Multiset.card_pmap, Multiset.countP_eq_card_filter]

noncomputable def splitSym (S : NS) (u : Fin 5) {r : ℕ} (m : Sym ℕ r)
    (hm : ∀ a ∈ m, a ∈ Bset7 S) : Sym ↥(Ble S u) (symCount S u m) :=
  ⟨splitMultiset S u m hm, splitMultiset_card S u m hm⟩

noncomputable def typeOfSym (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S)
    (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ)) : TypeIdx :=
  ⟨idxOfSym S m, by
    rw [ValidIdx, idxSum]
    have hsum1 : (∑ u : Fin 5, (idxOfSym S m u : ℕ)) = ∑ u : Fin 5, symCount S u m := by
      apply Finset.sum_congr rfl
      intro u _
      exact idxOfSym_apply S m (Finset.mem_Icc.mp hr).2 u
    have hsum : (∑ u : Fin 5, (idxOfSym S m u : ℕ)) = r := by
      rw [hsum1]
      exact sum_symCount_eq hq hp6 m hm
    rw [hsum]
    exact hr⟩

noncomputable def splitSymFixed (S : NS) (τ : TypeIdx) (m : Sym ℕ (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset7 S) (htype : idxOfSym S m = τ.1)
    (u : Fin 5) : Sym ↥(Ble S u) (cnt τ u) := by
  refine ⟨splitMultiset S u m hm, ?_⟩
  rw [splitMultiset_card]
  have hval : (idxOfSym S m u : ℕ) = (τ.1 u : ℕ) :=
    congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S m (rOf_le_seven τ) u] at hval
  exact hval

lemma splitSymFixed_map_val (S : NS) (τ : TypeIdx) (m : Sym ℕ (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset7 S) (htype : idxOfSym S m = τ.1) (u : Fin 5) :
    Multiset.map Subtype.val (splitSymFixed S τ m hm htype u : Multiset ↥(Ble S u)) =
      levelFilter S u (m : Multiset ℕ) := by
  unfold splitSymFixed
  exact splitMultiset_map_val S u m hm

lemma splitSymFixed_injective {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (τ : TypeIdx) {m m' : Sym ℕ (rOf τ)}
    (hm : ∀ a ∈ m, a ∈ Bset7 S) (hm' : ∀ a ∈ m', a ∈ Bset7 S)
    (htype : idxOfSym S m = τ.1) (htype' : idxOfSym S m' = τ.1)
    (h : ∀ u, splitSymFixed S τ m hm htype u = splitSymFixed S τ m' hm' htype' u) :
    m = m' := by
  classical
  -- First show the underlying multisets are equal.
  have hfilter : ∀ u : Fin 5,
      levelFilter S u (m : Multiset ℕ) =
        levelFilter S u (m' : Multiset ℕ) := by
    intro u
    have hsu := congrArg (fun s : Sym ↥(Ble S u) (cnt τ u) =>
      (s : Multiset ↥(Ble S u))) (h u)
    have hmv := congrArg (Multiset.map Subtype.val) hsu
    rw [splitSymFixed_map_val, splitSymFixed_map_val] at hmv
    exact hmv
  -- Show count inequality `m ≤ m'`.
  have hle : (m : Multiset ℕ) ≤ (m' : Multiset ℕ) := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ (m : Multiset ℕ)
    · obtain ⟨u, hu⟩ := exists_Fin5_ble hq hp6 (hm a ha)
      have hpa : S.inLevel (u.1 + 1) a := (mem_Ble.mp hu).2
      have hc := congrArg (fun M : Multiset ℕ => Multiset.count a M) (hfilter u)
      rw [show Multiset.count a (levelFilter S u (m : Multiset ℕ)) = Multiset.count a (m : Multiset ℕ) from by
        classical
        unfold levelFilter
        rw [Multiset.count_filter]
        simp [hpa],
        show Multiset.count a (levelFilter S u (m' : Multiset ℕ)) = Multiset.count a (m' : Multiset ℕ) from by
        classical
        unfold levelFilter
        rw [Multiset.count_filter]
        simp [hpa]] at hc
      exact le_of_eq hc
    · have hcount0 : Multiset.count a (m : Multiset ℕ) = 0 := by
        rw [Multiset.count_eq_zero]
        exact ha
      rw [hcount0]
      exact Nat.zero_le _
  have hcardle : (m' : Multiset ℕ).card ≤ (m : Multiset ℕ).card := by
    rw [show (m' : Multiset ℕ).card = rOf τ from m'.property,
      show (m : Multiset ℕ).card = rOf τ from m.property]
  exact Subtype.ext (Multiset.eq_of_le_of_card_le hle hcardle)

abbrev Target (S : NS) (τ : TypeIdx) : Type :=
  ∀ u : Fin 5, Sym ↥(Ble S u) (cnt τ u)

noncomputable def tupleOfSym (S : NS) (τ : TypeIdx) (m : Sym ℕ (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset7 S) (htype : idxOfSym S m = τ.1) : Target S τ :=
  fun u => splitSymFixed S τ m hm htype u

lemma cap_card_le (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) (τ : TypeIdx)
    (U : Finset (Sym ℕ (rOf τ)))
    (hm : ∀ m ∈ U, ∀ a ∈ m, a ∈ Bset7 S)
    (htype : ∀ m ∈ U, idxOfSym S m = τ.1) :
    U.card ≤ capOf S τ := by
  classical
  by_cases hUempty : U = ∅
  · simp [hUempty]
  · obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
    let fallback : Target S τ := tupleOfSym S τ m0 (hm m0 hm0) (htype m0 hm0)
    let f : Sym ℕ (rOf τ) → Target S τ := fun m =>
      if hU : m ∈ U then tupleOfSym S τ m (hm m hU) (htype m hU) else fallback
    have hmaps : Set.MapsTo f ↑U ↑(Finset.univ : Finset (Target S τ)) := by
      intro m _; simp
    have hinj : Set.InjOn f ↑U := by
      intro m hmU m' hmU' hff
      have hmUm : m ∈ U := hmU
      have hmUm' : m' ∈ U := hmU'
      have hfm : f m = tupleOfSym S τ m (hm m hmUm) (htype m hmUm) := by
        simp [f, hmUm]
      have hfm' : f m' = tupleOfSym S τ m' (hm m' hmUm') (htype m' hmUm') := by
        simp [f, hmUm']
      rw [hfm, hfm'] at hff
      exact splitSymFixed_injective hq hp6 τ (hm m hmUm) (hm m' hmUm')
        (htype m hmUm) (htype m' hmUm') (fun u => congrFun hff u)
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_univ] at hle
    refine hle.trans ?_
    change Fintype.card (Target S τ) ≤ capOf S τ
    unfold Target capOf
    rw [Fintype.card_pi]
    apply Finset.prod_le_prod
    intro u _
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, Ble_card hq u]

lemma exists_repSym (A : Finset ℕ) (r : ℕ) (x : ℕ)
    (hx : x ∈ Section5.sumExact A r) :
    ∃ m : Sym ℕ r, m ∈ A.sym r ∧ Depth5Bands.symSum m = x := by
  classical
  have h := hx
  rw [Depth5Bands.sumExact_eq_image_symSum] at h
  rcases Finset.mem_image.mp h with ⟨m, hm, hsum⟩
  exact ⟨m, hm, hsum⟩

noncomputable def repSym (A : Finset ℕ) {r : ℕ} (x : ℕ) : Sym ℕ r := by
  classical
  exact if hx : x ∈ Section5.sumExact A r then
    Classical.choose (exists_repSym A r x hx)
  else
    default

lemma repSym_mem (A : Finset ℕ) {r : ℕ} {x : ℕ}
    (hx : x ∈ Section5.sumExact A r) :
    repSym A (r := r) x ∈ A.sym r := by
  classical
  unfold repSym
  rw [dif_pos hx]
  exact (Classical.choose_spec (exists_repSym A r x hx)).1

lemma repSym_symSum (A : Finset ℕ) {r : ℕ} {x : ℕ}
    (hx : x ∈ Section5.sumExact A r) :
    Depth5Bands.symSum (repSym A (r := r) x) = x := by
  classical
  unfold repSym
  rw [dif_pos hx]
  exact (Classical.choose_spec (exists_repSym A r x hx)).2

lemma multiset_sum_mem_S {S : NS} {t : Multiset ℕ}
    (ht : ∀ a ∈ t, a ∈ S) : t.sum ∈ S := by
  classical
  induction t using Multiset.induction_on with
  | empty =>
      change (0 : ℕ) ∈ S.carrier
      exact S.zero_mem
  | cons a s ih =>
      rw [Multiset.sum_cons]
      have ha : a ∈ S.carrier := ht a (by simp)
      have hs : s.sum ∈ S.carrier :=
        ih (fun b hb => (ht b (by simp [hb]) : b ∈ S.carrier))
      exact S.add_mem ha hs

lemma repSym_mem_Bset {S : NS} (hq : S.q = 7) {j r x : ℕ}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset7 S := by
  classical
  have hxG' := (Depth5Gen.mem_gStratum).mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft r := hxG'.2.1
  have hxa : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxap : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
  have hamem := repSym_mem S.Pleft hxsum
  have hxsum_eq := repSym_symSum S.Pleft hxsum
  intro a ha
  have haP : a ∈ S.Pleft := (Finset.mem_sym_iff.mp hamem) a ha
  rw [mem_Bset7]
  refine ⟨haP, ?_⟩
  intro haeq
  subst haeq
  -- `a = mult`, write the multiset as `mult ::ₘ t`.
  have hmulmem : S.mult ∈ (repSym S.Pleft (r := r) x : Multiset ℕ) := ha
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmulmem
  have htS : ∀ b ∈ t, b ∈ S := by
    intro b hb
    have hb' : b ∈ (repSym S.Pleft (r := r) x : Multiset ℕ) := by
      rw [ht]
      exact Multiset.mem_cons_of_mem hb
    exact Pleft_mem_S7 ((Finset.mem_sym_iff.mp hamem) b hb')
  have hsumS : t.sum ∈ S := multiset_sum_mem_S htS
  have hxeq : x = S.mult + t.sum := by
    rw [← hxsum_eq]
    unfold Depth5Bands.symSum
    rw [ht]
    simp [Multiset.sum_cons, Nat.add_comm]
  have hxge : S.mult ≤ x := by omega
  have hsub : x - S.mult = t.sum := by omega
  have hnot : ¬ (x < S.mult ∨ x - S.mult ∉ S) := by
    intro hh
    rcases hh with hlt | hnotmem
    · omega
    · exact hnotmem (by rwa [hsub])
  exact hnot (S.mem_apery.mp hxap).2


noncomputable def stratumType (S : NS) (τ : TypeIdx) (j : ℕ) : Finset ℕ := by
  classical
  exact (Depth5Gen.gStratum S S.Pleft j (rOf τ)).filter
    (fun x => idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1)

noncomputable def xOf (S : NS) (τ : TypeIdx) (j : ℕ) : ℚ := by
  classical
  exact if j ∈ Jset then ((stratumType S τ j).card : ℚ) else 0

lemma idxSum_idxOfSym_of_mem_gStratum {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {j r x : ℕ} (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ))
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    idxSum (idxOfSym S (repSym S.Pleft (r := r) x)) = r := by
  classical
  have hxsum : x ∈ Section5.sumExact S.Pleft r :=
    (Depth5Gen.mem_gStratum.mp hxG).2.1
  have hsym : repSym S.Pleft (r := r) x ∈ S.Pleft.sym r := repSym_mem S.Pleft hxsum
  have hmB : ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset7 S :=
    repSym_mem_Bset hq hxG
  have hsumCount := sum_symCount_eq hq hp6 (repSym S.Pleft (r := r) x) hmB
  change (∑ u : Fin 5, (idxOfSym S (repSym S.Pleft (r := r) x) u : ℕ)) = r
  have hchange : (∑ u : Fin 5, (idxOfSym S (repSym S.Pleft (r := r) x) u : ℕ)) =
      ∑ u : Fin 5, symCount S u (repSym S.Pleft (r := r) x) := by
    apply Finset.sum_congr rfl
    intro u _
    exact idxOfSym_apply S (repSym S.Pleft (r := r) x) (Finset.mem_Icc.mp hr).2 u
  rw [hchange]
  exact hsumCount

lemma gStratum_eq_biUnion_stratumType (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {j r : ℕ} (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ)) :
    Depth5Gen.gStratum S S.Pleft j r =
      (Finset.univ.filter (fun τ : TypeIdx => rOf τ = r)).biUnion
        (fun τ => stratumType S τ j) := by
  classical
  ext x
  constructor
  · intro hxG
    have hsum_idx := idxSum_idxOfSym_of_mem_gStratum hq hp6 hr hxG
    let i : Idx := idxOfSym S (repSym S.Pleft (r := r) x)
    have hi : ValidIdx i := by
      rw [ValidIdx]
      rw [show idxSum i = r from hsum_idx]
      exact hr
    let τ0 : TypeIdx := ⟨i, hi⟩
    have hτ0r : rOf τ0 = r := by
      change idxSum i = r
      exact hsum_idx
    have hxτ : x ∈ stratumType S τ0 j := by
      change x ∈ (Depth5Gen.gStratum S S.Pleft j (rOf τ0)).filter
        (fun y => idxOfSym S (repSym S.Pleft (r := rOf τ0) y) = τ0.1)
      rw [hτ0r]
      exact Finset.mem_filter.mpr ⟨hxG, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨τ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0r⟩, hxτ⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨τ, hτmem, hxτ⟩
    have hτr : rOf τ = r := (Finset.mem_filter.mp hτmem).2
    unfold stratumType at hxτ
    have hx' := (Finset.mem_filter.mp hxτ).1
    rw [← hτr]
    exact hx'

lemma stratumType_disjoint (S : NS) (j : ℕ) {τ τ' : TypeIdx} (hne : τ ≠ τ') :
    Disjoint (stratumType S τ j) (stratumType S τ' j) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hx').2
  have hxG := (Finset.mem_filter.mp hx).1
  have hxG' := (Finset.mem_filter.mp hx').1
  have hm1 := (Depth5Gen.mem_gStratum.mp hxG)
  have hm2 := (Depth5Gen.mem_gStratum.mp hxG')
  have hr : rOf τ = rOf τ' := by
    by_contra h
    have hrle : rOf τ < rOf τ' ∨ rOf τ' < rOf τ := by omega
    rcases hrle with hlt | hlt
    · have hshort : x ∈ Section5.sumLe S.Pleft (rOf τ' - 1) := by
        rw [Section5.mem_sumLe]
        exact ⟨rOf τ, by omega, hm1.2.1⟩
      rcases hm2.2.2 with h0 | hnot
      · omega
      · exact hnot hshort
    · have hshort : x ∈ Section5.sumLe S.Pleft (rOf τ - 1) := by
        rw [Section5.mem_sumLe]
        exact ⟨rOf τ', by omega, hm2.2.1⟩
      rcases hm1.2.2 with h0 | hnot
      · omega
      · exact hnot hshort
  have h2' := h2
  rw [← hr] at h2'
  have heqidx : τ.1 = τ'.1 := by
    rw [← h1, ← h2']
  exact hne (Subtype.ext heqidx)

lemma sum_xOf_eq_gbeta {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {j r : ℕ} (hj : j ∈ Jset) (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ)) :
    (∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0) =
      (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hxeq : ∀ τ ∈ Finset.univ.filter (fun τ : TypeIdx => rOf τ = r),
      xOf S τ j = ((stratumType S τ j).card : ℚ) := by
    intro τ hτ
    unfold xOf
    rw [if_pos hj]
  rw [Finset.sum_congr rfl hxeq]
  rw [← Nat.cast_sum]
  congr 1
  let s := Finset.univ.filter (fun τ : TypeIdx => rOf τ = r)
  have hdisj : Set.PairwiseDisjoint (↑s : Set TypeIdx) (fun τ => stratumType S τ j) := by
    intro τ _ τ' _ hne
    exact stratumType_disjoint S j hne
  rw [← Finset.card_biUnion hdisj]
  rw [← gStratum_eq_biUnion_stratumType S hq hp6 hr]
  rfl

lemma Ble_pairwiseDisjoint (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun u => Ble S u) := by
  intro u _ v _ huv
  change Disjoint (Ble S u) (Ble S v)
  rw [Finset.disjoint_left]
  intro a hau hav
  have h1 := (mem_Ble.mp hau).2
  have h2 := (mem_Ble.mp hav).2
  have hlevel := Section5.inLevel_unique h1 h2
  apply huv
  exact Fin.ext (by omega)

lemma Ble_biUnion_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    (Finset.univ : Finset (Fin 5)).biUnion (fun u => Ble S u) = Bset7 S := by
  ext a
  constructor
  · intro ha
    rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
    exact (mem_Ble.mp hau).1
  · intro ha
    obtain ⟨u, hu⟩ := exists_Fin5_ble hq hp6 ha
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩

lemma symSum_eq_sum_ble (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S) :
    (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ) := by
  classical
  have hsubset : (∑ a ∈ (m : Multiset ℕ).toFinset,
        Multiset.count a (m : Multiset ℕ) • a) =
      ∑ a ∈ Bset7 S, Multiset.count a (m : Multiset ℕ) • a := by
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      exact hm a (Multiset.mem_toFinset.mp ha)
    · intro a haB ha_not
      have hcount0 : Multiset.count a (m : Multiset ℕ) = 0 := by
        rw [Multiset.count_eq_zero]
        intro ha
        exact ha_not (Multiset.mem_toFinset.mpr ha)
      simp [hcount0]
  have hmain : (m : Multiset ℕ).sum =
      ∑ a ∈ Bset7 S, Multiset.count a (m : Multiset ℕ) • a := by
    rw [Finset.sum_multiset_count]
    exact hsubset
  have hnat : Depth5Bands.symSum m =
      ∑ a ∈ Bset7 S, Multiset.count a (m : Multiset ℕ) * a := by
    unfold Depth5Bands.symSum
    simpa [nsmul_eq_mul] using hmain
  rw [hnat]
  push_cast
  rw [show Bset7 S = (Finset.univ : Finset (Fin 5)).biUnion (fun u => Ble S u) from
    (Ble_biUnion_eq S hq hp6).symm]
  rw [Finset.sum_biUnion (Ble_pairwiseDisjoint S hq hp6)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def levelWeight (S : NS) {r : ℕ} (m : Sym ℕ r) : ℕ :=
  ∑ u : Fin 5, (u.1 + 1) * symCount S u m

lemma levelWeight_eq_five (S : NS) {r : ℕ} (m : Sym ℕ r) :
    levelWeight S m =
      1 * symCount S 0 m + 2 * symCount S 1 m + 3 * symCount S 2 m +
        4 * symCount S 3 m + 5 * symCount S 4 m := by
  unfold levelWeight
  rw [Fin.sum_univ_five]
  norm_num

lemma symSum_lower_aux (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S) :
    (∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) ≥
      ∑ u : Fin 5,
        ((((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (symCount S u m : ℚ)) := by
  classical
  apply Finset.sum_le_sum
  intro u _
  -- pointwise element lower bound
  have hbnd : ∀ a ∈ Ble S u,
      (((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) -
          (if u = 0 then 0 else (S.rho : ℚ))) ≤ (a : ℚ) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have haB := (mem_Ble.mp ha).1
    by_cases hu0 : u = 0
    · subst hu0
      simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, ite_true, sub_zero]
      -- level 1 element of B = Pleft \ {m}; it is > m
      have haP := (mem_Bset7.mp haB).1
      have hne := (mem_Bset7.mp haB).2
      have haS := Pleft_mem_S7 haP
      have hpos := (Pleft_primitive7 haP).2.1
      have hmm := S.mult_le haS hpos
      have hgt : S.mult < a := lt_of_le_of_ne hmm (by omega)
      exact_mod_cast hgt.le
    · simp only [hu0, ite_false]
      have hlow := hlev.1
      have hsub : S.rho ≤ (u.1 + 1) * S.mult := by
        have hr := S.rho_lt_mult
        have hmpos := S.mult_pos
        have : S.mult ≤ (u.1 + 1) * S.mult := by
          have h1 : 1 ≤ u.1 + 1 := by omega
          calc S.mult = 1 * S.mult := (one_mul _).symm
            _ ≤ (u.1 + 1) * S.mult := Nat.mul_le_mul_right _ h1
        omega
      have hcast : (((u.1 + 1) * S.mult - S.rho : ℕ) : ℚ) =
          ((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
        rw [Nat.cast_sub hsub]
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hlow
  calc (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ))
      ≥ ∑ a ∈ Ble S u,
          ((((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) -
              (if u = 0 then 0 else (S.rho : ℚ))) *
            (Multiset.count a (m : Multiset ℕ) : ℚ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
    _ = (((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (∑ a ∈ Ble S u, (Multiset.count a (m : Multiset ℕ) : ℚ)) := by
        rw [Finset.mul_sum]
    _ = (((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (symCount S u m : ℚ) := by
        rw [← Nat.cast_sum, ← symCount_eq_sum_ble m hm u]

lemma symSum_lower_bound (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S) :
    (Depth5Bands.symSum m : ℚ) + ((r - symCount S 0 m : ℕ) : ℚ) * (S.rho : ℚ) ≥
      (levelWeight S m : ℚ) * (S.mult : ℚ) := by
  classical
  let c : Fin 5 → ℕ := fun u => symCount S u m
  let b : Fin 5 → ℚ := fun u =>
    (((u.1 + 1 : ℕ) : ℚ) * (S.mult : ℚ) -
      (if u = 0 then 0 else (S.rho : ℚ)))
  have h1 : (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ) :=
    symSum_eq_sum_ble S hq hp6 m hm
  have h2 : (∑ u : Fin 5, b u * (c u : ℚ)) ≤
      ∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ) := by
    exact symSum_lower_aux S hq hp6 m hm
  have hsum := sum_symCount_eq hq hp6 m hm
  have hsumQ : (c 0 : ℚ) + (c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) =
      (r : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hsum
    simp only [c]
    rw [Fin.sum_univ_five] at h
    norm_num at h
    linarith
  have hc0le : c 0 ≤ r := symCount_le_card S 0 m
  have hrsub : ((r - c 0 : ℕ) : ℚ) = (r : ℚ) - (c 0 : ℚ) :=
    Nat.cast_sub hc0le
  have hdiff : (r : ℚ) - (c 0 : ℚ) = (c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) := by
    linarith
  have hLHS : (∑ u : Fin 5, b u * (c u : ℚ)) =
      (levelWeight S m : ℚ) * (S.mult : ℚ) -
        (S.rho : ℚ) * ((c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ)) := by
    rw [Fin.sum_univ_five]
    simp only [b, c, levelWeight, Fin.sum_univ_five]
    norm_num
    ring
  have hsym : (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ) := h1
  rw [hsym, hrsub, hdiff]
  rw [hLHS] at h2
  linarith

lemma rho_le_mul_level (S : NS) {k : ℕ} (hk : 1 ≤ k) :
    S.rho ≤ k * S.mult := by
  have hmul : S.mult ≤ k * S.mult := by
    calc S.mult = 1 * S.mult := (one_mul _).symm
      _ ≤ k * S.mult := Nat.mul_le_mul_right S.mult hk
  exact S.rho_lt_mult.le.trans hmul

lemma symSum_upper_per_level (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S) (u : Fin 5) :
    (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) ≤
      ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ)) := by
  classical
  have hbnd : ∀ a ∈ Ble S u,
      (a : ℚ) ≤ (((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : ℕ) : ℚ) =
        ((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup.le
  calc (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ))
      ≤ ∑ a ∈ Ble S u,
          ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
            (Multiset.count a (m : Multiset ℕ) : ℚ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
    _ = ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (∑ a ∈ Ble S u, (Multiset.count a (m : Multiset ℕ) : ℚ))) := by
        rw [Finset.mul_sum]
    _ = ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) := by
        rw [← Nat.cast_sum, ← symCount_eq_sum_ble m hm u]

lemma symSum_upper_strict_level (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S) (u : Fin 5)
    (hpos : 0 < symCount S u m) :
    (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) <
      ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ)) := by
  classical
  have hbnd : ∀ a ∈ Ble S u,
      (a : ℚ) ≤ (((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : ℕ) : ℚ) =
        ((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup.le
  -- find an element with positive multiplicity
  have hsum_pos : 0 < ∑ a ∈ Ble S u, Multiset.count a (m : Multiset ℕ) := by
    rw [← symCount_eq_sum_ble m hm u]
    exact hpos
  have hne : (∑ a ∈ Ble S u, Multiset.count a (m : Multiset ℕ)) ≠ 0 := by omega
  obtain ⟨a0, ha0mem, hcount_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcount_pos : 0 < Multiset.count a0 (m : Multiset ℕ) := Nat.pos_of_ne_zero hcount_ne
  have hbnd_strict : (a0 : ℚ) <
      (((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    have hlev := (mem_Ble.mp ha0mem).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : ℕ) : ℚ) =
        ((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup
  have hle : ∀ a ∈ Ble S u,
      (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ) ≤
        ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (Multiset.count a (m : Multiset ℕ) : ℚ)) := by
    intro a ha
    exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
  have hlt : ∃ a ∈ Ble S u,
      (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ) <
        ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (Multiset.count a (m : Multiset ℕ) : ℚ)) := by
    refine ⟨a0, ha0mem, ?_⟩
    exact mul_lt_mul_of_pos_right hbnd_strict (Nat.cast_pos.mpr hcount_pos)
  have hstrict := Finset.sum_lt_sum hle hlt
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← symCount_eq_sum_ble m hm u] at hstrict
  exact hstrict

lemma symSum_upper_bound (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : ℕ} (m : Sym ℕ r) (hm : ∀ a ∈ m, a ∈ Bset7 S) (hrpos : 0 < r) :
    (Depth5Bands.symSum m : ℚ) + (S.rho : ℚ) <
      (((levelWeight S m + r : ℕ) : ℚ) * (S.mult : ℚ) -
        ((r - 1 : ℕ) : ℚ) * (S.rho : ℚ)) := by
  classical
  have h1 := symSum_eq_sum_ble S hq hp6 m hm
  have hleU : ∀ u : Fin 5,
      (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) ≤
        ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    fun u => symSum_upper_per_level S hq hp6 m hm u
  -- some level has positive count
  have hsum := sum_symCount_eq hq hp6 m hm
  have hne : (∑ u : Fin 5, symCount S u m) ≠ 0 := by omega
  obtain ⟨u0, _, hu0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu0pos : 0 < symCount S u0 m := Nat.pos_of_ne_zero hu0ne
  have hltU : ∃ u : Fin 5,
      (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) <
        ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) := by
    exact ⟨u0, symSum_upper_strict_level S hq hp6 m hm u0 hu0pos⟩
  have hstrict : (∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) <
      ∑ u : Fin 5,
        ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    Finset.sum_lt_sum (fun u _ => hleU u)
      (by
        obtain ⟨u0, hu0⟩ := hltU
        exact ⟨u0, Finset.mem_univ u0, hu0⟩)
  -- evaluate the RHS
  have hRHS : (∑ u : Fin 5,
      ((((u.1 + 2 : ℕ) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ))) =
      (((levelWeight S m + r : ℕ) : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ)) := by
    rw [Fin.sum_univ_five]
    simp only [levelWeight, Fin.sum_univ_five]
    have hsumQ : (symCount S 0 m : ℚ) + (symCount S 1 m : ℚ) +
        (symCount S 2 m : ℚ) + (symCount S 3 m : ℚ) +
        (symCount S 4 m : ℚ) = (r : ℚ) := by
      have h := congrArg (fun n : ℕ => (n : ℚ)) hsum
      rw [Fin.sum_univ_five] at h
      norm_num at h
      linarith
    norm_num
    have hsumQ' : (r : ℚ) = (symCount S 0 m : ℚ) + (symCount S 1 m : ℚ) +
        (symCount S 2 m : ℚ) + (symCount S 3 m : ℚ) + (symCount S 4 m : ℚ) := hsumQ.symm
    rw [hsumQ']
    ring
  rw [h1]
  have hst : (∑ u : Fin 5, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset ℕ) : ℚ)) <
      (((levelWeight S m + r : ℕ) : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ)) := by
    exact lt_of_lt_of_eq hstrict hRHS
  have hr1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
    have : 1 ≤ r := by omega
    rw [Nat.cast_sub this]
    norm_num
  rw [hr1]
  linarith


lemma rOf_le_tmin (τ : TypeIdx) {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (rOf τ : ℚ) ≤ (sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α := by
  classical
  have hr_exp : rOf τ = cnt τ 0 + cnt τ 1 + cnt τ 2 + cnt τ 3 + cnt τ 4 := by
    unfold rOf idxSum cnt
    rw [Fin.sum_univ_five]
  have hlev_exp : sumLev τ =
      cnt τ 0 + 2 * cnt τ 1 + 3 * cnt τ 2 + 4 * cnt τ 3 + 5 * cnt τ 4 := by
    unfold sumLev
    rw [Fin.sum_univ_five]
    norm_num
  have hn1 : n1Of τ = cnt τ 0 := rfl
  have hc0le : cnt τ 0 ≤ rOf τ := by
    rw [hr_exp]
    omega
  let d : ℕ := rOf τ - cnt τ 0
  have hd_eq : d = cnt τ 1 + cnt τ 2 + cnt τ 3 + cnt τ 4 := by
    dsimp [d]
    rw [hr_exp]
    omega
  have hd_cast : (d : ℚ) = (rOf τ : ℚ) - (cnt τ 0 : ℚ) := by
    rw [show d = rOf τ - cnt τ 0 from rfl, Nat.cast_sub hc0le]
  have hlev_ge : (rOf τ : ℚ) + (d : ℚ) ≤ (sumLev τ : ℚ) := by
    rw [hr_exp, hlev_exp, hd_eq]
    push_cast
    have h1 : (0 : ℚ) ≤ cnt τ 1 := by positivity
    have h2 : (0 : ℚ) ≤ cnt τ 2 := by positivity
    have h3 : (0 : ℚ) ≤ cnt τ 3 := by positivity
    have h4 : (0 : ℚ) ≤ cnt τ 4 := by positivity
    nlinarith [h1, h2, h3, h4]
  rw [hn1]
  have hcoef : ((cnt τ 0 : ℚ) - (rOf τ : ℚ) + 1) = 1 - (d : ℚ) := by
    linarith [hd_cast]
  rw [hcoef]
  -- case on d
  by_cases hd0 : d = 0
  · rw [hd0] at hlev_ge ⊢
    norm_num at hlev_ge ⊢
    have hlevQ : (rOf τ : ℚ) ≤ (sumLev τ : ℚ) := by exact_mod_cast hlev_ge
    linarith
  · have hdpos : (1 : ℚ) ≤ (d : ℚ) := by
      have : 1 ≤ d := by omega
      exact_mod_cast this
    have hneg : 1 - (d : ℚ) ≤ 0 := by linarith
    have hmul : (1 - (d : ℚ)) * α ≥ (1 - (d : ℚ)) := by
      have := mul_le_mul_of_nonpos_left hα1.le hneg
      -- this : (1-d)*1 ≥? wait orientation
      nlinarith
    nlinarith

noncomputable def alphaQ (S : NS) : ℚ := (S.rho : ℚ) / (S.mult : ℚ)

lemma alphaQ_nonneg (S : NS) : 0 ≤ alphaQ S := by
  unfold alphaQ
  positivity

lemma alphaQ_lt_one (S : NS) : alphaQ S < 1 := by
  unfold alphaQ
  have hm : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  rw [div_lt_one hm]
  exact_mod_cast S.rho_lt_mult

lemma floor_level_eq (S : NS) {j x : ℕ} (hj : 1 ≤ j) (hlev : S.inLevel j x) :
    Int.floor (((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ)) = (j : ℤ) := by
  have hmpos : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hmpos]
    have hlow := hlev.1
    have hge : S.rho ≤ j * S.mult := rho_le_mul_level S hj
    have hjle : j * S.mult ≤ x + S.rho := by omega
    have hcast : ((j : ℚ) * (S.mult : ℚ)) ≤ (x : ℚ) + (S.rho : ℚ) := by
      exact_mod_cast hjle
    push_cast
    exact hcast
  · rw [div_lt_iff₀ hmpos]
    have hup := hlev.2
    have hge : S.rho ≤ (j + 1) * S.mult := rho_le_mul_level S (by omega)
    have hlt : x + S.rho < (j + 1) * S.mult := by omega
    have hcast : (x : ℚ) + (S.rho : ℚ) < ((j + 1 : ℕ) : ℚ) * (S.mult : ℚ) := by
      exact_mod_cast hlt
    have hright : (((j : ℤ) : ℚ) + 1) * (S.mult : ℚ) =
        ((j + 1 : ℕ) : ℚ) * (S.mult : ℚ) := by push_cast; ring
    rw [hright]
    exact hcast

noncomputable def loOf (c : Cell) (τ : TypeIdx) : ℕ :=
  max (max (rOf τ) 2)
    (Int.floor ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * c.mu)).toNat

noncomputable def hiOf (c : Cell) (τ : TypeIdx) : ℕ :=
  min 7
    (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * c.mu) - 1).toNat

structure CellGood (c : Cell) (α : ℚ) : Prop where
  ld_pos : 0 < c.ld
  ed_pos : 0 < c.ed
  open_spec : c.isOpen = true → c.lam < α ∧ α < c.upper ∧ c.extra = 1 / (c.ld : ℚ)
  point_spec : c.isOpen = false → α = c.mu ∧ c.mu = c.lam ∧ c.extra = 0
  lo_eq : ∀ τ : TypeIdx,
    loOf c τ = max (max (rOf τ) 2)
      (Int.floor ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat
  hi_eq : ∀ τ : TypeIdx,
    hiOf c τ = min 7
      (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α) - 1).toNat

lemma cnt_eq_symCount_of_idxOfSym (S : NS) {r : ℕ} (m : Sym ℕ r) (hr : r ≤ 7)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) (u : Fin 5) :
    cnt τ u = symCount S u m := by
  have h := congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S m hr u] at h
  exact h.symm

lemma sumLev_eq_levelWeight_of_idxOfSym (S : NS) {r : ℕ} (m : Sym ℕ r) (hr : r ≤ 7)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) :
    sumLev τ = levelWeight S m := by
  unfold sumLev levelWeight
  apply Finset.sum_congr rfl
  intro u _
  rw [cnt_eq_symCount_of_idxOfSym S m hr htype u]

lemma n1Of_eq_symCount_zero_of_idxOfSym (S : NS) {r : ℕ} (m : Sym ℕ r) (hr : r ≤ 7)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) :
    n1Of τ = symCount S 0 m :=
  cnt_eq_symCount_of_idxOfSym S m hr htype 0

lemma xOf_stratumType_bounds {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {τ : TypeIdx} {j : ℕ} (hj : j ∈ Jset)
    {x : ℕ} (hx : x ∈ stratumType S τ j) :
    loOf c τ ≤ j ∧ j ≤ hiOf c τ := by
  classical
  unfold stratumType at hx
  have hxpair := Finset.mem_filter.mp hx
  have hxG : x ∈ Depth5Gen.gStratum S S.Pleft j (rOf τ) := hxpair.1
  have htype : idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1 := hxpair.2
  have hxG' := (Depth5Gen.mem_gStratum.mp hxG)
  have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) := hxG'.2.1
  have hxapLevel : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxapLevel
  have hlev : S.inLevel j x := (S.mem_Xlevel.mp hxX).2
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
  have hj1 : 1 ≤ j := by omega
  let m : Sym ℕ (rOf τ) := repSym S.Pleft (r := rOf τ) x
  have hmB : ∀ a ∈ m, a ∈ Bset7 S := repSym_mem_Bset hq hxG
  have hsym : Depth5Bands.symSum m = x := repSym_symSum S.Pleft hxsum
  have hr7 : rOf τ ≤ 7 := rOf_le_seven τ
  have hr2 : 2 ≤ rOf τ := rOf_ge_two τ
  have hrpos : 0 < rOf τ := by omega
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hαm : α * (S.mult : ℚ) = (S.rho : ℚ) := by
    rw [hα]
    unfold alphaQ
    field_simp [ne_of_gt hmQ]
  have hsumLev : (sumLev τ : ℚ) = (levelWeight S m : ℚ) := by
    exact_mod_cast sumLev_eq_levelWeight_of_idxOfSym S m hr7 htype
  have hn1 : (n1Of τ : ℚ) = (symCount S 0 m : ℚ) := by
    exact_mod_cast n1Of_eq_symCount_zero_of_idxOfSym S m hr7 htype
  have hfloor : Int.floor (((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ)) = (j : ℤ) :=
    floor_level_eq S hj1 hlev
  -- lower bound
  have hlow := symSum_lower_bound S hq hp6 m hmB
  rw [hsym] at hlow
  have hc0le : symCount S 0 m ≤ rOf τ := symCount_le_card S 0 m
  have hrc : ((rOf τ - symCount S 0 m : ℕ) : ℚ) =
      (rOf τ : ℚ) - (symCount S 0 m : ℚ) := Nat.cast_sub hc0le
  rw [hrc] at hlow
  have hlower_m : (((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) *
      (S.mult : ℚ)) ≤ (x : ℚ) + (S.rho : ℚ) := by
    rw [hsumLev, hn1]
    have hprod : ((levelWeight S m : ℚ) + ((symCount S 0 m : ℚ) -
          (rOf τ : ℚ) + 1) * α) * (S.mult : ℚ) =
        (levelWeight S m : ℚ) * (S.mult : ℚ) +
          ((symCount S 0 m : ℚ) - (rOf τ : ℚ) + 1) * (S.rho : ℚ) := by
      rw [add_mul]
      congr 1
      rw [mul_assoc, hαm]
    rw [hprod]
    linarith
  have hBdiv : ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) ≤
      ((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ) := by
    rw [le_div_iff₀ hmQ]
    exact hlower_m
  have hfloor_le : Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) ≤ (j : ℤ) := by
    rw [← hfloor]
    exact Int.floor_le_floor hBdiv
  have hr_le_j : rOf τ ≤ j := by
    have hrt := rOf_le_tmin τ (alphaQ_nonneg S) (alphaQ_lt_one S)
    rw [← hα] at hrt
    have hcast : ((rOf τ : ℤ) ≤
        Int.floor ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)) := by
      rw [Int.le_floor]
      exact hrt
    have : (rOf τ : ℤ) ≤ (j : ℤ) := le_trans hcast hfloor_le
    exact_mod_cast this
  have hfloor_nonneg : (0 : ℤ) ≤ Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) := by
    have h2 : (rOf τ : ℤ) ≤ Int.floor ((sumLev τ : ℚ) +
        ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) := by
      rw [Int.le_floor]
      have hrt := rOf_le_tmin τ (alphaQ_nonneg S) (alphaQ_lt_one S)
      rw [← hα] at hrt
      exact hrt
    have h3 : (0 : ℤ) ≤ (rOf τ : ℤ) := by exact_mod_cast (by omega : 0 ≤ rOf τ)
    omega
  have hfloor_toNat : (Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat ≤ j := by
    rw [Int.toNat_le]
    exact hfloor_le
  constructor
  · rw [hcg.lo_eq τ]
    apply max_le
    · apply max_le
      · exact hr_le_j
      · omega
    · exact hfloor_toNat
  · -- upper bound
    have hup := symSum_upper_bound S hq hp6 m hmB hrpos
    rw [hsym] at hup
    have hup_m : (x : ℚ) + (S.rho : ℚ) <
        ((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) := by
      rw [hsumLev]
      have hprod : ((levelWeight S m : ℚ) + (rOf τ : ℚ) -
            ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) =
          ((levelWeight S m + rOf τ : ℕ) : ℚ) * (S.mult : ℚ) -
            ((rOf τ - 1 : ℕ) : ℚ) * (S.rho : ℚ) := by
        rw [show (levelWeight S m + rOf τ : ℕ) = levelWeight S m + rOf τ from rfl]
        push_cast
        have hr1 : 1 ≤ rOf τ := by omega
        have : ((rOf τ - 1 : ℕ) : ℚ) = (rOf τ : ℚ) - 1 := by
          rw [Nat.cast_sub hr1]; norm_num
        rw [this]
        have : ((levelWeight S m : ℚ) + (rOf τ : ℚ) -
              ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) =
            (levelWeight S m : ℚ) * (S.mult : ℚ) + (rOf τ : ℚ) * (S.mult : ℚ) -
              ((rOf τ : ℚ) - 1) * (α * (S.mult : ℚ)) := by ring
        rw [this, hαm]
        ring
      rw [hprod]
      exact hup
    have hupdiv : ((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ) <
        (sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α := by
      rw [div_lt_iff₀ hmQ]
      exact hup_m
    have hltceil : (j : ℤ) < Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
        ((rOf τ : ℚ) - 1) * α) := by
      rw [← hfloor]
      exact Int.lt_ceil.mpr (lt_of_le_of_lt (Int.floor_le _) hupdiv)
    have hceil_ge1 : (j : ℤ) ≤ Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
        ((rOf τ : ℚ) - 1) * α) - 1 := by omega
    have hceil_nonneg : (0 : ℤ) ≤ Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
        ((rOf τ : ℚ) - 1) * α) - 1 := by omega
    have hto : j ≤ (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
        ((rOf τ : ℚ) - 1) * α) - 1).toNat := by
      rw [Int.le_toNat hceil_nonneg]
      exact_mod_cast hceil_ge1
    rw [hcg.hi_eq τ]
    exact le_min hj7 hto

lemma xOf_eq_zero_of_outside {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {τ : TypeIdx} {j : ℕ} (hj : j ∈ Jset)
    (hout : j < loOf c τ ∨ hiOf c τ < j) :
    xOf S τ j = 0 := by
  classical
  unfold xOf
  rw [if_pos hj]
  rw [Nat.cast_eq_zero]
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hb := xOf_stratumType_bounds hq hp6 hcg hα hj hx
  omega

lemma gbeta_eq_zero_of_lt_level {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {r j : ℕ} (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ)) (hj : j ∈ Jset)
    (hlt : j < r) :
    Depth5Gen.gbeta S S.Pleft j r = 0 := by
  classical
  by_contra hne
  have hpos : 0 < (Depth5Gen.gStratum S S.Pleft j r).card := by
    have : Depth5Gen.gStratum S S.Pleft j r ≠ ∅ := by
      intro hempty
      apply hne
      unfold Depth5Gen.gbeta
      rw [hempty]; rfl
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr this)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hmem := Finset.mem_biUnion.mp (by
    rw [← gStratum_eq_biUnion_stratumType S hq hp6 hr]
    exact hx)
  rcases hmem with ⟨τ, hτmem, hxτ⟩
  have hτr : rOf τ = r := (Finset.mem_filter.mp hτmem).2
  have hb := xOf_stratumType_bounds hq hp6 hcg hα hj hxτ
  have hlo_ge : rOf τ ≤ loOf c τ := by
    rw [hcg.lo_eq τ]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  omega

lemma gbeta_zero_terms_Jset {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {r M : ℕ} (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ))
    (hM : r ≤ M) (hM7 : M ≤ 7) :
    (∑ j ∈ Jset, if j ≤ M then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0) =
      ∑ j ∈ Finset.Icc r M, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hfilt : Jset.filter (fun j => j ≤ M) = Finset.Icc 2 M := by
    ext j; simp only [Jset, Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]
  symm
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  apply Finset.sum_subset
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj2 hjnot
    rw [Finset.mem_Icc] at hj2
    have hjr : j < r := by
      by_contra hge
      apply hjnot
      rw [Finset.mem_Icc]
      exact ⟨by omega, hj2.2⟩
    have hjJ : j ∈ Jset := by
      rw [Jset, Finset.mem_Icc]
      exact ⟨by omega, hj2.2.trans hM7⟩
    rw [gbeta_eq_zero_of_lt_level hq hp6 hcg hα hr hjJ hjr]
    norm_num

lemma hVal_xOf_eq_gBand {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {w r : ℕ} (hw : w ∈ (Finset.Icc 1 7 : Finset ℕ))
    (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ)) :
    hVal (xOf S) rOf w r = (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hVal
  -- swap sums
  rw [Finset.sum_comm]
  have hstep : ∀ j ∈ Jset,
      (∑ τ : TypeIdx,
        if rOf τ = r ∧ j ≤ min 7 (r + w - 1) then xOf S τ j else 0) =
      if j ≤ min 7 (r + w - 1) then
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    intro j hj
    by_cases hcond : j ≤ min 7 (r + w - 1)
    · rw [if_pos hcond]
      have hcongr : (∑ τ : TypeIdx,
          if rOf τ = r ∧ j ≤ min 7 (r + w - 1) then xOf S τ j else 0) =
          ∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hτ : rOf τ = r <;> simp [hcond, hτ]
      rw [hcongr]
      exact sum_xOf_eq_gbeta hq hp6 hj hr
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro τ _
      have hnot : ¬ (rOf τ = r ∧ j ≤ min 7 (r + w - 1)) := by
        intro hh; exact hcond hh.2
      rw [if_neg hnot]
  rw [Finset.sum_congr rfl hstep]
  have hMge : r ≤ min 7 (r + w - 1) := by
    rw [le_min_iff]
    constructor
    · exact (Finset.mem_Icc.mp hr).2
    · have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
      omega
  have hM7 : min 7 (r + w - 1) ≤ 7 := min_le_left _ _
  have hsum := gbeta_zero_terms_Jset hq hp6 hcg hα hr hMge hM7
  rw [hsum]
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ r)
    (by omega : 1 ≤ w)]
  have hqmin : min S.q (r + w - 1) = min 7 (r + w - 1) := by rw [hq]
  rw [hqmin, Nat.cast_sum]

lemma stratumType_disjoint_level (S : NS) (τ : TypeIdx) {j j' : ℕ} (hne : j ≠ j') :
    Disjoint (stratumType S τ j) (stratumType S τ j') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxG := (Finset.mem_filter.mp hx).1
  have hxG' := (Finset.mem_filter.mp hx').1
  have hlev1 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.mem_gStratum.mp hxG).1)).2
  have hlev2 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j'
    (Depth5Gen.mem_gStratum.mp hxG').1)).2
  exact hne (Section5.inLevel_unique hlev1 hlev2)

noncomputable def Xall (S : NS) (τ : TypeIdx) : Finset ℕ :=
  Jset.biUnion (fun j => stratumType S τ j)

lemma xOf_cap {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) (τ : TypeIdx) :
    (∑ j ∈ Jset, xOf S τ j) ≤ (capOf S τ : ℚ) := by
  classical
  let X := Xall S τ
  have hX_card : X.card = ∑ j ∈ Jset, (stratumType S τ j).card := by
    unfold X Xall
    exact Finset.card_biUnion (by
      intro j _ j' _ hne
      exact stratumType_disjoint_level S τ hne)
  have hsum_x : (∑ j ∈ Jset, xOf S τ j) =
      ((∑ j ∈ Jset, (stratumType S τ j).card : ℕ) : ℚ) := by
    have hcast : (∑ j ∈ Jset, xOf S τ j) =
        ∑ j ∈ Jset, ((stratumType S τ j).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold xOf
      rw [if_pos hj]
    rw [hcast, Nat.cast_sum]
  rw [hsum_x, ← hX_card]
  rw [Nat.cast_le]
  let Dom : Finset (Sym ℕ (rOf τ)) :=
    (S.Pleft.sym (rOf τ)).filter
      (fun m => (∀ a ∈ m, a ∈ Bset7 S) ∧ idxOfSym S m = τ.1)
  let φ : ℕ → Sym ℕ (rOf τ) :=
    fun x => repSym S.Pleft (r := rOf τ) x
  have hmaps : Set.MapsTo φ ↑X ↑Dom := by
    intro x hx
    have hx' : x ∈ X := hx
    unfold X Xall at hx'
    rcases Finset.mem_biUnion.mp hx' with ⟨j, hj, hxj⟩
    have hxG := (Finset.mem_filter.mp hxj).1
    have htype := (Finset.mem_filter.mp hxj).2
    have hmB : ∀ a ∈ φ x, a ∈ Bset7 S := repSym_mem_Bset hq hxG
    have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp hxG).2.1
    have hmem : φ x ∈ S.Pleft.sym (rOf τ) := repSym_mem S.Pleft hxsum
    exact Finset.mem_filter.mpr ⟨hmem, hmB, htype⟩
  have hinj : Set.InjOn φ ↑X := by
    intro x hx x' hx' heq
    have hxX : x ∈ X := hx
    have hxX' : x' ∈ X := hx'
    unfold X Xall at hxX hxX'
    rcases Finset.mem_biUnion.mp hxX with ⟨j, hj, hxj⟩
    rcases Finset.mem_biUnion.mp hxX' with ⟨j', hj', hxj'⟩
    have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp (Finset.mem_filter.mp hxj).1).2.1
    have hx'sum : x' ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp (Finset.mem_filter.mp hxj').1).2.1
    change repSym S.Pleft (r := rOf τ) x = repSym S.Pleft (r := rOf τ) x' at heq
    calc x = Depth5Bands.symSum (repSym S.Pleft (r := rOf τ) x) :=
          (repSym_symSum S.Pleft hxsum).symm
      _ = Depth5Bands.symSum (repSym S.Pleft (r := rOf τ) x') := by rw [heq]
      _ = x' := repSym_symSum S.Pleft hx'sum
  have hle1 : X.card ≤ Dom.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hle2 : Dom.card ≤ capOf S τ := by
    apply cap_card_le S hq hp6 τ Dom
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.1
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.2
  exact hle1.trans hle2

lemma xOf_rsum {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {r : ℕ} (hr : r ∈ (Finset.Icc 2 7 : Finset ℕ)) :
    (∑ τ : TypeIdx, ∑ j ∈ Jset,
        if rOf τ = r then xOf S τ j else 0) ≤
      (Bchoose S.Pleft.card r : ℚ) := by
  classical
  have hswap : (∑ τ : TypeIdx, ∑ j ∈ Jset,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ Jset, ∑ τ : TypeIdx,
        if rOf τ = r then xOf S τ j else 0 := by
    exact Finset.sum_comm
  rw [hswap]
  have hgb : (∑ j ∈ Jset, ∑ τ : TypeIdx,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ Jset, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_eq_gbeta hq hp6 hj hr
  rw [hgb]
  have hr7 : r ≤ 7 := (Finset.mem_Icc.mp hr).2
  have hzero := gbeta_zero_terms_Jset hq hp6 hcg hα (M := 7) hr hr7 le_rfl
  have hleft : (∑ j ∈ Jset, (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ Jset, if j ≤ 7 then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_Icc.mp hj).2]
  rw [hleft, hzero]
  have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  have hle := GeneralProfileBands.sum_gbeta_le_choose_gen S hq2 (r := r) hr1
  have hgT : GeneralProfileBands.gT S r =
      ∑ j ∈ Finset.Icc r S.q, Depth5Gen.gbeta S S.Pleft j r := rfl
  have hsumIcc : (∑ j ∈ Finset.Icc r 7,
      (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ Finset.Icc r S.q, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    have hset : Finset.Icc r S.q = Finset.Icc r 7 := by rw [hq]
    rw [hset]
  rw [hsumIcc, ← Nat.cast_sum]
  exact_mod_cast le_trans (by
    rw [← hgT]; exact hle) le_rfl

lemma xOf_primal {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S) :
    Primal TypeIdx S.Pleft.card rOf (loOf c) (hiOf c) (capOf S)
      (fun w => GeneralProfileBands.gBand S w 1) (xOf S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ; exact rOf_mem τ
  · intro τ j
    unfold xOf
    by_cases h : j ∈ Jset <;> simp [h]
  · intro τ j hj hsupp
    exact xOf_eq_zero_of_outside hq hp6 hcg hα hj hsupp
  · intro τ
    exact xOf_cap hq hp6 τ
  · intro r hr
    exact xOf_rsum hq hp6 hcg hα hr
  · intro w hw r hr
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hr2le : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr7 : r ≤ 7 := (Finset.mem_Icc.mp hr).2
    have hr1 : 1 ≤ r := by omega
    have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
    have hval := hVal_xOf_eq_gBand hq hp6 hcg hα hw hr
    have hmaca := GeneralProfileBands.gBandMacaulay S hq2 hr1 hw1
    by_cases hr_eq : r = 2
    · subst r
      rw [if_pos rfl, hval]
      have hmQ : (2 : ℚ) * (GeneralProfileBands.gBand S w 2 : ℚ) ≤
          ((GeneralProfileBands.gBand S w 1 + 2 - 1 : ℕ) : ℚ) *
            (GeneralProfileBands.gBand S w 1 : ℚ) := by
        exact_mod_cast hmaca
      have hnum : ((GeneralProfileBands.gBand S w 1 + 2 - 1 : ℕ) : ℚ) =
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) := by
        congr 1
      rwa [hnum] at hmQ
    · have hrprev : r - 1 ∈ (Finset.Icc 2 7 : Finset ℕ) := by
        rw [Finset.mem_Icc]; omega
      have hvalprev := hVal_xOf_eq_gBand hq hp6 hcg hα hw hrprev
      rw [if_neg hr_eq, hval, hvalprev]
      exact_mod_cast hmaca

lemma sum_xOf_level_eq_bLevel {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    {j : ℕ} (hj : j ∈ Jset) :
    (∑ τ : TypeIdx, xOf S τ j) = (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  have hrOf : ∀ τ : TypeIdx, rOf τ ∈ (Finset.Icc 2 7 : Finset ℕ) := rOf_mem
  have h1 : (∑ τ : TypeIdx, xOf S τ j) =
      ∑ τ : TypeIdx, ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
        if rOf τ = r then xOf S τ j else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_eq_single (rOf τ)]
    · simp
    · intro r hr hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact False.elim (hnot (hrOf τ))
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
        ∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0) =
      ∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact sum_xOf_eq_gbeta hq hp6 hj hr
  rw [h2]
  unfold GeneralProfileBands.bLevel
  rw [Nat.cast_sum]
  have hsub : Finset.Icc 2 j ⊆ Finset.Icc 2 7 := by
    intro r hr; rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (Finset.mem_Icc.mp hj).2⟩
  symm
  exact Finset.sum_subset hsub (by
    intro r hr7 hrnot
    rw [Finset.mem_Icc] at hr7
    have hnotj : ¬ r ≤ j := by
      intro hle
      apply hrnot
      exact Finset.mem_Icc.mpr ⟨hr7.1, hle⟩
    have hjr : j < r := by omega
    rw [gbeta_eq_zero_of_lt_level hq hp6 hcg hα (Finset.mem_Icc.mpr hr7) hj hjr]
    norm_num)

lemma sum_xOf_eq_Dtotal {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S) :
    (∑ τ : TypeIdx, ∑ j ∈ Jset, xOf S τ j) =
      (GeneralProfileBands.Dtotal S : ℚ) := by
  classical
  rw [Finset.sum_comm]
  have h1 : (∑ j ∈ Jset, ∑ τ : TypeIdx, xOf S τ j) =
      ∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_level_eq_bLevel hq hp6 hcg hα hj
  rw [h1]
  unfold GeneralProfileBands.Dtotal
  rw [Nat.cast_sum]
  have hset : Finset.Icc 2 S.q = Jset := by
    unfold Jset; rw [hq]
  rw [hset]

lemma primalObj_xOf_eq {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S) :
    primalObj S.Pleft.card c (xOf S) =
      (∑ j ∈ Jset,
        ((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) *
          (GeneralProfileBands.bLevel S j : ℚ)) +
      c.lam * (GeneralProfileBands.Dtotal S : ℚ) := by
  classical
  unfold primalObj
  rw [Finset.sum_comm]
  have hpoint : ∀ j ∈ Jset,
      (∑ τ : TypeIdx,
        (((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam) * xOf S τ j) =
      (((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam) *
        (GeneralProfileBands.bLevel S j : ℚ) := by
    intro j hj
    rw [← Finset.mul_sum, sum_xOf_level_eq_bLevel hq hp6 hcg hα hj]
  rw [Finset.sum_congr rfl hpoint]
  have hsplit : (∑ j ∈ Jset,
      (((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) + c.lam) *
        (GeneralProfileBands.bLevel S j : ℚ)) =
      (∑ j ∈ Jset,
        ((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) *
          (GeneralProfileBands.bLevel S j : ℚ)) +
      c.lam * (∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsplit]
  have hD : (∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ)) =
      (GeneralProfileBands.Dtotal S : ℚ) := by
    unfold GeneralProfileBands.Dtotal
    rw [Nat.cast_sum]
    have hset : Finset.Icc 2 S.q = Jset := by unfold Jset; rw [hq]
    rw [hset]
  rw [hD]

lemma Lp_eq_Icc5 {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    GeneralProfileBands.Lp S = ∑ j ∈ (Finset.Icc 1 5 : Finset ℕ), (j - 1) * S.p j := by
  unfold GeneralProfileBands.Lp
  rw [hq]
  have hI : (Finset.Icc 1 6 : Finset ℕ) = Finset.Icc 1 5 ∪ {6} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [hI, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro j hj hjs
    simp at hj hjs; omega), Finset.sum_singleton]
  simp [hp6]

lemma linConst_p_sum {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    (∑ j ∈ (Finset.Icc 1 5 : Finset ℕ),
      (((j : ℚ) - 1) * (S.p j : ℚ))) =
      (GeneralProfileBands.Lp S : ℚ) := by
  classical
  have hcast := congrArg (fun n : ℕ => (n : ℚ)) (Lp_eq_Icc5 hq hp6)
  rw [hcast, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_mul]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hcastj : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
    rw [Nat.cast_sub hj1]; norm_num
  rw [hcastj]

lemma linConst_add_primalObj_eq_gap {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S) :
    linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
        (fun j => S.p j) c.lam +
      primalObj S.Pleft.card c (xOf S) =
      (S.W0 : ℚ) - (FinalConditional.Phi 7 S.Pleft.card : ℚ) -
        ((S.rho : ℚ) -
          c.lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ))) := by
  classical
  have hprim := primalObj_xOf_eq hq hp6 hcg hα
  have hWZ := GeneralProfileBands.expansion_beta S (by omega : 4 ≤ S.q)
  rw [hq] at hWZ
  have hWQ : (S.W0 : ℚ) - (S.rho : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 6 -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) +
        ∑ j ∈ Jset,
          (((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) *
            (GeneralProfileBands.bLevel S j : ℚ)) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) hWZ
    push_cast at h
    simpa [Jset] using h
  unfold linConst
  dsimp only
  rw [hprim]
  have hLp := linConst_p_sum hq hp6
  rw [show (∑ j ∈ (Finset.Icc 1 5 : Finset ℕ),
      (((j : ℚ) - 1) * (S.p j : ℚ))) =
      (GeneralProfileBands.Lp S : ℚ) from hLp]
  have hW0 : (S.W0 : ℚ) = (S.rho : ℚ) +
      ((S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 6 -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) +
        ∑ j ∈ Jset,
          (((S.Pleft.card : ℚ) * ((7 : ℚ) - (j : ℚ)) - 7) *
            (GeneralProfileBands.bLevel S j : ℚ))) := by
    linarith [hWQ]
  rw [hW0]
  ring

lemma sum_alpha_eq_n_add_Dtotal {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    (∑ i ∈ Finset.range (S.q + 1), S.alpha i) =
      S.Pleft.card + GeneralProfileBands.Dtotal S := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  -- split the range as {0} ∪ {1} ∪ {2..q-1} ∪ {q}
  have hrange : Finset.range (S.q + 1) =
      {0, 1, S.q} ∪ Finset.Icc 2 (S.q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, S.q} : Finset ℕ) (Finset.Icc 2 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc] at hj
    rcases hi with rfl | rfl | rfl <;> omega
  rw [hrange, Finset.sum_union hdisj]
  have hset3 : ({0, 1, S.q} : Finset ℕ) = {0, 1, S.q} := rfl
  have hnot0 : (0 : ℕ) ∉ ({1, S.q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hnot1 : (1 : ℕ) ∉ ({S.q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  -- compute the three isolated terms
  have h3 : (∑ i ∈ ({0, 1, S.q} : Finset ℕ), S.alpha i) =
      S.alpha 0 + S.alpha 1 + S.alpha S.q := by
    rw [show ({0, 1, S.q} : Finset ℕ) = insert 0 (insert 1 {S.q}) by ext; simp]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert hnot1, Finset.sum_singleton]
    omega
  have halpha0 := N2Assembly.alpha_zero_NS S (by omega : 1 ≤ S.q)
  have halpha1 : S.alpha 1 = S.p 1 - 1 := by
    have := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq2
    omega
  have halphaq : S.alpha S.q = GeneralProfileBands.bLevel S S.q :=
    GeneralProfileBands.alpha_q_eq_bLevel (S := S) hq2
  have hmid : (∑ i ∈ Finset.Icc 2 (S.q - 1), S.alpha i) =
      ∑ i ∈ Finset.Icc 2 (S.q - 1), (S.p i + GeneralProfileBands.bLevel S i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact GeneralProfileBands.alpha_eq_p_add_bLevel (S := S) hq2 hi.1 (by omega)
  rw [h3, halpha0, halpha1, halphaq, hmid]
  -- rewrite the `p` and `bLevel` sums
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S hq2
  have hI1 : Finset.Icc 1 (S.q - 1) =
      insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by
    rw [Finset.mem_Icc]; omega
  have hcard2 : S.Pleft.card = S.p 1 +
      ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i := by
    rw [hcard, hI1, Finset.sum_insert h1not]
  have hsumB : (∑ i ∈ Finset.Icc 2 (S.q - 1), GeneralProfileBands.bLevel S i) +
      GeneralProfileBands.bLevel S S.q =
      GeneralProfileBands.Dtotal S := by
    unfold GeneralProfileBands.Dtotal
    rw [hq]
    have hI : Finset.Icc 2 7 = insert 7 (Finset.Icc 2 (7 - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h7not : (7 : ℕ) ∉ Finset.Icc 2 (7 - 1) := by
      rw [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert h7not, add_comm]
  rw [Finset.sum_add_distrib]
  have hp1pos : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  omega

lemma Pleft_card_add_Dtotal_le_mult {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    S.Pleft.card + GeneralProfileBands.Dtotal S ≤ S.mult := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  have hdq : S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
    N2Assembly.dq_eq_sum_alpha S hq2
  have hsum := sum_alpha_eq_n_add_Dtotal hq hp6
  have hpqdq := S.p_q_add_dq
  rw [hdq, hsum] at hpqdq
  omega

lemma rounding_le_rho {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S) :
    c.extra + c.lam *
      ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ) := by
  classical
  let N : ℕ := S.Pleft.card + GeneralProfileBands.Dtotal S
  have hNle : N ≤ S.mult := Pleft_card_add_Dtotal_le_mult hq hp6
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hNleQ : (N : ℚ) ≤ (S.mult : ℚ) := by exact_mod_cast hNle
  by_cases hOpen : c.isOpen = true
  · obtain ⟨hlamα, hαupper, hextra⟩ := hcg.open_spec hOpen
    have hltA : c.lam < alphaQ S := by
      rw [← hα]; exact hlamα
    have hmulR : (alphaQ S) * (S.mult : ℚ) = (S.rho : ℚ) := by
      unfold alphaQ
      field_simp [ne_of_gt hmQ]
    have hlt_m : c.lam * (S.mult : ℚ) < (S.rho : ℚ) := by
      have h := mul_lt_mul_of_pos_right hltA hmQ
      rwa [hmulR] at h
    have hldQ : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast hcg.ld_pos
    -- integer form: ln * m < ld * rho
    have hnatltQ : ((c.ln * S.mult : ℕ) : ℚ) < ((c.ld * S.rho : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have h := mul_lt_mul_of_pos_left hlt_m hldQ
      unfold Cell.lam at h
      field_simp [ne_of_gt hldQ] at h
      nlinarith
    have hnatlt : c.ln * S.mult < c.ld * S.rho := by exact_mod_cast hnatltQ
    have hnatle : c.ln * N < c.ld * S.rho :=
      lt_of_le_of_lt (Nat.mul_le_mul_left c.ln hNle) hnatlt
    have hplus : c.ln * N + 1 ≤ c.ld * S.rho := by omega
    have hqle : ((c.ln * N + 1 : ℕ) : ℚ) ≤ ((c.ld * S.rho : ℕ) : ℚ) := by
      exact_mod_cast hplus
    rw [hextra]
    have hlam_expr : c.lam * (N : ℚ) = (c.ln : ℚ) * (N : ℚ) / (c.ld : ℚ) := by
      unfold Cell.lam; field_simp [ne_of_gt hldQ]
    have hcombine : (1 : ℚ) / (c.ld : ℚ) + c.lam * (N : ℚ) =
        ((c.ln * N + 1 : ℕ) : ℚ) / (c.ld : ℚ) := by
      rw [hlam_expr]
      have h1 : ((c.ln * N + 1 : ℕ) : ℚ) = (c.ln : ℚ) * (N : ℚ) + 1 := by
        push_cast; ring
      rw [h1, add_div]
      ring
    have hgoal : (1 : ℚ) / (c.ld : ℚ) + c.lam * (N : ℚ) ≤ (S.rho : ℚ) := by
      rw [hcombine, div_le_iff₀ hldQ]
      have hqle' := hqle
      rw [Nat.cast_mul] at hqle'
      rw [mul_comm (S.rho : ℚ) (c.ld : ℚ)]
      exact hqle'
    simpa [N, add_comm, add_left_comm, add_assoc] using hgoal
  · have hfalse : c.isOpen = false := by
      cases hc : c.isOpen <;> simp_all
    obtain ⟨hαmu, hmulam, hextra⟩ := hcg.point_spec hfalse
    have hlam_eq : c.lam = alphaQ S := by
      rw [← hmulam, ← hαmu, hα]
    have hNQ : ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) = (N : ℚ) := by
      dsimp [N]; push_cast; rfl
    rw [hextra, hlam_eq, hNQ]
    unfold alphaQ
    have hN_nonneg : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
    have hrew : (S.rho : ℚ) / (S.mult : ℚ) * (N : ℚ) =
        (S.rho : ℚ) * (N : ℚ) / (S.mult : ℚ) := by field_simp
    rw [hrew, zero_add, div_le_iff₀ hmQ]
    have hmul := mul_le_mul_of_nonneg_left hNleQ hN_nonneg
    rw [mul_comm (S.rho : ℚ) (S.mult : ℚ)]
    linarith [hmul]

theorem gap_nonneg_of_dual {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} {α : ℚ} (hcg : CellGood c α) (hα : α = alphaQ S)
    (yType : TypeIdx → ℚ) (yR : ℕ → ℚ) (yH : ℕ → ℕ → ℚ)
    (hdual : DualFeasible S.Pleft.card c rOf (loOf c) (hiOf c)
      (fun w => GeneralProfileBands.gBand S w 1) (xOf S) yType yR yH)
    (hgt : (-1 : ℚ) <
      linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
          (fun j => S.p j) c.lam +
        dualObj S.Pleft.card rOf (capOf S)
          (fun w => GeneralProfileBands.gBand S w 1) yType yR yH + c.extra) :
    FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  classical
  have hx : Primal TypeIdx S.Pleft.card rOf (loOf c) (hiOf c)
      (capOf S) (fun w => GeneralProfileBands.gBand S w 1) (xOf S) :=
    xOf_primal hq hp6 hcg hα
  have hlin := lin_bound_of_dual (n := S.Pleft.card) (c := c)
    (Phi := FinalConditional.Phi 7 S.Pleft.card) (p := fun j => S.p j)
    (rOf := rOf) (loOf := loOf c) (hiOf := hiOf c) (capOf := capOf S)
    (H1 := fun w => GeneralProfileBands.gBand S w 1) (x := xOf S)
    (yType := yType) (yR := yR) (yH := yH) hx hdual
  have hgap := linConst_add_primalObj_eq_gap hq hp6 hcg hα
  have hround := rounding_le_rho hq hp6 hcg hα
  have hboundG : (-1 : ℚ) <
      ((S.W0 - FinalConditional.Phi 7 S.Pleft.card : ℤ) : ℚ) := by
    have h1 : linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
          (fun j => S.p j) c.lam +
        dualObj S.Pleft.card rOf (capOf S)
          (fun w => GeneralProfileBands.gBand S w 1) yType yR yH + c.extra ≤
        (S.W0 : ℚ) - (FinalConditional.Phi 7 S.Pleft.card : ℚ) := by
      linarith [hlin, hgap, hround]
    have h2 : ((S.W0 - FinalConditional.Phi 7 S.Pleft.card : ℤ) : ℚ) =
        (S.W0 : ℚ) - (FinalConditional.Phi 7 S.Pleft.card : ℚ) := by
      push_cast; ring
    rw [h2]
    exact lt_of_lt_of_le hgt h1
  have hnonneg : 0 ≤ S.W0 - FinalConditional.Phi 7 S.Pleft.card :=
    RationalLP.int_nonneg_of_gt_neg_one hboundG
  omega

/-- Certificate-coverage predicate for `lem:d7n267` at `n = 6,7`: for every
depth-seven `p_6=0` semigroup with `n ∈ {6,7}` there is a cell `c`, a
rational `α`, and a rational dual certificate satisfying dual feasibility
and the strict margin `> -1`. -/
def N67DualCoverage : Prop :=
  ∀ S : NS, S.q = 7 → S.p 6 = 0 →
    (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
    ∃ (c : Cell) (α : ℚ) (yType : TypeIdx → ℚ) (yR : ℕ → ℚ)
      (yH : ℕ → ℕ → ℚ),
      CellGood c α ∧ α = alphaQ S ∧
      DualFeasible S.Pleft.card c rOf (loOf c) (hiOf c)
        (fun w => GeneralProfileBands.gBand S w 1) (xOf S) yType yR yH ∧
      (-1 : ℚ) <
        linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
            (fun j => S.p j) c.lam +
          dualObj S.Pleft.card rOf (capOf S)
            (fun w => GeneralProfileBands.gBand S w 1) yType yR yH + c.extra

theorem lem_d7n267_n67_of_coverage (hcov : N67DualCoverage) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  intro S hq hp6 hn
  rcases hcov S hq hp6 hn with
    ⟨c, α, yType, yR, yH, hcg, hα, hdual, hgt⟩
  exact gap_nonneg_of_dual hq hp6 hcg hα yType yR yH hdual hgt

theorem lem_d7n267_of_coverage (hcov : N67DualCoverage) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 2 ∨ S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  intro S hq hp6 hn
  rcases hn with h2 | h67
  · exact Paper5Assembly.lem_d7n267_n2 S hq h2
  · exact lem_d7n267_n67_of_coverage hcov S hq hp6 h67

theorem thm_depth7_of_coverages
    (h6 : ∀ S : NS, S.q = 6 →
      FinalConditional.Phi 6 S.Pleft.card ≤ S.W0)
    (h345 : ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 5 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0)
    (hcov : N67DualCoverage) :
    ∀ S : NS, S.q = 7 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  Paper5Assembly.thm_depth7_of_small h6 (lem_d7n267_n67_of_coverage hcov) h345

def NoBoundary (l u : ℚ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → k ≤ 6 → 1 ≤ j → j < k →
    ¬ (l < (j : ℚ) / (k : ℚ) ∧ (j : ℚ) / (k : ℚ) < u)

lemma noBoundary_mirror {l u : ℚ} (h : NoBoundary l u) :
    NoBoundary (1 - u) (1 - l) := by
  intro k j hk1 hk6 hj1 hjk hbad
  rcases hbad with ⟨hlo, hhi⟩
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hkne : (k : ℚ) ≠ 0 := ne_of_gt hkpos
  have hjlt : j < k := hjk
  have hk1' : 1 ≤ k - j := by omega
  have hkminus_lt : k - j < k := by omega
  -- rewrite `(k-j)/k = 1 - j/k`
  have hfrac : ((k - j : ℕ) : ℚ) / (k : ℚ) = 1 - (j : ℚ) / (k : ℚ) := by
    have hcast : ((k - j : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := by
      rw [Nat.cast_sub (by omega : j ≤ k)]
    rw [hcast]
    field_simp [hkne]
  apply h k (k - j) hk1 hk6 hk1' hkminus_lt
  constructor
  · rw [hfrac]
    linarith
  · rw [hfrac]
    linarith

private lemma floor_add_nat_mul_eq_ordered {l u α μ : ℚ}
    (hno : NoBoundary l u)
    (hαl : l < α) (hαu : α < u) (hμl : l < μ) (hμu : μ < u)
    (hα0 : 0 < α) (hα1 : α < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hαμ : α ≤ μ) (S : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    Int.floor ((S : ℚ) + (k : ℚ) * α) =
      Int.floor ((S : ℚ) + (k : ℚ) * μ) := by
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hle : Int.floor ((S : ℚ) + (k : ℚ) * α) ≤
      Int.floor ((S : ℚ) + (k : ℚ) * μ) := by
    apply Int.floor_le_floor
    nlinarith
  by_contra hne
  have hlt : Int.floor ((S : ℚ) + (k : ℚ) * α) <
      Int.floor ((S : ℚ) + (k : ℚ) * μ) := lt_of_le_of_ne hle hne
  let q : ℤ := Int.floor ((S : ℚ) + (k : ℚ) * μ)
  have hq_le : (q : ℚ) ≤ (S : ℚ) + (k : ℚ) * μ := Int.floor_le _
  have hαlt : (S : ℚ) + (k : ℚ) * α < (q : ℚ) := by
    by_contra hnot
    push_neg at hnot
    have hqfloor : q ≤ Int.floor ((S : ℚ) + (k : ℚ) * α) := by
      rw [Int.le_floor]
      exact hnot
    omega
  have hjpos : 0 < q - S := by
    have : (S : ℚ) < (q : ℚ) := by nlinarith [hαlt, hα0, hkpos]
    have : S < q := by exact_mod_cast this
    omega
  have hjlt_int : q - S < (k : ℤ) := by
    have hqk : (q : ℚ) ≤ (S : ℚ) + (k : ℚ) * μ := hq_le
    have : (q - S : ℤ) < (k : ℤ) := by
      have hqQ : ((q - S : ℤ) : ℚ) < (k : ℚ) := by
        push_cast
        nlinarith [hq_le, hμ1, hkpos]
      exact_mod_cast hqQ
    exact this
  let j : ℕ := (q - S).toNat
  have hjZ : (j : ℤ) = q - S := by
    dsimp [j]
    exact Int.toNat_of_nonneg (le_of_lt hjpos)
  have hjQ : (j : ℚ) = ((q - S : ℤ) : ℚ) := by exact_mod_cast hjZ
  have hj1 : 1 ≤ j := by
    have : (1 : ℤ) ≤ q - S := by omega
    have : (1 : ℚ) ≤ (j : ℚ) := by
      rw [hjQ]; exact_mod_cast this
    exact_mod_cast this
  have hjk : j < k := by
    have : (j : ℤ) < (k : ℤ) := by
      rw [hjZ]
      exact hjlt_int
    exact_mod_cast this
  have hfrac_le : l < (j : ℚ) / (k : ℚ) := by
    rw [lt_div_iff₀ hkpos]
    have : (j : ℚ) = (q : ℚ) - (S : ℚ) := by
      rw [hjQ]; push_cast; ring
    rw [this]
    nlinarith [hαlt]
  have hfrac_ge : (j : ℚ) / (k : ℚ) < u := by
    rw [div_lt_iff₀ hkpos]
    have : (j : ℚ) = (q : ℚ) - (S : ℚ) := by
      rw [hjQ]; push_cast; ring
    rw [this]
    nlinarith [hq_le]
  exact hno k j hk1 hk6 hj1 hjk ⟨hfrac_le, hfrac_ge⟩

lemma floor_add_nat_mul_eq_of_noBoundary {l u α μ : ℚ}
    (hno : NoBoundary l u)
    (hαl : l < α) (hαu : α < u) (hμl : l < μ) (hμu : μ < u)
    (hα0 : 0 < α) (hα1 : α < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (S : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    Int.floor ((S : ℚ) + (k : ℚ) * α) =
      Int.floor ((S : ℚ) + (k : ℚ) * μ) := by
  rcases le_total α μ with hle | hle
  · exact floor_add_nat_mul_eq_ordered hno hαl hαu hμl hμu
      hα0 hα1 hμ0 hμ1 hle S hk1 hk6
  · exact (floor_add_nat_mul_eq_ordered hno hμl hμu hαl hαu
      hμ0 hμ1 hα0 hα1 hle S hk1 hk6).symm

lemma floor_sub_nat_mul_eq_of_noBoundary {l u α μ : ℚ}
    (hno : NoBoundary l u)
    (hαl : l < α) (hαu : α < u) (hμl : l < μ) (hμu : μ < u)
    (hα0 : 0 < α) (hα1 : α < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (S : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    Int.floor ((S : ℚ) - (k : ℚ) * α) =
      Int.floor ((S : ℚ) - (k : ℚ) * μ) := by
  have hmir := noBoundary_mirror hno
  have hαl' : 1 - u < 1 - α := by linarith
  have hαu' : 1 - α < 1 - l := by linarith
  have hμl' : 1 - u < 1 - μ := by linarith
  have hμu' : 1 - μ < 1 - l := by linarith
  have hα0' : 0 < 1 - α := by linarith
  have hμ0' : 0 < 1 - μ := by linarith
  have hα1' : 1 - α < 1 := by linarith
  have hμ1' : 1 - μ < 1 := by linarith
  have h := floor_add_nat_mul_eq_of_noBoundary hmir hαl' hαu' hμl' hμu'
    hα0' hα1' hμ0' hμ1' (S - (k : ℤ)) hk1 hk6
  -- turn S-k + k(1-α) into S - kα
  have hleft : ((S - (k : ℤ) : ℤ) : ℚ) + (k : ℚ) * (1 - α) =
      (S : ℚ) - (k : ℚ) * α := by push_cast; ring
  have hright : ((S - (k : ℤ) : ℤ) : ℚ) + (k : ℚ) * (1 - μ) =
      (S : ℚ) - (k : ℚ) * μ := by push_cast; ring
  rwa [hleft, hright] at h

lemma floor_affine_eq_of_noBoundary {l u α μ : ℚ}
    (hno : NoBoundary l u)
    (hαl : l < α) (hαu : α < u) (hμl : l < μ) (hμu : μ < u)
    (hα0 : 0 < α) (hα1 : α < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (S : ℤ) (cc : ℤ) (hlow : -6 ≤ cc) (hhigh : cc ≤ 6) :
    Int.floor ((S : ℚ) + (cc : ℚ) * α) =
      Int.floor ((S : ℚ) + (cc : ℚ) * μ) := by
  by_cases hnonneg : 0 ≤ cc
  · let k : ℕ := cc.toNat
    have hkQ : (cc : ℚ) = (k : ℚ) := by
      have hZ : (k : ℤ) = cc := by
        dsimp [k]; exact Int.toNat_of_nonneg hnonneg
      exact_mod_cast hZ.symm
    have hk6 : k ≤ 6 := by
      have hZ : (k : ℤ) = cc := by
        dsimp [k]; exact Int.toNat_of_nonneg hnonneg
      have : (k : ℤ) ≤ 6 := by omega
      exact_mod_cast this
    by_cases hk0 : k = 0
    · have hcc0 : cc = 0 := by
        have hZ : (k : ℤ) = cc := by
          dsimp [k]; exact Int.toNat_of_nonneg hnonneg
        omega
      subst cc
      simp
    · have hk1 : 1 ≤ k := by omega
      rw [hkQ]
      exact floor_add_nat_mul_eq_of_noBoundary hno hαl hαu hμl hμu
        hα0 hα1 hμ0 hμ1 S hk1 hk6
  · have hneg : cc < 0 := lt_of_not_ge hnonneg
    let k : ℕ := (-cc).toNat
    have hkQ : (cc : ℚ) = -(k : ℚ) := by
      have hZ : (k : ℤ) = -cc := by
        dsimp [k]; exact Int.toNat_of_nonneg (by omega)
      have hZ2 : cc = - (k : ℤ) := by omega
      exact_mod_cast hZ2
    have hk6 : k ≤ 6 := by
      have hZ : (k : ℤ) = -cc := by
        dsimp [k]; exact Int.toNat_of_nonneg (by omega)
      have : (k : ℤ) ≤ 6 := by omega
      exact_mod_cast this
    have hk1 : 1 ≤ k := by
      have hZ : (k : ℤ) = -cc := by
        dsimp [k]; exact Int.toNat_of_nonneg (by omega)
      have : (1 : ℤ) ≤ k := by omega
      exact_mod_cast this
    rw [hkQ]
    have h := floor_sub_nat_mul_eq_of_noBoundary hno hαl hαu hμl hμu
      hα0 hα1 hμ0 hμ1 S hk1 hk6
    -- `S + (-k) * α = S - k * α`
    simpa [sub_eq_add_neg, mul_neg] using h

def cells24 : List Cell := [
  { isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 },
  { isOpen := true, ln := 1, ld := 6, un := 1, ud := 5, mn := 11, md := 60, en := 1, ed := 6 },
  { isOpen := true, ln := 1, ld := 5, un := 1, ud := 4, mn := 9, md := 40, en := 1, ed := 5 },
  { isOpen := true, ln := 1, ld := 4, un := 1, ud := 3, mn := 7, md := 24, en := 1, ed := 4 },
  { isOpen := true, ln := 1, ld := 3, un := 2, ud := 5, mn := 11, md := 30, en := 1, ed := 3 },
  { isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 },
  { isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 },
  { isOpen := true, ln := 3, ld := 5, un := 2, ud := 3, mn := 19, md := 30, en := 1, ed := 5 },
  { isOpen := true, ln := 2, ld := 3, un := 3, ud := 4, mn := 17, md := 24, en := 1, ed := 3 },
  { isOpen := true, ln := 3, ld := 4, un := 4, ud := 5, mn := 31, md := 40, en := 1, ed := 4 },
  { isOpen := true, ln := 4, ld := 5, un := 5, ud := 6, mn := 49, md := 60, en := 1, ed := 5 },
  { isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 },
  { isOpen := false, ln := 0, ld := 1, un := 0, ud := 1, mn := 0, md := 1, en := 0, ed := 1 },
  { isOpen := false, ln := 1, ld := 6, un := 1, ud := 6, mn := 1, md := 6, en := 0, ed := 1 },
  { isOpen := false, ln := 1, ld := 5, un := 1, ud := 5, mn := 1, md := 5, en := 0, ed := 1 },
  { isOpen := false, ln := 1, ld := 4, un := 1, ud := 4, mn := 1, md := 4, en := 0, ed := 1 },
  { isOpen := false, ln := 1, ld := 3, un := 1, ud := 3, mn := 1, md := 3, en := 0, ed := 1 },
  { isOpen := false, ln := 2, ld := 5, un := 2, ud := 5, mn := 2, md := 5, en := 0, ed := 1 },
  { isOpen := false, ln := 1, ld := 2, un := 1, ud := 2, mn := 1, md := 2, en := 0, ed := 1 },
  { isOpen := false, ln := 3, ld := 5, un := 3, ud := 5, mn := 3, md := 5, en := 0, ed := 1 },
  { isOpen := false, ln := 2, ld := 3, un := 2, ud := 3, mn := 2, md := 3, en := 0, ed := 1 },
  { isOpen := false, ln := 3, ld := 4, un := 3, ud := 4, mn := 3, md := 4, en := 0, ed := 1 },
  { isOpen := false, ln := 4, ld := 5, un := 4, ud := 5, mn := 4, md := 5, en := 0, ed := 1 },
  { isOpen := false, ln := 5, ld := 6, un := 5, ud := 6, mn := 5, md := 6, en := 0, ed := 1 }
]

def cellBf (c : Cell) : Bool :=
  decide (0 < c.ld) && decide (0 < c.ud) &&
    (List.range 7).all (fun k =>
      (List.range k).all (fun j =>
        !(decide (c.ln * k < j * c.ld) && decide (j * c.ud < c.un * k))))

lemma cells24_open_bf :
    (cells24.filter (fun c => c.isOpen)).all cellBf = true := by
  decide

lemma noBoundary_of_cellBf {c : Cell} (h : cellBf c = true) :
    NoBoundary c.lam c.upper := by
  intro k j hk1 hk6 hj1 hjk hbad
  unfold cellBf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hld, hud⟩, hallk⟩
  have hk7 : k < 7 := by omega
  have hkall := List.all_eq_true.mp hallk k (List.mem_range.mpr hk7)
  have hjk_lt : j < k := hjk
  have hjkall := List.all_eq_true.mp hkall j (List.mem_range.mpr hjk_lt)
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hldQ : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast hld
  have hudQ : (0 : ℚ) < (c.ud : ℚ) := by exact_mod_cast hud
  rcases hbad with ⟨hlo, hhi⟩
  have h1 : c.ln * k < j * c.ld := by
    have h := (div_lt_div_iff₀ hldQ hkpos).mp (by
      change (c.ln : ℚ) / (c.ld : ℚ) < (j : ℚ) / (k : ℚ)
      exact hlo)
    exact_mod_cast h
  have h2 : j * c.ud < c.un * k := by
    have h := (div_lt_div_iff₀ hkpos hudQ).mp (by
      change (j : ℚ) / (k : ℚ) < (c.un : ℚ) / (c.ud : ℚ)
      exact hhi)
    exact_mod_cast h
  simp [h1, h2] at hjkall

lemma n1Of_le_rOf (τ : TypeIdx) : n1Of τ ≤ rOf τ := by
  unfold n1Of rOf idxSum
  exact Finset.single_le_sum (fun u _ => Nat.zero_le (τ.1 u : ℕ))
    (Finset.mem_univ (0 : Fin 5))

lemma tmin_coeff_bounds (τ : TypeIdx) :
    -6 ≤ ((n1Of τ : ℤ) - (rOf τ : ℤ) + 1) ∧
      ((n1Of τ : ℤ) - (rOf τ : ℤ) + 1) ≤ 6 := by
  have hle : (n1Of τ : ℤ) ≤ (rOf τ : ℤ) := by exact_mod_cast n1Of_le_rOf τ
  have hr2 : (2 : ℤ) ≤ rOf τ := by exact_mod_cast rOf_ge_two τ
  have hr7 : (rOf τ : ℤ) ≤ 7 := by exact_mod_cast rOf_le_seven τ
  omega

lemma cellGood_of_open_data {c : Cell} {α : ℚ}
    (hopen : c.isOpen = true) (hld : 0 < c.ld) (hed : 0 < c.ed)
    (hextra : c.extra = 1 / (c.ld : ℚ))
    (hno : NoBoundary c.lam c.upper)
    (hmul : c.lam < c.mu ∧ c.mu < c.upper)
    (hl0 : 0 ≤ c.lam) (hu1 : c.upper ≤ 1)
    (hαl : c.lam < α) (hαu : α < c.upper) :
    CellGood c α := by
  refine ⟨hld, hed, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨hαl, hαu, hextra⟩
  · intro hfalse; rw [hopen] at hfalse; exact False.elim (Bool.false_ne_true hfalse.symm)
  · intro τ
    have hα0 : 0 < α := lt_of_le_of_lt hl0 hαl
    have hα1 : α < 1 := lt_of_lt_of_le hαu hu1
    have hμ0 : 0 < c.mu := lt_of_le_of_lt hl0 hmul.1
    have hμ1 : c.mu < 1 := lt_of_lt_of_le hmul.2 hu1
    have hbounds := tmin_coeff_bounds τ
    have hfloor := floor_affine_eq_of_noBoundary hno hαl hαu hmul.1 hmul.2
      hα0 hα1 hμ0 hμ1 (sumLev τ : ℤ)
      ((n1Of τ : ℤ) - (rOf τ : ℤ) + 1) hbounds.1 hbounds.2
    have hexpr : ∀ x : ℚ,
        (((sumLev τ : ℤ) : ℚ) +
            (((n1Of τ : ℤ) - (rOf τ : ℤ) + 1 : ℤ) : ℚ) * x) =
          (sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * x := by
      intro x; push_cast; ring
    unfold loOf
    rw [hexpr c.mu, hexpr α] at hfloor
    rw [hfloor]
  · intro τ
    have hα0 : 0 < α := lt_of_le_of_lt hl0 hαl
    have hα1 : α < 1 := lt_of_lt_of_le hαu hu1
    have hμ0 : 0 < c.mu := lt_of_le_of_lt hl0 hmul.1
    have hμ1 : c.mu < 1 := lt_of_lt_of_le hmul.2 hu1
    have hr2 : 2 ≤ rOf τ := rOf_ge_two τ
    have hr7 : rOf τ ≤ 7 := rOf_le_seven τ
    have hcc_low : -6 ≤ ((rOf τ - 1 : ℕ) : ℤ) := by
      have h1 : 1 ≤ rOf τ - 1 := by omega
      have h2 : (1 : ℤ) ≤ ((rOf τ - 1 : ℕ) : ℤ) := by exact_mod_cast h1
      omega
    have hcc_high : ((rOf τ - 1 : ℕ) : ℤ) ≤ 6 := by
      have h : rOf τ - 1 ≤ 6 := by omega
      exact_mod_cast h
    have hfloorneg := floor_affine_eq_of_noBoundary hno hαl hαu hmul.1 hmul.2
      hα0 hα1 hμ0 hμ1 (-((sumLev τ : ℤ) + (rOf τ : ℤ)))
      ((rOf τ - 1 : ℕ) : ℤ) hcc_low hcc_high
    have hneg_expr : ∀ x : ℚ,
        ((-((sumLev τ : ℤ) + (rOf τ : ℤ)) : ℤ) : ℚ) +
            (((rOf τ - 1 : ℕ) : ℤ) : ℚ) * x =
          -((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * x) := by
      intro x
      have hcast : ((rOf τ - 1 : ℕ) : ℚ) = (rOf τ : ℚ) - 1 := by
        have h1 : 1 ≤ rOf τ := by omega
        rw [Nat.cast_sub h1]; norm_num
      push_cast
      rw [hcast]
      ring
    rw [hneg_expr c.mu, hneg_expr α] at hfloorneg
    rw [Int.floor_neg, Int.floor_neg] at hfloorneg
    have hceil : Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
          ((rOf τ : ℚ) - 1) * c.mu) =
        Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α) := by
      omega
    unfold hiOf
    rw [hceil]

lemma cellGood_of_point_data {c : Cell} {α : ℚ}
    (hopen : c.isOpen = false) (hld : 0 < c.ld) (hed : 0 < c.ed)
    (hmulam : c.mu = c.lam) (hextra : c.extra = 0)
    (hα : α = c.mu) :
    CellGood c α := by
  refine ⟨hld, hed, ?_, ?_, ?_, ?_⟩
  · intro htrue; rw [hopen] at htrue; exact False.elim (Bool.false_ne_true htrue)
  · intro _; exact ⟨hα, hmulam, hextra⟩
  · intro τ
    unfold loOf
    rw [hα]
  · intro τ
    unfold hiOf
    rw [hα]

def CellContains (c : Cell) (α : ℚ) : Prop :=
  if c.isOpen then c.lam < α ∧ α < c.upper else α = c.mu

lemma cellGood_of_mem_cells24 {c : Cell} {α : ℚ} (hc : c ∈ cells24)
    (hαin : CellContains c α) : CellGood c α := by
  simp only [cells24, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    refine cellGood_of_open_data rfl (by decide) (by decide)
      (by norm_num [Cell.extra])
      (noBoundary_of_cellBf (by decide))
      (by norm_num [Cell.lam, Cell.upper, Cell.mu])
      (by norm_num [Cell.lam]) (by norm_num [Cell.upper])
      hαin.1 hαin.2
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin
  · simp [CellContains] at hαin
    exact cellGood_of_point_data rfl (by decide) (by decide)
      (by norm_num [Cell.mu, Cell.lam]) (by norm_num [Cell.extra]) hαin

lemma exists_cell_of_mem {α : ℚ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ c ∈ cells24, CellContains c α := by
  have hα60_0 : (0 : ℚ) ≤ 60 * α := by linarith
  have hα60_1 : 60 * α < 60 := by linarith
  have hfloor_nonneg : 0 ≤ Int.floor (60 * α) := by
    rw [Int.le_floor]
    norm_num
    linarith
  have hfloor_lt : Int.floor (60 * α) < 60 := by
    rw [Int.floor_lt]
    norm_num
    linarith
  let t : ℕ := (Int.floor (60 * α)).toNat
  have htZ : (t : ℤ) = Int.floor (60 * α) := by
    dsimp [t]
    exact Int.toNat_of_nonneg hfloor_nonneg
  have ht_le0 : (t : ℚ) ≤ 60 * α := by
    have := Int.floor_le (60 * α)
    rw [← htZ] at this
    exact_mod_cast this
  have ht_lt0 : 60 * α < (t : ℚ) + 1 := by
    have := Int.lt_floor_add_one (60 * α)
    rw [← htZ] at this
    norm_num at this ⊢
    exact_mod_cast this
  have ht60 : t < 60 := by
    have hZ : (t : ℤ) < 60 := by rw [htZ]; exact hfloor_lt
    exact_mod_cast hZ
  interval_cases t <;> norm_num at ht_le0 ht_lt0
  · by_cases heq : α = (0 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 0, ld := 1, un := 0, ud := 1, mn := 0, md := 1, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (0 : ℚ) / 60 < α := by
        have hle : (0 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 0, ld := 1, un := 1, ud := 6, mn := 1, md := 12, en := 1, ed := 1 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (10 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 1, ld := 6, un := 1, ud := 6, mn := 1, md := 6, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (10 : ℚ) / 60 < α := by
        have hle : (10 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 1, ld := 6, un := 1, ud := 5, mn := 11, md := 60, en := 1, ed := 6 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 6, un := 1, ud := 5, mn := 11, md := 60, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (12 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 1, ld := 5, un := 1, ud := 5, mn := 1, md := 5, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (12 : ℚ) / 60 < α := by
        have hle : (12 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 1, ld := 5, un := 1, ud := 4, mn := 9, md := 40, en := 1, ed := 5 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 5, un := 1, ud := 4, mn := 9, md := 40, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 5, un := 1, ud := 4, mn := 9, md := 40, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (15 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 1, ld := 4, un := 1, ud := 4, mn := 1, md := 4, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (15 : ℚ) / 60 < α := by
        have hle : (15 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 1, ld := 4, un := 1, ud := 3, mn := 7, md := 24, en := 1, ed := 4 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 4, un := 1, ud := 3, mn := 7, md := 24, en := 1, ed := 4 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 4, un := 1, ud := 3, mn := 7, md := 24, en := 1, ed := 4 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 4, un := 1, ud := 3, mn := 7, md := 24, en := 1, ed := 4 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 4, un := 1, ud := 3, mn := 7, md := 24, en := 1, ed := 4 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (20 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 1, ld := 3, un := 1, ud := 3, mn := 1, md := 3, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (20 : ℚ) / 60 < α := by
        have hle : (20 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 1, ld := 3, un := 2, ud := 5, mn := 11, md := 30, en := 1, ed := 3 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 3, un := 2, ud := 5, mn := 11, md := 30, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 3, un := 2, ud := 5, mn := 11, md := 30, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 3, un := 2, ud := 5, mn := 11, md := 30, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (24 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 2, ld := 5, un := 2, ud := 5, mn := 2, md := 5, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (24 : ℚ) / 60 < α := by
        have hle : (24 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 5, un := 1, ud := 2, mn := 9, md := 20, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (30 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 1, ld := 2, un := 1, ud := 2, mn := 1, md := 2, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (30 : ℚ) / 60 < α := by
        have hle : (30 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 1, ld := 2, un := 3, ud := 5, mn := 11, md := 20, en := 1, ed := 2 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (36 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 3, ld := 5, un := 3, ud := 5, mn := 3, md := 5, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (36 : ℚ) / 60 < α := by
        have hle : (36 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 3, ld := 5, un := 2, ud := 3, mn := 19, md := 30, en := 1, ed := 5 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 3, ld := 5, un := 2, ud := 3, mn := 19, md := 30, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 3, ld := 5, un := 2, ud := 3, mn := 19, md := 30, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 3, ld := 5, un := 2, ud := 3, mn := 19, md := 30, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (40 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 2, ld := 3, un := 2, ud := 3, mn := 2, md := 3, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (40 : ℚ) / 60 < α := by
        have hle : (40 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 2, ld := 3, un := 3, ud := 4, mn := 17, md := 24, en := 1, ed := 3 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 3, un := 3, ud := 4, mn := 17, md := 24, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 3, un := 3, ud := 4, mn := 17, md := 24, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 3, un := 3, ud := 4, mn := 17, md := 24, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 2, ld := 3, un := 3, ud := 4, mn := 17, md := 24, en := 1, ed := 3 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (45 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 3, ld := 4, un := 3, ud := 4, mn := 3, md := 4, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (45 : ℚ) / 60 < α := by
        have hle : (45 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 3, ld := 4, un := 4, ud := 5, mn := 31, md := 40, en := 1, ed := 4 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 3, ld := 4, un := 4, ud := 5, mn := 31, md := 40, en := 1, ed := 4 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 3, ld := 4, un := 4, ud := 5, mn := 31, md := 40, en := 1, ed := 4 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (48 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 4, ld := 5, un := 4, ud := 5, mn := 4, md := 5, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (48 : ℚ) / 60 < α := by
        have hle : (48 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 4, ld := 5, un := 5, ud := 6, mn := 49, md := 60, en := 1, ed := 5 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 4, ld := 5, un := 5, ud := 6, mn := 49, md := 60, en := 1, ed := 5 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · by_cases heq : α = (50 : ℚ) / 60
    · refine Exists.intro ({ isOpen := false, ln := 5, ld := 6, un := 5, ud := 6, mn := 5, md := 6, en := 0, ed := 1 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.mu]
        norm_num at heq ⊢
        exact heq
    · have hgt : (50 : ℚ) / 60 < α := by
        have hle : (50 : ℚ) / 60 ≤ α := by linarith [ht_le0]
        exact lt_of_le_of_ne hle (Ne.symm heq)
      refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
      constructor
      · decide
      · simp [CellContains, Cell.lam, Cell.upper]
        constructor
        · norm_num [Cell.lam]
          linarith [hgt]
        · norm_num [Cell.upper]
          linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]
  · refine Exists.intro ({ isOpen := true, ln := 5, ld := 6, un := 1, ud := 1, mn := 11, md := 12, en := 1, ed := 6 } : Cell) ?_
    constructor
    · decide
    · simp [CellContains, Cell.lam, Cell.upper]
      constructor
      · norm_num [Cell.lam]
        linarith [ht_le0]
      · norm_num [Cell.upper]
        linarith [ht_lt0]

/-- Concrete-cell certificate coverage: every semigroup in the `n = 6,7`
range has its `α = ρ/m` in one of the 24 explicit cells, with a dual
certificate for that cell satisfying the strict margin. -/
def N67CertCoverage : Prop :=
  ∀ S : NS, S.q = 7 → S.p 6 = 0 →
    (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
    ∃ (c : Cell), c ∈ cells24 ∧ CellContains c (alphaQ S) ∧
      ∃ (yType : TypeIdx → ℚ) (yR : ℕ → ℚ) (yH : ℕ → ℕ → ℚ),
        DualFeasible S.Pleft.card c rOf (loOf c) (hiOf c)
          (fun w => GeneralProfileBands.gBand S w 1) (xOf S) yType yR yH ∧
        (-1 : ℚ) <
          linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
              (fun j => S.p j) c.lam +
            dualObj S.Pleft.card rOf (capOf S)
              (fun w => GeneralProfileBands.gBand S w 1) yType yR yH + c.extra

lemma dualCoverage_of_certCoverage (h : N67CertCoverage) : N67DualCoverage := by
  intro S hq hp6 hn
  rcases h S hq hp6 hn with ⟨c, hc, hcont, yType, yR, yH, hdual, hgt⟩
  have hcg : CellGood c (alphaQ S) := cellGood_of_mem_cells24 hc hcont
  exact ⟨c, alphaQ S, yType, yR, yH, hcg, rfl, hdual, hgt⟩

theorem lem_d7n267_n67_of_certCoverage (hcov : N67CertCoverage) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  lem_d7n267_n67_of_coverage (dualCoverage_of_certCoverage hcov)

theorem thm_depth7_of_certCoverage
    (h6 : ∀ S : NS, S.q = 6 →
      FinalConditional.Phi 6 S.Pleft.card ≤ S.W0)
    (h345 : ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 5 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0)
    (hcov : N67CertCoverage) :
    ∀ S : NS, S.q = 7 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  thm_depth7_of_coverages h6 h345 (dualCoverage_of_certCoverage hcov)

lemma exists_cell_cells24_of_alpha (S : NS) :
    ∃ c ∈ cells24, CellContains c (alphaQ S) :=
  exists_cell_of_mem (alphaQ_nonneg S) (alphaQ_lt_one S)

noncomputable def H1b (S : NS) (w : ℕ) : ℕ := GeneralProfileBands.gBand S w 1

noncomputable def hPosNet (S : NS) (hN : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
    if j ≤ min 7 (r + w - 1) then r * hN w r else 0

noncomputable def hNegNet (S : NS) (hN : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
    if j ≤ min 7 (r + w - 1) then (H1b S w + r) * hN w (r + 1) else 0

noncomputable def dualAbsNat (S : NS) (n : ℕ) (typeN : TypeIdx → ℕ)
    (rsumN : ℕ → ℕ) (hN : ℕ → ℕ → ℕ) : ℕ :=
  (∑ τ : TypeIdx, typeN τ * capOf S τ) +
  (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ), rsumN r * Bchoose n r) +
  (∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
    hN w 2 * ((H1b S w + 1) * H1b S w))

noncomputable def K0Int (S : NS) : ℤ :=
  (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * 6 -
    FinalConditional.Phi 7 S.Pleft.card -
      (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ)

lemma hCoeff_neg_eq (S : NS) (hN : ℕ → ℕ → ℕ) (L : ℕ) (r j : ℕ) :
    hCoeff (H1b S) (fun w rr => -((hN w rr : ℚ) / (L : ℚ))) r j =
      (((hNegNet S hN r j : ℕ) : ℚ) - ((hPosNet S hN r j : ℕ) : ℚ)) /
        (L : ℚ) := by
  classical
  unfold hCoeff hNegNet hPosNet
  have hterm : ∀ w : ℕ,
      (if j ≤ min 7 (r + w - 1) then
        (r : ℚ) * (-((hN w r : ℚ) / (L : ℚ))) -
          ((H1b S w + r : ℕ) : ℚ) * (-((hN w (r + 1) : ℚ) / (L : ℚ)))
       else 0) =
      ((if j ≤ min 7 (r + w - 1) then
          (((H1b S w + r) * hN w (r + 1) : ℕ) : ℚ) else 0) -
        (if j ≤ min 7 (r + w - 1) then ((r * hN w r : ℕ) : ℚ) else 0)) /
        (L : ℚ) := by
    intro w
    by_cases hc : j ≤ min 7 (r + w - 1)
    · simp only [hc, ite_true]
      push_cast
      ring
    · simp [hc]
  calc
    (∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
        if j ≤ min 7 (r + w - 1) then
          (r : ℚ) * (-((hN w r : ℚ) / (L : ℚ))) -
            ((H1b S w + r : ℕ) : ℚ) * (-((hN w (r + 1) : ℚ) / (L : ℚ)))
        else 0)
        = ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
            (((if j ≤ min 7 (r + w - 1) then
                (((H1b S w + r) * hN w (r + 1) : ℕ) : ℚ) else 0) -
              (if j ≤ min 7 (r + w - 1) then ((r * hN w r : ℕ) : ℚ) else 0)) /
              (L : ℚ)) := by
          apply Finset.sum_congr rfl
          intro w _; exact hterm w
    _ = ((∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
            if j ≤ min 7 (r + w - 1) then
              (((H1b S w + r) * hN w (r + 1) : ℕ) : ℚ) else 0) -
          (∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
            if j ≤ min 7 (r + w - 1) then ((r * hN w r : ℕ) : ℚ) else 0)) /
          (L : ℚ) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
    _ = (((hNegNet S hN r j : ℕ) : ℚ) - ((hPosNet S hN r j : ℕ) : ℚ)) /
          (L : ℚ) := by
          have hnegcast : ((hNegNet S hN r j : ℕ) : ℚ) =
              ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
                if j ≤ min 7 (r + w - 1) then
                  (((H1b S w + r) * hN w (r + 1) : ℕ) : ℚ) else 0 := by
            unfold hNegNet
            rw [Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro w _
            split_ifs <;> simp
          have hposcast : ((hPosNet S hN r j : ℕ) : ℚ) =
              ∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
                if j ≤ min 7 (r + w - 1) then ((r * hN w r : ℕ) : ℚ) else 0 := by
            unfold hPosNet
            rw [Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro w _
            split_ifs <;> simp
          rw [hnegcast, hposcast]

lemma dualObj_of_scaled (S : NS) (c : Cell) (n : ℕ)
    (typeN : TypeIdx → ℕ) (rsumN : ℕ → ℕ) (hN : ℕ → ℕ → ℕ) (L : ℕ) :
    dualObj n rOf (capOf S) (H1b S)
        (fun τ => -((typeN τ : ℚ) / (L : ℚ)))
        (fun r => -((rsumN r : ℚ) / (L : ℚ)))
        (fun w rr => -((hN w rr : ℚ) / (L : ℚ))) =
      -(((dualAbsNat S n typeN rsumN hN : ℕ) : ℚ) / (L : ℚ)) := by
  classical
  unfold dualObj dualAbsNat
  push_cast
  have h1 : (∑ τ : TypeIdx, -((typeN τ : ℚ) / (L : ℚ)) * (capOf S τ : ℚ)) =
      -(∑ τ : TypeIdx, (typeN τ : ℚ) * (capOf S τ : ℚ)) / (L : ℚ) := by
    conv_rhs => rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro τ _; ring
  have h2 : (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
        -((rsumN r : ℚ) / (L : ℚ)) * (Bchoose n r : ℚ)) =
      -(∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
        (rsumN r : ℚ) * (Bchoose n r : ℚ)) / (L : ℚ) := by
    conv_rhs => rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _; ring
  have h3 : (∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
        -((hN w 2 : ℚ) / (L : ℚ)) *
          (((H1b S w : ℚ) + 1) * (H1b S w : ℚ))) =
      -(∑ w ∈ (Finset.Icc 1 7 : Finset ℕ),
        (hN w 2 : ℚ) * (((H1b S w : ℚ) + 1) * (H1b S w : ℚ))) /
        (L : ℚ) := by
    conv_rhs => rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _; ring
  rw [h1, h2, h3]
  ring

lemma linConst_eq_K0Int (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (c : Cell) :
    linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
        (fun j => S.p j) c.lam =
      (K0Int S : ℚ) + (S.Pleft.card : ℚ) * c.lam := by
  classical
  unfold linConst K0Int
  have hLp := linConst_p_sum hq hp6
  rw [show (∑ j ∈ (Finset.Icc 1 5 : Finset ℕ),
        (((j : ℚ) - 1) * (S.p j : ℚ))) =
        (GeneralProfileBands.Lp S : ℚ) from hLp]
  push_cast
  ring

lemma rational_feas_from_scaled {ld ed L n ln neg pos typeN rsumN j : ℕ}
    (hld : 0 < ld) (hL : 0 < L) (hj7 : j ≤ 7)
    (h : (ld : ℚ) * ((neg : ℚ) + 7 * (L : ℚ)) ≤
      (ld : ℚ) * ((pos : ℚ) + (typeN : ℚ) + (rsumN : ℚ) +
        (L : ℚ) * (n : ℚ) * ((7 - j : ℕ) : ℚ)) + (L : ℚ) * (ln : ℚ)) :
    -((typeN : ℚ) / (L : ℚ)) - ((rsumN : ℚ) / (L : ℚ)) +
        (((neg : ℚ) - (pos : ℚ)) / (L : ℚ)) ≤
      (n : ℚ) * ((7 - j : ℕ) : ℚ) - 7 + (ln : ℚ) / (ld : ℚ) := by
  have hldQ : (0 : ℚ) < (ld : ℚ) := by exact_mod_cast hld
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hldne : (ld : ℚ) ≠ 0 := ne_of_gt hldQ
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLQ
  have hcombine :
      -((typeN : ℚ) / (L : ℚ)) - ((rsumN : ℚ) / (L : ℚ)) +
          (((neg : ℚ) - (pos : ℚ)) / (L : ℚ)) =
        (((neg : ℚ) - (pos : ℚ) - (typeN : ℚ) - (rsumN : ℚ)) / (L : ℚ)) := by
    field_simp [hLne]
    ring
  rw [hcombine]
  rw [div_le_iff₀ hLQ]
  have hgoal : ((neg : ℚ) - (pos : ℚ) - (typeN : ℚ) - (rsumN : ℚ)) ≤
      (L : ℚ) * ((n : ℚ) * ((7 - j : ℕ) : ℚ) - 7 +
        (ln : ℚ) / (ld : ℚ)) := by
    have ht : (0 : ℚ) ≤ (typeN : ℚ) := Nat.cast_nonneg _
    have hr : (0 : ℚ) ≤ (rsumN : ℚ) := Nat.cast_nonneg _
    field_simp [hldne]
    ring_nf at h ⊢
    nlinarith [h, hLQ, hldQ, ht, hr]
  simpa [mul_comm] using hgoal

structure ScaledCert (S : NS) (c : Cell) where
  L : ℕ
  hL : 0 < L
  hld : 0 < c.ld
  hed : 0 < c.ed
  typeN : TypeIdx → ℕ
  rsumN : ℕ → ℕ
  hN : ℕ → ℕ → ℕ
  hN_hi : ∀ w rr, 8 ≤ rr → hN w rr = 0
  feas : ∀ τ j, j ∈ Jset → loOf c τ ≤ j → j ≤ hiOf c τ →
    c.ld * (hNegNet S hN (rOf τ) j + 7 * L) ≤
      c.ld * (hPosNet S hN (rOf τ) j + typeN τ + rsumN (rOf τ) +
        L * S.Pleft.card * (7 - j)) + L * c.ln
  margin : (dualAbsNat S S.Pleft.card typeN rsumN hN : ℤ) *
      (c.ld * c.ed : ℤ) <
    (K0Int S + 1) * (c.ld * L * c.ed : ℤ) +
      (c.en * c.ld * L : ℤ) +
      (S.Pleft.card * c.ln * L * c.ed : ℤ)

lemma scaled_hgt_of_margin {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (cert : ScaledCert S c) :
    (-1 : ℚ) <
      linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
          (fun j => S.p j) c.lam +
        dualObj S.Pleft.card rOf (capOf S) (H1b S)
          (fun τ => -((cert.typeN τ : ℚ) / (cert.L : ℚ)))
          (fun r => -((cert.rsumN r : ℚ) / (cert.L : ℚ)))
          (fun w rr => -((cert.hN w rr : ℚ) / (cert.L : ℚ))) + c.extra := by
  classical
  rw [linConst_eq_K0Int S hq hp6 c,
    dualObj_of_scaled S c S.Pleft.card cert.typeN cert.rsumN cert.hN cert.L]
  have hLQ : (0 : ℚ) < (cert.L : ℚ) := by exact_mod_cast cert.hL
  have hldQ : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast cert.hld
  have hedQ : (0 : ℚ) < (c.ed : ℚ) := by exact_mod_cast cert.hed
  have hLne : (cert.L : ℚ) ≠ 0 := ne_of_gt hLQ
  have hldne : (c.ld : ℚ) ≠ 0 := ne_of_gt hldQ
  have hedne : (c.ed : ℚ) ≠ 0 := ne_of_gt hedQ
  -- cast the integer margin inequality to ℚ
  have hm' : ((dualAbsNat S S.Pleft.card cert.typeN cert.rsumN cert.hN : ℕ) : ℚ) *
        ((c.ld : ℚ) * (c.ed : ℚ)) <
      (((K0Int S : ℚ) + 1) * ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) +
        (c.en : ℚ) * (c.ld : ℚ) * (cert.L : ℚ) +
        (S.Pleft.card : ℚ) * (c.ln : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) := by
    have hZ := cert.margin
    exact_mod_cast hZ
  -- divide by ld * L * ed > 0 and simplify
  have hden : (0 : ℚ) < (c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ) := by positivity
  have hdiv : ((dualAbsNat S S.Pleft.card cert.typeN cert.rsumN cert.hN : ℕ) : ℚ) *
      ((c.ld : ℚ) * (c.ed : ℚ)) / ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) <
      ((((K0Int S : ℚ) + 1) * ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) +
        (c.en : ℚ) * (c.ld : ℚ) * (cert.L : ℚ) +
        (S.Pleft.card : ℚ) * (c.ln : ℚ) * (cert.L : ℚ) * (c.ed : ℚ))) /
        ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) :=
    div_lt_div_of_pos_right hm' hden
  -- hdiv : dualAbs * (ld*ed) / (ld*L*ed) < ...
  have hleft : ((dualAbsNat S S.Pleft.card cert.typeN cert.rsumN cert.hN : ℕ) : ℚ) *
        ((c.ld : ℚ) * (c.ed : ℚ)) /
        ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) =
      ((dualAbsNat S S.Pleft.card cert.typeN cert.rsumN cert.hN : ℕ) : ℚ) /
        (cert.L : ℚ) := by
    set A : ℚ := ((dualAbsNat S S.Pleft.card cert.typeN cert.rsumN cert.hN : ℕ) : ℚ)
    have hDne : (c.ld : ℚ) * (c.ed : ℚ) ≠ 0 := mul_ne_zero hldne hedne
    calc
      A * ((c.ld : ℚ) * (c.ed : ℚ)) / ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ))
          = A * ((c.ld : ℚ) * (c.ed : ℚ)) /
              ((cert.L : ℚ) * ((c.ld : ℚ) * (c.ed : ℚ))) := by
            congr 1; ring
      _ = A / (cert.L : ℚ) := mul_div_mul_right A (cert.L : ℚ) hDne
  have hright : (((K0Int S : ℚ) + 1) * ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) +
        (c.en : ℚ) * (c.ld : ℚ) * (cert.L : ℚ) +
        (S.Pleft.card : ℚ) * (c.ln : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) /
        ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) =
      ((K0Int S : ℚ) + 1) +
        (c.en : ℚ) / (c.ed : ℚ) +
        (S.Pleft.card : ℚ) * ((c.ln : ℚ) / (c.ld : ℚ)) := by
    set K : ℚ := (K0Int S : ℚ) + 1
    set E : ℚ := (c.en : ℚ)
    set Nn : ℚ := (S.Pleft.card : ℚ)
    set Ln : ℚ := (c.ln : ℚ)
    set D : ℚ := (c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)
    have hDne : D ≠ 0 := by positivity
    have hD1 : (c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ) = D := rfl
    have h1 : K * D / D = K := by
      simpa [mul_comm] using mul_div_cancel_left₀ K hDne
    have h2 : (E * (c.ld : ℚ) * (cert.L : ℚ)) / D = E / (c.ed : ℚ) := by
      rw [show D = ((c.ld : ℚ) * (cert.L : ℚ)) * (c.ed : ℚ) from rfl]
      rw [show E * (c.ld : ℚ) * (cert.L : ℚ) =
        E * ((c.ld : ℚ) * (cert.L : ℚ)) by ring]
      have hDL : (c.ld : ℚ) * (cert.L : ℚ) ≠ 0 := mul_ne_zero hldne hLne
      simpa [mul_comm] using mul_div_mul_left E (c.ed : ℚ) hDL
    have h3 : (Nn * Ln * (cert.L : ℚ) * (c.ed : ℚ)) / D =
        Nn * (Ln / (c.ld : ℚ)) := by
      rw [show D = (c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ) from rfl]
      have hDen2 : (cert.L : ℚ) * (c.ed : ℚ) ≠ 0 := mul_ne_zero hLne hedne
      have hnum : Nn * Ln * (cert.L : ℚ) * (c.ed : ℚ) =
          (Nn * Ln) * ((cert.L : ℚ) * (c.ed : ℚ)) := by ring
      have hden : (c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ) =
          (c.ld : ℚ) * ((cert.L : ℚ) * (c.ed : ℚ)) := by ring
      rw [hnum, hden]
      rw [mul_div_mul_right (Nn * Ln) (c.ld : ℚ) hDen2]
      ring
    calc
      (K * ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) +
          (c.en : ℚ) * (c.ld : ℚ) * (cert.L : ℚ) +
          (S.Pleft.card : ℚ) * (c.ln : ℚ) * (cert.L : ℚ) * (c.ed : ℚ)) /
          ((c.ld : ℚ) * (cert.L : ℚ) * (c.ed : ℚ))
          = (K * D) / D +
              (E * (c.ld : ℚ) * (cert.L : ℚ)) / D +
              (Nn * Ln * (cert.L : ℚ) * (c.ed : ℚ)) / D := by
            rw [add_div, add_div]
      _ = K + E / (c.ed : ℚ) + Nn * (Ln / (c.ld : ℚ)) := by rw [h1, h2, h3]
      _ = ((K0Int S : ℚ) + 1) + (c.en : ℚ) / (c.ed : ℚ) +
            (S.Pleft.card : ℚ) * ((c.ln : ℚ) / (c.ld : ℚ)) := rfl
  rw [hleft, hright] at hdiv
  unfold Cell.extra
  have hlam : c.lam = (c.ln : ℚ) / (c.ld : ℚ) := rfl
  rw [hlam]
  linarith

lemma dualFeasible_of_scaled {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (cert : ScaledCert S c) :
    DualFeasible S.Pleft.card c rOf (loOf c) (hiOf c) (H1b S) (xOf S)
      (fun τ => -((cert.typeN τ : ℚ) / (cert.L : ℚ)))
      (fun r => -((cert.rsumN r : ℚ) / (cert.L : ℚ)))
      (fun w rr => -((cert.hN w rr : ℚ) / (cert.L : ℚ))) := by
  classical
  have hLQ : (0 : ℚ) < (cert.L : ℚ) := by exact_mod_cast cert.hL
  have hldQ : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast cert.hld
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    have : (0 : ℚ) ≤ (cert.typeN τ : ℚ) := Nat.cast_nonneg _
    have : 0 ≤ (cert.typeN τ : ℚ) / (cert.L : ℚ) := div_nonneg this (le_of_lt hLQ)
    linarith
  · intro r
    have : (0 : ℚ) ≤ (cert.rsumN r : ℚ) := Nat.cast_nonneg _
    have : 0 ≤ (cert.rsumN r : ℚ) / (cert.L : ℚ) := div_nonneg this (le_of_lt hLQ)
    linarith
  · intro w rr
    have : (0 : ℚ) ≤ (cert.hN w rr : ℚ) := Nat.cast_nonneg _
    have : 0 ≤ (cert.hN w rr : ℚ) / (cert.L : ℚ) := div_nonneg this (le_of_lt hLQ)
    linarith
  · intro w rr hrr
    simp [cert.hN_hi w rr hrr]
  · intro τ j hj hlo hhi hxne
    have hcoeff := hCoeff_neg_eq S cert.hN cert.L (rOf τ) j
    rw [hcoeff]
    -- cast the scaled feasibility inequality
    have hfa := cert.feas τ j hj hlo hhi
    have hfaQ : ((c.ld : ℚ) * ((hNegNet S cert.hN (rOf τ) j : ℚ) + 7 * (cert.L : ℚ)) ≤
        (c.ld : ℚ) * ((hPosNet S cert.hN (rOf τ) j : ℚ) +
          (cert.typeN τ : ℚ) + (cert.rsumN (rOf τ) : ℚ) +
          (cert.L : ℚ) * (S.Pleft.card : ℚ) * ((7 - j : ℕ) : ℚ)) +
        (cert.L : ℚ) * (c.ln : ℚ)) := by
      have h := hfa
      exact_mod_cast h
    have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
    have hcore := rational_feas_from_scaled (ld := c.ld) (ed := c.ed)
      (L := cert.L) (n := S.Pleft.card) (ln := c.ln)
      (neg := hNegNet S cert.hN (rOf τ) j)
      (pos := hPosNet S cert.hN (rOf τ) j)
      (typeN := cert.typeN τ) (rsumN := cert.rsumN (rOf τ)) (j := j)
      cert.hld cert.hL hj7 hfaQ
    have hcast7 : ((7 - j : ℕ) : ℚ) = (7 : ℚ) - (j : ℚ) := by
      rw [Nat.cast_sub hj7]; norm_num
    rw [hcast7] at hcore
    have hlam : c.lam = (c.ln : ℚ) / (c.ld : ℚ) := rfl
    rw [hlam]
    dsimp only
    simpa only [sub_eq_add_neg] using hcore

/-- Scaled-integer certificate coverage for `n = 6,7`. -/
def ScaledCertCoverage : Prop :=
  ∀ S : NS, S.q = 7 → S.p 6 = 0 →
    (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
    ∃ c : Cell, c ∈ cells24 ∧ CellContains c (alphaQ S) ∧
      Nonempty (ScaledCert S c)

lemma certCoverage_of_scaledCertCoverage (h : ScaledCertCoverage) : N67CertCoverage := by
  intro S hq hp6 hn
  rcases h S hq hp6 hn with ⟨c, hc, hcont, ⟨cert⟩⟩
  refine ⟨c, hc, hcont, ?_⟩
  refine Exists.intro (fun τ => -((cert.typeN τ : ℚ) / (cert.L : ℚ))) ?_
  refine Exists.intro (fun r => -((cert.rsumN r : ℚ) / (cert.L : ℚ))) ?_
  refine Exists.intro (fun w rr => -((cert.hN w rr : ℚ) / (cert.L : ℚ))) ?_
  exact ⟨dualFeasible_of_scaled hq hp6 cert, scaled_hgt_of_margin hq hp6 cert⟩

theorem lem_d7n267_of_scaledCertCoverage (hcov : ScaledCertCoverage) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  lem_d7n267_n67_of_certCoverage (certCoverage_of_scaledCertCoverage hcov)

theorem thm_depth7_of_scaledCertCoverage
    (h6 : ∀ S : NS, S.q = 6 →
      FinalConditional.Phi 6 S.Pleft.card ≤ S.W0)
    (h345 : ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 5 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0)
    (hcov : ScaledCertCoverage) :
    ∀ S : NS, S.q = 7 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  thm_depth7_of_certCoverage h6 h345 (certCoverage_of_scaledCertCoverage hcov)

end
end Paper5Q7Sound
