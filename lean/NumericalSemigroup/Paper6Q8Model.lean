import NumericalSemigroup.Paper6Q8Strata
import NumericalSemigroup.RationalLP

/-!
# The `q = 8` compressed LP model and weak duality

This module defines the profile-cell linear relaxation of Paper 6,
Lemma `lem:q8lp`, in the compressed dual form used by the exact
certificate packages:
* `H1Of p w` is `h_1^{(w)} = sum_{j <= min(w,6)} p_j - 1`;
* `hVal x rOf w r` is `h_r^{(w)} = sum_{j <= min(8,r+w-1)} sum_{|τ|=r} x_{τ,j}`;
* `Primal` collects nonnegativity, type capacity, exact-length capacity
  and condensed Macaulay band inequalities;
* `DualFeasible` is the compressed dual inequality family
  (`yType`, `yR`, `yH <= 0`) on every valid column;
* `linConst`, `dualObj`, `primalObj` are the constant, dual and primal
  objectives;
* `lin_bound_of_dual` is the rational weak-duality theorem
  `linConst + dualObj <= linConst + primalObj`;
* `Certifies` packages a dual certificate with strict margin `> -1`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q8LP

noncomputable section

/-- The binomial capacity `B_r = C(n+r-2, r)`. -/
def Bchoose (n r : Nat) : Nat := Nat.choose (n + r - 2) r

/-- The level-one band number `h_1^{(w)} = sum_{j <= min(w,6)} p_j - 1`
(the top profile entry `p_7` is zero). -/
def H1Of (p : Nat → Nat) (w : Nat) : Nat :=
  (∑ j ∈ (Finset.Icc 1 (min w 6) : Finset Nat), p j) - 1

/-- `h_r^{(w)}` evaluated on a primal vector `x` indexed by `τ` and level `j`. -/
def hVal {τ : Type*} [Fintype τ] (x : τ → Nat → ℚ) (rOf : τ → Nat)
    (w r : Nat) : ℚ :=
  ∑ τ, ∑ j ∈ Jset,
    if rOf τ = r ∧ j ≤ min 8 (r + w - 1) then x τ j else 0

/-- The compressed dual coefficient of a variable of type length `r` at
level `j` from the band rows. -/
def hCoeff (H1 : Nat → Nat) (yH : Nat → Nat → ℚ) (r j : Nat) : ℚ :=
  ∑ w ∈ (Finset.Icc 1 8 : Finset Nat),
    if j ≤ min 8 (r + w - 1) then
      (r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)
    else 0

/-- The profile-cell primal-feasibility predicate of `lem:q8lp`. -/
structure Primal {τ : Type*} [Fintype τ] (n : Nat)
    (rOf : τ → Nat) (loOf hiOf : τ → Nat) (capOf : τ → Nat)
    (H1 : Nat → Nat) (x : τ → Nat → ℚ) : Prop where
  /-- Every type length lies in `{2,...,8}`. -/
  rOf_mem : ∀ τ, rOf τ ∈ (Finset.Icc 2 8 : Finset Nat)
  /-- Primal variables are nonnegative. -/
  nonneg : ∀ τ j, 0 ≤ x τ j
  /-- Variables outside the cell-dependent level window vanish. -/
  support : ∀ τ j, j ∈ Jset → (j < loOf τ ∨ hiOf τ < j) → x τ j = 0
  /-- Type capacity row. -/
  cap : ∀ τ, (∑ j ∈ Jset, x τ j) ≤ (capOf τ : ℚ)
  /-- Exact-length capacity rows. -/
  rsum : ∀ r, r ∈ (Finset.Icc 2 8 : Finset Nat) →
    (∑ τ, ∑ j ∈ Jset, if rOf τ = r then x τ j else 0) ≤
      (Bchoose n r : ℚ)
  /-- Condensed Macaulay band rows. -/
  band : ∀ w, w ∈ (Finset.Icc 1 8 : Finset Nat) →
    ∀ r, r ∈ (Finset.Icc 2 8 : Finset Nat) →
    (r : ℚ) * hVal x rOf w r ≤
      if r = 2 then ((H1 w + 1 : Nat) : ℚ) * (H1 w : ℚ)
      else ((H1 w + r - 1 : Nat) : ℚ) * hVal x rOf w (r - 1)

/-- Compressed dual feasibility, uniformly on all valid columns of a
profile-cell model. -/
def DualFeasible {τ : Type*} [Fintype τ] (n : Nat) (c : Cell)
    (rOf : τ → Nat) (loOf hiOf : τ → Nat) (H1 : Nat → Nat)
    (yType : τ → ℚ) (yR : Nat → ℚ) (yH : Nat → Nat → ℚ) : Prop :=
  (∀ τ, yType τ ≤ 0) ∧ (∀ r, yR r ≤ 0) ∧
  (∀ w rr, yH w rr ≤ 0) ∧
  (∀ w rr, 9 ≤ rr → yH w rr = 0) ∧
  (∀ τ j, j ∈ Jset → loOf τ ≤ j → j ≤ hiOf τ →
    yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j ≤
      ((n : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam)

/-- The constant part of the LP objective:
`n(n-1)*7 - Phi + lam*n - n*L_p`. -/
def linConst (n : Nat) (Phi : ℤ) (p : Nat → Nat) (lam : ℚ) : ℚ :=
  (n : ℚ) * ((n : ℚ) - 1) * 7 - (Phi : ℚ) + lam * n -
    n * (∑ j ∈ (Finset.Icc 1 6 : Finset Nat),
      (((j : ℚ) - 1) * (p j : ℚ)))

/-- The dual objective `yType·cap + yR·B + yH_2·h_1(h_1+1)`. -/
def dualObj {τ : Type*} [Fintype τ] (n : Nat) (rOf : τ → Nat)
    (capOf : τ → Nat) (H1 : Nat → Nat) (yType : τ → ℚ) (yR : Nat → ℚ)
    (yH : Nat → Nat → ℚ) : ℚ :=
  (∑ τ, yType τ * (capOf τ : ℚ)) +
  (∑ r ∈ (Finset.Icc 2 8 : Finset Nat), yR r * (Bchoose n r : ℚ)) +
  (∑ w ∈ (Finset.Icc 1 8 : Finset Nat),
    yH w 2 * (((H1 w + 1 : Nat) : ℚ) * (H1 w : ℚ)))

/-- The primal variable part of the LP objective. -/
def primalObj {τ : Type*} [Fintype τ] (n : Nat) (c : Cell)
    (x : τ → Nat → ℚ) : ℚ :=
  ∑ τ, ∑ j ∈ Jset,
    (((n : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam) * x τ j

/-! ## Summation helpers -/

/-- Group a finite sum by the value of an index map. -/
private lemma sum_if_eq_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset Nat} {f : ι → Nat} (hf : ∀ i, f i ∈ s) (g : ι → ℚ) :
    (∑ i, ∑ r ∈ s, if f i = r then g i else 0) = ∑ i, g i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro r hr hne
    rw [if_neg (Ne.symm hne)]
  · intro hnot
    exact False.elim (hnot (hf i))

/-- Swap a sum with a function of the grouped value. -/
private lemma sum_if_eq_mul_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset Nat} {f : ι → Nat} {g : ι → ℚ} {h : Nat → ℚ}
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

/-- Expand `∑_{r=2}^8 f r` into seven explicit terms. -/
private lemma sum_Icc2_8 (f : Nat → ℚ) :
    (∑ r ∈ (Finset.Icc 2 8 : Finset Nat), f r) =
      f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [show (8 : Nat) = 7 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 7 + 1)]
  simp only [show (7 : Nat) = 6 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 6 + 1)]
  simp only [show (6 : Nat) = 5 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 5 + 1)]
  simp only [show (5 : Nat) = 4 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 4 + 1)]
  simp only [show (4 : Nat) = 3 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 3 + 1)]
  simp only [show (3 : Nat) = 2 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 2 + 1)]
  norm_num

/-- Expand `∑_{r=3}^8 f r` into six explicit terms. -/
private lemma sum_Icc3_8 (f : Nat → ℚ) :
    (∑ r ∈ (Finset.Icc 3 8 : Finset Nat), f r) =
      f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [show (8 : Nat) = 7 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 7 + 1)]
  simp only [show (7 : Nat) = 6 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 6 + 1)]
  simp only [show (6 : Nat) = 5 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 5 + 1)]
  simp only [show (5 : Nat) = 4 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 4 + 1)]
  simp only [show (4 : Nat) = 3 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 3 ≤ 3 + 1)]
  norm_num

/-! ## Weak duality in compressed form -/

/-- **Weak duality.**  A primal-feasible vector `x` and a compressed
dual-feasible certificate satisfy
`linConst + dualObj <= linConst + primalObj`. -/
theorem lin_bound_of_dual {τ : Type*} [Fintype τ] (n : Nat) (c : Cell)
    (Phi : ℤ) (p : Nat → Nat) (rOf : τ → Nat) (loOf hiOf capOf : τ → Nat)
    (H1 : Nat → Nat) (x : τ → Nat → ℚ) (yType : τ → ℚ) (yR : Nat → ℚ)
    (yH : Nat → Nat → ℚ)
    (hx : Primal n rOf loOf hiOf capOf H1 x)
    (hdual : DualFeasible n c rOf loOf hiOf H1 yType yR yH) :
    linConst n Phi p c.lam + dualObj n rOf capOf H1 yType yR yH ≤
      linConst n Phi p c.lam + primalObj n c x := by
  classical
  -- Termwise dual-feasibility bound on active columns.
  have hterm : (∑ τ, ∑ j ∈ Jset,
      x τ j * (yType τ + yR (rOf τ) + hCoeff H1 yH (rOf τ) j)) ≤
      (∑ τ, ∑ j ∈ Jset,
        x τ j * (((n : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam)) := by
    apply Finset.sum_le_sum
    intro τ _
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
        (hdual.2.2.2.2 τ j hj hlo hhi) (le_of_lt hpos)
  -- Expand the left sum into type, exact-length and band parts.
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
  -- Type capacity contribution.
  have htype : (∑ τ, yType τ * (capOf τ : ℚ)) ≤
      (∑ τ, yType τ * (∑ j ∈ Jset, x τ j)) := by
    apply Finset.sum_le_sum
    intro τ _
    exact mul_le_mul_of_nonpos_left (hx.cap τ) (hdual.1 τ)
  -- Exact-length contribution.
  have hrsum : (∑ r ∈ (Finset.Icc 2 8 : Finset Nat), yR r * (Bchoose n r : ℚ)) ≤
      (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) := by
    have hgroup :
        (∑ τ, ∑ j ∈ Jset, x τ j * yR (rOf τ)) =
        ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
          yR r * (∑ τ, ∑ j ∈ Jset, if rOf τ = r then x τ j else 0) := by
      have h1 : ∀ τ, (∑ j ∈ Jset, x τ j * yR (rOf τ)) =
          (∑ j ∈ Jset, x τ j) * yR (rOf τ) := by
        intro τ; rw [Finset.sum_mul]
      simp_rw [h1]
      have hswap := sum_if_eq_mul_swap (s := (Finset.Icc 2 8 : Finset Nat))
        (f := rOf) (g := fun τ => ∑ j ∈ Jset, x τ j) (h := yR) hx.rOf_mem
      rw [hswap]
      apply Finset.sum_congr rfl
      intro r _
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
  -- Band (Macaulay) contribution.
  have hh : (∑ w ∈ (Finset.Icc 1 8 : Finset Nat),
      yH w 2 * (((H1 w + 1 : Nat) : ℚ) * (H1 w : ℚ))) ≤
      (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) := by
    let F : τ → Nat → Nat → ℚ := fun τ j w =>
      if j ≤ min 8 (rOf τ + w - 1) then
        (rOf τ : ℚ) * yH w (rOf τ) -
          ((H1 w + rOf τ : Nat) : ℚ) * yH w (rOf τ + 1)
      else 0
    have hExpandW :
        (∑ τ, ∑ j ∈ Jset, x τ j * hCoeff H1 yH (rOf τ) j) =
        ∑ w ∈ (Finset.Icc 1 8 : Finset Nat), ∑ τ, ∑ j ∈ Jset, x τ j * F τ j w := by
      have h1 : ∀ τ j, x τ j * hCoeff H1 yH (rOf τ) j =
          ∑ w ∈ (Finset.Icc 1 8 : Finset Nat), x τ j * F τ j w := by
        intro τ j
        simp only [hCoeff, F]
        rw [Finset.mul_sum]
      simp_rw [h1]
      calc
        (∑ τ, ∑ j ∈ Jset, ∑ w ∈ (Finset.Icc 1 8 : Finset Nat), x τ j * F τ j w)
            = ∑ τ, ∑ w ∈ (Finset.Icc 1 8 : Finset Nat), ∑ j ∈ Jset, x τ j * F τ j w := by
              apply Finset.sum_congr rfl
              intro τ _
              exact Finset.sum_comm
        _ = ∑ w ∈ (Finset.Icc 1 8 : Finset Nat), ∑ τ, ∑ j ∈ Jset, x τ j * F τ j w := by
              exact Finset.sum_comm
    rw [hExpandW]
    apply Finset.sum_le_sum
    intro w hw
    -- Group the inner sum by the type length `r`.
    have hInner :
        (∑ τ, ∑ j ∈ Jset, x τ j * F τ j w) =
        ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
          ((r : ℚ) * yH w r * hVal x rOf w r -
            ((H1 w + r : Nat) : ℚ) * yH w (r + 1) * hVal x rOf w r) := by
      have hpt : ∀ τ j,
          x τ j * F τ j w =
          ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
            if rOf τ = r then
              x τ j * (if j ≤ min 8 (r + w - 1) then
                (r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)
               else 0)
            else 0 := by
        intro τ j
        rw [Finset.sum_eq_single (rOf τ)]
        · simp only [F, ite_true]
        · intro r _ hne
          rw [if_neg (Ne.symm hne)]
        · intro hnot
          exact False.elim (hnot (hx.rOf_mem τ))
      simp_rw [hpt]
      calc
        (∑ τ, ∑ j ∈ Jset, ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
            if rOf τ = r then
              x τ j * (if j ≤ min 8 (r + w - 1) then
                (r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)
               else 0)
            else 0)
            = ∑ τ, ∑ r ∈ (Finset.Icc 2 8 : Finset Nat), ∑ j ∈ Jset,
                if rOf τ = r then
                  x τ j * (if j ≤ min 8 (r + w - 1) then
                    (r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)
                   else 0)
                else 0 := by
              apply Finset.sum_congr rfl
              intro τ _
              exact Finset.sum_comm
        _ = ∑ r ∈ (Finset.Icc 2 8 : Finset Nat), ∑ τ, ∑ j ∈ Jset,
                if rOf τ = r then
                  x τ j * (if j ≤ min 8 (r + w - 1) then
                    (r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)
                   else 0)
                else 0 := by
              exact Finset.sum_comm
        _ = ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
              ((r : ℚ) * yH w r * hVal x rOf w r -
                ((H1 w + r : Nat) : ℚ) * yH w (r + 1) * hVal x rOf w r) := by
              apply Finset.sum_congr rfl
              intro r _
              have hfactor : ∀ τ j,
                  (if rOf τ = r then
                    x τ j * (if j ≤ min 8 (r + w - 1) then
                      (r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)
                     else 0)
                   else 0) =
                  ((r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)) *
                    (if rOf τ = r ∧ j ≤ min 8 (r + w - 1) then x τ j else 0) := by
                intro τ j
                by_cases h : rOf τ = r
                · by_cases hjw : j ≤ min 8 (r + w - 1)
                  · simp [h, hjw]; ring
                  · simp [h, hjw]
                · simp [h]
              simp_rw [hfactor]
              rw [hVal]
              have hfac :
                  (∑ τ, ∑ j ∈ Jset,
                    ((r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)) *
                      (if rOf τ = r ∧ j ≤ min 8 (r + w - 1) then x τ j else 0)) =
                  ((r : ℚ) * yH w r - ((H1 w + r : Nat) : ℚ) * yH w (r + 1)) *
                    (∑ τ, ∑ j ∈ Jset,
                      if rOf τ = r ∧ j ≤ min 8 (r + w - 1) then x τ j else 0) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro τ _
                rw [Finset.mul_sum]
              rw [hfac]
              ring
    rw [hInner]
    -- Reindex the telescoping band sum.
    have hReindex :
        (∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
          ((r : ℚ) * yH w r * hVal x rOf w r -
            ((H1 w + r : Nat) : ℚ) * yH w (r + 1) * hVal x rOf w r)) =
        yH w 2 * (2 * hVal x rOf w 2) +
          ∑ r ∈ (Finset.Icc 3 8 : Finset Nat),
            yH w r * ((r : ℚ) * hVal x rOf w r -
              ((H1 w + r - 1 : Nat) : ℚ) * hVal x rOf w (r - 1)) := by
      let h : Nat → ℚ := fun r => hVal x rOf w r
      have h9 : yH w 9 = 0 := hdual.2.2.2.1 w 9 (by norm_num)
      have hL := sum_Icc2_8 (fun r => (r : ℚ) * yH w r * h r -
        ((H1 w + r : Nat) : ℚ) * yH w (r + 1) * h r)
      have hR := sum_Icc3_8 (fun r => yH w r * ((r : ℚ) * h r -
        ((H1 w + r - 1 : Nat) : ℚ) * h (r - 1)))
      rw [hL, hR]
      have e3 : ((H1 w + 3 - 1 : Nat) : ℚ) = ((H1 w + 2 : Nat) : ℚ) := by rfl
      have e4 : ((H1 w + 4 - 1 : Nat) : ℚ) = ((H1 w + 3 : Nat) : ℚ) := by rfl
      have e5 : ((H1 w + 5 - 1 : Nat) : ℚ) = ((H1 w + 4 : Nat) : ℚ) := by rfl
      have e6 : ((H1 w + 6 - 1 : Nat) : ℚ) = ((H1 w + 5 : Nat) : ℚ) := by rfl
      have e7 : ((H1 w + 7 - 1 : Nat) : ℚ) = ((H1 w + 6 : Nat) : ℚ) := by rfl
      have e8 : ((H1 w + 8 - 1 : Nat) : ℚ) = ((H1 w + 7 : Nat) : ℚ) := by rfl
      simp only [e3, e4, e5, e6, e7, e8, h9]
      ring
    rw [hReindex]
    -- The `r >= 3` terms are nonnegative by Macaulay and `yH <= 0`.
    have hpart2 : 0 ≤
        ∑ r ∈ (Finset.Icc 3 8 : Finset Nat),
          yH w r * ((r : ℚ) * hVal x rOf w r -
            ((H1 w + r - 1 : Nat) : ℚ) * hVal x rOf w (r - 1)) := by
      apply Finset.sum_nonneg
      intro r hr
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr8 : r ≤ 8 := (Finset.mem_Icc.mp hr).2
      have hb := hx.band w hw r (Finset.mem_Icc.mpr ⟨by omega, hr8⟩)
      have hbne : r ≠ 2 := by omega
      simp only [if_false, hbne] at hb
      have hrow : (r : ℚ) * hVal x rOf w r -
          ((H1 w + r - 1 : Nat) : ℚ) * hVal x rOf w (r - 1) ≤ 0 := by
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (hdual.2.2.1 w r) hrow
    have hpart1 : yH w 2 * (((H1 w + 1 : Nat) : ℚ) * (H1 w : ℚ)) ≤
        yH w 2 * (2 * hVal x rOf w 2) := by
      have hb := hx.band w hw 2 (by simp)
      have hb' : (2 : ℚ) * hVal x rOf w 2 ≤
          ((H1 w + 1 : Nat) : ℚ) * (H1 w : ℚ) := by simpa using hb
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
      ∑ τ, ∑ j ∈ Jset, x τ j * (((n : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam) := by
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
    have hterm' := hterm
    rw [hexpand] at hterm'
    exact hterm'
  linarith

/-- A compressed dual certificate for a profile-cell model: a dual
feasible triple whose lower bound plus the open-cell rounding correction
is strictly greater than `-1`. -/
def Certifies {τ : Type*} [Fintype τ] (n : Nat) (Phi : ℤ) (p : Nat → Nat)
    (c : Cell) (rOf : τ → Nat) (loOf hiOf capOf : τ → Nat) : Prop :=
  ∃ (yType : τ → ℚ) (yR : Nat → ℚ) (yH : Nat → Nat → ℚ),
    DualFeasible n c rOf loOf hiOf (H1Of p) yType yR yH ∧
    (-1 : ℚ) <
      linConst n Phi p c.lam +
        dualObj n rOf capOf (H1Of p) yType yR yH + c.extra

end
end Q8LP
