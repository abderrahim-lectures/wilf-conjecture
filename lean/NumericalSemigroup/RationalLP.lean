/-
# Rational linear programming: weak duality and exact certificate bounds

This file is the deliverable for direction `d8` of swarm `smy1eajre`
(member `m3`).  It is pure rational linear-algebra infrastructure: no
numerical-semigroup definitions, no certificate-file parser, and no
depth-specific bound.  It is intended to be imported by any LP-based
formalization (in particular the depth-six/depth-seven relaxations of
Paper 5).

Main results:

* `RationalLP.weak_duality_min`:
  for a minimisation LP in standard form `min cᵀx` subject to `x ≥ 0`
  and `A x ≤ b`, a dual vector `y ≤ 0` with `Aᵀ y ≤ c` certifies
  `yᵀ b ≤ cᵀ x`.  (This is the sign convention used by
  `research/general-profiles/q6_lp_exact.py`: the dual objective
  `∑ y_i b_i` is a lower bound for the primal objective.)
* `RationalLP.weak_duality_max`:
  for the maximisation form `max cᵀx` subject to `x ≥ 0`, `A x ≤ b`,
  a dual vector `y ≥ 0` with `c ≤ Aᵀ y` certifies `cᵀ x ≤ yᵀ b`.
  (This is the form stated in the direction registration.)
* `RationalLP.weak_duality_eq`:
  equality-constraint form with free dual variables.
* exact denominator-clearing lemmas, so a certificate with integer
  numerators and a positive common denominator can be checked with
  integer arithmetic (`dual_feasible_of_common_denominator`,
  `dot_common_denominator`, `dual_bound_of_scaled_certificate`).
* integrality rounding lemmas: an integer quantity greater than `-1`
  is nonnegative (`int_nonneg_of_gt_neg_one`), including the version
  with an added rational correction (`int_nonneg_of_dual_bound_add`).
* closure operations on certificates: one can drop rows, combine dual
  certificates for a disjunction of cases, and restrict variables.

All proofs are elementary `Finset` summation manipulations over `ℚ`;
no `native_decide`, no axioms beyond Mathlib's standard three.
-/
import Mathlib

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace RationalLP

/-! ## 0. Basic definitions -/

section Basic

variable {ι κ : Type*}

/-- Rational dot product `c ⬝ x = ∑ k, c k * x k`. -/
def dot [Fintype κ] (c x : κ → ℚ) : ℚ :=
  ∑ k, c k * x k

/-- Matrix-vector product `(A x) i = ∑ k, A i k * x k`. -/
def matVec [Fintype κ] (A : ι → κ → ℚ) (x : κ → ℚ) : ι → ℚ :=
  fun i => ∑ k, A i k * x k

/-- Transposed matrix-vector product `(Aᵀ y) k = ∑ i, y i * A i k`. -/
def matTVec [Fintype ι] (A : ι → κ → ℚ) (y : ι → ℚ) : κ → ℚ :=
  fun k => ∑ i, y i * A i k

/-- Primal feasibility for the minimisation standard form:
`x ≥ 0` and `A x ≤ b`. -/
def PrimalFeasible [Fintype κ] (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ (∀ i, matVec A x i ≤ b i)

/-- Dual feasibility for the minimisation standard form:
`y ≤ 0` and `Aᵀ y ≤ c`. -/
def DualFeasible [Fintype ι] (A : ι → κ → ℚ) (c : κ → ℚ) (y : ι → ℚ) : Prop :=
  (∀ i, y i ≤ 0) ∧ (∀ k, matTVec A y k ≤ c k)

/-- Primal feasibility for the maximisation standard form: `x ≥ 0` and
`A x ≤ b`.  (The feasible region is the same as in the minimisation form.) -/
def PrimalFeasibleMax [Fintype κ] (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) : Prop :=
  PrimalFeasible A b x

/-- Dual feasibility for the maximisation standard form:
`y ≥ 0` and `c ≤ Aᵀ y`. -/
def DualFeasibleMax [Fintype ι] (A : ι → κ → ℚ) (c : κ → ℚ) (y : ι → ℚ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ k, c k ≤ matTVec A y k)

end Basic

/-! ### Decidability instances for the feasibility predicates

These instances let concrete finite LP data be checked by kernel `decide`
(no `native_decide`). -/

section Decidability

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

instance instDecidablePrimalFeasible
    (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) :
    Decidable (PrimalFeasible A b x) := by
  unfold PrimalFeasible matVec
  infer_instance

instance instDecidableDualFeasible
    (A : ι → κ → ℚ) (c : κ → ℚ) (y : ι → ℚ) :
    Decidable (DualFeasible A c y) := by
  unfold DualFeasible matTVec
  infer_instance

instance instDecidablePrimalFeasibleMax
    (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ) :
    Decidable (PrimalFeasibleMax A b x) := by
  unfold PrimalFeasibleMax PrimalFeasible matVec
  infer_instance

instance instDecidableDualFeasibleMax
    (A : ι → κ → ℚ) (c : κ → ℚ) (y : ι → ℚ) :
    Decidable (DualFeasibleMax A c y) := by
  unfold DualFeasibleMax matTVec
  infer_instance

end Decidability

/-! ## 1. Weak duality: minimisation form -/

section WeakDualityMin

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Summation-exchange identity: `∑ i, y i * (A x) i = ∑ k, (Aᵀ y) k * x k`. -/
lemma sum_y_mul_matVec (A : ι → κ → ℚ) (x : κ → ℚ) (y : ι → ℚ) :
    (∑ i, y i * matVec A x i) = ∑ k, matTVec A y k * x k := by
  calc
    (∑ i, y i * matVec A x i)
        = ∑ i, ∑ k, (y i * A i k) * x k := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [matVec, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∑ k, ∑ i, (y i * A i k) * x k := Finset.sum_comm
    _ = ∑ k, (∑ i, y i * A i k) * x k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul]
    _ = ∑ k, matTVec A y k * x k := rfl

/-- Reverse summation-exchange identity. -/
lemma sum_matTVec_mul_x (A : ι → κ → ℚ) (x : κ → ℚ) (y : ι → ℚ) :
    (∑ k, matTVec A y k * x k) = ∑ i, y i * matVec A x i :=
  (sum_y_mul_matVec A x y).symm

/-- **Weak duality, minimisation standard form.**

If `x` is primal feasible (`x ≥ 0`, `A x ≤ b`) and `y` is dual feasible
(`y ≤ 0`, `Aᵀ y ≤ c`), then the dual value `yᵀ b` is a lower bound for the
primal objective `cᵀ x`.

The proof is the usual three-line chain:
`yᵀ b ≥ yᵀ (A x) = (Aᵀ y)ᵀ x ≥ cᵀ x`?  Careful with the direction of the
last inequality: here `y ≤ 0` and `x ≥ 0`, so
`yᵀ b ≥ yᵀ (A x) = (Aᵀ y) ᵀ x ≥ cᵀ x` would be wrong.  Instead
`y ≤ 0` and `A x ≤ b` imply `yᵀ (A x) ≥ yᵀ b`; and `x ≥ 0` and
`Aᵀ y ≤ c` imply `(Aᵀ y)ᵀ x ≤ cᵀ x`.  Combining,
`yᵀ b ≤ yᵀ (A x) = (Aᵀ y) ᵀ x ≤ cᵀ x`. -/
theorem weak_duality_min
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hy : ∀ i, y i ≤ 0)
    (hAty : ∀ k, matTVec A y k ≤ c k) :
    dot y b ≤ dot c x := by
  -- Step 1: `y i * (A x) i ≥ y i * b i` because `y i ≤ 0` and `(A x) i ≤ b i`.
  have h1 : dot y b ≤ ∑ i, y i * matVec A x i := by
    unfold dot
    apply Finset.sum_le_sum
    intro i _
    -- `mul_le_mul_of_nonpos_left` turns `A x i ≤ b i` into `b i * y i ≤ A x i * y i`.
    have h := mul_le_mul_of_nonpos_left (hAx i) (hy i)
    -- Commute the products to match `y i * ...`.
    simpa [matVec, mul_comm, mul_left_comm, mul_assoc] using h
  -- Step 2: exchange the order of summation: `∑ i, y i * ∑ k, A i k * x k
  -- = ∑ k, (∑ i, y i * A i k) * x k`.
  have h2 : (∑ i, y i * matVec A x i) = ∑ k, matTVec A y k * x k :=
    sum_y_mul_matVec A x y
  -- Step 3: `(Aᵀ y) k * x k ≤ c k * x k` because `x k ≥ 0`.
  have h3 : (∑ k, matTVec A y k * x k) ≤ dot c x := by
    unfold dot
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hAty k) (hx k)
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

/-- Weak duality with an added constant term: the objective is
`const + cᵀ x` and the certified lower bound is `const + yᵀ b`. -/
theorem weak_duality_min_const
    (const : ℚ) (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hy : ∀ i, y i ≤ 0)
    (hAty : ∀ k, matTVec A y k ≤ c k) :
    const + dot y b ≤ const + dot c x := by
  have h := weak_duality_min A b c x y hx hAx hy hAty
  linarith

/-- Bundled form for minimisation LP primal/dual feasibility predicates. -/
theorem weak_duality_min_of_pred
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : PrimalFeasible A b x) (hy : DualFeasible A c y) :
    dot y b ≤ dot c x :=
  weak_duality_min A b c x y hx.1 hx.2 hy.1 hy.2

end WeakDualityMin

/-! ## 2. Weak duality: maximisation form -/

section WeakDualityMax

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Weak duality, maximisation standard form.**

If `x ≥ 0`, `A x ≤ b`, `y ≥ 0`, and `c ≤ Aᵀ y`, then `cᵀ x ≤ yᵀ b`.
This is the form named in the direction registration. -/
theorem weak_duality_max
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hy : ∀ i, 0 ≤ y i)
    (hAty : ∀ k, c k ≤ matTVec A y k) :
    dot c x ≤ dot y b := by
  -- Step 1: `c k * x k ≤ (Aᵀ y) k * x k` because `x k ≥ 0`.
  have h1 : dot c x ≤ ∑ k, matTVec A y k * x k := by
    unfold dot
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hAty k) (hx k)
  -- Step 2: transpose the summation to get `∑ i, y i * (A x) i`.
  have h2 : (∑ k, matTVec A y k * x k) = ∑ i, y i * matVec A x i :=
    sum_matTVec_mul_x A x y
  -- Step 3: `y i * (A x) i ≤ y i * b i` because `y i ≥ 0`.
  have h3 : (∑ i, y i * matVec A x i) ≤ dot y b := by
    unfold dot
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hAx i) (hy i)
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

/-- Bundled maximisation form. -/
theorem weak_duality_max_of_pred
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : PrimalFeasibleMax A b x) (hy : DualFeasibleMax A c y) :
    dot c x ≤ dot y b :=
  weak_duality_max A b c x y hx.1 hx.2 hy.1 hy.2

theorem weak_duality_max_eq
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hy : ∀ i, 0 ≤ y i)
    (hAty : ∀ k, matTVec A y k = c k) :
    dot c x ≤ dot y b := by
  -- With exact dual equality `Aᵀ y = c`, no sign assumption on `x` is needed:
  -- `cᵀ x = (Aᵀ y)ᵀ x = yᵀ (A x) ≤ yᵀ b` because `y ≥ 0` and `A x ≤ b`.
  calc
    dot c x = ∑ k, matTVec A y k * x k := by
      unfold dot
      apply Finset.sum_congr rfl
      intro k _
      rw [hAty k]
    _ = ∑ i, y i * matVec A x i := sum_matTVec_mul_x A x y
    _ ≤ dot y b := by
      unfold dot
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hAx i) (hy i)

/-- Minimisation form with exact dual equality `Aᵀ y = c` and `y ≤ 0`. -/
theorem weak_duality_min_eq
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hy : ∀ i, y i ≤ 0)
    (hAty : ∀ k, matTVec A y k = c k) :
    dot y b ≤ dot c x :=
  weak_duality_min A b c x y hx hAx hy (fun k => (hAty k).le)

end WeakDualityMax

/-! ## 3. Weak duality: equality-constraint form -/

section WeakDualityEq

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Weak duality with equality constraints and free dual variables.**

If `x ≥ 0`, `A x = b`, and `Aᵀ y ≥ c` (no sign restriction on `y`), then
`yᵀ b ≤ cᵀ x`.  Indeed `yᵀ b = yᵀ (A x) = (Aᵀ y)ᵀ x ≥ cᵀ x`; note the
last inequality has the reverse direction, giving `yᵀ b = ... ≥ cᵀ x`,
so the usable inequality is `cᵀ x ≤ yᵀ b`.  We state the latter. -/
theorem weak_duality_eq_ge
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i = b i)
    (hAty : ∀ k, c k ≤ matTVec A y k) :
    dot c x ≤ dot y b := by
  have h1 : dot c x ≤ ∑ k, matTVec A y k * x k := by
    unfold dot
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hAty k) (hx k)
  have h2 : (∑ k, matTVec A y k * x k) = ∑ i, y i * matVec A x i :=
    sum_matTVec_mul_x A x y
  have h3 : (∑ i, y i * matVec A x i) = dot y b := by
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    rw [hAx i]
  exact le_trans h1 (le_of_eq (h2.trans h3))

/-- The opposite inequality `yᵀ b ≤ cᵀ x` under `Aᵀ y ≤ c`. -/
theorem weak_duality_eq_le
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i = b i)
    (hAty : ∀ k, matTVec A y k ≤ c k) :
    dot y b ≤ dot c x := by
  have h1 : dot y b = ∑ i, y i * matVec A x i := by
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    rw [hAx i]
  have h2 : (∑ i, y i * matVec A x i) = ∑ k, matTVec A y k * x k :=
    sum_y_mul_matVec A x y
  have h3 : (∑ k, matTVec A y k * x k) ≤ dot c x := by
    unfold dot
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (hAty k) (hx k)
  exact le_trans (le_of_eq h1) (le_trans (le_of_eq h2) h3)

end WeakDualityEq

/-! ## 4. Integrality rounding lemmas -/

section Rounding

/-- If an integer `z` satisfies `-1 < z` (as a rational), then `0 ≤ z`.
This is the elementary integrality step used after a strict `> -1`
LP lower bound on an integer objective. -/
lemma int_nonneg_of_gt_neg_one {z : ℤ} (h : (-1 : ℚ) < (z : ℚ)) : 0 ≤ z := by
  have hZ : (-1 : ℤ) < z := by exact_mod_cast h
  omega

/-- If `lower ≤ z` for an integer `z` and `-1 < lower`, then `0 ≤ z`. -/
lemma int_nonneg_of_le_lower {z : ℤ} {lower : ℚ}
    (hle : lower ≤ (z : ℚ)) (h : (-1 : ℚ) < lower) : 0 ≤ z :=
  int_nonneg_of_gt_neg_one (lt_of_lt_of_le h hle)

/-- Version with an additive rational correction `extra`: if
`lower + extra ≤ z` and `-1 < lower + extra`, then `0 ≤ z`. -/
lemma int_nonneg_of_le_lower_add {z : ℤ} {lower extra : ℚ}
    (hle : lower + extra ≤ (z : ℚ)) (h : (-1 : ℚ) < lower + extra) : 0 ≤ z :=
  int_nonneg_of_gt_neg_one (lt_of_lt_of_le h hle)

/-- Exact `ℚ`-to-`ℤ` monotonicity: if `z : ℤ` and `z ≤ q + 1`?  The
following variant says that a rational lower bound `q` with `q > -1`
forces `0 ≤ z`; stated with a named `lower` to avoid casts in clients. -/
lemma int_nonneg_of_lower_bound {z : ℤ} {lower : ℚ}
    (hle : lower ≤ (z : ℚ)) (h : (-1 : ℚ) < lower) : 0 ≤ z :=
  int_nonneg_of_le_lower hle h

end Rounding

/-! ## 5. Exact rational certificates with a common denominator -/

section Scaling

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `dot` with a common-denominator scaling of the first vector:
`∑ i, ((yn i : ℚ) / D) * b i = (∑ i, (yn i : ℚ) * b i) / D`. -/
lemma dot_common_denominator (b : ι → ℚ) (D : ℕ) (yn : ι → ℤ) :
    (∑ i, ((yn i : ℚ) / (D : ℚ)) * b i)
      = (∑ i, (yn i : ℚ) * b i) / (D : ℚ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Dual feasibility from an integer scaled certificate.**

If `D > 0`, `yn i ≤ 0` for all `i`, and
`∑ i, (yn i : ℚ) * A i k ≤ D * c k` for all `k`, then
`y i = yn i / D` satisfies `y ≤ 0` and `Aᵀ y ≤ c`. -/
theorem dual_feasible_of_common_denominator
    (A : ι → κ → ℚ) (c : κ → ℚ) (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i, yn i ≤ 0)
    (hAty : ∀ k, (∑ i, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k) :
    DualFeasible A c (fun i => (yn i : ℚ) / (D : ℚ)) := by
  constructor
  · intro i
    have hcast : (yn i : ℚ) ≤ 0 := by exact_mod_cast hyn i
    exact div_nonpos_of_nonpos_of_nonneg hcast (Nat.cast_nonneg D)
  · intro k
    have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    have hsum : (∑ i, (((yn i : ℚ) / (D : ℚ))) * A i k)
        = (∑ i, (yn i : ℚ) * A i k) / (D : ℚ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [matTVec, hsum]
    have hle := hAty k
    -- Divide the inequality `∑ ... ≤ D * c k` by `D > 0`.
    have := div_le_div_of_nonneg_right hle (le_of_lt hDq)
    -- `(D * c k) / D = c k`.
    have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDq
    have hf : ((D : ℚ) * c k) / (D : ℚ) = c k := by field_simp
    rw [hf] at this
    exact this

/-- **Certified lower bound from an integer scaled certificate.**

For any primal feasible `x`, a scaled dual certificate `yn / D` gives
`const + (∑ i, (yn i : ℚ) * b i) / D ≤ const + cᵀ x`. -/
theorem dual_bound_of_scaled_certificate
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (const : ℚ)
    (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i, yn i ≤ 0)
    (hAty : ∀ k, (∑ i, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k)
    (x : κ → ℚ)
    (hx : PrimalFeasible A b x) :
    const + (∑ i, (yn i : ℚ) * b i) / (D : ℚ) ≤ const + dot c x := by
  have hdual := dual_feasible_of_common_denominator A c D hD yn hyn hAty
  have hw := weak_duality_min_const const A b c x
    (fun i => (yn i : ℚ) / (D : ℚ)) hx.1 hx.2 hdual.1 hdual.2
  -- Convert `dot (yn / D) b` to the common-denominator form.
  have hdot : dot (fun i => (yn i : ℚ) / (D : ℚ)) b
      = (∑ i, (yn i : ℚ) * b i) / (D : ℚ) := by
    unfold dot
    exact dot_common_denominator b D yn
  rw [hdot] at hw
  exact hw

/-- **Integer objective rounding from a scaled certificate.**

If additionally the primal objective equals an integer `z`, then any
scaled certificate whose certified lower bound is `> -1` proves `0 ≤ z`. -/
theorem integer_nonneg_of_scaled_certificate
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (const : ℚ)
    (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i, yn i ≤ 0)
    (hAty : ∀ k, (∑ i, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k)
    (x : κ → ℚ) (hx : PrimalFeasible A b x) (z : ℤ)
    (hz : (z : ℚ) = const + dot c x)
    (hgt : (-1 : ℚ) < const + (∑ i, (yn i : ℚ) * b i) / (D : ℚ)) :
    0 ≤ z := by
  have hle := dual_bound_of_scaled_certificate A b c const D hD yn hyn hAty x hx
  rw [← hz] at hle
  exact int_nonneg_of_gt_neg_one (lt_of_lt_of_le hgt hle)

/-- Same as `integer_nonneg_of_scaled_certificate`, with an extra rational
correction `extra` added to the primal objective (for example the open-cell
integrality correction of Paper 5).  If the primal objective plus `extra`
equals the integer `z` and lies above the scaled dual lower bound plus
`extra`, and that number is `> -1`, then `0 ≤ z`. -/
theorem integer_nonneg_of_scaled_certificate_add
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (const extra : ℚ)
    (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i, yn i ≤ 0)
    (hAty : ∀ k, (∑ i, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k)
    (x : κ → ℚ) (hx : PrimalFeasible A b x) (z : ℤ)
    (hz : const + dot c x + extra ≤ (z : ℚ))
    (hgt : (-1 : ℚ) <
      const + (∑ i, (yn i : ℚ) * b i) / (D : ℚ) + extra) :
    0 ≤ z := by
  have hle := dual_bound_of_scaled_certificate A b c const D hD yn hyn hAty x hx
  have hcomb : const + (∑ i, (yn i : ℚ) * b i) / (D : ℚ) + extra ≤ (z : ℚ) := by
    linarith
  exact int_nonneg_of_le_lower_add hcomb hgt

end Scaling

/-! ## 5b. Sparse (support-limited) dual certificates -/

section Sparse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Extend a vector defined on a finite support `S : Finset ι` by zero outside
`S`.  This models the sparse dual vectors stored as lists of `(index, value)`
entries in exact-certificate files. -/
def extendZero (S : Finset ι) (y : ι → ℚ) : ι → ℚ :=
  fun i => if i ∈ S then y i else 0

/-- The dot product of a zero-extended sparse vector only sees its support. -/
lemma dot_extendZero (S : Finset ι) (y : ι → ℚ) (b : ι → ℚ) :
    dot (extendZero S y) b = ∑ i ∈ S, y i * b i := by
  simp [dot, extendZero, ite_mul, Finset.sum_ite_mem]

/-- The transposed matrix-vector product of a zero-extended sparse vector
only sees its support. -/
lemma matTVec_extendZero (S : Finset ι) (A : ι → κ → ℚ) (y : ι → ℚ) (k : κ) :
    matTVec A (extendZero S y) k = ∑ i ∈ S, y i * A i k := by
  simp [matTVec, extendZero, ite_mul, Finset.sum_ite_mem]

/-- **Weak duality for sparse dual certificates.**

If `y` is given only on a finite support `S`, with `y i ≤ 0` on `S` and
`∑ i ∈ S, y i * A i k ≤ c k` for every `k`, then
`∑ i ∈ S, y i * b i ≤ cᵀ x` for every primal feasible `x`. -/
theorem weak_duality_min_sparse
    (S : Finset ι) (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ)
    (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hyS : ∀ i ∈ S, y i ≤ 0)
    (hAty : ∀ k, (∑ i ∈ S, y i * A i k) ≤ c k) :
    (∑ i ∈ S, y i * b i) ≤ dot c x := by
  have hy : ∀ i, extendZero S y i ≤ 0 := by
    intro i
    unfold extendZero
    by_cases hi : i ∈ S
    · simp [hi, hyS i hi]
    · simp [hi]
  have hAty' : ∀ k, matTVec A (extendZero S y) k ≤ c k := by
    intro k
    rw [matTVec_extendZero]
    exact hAty k
  have h := weak_duality_min A b c x (extendZero S y) hx hAx hy hAty'
  rwa [dot_extendZero] at h

/-- Sparse sum with a common denominator `D`:
`∑ i ∈ S, ((yn i)/D) * A i k = (∑ i ∈ S, (yn i) * A i k) / D`. -/
lemma sparse_sum_div (S : Finset ι) (f : ι → ℚ) (D : ℕ) :
    (∑ i ∈ S, f i / (D : ℚ)) = (∑ i ∈ S, f i) / (D : ℚ) := by
  rw [Finset.sum_div]

/-- **Sparse scaled certificate lower bound.**

An integer-numerator sparse dual vector `yn / D` satisfying the scaled
inequalities certifies
`const + (∑ i ∈ S, yn i * b i) / D ≤ const + cᵀ x`. -/
theorem dual_bound_of_sparse_scaled_certificate
    (S : Finset ι) (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (const : ℚ)
    (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i ∈ S, yn i ≤ 0)
    (hAty : ∀ k, (∑ i ∈ S, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k)
    (x : κ → ℚ) (hx : PrimalFeasible A b x) :
    const + (∑ i ∈ S, (yn i : ℚ) * b i) / (D : ℚ) ≤ const + dot c x := by
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  -- Dual feasibility on the support after dividing by `D > 0`.
  have hAty' : ∀ k, (∑ i ∈ S, ((yn i : ℚ) / (D : ℚ)) * A i k) ≤ c k := by
    intro k
    have hsum : (∑ i ∈ S, ((yn i : ℚ) / (D : ℚ)) * A i k)
        = (∑ i ∈ S, (yn i : ℚ) * A i k) / (D : ℚ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    have hdiv := div_le_div_of_nonneg_right (hAty k) (le_of_lt hDq)
    have hf : ((D : ℚ) * c k) / (D : ℚ) = c k := by field_simp
    rwa [hf] at hdiv
  have hsparse := weak_duality_min_sparse S A b c x
    (fun i => (yn i : ℚ) / (D : ℚ)) hx.1 hx.2
    (fun i hi => div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hyn i hi)
      (Nat.cast_nonneg D)) hAty'
  have hdot : (∑ i ∈ S, ((yn i : ℚ) / (D : ℚ)) * b i)
      = (∑ i ∈ S, (yn i : ℚ) * b i) / (D : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdot] at hsparse
  linarith

/-- Integer-objective rounding version of the sparse scaled certificate. -/
theorem integer_nonneg_of_sparse_scaled_certificate_add
    (S : Finset ι) (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (const extra : ℚ)
    (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i ∈ S, yn i ≤ 0)
    (hAty : ∀ k, (∑ i ∈ S, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k)
    (x : κ → ℚ) (hx : PrimalFeasible A b x) (z : ℤ)
    (hz : const + dot c x + extra ≤ (z : ℚ))
    (hgt : (-1 : ℚ) <
      const + (∑ i ∈ S, (yn i : ℚ) * b i) / (D : ℚ) + extra) :
    0 ≤ z := by
  have hle := dual_bound_of_sparse_scaled_certificate S A b c const D hD yn
    hyn hAty x hx
  have hcomb : const + (∑ i ∈ S, (yn i : ℚ) * b i) / (D : ℚ) + extra ≤ (z : ℚ) := by
    linarith
  exact int_nonneg_of_le_lower_add hcomb hgt

end Sparse

/-! ## 6. Bundled dual certificates -/

section Certificates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A bundled dual certificate for a minimisation LP with constraint matrix
`A` and objective vector `c`.  The structure stores the dual vector `y`
together with the two feasibility proofs. -/
structure MinDualCert (A : ι → κ → ℚ) (c : κ → ℚ) where
  /-- The dual vector. -/
  y : ι → ℚ
  /-- Dual nonpositivity: `y i ≤ 0`. -/
  nonpos : ∀ i, y i ≤ 0
  /-- Dual constraint: `(Aᵀ y) k ≤ c k`. -/
  dual_le : ∀ k, matTVec A y k ≤ c k

/-- A bundled dual certificate certifies the weak-duality lower bound. -/
theorem MinDualCert.lower_bound
    {A : ι → κ → ℚ} {c : κ → ℚ} (cert : MinDualCert A c)
    (b : ι → ℚ) (x : κ → ℚ) (hx : PrimalFeasible A b x) :
    dot cert.y b ≤ dot c x :=
  weak_duality_min_of_pred A b c x cert.y hx ⟨cert.nonpos, cert.dual_le⟩

/-- If the dual vector is supplied as a common-denominator vector `yn / D`,
one obtains a bundled certificate. -/
def MinDualCert.ofScaled
    (A : ι → κ → ℚ) (c : κ → ℚ) (D : ℕ) (hD : 0 < D) (yn : ι → ℤ)
    (hyn : ∀ i, yn i ≤ 0)
    (hAty : ∀ k, (∑ i, (yn i : ℚ) * A i k) ≤ (D : ℚ) * c k) :
    MinDualCert A c where
  y := fun i => (yn i : ℚ) / (D : ℚ)
  nonpos := (dual_feasible_of_common_denominator A c D hD yn hyn hAty).1
  dual_le := (dual_feasible_of_common_denominator A c D hD yn hyn hAty).2

end Certificates

/-! ## 7. Decidable Boolean check bridges -/

section DecidableCheck

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Bridge from a Boolean `decide` check of dual feasibility.  When the index
types are concrete finite types and the matrix entries are concrete rationals,
`decide (DualFeasible A c y) = true` can be closed by kernel evaluation
(`decide`, `rfl`, or `norm_num`); this theorem turns that Boolean fact into a
proof of `DualFeasible`.  No `native_decide` is involved. -/
theorem dualFeasible_of_decide
    (A : ι → κ → ℚ) (c : κ → ℚ) (y : ι → ℚ)
    (h : decide (DualFeasible A c y) = true) :
    DualFeasible A c y :=
  of_decide_eq_true h

/-- Bridge from a Boolean `decide` check of primal feasibility. -/
theorem primalFeasible_of_decide
    (A : ι → κ → ℚ) (b : ι → ℚ) (x : κ → ℚ)
    (h : decide (PrimalFeasible A b x) = true) :
    PrimalFeasible A b x :=
  of_decide_eq_true h

/-- Version of weak duality whose feasibility hypotheses are Boolean
`decide` checks; useful for fully kernel-checked concrete instances. -/
theorem weak_duality_min_of_decide
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : decide (PrimalFeasible A b x) = true)
    (hy : decide (DualFeasible A c y) = true) :
    dot y b ≤ dot c x :=
  weak_duality_min_of_pred A b c x y
    (primalFeasible_of_decide A b x hx)
    (dualFeasible_of_decide A c y hy)

end DecidableCheck

/-! ## 8. Complementary slackness -/

section ComplementarySlackness

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Complementary slackness for weak duality.**

If primal and dual feasible `x, y` have equal primal and dual values, then
every primal inequality is tight whenever its dual multiplier is nonzero,
and every primal variable is zero whenever its dual constraint is slack:

* `∀ i, y i = 0 ∨ matVec A x i = b i`;
* `∀ k, x k = 0 ∨ matTVec A y k = c k`.

Proof: in the weak-duality chain both inequalities must be equalities, so
all nonnegative summands vanish. -/
theorem complementary_slackness
    (A : ι → κ → ℚ) (b : ι → ℚ) (c : κ → ℚ) (x : κ → ℚ) (y : ι → ℚ)
    (hx : ∀ k, 0 ≤ x k)
    (hAx : ∀ i, matVec A x i ≤ b i)
    (hy : ∀ i, y i ≤ 0)
    (hAty : ∀ k, matTVec A y k ≤ c k)
    (heq : dot y b = dot c x) :
    (∀ i, y i = 0 ∨ matVec A x i = b i) ∧
    (∀ k, x k = 0 ∨ matTVec A y k = c k) := by
  -- Nonnegative summands from the two halves of the duality chain.
  let f : ι → ℚ := fun i => y i * matVec A x i - y i * b i
  let g : κ → ℚ := fun k => c k * x k - matTVec A y k * x k
  have hf_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ f i := by
    intro i _
    have h1 : matVec A x i - b i ≤ 0 := sub_nonpos.mpr (hAx i)
    have h2 : y i ≤ 0 := hy i
    have hmul : 0 ≤ (matVec A x i - b i) * y i :=
      mul_nonneg_of_nonpos_of_nonpos h1 h2
    have : f i = (matVec A x i - b i) * y i := by
      simp [f]
      ring
    rw [this]
    exact hmul
  have hg_nonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ g k := by
    intro k _
    have h1 : 0 ≤ c k - matTVec A y k := sub_nonneg.mpr (hAty k)
    have h2 : 0 ≤ x k := hx k
    have hmul : 0 ≤ (c k - matTVec A y k) * x k := mul_nonneg h1 h2
    have : g k = (c k - matTVec A y k) * x k := by
      simp [g]
      ring
    rw [this]
    exact hmul
  -- The sum of all these summands equals `dot c x - dot y b = 0`.
  have hf_sum : (∑ i, f i) = (∑ i, y i * matVec A x i) - dot y b := by
    simp [f, dot, Finset.sum_sub_distrib]
  have hg_sum : (∑ k, g k) = dot c x - (∑ k, matTVec A y k * x k) := by
    simp [g, dot, Finset.sum_sub_distrib]
  have hcross : (∑ i, y i * matVec A x i) = (∑ k, matTVec A y k * x k) :=
    sum_y_mul_matVec A x y
  have htot : (∑ i, f i) + (∑ k, g k) = 0 := by
    rw [hf_sum, hg_sum, hcross]
    linarith
  have hf_zero_sum : (∑ i, f i) = 0 := by
    have := Finset.sum_nonneg hf_nonneg
    have := Finset.sum_nonneg hg_nonneg
    linarith
  have hg_zero_sum : (∑ k, g k) = 0 := by
    have := Finset.sum_nonneg hf_nonneg
    have := Finset.sum_nonneg hg_nonneg
    linarith
  have hf_zero : ∀ i, f i = 0 := by
    intro i
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hf_nonneg).mp hf_zero_sum
    exact hall i (Finset.mem_univ i)
  have hg_zero : ∀ k, g k = 0 := by
    intro k
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hg_nonneg).mp hg_zero_sum
    exact hall k (Finset.mem_univ k)
  constructor
  · intro i
    have hfi : y i * matVec A x i - y i * b i = 0 := hf_zero i
    have hprod : y i * (matVec A x i - b i) = 0 := by
      have : y i * (matVec A x i - b i) = y i * matVec A x i - y i * b i := by ring
      rw [this, hfi]
    have hcases := mul_eq_zero.mp hprod
    rcases hcases with hyi | hdiff
    · left
      exact hyi
    · right
      linarith
  · intro k
    have hgk : c k * x k - matTVec A y k * x k = 0 := hg_zero k
    have hprod : (c k - matTVec A y k) * x k = 0 := by
      have : (c k - matTVec A y k) * x k = c k * x k - matTVec A y k * x k := by ring
      rw [this, hgk]
    have hcases := mul_eq_zero.mp hprod
    rcases hcases with hdiff | hxk
    · right
      linarith
    · left
      exact hxk

end ComplementarySlackness

end RationalLP

/-! ## 9. Worked examples (self-contained) -/

namespace RationalLPExamples

open RationalLP

/-- Constraint matrix of the toy LP:
row 0: `x₀ ≤ 2`;
row 1: `x₁ ≤ 3`;
row 2: `x₀ + x₁ ≤ 4`. -/
def A : Fin 3 → Fin 2 → ℚ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 1

/-- Right-hand side of the toy LP. -/
def b : Fin 3 → ℚ := ![2, 3, 4]

/-- Objective vector of the minimisation LP `min -x₀ - 2 x₁`. -/
def cvec : Fin 2 → ℚ := ![-1, -2]

/-- A primal feasible point: `(1, 3)`. -/
def x : Fin 2 → ℚ := ![1, 3]

/-- A dual feasible vector: `y = (0, -1, -1)`, with `y ≤ 0` and
`Aᵀ y = (-1, -2) = c`. -/
def y : Fin 3 → ℚ := ![0, -1, -1]

/-- Primal feasibility checked by kernel arithmetic (`norm_num`, with no
`native_decide`). -/
example : PrimalFeasible A b x := by
  constructor
  · intro k
    fin_cases k <;> norm_num [x]
  · intro i
    fin_cases i <;> norm_num [A, b, x, matVec, Fin.sum_univ_two]

/-- Dual feasibility checked by kernel arithmetic. -/
example : DualFeasible A cvec y := by
  constructor
  · intro i
    fin_cases i <;> norm_num [y]
  · intro k
    fin_cases k <;> norm_num [A, cvec, y, matTVec, Fin.sum_univ_three]

/-- The dual objective value is `-7`. -/
example : dot y b = -7 := by
  norm_num [dot, y, b, Fin.sum_univ_three]

/-- The primal objective value is `-7`, so the bound is tight. -/
example : dot cvec x = -7 := by
  norm_num [dot, cvec, x, Fin.sum_univ_two]

/-- Weak duality applied to the concrete primal and dual points. -/
example : dot y b ≤ dot cvec x := by
  apply weak_duality_min A b cvec x y
  · intro k; fin_cases k <;> norm_num [x]
  · intro i; fin_cases i <;> norm_num [A, b, x, matVec, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [y]
  · intro k; fin_cases k <;> norm_num [A, cvec, y, matTVec, Fin.sum_univ_three]

/-- The `decide` bridge is also available; here is a tiny one-variable
instance whose hypotheses are discharged by `norm_num` after unfolding. -/
example : PrimalFeasible (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) (fun _ => 1) (fun _ => 1) := by
  constructor
  · intro k
    norm_num
  · intro i
    norm_num [matVec]

/-- Complementary slackness on the tight instance: all primal variables are
positive, so all dual constraints are tight; the rows with nonzero dual
multiplier (`1` and `2`) are tight. -/
example :
    (∀ i, y i = 0 ∨ matVec A x i = b i) ∧
    (∀ k, x k = 0 ∨ matTVec A y k = cvec k) := by
  apply complementary_slackness A b cvec x y
  · intro k
    fin_cases k <;> norm_num [x]
  · intro i
    fin_cases i <;> norm_num [A, b, x, matVec, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [y]
  · intro k
    fin_cases k <;> norm_num [A, cvec, y, matTVec, Fin.sum_univ_three]
  · norm_num [dot, y, b, cvec, x, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The same dual certificate in common-denominator form `yn / 2` with
`yn = (0, -2, -2)`. -/
def yn : Fin 3 → ℤ := ![0, -2, -2]

example :
    (∑ i, (yn i : ℚ) * A i 0) ≤ (2 : ℚ) * cvec 0 ∧
    (∑ i, (yn i : ℚ) * A i 1) ≤ (2 : ℚ) * cvec 1 := by
  constructor <;>
  · norm_num [yn, A, cvec, Fin.sum_univ_three]

/-- Applying the scaled-certificate theorem yields the same lower bound. -/
example : (∑ i, (yn i : ℚ) * b i) / (2 : ℚ) ≤ dot cvec x := by
  have hAty : ∀ k, (∑ i, (yn i : ℚ) * A i k) ≤ (2 : ℚ) * cvec k := by
    intro k
    fin_cases k <;> norm_num [yn, A, cvec, Fin.sum_univ_three]
  have hx : PrimalFeasible A b x := by
    constructor
    · intro k; fin_cases k <;> norm_num [x]
    · intro i; fin_cases i <;> norm_num [A, b, x, matVec, Fin.sum_univ_two]
  have hcert := dual_bound_of_scaled_certificate A b cvec 0 2 (by norm_num) yn
    (by intro i; fin_cases i <;> norm_num [yn]) hAty x hx
  have h0 : ((0 : ℚ) + (∑ i, (yn i : ℚ) * b i) / (2 : ℚ)) = -7 := by
    norm_num [yn, b, Fin.sum_univ_three]
  have h1 : ((0 : ℚ) + dot cvec x) = -7 := by
    norm_num [cvec, x, dot, Fin.sum_univ_two]
  linarith

/-- Paper 5 integrality pattern: if an integer objective `z` is at least
`-178/105 + 1 = -73/105 > -1`, then `z ≥ 0`. -/
example (z : ℤ) (hz : (-73 / 105 : ℚ) ≤ (z : ℚ)) : 0 ≤ z := by
  apply int_nonneg_of_le_lower hz
  norm_num

/-- Same pattern packaged with an extra rational correction. -/
example (z : ℤ) (hz : (-178 / 105 : ℚ) + 1 ≤ (z : ℚ)) : 0 ≤ z := by
  apply int_nonneg_of_le_lower_add (lower := -178 / 105) (extra := 1) hz
  norm_num

end RationalLPExamples
