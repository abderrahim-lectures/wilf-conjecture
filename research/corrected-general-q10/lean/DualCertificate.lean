import Mathlib

/-!
# Exact rational LP dual certificates: checker and soundness

This file formalizes the linear-algebra core used by the depth-9 and
depth-10 profile relaxations.  A model has `N` nonnegative variables
(plus a declared list of free variables) and sparse linear constraints
`A x ≤ b`, with an objective lower bound `const + c ⬝ x`.  A sparse dual
vector `y ≤ 0` with `Aᵀ y ≤ c` (equality on free columns) yields the lower
bound `const + y ⬝ b`.

`checkDual` is a computable checker on lists of rational numbers.  The
theorem `checkDual_sound` proves, with no axioms beyond Lean's kernel, that
acceptance implies the dual lower bound for every feasible rational point.
-/

open scoped BigOperators

namespace DualCertificate

/-- Coefficient of variable `k` in a sparse row. -/
def rowCoeff (row : List (ℕ × ℚ)) (k : ℕ) : ℚ :=
  (row.map (fun p => if p.1 = k then p.2 else 0)).sum

/-- Evaluation of a sparse row at `x`. -/
def rowEvalList (x : ℕ → ℚ) (row : List (ℕ × ℚ)) : ℚ :=
  (row.map (fun p => p.2 * x p.1)).sum

/-- Sparse dual vector converted to a dense coefficient function. -/
def yCoeff (y : List (ℕ × ℚ)) (ri : ℕ) : ℚ :=
  (y.map (fun p => if p.1 = ri then p.2 else 0)).sum

/-- Dense dual left-hand side at variable `k`. -/
def dualAt (rows : List (List (ℕ × ℚ))) (y : List (ℕ × ℚ)) (k : ℕ) : ℚ :=
  ∑ ri ∈ Finset.range rows.length, yCoeff y ri * rowCoeff (rows.getD ri []) k

/-- Dense primal objective value. -/
def objEval (N : ℕ) (c : List ℚ) (x : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, c.getD k 0 * x k

/-- Computable exact rational dual checker. -/
def checkDual (N : ℕ) (rows : List (List (ℕ × ℚ))) (ubs c : List ℚ)
    (free : List ℕ) (const : ℚ) (y : List (ℕ × ℚ)) (target : ℚ) : Bool :=
  (rows.all fun row => row.all fun p => decide (p.1 < N)) &&
  (y.all fun p => decide (p.1 < rows.length) && decide (p.2 ≤ 0)) &&
  ((List.range N).all fun k =>
    let v := dualAt rows y k
    if k ∈ free then decide (v = c.getD k 0) else decide (v ≤ c.getD k 0)) &&
  decide (const + (∑ ri ∈ Finset.range rows.length,
      yCoeff y ri * ubs.getD ri 0) > target)

/-- Sparse row evaluation equals the dense finite sum when all indices are `< N`. -/
lemma rowEvalList_eq_sum (x : ℕ → ℚ) (row : List (ℕ × ℚ)) {N : ℕ}
    (hrow : ∀ p ∈ row, p.1 < N) :
    rowEvalList x row = ∑ k ∈ Finset.range N, rowCoeff row k * x k := by
  induction row with
  | nil => simp [rowEvalList, rowCoeff]
  | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      have ha : a < N := hrow (a, b) (by simp)
      have hrest : ∀ p ∈ rest, p.1 < N := fun p hp => hrow p (by simp [hp])
      have ih' := ih hrest
      simp only [rowEvalList, rowCoeff, List.map_cons, List.sum_cons] at ih' ⊢
      rw [ih']
      have hcoeff : ∀ k, rowCoeff ((a, b) :: rest) k =
          (if a = k then b else 0) + rowCoeff rest k := by
        intro k
        simp [rowCoeff, List.map_cons, List.sum_cons]
      have hsum : (∑ k ∈ Finset.range N, (if a = k then b else 0) * x k)
          = b * x a := by
        have hrew : (∑ k ∈ Finset.range N, (if a = k then b else 0) * x k)
            = ∑ k ∈ Finset.range N, (if a = k then b * x k else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          split_ifs <;> ring
        rw [hrew, Finset.sum_ite_eq]
        simp [ha]
      calc
        b * x a + ∑ k ∈ Finset.range N, rowCoeff rest k * x k
            = (∑ k ∈ Finset.range N, (if a = k then b else 0) * x k)
              + ∑ k ∈ Finset.range N, rowCoeff rest k * x k := by
                rw [hsum]
        _ = ∑ k ∈ Finset.range N,
              ((if a = k then b else 0) + rowCoeff rest k) * x k := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro k hk
                ring
        _ = ∑ k ∈ Finset.range N, rowCoeff ((a, b) :: rest) k * x k := by
                apply Finset.sum_congr rfl
                intro k hk
                rw [hcoeff k]

/-- A sum of nonpositive rationals is nonpositive. -/
lemma list_sum_nonpos {l : List ℚ} (h : ∀ a ∈ l, a ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.sum_cons]
      have ha : a ≤ 0 := h a (by simp)
      have ht : ∀ b ∈ t, b ≤ 0 := fun b hb => h b (by simp [hb])
      exact add_nonpos ha (ih ht)

lemma yCoeff_nonpos {y : List (ℕ × ℚ)} (hy : ∀ p ∈ y, p.2 ≤ 0) (ri : ℕ) :
    yCoeff y ri ≤ 0 := by
  unfold yCoeff
  apply list_sum_nonpos
  intro a ha
  rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
  split_ifs
  · exact hy p hp
  · exact le_refl 0

/-- Rearrangement identity for dual sums. -/
lemma sum_yCoeff_rowEval (N : ℕ) (rows : List (List (ℕ × ℚ)))
    (x : ℕ → ℚ) (y : List (ℕ × ℚ))
    (hrow : ∀ ri < rows.length, ∀ p ∈ rows.getD ri [], p.1 < N) :
    (∑ ri ∈ Finset.range rows.length,
        yCoeff y ri * rowEvalList x (rows.getD ri []))
      = ∑ k ∈ Finset.range N,
          dualAt rows y k * x k := by
  have h1 : ∀ ri ∈ Finset.range rows.length,
      yCoeff y ri * rowEvalList x (rows.getD ri [])
        = ∑ k ∈ Finset.range N,
            yCoeff y ri * (rowCoeff (rows.getD ri []) k * x k) := by
    intro ri hri
    rw [rowEvalList_eq_sum x (rows.getD ri []) (hrow ri (Finset.mem_range.mp hri))]
    rw [Finset.mul_sum]
  calc
    (∑ ri ∈ Finset.range rows.length,
        yCoeff y ri * rowEvalList x (rows.getD ri []))
        = ∑ ri ∈ Finset.range rows.length,
            ∑ k ∈ Finset.range N,
              yCoeff y ri * (rowCoeff (rows.getD ri []) k * x k) := by
            apply Finset.sum_congr rfl
            intro ri hri
            exact h1 ri hri
    _ = ∑ k ∈ Finset.range N,
            ∑ ri ∈ Finset.range rows.length,
              yCoeff y ri * (rowCoeff (rows.getD ri []) k * x k) := by
            rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.range N, dualAt rows y k * x k := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold dualAt
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro ri hri
            ring

/-- **Soundness of the exact rational dual checker.** -/
theorem checkDual_sound
    {N : ℕ} {rows : List (List (ℕ × ℚ))} {ubs c : List ℚ}
    {free : List ℕ} {const target : ℚ} {y : List (ℕ × ℚ)}
    (hcheck : checkDual N rows ubs c free const y target = true)
    (x : ℕ → ℚ)
    (hx_nonneg : ∀ k < N, k ∉ free → 0 ≤ x k)
    (hrow_le : ∀ ri < rows.length, rowEvalList x (rows.getD ri []) ≤ ubs.getD ri 0) :
    target < const + objEval N c x := by
  unfold checkDual at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hrowidx, hyidxnonpos⟩, hfeas⟩, hbound⟩
  have hy_nonpos : ∀ p ∈ y, p.2 ≤ 0 := fun p hp => (hyidxnonpos p hp).2
  have hy_idx : ∀ p ∈ y, p.1 < rows.length := fun p hp => (hyidxnonpos p hp).1
  have hrow_lt : ∀ ri < rows.length, ∀ p ∈ rows.getD ri [], p.1 < N := by
    intro ri hri p hp
    have hget : rows.getD ri [] = rows[ri] := List.getD_eq_getElem rows [] hri
    rw [hget] at hp
    exact hrowidx rows[ri] (List.getElem_mem hri) p hp
  have hfeas_eq : ∀ k < N, k ∈ free → dualAt rows y k = c.getD k 0 := by
    intro k hk hmem
    have h := hfeas k (List.mem_range.mpr hk)
    simpa [hmem] using h
  have hfeas_le : ∀ k < N, k ∉ free → dualAt rows y k ≤ c.getD k 0 := by
    intro k hk hmem
    have h := hfeas k (List.mem_range.mpr hk)
    simpa [hmem] using h
  -- Rowwise dual inequality
  have hsum_ub : (∑ ri ∈ Finset.range rows.length,
        yCoeff y ri * ubs.getD ri 0)
      ≤ ∑ ri ∈ Finset.range rows.length,
          yCoeff y ri * rowEvalList x (rows.getD ri []) := by
    apply Finset.sum_le_sum
    intro ri hri
    have hri_lt : ri < rows.length := Finset.mem_range.mp hri
    have hyc := yCoeff_nonpos hy_nonpos ri
    have hle := hrow_le ri hri_lt
    exact mul_le_mul_of_nonpos_left hle hyc
  -- Rearrangement and objective bound
  have hrearr := sum_yCoeff_rowEval N rows x y hrow_lt
  have hdual_le_obj : (∑ k ∈ Finset.range N, dualAt rows y k * x k)
      ≤ objEval N c x := by
    unfold objEval
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    by_cases hfree : k ∈ free
    · rw [hfeas_eq k hklt hfree]
    · exact mul_le_mul_of_nonneg_right (hfeas_le k hklt hfree)
        (hx_nonneg k hklt hfree)
  have hchain : (∑ ri ∈ Finset.range rows.length,
        yCoeff y ri * ubs.getD ri 0)
      ≤ objEval N c x := by
    have hsum' := hsum_ub
    rw [hrearr] at hsum'
    exact le_trans hsum' hdual_le_obj
  have hchain' : const + (∑ ri ∈ Finset.range rows.length,
        yCoeff y ri * ubs.getD ri 0)
      ≤ const + objEval N c x := by linarith
  exact lt_of_lt_of_le hbound hchain'

/-- Integrality rounding: an integer strictly larger than `-1` is nonnegative. -/
lemma int_nonneg_of_gt_neg_one {z : ℤ} (h : (-1 : ℚ) < (z : ℚ)) : 0 ≤ z := by
  have hz : (-1 : ℤ) < z := by exact_mod_cast h
  omega

/-- Dual checker plus integrality yields `0 ≤ G` when the model objective equals `G`. -/
theorem checkDual_int_sound
    {N : ℕ} {rows : List (List (ℕ × ℚ))} {ubs c : List ℚ}
    {free : List ℕ} {const : ℚ} {y : List (ℕ × ℚ)} {G : ℤ}
    (hcheck : checkDual N rows ubs c free const y (-1) = true)
    (x : ℕ → ℚ)
    (hx_nonneg : ∀ k < N, k ∉ free → 0 ≤ x k)
    (hrow_le : ∀ ri < rows.length, rowEvalList x (rows.getD ri []) ≤ ubs.getD ri 0)
    (hobj : (G : ℚ) = const + objEval N c x) :
    0 ≤ G := by
  have h := checkDual_sound hcheck x hx_nonneg hrow_le
  rw [← hobj] at h
  exact int_nonneg_of_gt_neg_one h

end DualCertificate
