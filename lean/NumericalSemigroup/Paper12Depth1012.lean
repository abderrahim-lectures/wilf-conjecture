import NumericalSemigroup.Paper11Core
import NumericalSemigroup.Paper11TopLayer
import NumericalSemigroup.Paper11LP
import NumericalSemigroup.Paper11Arithmetic
import NumericalSemigroup.Paper8Recalled

/-!
# Paper 12: top-layer theorem at depths 10, 11 and 12

This module delivers `lem:deletion`, `lem:transferbounds` and
`thm:toplayer` of `papers/wilf-depth10-threshold.tex`.  The deletion and
transfer statements are the exact Paper-12 forms of
`Paper11.lem_deletionrecall` and `Paper11.lem_transferrecall` (both proved
directly from `TopLayerGeneral`).  The simplex reduction is
`Paper11.topLayer_margin_general`, and the new arithmetic content is the
scalar inequality `B_q(k+s) ≤ min(LB_2(k,s), LB_{q-2}(k,s))` for
`q ∈ {10,11,12}`.

All results are checked with the system Lean kernel.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.TopLayerGeneral

set_option maxHeartbeats 1000000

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


namespace NumericalSemigroup
namespace Paper12Depth1012

noncomputable section

abbrev Phi (q n : ℕ) : ℤ := FinalConditional.Phi q n

/-! ## Deletion and transfer bounds (`lem:deletion`, `lem:transferbounds`) -/

/-- **Lemma `lem:deletion`**: deleting the top primitive layer
`U = <P_1 ∪ ... ∪ P_{q-2}> ∪ [c,∞)` preserves `m,c,q,rho`, sets the last
profile entry to zero, and satisfies the exact length and `W_0` identities
`L(S) = L(U) ⊔ P_{q-1}`, `ell = ell_U + s`,
`W_0(S)-W_0(U) = s(ell_U+n)-q*delta`. -/
theorem lem_deletion (S : NS) (hq : 4 ≤ S.q) :
    let U := topNS S hq
    let s := S.p (S.q - 1)
    let n := S.Pleft.card
    let ellU := U.L.card
    let delta : ℤ := (S.dq : ℤ) - (U.dq : ℤ)
    U.mult = S.mult ∧ U.conductor = S.conductor ∧ U.q = S.q ∧ U.rho = S.rho ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → U.p j = S.p j) ∧
    U.p (S.q - 1) = 0 ∧
    S.L = U.L ∪ topPrims S ∧ Disjoint U.L (topPrims S) ∧
    S.L.card = U.L.card + s ∧
    S.W0 - U.W0 = (s : ℤ) * ((ellU : ℤ) + (n : ℤ)) - (S.q : ℤ) * delta := by
  intro U s n ellU delta
  -- Use the project's reusable deletion package and rewrite `ell_U+n`.
  have h := Paper11.lem_deletionrecall S hq
  dsimp only at h
  rcases h with ⟨hm, hc, hqU, hrho, hp, hplast, _hnS, _hnU,
    hUL, hLdisj, hLcard, hW⟩
  exact ⟨hm, hc, hqU, hrho, hp, hplast, hUL, hLdisj, hLcard, hW⟩

/-- **Lemma `lem:transferbounds`**: the two bounds on the top-layer
decomposable-count defect `delta` and on `ell_U`. -/
theorem lem_transferbounds (S : NS) (hq : 4 ≤ S.q) :
    let U := topNS S hq
    let s := S.p (S.q - 1)
    let delta : ℤ := (S.dq : ℤ) - (U.dq : ℤ)
    (0 : ℤ) ≤ delta ∧
    delta ≤ (s : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) ∧
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j ≤ U.L.card := by
  intro U s delta
  have h := Paper11.lem_transferrecall S hq
  dsimp only at h
  rcases h with ⟨h0, hle, hchain⟩
  refine ⟨h0, hle, ?_⟩
  -- The transfer statement uses `U.L.card` and the same profile chain.
  exact hchain

/-! ## Exact `B_q` values at depths 10, 11, 12 -/

/-- The depth-ten table `B_10(n)` for `1 ≤ n ≤ 12` (from `rem:values`). -/
def Bq10Table (n : ℕ) : ℤ :=
  match n with
  | 1 => 0
  | 2 => -12
  | 3 => -81
  | 4 => -312
  | 5 => -940
  | 6 => -2502
  | 7 => -5908
  | 8 => -12742
  | 9 => -25578
  | 10 => -48520
  | 11 => -92257
  | 12 => -167816
  | _ => 0

/-- Helper: evaluate `B_q(n)` from one minimizer and all lower bounds. -/
lemma Bq_eq_of_min' (q n k : ℕ) (v : ℤ)
    (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q)
    (hterm : Paper6Corrected.bTerm q n k = v)
    (hmin : ∀ j ∈ Finset.Icc 1 q, v ≤ Paper6Corrected.bTerm q n j) :
    Paper6Corrected.Bq q n = v :=
  Paper11.LP.Bq_eq_of_min (q := q) (n := n) (k := k) v hq hk1 hkq hterm hmin

/-- The rounded table `B_10(n) = Bq10Table n` on `1 ≤ n ≤ 12`. -/
theorem Bq10_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    Paper6Corrected.Bq 10 n = Bq10Table n := by
  have hrange : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- n = 1
    change Paper6Corrected.Bq 10 1 = Bq10Table 1
    rw [Paper6Corrected.Bq_one 10 (by norm_num)]
    rfl
  · -- n = 2, minimizer k = 6
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 2 6 (-12) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 3, minimizer k = 7
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 3 7 (-81) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 4, minimizer k = 7
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 4 7 (-312) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 5, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 5 8 (-940) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 6, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 6 8 (-2502) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 7, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 7 8 (-5908) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 8, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 8 8 (-12742) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 9, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 9 8 (-25578) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 10, minimizer k = 9
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 10 9 (-48520) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 11, minimizer k = 9
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 11 9 (-92257) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 12, minimizer k = 9
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 12 9 (-167816) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-- The remaining depth-eleven value `B_11(12) = -352572` (from
`rem:q1112values`); the existing table covers `n ≤ 11`. -/
theorem Bq11_12 : Paper6Corrected.Bq 11 12 = -352572 := by
  apply Bq_eq_of_min' 11 12 10 (-352572) (by norm_num) (by norm_num) (by norm_num)
  · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
  · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-- The remaining depth-twelve value `B_12(12) = -705288`. -/
theorem Bq12_12 : Paper6Corrected.Bq 12 12 = -705288 := by
  apply Bq_eq_of_min' 12 12 11 (-705288) (by norm_num) (by norm_num) (by norm_num)
  · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
  · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-! ## Closed-form recurrence of `Phi_q` in `n` -/

/-- The `n`-succ recurrence of `Phi_q(n) = n^2 - C(n+q-2,q-1)`:
`Phi_q(n+1) - Phi_q(n) = 2n+1 - C(n+q-2,q-2)` for `q ≥ 4`. -/
lemma Phi_succ_n (q n : ℕ) (hq : 4 ≤ q) :
    Phi q (n + 1) = Phi q n + 2 * (n : ℤ) + 1 -
      (Nat.choose (n + q - 2) (q - 2) : ℤ) := by
  -- Unfold the local abbreviation and rewrite both values with the closed form.
  change FinalConditional.Phi q (n + 1) = FinalConditional.Phi q n +
    2 * (n : ℤ) + 1 - (Nat.choose (n + q - 2) (q - 2) : ℤ)
  rw [GeneralProfileBands.Phi_closed_form q (n + 1) hq,
    GeneralProfileBands.Phi_closed_form q n hq]
  -- Pascal's identity at the top binomial coefficient.
  have hpascal : Nat.choose (n + q - 1) (q - 1) =
      Nat.choose (n + q - 2) (q - 2) + Nat.choose (n + q - 2) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 2) (q - 2)
    have harg : n + q - 2 + 1 = n + q - 1 := by omega
    have hk : q - 2 + 1 = q - 1 := by omega
    simpa [Nat.succ_eq_add_one, harg, hk] using h
  have hpZ : (Nat.choose (n + 1 + q - 2) (q - 1) : ℤ) =
      (Nat.choose (n + q - 2) (q - 2) : ℤ) +
        (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
    have harg : n + 1 + q - 2 = n + q - 1 := by omega
    rw [harg]
    exact_mod_cast hpascal
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [hpZ, hcast]
  ring

/-- For `q ≥ 4` and `n ≥ q`, `B_q(n) = Phi_q(n)` by `lem:criterion`. -/
lemma Bq_eq_Phi_of_ge (q n : ℕ) (hq : 4 ≤ q) (hn : q ≤ n) :
    Paper6Corrected.Bq q n = Phi q n := by
  apply (Paper11.lem_criterion q n hq (by omega)).2
  exact Or.inr (Or.inr (Or.inr (Or.inr hn)))


/-! ## Binomial lower bounds for the top-layer scalar inequalities -/

/-- Elementary induction bound: `C(k+8,8) ≥ 3k-2` for every `k ≥ 1`. -/
lemma choose_k8_8_ge_linear (k : ℕ) (hk : 1 ≤ k) :
    (3 * (k : ℤ) - 2) ≤ (Nat.choose (k + 8) 8 : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      -- `C(9,8)=9 ≥ 1`.
      norm_num [Nat.choose]
  | succ k hk ih =>
      -- Pascal gives `C(k+9,8)=C(k+8,8)+C(k+8,7)`.
      have hpascal : Nat.choose (k + 1 + 8) 8 =
          Nat.choose (k + 8) 8 + Nat.choose (k + 8) 7 := by
        have h := Nat.choose_succ_succ (k + 8) 7
        have h' : Nat.choose (k + 1 + 8) 8 =
            Nat.choose (k + 8) 7 + Nat.choose (k + 8) 8 := by
          simpa [Nat.succ_eq_add_one, show k + 8 + 1 = k + 1 + 8 by omega] using h
        rw [h', add_comm]
      -- The increment `C(k+8,7)` is at least `3`.
      have h7 : (3 : ℤ) ≤ (Nat.choose (k + 8) 7 : ℤ) := by
        have hle : Nat.choose 9 7 ≤ Nat.choose (k + 8) 7 :=
          Nat.choose_le_choose 7 (by omega : 9 ≤ k + 8)
        have h9 : (3 : ℕ) ≤ Nat.choose 9 7 := by norm_num [Nat.choose]
        exact_mod_cast le_trans h9 hle
      rw [hpascal]
      push_cast at ih ⊢
      linarith

/-- Linear bound on `C(k+8,7)` for `k ≥ 10`. -/
lemma choose_k8_7_ge_linear (k : ℕ) (hk : 10 ≤ k) :
    (18 * (k : ℤ)) ≤ (Nat.choose (k + 8) 7 : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      -- `C(18,7)=31824 ≥ 180`.
      norm_num [Nat.choose]
  | succ k hk ih =>
      have hpascal : Nat.choose (k + 1 + 8) 7 =
          Nat.choose (k + 8) 7 + Nat.choose (k + 8) 6 := by
        have h := Nat.choose_succ_succ (k + 8) 6
        have h' : Nat.choose (k + 1 + 8) 7 =
            Nat.choose (k + 8) 6 + Nat.choose (k + 8) 7 := by
          simpa [Nat.succ_eq_add_one, show k + 8 + 1 = k + 1 + 8 by omega] using h
        rw [h', add_comm]
      have h6 : (18 : ℤ) ≤ (Nat.choose (k + 8) 6 : ℤ) := by
        have hle : Nat.choose 18 6 ≤ Nat.choose (k + 8) 6 :=
          Nat.choose_le_choose 6 (by omega : 18 ≤ k + 8)
        have h18 : (18 : ℕ) ≤ Nat.choose 18 6 := by norm_num [Nat.choose]
        exact_mod_cast le_trans h18 hle
      rw [hpascal]
      push_cast at ih ⊢
      linarith

/-- The quadratic binomial bounds at `k ≥ 10`:
`C(k+8,8) ≥ k^2 + 2k - 2` and `C(k+8,8) ≥ 9k^2 - 10k + 2`. -/
lemma choose_k8_8_ge_quadratic (k : ℕ) (hk : 10 ≤ k) :
    (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2 ≤ (Nat.choose (k + 8) 8 : ℤ) ∧
    9 * (k : ℤ) ^ 2 - 10 * (k : ℤ) + 2 ≤ (Nat.choose (k + 8) 8 : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      -- `C(18,8)=43758 ≥ 118` and `≥ 802`.
      constructor <;> norm_num [Nat.choose]
  | succ k hk ih =>
      have hpascal : Nat.choose (k + 1 + 8) 8 =
          Nat.choose (k + 8) 8 + Nat.choose (k + 8) 7 := by
        have h := Nat.choose_succ_succ (k + 8) 7
        have h' : Nat.choose (k + 1 + 8) 8 =
            Nat.choose (k + 8) 7 + Nat.choose (k + 8) 8 := by
          simpa [Nat.succ_eq_add_one, show k + 8 + 1 = k + 1 + 8 by omega] using h
        rw [h', add_comm]
      have hlin := choose_k8_7_ge_linear k hk
      rw [hpascal]
      push_cast at ih ⊢
      constructor <;> nlinarith [ih.1, ih.2, hlin]

/-- Monotonicity comparison: for `q ≥ 10` and `k ≤ n`,
`C(k+8,8) ≤ C(n+q-2,q-2)`. -/
lemma choose_ge_k8_8 (n q k : ℕ) (hq : 10 ≤ q) (hnk : k ≤ n) :
    Nat.choose (k + 8) 8 ≤ Nat.choose (n + q - 2) (q - 2) := by
  have h1 : Nat.choose (k + 8) 8 = Nat.choose (k + 8) k := by
    have h := Nat.choose_symm (n := k + 8) (k := k) (by omega : k ≤ k + 8)
    have hsub : k + 8 - k = 8 := by omega
    rw [hsub] at h
    exact h
  rw [h1]
  calc
    Nat.choose (k + 8) k ≤ Nat.choose (k + q - 2) k :=
      Nat.choose_le_choose k (by omega : k + 8 ≤ k + q - 2)
    _ = Nat.choose (k + q - 2) (q - 2) := by
      have h := Nat.choose_symm (n := k + q - 2) (k := q - 2) (by omega : q - 2 ≤ k + q - 2)
      have hsub : k + q - 2 - (q - 2) = k := by omega
      rw [hsub] at h
      exact h
    _ ≤ Nat.choose (n + q - 2) (q - 2) :=
      Nat.choose_le_choose (q - 2) (by omega : k + q - 2 ≤ n + q - 2)

/-! ## Difference formulas for the two vertex functions -/

/-- The first vertex deficit `G_2(q,k,s) = LB_2(k,s) - B_q(k+s)`. -/
def G2 (q k s : ℕ) : ℤ := Paper11.topLayerLB2 q k s - Paper6Corrected.Bq q (k + s)

/-- The last-level vertex deficit `G_last(q,k,s) = LB_{q-2}(k,s) - B_q(k+s)`. -/
def GLast (q k s : ℕ) : ℤ := Paper11.topLayerLBlast q k s - Paper6Corrected.Bq q (k + s)

/-- Exact increment of `G_2` in `s` once `k+s ≥ q`. -/
lemma G2_succ (q k s : ℕ) (hq : 4 ≤ q) (hn : q ≤ k + s) :
    G2 q k (s + 1) - G2 q k s =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + 2 - 3 * (k : ℤ) := by
  unfold G2 Paper11.topLayerLB2
  have harg : k + (s + 1) = k + s + 1 := by omega
  rw [harg, Bq_eq_Phi_of_ge q (k + s) hq hn,
    Bq_eq_Phi_of_ge q (k + s + 1) hq (by omega),
    Phi_succ_n q (k + s) hq]
  push_cast
  ring

/-- Exact increment of `G_last` in `s` once `k+s ≥ q`. -/
lemma GLast_succ (q k s : ℕ) (hq : 4 ≤ q) (hn : q ≤ k + s) :
    GLast q k (s + 1) - GLast q k s =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + (k : ℤ) - 2 := by
  unfold GLast Paper11.topLayerLBlast
  have harg : k + (s + 1) = k + s + 1 := by omega
  rw [harg, Bq_eq_Phi_of_ge q (k + s) hq hn,
    Bq_eq_Phi_of_ge q (k + s + 1) hq (by omega),
    Phi_succ_n q (k + s) hq]
  push_cast
  ring

/-- Nonnegativity of the `s`-increment of `G_2` for `q ≥ 10`, `k ≥ 1`,
`k+s ≥ q`. -/
lemma G2_succ_nonneg (q k s : ℕ) (hq : 10 ≤ q) (hk : 1 ≤ k) (hn : q ≤ k + s) :
    0 ≤ G2 q k (s + 1) - G2 q k s := by
  rw [G2_succ q k s (by omega) hn]
  have hC : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 (k + s) q k hq (by omega)
  have hlin := choose_k8_8_ge_linear k hk
  nlinarith

/-- Nonnegativity of the `s`-increment of `G_last` for `q ≥ 10`, `k ≥ 1`,
`k+s ≥ q`. -/
lemma GLast_succ_nonneg (q k s : ℕ) (hq : 10 ≤ q) (hk : 1 ≤ k) (hn : q ≤ k + s) :
    0 ≤ GLast q k (s + 1) - GLast q k s := by
  rw [GLast_succ q k s (by omega) hn]
  have hC : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 (k + s) q k hq (by omega)
  have hlin := choose_k8_8_ge_linear k hk
  nlinarith

/-- Combined `B_q(n)` table for `q ∈ {10,11,12}` and `n ≤ 12`. -/
def BqTable3 (q n : ℕ) : ℤ :=
  match q with
  | 10 => Bq10Table n
  | 11 => if n = 12 then -352572 else Paper11.LP.Bq11Table n
  | 12 => if n = 12 then -705288 else Paper11.LP.Bq12Table n
  | _ => 0

/-- `B_q(n) = BqTable3 q n` for `q ∈ {10,11,12}` and `1 ≤ n ≤ 12`. -/
lemma Bq_eq_table3 (q n : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    Paper6Corrected.Bq q n = BqTable3 q n := by
  rcases hq with rfl | rfl | rfl
  · -- q = 10
    simp only [BqTable3]
    exact Bq10_eq_table hn1 hn12
  · -- q = 11
    by_cases hn : n = 12
    · subst n
      simp only [BqTable3, if_pos rfl]
      exact Bq11_12
    · have hn11 : n ≤ 11 := by omega
      simp only [BqTable3, if_neg hn]
      exact Paper11.LP.Bq11_eq_table hn1 hn11
  · -- q = 12
    by_cases hn : n = 12
    · subst n
      simp only [BqTable3, if_pos rfl]
      exact Bq12_12
    · have hn11 : n ≤ 11 := by omega
      simp only [BqTable3, if_neg hn]
      exact Paper11.LP.Bq12_eq_table hn1 hn11

/-- The finite base case of `thm:toplayer`: for `q ∈ {10,11,12}`,
`k,s ≥ 1` and `k+s ≤ q`, the corrected bound is at most both vertex
values. -/
lemma finite_topLayer_le (q k s : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hsum : k + s ≤ q) :
    Paper6Corrected.Bq q (k + s) ≤
      min (Paper11.topLayerLB2 q k s) (Paper11.topLayerLBlast q k s) := by
  have hn1 : 1 ≤ k + s := by omega
  have hn12 : k + s ≤ 12 := by omega
  rw [Bq_eq_table3 q (k + s) hq hn1 hn12]
  unfold Paper11.topLayerLB2 Paper11.topLayerLBlast
  have hk12' : k ≤ 12 := by omega
  rw [Bq_eq_table3 q k hq hk hk12']
  have hs_bound : s ≤ q - 1 := by omega
  rcases hq with rfl | rfl | rfl
  · -- q = 10
    have hk10 : k ≤ 10 := by omega
    interval_cases k <;> interval_cases s <;> (try omega) <;>
      norm_num [min_def, Paper11.topLayerLB2, Paper11.topLayerLBlast,
        BqTable3, Bq10Table]
  · -- q = 11
    have hk11 : k ≤ 11 := by omega
    interval_cases k <;> interval_cases s <;> (try omega) <;>
      norm_num [min_def, Paper11.topLayerLB2, Paper11.topLayerLBlast,
        BqTable3, Paper11.LP.Bq11Table]
  · -- q = 12
    have hk12 : k ≤ 12 := by omega
    interval_cases k <;> interval_cases s <;> (try omega) <;>
      norm_num [min_def, Paper11.topLayerLB2, Paper11.topLayerLBlast,
        BqTable3, Paper11.LP.Bq12Table]

/-- Base case `s = 1` of `G_2` when `k ≥ q` and `q ∈ {10,11,12}`. -/
lemma G2_one_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hkq : q ≤ k) : 0 ≤ G2 q k 1 := by
  have hq4 : 4 ≤ q := by omega
  have hq10 : 10 ≤ q := by omega
  have hk10 : 10 ≤ k := by omega
  unfold G2 Paper11.topLayerLB2
  have harg : k + 1 = k + 1 := rfl
  rw [Bq_eq_Phi_of_ge q k hq4 (by omega),
    Bq_eq_Phi_of_ge q (k + 1) hq4 (by omega)]
  rw [Phi_succ_n q k hq4]
  have hC1 := (choose_k8_8_ge_quadratic k hk10).1
  have hC2 : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 k q k hq10 le_rfl
  have hC := le_trans hC1 hC2
  push_cast
  ring_nf
  linarith

/-- Base case `s = 1` of `G_last` when `k ≥ q` and `q ∈ {10,11,12}`. -/
lemma GLast_one_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hkq : q ≤ k) : 0 ≤ GLast q k 1 := by
  have hq4 : 4 ≤ q := by omega
  have hq10 : 10 ≤ q := by omega
  have hq12 : q ≤ 12 := by rcases hq with rfl | rfl | rfl <;> omega
  have hk10 : 10 ≤ k := by omega
  unfold GLast Paper11.topLayerLBlast
  rw [Bq_eq_Phi_of_ge q k hq4 (by omega),
    Bq_eq_Phi_of_ge q (k + 1) hq4 (by omega)]
  rw [Phi_succ_n q k hq4]
  have hCquad := (choose_k8_8_ge_quadratic k hk10).2
  have hCmono : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 k q k hq10 le_rfl
  have hC := le_trans hCquad hCmono
  -- Bound the `q`-dependent factor by its maximum `q=12`.
  have hqZ : (q : ℤ) ≤ 12 := by exact_mod_cast hq12
  have hkZ : (10 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk10
  have hfac : (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) ≤
      9 * (k : ℤ) ^ 2 - 9 * (k : ℤ) := by
    have hk0 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
    have hq3 : (q : ℤ) - 3 ≤ 9 := by linarith
    have hmul : (k : ℤ) * ((q : ℤ) - 3) ≤ (k : ℤ) * 9 :=
      mul_le_mul_of_nonneg_left hq3 (by linarith)
    have hmul2 : ((k : ℤ) * ((q : ℤ) - 3)) * ((k : ℤ) - 1) ≤
        ((k : ℤ) * 9) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hmul hk0
    nlinarith
  push_cast
  ring_nf
  nlinarith

/-- Base case at `s = q - k` (so `k+s = q`) for `G_2`, from the finite
check. -/
lemma G2_at_q_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hkq : k < q) : 0 ≤ G2 q k (q - k) := by
  have hs : 1 ≤ q - k := by omega
  have hsum : k + (q - k) = q := by omega
  have hfin := finite_topLayer_le q k (q - k) hq hk hs (by omega)
  have hle : Paper6Corrected.Bq q (k + (q - k)) ≤ Paper11.topLayerLB2 q k (q - k) :=
    le_trans hfin (min_le_left _ _)
  unfold G2
  linarith

/-- Base case at `s = q - k` for `G_last`, from the finite check. -/
lemma GLast_at_q_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hkq : k < q) : 0 ≤ GLast q k (q - k) := by
  have hs : 1 ≤ q - k := by omega
  have hfin := finite_topLayer_le q k (q - k) hq hk hs (by omega)
  have hle : Paper6Corrected.Bq q (k + (q - k)) ≤ Paper11.topLayerLBlast q k (q - k) :=
    le_trans hfin (min_le_right _ _)
  unfold GLast
  linarith

/-- The scalar inequality proved by the finite check plus monotonicity:
for `q ∈ {10,11,12}` and `k,s ≥ 1`,
`B_q(k+s) ≤ min(LB_2(k,s), LB_{q-2}(k,s))`. -/
theorem topLayer_LB_ge_Bq (q k s : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Paper6Corrected.Bq q (k + s) ≤
      min (Paper11.topLayerLB2 q k s) (Paper11.topLayerLBlast q k s) := by
  have hq4 : 4 ≤ q := by omega
  have hq10 : 10 ≤ q := by omega
  by_cases hle : k + s ≤ q
  · exact finite_topLayer_le q k s hq hk hs hle
  · have hge : q ≤ k + s := by omega
    -- Prove `0 ≤ G2 q k s`; this is `LB_2(k,s) - B_q(k+s) ≥ 0`.
    have hG2 : 0 ≤ G2 q k s := by
      by_cases hkq : k < q
      · -- Start at `s0 = q - k`, where the finite base check applies.
        have hbase := G2_at_q_nonneg q k hq hk hkq
        have hs0 : q - k ≤ s := by omega
        have hmono : ∀ t, q - k ≤ t → 0 ≤ G2 q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := G2_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs0
      · -- Start at `s = 1`, using the quadratic binomial bound.
        have hkq' : q ≤ k := by omega
        have hbase := G2_one_nonneg q k hq hkq'
        have hmono : ∀ t, 1 ≤ t → 0 ≤ G2 q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := G2_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs
    -- Prove `0 ≤ GLast q k s`; this is `LB_{q-2}(k,s) - B_q(k+s) ≥ 0`.
    have hGl : 0 ≤ GLast q k s := by
      by_cases hkq : k < q
      · have hbase := GLast_at_q_nonneg q k hq hk hkq
        have hs0 : q - k ≤ s := by omega
        have hmono : ∀ t, q - k ≤ t → 0 ≤ GLast q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := GLast_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs0
      · have hkq' : q ≤ k := by omega
        have hbase := GLast_one_nonneg q k hq hkq'
        have hmono : ∀ t, 1 ≤ t → 0 ≤ GLast q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := GLast_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs
    have h1 : Paper6Corrected.Bq q (k + s) ≤ Paper11.topLayerLB2 q k s := by
      unfold G2 at hG2; linarith
    have h2 : Paper6Corrected.Bq q (k + s) ≤ Paper11.topLayerLBlast q k s := by
      unfold GLast at hGl; linarith
    exact le_min h1 h2

/-! ## Semigroup top-layer theorem and the general multiset window -/

/-- **Theorem `thm:toplayer`**.  At depths ten, eleven and twelve, a positive
last profile entry implies the corrected general-profile bound. -/
theorem thm_toplayer (S : NS) (hq : S.q = 10 ∨ S.q = 11 ∨ S.q = 12)
    (hs : 0 < S.p (S.q - 1)) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  have hq4 : 4 ≤ S.q := by omega
  let s : ℕ := S.p (S.q - 1)
  let k : ℕ := S.Pleft.card - s
  have hsplit := TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims S hq4
  have hkpos : 0 < (TopLayerGeneral.lowPrims S).card :=
    Finset.card_pos.mpr ⟨S.mult, TopLayerGeneral.mult_mem_lowPrims hq4⟩
  have hk : 1 ≤ k := by dsimp [k, s]; omega
  have hs1 : 1 ≤ s := by dsimp [s]; exact hs
  have hsum : k + s = S.Pleft.card := by dsimp [k]; omega
  have hscalar := topLayer_LB_ge_Bq S.q k s hq hk hs1
  rw [hsum] at hscalar
  have hmargin := Paper11.lem_toplayermargin S hq hs
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  dsimp [k, s] at hscalar
  linarith

/-- **Lemma `lem:window`** in the paper's level-multiset form, valid at every
depth `q ≥ 4`.  The premise is the exact content of `x_{τ,j} > 0`: an actual
level-`j` Apéry element with a representing multiset of `r ≥ 2` left
primitives other than the multiplicity. -/
theorem lem_window {S : NS} {j x r : ℕ} {τ : Multiset ℕ}
    (_hq : 4 ≤ S.q) (hjq : j ≤ S.q) (hr : 2 ≤ r)
    (hx : x ∈ S.Xlevel j)
    (hrep : ∃ m : Multiset ℕ, m.card = r ∧ m.sum = x ∧
      τ = m.map (fun p => Paper28Section2.levelOf S p) ∧
      ∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult) :
    max (max (r : ℤ)
      (Paper11.typeLevelSum τ + min 0 (Paper11.typeC1 τ r))) 2 ≤ (j : ℤ) ∧
    (j : ℤ) ≤ min (S.q : ℤ)
      (Paper11.typeLevelSum τ + (r : ℤ) - 1) := by
  classical
  obtain ⟨m, hcard, hmsum, rfl, hm⟩ := hrep
  subst r
  have hw := Paper11.window_multiset_refined hjq hx hm hr hmsum
  simpa [Paper11.typeLevelSum, Paper11.typeC1, Paper11.levelSum,
    Paper11.levelOneCount_eq_count_map, Multiset.map_map,
    Function.comp_def] using hw

/-! ## Exact finite dual-certificate interfaces

A `DualBridge` contains only semantic feasibility data.  Its `Certificate`
predicate is the separate finite computation: every valid rational LP model
passes `DualCertificate.checkDual` at target `-1`.  No semigroup inequality is
included in that finite predicate. -/

/-- One sparse rational LP model and one proposed dual vector. -/
structure DualLPModel where
  N : ℕ
  rows : List (List (ℕ × ℚ))
  ubs : List ℚ
  c : List ℚ
  free : List ℕ
  const : ℚ
  y : List (ℕ × ℚ)

/-- The exact finite check of a proposed dual vector. -/
def DualLPModel.check (m : DualLPModel) : Bool :=
  DualCertificate.checkDual m.N m.rows m.ubs m.c m.free m.const m.y (-1)

/-- Semantic part of an LP certificate package.  For each semigroup in the
scope, it selects a finite model and constructs a feasible rational point
whose objective is exactly `W₀ - B_q(n)`. -/
structure DualBridge (Scope : NS → Prop) where
  ι : Type
  [fintype : Fintype ι]
  model : ι → DualLPModel
  Valid : ι → Prop
  semantic : ∀ S : NS, Scope S → ∃ i, Valid i ∧ ∃ x : ℕ → ℚ,
    (∀ k < (model i).N, k ∉ (model i).free → 0 ≤ x k) ∧
    (∀ ri < (model i).rows.length,
      DualCertificate.rowEvalList x ((model i).rows.getD ri []) ≤
        (model i).ubs.getD ri 0) ∧
    (((S.W0 - Paper6Corrected.Bq S.q S.Pleft.card : ℤ) : ℚ) =
      (model i).const + DualCertificate.objEval (model i).N (model i).c x)

/-- The explicit finite `Prop` checked by an exact external script. -/
def DualBridge.Certificate {Scope : NS → Prop} (B : DualBridge Scope) : Prop :=
  ∀ i, B.Valid i → (B.model i).check = true

/-- Weak duality and integrality turn an accepted finite certificate package
into the corrected integer bound. -/
theorem DualBridge.bound {Scope : NS → Prop} (B : DualBridge Scope)
    (hcert : B.Certificate) {S : NS} (hS : Scope S) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  obtain ⟨i, hi, x, hx, hrows, hobj⟩ := B.semantic S hS
  have hc := hcert i hi
  unfold DualLPModel.check at hc
  have hd := DualCertificate.checkDual_sound hc x hx hrows
  have hgt : (-1 : ℚ) <
      ((S.W0 - Paper6Corrected.Bq S.q S.Pleft.card : ℤ) : ℚ) := by
    rw [hobj]
    exact hd
  have hz : 0 ≤ S.W0 - Paper6Corrected.Bq S.q S.Pleft.card :=
    DualCertificate.int_nonneg_of_gt_neg_one hgt
  linarith

/-- Scope of the q=10 base certificates: `p₉=0`, `3≤n≤10`, and a
non-concentrated profile. -/
def Q10BaseScope (S : NS) : Prop :=
  S.q = 10 ∧ S.p 9 = 0 ∧ 3 ≤ S.Pleft.card ∧ S.Pleft.card ≤ 10 ∧
    ¬ Paper6Corrected.IsConcentrated S

abbrev Q10BaseBridge := DualBridge Q10BaseScope

/-- Exact finite certificate predicate for the 1,360,408 q=10 base
profile-cell records. -/
def Q10BaseCertificates (B : Q10BaseBridge) : Prop := B.Certificate

/-- Conditional form of **`lem:basecert`**. -/
theorem lem_basecert (B : Q10BaseBridge) (hcert : Q10BaseCertificates B)
    (S : NS) (hq : S.q = 10) (hp : S.p 9 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn10 : S.Pleft.card ≤ 10)
    (hnc : ¬ Paper6Corrected.IsConcentrated S) :
    Paper6Corrected.Bq 10 S.Pleft.card ≤ S.W0 := by
  have h := B.bound hcert (S := S) ⟨hq, hp, hn3, hn10, hnc⟩
  simpa [hq] using h

/-- Scope of the cell-free q=10 boundary certificates at `n=10`, `p₉>0`. -/
def Q10CellFreeScope (S : NS) : Prop :=
  S.q = 10 ∧ S.Pleft.card = 10 ∧ 0 < S.p 9

abbrev Q10CellFreeBridge := DualBridge Q10CellFreeScope

/-- Exact finite predicate for the 12,870 cell-free q=10 boundary records. -/
def Q10CellFreeCertificates (B : Q10CellFreeBridge) : Prop := B.Certificate

/-- The exact `Phi` value in `lem:cellfree`. -/
theorem Phi10_10 : Phi 10 10 = -48520 := by
  change FinalConditional.Phi 10 10 = -48520
  rw [GeneralProfileBands.Phi_closed_form 10 10 (by norm_num)]
  norm_num [Nat.choose]

/-- The exact corrected-bound value in `lem:cellfree`. -/
theorem Bq10_10 : Paper6Corrected.Bq 10 10 = -48520 := by
  exact Bq10_eq_table (by norm_num) (by norm_num)

/-- Conditional form of **`lem:cellfree`**.  Together with `Phi10_10` and
`Bq10_10`, this is the full paper statement. -/
theorem lem_cellfree (B : Q10CellFreeBridge) (hcert : Q10CellFreeCertificates B)
    (S : NS) (hq : S.q = 10) (hn : S.Pleft.card = 10) (hp : 0 < S.p 9) :
    Paper6Corrected.Bq 10 S.Pleft.card ≤ S.W0 := by
  have hb : Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 :=
    DualBridge.bound B hcert (S := S) ⟨hq, hn, hp⟩
  simpa only [hq, hn] using hb

/-- Single-declaration form of the full `lem:cellfree` statement. -/
theorem lem_cellfree_with_values (B : Q10CellFreeBridge)
    (hcert : Q10CellFreeCertificates B) (S : NS)
    (hq : S.q = 10) (hn : S.Pleft.card = 10) (hp : 0 < S.p 9) :
    Paper6Corrected.Bq 10 S.Pleft.card ≤ S.W0 ∧
      Phi 10 10 = Paper6Corrected.Bq 10 10 ∧
      Paper6Corrected.Bq 10 10 = -48520 :=
  ⟨lem_cellfree B hcert S hq hn hp, Phi10_10.trans Bq10_10.symm, Bq10_10⟩

/-- Scope of the q=11/12 base certificates. -/
def Q1112BaseScope (S : NS) : Prop :=
  (S.q = 11 ∨ S.q = 12) ∧ S.p (S.q - 1) = 0 ∧
    3 ≤ S.Pleft.card ∧ S.Pleft.card ≤ 6 ∧
    ¬ Paper6Corrected.IsConcentrated S

abbrev Q1112BaseBridge := DualBridge Q1112BaseScope

/-- Exact finite predicate for the 378,224 base profile-cell records at depths
11 and 12. -/
def Q1112BaseCertificates (B : Q1112BaseBridge) : Prop := B.Certificate

/-- Conditional form of **`lem:baseq1112`**. -/
theorem lem_baseq1112 (B : Q1112BaseBridge) (hcert : Q1112BaseCertificates B)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hp : S.p (S.q - 1) = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn6 : S.Pleft.card ≤ 6)
    (hnc : ¬ Paper6Corrected.IsConcentrated S) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 :=
  B.bound hcert ⟨hq, hp, hn3, hn6, hnc⟩

/-- Scope of the residual cell-free/Farey-cell certificates at q=11/12. -/
def Q1112ResidualScope (S : NS) : Prop :=
  (S.q = 11 ∨ S.q = 12) ∧ S.p (S.q - 1) = 0 ∧
    7 ≤ S.Pleft.card ∧ S.Pleft.card ≤ S.q

abbrev Q1112ResidualBridge := DualBridge Q1112ResidualScope

/-- Exact finite predicate covering both the free records and the Farey-cell
records for the exceptional support-{1,2} profiles. -/
def Q1112ResidualCertificates (B : Q1112ResidualBridge) : Prop := B.Certificate

/-- Precise scope of the separate support-{1,2} boundary package. -/
def Support12BoundaryScope (S : NS) : Prop :=
  (S.q = 11 ∨ S.q = 12) ∧ S.p (S.q - 1) = 0 ∧
    (S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q) ∧
    S.p 1 + S.p 2 = S.Pleft.card ∧ 0 < S.p 2

abbrev Support12BoundaryBridge := DualBridge Support12BoundaryScope

/-- Exact finite predicate for the support-{1,2} boundary duals on the 64/84
Farey cells (with any accompanying free records included in the model index). -/
def Support12BoundaryCertificates (B : Support12BoundaryBridge) : Prop :=
  B.Certificate

/-- The bound certified by the separate support-{1,2} boundary package. -/
theorem support12_boundary_bound (B : Support12BoundaryBridge)
    (hcert : Support12BoundaryCertificates B) {S : NS}
    (hS : Support12BoundaryScope S) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 :=
  B.bound hcert hS

/-- Conditional form of **`lem:cellfree1112`**.  The index type of the bridge
may contain both cell-free records and the 64/84 Farey-cell records, so this
single predicate covers both alternatives in the paper. -/
theorem lem_cellfree1112 (B : Q1112ResidualBridge)
    (hcert : Q1112ResidualCertificates B) (S : NS)
    (hq : S.q = 11 ∨ S.q = 12) (hp : S.p (S.q - 1) = 0)
    (hn7 : 7 ≤ S.Pleft.card) (hnq : S.Pleft.card ≤ S.q) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 :=
  B.bound hcert ⟨hq, hp, hn7, hnq⟩

/-- Conditional form of **`lem:residual1112`**. -/
theorem lem_residual1112 (B : Q1112ResidualBridge)
    (hcert : Q1112ResidualCertificates B) (S : NS)
    (hq : S.q = 11 ∨ S.q = 12) (hp : S.p (S.q - 1) = 0)
    (hn7 : 7 ≤ S.Pleft.card) (hnq : S.Pleft.card ≤ S.q) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 :=
  lem_cellfree1112 B hcert S hq hp hn7 hnq

/-! ## All-`n` assembly -/

/-- Corrected bound in the one-left-primitive case. -/
lemma Bq_le_W0_of_card_one (S : NS) (hq : 1 ≤ S.q)
    (hn : S.Pleft.card = 1) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  rw [hn, Paper6Corrected.Bq_one S.q hq]
  exact N2General.n1_general_W0_nonneg S hn

/-- Corrected bound in the two-left-primitive case. -/
lemma Bq_le_W0_of_card_two (S : NS) (hq : 4 ≤ S.q)
    (hn : S.Pleft.card = 2) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  have hW := Paper8.thm_n2 S (by omega) hn
  have hB := Paper6Corrected.Bq_nonpos hq (by omega : 1 ≤ S.Pleft.card)
  linarith

/-- Corrected bound in the concentrated case. -/
lemma Bq_le_W0_of_concentrated (S : NS) (hq : 4 ≤ S.q)
    (hc : Paper6Corrected.IsConcentrated S) (hn : 1 ≤ S.Pleft.card) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  have h := (Paper6Corrected.thm_corrected S hq hc hn).1
  have hr : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  linarith

/-- Corrected bound from the recalled large-`n` theorem and its explicit
induction premise. -/
lemma Bq_le_W0_of_large (S : NS) (hq : 6 ≤ S.q)
    (hp : S.p (S.q - 1) = 0) (hn : S.q + 1 ≤ S.Pleft.card)
    (hprev : 9 ≤ S.q → Paper8.LargeNInductionAt S.q) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  have hPhi := Paper8.cor_largen S hq hp hn hprev
  have hc := Bq_eq_Phi_of_ge S.q S.Pleft.card (by omega) (by omega)
  rw [hc]
  exact hPhi

/-- Conditional form of **`thm:depth10`**.  The only non-LP input is the
recalled large-`n` induction package at depth ten, retained exactly as in the
existing Paper-8 API. -/
theorem thm_depth10 (B : Q10BaseBridge) (hcert : Q10BaseCertificates B)
    (hlarge : Paper8.LargeNInductionAt 10)
    (S : NS) (hq : S.q = 10) (hn : 1 ≤ S.Pleft.card) :
    Paper6Corrected.Bq 10 S.Pleft.card ≤ S.W0 ∧
      (10 ≤ S.Pleft.card → Phi 10 S.Pleft.card ≤ S.W0) := by
  have hq4 : 4 ≤ S.q := by omega
  have main : Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
    by_cases hs : 0 < S.p (S.q - 1)
    · exact thm_toplayer S (by rw [hq]; exact Or.inl rfl) hs
    · have hp : S.p (S.q - 1) = 0 := by omega
      by_cases hn1 : S.Pleft.card = 1
      · exact Bq_le_W0_of_card_one S (by omega) hn1
      by_cases hn2 : S.Pleft.card = 2
      · exact Bq_le_W0_of_card_two S hq4 hn2
      by_cases hsmall : S.Pleft.card ≤ 10
      · have hn3 : 3 ≤ S.Pleft.card := by omega
        have hp9 : S.p 9 = 0 := by simpa [hq] using hp
        by_cases hc : Paper6Corrected.IsConcentrated S
        · exact Bq_le_W0_of_concentrated S hq4 hc hn
        · simpa [hq] using lem_basecert B hcert S hq hp9 hn3 hsmall hc
      · have hprev : 9 ≤ S.q → Paper8.LargeNInductionAt S.q := by
          intro _
          simpa [hq] using hlarge
        exact Bq_le_W0_of_large S (by omega) hp (by omega) hprev
  have hB : Paper6Corrected.Bq 10 S.Pleft.card ≤ S.W0 := by
    simpa [hq] using main
  refine ⟨hB, ?_⟩
  intro hn10
  have hc := Bq_eq_Phi_of_ge 10 S.Pleft.card (by norm_num) hn10
  rw [← hc]
  exact hB

/-- The depth-ten all-`n` bound supplies exactly the induction premise needed
by the recalled large-`n` theorem at depth eleven. -/
theorem largeNInductionAt11 (B : Q10BaseBridge) (hcert : Q10BaseCertificates B)
    (hlarge : Paper8.LargeNInductionAt 10) : Paper8.LargeNInductionAt 11 := by
  intro T hTq hn
  have hq : T.q = 10 := by simpa using hTq
  have hb := (thm_depth10 B hcert hlarge T hq (by omega)).1
  have hc := Bq_eq_Phi_of_ge 10 T.Pleft.card (by norm_num) (by omega)
  rw [hc] at hb
  exact hb

/-- Shared assembly at depths eleven and twelve. -/
theorem q1112_bound_of_large (BB : Q1112BaseBridge)
    (hbase : Q1112BaseCertificates BB) (BR : Q1112ResidualBridge)
    (hres : Q1112ResidualCertificates BR) (S : NS)
    (hq : S.q = 11 ∨ S.q = 12) (hn : 1 ≤ S.Pleft.card)
    (hlarge : Paper8.LargeNInductionAt S.q) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  have hq4 : 4 ≤ S.q := by omega
  by_cases hs : 0 < S.p (S.q - 1)
  · exact thm_toplayer S
      (hq.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))) hs
  · have hp : S.p (S.q - 1) = 0 := by omega
    by_cases hn1 : S.Pleft.card = 1
    · exact Bq_le_W0_of_card_one S (by omega) hn1
    by_cases hn2 : S.Pleft.card = 2
    · exact Bq_le_W0_of_card_two S hq4 hn2
    by_cases hbaseRange : S.Pleft.card ≤ 6
    · have hn3 : 3 ≤ S.Pleft.card := by omega
      by_cases hc : Paper6Corrected.IsConcentrated S
      · exact Bq_le_W0_of_concentrated S hq4 hc hn
      · exact lem_baseq1112 BB hbase S hq hp hn3 hbaseRange hc
    by_cases hnq : S.Pleft.card ≤ S.q
    · exact lem_residual1112 BR hres S hq hp (by omega) hnq
    · exact Bq_le_W0_of_large S (by omega) hp (by omega) (fun _ => hlarge)

/-- The depth-eleven all-`n` bound supplies the induction premise at depth
 twelve. -/
theorem largeNInductionAt12 (BB : Q1112BaseBridge)
    (hbase : Q1112BaseCertificates BB) (BR : Q1112ResidualBridge)
    (hres : Q1112ResidualCertificates BR)
    (hlarge11 : Paper8.LargeNInductionAt 11) : Paper8.LargeNInductionAt 12 := by
  intro T hTq hn
  have hq : T.q = 11 := by simpa using hTq
  have hl : Paper8.LargeNInductionAt T.q := by simpa [hq] using hlarge11
  have hb := q1112_bound_of_large BB hbase BR hres T (Or.inl hq) (by omega) hl
  have hc := Bq_eq_Phi_of_ge 11 T.Pleft.card (by norm_num) (by omega)
  rw [hq, hc] at hb
  exact hb

/-- Conditional form of **`thm:q1112all`**.  Depth-ten base certificates and
its large-`n` premise generate the induction inputs for depths eleven and
 twelve; only the two q=11/12 finite LP packages are additionally required. -/
theorem thm_q1112all (B10 : Q10BaseBridge) (hcert10 : Q10BaseCertificates B10)
    (hlarge10 : Paper8.LargeNInductionAt 10)
    (BB : Q1112BaseBridge) (hbase : Q1112BaseCertificates BB)
    (BR : Q1112ResidualBridge) (hres : Q1112ResidualCertificates BR)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hn : 1 ≤ S.Pleft.card) :
    Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0 := by
  have hl11 := largeNInductionAt11 B10 hcert10 hlarge10
  have hl12 := largeNInductionAt12 BB hbase BR hres hl11
  have hl : Paper8.LargeNInductionAt S.q := by
    rcases hq with h | h
    · rw [h]; exact hl11
    · rw [h]; exact hl12
  exact q1112_bound_of_large BB hbase BR hres S hq hn hl

/-- The three-case form of **`thm:q1112`**, an additional own label between
`lem:baseq1112` and `lem:window` in the source. -/
theorem thm_q1112 (B10 : Q10BaseBridge) (hcert10 : Q10BaseCertificates B10)
    (hlarge10 : Paper8.LargeNInductionAt 10)
    (BB : Q1112BaseBridge) (hbase : Q1112BaseCertificates BB)
    (BR : Q1112ResidualBridge) (hres : Q1112ResidualCertificates BR)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hn : 1 ≤ S.Pleft.card) :
    (S.Pleft.card ≤ 6 → Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0) ∧
    (S.q + 1 ≤ S.Pleft.card → Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0) ∧
    (0 < S.p (S.q - 1) → Paper6Corrected.Bq S.q S.Pleft.card ≤ S.W0) := by
  have h := thm_q1112all B10 hcert10 hlarge10 BB hbase BR hres S hq hn
  exact ⟨fun _ => h, fun _ => h, fun _ => h⟩

end

end Paper12Depth1012
end NumericalSemigroup

#print axioms DualCertificate.checkDual_sound
#print axioms NumericalSemigroup.Paper12Depth1012.DualBridge.bound
#print axioms NumericalSemigroup.Paper12Depth1012.lem_deletion
#print axioms NumericalSemigroup.Paper12Depth1012.lem_transferbounds
#print axioms NumericalSemigroup.Paper12Depth1012.topLayer_LB_ge_Bq
#print axioms NumericalSemigroup.Paper12Depth1012.thm_toplayer
#print axioms NumericalSemigroup.Paper12Depth1012.lem_window
#print axioms NumericalSemigroup.Paper12Depth1012.lem_basecert
#print axioms NumericalSemigroup.Paper12Depth1012.lem_cellfree
#print axioms NumericalSemigroup.Paper12Depth1012.thm_depth10
#print axioms NumericalSemigroup.Paper12Depth1012.lem_baseq1112
#print axioms NumericalSemigroup.Paper12Depth1012.lem_cellfree1112
#print axioms NumericalSemigroup.Paper12Depth1012.lem_residual1112
#print axioms NumericalSemigroup.Paper12Depth1012.thm_q1112all
#print axioms NumericalSemigroup.Paper12Depth1012.lem_cellfree_with_values
#print axioms NumericalSemigroup.Paper12Depth1012.support12_boundary_bound
#print axioms NumericalSemigroup.Paper12Depth1012.thm_q1112
