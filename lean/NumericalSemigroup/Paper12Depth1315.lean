import NumericalSemigroup.Paper12Profile
import NumericalSemigroup.Paper12AllQ

/-!
# Paper 12: conditional assembly at depths 13, 14 and 15

The finite LP inputs use an exact sparse-rational dual predicate.  Semantic
feasibility is a separate field of `DualBridge`; no semigroup bound is part
of the finite certificate predicate.  Boolean Case-A checks are finite
integer propositions.  Case-B/C measure estimates remain named analytic
inputs rather than being hidden in the certificate predicates.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace DualCertificate13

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

end DualCertificate13



namespace NumericalSemigroup
namespace Paper12

noncomputable section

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
  DualCertificate13.checkDual m.N m.rows m.ubs m.c m.free m.const m.y (-1)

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
      DualCertificate13.rowEvalList x ((model i).rows.getD ri []) ≤
        (model i).ubs.getD ri 0) ∧
    (((S.W0 - Paper6Corrected.Bq S.q S.Pleft.card : ℤ) : ℚ) =
      (model i).const + DualCertificate13.objEval (model i).N (model i).c x)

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
  have hd := DualCertificate13.checkDual_sound hc x hx hrows
  have hgt : (-1 : ℚ) <
      ((S.W0 - Paper6Corrected.Bq S.q S.Pleft.card : ℤ) : ℚ) := by
    rw [hobj]
    exact hd
  have hz : 0 ≤ S.W0 - Paper6Corrected.Bq S.q S.Pleft.card :=
    DualCertificate13.int_nonneg_of_gt_neg_one hgt
  linarith


/-! ## Structural branches used at every residual depth -/

/-- The previous depth's corrected bound supplies the all-profile large-n
induction input required by `Paper8.cor_largen`. -/
lemma largeNInductionAt_of_correctedBound {q : ℕ} (hq : 5 ≤ q)
    (hprev : CorrectedBoundAt (q - 1)) : Paper8.LargeNInductionAt q := by
  intro T hTq hn
  have hn1 : 1 ≤ T.Pleft.card := by omega
  have hb := hprev T hTq hn1
  have heq : Bq (q - 1) T.Pleft.card = Phi (q - 1) T.Pleft.card := by
    apply (Paper12.lem_criterion (q - 1) T.Pleft.card (by omega) hn1).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  rwa [heq] at hb

/-- Large-n branch, conditional only on the previous depth bound. -/
theorem correctedBound_large_n {q : ℕ} (hq : 6 ≤ q)
    (hprev : CorrectedBoundAt (q - 1)) (S : NS) (hqS : S.q = q)
    (hp : S.p (S.q - 1) = 0) (hn : q + 1 ≤ S.Pleft.card) :
    Bq q S.Pleft.card ≤ S.W0 := by
  have hl := Paper12.cor_largen S (by simpa [hqS] using hq) hp (by simpa [hqS] using hn)
    (fun _ => by
      have hprevS : CorrectedBoundAt (S.q - 1) := by simpa [hqS] using hprev
      exact largeNInductionAt_of_correctedBound (by omega : 5 ≤ S.q) hprevS)
  have heq : Bq q S.Pleft.card = Phi q S.Pleft.card := by
    apply (Paper12.lem_criterion q S.Pleft.card (by omega) (by omega)).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  rw [heq]
  simpa [hqS] using hl

/-- Case-A truncation branch from one finite Boolean-slack cell. -/
theorem correctedBound_caseA {q : ℕ} (hq : 5 ≤ q)
    (S : NS) (hqS : S.q = q) (hp : S.p (S.q - 1) = 0)
    (hn : 2 ≤ S.Pleft.card) (hprev : CorrectedBoundAt (q - 1))
    (hcheck : BooleanSlackCheck q S.Pleft.card) :
    Bq q S.Pleft.card ≤ S.W0 := by
  let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
  have hq4 : 4 ≤ S.q := by omega
  have hTq : T.q = q - 1 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hqS]
  have hTn : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hp]
  have hprevT : Bq (q - 1) S.Pleft.card ≤ T.W0 := by
    rw [← hTn]
    exact hprev T hTq (by omega)
  have hlam : Paper6Corrected.IsStairTable q (GeneralProfileBands.gLam S) := by
    rw [← hqS]
    exact Paper8.isStairTable_gLam S hq4 hn
  have hdef : defectF q S.Pleft.card (GeneralProfileBands.gLam S) ≤
      (Slack q S.Pleft.card : ℚ) := by
    exact defectF_le_of_booleanSlackCheck (by omega) hn hcheck _ hlam
  exact correctedBound_of_truncation hq S hqS hp hn hprevT hdef

/-- Positive top-layer branch, with `W0 ≥ Bq` rather than the stronger
`W0-rho ≥ Bq` conclusion. -/
theorem correctedBound_topLayer (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) {q : ℕ} (hq : 10 ≤ q)
    (S : NS) (hqS : S.q = q) (hp : 0 < S.p (S.q - 1))
    (hn : 2 ≤ S.Pleft.card) : Bq q S.Pleft.card ≤ S.W0 := by
  have h := thm_toplayerallq hfin hlarge S (by simpa [hqS] using hq) hp hn
  have h' : Bq q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by simpa [hqS] using h
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  linarith

/-- The two small-n endpoints used by Case B/C. -/
def IsBoundaryN (q n : ℕ) : Prop := n = q - 1 ∨ n = q

/-- Analytic Case-B/C input: on the two boundary values of `n`, away from
the support-{1,2} split, the normalized defect is at most the slack. -/
def CaseBCDefectBound (q : ℕ) : Prop :=
  ∀ S : NS, S.q = q → S.p (S.q - 1) = 0 →
    IsBoundaryN q S.Pleft.card →
    (S.p 1 + S.p 2 + S.p 3 < S.Pleft.card ∨ 0 < S.p 3) →
    defectF q S.Pleft.card (GeneralProfileBands.gLam S) ≤
      (Slack q S.Pleft.card : ℚ)

/-- Boundary branch: either the analytic Case-B/C estimate applies, or the
profile is support-{1,2}; the latter is discharged by its certificate or,
when `p₂=0`, by concentration. -/
theorem correctedBound_boundary {q : ℕ} (hq : 10 ≤ q)
    (hprev : CorrectedBoundAt (q - 1)) (hbc : CaseBCDefectBound q)
    {Scope : NS → Prop} (B : DualBridge Scope) (hcert : B.Certificate)
    (hsupport : ∀ S : NS, S.q = q → S.p (S.q - 1) = 0 →
      IsBoundaryN q S.Pleft.card → S.p 3 = 0 →
      S.p 1 + S.p 2 = S.Pleft.card → 0 < S.p 2 → Scope S)
    (S : NS) (hqS : S.q = q) (hp : S.p (S.q - 1) = 0)
    (hn : IsBoundaryN q S.Pleft.card) :
    Bq q S.Pleft.card ≤ S.W0 := by
  have hn2 : 2 ≤ S.Pleft.card := by
    rcases hn with h | h <;> omega
  by_cases hP3 : S.p 1 + S.p 2 + S.p 3 < S.Pleft.card
  · have hdef := hbc S hqS hp hn (Or.inl hP3)
    exact correctedBound_of_truncation (by omega : 5 ≤ q) S hqS hp hn2 (by
      let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
      have hTq : T.q = q - 1 := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_q S (by omega : 4 ≤ S.q), hqS]
      have hTn : T.Pleft.card = S.Pleft.card := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_Pleft S (by omega : 4 ≤ S.q) hp]
      rw [← hTn]
      exact hprev T hTq (by omega)) hdef
  · by_cases hp3 : 0 < S.p 3
    · have hdef := hbc S hqS hp hn (Or.inr hp3)
      exact correctedBound_of_truncation (by omega : 5 ≤ q) S hqS hp hn2 (by
        let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
        have hTq : T.q = q - 1 := by
          dsimp [T]
          rw [GeneralTruncation.truncNS_q S (by omega : 4 ≤ S.q), hqS]
        have hTn : T.Pleft.card = S.Pleft.card := by
          dsimp [T]
          rw [GeneralTruncation.truncNS_Pleft S (by omega : 4 ≤ S.q) hp]
        rw [← hTn]
        exact hprev T hTq (by omega)) hdef
    · have hP3le : S.p 1 + S.p 2 + S.p 3 ≤ S.Pleft.card := by
        have h := Paper11.LP.profileP3_le_card S (by omega : 4 ≤ S.q)
        simpa [Paper11.LP.profileP3, Nat.add_assoc] using h
      have hp30 : S.p 3 = 0 := by omega
      have hsum : S.p 1 + S.p 2 = S.Pleft.card := by omega
      by_cases hp2 : 0 < S.p 2
      · have hb := B.bound hcert (S := S) (hsupport S hqS hp hn hp30 hsum hp2)
        simpa [hqS] using hb
      · have hp1 : S.p 1 = S.Pleft.card := by omega
        have hconc := Paper11.LP.concentrated_of_p1_eq_card S (by omega : 2 ≤ S.q) hp1
        have hb := Paper12.thm_concband S (by omega : 4 ≤ S.q) hconc (by omega)
        have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
        have hb' : Bq q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by simpa [hqS] using hb
        linarith

/-! ## Depth-13 certificate packages -/

def Q13BaseScope (S : NS) : Prop :=
  S.q = 13 ∧ S.p 12 = 0 ∧ 3 ≤ S.Pleft.card ∧ S.Pleft.card ≤ 9

abbrev Q13BaseBridge := DualBridge Q13BaseScope

/-- Exact finite predicate for the 75,570 depth-13 base profiles and their
profile-cell dual records. -/
def Q13BaseCertificates (B : Q13BaseBridge) : Prop := B.Certificate

/-- Conditional form of `lem:baseq13`. -/
theorem lem_baseq13 (B : Q13BaseBridge) (hcert : Q13BaseCertificates B)
    (S : NS) (hq : S.q = 13) (hp : S.p 12 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn9 : S.Pleft.card ≤ 9) :
    Bq 13 S.Pleft.card ≤ S.W0 := by
  have h := B.bound hcert (S := S) ⟨hq, hp, hn3, hn9⟩
  simpa [hq] using h

/-- Finite Case-A cells `(13,n)`, `8 ≤ n ≤ 11`. -/
def Q13CaseACheck : Prop :=
  ∀ n ∈ Finset.Icc 8 11, BooleanSlackCheck 13 n

/-- Case-B/C analytic input at depth 13. -/
def Q13CaseBCBound : Prop := CaseBCDefectBound 13

/-- Scope of the 23 support-{1,2} boundary profiles at depth 13. -/
def Q13SupportScope (S : NS) : Prop :=
  S.q = 13 ∧ S.p 12 = 0 ∧ S.p 3 = 0 ∧
    S.p 1 + S.p 2 = S.Pleft.card ∧ IsBoundaryN 13 S.Pleft.card ∧ 0 < S.p 2

abbrev Q13SupportBridge := DualBridge Q13SupportScope

/-- Exact finite predicate for the free and 92-cell support certificates. -/
def Q13SupportCertificates (B : Q13SupportBridge) : Prop := B.Certificate

/-- Conditional form of `lem:support12q13`. -/
theorem lem_support12q13 (B : Q13SupportBridge) (hcert : Q13SupportCertificates B)
    (S : NS) (hq : S.q = 13) (hp : S.p 12 = 0) (hp3 : S.p 3 = 0)
    (hsum : S.p 1 + S.p 2 = S.Pleft.card) (hn : IsBoundaryN 13 S.Pleft.card)
    (hp2 : 0 < S.p 2) : Bq 13 S.Pleft.card ≤ S.W0 := by
  have h := B.bound hcert (S := S) ⟨hq, hp, hp3, hsum, hn, hp2⟩
  simpa [hq] using h

/-- The `n=1` endpoint of every corrected-depth theorem. -/
theorem correctedBound_n_one {q : ℕ} (hq : 4 ≤ q)
    (S : NS) (hn : S.Pleft.card = 1) : Bq q S.Pleft.card ≤ S.W0 := by
  rw [hn]
  change Paper6Corrected.Bq q 1 ≤ S.W0
  rw [Paper6Corrected.Bq_one q (by omega), N2General.n1_W0_eq_rho S hn]
  positivity

/-- The `n=2` endpoint of every corrected-depth theorem. -/
theorem correctedBound_n_two {q : ℕ} (hq : 4 ≤ q)
    (S : NS) (hqS : S.q = q) (hn : S.Pleft.card = 2) : Bq q S.Pleft.card ≤ S.W0 := by
  have hW := Paper8.thm_n2 S (by omega : 2 ≤ S.q) hn
  have hB := Paper6Corrected.Bq_nonpos (q := q) (n := 2) (by omega) (by norm_num)
  rw [hn]
  exact hB.trans hW

/-- **`thm:q13all`**.  The assumptions are exactly the previous depth bound,
the two all-q top-layer inputs, the finite base/support/Case-A certificates,
and the analytic Case-B/C estimate. -/
theorem thm_q13all (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) (hprev : CorrectedBoundAt 12)
    (Bbase : Q13BaseBridge) (hbase : Q13BaseCertificates Bbase)
    (Bsupport : Q13SupportBridge) (hsupportcert : Q13SupportCertificates Bsupport)
    (hA : Q13CaseACheck) (hbc : Q13CaseBCBound) : CorrectedBoundAt 13 := by
  intro S hqS hn1
  by_cases hn1eq : S.Pleft.card = 1
  · exact correctedBound_n_one (q := 13) (by norm_num) S hn1eq
  by_cases hn2eq : S.Pleft.card = 2
  · exact correctedBound_n_two (q := 13) (by norm_num) S hqS hn2eq
  have hn2 : 2 ≤ S.Pleft.card := by omega
  by_cases htop : 0 < S.p 12
  · apply correctedBound_topLayer hfin hlarge (q := 13) (by norm_num) S hqS
      (by simpa [hqS] using htop) hn2
  have hp : S.p 12 = 0 := by omega
  have hp' : S.p (S.q - 1) = 0 := by simpa [hqS] using hp
  by_cases hnlarge : 14 ≤ S.Pleft.card
  · exact correctedBound_large_n (q := 13) (by norm_num) hprev S hqS hp' hnlarge
  by_cases hnbase : S.Pleft.card ≤ 9
  · exact lem_baseq13 Bbase hbase S hqS hp (by omega) hnbase
  by_cases hnb : 12 ≤ S.Pleft.card
  · have hn : IsBoundaryN 13 S.Pleft.card := by
      unfold IsBoundaryN
      omega
    apply correctedBound_boundary (q := 13) (by norm_num) hprev hbc Bsupport
      hsupportcert (S := S) (hqS := hqS) (hp := hp') (hn := hn)
    intro T hTq hTp hTn hTp3 hTsum hTp2
    have hTp12 : T.p 12 = 0 := by simpa [hTq] using hTp
    exact ⟨hTq, hTp12, hTp3, hTsum, hTn, hTp2⟩
  · apply correctedBound_caseA (q := 13) (by norm_num) S hqS hp' hn2 hprev
    exact hA S.Pleft.card (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-! ## Depth-14/15 certificate packages and assembly -/

/-- The base-certificate ranges of `lem:baseq1415`. -/
def Base1415Range (q n : ℕ) : Prop :=
  (q = 14 ∧ (n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7)) ∨
    (q = 15 ∧ (n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8))

def Q1415BaseScope (S : NS) : Prop :=
  S.p (S.q - 1) = 0 ∧ Base1415Range S.q S.Pleft.card

abbrev Q1415BaseBridge := DualBridge Q1415BaseScope

/-- Exact finite predicate for the depth-14/15 Farey-cell base packages. -/
def Q1415BaseCertificates (B : Q1415BaseBridge) : Prop := B.Certificate

/-- Conditional form of `lem:baseq1415`. -/
theorem lem_baseq1415 (B : Q1415BaseBridge) (hcert : Q1415BaseCertificates B)
    (S : NS) (hp : S.p (S.q - 1) = 0)
    (hn : Base1415Range S.q S.Pleft.card) : Bq S.q S.Pleft.card ≤ S.W0 :=
  B.bound hcert ⟨hp, hn⟩

/-- Scope of the support-{1,2} boundary packages at depths 14 and 15. -/
def Q1415SupportScope (S : NS) : Prop :=
  S.p (S.q - 1) = 0 ∧ S.p 3 = 0 ∧
    S.p 1 + S.p 2 = S.Pleft.card ∧ IsBoundaryN S.q S.Pleft.card ∧
    0 < S.p 2 ∧ (S.q = 14 ∨ S.q = 15)

abbrev Q1415SupportBridge := DualBridge Q1415SupportScope

/-- Exact finite predicate for the 116/128-cell support packages. -/
def Q1415SupportCertificates (B : Q1415SupportBridge) : Prop := B.Certificate

/-- Conditional form of `lem:support12q1415`. -/
theorem lem_support12q1415 (B : Q1415SupportBridge)
    (hcert : Q1415SupportCertificates B) (S : NS)
    (hp : S.p (S.q - 1) = 0) (hp3 : S.p 3 = 0)
    (hsum : S.p 1 + S.p 2 = S.Pleft.card) (hn : IsBoundaryN S.q S.Pleft.card)
    (hp2 : 0 < S.p 2) (hq : S.q = 14 ∨ S.q = 15) :
    Bq S.q S.Pleft.card ≤ S.W0 :=
  B.bound hcert ⟨hp, hp3, hsum, hn, hp2, hq⟩

/-- The propagated Boolean Case-A ranges at depths 14 and 15. -/
def CaseA1415Range (q n : ℕ) : Prop :=
  (q = 14 ∧ (n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12)) ∨
    (q = 15 ∧ (n = 6 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13))

/-- Exact finite integer checks in every Case-A cell. -/
def Q1415CaseACheck : Prop :=
  ∀ q n : ℕ, CaseA1415Range q n → BooleanSlackCheck q n

/-- Case-B/C analytic inputs at depths 14 and 15. -/
def Q1415CaseBCBound : Prop :=
  ∀ q : ℕ, (q = 14 ∨ q = 15) → CaseBCDefectBound q

/-- Shared proof of the corrected bound at one depth `q ∈ {14,15}`, given
the preceding depth and the exact packages for that depth. -/
theorem correctedBoundAt_1415 (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound)
    (Bbase : Q1415BaseBridge) (hbase : Q1415BaseCertificates Bbase)
    (Bsupport : Q1415SupportBridge) (hsupportcert : Q1415SupportCertificates Bsupport)
    (hA : Q1415CaseACheck) (hbc : Q1415CaseBCBound)
    {q : ℕ} (hq : q = 14 ∨ q = 15) (hprev : CorrectedBoundAt (q - 1)) :
    CorrectedBoundAt q := by
  intro S hqS hn1
  by_cases hn1eq : S.Pleft.card = 1
  · exact correctedBound_n_one (by omega) S hn1eq
  by_cases hn2eq : S.Pleft.card = 2
  · exact correctedBound_n_two (by omega) S hqS hn2eq
  have hn2 : 2 ≤ S.Pleft.card := by omega
  by_cases htop : 0 < S.p (q - 1)
  · apply correctedBound_topLayer hfin hlarge (q := q) (by omega) S hqS
      (by simpa [hqS] using htop) hn2
  have hp : S.p (q - 1) = 0 := by omega
  have hp' : S.p (S.q - 1) = 0 := by simpa [hqS] using hp
  by_cases hnlarge : q + 1 ≤ S.Pleft.card
  · exact correctedBound_large_n (q := q) (by omega) hprev S hqS hp' hnlarge
  by_cases hbaseRange : Base1415Range q S.Pleft.card
  · have hb := Bbase.bound hbase (S := S) ⟨hp', by simpa [hqS] using hbaseRange⟩
    simpa [hqS] using hb
  by_cases hnb : IsBoundaryN q S.Pleft.card
  · have hn : IsBoundaryN S.q S.Pleft.card := by simpa [hqS] using hnb
    apply correctedBound_boundary (q := q) (by omega) hprev (hbc q hq) Bsupport
      hsupportcert (S := S) (hqS := hqS) (hp := hp') (hn := hnb)
    intro T hTq hTp hTn hTp3 hTsum hTp2
    have hnT : IsBoundaryN T.q T.Pleft.card := by simpa [hTq] using hTn
    exact ⟨hTp, hTp3, hTsum, hnT, hTp2, by simpa [hTq] using hq⟩
  · apply correctedBound_caseA (q := q) (by omega) S hqS hp' hn2 hprev
    apply hA q S.Pleft.card
    rcases hq with rfl | rfl <;>
      simp only [Base1415Range, CaseA1415Range, IsBoundaryN] at * <;>
      push Not at hbaseRange hnb <;> simp at * <;> omega

/-- **`thm:q1415`**.  Depth 13 is the only previous-depth input; depth 14
is proved first and then used for depth 15. -/
theorem thm_q1415 (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) (hprev : CorrectedBoundAt 13)
    (Bbase : Q1415BaseBridge) (hbase : Q1415BaseCertificates Bbase)
    (Bsupport : Q1415SupportBridge) (hsupportcert : Q1415SupportCertificates Bsupport)
    (hA : Q1415CaseACheck) (hbc : Q1415CaseBCBound)
    (S : NS) (hq : S.q = 14 ∨ S.q = 15) (hn : 1 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  have h14 : CorrectedBoundAt 14 := correctedBoundAt_1415 hfin hlarge Bbase hbase
    Bsupport hsupportcert hA hbc (Or.inl rfl) hprev
  have h15 : CorrectedBoundAt 15 := correctedBoundAt_1415 hfin hlarge Bbase hbase
    Bsupport hsupportcert hA hbc (Or.inr rfl) h14
  rcases hq with hq | hq
  · simpa [hq] using h14 S hq hn
  · simpa [hq] using h15 S hq hn

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.DualBridge.bound
#print axioms NumericalSemigroup.Paper12.largeNInductionAt_of_correctedBound
#print axioms NumericalSemigroup.Paper12.correctedBound_large_n
#print axioms NumericalSemigroup.Paper12.correctedBound_caseA
#print axioms NumericalSemigroup.Paper12.correctedBound_topLayer
#print axioms NumericalSemigroup.Paper12.correctedBound_boundary
#print axioms NumericalSemigroup.Paper12.lem_baseq13
#print axioms NumericalSemigroup.Paper12.lem_support12q13
#print axioms NumericalSemigroup.Paper12.thm_q13all
#print axioms NumericalSemigroup.Paper12.lem_baseq1415
#print axioms NumericalSemigroup.Paper12.lem_support12q1415
#print axioms NumericalSemigroup.Paper12.correctedBoundAt_1415
#print axioms NumericalSemigroup.Paper12.thm_q1415
