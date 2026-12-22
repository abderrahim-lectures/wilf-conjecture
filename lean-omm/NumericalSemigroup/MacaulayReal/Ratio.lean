import NumericalSemigroup.MacaulayReal.RealChoose

/-!
# The derivative ratio `C'(x, r-1) / C'(x, r)` is antitone

This is the analytic core of Lemma 5.7 (Lovász).  We prove that on
`(r-1, ∞)` the ratio
`rho r x = deriv (realChoose · (r-1)) x / deriv (realChoose · r) x`
is positive and strictly decreasing.  Equivalently, the inverse ratio
`B(t) = (t/r) (1 + 1/(t S_{r-1}(x)))` with `x = t + r - 1` is strictly
increasing in `t = x - (r-1) > 0`.
-/

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)

lemma deriv_realChoose_eq_mul {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    deriv (fun y : ℝ => realChoose y r) x =
      realChoose x r * (∑ i ∈ Finset.range r, (x - (i : ℝ))⁻¹) := by
  rw [deriv_realChoose_eq]
  have hne : ∀ i ∈ Finset.range r, (x - (i : ℝ)) ≠ 0 := by
    intro i hi
    have hir : (i : ℝ) ≤ (r : ℝ) - 1 := by
      have : i ≤ r - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      exact_mod_cast this
    linarith
  have hterm : ∀ k ∈ Finset.range r,
      ∏ i ∈ (Finset.range r).erase k, (x - (i : ℝ)) =
        (∏ i ∈ Finset.range r, (x - (i : ℝ))) * (x - (k : ℝ))⁻¹ := by
    intro k hk
    have h := Finset.mul_prod_erase (Finset.range r) (fun i : ℕ => x - (i : ℝ)) hk
    rw [← h]
    field_simp [hne k hk]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [realChoose_def]
  field_simp

/-- The derivative ratio. -/
noncomputable def rho (r : ℕ) (x : ℝ) : ℝ :=
  deriv (fun y : ℝ => realChoose y (r - 1)) x /
    deriv (fun y : ℝ => realChoose y r) x

/-- The partial sum `S_m(x) = Σ_{i<m} (x-i)⁻¹`. -/
noncomputable def invSum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (x - (i : ℝ))⁻¹

/-- The reciprocal ratio `1/ρ_r(x) = (x - (r-1) + 1/S_{r-1}(x)) / r`. -/
noncomputable def invRho (r : ℕ) (x : ℝ) : ℝ :=
  (x - ((r : ℝ) - 1) + 1 / invSum (r - 1) x) / (r : ℝ)

lemma sum_range_succ_inv (r : ℕ) (x : ℝ) (hr : 1 ≤ r) :
    (∑ i ∈ Finset.range r, (x - (i : ℝ))⁻¹) =
      (∑ i ∈ Finset.range (r - 1), (x - (i : ℝ))⁻¹) + (x - ((r : ℝ) - 1))⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  subst hm
  have hrm : m + 1 - 1 = m := by omega
  rw [hrm, Finset.sum_range_succ]
  congr 1
  push_cast
  ring_nf

lemma rho_eq_one_div_invRho {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    rho r x = 1 / invRho r x := by
  have hrm1 : 1 ≤ r - 1 := by omega
  have hx' : ((r - 1 : ℕ) : ℝ) - 1 < x := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    rw [hcast]
    linarith
  set t : ℝ := x - ((r : ℝ) - 1) with htdef
  set A : ℝ := ∑ i ∈ Finset.range (r - 1), (x - (i : ℝ))⁻¹ with hAdef
  have htpos : 0 < t := by rw [htdef]; linarith
  have hApos : 0 < A := by
    rw [hAdef]
    refine Finset.sum_pos (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hir : i < r - 1 := Finset.mem_range.mp hi
    have hile : (i : ℝ) ≤ (r : ℝ) - 2 := by
      have : i ≤ r - 2 := by omega
      exact_mod_cast this
    exact inv_pos.mpr (by linarith)
  have hFval : 0 < realChoose x (r - 1) := realChoose_pos hrm1 hx'
  have hGval : 0 < realChoose x r := realChoose_pos (by omega) hx
  have hFG : realChoose x (r - 1) = (r : ℝ) / t * realChoose x r := by
    have h1 := realChoose_ratio (r := r) (by omega) hx
    rw [← htdef] at h1
    have hrne : (r : ℝ) ≠ 0 := by positivity
    have htne : t ≠ 0 := htpos.ne'
    field_simp at h1 ⊢
    linarith
  have htne : t ≠ 0 := htpos.ne'
  have hrne : (r : ℝ) ≠ 0 := by positivity
  have hAne : A ≠ 0 := hApos.ne'
  have hGne : realChoose x r ≠ 0 := hGval.ne'
  have hsum_r : (∑ i ∈ Finset.range r, (x - (i : ℝ))⁻¹) = A + t⁻¹ := by
    rw [hAdef, htdef]
    exact sum_range_succ_inv r x (by omega)
  have key : (realChoose x (r - 1) * A) / (realChoose x r * (A + t⁻¹))
      = 1 / ((t + 1 / A) / (r : ℝ)) := by
    rw [hFG]
    field_simp
  have hA' : invSum (r - 1) x = A := hAdef.symm
  rw [rho, invRho, deriv_realChoose_eq_mul hrm1 hx', deriv_realChoose_eq_mul (by omega) hx,
    hsum_r, ← htdef, hA']
  exact key

end MacaulayReal

namespace MacaulayReal
open GeneralQ4Infrastructure (realChoose)

lemma hasDerivAt_invSum (m : ℕ) {x : ℝ}
    (hx : ∀ i ∈ Finset.range m, x - (i : ℝ) ≠ 0) :
    HasDerivAt (fun y => invSum m y)
      (-(∑ i ∈ Finset.range m, ((x - (i : ℝ)) ^ 2)⁻¹)) x := by
  unfold invSum
  have h : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, (y - (i : ℝ))⁻¹)
      (∑ i ∈ Finset.range m, -((x - (i : ℝ)) ^ 2)⁻¹) x := by
    refine HasDerivAt.fun_sum (u := Finset.range m)
      (A := fun (i : ℕ) (y : ℝ) => (y - (i : ℝ))⁻¹)
      (A' := fun i => -((x - (i : ℝ)) ^ 2)⁻¹) ?_
    intro i hi
    have hbase : HasDerivAt (fun y : ℝ => y - (i : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h' := hbase.inv (hx i hi)
    convert h' using 1
    ring_nf
  simpa [Finset.sum_neg_distrib] using h

lemma invSum_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : (m : ℝ) - 1 < x) :
    0 < invSum m x := by
  unfold invSum
  refine Finset.sum_pos (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hir : i < m := Finset.mem_range.mp hi
  have hile : (i : ℝ) ≤ (m : ℝ) - 1 := by
    have : i ≤ m - 1 := Nat.le_sub_one_of_lt hir
    exact_mod_cast this
  exact inv_pos.mpr (by linarith)

lemma invSum_deriv_terms_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : (m : ℝ) - 1 < x) :
    0 < ∑ i ∈ Finset.range m, ((x - (i : ℝ)) ^ 2)⁻¹ := by
  refine Finset.sum_pos (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hir : i < m := Finset.mem_range.mp hi
  have hile : (i : ℝ) ≤ (m : ℝ) - 1 := by
    have : i ≤ m - 1 := Nat.le_sub_one_of_lt hir
    exact_mod_cast this
  exact inv_pos.mpr (pow_pos (by linarith) 2)

lemma hasDerivAt_invRho {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    HasDerivAt (fun y : ℝ => invRho r y)
      ((1 + (∑ i ∈ Finset.range (r - 1), ((x - (i : ℝ)) ^ 2)⁻¹) /
        (invSum (r - 1) x) ^ 2) / (r : ℝ)) x := by
  have hm : 1 ≤ r - 1 := by omega
  have hxm : ((r - 1 : ℕ) : ℝ) - 1 < x := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    rw [hcast]
    linarith
  have hne : ∀ i ∈ Finset.range (r - 1), x - (i : ℝ) ≠ 0 := by
    intro i hi
    have hir : i < r - 1 := Finset.mem_range.mp hi
    have hile : (i : ℝ) ≤ (r : ℝ) - 2 := by
      have : i ≤ r - 2 := by omega
      exact_mod_cast this
    linarith
  have hS : HasDerivAt (fun y => invSum (r - 1) y)
      (-(∑ i ∈ Finset.range (r - 1), ((x - (i : ℝ)) ^ 2)⁻¹)) x :=
    hasDerivAt_invSum (r - 1) hne
  have hSpos : 0 < invSum (r - 1) x := invSum_pos hm hxm
  have hinv := hS.inv hSpos.ne'
  have hlin : HasDerivAt (fun y : ℝ => y - ((r : ℝ) - 1)) 1 x :=
    (hasDerivAt_id x).sub_const _
  have hsum := hlin.add hinv
  have h := hsum.div_const (r : ℝ)
  have hderiv : HasDerivAt (fun y : ℝ => invRho r y)
      ((1 + (∑ i ∈ Finset.range (r - 1), ((x - (i : ℝ)) ^ 2)⁻¹) /
        (invSum (r - 1) x) ^ 2) / (r : ℝ)) x := by
    convert h using 1
    · funext y
      simp only [Pi.add_apply, Pi.inv_apply, invRho, one_div]
    · ring
  exact hderiv

lemma deriv_invRho_pos {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    0 < deriv (fun y : ℝ => invRho r y) x := by
  rw [(hasDerivAt_invRho hr hx).deriv]
  have hm : 1 ≤ r - 1 := by omega
  have hxm : ((r - 1 : ℕ) : ℝ) - 1 < x := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    rw [hcast]
    linarith
  have hTpos := invSum_deriv_terms_pos hm hxm
  have hSpos : 0 < invSum (r - 1) x := invSum_pos hm hxm
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hnum : 0 < 1 + (∑ i ∈ Finset.range (r - 1), ((x - (i : ℝ)) ^ 2)⁻¹) /
      (invSum (r - 1) x) ^ 2 := by positivity
  exact div_pos hnum hrpos

theorem invRho_strictMonoOn {r : ℕ} (hr : 2 ≤ r) :
    StrictMonoOn (fun x : ℝ => invRho r x) (Set.Ioi ((r : ℝ) - 1)) := by
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => invRho r x) (Set.Ioi ((r : ℝ) - 1)) :=
    fun x hx => (hasDerivAt_invRho hr hx).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) hdiff.continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  exact deriv_invRho_pos hr hx

/-- `rho r` is positive and antitone on `(r-1, ∞)`. -/
theorem rho_antitoneOn {r : ℕ} (hr : 2 ≤ r) :
    AntitoneOn (fun x : ℝ => rho r x) (Set.Ioi ((r : ℝ) - 1)) := by
  intro x hx y hy hxy
  have hx' : (r : ℝ) - 1 < x := hx
  have hy' : (r : ℝ) - 1 < y := hy
  have h1 : invRho r x ≤ invRho r y := (invRho_strictMonoOn hr).monotoneOn hx hy hxy
  have hxpos : 0 < invRho r x := by
    rw [invRho]
    have hm : 1 ≤ r - 1 := by omega
    have hxm : ((r - 1 : ℕ) : ℝ) - 1 < x := by
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]
        norm_num
      rw [hcast]
      linarith
    have hSpos : 0 < invSum (r - 1) x := invSum_pos hm hxm
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    apply div_pos (by positivity) hrpos
  have hypos : 0 < invRho r y := lt_of_lt_of_le hxpos h1
  have hxne : invRho r x ≠ 0 := hxpos.ne'
  have hyne : invRho r y ≠ 0 := hypos.ne'
  change rho r y ≤ rho r x
  rw [rho_eq_one_div_invRho hr hy', rho_eq_one_div_invRho hr hx']
  exact one_div_le_one_div_of_le hxpos h1

end MacaulayReal
