import NumericalSemigroup.MacaulayReal.InvChoose

/-!
# Lemma 5.7 and Proposition 5.8 of Eliahou (2018)

We prove the real-binomial inequalities:

* `lovasz_binomial_ineq` (Lemma 5.7)
* `prop_5_8` (Proposition 5.8)

The proof of Lemma 5.7 uses the comparison of the increments of
`psi r z = C(invChoose r z, r-1)`, whose derivative is `rho r (invChoose r z)`
and is therefore antitone (Lemma 5.6 + ratio monotonicity).
-/

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)

/-- The composition `psi r z = C(invChoose r z, r-1)`. -/
noncomputable def psi (r : ℕ) (hr : 1 ≤ r) (z : ℝ) : ℝ :=
  realChoose (invChoose r hr z) (r - 1)

lemma hasDerivAt_psi {r : ℕ} (hr : 2 ≤ r) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (psi r (by omega : 1 ≤ r))
      (rho r (invChoose r (by omega : 1 ≤ r) z)) z := by
  have hr1 : 1 ≤ r := by omega
  have hrm1 : 1 ≤ r - 1 := by omega
  have hg : HasDerivAt (invChoose r hr1)
      (1 / deriv (fun y : ℝ => realChoose y r) (invChoose r hr1 z)) z :=
    hasDerivAt_invChoose hr1 hz
  have hF : HasDerivAt (fun y : ℝ => realChoose y (r - 1))
      (deriv (fun y : ℝ => realChoose y (r - 1)) (invChoose r hr1 z)) (invChoose r hr1 z) :=
    (hasDerivAt_realChoose (invChoose r hr1 z) (r - 1)).differentiableAt.hasDerivAt
  have hcomp := hF.comp z hg
  have hderiv : deriv (fun y : ℝ => realChoose y (r - 1)) (invChoose r hr1 z) *
      (1 / deriv (fun y : ℝ => realChoose y r) (invChoose r hr1 z)) =
      rho r (invChoose r hr1 z) := by
    rw [rho, div_eq_mul_inv]
    ring
  have hres : HasDerivAt ((fun y : ℝ => realChoose y (r - 1)) ∘ invChoose r hr1)
      (rho r (invChoose r hr1 z)) z :=
    HasDerivAt.congr_deriv hcomp hderiv
  have hres' : HasDerivAt (psi r hr1) (rho r (invChoose r hr1 z)) z := hres
  exact hres'

lemma deriv_psi_antitoneOn {r : ℕ} (hr : 2 ≤ r) :
    AntitoneOn (deriv (psi r (by omega : 1 ≤ r))) (Set.Ioi 0) := by
  have hr1 : 1 ≤ r := by omega
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hderivx : deriv (psi r hr1) x = rho r (invChoose r hr1 x) :=
    (hasDerivAt_psi hr hxpos).deriv
  have hderivy : deriv (psi r hr1) y = rho r (invChoose r hr1 y) :=
    (hasDerivAt_psi hr hypos).deriv
  rw [hderivx, hderivy]
  have hmx : invChoose r hr1 x ∈ Set.Ioi ((r : ℝ) - 1) :=
    invChoose_gt_of_pos hr1 hxpos
  have hmy : invChoose r hr1 y ∈ Set.Ioi ((r : ℝ) - 1) :=
    invChoose_gt_of_pos hr1 hypos
  have hle : invChoose r hr1 x ≤ invChoose r hr1 y := invChoose_mono r hr1 hxy
  exact rho_antitoneOn hr hmx hmy hle

/-- Strict monotonicity of `psi r` on `[0, ∞)`. -/
lemma psi_strictMonoOn {r : ℕ} (hr : 2 ≤ r) :
    StrictMonoOn (psi r (by omega : 1 ≤ r)) (Set.Ici 0) := by
  have hr1 : 1 ≤ r := by omega
  have hrm1 : 1 ≤ r - 1 := by omega
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    norm_num
  intro z1 hz1 z2 hz2 hlt
  have h1 : invChoose r hr1 z1 < invChoose r hr1 z2 :=
    invChoose_strictMonoOn r hr1 hz1 hz2 hlt
  have hmem1 : invChoose r hr1 z1 ∈ Set.Ici (((r - 1 : ℕ) : ℝ) - 1) := by
    rw [Set.mem_Ici, hcast]
    have := invChoose_ge r hr1 z1
    linarith
  have hmem2 : invChoose r hr1 z2 ∈ Set.Ici (((r - 1 : ℕ) : ℝ) - 1) := by
    rw [Set.mem_Ici, hcast]
    have := invChoose_ge r hr1 z2
    linarith
  exact (realChoose_strictMonoOn (r := r - 1) hrm1) hmem1 hmem2 h1

/-- Continuity of `psi r` on `[0, ∞)`. -/
lemma psi_continuousOn {r : ℕ} (hr : 2 ≤ r) :
    ContinuousOn (psi r (by omega : 1 ≤ r)) (Set.Ici 0) := by
  have hr1 : 1 ≤ r := by omega
  have hrm1 : 1 ≤ r - 1 := by omega
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    norm_num
  have hpsi0 : psi r hr1 0 = 1 := by
    unfold psi
    rw [invChoose_zero r hr1]
    have h : ((r : ℝ) - 1) = (((r - 1 : ℕ)) : ℝ) := hcast.symm
    rw [h]
    exact realChoose_self hrm1
  intro z hz
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hz) with rfl | hzpos
  · refine (psi_strictMonoOn hr).continuousWithinAt_right_of_surjOn
      self_mem_nhdsWithin ?_
    intro y hy
    rw [hpsi0] at hy
    have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
    obtain ⟨x, hx, hfx⟩ := realChoose_surjOn (r := r - 1) hrm1
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ y))
    change realChoose x (r - 1) = y at hfx
    have hxge : (r : ℝ) - 2 ≤ x := by
      have := Set.mem_Ici.mp hx
      rw [hcast] at this
      linarith
    have hxmore : (r : ℝ) - 1 ≤ x := by
      by_contra hlt
      push Not at hlt
      have h1 : realChoose x (r - 1) < realChoose (((r - 1 : ℕ) : ℝ)) (r - 1) := by
        refine (realChoose_strictMonoOn (r := r - 1) hrm1) ?_ ?_ ?_
        · rw [Set.mem_Ici, hcast]; linarith
        · rw [Set.mem_Ici, hcast]; linarith
        · rw [hcast]; linarith
      rw [hfx, realChoose_self hrm1] at h1
      linarith
    refine ⟨realChoose x r, ?_, ?_⟩
    · exact Set.mem_Ici.mpr (realChoose_nonneg hr1 hxmore)
    · unfold psi
      rw [invChoose_of_ge r hr1 hxmore]
      exact hfx
  · exact ((hasDerivAt_psi hr hzpos).continuousAt).continuousWithinAt

/-- Antitone increments of `psi r` on `[0, ∞)`. -/
lemma psi_increment_antitoneOn {r : ℕ} (hr : 2 ≤ r) {h : ℝ} (hh : 0 ≤ h) :
    AntitoneOn (fun z => psi r (by omega : 1 ≤ r) (z + h) - psi r (by omega : 1 ≤ r) z)
      (Set.Ici 0) := by
  have hr1 : 1 ≤ r := by omega
  have hcont : ContinuousOn
      (fun z => psi r hr1 (z + h) - psi r hr1 z) (Set.Ici 0) := by
    have h1 : ContinuousOn (fun z => psi r hr1 (z + h)) (Set.Ici 0) :=
      (psi_continuousOn hr).comp (continuous_add_const h).continuousOn
        (fun z hz => Set.mem_Ici.mpr (by
          have := Set.mem_Ici.mp hz; linarith))
    exact h1.sub (psi_continuousOn hr)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
  · intro z hz
    rw [interior_Ici] at hz
    have hzpos : 0 < z := hz
    have hzh : 0 < z + h := by linarith
    have hderiv1 : HasDerivAt (fun z => psi r hr1 (z + h))
        (rho r (invChoose r hr1 (z + h))) z := by
      have hcomp := (hasDerivAt_psi hr hzh).comp z ((hasDerivAt_id z).add_const h)
      simpa [Function.comp_def] using hcomp
    have hderiv2 : HasDerivAt (fun z => psi r hr1 z)
        (rho r (invChoose r hr1 z)) z := by
      simpa [Function.comp_def] using hasDerivAt_psi hr hzpos
    exact (hderiv1.sub hderiv2).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hzpos : 0 < z := hz
    have hzh : 0 < z + h := by linarith
    have hderiv1 : HasDerivAt (fun z => psi r hr1 (z + h))
        (rho r (invChoose r hr1 (z + h))) z := by
      have hcomp := (hasDerivAt_psi hr hzh).comp z ((hasDerivAt_id z).add_const h)
      simpa [Function.comp_def] using hcomp
    have hderiv2 : HasDerivAt (fun z => psi r hr1 z)
        (rho r (invChoose r hr1 z)) z := by
      simpa [Function.comp_def] using hasDerivAt_psi hr hzpos
    have hsub : HasDerivAt (fun z => psi r hr1 (z + h) - psi r hr1 z)
        (rho r (invChoose r hr1 (z + h)) - rho r (invChoose r hr1 z)) z := by
      convert hderiv1.sub hderiv2 using 1
    rw [hsub.deriv]
    have hanti := rho_antitoneOn hr (invChoose_gt_of_pos hr1 hzpos)
      (invChoose_gt_of_pos hr1 hzh) (invChoose_mono r hr1 (by linarith : z ≤ z + h))
    exact sub_nonpos.mpr hanti

end MacaulayReal
