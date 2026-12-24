import NumericalSemigroup.MacaulayReal.Boundary

/-!
# Lemma 5.7 and Proposition 5.8 (Eliahou 2018)

* `lovasz_binomial_ineq`: Lovász's real-binomial inequality (Lemma 5.7).
* `prop_5_8`: the Pascal consequence used in the proof of Theorem 5.9.
-/

set_option maxHeartbeats 1000000

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)

/-- Lemma 5.7 (Lovász).  If `r ≥ 2`, `u ≥ v ≥ w`, `v ≥ r-1`, `w ≥ r-2` and
`C(u,r) = C(v,r) + C(w,r-1)`, then `C(u,r-1) ≤ C(v,r-1) + C(w,r-2)`. -/
theorem lovasz_binomial_ineq {r : ℕ} (hr : 2 ≤ r) {u v w : ℝ}
    (huv : v ≤ u) (hvw : w ≤ v) (hv : (r : ℝ) - 1 ≤ v)
    (hw : (r : ℝ) - 2 ≤ w)
    (heq : realChoose u r = realChoose v r + realChoose w (r - 1)) :
    realChoose u (r - 1) ≤ realChoose v (r - 1) + realChoose w (r - 2) := by
  have hr1 : 1 ≤ r := by omega
  have hrm1 : 1 ≤ r - 1 := by omega
  have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
  have hu : (r : ℝ) - 1 ≤ u := le_trans hv huv
  -- nonnegativity of F(w)
  have hFw_nonneg : 0 ≤ realChoose w (r - 1) := by
    refine realChoose_nonneg hrm1 ?_
    rw [hcast1]; linarith
  -- u₀ : root of G(u₀) = F(w)
  set u0 : ℝ := invChoose r hr1 (realChoose w (r - 1)) with hu0def
  have hu0_ge : (r : ℝ) - 1 ≤ u0 := invChoose_ge r hr1 _
  have hu0_spec : realChoose u0 r = realChoose w (r - 1) := invChoose_spec r hr1 hFw_nonneg
  by_cases hwr : w ≤ (r : ℝ) - 1
  · -- boundary case: compare z2 = G(v) ≥ 0 with 0
    have hboundary : realChoose u0 (r - 1) - 1 ≤ realChoose w (r - 2) := by
      rcases eq_or_lt_of_le hr with rfl | hr3
      · -- r = 2
        have hu0_ge1 : (1 : ℝ) ≤ u0 := by
          have := hu0_ge; push_cast at this; linarith
        have hspec : realChoose u0 2 = realChoose w 1 := by
          have h21 : 2 - 1 = 1 := by norm_num
          rw [h21] at hu0_spec
          exact hu0_spec
        have hw0' : (0 : ℝ) ≤ w := by
          have := hw; push_cast at this; linarith
        have hw1' : w ≤ 1 := by
          have := hwr; push_cast at this; linarith
        exact boundary_ineq_r2 hu0_ge1 hspec hw0' hw1'
      · -- r ≥ 3
        exact boundary_ineq (by omega) hw hwr hu0_ge hu0_spec
    have hv0 : 0 ≤ realChoose v r := realChoose_nonneg hr1 hv
    have hh : 0 ≤ realChoose w (r - 1) := hFw_nonneg
    have hvIci : realChoose v r ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hv0
    have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hcomp := psi_increment_antitoneOn (r := r) hr (h := realChoose w (r - 1)) hh
      h0Ici hvIci hv0
    change psi r hr1 (realChoose v r + realChoose w (r - 1)) - psi r hr1 (realChoose v r) ≤
      psi r hr1 (0 + realChoose w (r - 1)) - psi r hr1 0 at hcomp
    have hzv : realChoose v r + realChoose w (r - 1) = realChoose u r := by rw [heq]
    have hL : psi r hr1 (realChoose v r + realChoose w (r - 1)) - psi r hr1 (realChoose v r) =
        realChoose u (r - 1) - realChoose v (r - 1) := by
      have h1 : invChoose r hr1 (realChoose v r + realChoose w (r - 1)) = u := by
        rw [hzv]; exact invChoose_of_ge r hr1 hu
      have h2 : invChoose r hr1 (realChoose v r) = v := invChoose_of_ge r hr1 hv
      simp only [psi, h1, h2]
    have hR : psi r hr1 (0 + realChoose w (r - 1)) - psi r hr1 0 =
        realChoose u0 (r - 1) - 1 := by
      have h1 : invChoose r hr1 (realChoose w (r - 1)) = u0 := rfl
      have h2 : invChoose r hr1 0 = (r : ℝ) - 1 := invChoose_zero r hr1
      have h3 : realChoose ((r : ℝ) - 1) (r - 1) = 1 := by
        rw [← hcast1]; exact realChoose_self hrm1
      simp only [psi, h1, h2, h3, zero_add]
    rw [hL, hR] at hcomp
    linarith
  · -- main case w > r-1
    have hwgt : (r : ℝ) - 1 < w := lt_of_not_ge hwr
    have hw1 : 0 < realChoose w r := realChoose_pos hr1 hwgt
    have hzv : realChoose w r ≤ realChoose v r := by
      exact (realChoose_le_iff hr1 hwgt.le hv).mpr hvw
    have hz1Ici : realChoose w r ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hw1.le
    have hz2Ici : realChoose v r ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_trans hw1.le hzv)
    have hcomp := psi_increment_antitoneOn (r := r) hr (h := realChoose w (r - 1)) hFw_nonneg
      hz1Ici hz2Ici hzv
    change psi r hr1 (realChoose v r + realChoose w (r - 1)) - psi r hr1 (realChoose v r) ≤
      psi r hr1 (realChoose w r + realChoose w (r - 1)) - psi r hr1 (realChoose w r) at hcomp
    have hL : psi r hr1 (realChoose v r + realChoose w (r - 1)) - psi r hr1 (realChoose v r) =
        realChoose u (r - 1) - realChoose v (r - 1) := by
      have h1 : invChoose r hr1 (realChoose v r + realChoose w (r - 1)) = u := by
        rw [show realChoose v r + realChoose w (r - 1) = realChoose u r by rw [heq]]
        exact invChoose_of_ge r hr1 hu
      have h2 : invChoose r hr1 (realChoose v r) = v := invChoose_of_ge r hr1 hv
      simp only [psi, h1, h2]
    have hR : psi r hr1 (realChoose w r + realChoose w (r - 1)) - psi r hr1 (realChoose w r) =
        realChoose w (r - 2) := by
      have hpG : realChoose (w + 1) r = realChoose w r + realChoose w (r - 1) :=
        realChoose_pascal w r hr1
      have h1 : invChoose r hr1 (realChoose w r + realChoose w (r - 1)) = w + 1 := by
        rw [← hpG]
        exact invChoose_of_ge r hr1 (by linarith)
      have h2 : invChoose r hr1 (realChoose w r) = w := invChoose_of_ge r hr1 hwgt.le
      have hpF : realChoose (w + 1) (r - 1) = realChoose w (r - 1) + realChoose w (r - 2) :=
        realChoose_pascal w (r - 1) hrm1
      simp only [psi, h1, h2]
      linarith
    rw [hL, hR] at hcomp
    linarith

/-- Proposition 5.8 of Eliahou (2018). -/
theorem prop_5_8 {r : ℕ} (hr : 1 ≤ r) {u v w : ℝ}
    (huv : v ≤ u) (hvw : w ≤ v) (hv : (r : ℝ) ≤ v) (hw : (r : ℝ) - 1 ≤ w)
    (heq : realChoose u r = realChoose v r + realChoose w (r - 1)) :
    realChoose (u + 1) (r + 1) ≥ realChoose (v + 1) (r + 1) + realChoose (w + 1) r := by
  have hr1 : 1 ≤ r + 1 := by omega
  have hcast_succ : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
  have hcast_succ2 : ((r + 1 : ℕ) : ℝ) - 2 = (r : ℝ) - 1 := by push_cast; ring
  have hu_ge : (r : ℝ) ≤ u := le_trans hv huv
  -- (8): C(u,r+1) ≥ C(v,r+1) + C(w,r)
  have h8 : realChoose v (r + 1) + realChoose w r ≤ realChoose u (r + 1) := by
    by_contra hlt
    push Not at hlt
    have hv_nonneg : 0 ≤ realChoose v (r + 1) := by
      refine realChoose_nonneg hr1 ?_
      rw [hcast_succ]; exact hv
    have hw_nonneg : 0 ≤ realChoose w r := realChoose_nonneg hr hw
    set T : ℝ := realChoose v (r + 1) + realChoose w r with hTdef
    have hT_nonneg : 0 ≤ T := add_nonneg hv_nonneg hw_nonneg
    set z : ℝ := invChoose (r + 1) hr1 T with hzdef
    have hz_ge : ((r + 1 : ℕ) : ℝ) - 1 ≤ z := invChoose_ge (r + 1) hr1 T
    have hz_ge' : (r : ℝ) ≤ z := by
      have h := hz_ge
      rw [hcast_succ] at h
      exact h
    have hz_spec : realChoose z (r + 1) = T := invChoose_spec (r + 1) hr1 hT_nonneg
    have hzu : u < z := by
      by_contra hn
      push Not at hn
      have hle : realChoose z (r + 1) ≤ realChoose u (r + 1) :=
        (realChoose_le_iff hr1 hz_ge (by rw [hcast_succ]; exact hu_ge)).mpr hn
      rw [hz_spec, hTdef] at hle
      linarith
    have hmain := lovasz_binomial_ineq (r := r + 1) (by omega) (u := z) (v := v) (w := w)
      (le_trans huv hzu.le) hvw (by rw [hcast_succ]; exact hv)
      (by rw [hcast_succ2]; exact hw)
      (by rw [hz_spec, hTdef, show r + 1 - 1 = r by omega])
    have hzr_le : realChoose z r ≤ realChoose u r := by
      have h1 : r + 1 - 1 = r := by omega
      have h2 : r + 1 - 2 = r - 1 := by omega
      rw [h1, h2] at hmain
      rw [← heq] at hmain
      exact hmain
    have hzu_strict : realChoose u r < realChoose z r := by
      refine (realChoose_strictMonoOn hr ?_ ?_ hzu)
      · rw [Set.mem_Ici]; linarith
      · rw [Set.mem_Ici]; linarith
    linarith
  -- add C(u,r) to both sides
  have hpu : realChoose (u + 1) (r + 1) = realChoose u (r + 1) + realChoose u r :=
    realChoose_pascal u (r + 1) hr1
  have hpv : realChoose (v + 1) (r + 1) = realChoose v (r + 1) + realChoose v r :=
    realChoose_pascal v (r + 1) hr1
  have hpw : realChoose (w + 1) r = realChoose w r + realChoose w (r - 1) :=
    realChoose_pascal w r hr
  rw [hpu, hpv, hpw, heq]
  linarith

end MacaulayReal
