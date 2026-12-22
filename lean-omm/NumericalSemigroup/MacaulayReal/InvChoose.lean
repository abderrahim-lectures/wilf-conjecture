import NumericalSemigroup.MacaulayReal.Ratio

/-!
# The real inverse of the binomial coefficient and its derivative

For `r ≥ 1`, `x ↦ realChoose x r` is a strictly increasing continuous bijection
from `[r-1, ∞)` onto `[0, ∞)`.  We define its inverse `invChoose r z` on `[0, ∞)`
(extended by `r-1` on the negative axis), prove it is monotone, continuous at
positive arguments and differentiable there, with derivative `1 / G'(invChoose z)`.
-/

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)

lemma realChoose_self {r : ℕ} (hr : 1 ≤ r) : realChoose (r : ℝ) r = 1 := by
  rw [realChoose_def]
  have hprod : ∏ i ∈ Finset.range r, ((r : ℝ) - (i : ℝ)) = (Nat.factorial r : ℝ) := by
    have h1 : ∏ i ∈ Finset.range r, ((r : ℝ) - (i : ℝ))
        = ((∏ i ∈ Finset.range r, (r - i)) : ℕ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hir : i ≤ r := le_of_lt (Finset.mem_range.mp hi)
      rw [Nat.cast_sub hir]
    rw [h1, ← Nat.descFactorial_eq_prod_range r r,
      Nat.descFactorial_eq_factorial_mul_choose]
    simp
  rw [hprod]
  have hfac : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  field_simp

/-- The inverse of `x ↦ realChoose x r` on `[0, ∞)`, extended by `r - 1` on `(-∞, 0)`. -/
noncomputable def invChoose (r : ℕ) (hr : 1 ≤ r) (z : ℝ) : ℝ :=
  if h : 0 ≤ z then Classical.choose (realChoose_existsUnique hr h) else (r : ℝ) - 1

lemma invChoose_ge (r : ℕ) (hr : 1 ≤ r) (z : ℝ) : (r : ℝ) - 1 ≤ invChoose r hr z := by
  unfold invChoose
  split_ifs with h
  · exact (Classical.choose_spec (realChoose_existsUnique hr h)).1.1
  · exact le_rfl

lemma invChoose_spec (r : ℕ) (hr : 1 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    realChoose (invChoose r hr z) r = z := by
  unfold invChoose
  rw [dif_pos hz]
  exact (Classical.choose_spec (realChoose_existsUnique hr hz)).1.2

lemma invChoose_of_ge (r : ℕ) (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 ≤ x) :
    invChoose r hr (realChoose x r) = x := by
  have hz : 0 ≤ realChoose x r := realChoose_nonneg hr hx
  have hspec := invChoose_spec r hr hz
  have hge := invChoose_ge r hr (realChoose x r)
  exact (realChoose_strictMonoOn hr).injOn hge hx hspec

lemma invChoose_zero (r : ℕ) (hr : 1 ≤ r) :
    invChoose r hr 0 = (r : ℝ) - 1 := by
  have h : invChoose r hr (realChoose ((r : ℝ) - 1) r) = (r : ℝ) - 1 :=
    invChoose_of_ge r hr le_rfl
  rwa [realChoose_nat_sub_one_self hr] at h

lemma invChoose_mono (r : ℕ) (hr : 1 ≤ r) : Monotone (invChoose r hr) := by
  intro z1 z2 h12
  by_cases hz1 : 0 ≤ z1
  · have hz2 : 0 ≤ z2 := le_trans hz1 h12
    have hge1 := invChoose_ge r hr z1
    have hge2 := invChoose_ge r hr z2
    have hs1 := invChoose_spec r hr hz1
    have hs2 := invChoose_spec r hr hz2
    have hle : realChoose (invChoose r hr z1) r ≤ realChoose (invChoose r hr z2) r := by
      rw [hs1, hs2]; exact h12
    exact (realChoose_le_iff hr hge1 hge2).mp hle
  · have hz1' : z1 < 0 := lt_of_not_ge hz1
    unfold invChoose
    rw [dif_neg hz1]
    by_cases hz2 : 0 ≤ z2
    · rw [dif_pos hz2]
      exact (Classical.choose_spec (realChoose_existsUnique hr hz2)).1.1
    · rw [dif_neg hz2]

lemma invChoose_strictMonoOn (r : ℕ) (hr : 1 ≤ r) :
    StrictMonoOn (invChoose r hr) (Set.Ici 0) := by
  intro z1 hz1 z2 hz2 hlt
  have hge1 := invChoose_ge r hr z1
  have hge2 := invChoose_ge r hr z2
  have hs1 := invChoose_spec r hr hz1
  have hs2 := invChoose_spec r hr hz2
  have hlt' : realChoose (invChoose r hr z1) r < realChoose (invChoose r hr z2) r := by
    rw [hs1, hs2]; exact hlt
  exact (realChoose_lt_iff hr hge1 hge2).mpr hlt'

/-- `invChoose r` is strictly monotone on `[0, ∞)`. -/
lemma invChoose_gt_of_pos {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z) :
    (r : ℝ) - 1 < invChoose r hr z := by
  have hge := invChoose_ge r hr z
  have hspec := invChoose_spec r hr hz.le
  have h0 := realChoose_nat_sub_one_self hr
  have hlt : realChoose ((r : ℝ) - 1) r < realChoose (invChoose r hr z) r := by
    rw [h0, hspec]; exact hz
  exact (realChoose_lt_iff hr le_rfl hge).mpr hlt

/-- Continuity of `invChoose r` at positive arguments. -/
lemma continuousAt_invChoose {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z) :
    ContinuousAt (invChoose r hr) z := by
  have hmono : MonotoneOn (invChoose r hr) Set.univ :=
    fun a _ b _ h => invChoose_mono r hr h
  refine continuousAt_of_monotoneOn_of_exists_between hmono Filter.univ_mem ?_ ?_
  · intro b hb
    have hzgt := invChoose_gt_of_pos hr hz
    have hbz : b < invChoose r hr z := hb
    have hge := invChoose_ge r hr z
    set x : ℝ := (max b ((r : ℝ) - 1) + invChoose r hr z) / 2 with hxdef
    have hxgt : b < x := by
      rw [hxdef]
      have : b ≤ max b ((r : ℝ) - 1) := le_max_left _ _
      linarith
    have hxlt : x < invChoose r hr z := by
      rw [hxdef]
      have : max b ((r : ℝ) - 1) < invChoose r hr z := max_lt hbz hzgt
      linarith
    have hxge : (r : ℝ) - 1 ≤ x := by
      rw [hxdef]
      have : (r : ℝ) - 1 ≤ max b ((r : ℝ) - 1) := le_max_right _ _
      linarith
    exact ⟨realChoose x r, Set.mem_univ _, by
      rw [invChoose_of_ge r hr hxge]; exact ⟨hxgt, hxlt⟩⟩
  · intro b hb
    have hbz : invChoose r hr z < b := hb
    have hge := invChoose_ge r hr z
    set x : ℝ := (invChoose r hr z + b) / 2 with hxdef
    have hxgt : invChoose r hr z < x := by rw [hxdef]; linarith
    have hxlt : x < b := by rw [hxdef]; linarith
    have hxge : (r : ℝ) - 1 ≤ x := le_trans hge hxgt.le
    exact ⟨realChoose x r, Set.mem_univ _, by
      rw [invChoose_of_ge r hr hxge]; exact ⟨hxgt, hxlt⟩⟩

/-- Derivative of `invChoose r` at `z > 0`. -/
lemma hasDerivAt_invChoose {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (invChoose r hr)
      (1 / deriv (fun y : ℝ => realChoose y r) (invChoose r hr z)) z := by
  have hgt := invChoose_gt_of_pos hr hz
  have hF := hasDerivAt_realChoose (invChoose r hr z) r
  have hne : (∑ k ∈ Finset.range r,
      ∏ i ∈ (Finset.range r).erase k, (invChoose r hr z - (i : ℝ))) /
      (Nat.factorial r : ℝ) ≠ 0 := by
    rw [← deriv_realChoose_eq]
    exact (deriv_realChoose_pos hr hgt).ne'
  have hcont := continuousAt_invChoose hr hz
  have hev : ∀ᶠ y in nhds z,
      (fun y : ℝ => realChoose y r) (invChoose r hr y) = y := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact invChoose_spec r hr hy.le
  have h := HasDerivAt.of_local_left_inverse hcont hF hne hev
  simpa [one_div, deriv_realChoose_eq] using h

end MacaulayReal
