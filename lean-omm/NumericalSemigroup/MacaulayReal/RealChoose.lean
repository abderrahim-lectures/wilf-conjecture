import NumericalSemigroup.CondensedMacaulay

/-!
# Real binomial coefficient: Lemma 5.6 and basic identities

We develop the elementary real-variable facts about Eliahou's generalized
binomial coefficient
`realChoose x r = (∏ i < r, (x - i)) / r!`:

* continuity and derivative,
* strict monotonicity on `[r-1, ∞)` (Lemma 5.6),
* surjectivity onto `[0, ∞)` and the order equivalence (7),
* nonnegativity, Pascal's identity, and small values.

These are the analytic inputs for the condensed Macaulay deduction.
-/

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)

lemma realChoose_def (x : ℝ) (r : ℕ) :
    realChoose x r = (∏ i ∈ Finset.range r, (x - (i : ℝ))) / (Nat.factorial r : ℝ) := rfl

/-! ### Continuity -/

lemma continuous_realChoose (r : ℕ) : Continuous (fun x : ℝ => realChoose x r) := by
  unfold realChoose
  exact (continuous_finsetProd (Finset.range r)
    (fun i _ => continuous_id.sub continuous_const)).div_const _

/-! ### Derivative -/

lemma hasDerivAt_realChoose (x : ℝ) (r : ℕ) :
    HasDerivAt (fun y : ℝ => realChoose y r)
      ((∑ k ∈ Finset.range r,
          ∏ i ∈ (Finset.range r).erase k, (x - (i : ℝ))) / (Nat.factorial r : ℝ)) x := by
  have hprod : HasDerivAt (fun y : ℝ => ∏ i ∈ Finset.range r, (y - (i : ℝ)))
      (∑ k ∈ Finset.range r,
        (∏ i ∈ (Finset.range r).erase k, (x - (i : ℝ))) • (1 : ℝ)) x := by
    have h := HasDerivAt.finsetProd (u := Finset.range r)
      (f := fun (i : ℕ) => fun y : ℝ => y - (i : ℝ)) (f' := fun (_ : ℕ) => (1 : ℝ))
      (fun i _ => (hasDerivAt_id x).sub_const (i : ℝ))
    have hfun : (∏ i ∈ Finset.range r, (fun y : ℝ => y - (i : ℝ))) =
        (fun y : ℝ => ∏ i ∈ Finset.range r, (y - (i : ℝ))) := by
      funext y
      exact Finset.prod_apply y (Finset.range r) (fun i y => y - (i : ℝ))
    rw [hfun] at h
    simpa [smul_eq_mul] using h
  have h := hprod.div_const (Nat.factorial r : ℝ)
  simpa [realChoose, smul_eq_mul] using h

lemma deriv_realChoose_eq (x : ℝ) (r : ℕ) :
    deriv (fun y : ℝ => realChoose y r) x =
      (∑ k ∈ Finset.range r,
          ∏ i ∈ (Finset.range r).erase k, (x - (i : ℝ))) / (Nat.factorial r : ℝ) :=
  (hasDerivAt_realChoose x r).deriv

/-- On `(r-1, ∞)` the derivative of `realChoose · r` is strictly positive. -/
lemma deriv_realChoose_pos {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    0 < deriv (fun y : ℝ => realChoose y r) x := by
  rw [deriv_realChoose_eq]
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
  refine div_pos ?_ hfac
  have hnonempty : (Finset.range r).Nonempty := by
    refine ⟨0, Finset.mem_range.mpr ?_⟩
    omega
  refine Finset.sum_pos (fun k hk => ?_) hnonempty
  refine Finset.prod_pos (fun i hi => ?_)
  have hir : i < r := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hile : (i : ℝ) ≤ (r : ℝ) - 1 := by
    have : i ≤ r - 1 := Nat.le_sub_one_of_lt hir
    exact_mod_cast this
  linarith

/-- Lemma 5.6 (monotonicity): `x ↦ realChoose x r` is strictly increasing on
`[r-1, ∞)` for `r ≥ 1`. -/
theorem realChoose_strictMonoOn {r : ℕ} (hr : 1 ≤ r) :
    StrictMonoOn (fun x : ℝ => realChoose x r) (Set.Ici ((r : ℝ) - 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_realChoose r).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_realChoose_pos hr hx

/-- Lemma 5.6 (monotonicity, weak form). -/
theorem realChoose_monoOn {r : ℕ} (hr : 1 ≤ r) :
    MonotoneOn (fun x : ℝ => realChoose x r) (Set.Ici ((r : ℝ) - 1)) :=
  (realChoose_strictMonoOn hr).monotoneOn

/-! ### Values at the origin and nonnegativity -/

lemma realChoose_nat_sub_one_self {r : ℕ} (hr : 1 ≤ r) :
    realChoose ((r : ℝ) - 1) r = 0 := by
  rw [realChoose_def]
  have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (Nat.sub_lt hr (by decide))
  have hzero : (((r : ℝ) - 1) - ((r - 1 : ℕ) : ℝ)) = 0 := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]; norm_num
    rw [hcast]; ring
  rw [Finset.prod_eq_zero hmem hzero, zero_div]

lemma realChoose_nonneg {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 ≤ x) :
    0 ≤ realChoose x r := by
  rw [realChoose_def]
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
  refine div_nonneg ?_ hfac.le
  refine Finset.prod_nonneg (fun i hi => ?_)
  have hir : i < r := Finset.mem_range.mp hi
  have hile : (i : ℝ) ≤ (r : ℝ) - 1 := by
    have : i ≤ r - 1 := Nat.le_sub_one_of_lt hir
    exact_mod_cast this
  linarith

lemma realChoose_pos {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    0 < realChoose x r := by
  rw [realChoose_def]
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
  refine div_pos ?_ hfac
  refine Finset.prod_pos (fun i hi => ?_)
  have hir : i < r := Finset.mem_range.mp hi
  have hile : (i : ℝ) ≤ (r : ℝ) - 1 := by
    have : i ≤ r - 1 := Nat.le_sub_one_of_lt hir
    exact_mod_cast this
  linarith

/-! ### Divergence at infinity and surjectivity -/

/-- Eventual lower bound `realChoose x r ≥ c * x^r` with `c > 0`. -/
lemma eventually_le_realChoose {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x → c * x ^ r ≤ realChoose x r := by
  refine ⟨(1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ), by positivity, ?_⟩
  refine ⟨max (2 * ((r : ℝ) - 1)) 2, fun x hx => ?_⟩
  have hx1 : 2 * ((r : ℝ) - 1) ≤ x := (le_max_left _ _).trans hx
  have hx2 : (2 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  rw [realChoose_def]
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
  have hprod : (x / 2) ^ r ≤ ∏ i ∈ Finset.range r, (x - (i : ℝ)) := by
    have hxhalf : 0 ≤ x / 2 := by positivity
    calc (x / 2) ^ r = ∏ _i ∈ Finset.range r, (x / 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range r, (x - (i : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i hi => hxhalf) (fun i hi => ?_)
          have hir : i < r := Finset.mem_range.mp hi
          have hile : (i : ℝ) ≤ (r : ℝ) - 1 := by
            have : i ≤ r - 1 := Nat.le_sub_one_of_lt hir
            exact_mod_cast this
          linarith
  have hcx : (1 / 2 : ℝ) ^ r / (Nat.factorial r : ℝ) * x ^ r
      = (x / 2) ^ r / (Nat.factorial r : ℝ) := by
    have h2 : (1 / 2 : ℝ) ^ r = (2 ^ r)⁻¹ := by rw [div_pow]; simp
    rw [h2, div_pow, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hcx]
  exact div_le_div_of_nonneg_right hprod hfac.le

lemma tendsto_realChoose_atTop {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun x : ℝ => realChoose x r) Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, X0, hX0⟩ := eventually_le_realChoose hr
  have hpow : Filter.Tendsto (fun x : ℝ => x ^ r) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (n := r) (by omega)
  have hcT : Filter.Tendsto (fun x : ℝ => c * x ^ r) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc hpow
  rw [Filter.tendsto_atTop_atTop] at hcT ⊢
  intro b
  obtain ⟨X1, hX1⟩ := hcT b
  exact ⟨max X0 X1, fun x hx => (hX1 x ((le_max_right _ _).trans hx)).trans
    (hX0 x ((le_max_left _ _).trans hx))⟩

/-- Lemma 5.6 (surjectivity): `x ↦ realChoose x r` maps `[r-1, ∞)` onto `[0, ∞)`. -/
theorem realChoose_surjOn {r : ℕ} (hr : 1 ≤ r) :
    Set.SurjOn (fun x : ℝ => realChoose x r) (Set.Ici ((r : ℝ) - 1)) (Set.Ici 0) := by
  intro y hy
  have h := intermediate_value_Ici (a := (r : ℝ) - 1)
    (f := fun x : ℝ => realChoose x r)
    (continuous_realChoose r).continuousOn (tendsto_realChoose_atTop hr)
  have hy' : y ∈ Set.Ici (realChoose ((r : ℝ) - 1) r) := by
    rw [realChoose_nat_sub_one_self hr]
    exact hy
  obtain ⟨x, hx, hfx⟩ := h hy'
  exact ⟨x, hx, hfx⟩

/-- Lemma 5.6 combined: existence and uniqueness of the real binomial parameter. -/
theorem realChoose_existsUnique {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, (r : ℝ) - 1 ≤ x ∧ realChoose x r = y := by
  obtain ⟨x, hx, hfx⟩ := realChoose_surjOn hr (Set.mem_Ici.mpr hy)
  refine ⟨x, ⟨hx, hfx⟩, ?_⟩
  rintro x' ⟨hx', hfx'⟩
  have heq : realChoose x' r = realChoose x r := hfx'.trans hfx.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt2 : realChoose x' r < realChoose x r := realChoose_strictMonoOn hr hx' hx hlt
    rw [heq] at hlt2
    exact lt_irrefl _ hlt2
  · have hgt2 : realChoose x r < realChoose x' r := realChoose_strictMonoOn hr hx hx' hgt
    rw [heq] at hgt2
    exact lt_irrefl _ hgt2

/-! ### Order equivalence -/

theorem realChoose_lt_iff {r : ℕ} (hr : 1 ≤ r) {u v : ℝ}
    (hu : (r : ℝ) - 1 ≤ u) (hv : (r : ℝ) - 1 ≤ v) :
    u < v ↔ realChoose u r < realChoose v r := by
  constructor
  · intro h
    exact realChoose_strictMonoOn hr hu hv h
  · intro h
    by_contra hn
    push_neg at hn
    rcases hn.eq_or_lt with rfl | hlt
    · exact lt_irrefl _ h
    · exact absurd (realChoose_strictMonoOn hr hv hu hlt) (not_lt.mpr h.le)

theorem realChoose_le_iff {r : ℕ} (hr : 1 ≤ r) {u v : ℝ}
    (hu : (r : ℝ) - 1 ≤ u) (hv : (r : ℝ) - 1 ≤ v) :
    realChoose u r ≤ realChoose v r ↔ u ≤ v := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    exact absurd (realChoose_strictMonoOn hr hv hu hn) (not_lt.mpr h)
  · intro h
    rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (realChoose_strictMonoOn hr hu hv hlt).le

end MacaulayReal

namespace MacaulayReal
open GeneralQ4Infrastructure (realChoose)

/-! ### Pascal identity and ratio -/

/-- Pascal's identity for the generalized binomial coefficient. -/
lemma realChoose_pascal (x : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    realChoose (x + 1) r = realChoose x r + realChoose x (r - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  subst hm
  have hrm : m + 1 - 1 = m := by omega
  rw [hrm]
  have hP : ∏ i ∈ Finset.range (m + 1), (x + 1 - (i : ℝ)) =
      (x + 1) * ∏ i ∈ Finset.range m, (x - (i : ℝ)) := by
    rw [Finset.prod_range_succ']
    have h : ∏ k ∈ Finset.range m, (x + 1 - ((k + 1 : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range m, (x - (k : ℝ)) := by
      refine Finset.prod_congr rfl (fun k _ => ?_)
      push_cast
      ring
    rw [h]
    simp only [Nat.cast_zero, sub_zero]
    ring
  have hQ : ∏ i ∈ Finset.range (m + 1), (x - (i : ℝ)) =
      (∏ i ∈ Finset.range m, (x - (i : ℝ))) * (x - (m : ℝ)) := by
    rw [Finset.prod_range_succ]
  rw [realChoose_def, realChoose_def, realChoose_def, hP, hQ]
  have hfac : ((Nat.factorial (m + 1) : ℕ) : ℝ) =
      ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The ratio `C(x,r)/C(x,r-1) = (x-r+1)/r` on the region `x > r-1`. -/
lemma realChoose_ratio {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) - 1 < x) :
    realChoose x r = (x - ((r : ℝ) - 1)) / (r : ℝ) * realChoose x (r - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  subst hm
  have hrm : m + 1 - 1 = m := by omega
  rw [hrm]
  rw [realChoose_def, realChoose_def]
  rw [Finset.prod_range_succ]
  have hfac : ((Nat.factorial (m + 1) : ℕ) : ℝ) =
      ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end MacaulayReal
