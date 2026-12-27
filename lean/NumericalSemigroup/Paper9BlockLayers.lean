import NumericalSemigroup.Paper9Mixed

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9
namespace BlockData

variable (D : BlockData)

/-! ## Generated sums and their levels -/

/-- Every unordered sum from the level-one block belongs to the carrier. -/
lemma mem_of_sumSetN_A {n x : ℕ} (hx : x ∈ sumSetN D.A n) : x ∈ D.NS := by
  rw [mem_sumSetN_iff] at hx
  rcases hx with ⟨u, hu, _hcard, rfl⟩
  have h := D.mem_of_rep (k := 0) (u := u) (v := 0) hu (by simp)
  simpa using h

/-- Every unordered sum from the level-two block belongs to the carrier. -/
lemma mem_of_sumSetN_B {n x : ℕ} (hx : x ∈ sumSetN D.B n) : x ∈ D.NS := by
  rw [mem_sumSetN_iff] at hx
  rcases hx with ⟨v, hv, _hcard, rfl⟩
  have h := D.mem_of_rep (k := 0) (u := 0) (v := v) (by simp) hv
  simpa using h

/-- Every cross sum belongs to the carrier. -/
lemma mem_of_sumPairSet {x : ℕ} (hx : x ∈ sumPairSet D.A D.B) : x ∈ D.NS := by
  rw [mem_sumPairSet_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have h := D.mem_of_rep (k := 0) (u := ({a} : Multiset ℕ))
    (v := ({b} : Multiset ℕ)) (by simpa) (by simpa)
  simpa [Multiset.sum_cons] using h

/-- The level-one block lies in `I_1 = [m,2m)`. -/
lemma A_inLevel_one {x : ℕ} (hx : x ∈ D.A) : D.NS.inLevel 1 x := by
  unfold NS.inLevel
  rw [D.mult_eq, D.rho_eq]
  simp only [Nat.sub_zero, one_mul]
  constructor <;> nlinarith [D.hA_low x hx, D.hA_high x hx]

/-- The level-two block lies in `I_2 = [2m,3m)`. -/
lemma B_inLevel_two {x : ℕ} (hx : x ∈ D.B) : D.NS.inLevel 2 x := by
  unfold NS.inLevel
  rw [D.mult_eq, D.rho_eq]
  simp only [Nat.sub_zero]
  constructor <;> nlinarith [D.hB_low x hx, D.hB_high x hx]

/-- Two-sums from `A` lie in `I_3 = [3m,4m)`. -/
lemma sum2_A_inLevel_three {x : ℕ} (hx : x ∈ sumSetN D.A 2) :
    D.NS.inLevel 3 x := by
  unfold NS.inLevel
  rw [D.mult_eq, D.rho_eq]
  simp only [Nat.sub_zero]
  have h := D.sum2_A_bounds hx
  constructor <;> nlinarith

/-- Three-sums from `A` lie in `I_4 = [4m,5m)`. -/
lemma sum3_A_inLevel_four {x : ℕ} (hx : x ∈ sumSetN D.A 3) :
    D.NS.inLevel 4 x := by
  unfold NS.inLevel
  rw [D.mult_eq, D.rho_eq]
  simp only [Nat.sub_zero]
  have h := D.sum3_A_bounds hx
  constructor <;> nlinarith

/-- Cross sums lie in `I_4 = [4m,5m)`. -/
lemma sumPair_inLevel_four {x : ℕ} (hx : x ∈ sumPairSet D.A D.B) :
    D.NS.inLevel 4 x := by
  unfold NS.inLevel
  rw [D.mult_eq, D.rho_eq]
  simp only [Nat.sub_zero]
  have h := D.sumPair_bounds hx
  constructor <;> nlinarith

/-- Two-sums from `B` lie in `I_4 = [4m,5m)`. -/
lemma sum2_B_inLevel_four {x : ℕ} (hx : x ∈ sumSetN D.B 2) :
    D.NS.inLevel 4 x := by
  unfold NS.inLevel
  rw [D.mult_eq, D.rho_eq]
  simp only [Nat.sub_zero]
  have h := D.sum2_B_bounds hx
  constructor <;> nlinarith

/-! ## Apéry membership of the generator blocks -/

/-- A primitive element different from the multiplicity is Apéry. -/
lemma isApery_of_primitive_ne_m {x : ℕ} (hx : D.NS.IsPrimitive x)
    (hne : x ≠ D.m) : D.NS.IsApery x := by
  have hm_le : D.NS.mult ≤ x := D.NS.mult_le hx.1 hx.2.1
  rw [D.mult_eq] at hm_le
  have hgt : D.m < x := lt_of_le_of_ne hm_le (Ne.symm hne)
  refine ⟨hx.1, Or.inr ?_⟩
  intro hsub
  have hpos_sub : 0 < x - D.m := Nat.sub_pos_of_lt hgt
  have hsub' : x - D.m ∈ D.NS := by simpa only [D.mult_eq] using hsub
  exact hx.2.2 D.m (x - D.m) D.mem_of_m hsub' D.hm_pos hpos_sub
    (Nat.add_sub_of_le hm_le).symm

/-- An element of `A` is not the multiplicity. -/
lemma A_ne_m {x : ℕ} (hx : x ∈ D.A) : x ≠ D.m := by
  intro h
  subst x
  have hlow := D.hA_low D.m hx
  have hm := D.hm
  nlinarith

/-- An element of `B` is not the multiplicity. -/
lemma B_ne_m {x : ℕ} (hx : x ∈ D.B) : x ≠ D.m := by
  intro h
  subst x
  have hlow := D.hB_low D.m hx
  have hm := D.hm
  nlinarith

/-- Every element of `A` is Apéry. -/
lemma A_isApery {x : ℕ} (hx : x ∈ D.A) : D.NS.IsApery x :=
  D.isApery_of_primitive_ne_m (D.A_isPrimitive hx) (D.A_ne_m hx)

/-- Every element of `B` is Apéry. -/
lemma B_isApery {x : ℕ} (hx : x ∈ D.B) : D.NS.IsApery x :=
  D.isApery_of_primitive_ne_m (D.B_isPrimitive hx) (D.B_ne_m hx)

/-- Adding the multiplicity destroys Apéry membership. -/
lemma not_apery_of_m_add {x y : ℕ} (hy : y ∈ D.NS) (hxy : x = D.m + y) :
    x ∉ D.NS.apery := by
  intro hx
  have hAp : D.NS.IsApery (D.m + y) := by
    rw [← hxy]
    exact (D.NS.mem_apery).1 hx
  have hmAp : D.NS.IsApery D.m := isApery_of_add_left D.mem_of_m hy hAp
  have hmAp' : D.NS.IsApery D.NS.mult := by simpa only [D.mult_eq] using hmAp
  exact Section5.not_isApery_mult D.NS hmAp'

/-! ## Classification below the conductor -/

/-- Every Apéry element below `4m` is zero, an element of `A`, an element of
`B`, or an unordered two-sum from `A`. -/
lemma apery_lt_four_classify {x : ℕ} (hx : x ∈ D.NS.apery)
    (hxlt : x < 4 * D.m) : x = 0 ∨ x ∈ D.A ∨ x ∈ D.B ∨ x ∈ sumSetN D.A 2 := by
  have hxS : x ∈ D.NS := ((D.NS.mem_apery).1 hx).1
  rcases D.rep_of_mem_lt_four hxS hxlt with ⟨k, u, v, hu, hv, heq⟩
  have hclass := block_carrier_classify_lt_four D.hm_pos D.hA_low D.hB_low
    hu hv heq hxlt
  rcases hclass with ⟨k', hk', hne⟩ | ⟨k', a, hk', ha, hne⟩ |
    ⟨k', b, hk', hb, hne⟩ | ⟨z, hz, hne⟩
  · by_cases hk0 : k' = 0
    · left
      rw [hne, hk0]
      simp
    · exfalso
      have hk1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
      have hzS : (k' - 1) * D.m ∈ D.NS := by
        have h := D.mem_of_rep (k := k' - 1) (u := 0) (v := 0) (by simp) (by simp)
        simpa using h
      have hxeq : x = D.m + (k' - 1) * D.m := by
        have hk : k' = (k' - 1) + 1 := by omega
        calc
          x = k' * D.m := hne
          _ = ((k' - 1) + 1) * D.m := congrArg (fun t : ℕ => t * D.m) hk
          _ = D.m + (k' - 1) * D.m := by ring
      exact D.not_apery_of_m_add hzS hxeq hx
  · by_cases hk0 : k' = 0
    · right; left
      rw [hne, hk0]
      simpa using ha
    · exfalso
      have hk1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
      have hzS : (k' - 1) * D.m + a ∈ D.NS := by
        have h := D.mem_of_rep (k := k' - 1) (u := ({a} : Multiset ℕ)) (v := 0)
          (by simpa) (by simp)
        simpa using h
      have hxeq : x = D.m + ((k' - 1) * D.m + a) := by
        have hk : k' = (k' - 1) + 1 := by omega
        calc
          x = k' * D.m + a := hne
          _ = ((k' - 1) + 1) * D.m + a := congrArg (fun t : ℕ => t * D.m + a) hk
          _ = D.m + ((k' - 1) * D.m + a) := by ring
      exact D.not_apery_of_m_add hzS hxeq hx
  · by_cases hk0 : k' = 0
    · right; right; left
      rw [hne, hk0]
      simpa using hb
    · exfalso
      have hk1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
      have hzS : (k' - 1) * D.m + b ∈ D.NS := by
        have h := D.mem_of_rep (k := k' - 1) (u := 0) (v := ({b} : Multiset ℕ))
          (by simp) (by simpa)
        simpa using h
      have hxeq : x = D.m + ((k' - 1) * D.m + b) := by
        have hk : k' = (k' - 1) + 1 := by omega
        calc
          x = k' * D.m + b := hne
          _ = ((k' - 1) + 1) * D.m + b := congrArg (fun t : ℕ => t * D.m + b) hk
          _ = D.m + ((k' - 1) * D.m + b) := by ring
      exact D.not_apery_of_m_add hzS hxeq hx
  · right; right; right
    rw [hne]
    exact hz

end BlockData
end Paper9
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper9
namespace BlockData

variable (D : BlockData)

/-! ## Apéry membership of two-sums from `A` -/

/-- Every two-sum from `A` is Apéry: after subtracting `m`, none of the
six possible carrier forms below `3m` has the required interval. -/
lemma sum2_A_isApery {x : ℕ} (hx : x ∈ sumSetN D.A 2) : D.NS.IsApery x := by
  have hxS : x ∈ D.NS := D.mem_of_sumSetN_A hx
  refine ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hsub' : x - D.m ∈ D.NS := by simpa only [D.mult_eq] using hsub
  have hb := D.sum2_A_bounds hx
  have hm := D.hm
  have hm_le : D.m ≤ x := by nlinarith
  have hsub_lt : x - D.m < 3 * D.m := by
    have heq : x - D.m + D.m = x := Nat.sub_add_cancel hm_le
    nlinarith
  have hsub_eq : x - D.m + D.m = x := Nat.sub_add_cancel hm_le
  rcases D.mem_lt_three_m_classify hsub' hsub_lt with h0 | h1 | h2 | ha |
    ⟨a, ha, hma⟩ | hbB
  · rw [h0] at hsub_eq
    nlinarith
  · rw [h1] at hsub_eq
    nlinarith
  · rw [h2] at hsub_eq
    nlinarith
  · have ha_low := D.hA_low (x - D.m) ha
    have ha_high := D.hA_high (x - D.m) ha
    nlinarith
  · have ha_low := D.hA_low _ ha
    have ha_high := D.hA_high _ ha
    rw [hma] at hsub_eq
    nlinarith
  · have hb_low := D.hB_low (x - D.m) hbB
    have hb_high := D.hB_high (x - D.m) hbB
    nlinarith

/-! ## Apéry membership of the three top groups -/

/-- Every three-sum from `A` is Apéry. -/
lemma sum3_A_isApery {x : ℕ} (hx : x ∈ sumSetN D.A 3) : D.NS.IsApery x := by
  have hxS : x ∈ D.NS := D.mem_of_sumSetN_A hx
  refine ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hsub' : x - D.m ∈ D.NS := by simpa only [D.mult_eq] using hsub
  have hb := D.sum3_A_bounds hx
  have hm := D.hm
  have hm_le : D.m ≤ x := by nlinarith
  have hsub_eq : x - D.m + D.m = x := Nat.sub_add_cancel hm_le
  have hsub_lt : x - D.m < 4 * D.m := by nlinarith
  rcases D.rep_of_mem_lt_four hsub' hsub_lt with ⟨k, u, v, hu, hv, heq⟩
  have hclass := block_carrier_classify_lt_four D.hm_pos D.hA_low D.hB_low
    hu hv heq hsub_lt
  rcases hclass with ⟨k', hk', hne⟩ | ⟨k', a, hk', ha, hne⟩ |
    ⟨k', b, hk', hb, hne⟩ | ⟨z, hz, hne⟩
  · rw [hne] at hsub_eq
    have hkscale : 100 * (k' * D.m) ≤ 300 * D.m := by nlinarith
    nlinarith
  · rw [hne] at hsub_eq
    have ha_low := D.hA_low a ha
    have ha_high := D.hA_high a ha
    have hk_cases : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> nlinarith
  · rw [hne] at hsub_eq
    have hb_low := D.hB_low b hb
    have hb_high := D.hB_high b hb
    have hk_cases : k' = 0 ∨ k' = 1 := by omega
    rcases hk_cases with rfl | rfl <;> nlinarith
  · have hz_bounds := D.sum2_A_bounds hz
    rw [hne] at hsub_eq
    nlinarith

/-- Every cross sum is Apéry; the only nearby excluded interval is the
`2A`-interval, whose lower endpoint `3.04m` exceeds `3.02m`. -/
lemma sumPair_isApery {x : ℕ} (hx : x ∈ sumPairSet D.A D.B) : D.NS.IsApery x := by
  have hxS : x ∈ D.NS := D.mem_of_sumPairSet hx
  refine ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hsub' : x - D.m ∈ D.NS := by simpa only [D.mult_eq] using hsub
  have hb := D.sumPair_bounds hx
  have hm := D.hm
  have hm_le : D.m ≤ x := by nlinarith
  have hsub_eq : x - D.m + D.m = x := Nat.sub_add_cancel hm_le
  have hsub_lt : x - D.m < 4 * D.m := by nlinarith
  rcases D.rep_of_mem_lt_four hsub' hsub_lt with ⟨k, u, v, hu, hv, heq⟩
  have hclass := block_carrier_classify_lt_four D.hm_pos D.hA_low D.hB_low
    hu hv heq hsub_lt
  rcases hclass with ⟨k', hk', hne⟩ | ⟨k', a, hk', ha, hne⟩ |
    ⟨k', b, hk', hb, hne⟩ | ⟨z, hz, hne⟩
  · rw [hne] at hsub_eq
    have hkscale : 100 * (k' * D.m) ≤ 300 * D.m := by nlinarith
    nlinarith
  · rw [hne] at hsub_eq
    have ha_low := D.hA_low a ha
    have ha_high := D.hA_high a ha
    have hk_cases : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> nlinarith
  · rw [hne] at hsub_eq
    have hb_low := D.hB_low b hb
    have hb_high := D.hB_high b hb
    have hk_cases : k' = 0 ∨ k' = 1 := by omega
    rcases hk_cases with rfl | rfl <;> nlinarith
  · have hz_bounds := D.sum2_A_bounds hz
    rw [hne] at hsub_eq
    nlinarith

/-- Every two-sum from `B` is Apéry. -/
lemma sum2_B_isApery {x : ℕ} (hx : x ∈ sumSetN D.B 2) : D.NS.IsApery x := by
  have hxS : x ∈ D.NS := D.mem_of_sumSetN_B hx
  refine ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hsub' : x - D.m ∈ D.NS := by simpa only [D.mult_eq] using hsub
  have hb := D.sum2_B_bounds hx
  have hm := D.hm
  have hm_le : D.m ≤ x := by nlinarith
  have hsub_eq : x - D.m + D.m = x := Nat.sub_add_cancel hm_le
  have hsub_lt : x - D.m < 4 * D.m := by nlinarith
  rcases D.rep_of_mem_lt_four hsub' hsub_lt with ⟨k, u, v, hu, hv, heq⟩
  have hclass := block_carrier_classify_lt_four D.hm_pos D.hA_low D.hB_low
    hu hv heq hsub_lt
  rcases hclass with ⟨k', hk', hne⟩ | ⟨k', a, hk', ha, hne⟩ |
    ⟨k', b, hk', hb, hne⟩ | ⟨z, hz, hne⟩
  · rw [hne] at hsub_eq
    have hkscale : 100 * (k' * D.m) ≤ 300 * D.m := by nlinarith
    nlinarith
  · rw [hne] at hsub_eq
    have ha_low := D.hA_low a ha
    have ha_high := D.hA_high a ha
    have hk_cases : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> nlinarith
  · rw [hne] at hsub_eq
    have hb_low := D.hB_low b hb
    have hb_high := D.hB_high b hb
    have hk_cases : k' = 0 ∨ k' = 1 := by omega
    rcases hk_cases with rfl | rfl <;> nlinarith
  · have hz_bounds := D.sum2_A_bounds hz
    rw [hne] at hsub_eq
    nlinarith

end BlockData
end Paper9
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper9
namespace BlockData

variable (D : BlockData)

/-! ## Decomposability of the generated sums -/

/-- A three-sum from `A` is decomposable as `a + (b+c)`. -/
lemma sum3_A_mem_Dset {x : ℕ} (hx : x ∈ sumSetN D.A 3) : x ∈ Paper7.Dset D.NS := by
  rw [mem_sumSetN_three_iff] at hx
  rcases hx with ⟨a, ha, b, hb, c, hc, rfl⟩
  have hbc : b + c ∈ sumSetN D.A 2 :=
    mem_sumSetN_two_iff.mpr ⟨b, hb, c, hc, rfl⟩
  have ha_pos : 0 < a := by have := D.m_le_of_A ha; have := D.hm; omega
  have hbc_pos : 0 < b + c := by
    have := D.m_le_of_A hb
    have := D.m_le_of_A hc
    have := D.hm
    omega
  refine ⟨a, b + c, D.mem_of_A ha, D.mem_of_sumSetN_A hbc,
    ha_pos, hbc_pos, by ring⟩

/-- A cross sum is decomposable. -/
lemma sumPair_mem_Dset {x : ℕ} (hx : x ∈ sumPairSet D.A D.B) :
    x ∈ Paper7.Dset D.NS := by
  rw [mem_sumPairSet_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have ha_pos : 0 < a := by have := D.m_le_of_A ha; have := D.hm; omega
  have hb_pos : 0 < b := by have := D.m_le_of_B hb; have := D.hm; omega
  exact ⟨a, b, D.mem_of_A ha, D.mem_of_B hb, ha_pos, hb_pos, rfl⟩

/-- A two-sum from `B` is decomposable. -/
lemma sum2_B_mem_Dset {x : ℕ} (hx : x ∈ sumSetN D.B 2) :
    x ∈ Paper7.Dset D.NS := by
  rw [mem_sumSetN_two_iff] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have ha_pos : 0 < a := by have := D.m_le_of_B ha; have := D.hm; omega
  have hb_pos : 0 < b := by have := D.m_le_of_B hb; have := D.hm; omega
  exact ⟨a, b, D.mem_of_B ha, D.mem_of_B hb, ha_pos, hb_pos, rfl⟩

end BlockData
end Paper9
end NumericalSemigroup
