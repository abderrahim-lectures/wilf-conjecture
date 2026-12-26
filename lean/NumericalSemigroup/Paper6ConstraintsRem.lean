import NumericalSemigroup.Paper6ConstraintsSC

/-!
# Paper 6, Section 6: `rem:linear` specializations and `lem:sc` wrappers

This file derives the linear capacity specializations of Remark `rem:linear`
from `lem_ckpm` (general depth and depth eight) and provides clean wrappers
for both parts of `lem:sc`.
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen Depth5Bands
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Constraints

namespace NumericalSemigroup.Paper6Constraints

noncomputable section

/-! ## `lem:sc` wrappers matching the two paper statements -/

/-- Paper 6, Lemma `lem:sc`, first part (`r ≥ 2`). -/
theorem lem_sc_first (S : NS) {r u k h : ℕ}
    (hr : 2 ≤ r) (hru : r ≤ u) (huq : u ≤ S.q)
    (hk : 1 ≤ k) (hsq : k * r + h ≤ S.q)
    (hbig : S.q < k * u + h - k + 1) :
    betaA S u r + gT S (k * r + h) ≤ BandCount S (k * r + h) :=
  lem_sc_part S (by omega) hru huq hk hsq hbig

/-- Paper 6, Lemma `lem:sc`, second part (`r = 1`, `h = 0`). -/
theorem lem_sc_second (S : NS) {u k : ℕ}
    (hk1 : 1 ≤ k) (hkq : k ≤ S.q) (huq : u ≤ S.q)
    (hbig : S.q < k * u - k + 1) (hγ : 0 < betaA S u 1) :
    betaA S u 1 + gT S k ≤ BandCount S k := by
  have hAne : (stratumA S u 1).Nonempty := by
    rw [← Finset.card_pos]
    change 0 < betaA S u 1
    exact hγ
  have hu1 : 1 ≤ u := by
    rcases hAne with ⟨x, hx⟩
    exact (stratumA_level_bounds (by norm_num : 1 ≤ 1) hx).1
  have h := lem_sc_part S (r := 1) (u := u) (k := k) (h := 0)
    (by norm_num) hu1 huq hk1 (by simpa using hkq) (by simpa using hbig)
  simpa using h

/-! ## Remark `rem:linear`: two equal strata -/

/-- Specialization of `lem:ckpm` with two equal strata (general depth). -/
theorem rem_linear_equal_strata (S : NS) (hq : 2 ≤ S.q) {u r : ℕ}
    (hr : 2 ≤ r) (hru : r ≤ u) (huq : u ≤ S.q) (htq : 2 * r ≤ S.q) :
    2 * betaA S u r +
      ∑ j ∈ Finset.Icc (2 * r) (min S.q (2 * u - 2)),
        betaA S j (2 * r) ≤
      BandCount S (2 * r) + 1 := by
  classical
  have hu1 : 1 ≤ u := le_trans (by omega) hru
  have hr1 : 1 ≤ r := by omega
  by_cases hAempty : stratumA S u r = ∅
  · have hbeta : betaA S u r = 0 := by
      change (stratumA S u r).card = 0
      rw [hAempty]
      simp
    rw [hbeta, mul_zero, zero_add]
    have hsub : Finset.Icc (2 * r) (min S.q (2 * u - 2)) ⊆
        Finset.Icc (2 * r) S.q := by
      intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, le_trans hj.2 (min_le_left _ _)⟩
    have hsum_le : (∑ j ∈ Finset.Icc (2 * r) (min S.q (2 * u - 2)),
        betaA S j (2 * r)) ≤ gT S (2 * r) := by
      unfold gT
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => Nat.zero_le _)
    have ht1 : 1 ≤ 2 * r := by omega
    have hcap := gT_le_BandCount S hq ht1
    omega
  · have hAne : (stratumA S u r).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp hAempty
    have hck := lem_ckpm S (k := 2) (u := fun _ : Fin 2 => u)
      (r := fun _ : Fin 2 => r) (by norm_num)
      (fun _ => hu1) (fun _ => hr1) (fun _ => hAne)
      (by simpa [Finset.sum_const, Fintype.card_fin] using htq)
    have hpart := hck.2
    have hU : (∑ _i : Fin 2, u) = 2 * u := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hR : (∑ _i : Fin 2, r) = 2 * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hsumcard : (∑ i : Fin 2, (stratumA S u r).card) = 2 * betaA S u r := by
      rw [Fin.sum_univ_two]
      change (stratumA S u r).card + (stratumA S u r).card = 2 * betaA S u r
      have hb : betaA S u r = (stratumA S u r).card := rfl
      rw [hb]
      ring
    have hpart' : 2 * betaA S u r - 1 +
        ∑ j ∈ outsideLevels (2 * u) 2 (2 * r) S.q, betaA S j (2 * r) ≤
          BandCount S (2 * r) := by
      have htmp := hpart
      rw [hsumcard, hU, hR] at htmp
      exact htmp
    -- lower tail is a sub-sum of the outside levels
    have hsub : Finset.Icc (2 * r) (min S.q (2 * u - 2)) ⊆
        outsideLevels (2 * u) 2 (2 * r) S.q := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      dsimp [outsideLevels]
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hj.1, le_trans hj.2 (min_le_left _ _)⟩, ?_⟩
      left
      have hle : j ≤ 2 * u - 2 := le_trans hj.2 (min_le_right _ _)
      omega
    have hsum_le : (∑ j ∈ Finset.Icc (2 * r) (min S.q (2 * u - 2)),
        betaA S j (2 * r)) ≤
        ∑ j ∈ outsideLevels (2 * u) 2 (2 * r) S.q, betaA S j (2 * r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
    have hbeta_pos : 1 ≤ betaA S u r := by
      change 1 ≤ (stratumA S u r).card
      exact Finset.card_pos.mpr hAne
    omega

/-- `rem:linear` first specialization at depth eight (`q = 8`). -/
theorem rem_linear_equal_strata_q8 (S : NS) (hq : S.q = 8) {u r : ℕ}
    (hr : 2 ≤ r) (hru : r ≤ u) (huq : u ≤ 8) (htq : 2 * r ≤ 8) :
    2 * betaA S u r +
      ∑ j ∈ Finset.Icc (2 * r) (min 8 (2 * u - 2)),
        betaA S j (2 * r) ≤
      BandCount S (2 * r) + 1 := by
  have hq2 : 2 ≤ S.q := by omega
  have huq' : u ≤ S.q := by omega
  have htq' : 2 * r ≤ S.q := by omega
  have h := rem_linear_equal_strata S hq2 hr hru huq' htq'
  simpa [hq] using h

/-! ## Remark `rem:linear`: primitive stratum and arbitrary stratum -/

/-- Specialization of `lem:ckpm` with a primitive stratum and an arbitrary
stratum (general depth). -/
theorem rem_linear_primitive_stratum (S : NS) (hq : 2 ≤ S.q) {u v s : ℕ}
    (hs : 1 ≤ s) (htq : 1 + s ≤ S.q)
    (hγ : 1 ≤ betaA S u 1) :
    (stratumA S v s).card +
      ∑ j ∈ Finset.Icc (1 + s) (min S.q (u + v - 2)),
        betaA S j (1 + s) ≤
      BandCount S (1 + s) := by
  classical
  have ht1 : 1 ≤ 1 + s := by omega
  by_cases hAempty : stratumA S v s = ∅
  · have hcardv : (stratumA S v s).card = 0 := by rw [hAempty]; simp
    rw [hcardv, zero_add]
    have hsub : Finset.Icc (1 + s) (min S.q (u + v - 2)) ⊆
        Finset.Icc (1 + s) S.q := by
      intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, le_trans hj.2 (min_le_left _ _)⟩
    have hsum_le : (∑ j ∈ Finset.Icc (1 + s) (min S.q (u + v - 2)),
        betaA S j (1 + s)) ≤ gT S (1 + s) := by
      unfold gT
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => Nat.zero_le _)
    exact le_trans hsum_le (gT_le_BandCount S hq ht1)
  · have hAvne : (stratumA S v s).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp hAempty
    have hAune : (stratumA S u 1).Nonempty := by
      rw [← Finset.card_pos]
      change 0 < betaA S u 1
      omega
    have hu1 : 1 ≤ u := by
      rcases hAune with ⟨x, hx⟩
      exact (stratumA_level_bounds (by norm_num : 1 ≤ 1) hx).1
    have hv1 : 1 ≤ v := by
      rcases hAvne with ⟨x, hx⟩
      exact (stratumA_level_bounds hs hx).1
    let ufun : Fin 2 → ℕ := fun i => if i = 0 then u else v
    let rfun : Fin 2 → ℕ := fun i => if i = 0 then 1 else s
    have hck := lem_ckpm S (k := 2) (u := ufun) (r := rfun) (by norm_num)
      (by
        intro i
        fin_cases i <;> simp [ufun, hu1, hv1])
      (by
        intro i
        fin_cases i <;> simp [rfun, hs])
      (by
        intro i
        fin_cases i
        · simpa [ufun, rfun] using hAune
        · simpa [ufun, rfun] using hAvne)
      (by
        have hR : (∑ i : Fin 2, rfun i) = 1 + s := by
          rw [Fin.sum_univ_two]; simp [rfun]
        rw [hR]; exact htq)
    have hpart := hck.2
    have hU : (∑ i : Fin 2, ufun i) = u + v := by
      rw [Fin.sum_univ_two]; simp [ufun]
    have hR : (∑ i : Fin 2, rfun i) = 1 + s := by
      rw [Fin.sum_univ_two]; simp [rfun]
    have hsumcard : (∑ i : Fin 2, (stratumA S (ufun i) (rfun i)).card) =
        betaA S u 1 + (stratumA S v s).card := by
      rw [Fin.sum_univ_two]
      change (stratumA S u 1).card + (stratumA S v s).card =
        betaA S u 1 + (stratumA S v s).card
      congr 1
    have hpart' : (betaA S u 1 + (stratumA S v s).card) - 1 +
        ∑ j ∈ outsideLevels (u + v) 2 (1 + s) S.q, betaA S j (1 + s) ≤
          BandCount S (1 + s) := by
      have htmp := hpart
      rw [hsumcard, hU, hR] at htmp
      exact htmp
    have hsub : Finset.Icc (1 + s) (min S.q (u + v - 2)) ⊆
        outsideLevels (u + v) 2 (1 + s) S.q := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      dsimp [outsideLevels]
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hj.1, le_trans hj.2 (min_le_left _ _)⟩, ?_⟩
      left
      have hle : j ≤ u + v - 2 := le_trans hj.2 (min_le_right _ _)
      omega
    have hsum_le : (∑ j ∈ Finset.Icc (1 + s) (min S.q (u + v - 2)),
        betaA S j (1 + s)) ≤
        ∑ j ∈ outsideLevels (u + v) 2 (1 + s) S.q, betaA S j (1 + s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
    omega

/-- `rem:linear` second specialization at depth eight (`q = 8`). -/
theorem rem_linear_primitive_stratum_q8 (S : NS) (hq : S.q = 8) {u v s : ℕ}
    (hs : 1 ≤ s) (htq : 1 + s ≤ 8)
    (hγ : 1 ≤ betaA S u 1) :
    (stratumA S v s).card +
      ∑ j ∈ Finset.Icc (1 + s) (min 8 (u + v - 2)),
        betaA S j (1 + s) ≤
      BandCount S (1 + s) := by
  have hq2 : 2 ≤ S.q := by omega
  have htq' : 1 + s ≤ S.q := by omega
  have h := rem_linear_primitive_stratum S (v := v) hq2 hs htq' hγ
  simpa [hq] using h

end

end NumericalSemigroup.Paper6Constraints
