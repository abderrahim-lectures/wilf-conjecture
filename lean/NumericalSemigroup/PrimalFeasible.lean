import NumericalSemigroup.CapacityBounds

/-!
# Primal feasibility of the semigroup vector `lpX`

This file proves that for a depth-six semigroup `S` with `p_5 = 0`, the
vector `lpX S i` (where cell `i` contains `α = ρ / m`) satisfies all the
linear constraints of the `q = 6` LP: type-capacity rows, sumset-capacity
rows and the condensed Macaulay band rows.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

attribute [local irreducible] richTypes rawRich

lemma lpX_eq_zero_of_not_valid {S : NS} {i : Nat} {col : Col (prof S) (cellAt i)}
    (hv : ¬ valid (prof S) (cellAt i) col) : lpX S i col = 0 := by
  unfold lpX
  rw [if_neg hv]

lemma lpX_eq_card_of_valid {S : NS} {i : Nat} {col : Col (prof S) (cellAt i)}
    (hv : valid (prof S) (cellAt i) col) :
    lpX S i col = ((cellFiber S i col.1 col.2.val).card : ℚ) := by
  unfold lpX
  rw [if_pos hv]

/-! ## Matrix-vector products by row type -/

lemma matVec_type_row {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (t0 : Fin (Tnum (prof S) (cellAt i))) :
    RationalLP.matVec (Amat (prof S) (cellAt i)) (lpX S i)
        (Sum.inl (Sum.inl t0))
      = ∑ j : Fin 7, lpX S i (t0, j) := by
  unfold RationalLP.matVec
  have hA : ∀ col : Col (prof S) (cellAt i),
      Amat (prof S) (cellAt i) (Sum.inl (Sum.inl t0)) col * lpX S i col
        = if col.1 = t0 then lpX S i col else 0 := by
    intro col
    rcases col with ⟨t, j⟩
    dsimp only
    by_cases hv : valid (prof S) (cellAt i) (t, j)
    · have hv0 := hv
      simp only [valid] at hv
      unfold Amat
      dsimp only
      rw [if_pos hv]
      by_cases ht : t = t0
      · rw [if_pos ht]
        simp [ht]
      · rw [if_neg ht]
        simp [ht]
    · have hv0 := hv
      simp only [valid] at hv
      unfold Amat
      dsimp only
      rw [if_neg hv, zero_mul]
      rw [lpX_eq_zero_of_not_valid hv0]
      by_cases ht : t = t0 <;> simp [ht]
  rw [Finset.sum_congr rfl (fun col hcol => hA col)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t0]
  · apply Finset.sum_congr rfl
    intro j hj
    simp
  · intro t ht hne
    apply Finset.sum_eq_zero
    intro j hj
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ t0) hnot

lemma matVec_sumset_row {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (r0 : Fin 5) :
    RationalLP.matVec (Amat (prof S) (cellAt i)) (lpX S i)
        (Sum.inl (Sum.inr r0))
      = ∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
          if (RInfo (prof S) (cellAt i) t).r = r0.val + 2
          then lpX S i (t, j) else 0 := by
  unfold RationalLP.matVec
  have hA : ∀ col : Col (prof S) (cellAt i),
      Amat (prof S) (cellAt i) (Sum.inl (Sum.inr r0)) col * lpX S i col
        = if (RInfo (prof S) (cellAt i) col.1).r = r0.val + 2
          then lpX S i col else 0 := by
    intro col
    rcases col with ⟨t, j⟩
    by_cases hv : valid (prof S) (cellAt i) (t, j)
    · have hv0 := hv
      simp only [valid] at hv
      unfold Amat
      dsimp only
      rw [if_pos hv]
      by_cases hr : (RInfo (prof S) (cellAt i) t).r = r0.val + 2
      · simp [hr]
      · simp [hr]
    · have hv0 := hv
      simp only [valid] at hv
      unfold Amat
      dsimp only
      rw [if_neg hv, zero_mul]
      rw [lpX_eq_zero_of_not_valid hv0]
      simp
  rw [Finset.sum_congr rfl (fun col hcol => hA col)]
  rw [Fintype.sum_prod_type]

lemma matVec_band_row {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (w0 : Fin 6) (r0 : Fin 5) :
    RationalLP.matVec (Amat (prof S) (cellAt i)) (lpX S i)
        (Sum.inr (w0, r0))
      = ((r0.val + 2 : Nat) : ℚ) *
          (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
            if (RInfo (prof S) (cellAt i) t).r = r0.val + 2 ∧
                j.val ≤ min 6 (r0.val + 2 + (w0.val + 1) - 1)
            then lpX S i (t, j) else 0)
        - (if 3 ≤ r0.val + 2 then
            (((H1 (prof S) (w0.val + 1) : Nat) : ℚ) + ((r0.val + 2 : Nat) : ℚ) - 1) *
              (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
                if (RInfo (prof S) (cellAt i) t).r = r0.val + 2 - 1 ∧
                    j.val ≤ min 6 ((r0.val + 2 - 1) + (w0.val + 1) - 1)
                then lpX S i (t, j) else 0)
           else 0) := by
  unfold RationalLP.matVec
  let r : Nat := r0.val + 2
  let w : Nat := w0.val + 1
  let cp : Nat := min 6 (r + w - 1)
  let cq : Nat := min 6 ((r - 1) + w - 1)
  let P : Col (prof S) (cellAt i) → ℚ := fun col =>
    if (RInfo (prof S) (cellAt i) col.1).r = r ∧ col.2.val ≤ cp
    then lpX S i col else 0
  let Q : Col (prof S) (cellAt i) → ℚ := fun col =>
    if (RInfo (prof S) (cellAt i) col.1).r = r - 1 ∧ col.2.val ≤ cq
    then lpX S i col else 0
  have hSpos : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r0.val + 2 ∧
            j.val ≤ min 6 (r0.val + 2 + (w0.val + 1) - 1)
        then lpX S i (t, j) else 0)
      = ∑ col : Col (prof S) (cellAt i), P col := by
    rw [Fintype.sum_prod_type]
  have hSprev : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r0.val + 2 - 1 ∧
            j.val ≤ min 6 ((r0.val + 2 - 1) + (w0.val + 1) - 1)
        then lpX S i (t, j) else 0)
      = ∑ col : Col (prof S) (cellAt i), Q col := by
    rw [Fintype.sum_prod_type]
  rw [hSpos, hSprev]
  -- pointwise evaluation
  have hA : ∀ col : Col (prof S) (cellAt i),
      Amat (prof S) (cellAt i) (Sum.inr (w0, r0)) col * lpX S i col
        = (r : ℚ) * P col - (if 3 ≤ r then
            (((H1 (prof S) w : Nat) : ℚ) + (r : ℚ) - 1) * Q col else 0) := by
    intro col
    rcases col with ⟨t, j⟩
    by_cases hv : valid (prof S) (cellAt i) (t, j)
    · have hv0 := hv
      simp only [valid] at hv
      unfold Amat
      dsimp only
      rw [if_pos hv]
      by_cases hr : (RInfo (prof S) (cellAt i) t).r = r
      · have hneq : ¬ (RInfo (prof S) (cellAt i) t).r = r - 1 := by omega
        have hP : P (t, j) = if j.val ≤ min 6 (r0.val + 2 + (w0.val + 1) - 1)
            then lpX S i (t, j) else 0 := by
          simp [P, hr, cp, r, w]
        have hQ : Q (t, j) = 0 := by simp [Q, hneq]
        rw [if_pos hr, hQ]
        simp only [mul_zero, sub_zero]
        rw [hP]
        by_cases hcut : j.val ≤ min 6 (r0.val + 2 + (w0.val + 1) - 1)
        · try rw [if_pos hcut]
          try rw [if_pos hcut]
          simp [r]
        · try rw [if_neg hcut]
          try rw [if_neg hcut]
          simp
      · have hP : P (t, j) = 0 := by simp [P, hr]
        rw [if_neg hr, hP, mul_zero, zero_sub]
        by_cases hguard : 3 ≤ r0.val + 2 ∧
            (RInfo (prof S) (cellAt i) t).r = r0.val + 2 - 1
        · rw [if_pos hguard]
          have h3 : 3 ≤ r := by simpa [r] using hguard.1
          have hrm : (RInfo (prof S) (cellAt i) t).r = r - 1 := by
            simpa [r] using hguard.2
          rw [if_pos h3]
          have hQ : Q (t, j) = if j.val ≤ min 6 ((r0.val + 2 - 1) + (w0.val + 1) - 1)
              then lpX S i (t, j) else 0 := by
            simp [Q, hrm, cq, r, w]
          rw [hQ]
          by_cases hcut : j.val ≤ min 6 ((r0.val + 2 - 1) + (w0.val + 1) - 1)
          · try rw [if_pos hcut]
            try rw [if_pos hcut]
            have hH : H1 (prof S) (w0.val + 1) = H1 (prof S) w := rfl
            have hrH : ((r0.val + 2 : Nat) : ℚ) = (r : ℚ) := rfl
            rw [hH, hrH]
            ring_nf
          · try rw [if_neg hcut]
            try rw [if_neg hcut]
            ring_nf
        · rw [if_neg hguard]
          by_cases h3 : 3 ≤ r0.val + 2
          · rw [if_pos h3]
            have hrm : ¬ (RInfo (prof S) (cellAt i) t).r = r - 1 := by
              intro h
              exact hguard ⟨h3, by simpa [r] using h⟩
            have hQ : Q (t, j) = 0 := by simp [Q, hrm]
            rw [hQ]; simp
          · rw [if_neg h3]
            simp
    · have hv0 := hv
      simp only [valid] at hv
      unfold Amat
      dsimp only
      rw [if_neg hv, zero_mul]
      have hlp : lpX S i (t, j) = 0 := lpX_eq_zero_of_not_valid hv0
      have hP : P (t, j) = 0 := by simp [P, hlp]
      have hQ : Q (t, j) = 0 := by simp [Q, hlp]
      rw [hP, hQ]
      simp

  rw [Finset.sum_congr rfl (fun col hcol => hA col)]
  have hR : (∑ col : Col (prof S) (cellAt i),
        ((r : ℚ) * P col - (if 3 ≤ r then
          (((H1 (prof S) w : Nat) : ℚ) + (r : ℚ) - 1) * Q col else 0)))
      = (r : ℚ) * (∑ col : Col (prof S) (cellAt i), P col) -
        (if 3 ≤ r then
          (((H1 (prof S) w : Nat) : ℚ) + (r : ℚ) - 1) *
            (∑ col : Col (prof S) (cellAt i), Q col) else 0) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    by_cases h3 : 3 ≤ r
    · rw [if_pos h3]
      congr 1
      simp only [if_pos h3]
      rw [← Finset.mul_sum]
    · rw [if_neg h3]
      simp only [if_neg h3]
      simp
  rw [hR]

/-- **Primal feasibility.**  For a depth-six semigroup `S` with `p_5 = 0`
and a cell `i` containing `α = ρ / m`, the vector `lpX S i` satisfies all
the LP constraints. -/
theorem primal_feasible {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    RationalLP.PrimalFeasible (Amat (prof S) (cellAt i))
      (bvec (prof S) (cellAt i)) (lpX S i) := by
  refine ⟨fun col => lpX_nonneg S i col, ?_⟩
  intro row
  rcases row with hrow | hrow
  · rcases hrow with t0 | r0
    · -- type-capacity row
      rw [matVec_type_row hq hp5 hi hcell t0]
      simpa [bvec] using type_cap_bound hq hp5 hi hcell t0
    · -- sumset-capacity row
      rw [matVec_sumset_row hq hp5 hi hcell r0]
      have hb : bvec (prof S) (cellAt i) (Sum.inl (Sum.inr r0)) =
          (Nat.choose (nOf (prof S) + (r0.val + 2) - 2) (r0.val + 2) : ℚ) := by
        simp [bvec]
      rw [hb]
      exact sumset_cap_bound hq hp5 hi hcell r0
  · -- band row
    rcases hrow with ⟨w0, r0⟩
    rw [matVec_band_row hq hp5 hi hcell w0 r0]
    let r : Nat := r0.val + 2
    let w : Nat := w0.val + 1
    have hw1 : 1 ≤ w := by omega
    have hw6 : w ≤ 6 := by omega
    have hr2 : 2 ≤ r := by omega
    have hr6 : r ≤ 6 := by omega
    have hSpos : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
        if (RInfo (prof S) (cellAt i) t).r = r0.val + 2 ∧
            j.val ≤ min 6 (r0.val + 2 + (w0.val + 1) - 1)
        then lpX S i (t, j) else 0)
        = ((Depth5Gen.bandSurv S S.Pleft w r).card : ℚ) := by
      simpa [r, w] using band_sum_eq hq hp5 hi hcell hw1 hw6 hr2 hr6
    have h1eq : (Depth5Gen.bandSurv S S.Pleft w 1).card = H1 (prof S) w := by
      have h1 := Q6.card_bandSurv_one (S := S) hq hp5 (w := w) hw1 hw6
      have h2 := H1_prof_eq (S := S) (w := w) hw1 hw6
      exact h1.trans h2.symm
    by_cases h3 : 3 ≤ r0.val + 2
    · -- r ≥ 3, band Macaulay inequality
      have hr3 : 3 ≤ r := h3
      have hb0 : bvec (prof S) (cellAt i) (Sum.inr (w0, r0)) = 0 := by
        unfold bvec
        dsimp only
        split_ifs with hc
        · omega
        · rfl
      rw [hb0, if_pos h3]
      have hSprev : (∑ t : Fin (Tnum (prof S) (cellAt i)), ∑ j : Fin 7,
          if (RInfo (prof S) (cellAt i) t).r = r0.val + 2 - 1 ∧
              j.val ≤ min 6 ((r0.val + 2 - 1) + (w0.val + 1) - 1)
          then lpX S i (t, j) else 0)
          = ((Depth5Gen.bandSurv S S.Pleft w (r - 1)).card : ℚ) := by
        have h := band_sum_eq (S := S) hq hp5 (i := i) (w := w) (r := r - 1)
          hi hcell hw1 hw6 (by omega : 2 ≤ r - 1) (by omega : r - 1 ≤ 6)
        simpa [r, w] using h
      rw [hSpos, hSprev]
      have hmac := Depth5Gen.bandMacaulay_gen (S := S) (A := S.Pleft) (w := w)
        (Pleft_subset_S S) (Pleft_ge_mult S) hw1 (d := r) (by omega : 1 ≤ r)
      have hmac' : r * (Depth5Gen.bandSurv S S.Pleft w r).card ≤
          (H1 (prof S) w + r - 1) * (Depth5Gen.bandSurv S S.Pleft w (r - 1)).card := by
        simpa [h1eq] using hmac
      -- cast to ℚ and finish
      have hC : ((H1 (prof S) w + r - 1 : Nat) : ℚ) =
          (H1 (prof S) w : ℚ) + (r : ℚ) - 1 := by
        have hle : 1 ≤ H1 (prof S) w + r := by omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      have hmacQ : (r : ℚ) * ((Depth5Gen.bandSurv S S.Pleft w r).card : ℚ) ≤
          ((H1 (prof S) w : ℚ) + (r : ℚ) - 1) *
            ((Depth5Gen.bandSurv S S.Pleft w (r - 1)).card : ℚ) := by
        have hcast : ((r * (Depth5Gen.bandSurv S S.Pleft w r).card : Nat) : ℚ) ≤
            (((H1 (prof S) w + r - 1) *
              (Depth5Gen.bandSurv S S.Pleft w (r - 1)).card : Nat) : ℚ) := by
          exact_mod_cast hmac'
        push_cast at hcast
        rw [hC] at hcast
        exact hcast
      linarith
    · -- r = 2
      have hr_eq : r = 2 := by omega
      have hb2 : bvec (prof S) (cellAt i) (Sum.inr (w0, r0)) =
          (((H1 (prof S) w + 1) * H1 (prof S) w : Nat) : ℚ) := by
        have hreq : r0.val + 2 = 2 := by omega
        simp [bvec, w, hreq]
      rw [hb2, if_neg h3]
      rw [hSpos]
      have hmac := Depth5Gen.bandMacaulay_gen (S := S) (A := S.Pleft) (w := w)
        (Pleft_subset_S S) (Pleft_ge_mult S) hw1 (d := 2) (by norm_num : 1 ≤ 2)
      have hmac2 : 2 * (Depth5Gen.bandSurv S S.Pleft w 2).card ≤
          (H1 (prof S) w + 1) * H1 (prof S) w := by
        have h1 : (Depth5Gen.bandSurv S S.Pleft w 1).card = H1 (prof S) w := h1eq
        rw [h1] at hmac
        have hsum : H1 (prof S) w + 2 - 1 = H1 (prof S) w + 1 := by omega
        rwa [hsum] at hmac
      have hcast : ((2 * (Depth5Gen.bandSurv S S.Pleft w 2).card : Nat) : ℚ) ≤
          (((H1 (prof S) w + 1) * H1 (prof S) w : Nat) : ℚ) := by
        exact_mod_cast hmac2
      have hrq : ((r0.val + 2 : Nat) : ℚ) = (2 : ℚ) := by
        have : r0.val + 2 = 2 := by omega
        rw [this]; norm_num
      rw [hr_eq, hrq]
      have hfinal : (2 : ℚ) * ((Depth5Gen.bandSurv S S.Pleft w 2).card : ℚ) ≤
          (((H1 (prof S) w : ℕ) : ℚ) + 1) * ((H1 (prof S) w : ℕ) : ℚ) := by
        exact_mod_cast hmac2
      simpa using hfinal

end
end Q6LP
