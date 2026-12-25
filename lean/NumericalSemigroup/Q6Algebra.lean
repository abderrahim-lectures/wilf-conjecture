import NumericalSemigroup.PrimalFeasible
import NumericalSemigroup.N2FinalConditional

/-!
# From the semigroup primal vector to the `W_0 - Phi_6` bound

This file evaluates the LP objective `const + cᵀ lpX + extra` and proves
it is at most `W_0(S) - Phi_6(n)`, using the depth-six expansion of
`W_0 - rho`, the identity `m >= n + D`, and the cell rounding inequality
`rho >= lambda (n + D) + extra` (with the open-cell integrality gain
`1/ld`).
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

attribute [local irreducible] richTypes rawRich

/-! ## Basic identities -/

lemma Phi6_Q6_eq_Final (n : Nat) :
    Q6.Phi 6 n = FinalConditional.Phi 6 n := by
  unfold Q6.Phi FinalConditional.Phi
  congr 1
  · -- sum over range 6 with if 4≤r equals sum over Ico 4 6
    have hI : Finset.Ico 4 6 = ({4, 5} : Finset Nat) := by decide
    have hR : Finset.range 6 = ({0, 1, 2, 3, 4, 5} : Finset Nat) := by decide
    rw [hI, hR]
    norm_num

lemma Lp_prof_eq (S : NS) : LpFun (prof S) = Q6.Lp S := by
  simp [LpFun, prof, Q6.Lp, Nat.add_assoc]

lemma nOf_prof_eq_Pleft {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    nOf (prof S) = S.Pleft.card := by
  rw [nOf_prof, ← Pleft_card_eq_profile (S := S) hq hp5]

lemma KfunQ_eq_Phi {n : Nat} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    KfunQ n = (5 * (n : ℚ) * ((n : ℚ) - 1) -
      (FinalConditional.Phi 6 n : ℚ)) := by
  have hI : Finset.Ico 4 6 = ({4, 5} : Finset Nat) := by decide
  interval_cases n <;> norm_num [KfunQ, FinalConditional.Phi, hI, Nat.choose]

/-! ## Column sums of `lpX` -/

lemma sum_lpX_at_j_lt_two {S : NS} {i : Nat} (hi : i < 20)
    (t : Fin (Tnum (prof S) (cellAt i))) (j : Fin 7) (hj : j.val < 2) :
    lpX S i (t, j) = 0 := by
  have hcellzero : cellFiber S i t j.val = ∅ := by
    have hr := richType_info_r_ge_two (S := S) (i := i) t
    exact cellFiber_empty_of_j_lt_two t rfl hj hr.1
  unfold lpX
  by_cases hv : valid (prof S) (cellAt i) (t, j)
  · rw [if_pos hv]
    simp [hcellzero]
  · rw [if_neg hv]

lemma sum_lpX_at_j {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (j : Fin 7) :
    (∑ t : Fin (Tnum (prof S) (cellAt i)), lpX S i (t, j))
      = if 2 ≤ j.val then (Dlevel S j.val : ℚ) else 0 := by
  by_cases hj2 : 2 ≤ j.val
  · rw [if_pos hj2]
    have hsum : (∑ t : Fin (Tnum (prof S) (cellAt i)), lpX S i (t, j))
        = ((∑ t : Fin (Tnum (prof S) (cellAt i)),
            (cellFiber S i t j.val).card : Nat) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro t ht
      exact lpX_eq_card hq hp5 hi hcell (t, j)
    rw [hsum]
    have hD := sum_cellFiber_all_eq_Dlevel (S := S) hq hp5 (i := i) (j := j.val)
      hi hj2 (by omega) hcell
    rw [hD]
  · rw [if_neg hj2]
    apply Finset.sum_eq_zero
    intro t ht
    exact sum_lpX_at_j_lt_two hi t j (by omega)

lemma sum_cols_lpX_eq_Dtot {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    (∑ col : Col (prof S) (cellAt i), lpX S i col) = (Dtot S : ℚ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  -- rewrite inner sum using sum_lpX_at_j
  have hinner : ∀ j : Fin 7,
      (∑ t : Fin (Tnum (prof S) (cellAt i)), lpX S i (t, j))
        = if 2 ≤ j.val then (Dlevel S j.val : ℚ) else 0 :=
    fun j => sum_lpX_at_j hq hp5 hi hcell j
  rw [Finset.sum_congr rfl (fun j hj => hinner j)]
  -- convert the Fin 7 sum to the Icc 2 6 sum of Dlevel
  let f : Nat → ℚ := fun k =>
    if hk : k < 7 then
      (if 2 ≤ k then (Dlevel S k : ℚ) else 0)
    else 0
  have hfin : (∑ j : Fin 7, if 2 ≤ j.val then (Dlevel S j.val : ℚ) else 0)
      = ∑ j : Fin 7, f j.val := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [f]
    rw [dif_pos j.isLt]
  rw [hfin, Fin.sum_univ_eq_sum_range f 7]
  have hrange : Finset.range 7 = ({0, 1} : Finset Nat) ∪ Finset.Icc 2 6 := by decide
  rw [hrange]
  have hdisj : Disjoint ({0, 1} : Finset Nat) (Finset.Icc 2 6) := by decide
  rw [Finset.sum_union hdisj]
  have h01 : (∑ k ∈ ({0, 1} : Finset Nat), f k) = 0 := by
    simp [f]
  have hIcc : (∑ k ∈ Finset.Icc 2 6, f k) = ∑ k ∈ Finset.Icc 2 6, (Dlevel S k : ℚ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    dsimp only [f]
    rw [dif_pos (by omega), if_pos hk'.1]
  rw [h01, hIcc, zero_add]
  rw [Dtot]
  push_cast
  rfl

lemma sum_fin7_eq_Icc26 (f : Nat → ℚ) :
    (∑ j : Fin 7, if 2 ≤ j.val then f j.val else 0)
      = ∑ j ∈ Finset.Icc 2 6, f j := by
  let g : Nat → ℚ := fun k =>
    if hk : k < 7 then (if 2 ≤ k then f k else 0) else 0
  have hfin : (∑ j : Fin 7, if 2 ≤ j.val then f j.val else 0)
      = ∑ j : Fin 7, g j.val := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [g]
    rw [dif_pos j.isLt]
  rw [hfin, Fin.sum_univ_eq_sum_range g 7]
  have hrange : Finset.range 7 = ({0, 1} : Finset Nat) ∪ Finset.Icc 2 6 := by decide
  rw [hrange]
  have hdisj : Disjoint ({0, 1} : Finset Nat) (Finset.Icc 2 6) := by decide
  rw [Finset.sum_union hdisj]
  have h01 : (∑ k ∈ ({0, 1} : Finset Nat), g k) = 0 := by
    simp [g]
  have hIcc : (∑ k ∈ Finset.Icc 2 6, g k) = ∑ k ∈ Finset.Icc 2 6, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    dsimp only [g]
    rw [dif_pos (by omega), if_pos hk'.1]
  rw [h01, hIcc, zero_add]

lemma dot_cvec_lpX_eq {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    RationalLP.dot (cvec (prof S) (cellAt i)) (lpX S i)
      = (∑ j ∈ Finset.Icc 2 6,
          (coeffInt (nOf (prof S)) j : ℚ) * (Dlevel S j : ℚ))
        + ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) * (Dtot S : ℚ) := by
  set n := nOf (prof S)
  set lam : ℚ := ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ)
  -- pointwise cvec = coeffInt + lam on lpX
  have hpt : ∀ col : Col (prof S) (cellAt i),
      cvec (prof S) (cellAt i) col * lpX S i col
        = (coeffInt n col.2.val : ℚ) * lpX S i col + lam * lpX S i col := by
    intro col
    rcases col with ⟨t, j⟩
    by_cases hv : valid (prof S) (cellAt i) (t, j)
    · have hv0 := hv
      simp only [valid] at hv
      unfold cvec
      dsimp only
      rw [if_pos hv]
      ring
    · have hv0 := hv
      simp only [valid] at hv
      unfold cvec
      dsimp only
      rw [if_neg hv, zero_mul]
      rw [lpX_eq_zero_of_not_valid hv0]
      ring
  unfold RationalLP.dot
  rw [Finset.sum_congr rfl (fun col hcol => hpt col)]
  rw [Finset.sum_add_distrib]
  congr 1
  · -- coeff part
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ j : Fin 7,
        (∑ t : Fin (Tnum (prof S) (cellAt i)),
          (coeffInt n j.val : ℚ) * lpX S i (t, j))
          = (coeffInt n j.val : ℚ) *
            (∑ t : Fin (Tnum (prof S) (cellAt i)), lpX S i (t, j)) := by
      intro j
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j hj => h1 j)]
    have hinner := fun j => sum_lpX_at_j hq hp5 hi hcell j
    rw [Finset.sum_congr rfl (fun j hj => by rw [hinner j])]
    simp only [mul_ite, mul_zero]
    rw [sum_fin7_eq_Icc26 (fun j => (coeffInt n j : ℚ) * (Dlevel S j : ℚ))]
  · -- lam part
    rw [← Finset.mul_sum]
    rw [sum_cols_lpX_eq_Dtot hq hp5 hi hcell]


end
end Q6LP
