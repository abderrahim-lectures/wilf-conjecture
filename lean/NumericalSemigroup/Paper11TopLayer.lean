import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Paper8Band
import NumericalSemigroup.TopLayerGeneral

/-!
# Paper 11: top-layer margin

This candidate proves the deletion/transfer inequality directly from
`TopLayerGeneral`, then derives the simplex lower bound of
`lem:toplayermargin`.  No Paper-12 result is assumed.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper11

open GeneralProfileBands Paper6Corrected TopLayerGeneral

noncomputable section

/-- The first lower-bound expression in Paper 11, `lem:toplayermargin`. -/
def topLayerLB2 (q k s : ℕ) : ℤ :=
  Bq q k - (k : ℤ) * ((k : ℤ) - 1) +
    (s : ℤ) * ((s : ℤ) + 2 - (k : ℤ))

/-- The second lower-bound expression in Paper 11, `lem:toplayermargin`. -/
def topLayerLBlast (q k s : ℕ) : ℤ :=
  Bq q k - (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) +
    (s : ℤ) * (3 * (k : ℤ) - 2 + (s : ℤ))

/-- The profile sum of the cutoff semigroup, with its zero top entry removed. -/
lemma topNS_Lp_eq (S : NS) (hq : 4 ≤ S.q) :
    Lp (topNS S hq) = ∑ j ∈ Finset.Icc 2 (S.q - 2), (j - 1) * S.p j := by
  -- Rewrite the cutoff depth and its profile entries below the top level.
  unfold Lp
  rw [topNS_q S hq]
  -- Split off the vanishing coefficient at level one.
  rw [GeneralProfileBands.sum_Icc_one_split
    (fun j => (j - 1) * (topNS S hq).p j) (by omega : 1 ≤ S.q - 1)]
  norm_num
  -- Split off the zero primitive count at level `q-1`.
  have hI : Finset.Icc 2 (S.q - 1) =
      Finset.Icc 2 (S.q - 2) ∪ ({S.q - 1} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (S.q - 2)) ({S.q - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_singleton] at hj'
    omega
  rw [hI, Finset.sum_union hdisj, Finset.sum_singleton, topNS_p_last S hq]
  simp only [mul_zero, add_zero]
  -- Identify every remaining cutoff profile entry with the original one.
  apply Finset.sum_congr rfl
  intro j hj
  rw [topNS_p_eq S hq (by have := (Finset.mem_Icc.mp hj).1; omega)
    (by have := (Finset.mem_Icc.mp hj).2; omega)]

/-- The number of low primitives is the profile sum through level `q-2`. -/
lemma topNS_lowPrims_card_eq_sum (S : NS) (hq : 4 ≤ S.q) :
    (lowPrims S).card = ∑ j ∈ Finset.Icc 1 (S.q - 2), S.p j := by
  -- Start with the profile partition of the cutoff left primitives.
  rw [← topNS_Pleft S hq, GeneralProfileBands.Pleft_card_eq_sum_p _
    (by rw [topNS_q S hq]; omega : 2 ≤ (topNS S hq).q), topNS_q S hq]
  -- Remove the empty top-level term.
  have hI : Finset.Icc 1 (S.q - 1) =
      Finset.Icc 1 (S.q - 2) ∪ ({S.q - 1} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (S.q - 2)) ({S.q - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_singleton] at hj'
    omega
  rw [hI, Finset.sum_union hdisj, Finset.sum_singleton, topNS_p_last S hq]
  simp only [add_zero]
  -- Rewrite all remaining entries using `topNS_p_eq`.
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  exact topNS_p_eq S hq hj'.1 (by omega)

/-- Paper 12's length transfer bound for `U = topNS S`, proved from the
existing truncation profile estimate and `H(U) ≥ n(U)`. -/
lemma topNS_L_card_ge_transfer (S : NS) (hq : 4 ≤ S.q) :
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j ≤
      (topNS S hq).L.card := by
  -- Write `|L(U)|` as `H(U)` plus the length of its conductor truncation.
  have hL := Paper9.L_card_eq_H_add_Ltrunc (topNS S hq)
    (by rw [topNS_q S hq]; exact hq)
  -- Apply the existing lower bound to that truncation.
  have hprof := Paper7.lem_profile (topNS S hq)
    (by rw [topNS_q S hq]; exact hq)
  simp only [topNS_q S hq] at hprof
  -- Rewrite the profile entries in the truncation estimate.
  have hprof' : 1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
      (S.q - 1 - j) * S.p j ≤
      (GeneralTruncation.truncNS (topNS S hq)
        (by rw [topNS_q S hq]; exact hq)).L.card := by
    -- Convert the original profile estimate term by term.
    refine le_trans (le_of_eq ?_) hprof
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [topNS_p_eq S hq hj'.1 (by omega)]
  -- The lower Apéry count dominates the number of low primitives.
  have hH : (lowPrims S).card ≤ Paper7.H (topNS S hq) := by
    rw [← topNS_Pleft S hq]
    exact Paper7.H_ge_n _ (by rw [topNS_q S hq]; omega)
  -- Add one to each weight `(q-1-j)` to obtain `(q-j)`.
  have hweights : (lowPrims S).card +
      (1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - j) * S.p j) =
      1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j := by
    rw [topNS_lowPrims_card_eq_sum S hq]
    calc
      (∑ j ∈ Finset.Icc 1 (S.q - 2), S.p j) +
          (1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - j) * S.p j) =
          1 + ((∑ j ∈ Finset.Icc 1 (S.q - 2), S.p j) +
            ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - j) * S.p j) := by omega
      _ = 1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j := by
        congr 1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        rw [show S.q - j = (S.q - 1 - j) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
  -- Combine the three natural-number inequalities.
  unfold Paper9.Ltrunc Paper9.H at hL
  omega

/-- The exact deletion/transfer inequality used by Paper 11.  It follows
immediately from `topNS_W0_sub`, `topNS_dq_le`, and the general band bound. -/
theorem topLayer_transfer_bound (S : NS) (hq : 4 ≤ S.q) :
    Bq S.q (lowPrims S).card -
        ((lowPrims S).card : ℤ) * (Lp (topNS S hq) : ℤ) +
        (S.p (S.q - 1) : ℤ) *
          (((topNS S hq).L.card : ℤ) + (S.Pleft.card : ℤ)) -
        (S.q : ℤ) * (S.p (S.q - 1) : ℤ) *
          ((S.p 1 : ℤ) + (S.p 2 : ℤ)) ≤
      S.W0 - (S.rho : ℤ) := by
  -- Abbreviate the cutoff semigroup and the two profile counts.
  let U := topNS S hq
  let k := (lowPrims S).card
  let s := S.p (S.q - 1)
  -- The cutoff has at least its multiplicity as a low primitive.
  have hk : 1 ≤ k := by
    apply Finset.card_pos.mpr
    exact ⟨S.mult, mult_mem_lowPrims hq⟩
  -- Apply the band bound to `U`.
  have hband : Bq S.q k ≤ U.W0 - (S.rho : ℤ) + (k : ℤ) * (Lp U : ℤ) := by
    have hb := Paper8.thm_band U (by dsimp [U]; rw [topNS_q S hq]; exact hq)
      (by dsimp [U, k]; rw [topNS_Pleft S hq]; exact hk)
    rw [topNS_q S hq, topNS_rho S hq, topNS_Pleft S hq] at hb
    exact hb
  -- Bound the decomposable-count defect by `s(p1+p2)`.
  have hdq : ((S.dq : ℤ) - (U.dq : ℤ)) ≤
      (s : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) := by
    have hd := topNS_dq_le S hq
    have hd' : S.dq ≤ U.dq + s * (S.p 1 + S.p 2) := by
      exact hd
    have hdZ := (show (S.dq : ℤ) ≤ (U.dq + s * (S.p 1 + S.p 2) : ℕ) by
      exact_mod_cast hd')
    push_cast at hdZ
    linarith
  -- Expand the exact `W0` difference using the cardinality identities.
  have hW := topNS_W0_sub S hq
  have hL : S.L.card = U.L.card + s := topNS_L_card S hq
  have hn : S.Pleft.card = k + s := Pleft_card_eq_lowPrims_add_topPrims S hq
  have hLZ : (S.L.card : ℤ) = (U.L.card : ℤ) + (s : ℤ) := by exact_mod_cast hL
  have hnZ : (S.Pleft.card : ℤ) = (k : ℤ) + (s : ℤ) := by exact_mod_cast hn
  have hW' : S.W0 - U.W0 =
      (s : ℤ) * ((U.L.card : ℤ) + ((k : ℤ) + (s : ℤ))) -
        (S.q : ℤ) * ((S.dq : ℤ) - (U.dq : ℤ)) := by
    dsimp only [U, k, s]
    rw [hW, hLZ]
    ring
  -- Multiplication by the nonnegative depth preserves the defect estimate.
  have hq0 : (0 : ℤ) ≤ (S.q : ℤ) := by positivity
  have hqmul := mul_le_mul_of_nonneg_left hdq hq0
  -- Add the band bound to the exact deletion identity.
  dsimp [U, k, s] at hband hW' hqmul ⊢
  nlinarith [hband, hW', hqmul]


/-- The simplex minimization in `lem:toplayermargin`.  Reserving one unit
of `p₁`, every remaining coefficient is bounded below by the smaller of the
level-two coefficient and the last-level coefficient. -/
lemma topLayer_simplex (q k s : ℕ) (p : ℕ → ℕ)
    (hq : 4 ≤ q) (hk : 1 ≤ k) (hp1 : 1 ≤ p 1)
    (hsum : ∑ j ∈ Finset.Icc 1 (q - 2), p j = k) :
    min (topLayerLB2 q k s) (topLayerLBlast q k s) ≤
      Bq q k + (s : ℤ) * (1 + ((k : ℤ) + (s : ℤ))) +
        (-(s : ℤ)) * (p 1 : ℤ) +
        (-(k : ℤ) - 2 * (s : ℤ)) * (p 2 : ℤ) +
        ∑ j ∈ Finset.Icc 3 (q - 2),
          (-(k : ℤ) * ((j : ℤ) - 1) +
            (s : ℤ) * ((q : ℤ) - (j : ℤ))) * (p j : ℤ) := by
  -- Name the two possible minimizers among the non-`p₁` coefficients.
  let c2 : ℤ := -(k : ℤ) - 2 * (s : ℤ)
  let cL : ℤ := -(k : ℤ) * ((q : ℤ) - 3) + 2 * (s : ℤ)
  let M : ℤ := min c2 cL
  have hM2 : M ≤ c2 := min_le_left _ _
  have hML : M ≤ cL := min_le_right _ _
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hp1Z : (1 : ℤ) ≤ (p 1 : ℤ) := by exact_mod_cast hp1
  have hk0 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  -- The special level-two coefficient is strictly below the level-one one.
  have hc21 : c2 ≤ -(s : ℤ) := by
    dsimp [c2]
    nlinarith [show (0 : ℤ) ≤ (s : ℤ) by positivity]
  have hM1 : M ≤ -(s : ℤ) := le_trans hM2 hc21
  -- On levels `3,...,q-2`, the coefficients decrease to the last one.
  have hMtail : ∀ j ∈ Finset.Icc 3 (q - 2),
      M ≤ (-(k : ℤ) * ((j : ℤ) - 1) +
        (s : ℤ) * ((q : ℤ) - (j : ℤ))) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hnon : (0 : ℤ) ≤ (q : ℤ) - (j : ℤ) - 2 := by omega
    have hfactor : (0 : ℤ) ≤ ((k : ℤ) + (s : ℤ)) *
        ((q : ℤ) - (j : ℤ) - 2) := mul_nonneg (by positivity) hnon
    apply le_trans hML
    dsimp [cL]
    nlinarith [hfactor]
  -- Split the profile total into levels one, two, and the remaining tail.
  have hI : Finset.Icc 1 (q - 2) =
      (({1} : Finset ℕ) ∪ ({2} : Finset ℕ)) ∪ Finset.Icc 3 (q - 2) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (({1} : Finset ℕ) ∪ ({2} : Finset ℕ))
      (Finset.Icc 3 (q - 2)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc] at hj'
    omega
  have hd12 : Disjoint ({1} : Finset ℕ) ({2} : Finset ℕ) := by simp
  rw [hI, Finset.sum_union hdisj, Finset.sum_union hd12,
    Finset.sum_singleton, Finset.sum_singleton] at hsum
  rw [Nat.add_assoc] at hsum
  have hsumZ : (p 1 : ℤ) + ((p 2 : ℤ) +
      ∑ j ∈ Finset.Icc 3 (q - 2), (p j : ℤ)) = (k : ℤ) := by
    exact_mod_cast hsum
  have htotalZ : ((p 1 : ℤ) - 1) + (p 2 : ℤ) +
      ∑ j ∈ Finset.Icc 3 (q - 2), (p j : ℤ) = (k : ℤ) - 1 := by
    linarith
  -- Compare the weighted sum term by term with the common coefficient `M`.
  have hweighted : M * ((k : ℤ) - 1) ≤
      (-(s : ℤ)) * ((p 1 : ℤ) - 1) + c2 * (p 2 : ℤ) +
        ∑ j ∈ Finset.Icc 3 (q - 2),
          (-(k : ℤ) * ((j : ℤ) - 1) +
            (s : ℤ) * ((q : ℤ) - (j : ℤ))) * (p j : ℤ) := by
    calc
      M * ((k : ℤ) - 1) = M * (((p 1 : ℤ) - 1) + (p 2 : ℤ) +
          ∑ j ∈ Finset.Icc 3 (q - 2), (p j : ℤ)) := by rw [htotalZ]
      _ = M * ((p 1 : ℤ) - 1) + M * (p 2 : ℤ) +
          ∑ j ∈ Finset.Icc 3 (q - 2), M * (p j : ℤ) := by
            rw [mul_add, mul_add, Finset.mul_sum]
      _ ≤ (-(s : ℤ)) * ((p 1 : ℤ) - 1) + c2 * (p 2 : ℤ) +
          ∑ j ∈ Finset.Icc 3 (q - 2),
            (-(k : ℤ) * ((j : ℤ) - 1) +
              (s : ℤ) * ((q : ℤ) - (j : ℤ))) * (p j : ℤ) := by
            apply add_le_add
            · exact add_le_add
                (mul_le_mul_of_nonneg_right hM1 (by omega))
                (mul_le_mul_of_nonneg_right hM2 (by positivity))
            · apply Finset.sum_le_sum
              intro j hj
              exact mul_le_mul_of_nonneg_right (hMtail j hj) (by positivity)
  -- Restore `c₁p₁` from the reserved unit and the residual weight `p₁-1`.
  have hcore : (-(s : ℤ)) + M * ((k : ℤ) - 1) ≤
      (-(s : ℤ)) * (p 1 : ℤ) + c2 * (p 2 : ℤ) +
        ∑ j ∈ Finset.Icc 3 (q - 2),
          (-(k : ℤ) * ((j : ℤ) - 1) +
            (s : ℤ) * ((q : ℤ) - (j : ℤ))) * (p j : ℤ) := by
    nlinarith [hweighted]
  -- Split according to which of the two residual coefficients is smaller.
  by_cases hc : c2 ≤ cL
  · have hV : (-(s : ℤ)) + c2 * ((k : ℤ) - 1) ≤
        (-(s : ℤ)) + cL * ((k : ℤ) - 1) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc hk0)
    have hLB : topLayerLB2 q k s ≤ topLayerLBlast q k s := by
      unfold topLayerLB2 topLayerLBlast
      dsimp [c2, cL] at hV
      nlinarith [hV]
    rw [min_eq_left hLB]
    dsimp [M] at hcore
    rw [min_eq_left hc] at hcore
    unfold topLayerLB2
    dsimp [c2] at hcore
    nlinarith [hcore]
  · have hc' : cL ≤ c2 := le_of_not_ge hc
    have hV : (-(s : ℤ)) + cL * ((k : ℤ) - 1) ≤
        (-(s : ℤ)) + c2 * ((k : ℤ) - 1) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc' hk0)
    have hLB : topLayerLBlast q k s ≤ topLayerLB2 q k s := by
      unfold topLayerLB2 topLayerLBlast
      dsimp [c2, cL] at hV
      nlinarith [hV]
    rw [min_eq_right hLB]
    dsimp [M] at hcore
    rw [min_eq_right hc'] at hcore
    unfold topLayerLBlast
    dsimp [cL] at hcore
    nlinarith [hcore]


/-- Integer form of `topNS_L_card_ge_transfer`, convenient for the linear
profile calculation. -/
lemma topNS_L_card_ge_transfer_Z (S : NS) (hq : 4 ≤ S.q) :
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
        ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ) ≤
      ((topNS S hq).L.card : ℤ) := by
  -- Cast the natural-number length estimate.
  have h := topNS_L_card_ge_transfer S hq
  have hZ : ((1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
      (S.q - j) * S.p j : ℕ) : ℤ) ≤ ((topNS S hq).L.card : ℤ) := by
    exact_mod_cast h
  -- Convert each natural subtraction using `j ≤ q-2`.
  have hcast : ((1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
      (S.q - j) * S.p j : ℕ) : ℤ) =
      1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
        ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [Nat.cast_mul, Nat.cast_sub (by omega : j ≤ S.q)]
  rw [← hcast]
  exact hZ

/-- Integer form of the cutoff weighted profile sum, split at level two. -/
lemma topNS_Lp_eq_Z (S : NS) (hq : 4 ≤ S.q) :
    (Lp (topNS S hq) : ℤ) = (S.p 2 : ℤ) +
      ∑ j ∈ Finset.Icc 3 (S.q - 2),
        ((j : ℤ) - 1) * (S.p j : ℤ) := by
  -- Split the level-two term off the natural-number formula.
  have hI : Finset.Icc 2 (S.q - 2) =
      ({2} : Finset ℕ) ∪ Finset.Icc 3 (S.q - 2) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({2} : Finset ℕ) (Finset.Icc 3 (S.q - 2)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_singleton] at hj
    rw [Finset.mem_Icc] at hj'
    omega
  rw [topNS_Lp_eq S hq, hI, Finset.sum_union hdisj, Finset.sum_singleton]
  -- Cast products and turn `(j-1 : ℕ)` into integer subtraction.
  push_cast
  norm_num only [Nat.reduceSub, Nat.cast_one, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  rw [Nat.cast_sub (by omega : 1 ≤ j)]
  norm_num

/-- General-depth form of Paper 11, `lem:toplayermargin`. -/
theorem topLayer_margin_general (S : NS) (hq : 4 ≤ S.q)
    (_hs : 0 < S.p (S.q - 1)) :
    min (topLayerLB2 S.q (lowPrims S).card (S.p (S.q - 1)))
        (topLayerLBlast S.q (lowPrims S).card (S.p (S.q - 1))) ≤
      S.W0 - (S.rho : ℤ) := by
  -- Use compact names for the cutoff, its primitive count, and `s=p_{q-1}`.
  let U := topNS S hq
  let k := (lowPrims S).card
  let s := S.p (S.q - 1)
  have hn : S.Pleft.card = k + s := Pleft_card_eq_lowPrims_add_topPrims S hq
  have hnZ : (S.Pleft.card : ℤ) = (k : ℤ) + (s : ℤ) := by exact_mod_cast hn
  have hsum : ∑ j ∈ Finset.Icc 1 (S.q - 2), S.p j = k :=
    (topNS_lowPrims_card_eq_sum S hq).symm
  have hk : 1 ≤ k := by
    apply Finset.card_pos.mpr
    exact ⟨S.mult, mult_mem_lowPrims hq⟩
  have hp1 : 1 ≤ S.p 1 := TopLayerGeneral.p1_pos S
  -- Instantiate the simplex calculation with the actual profile.
  have hsimp := topLayer_simplex S.q k s S.p hq hk hp1 hsum
  -- Multiply the integer length estimate by the nonnegative integer `s`.
  have hlen := topNS_L_card_ge_transfer_Z S hq
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := by positivity
  have hlenTerm : (s : ℤ) * (1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
      ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ)) ≤
      (s : ℤ) * ((topNS S hq).L.card : ℤ) :=
    mul_le_mul_of_nonneg_left hlen hs0
  -- Substitute that estimate into the exact deletion/transfer inequality.
  have htrans := topLayer_transfer_bound S hq
  have htrans' : Bq S.q k - (k : ℤ) * (Lp U : ℤ) +
      (s : ℤ) * ((1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
        ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ)) + (S.Pleft.card : ℤ)) -
      (S.q : ℤ) * (s : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) ≤
      S.W0 - (S.rho : ℤ) := by
    dsimp [U, k, s] at htrans ⊢
    nlinarith [htrans, hlenTerm]
  -- Split the length weights into levels one, two, and the tail.
  have hI : Finset.Icc 1 (S.q - 2) =
      (({1} : Finset ℕ) ∪ ({2} : Finset ℕ)) ∪ Finset.Icc 3 (S.q - 2) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (({1} : Finset ℕ) ∪ ({2} : Finset ℕ))
      (Finset.Icc 3 (S.q - 2)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc] at hj'
    omega
  have hd12 : Disjoint ({1} : Finset ℕ) ({2} : Finset ℕ) := by simp
  have hAZ : (∑ j ∈ Finset.Icc 1 (S.q - 2),
      ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ)) =
      ((S.q : ℤ) - 1) * (S.p 1 : ℤ) +
        (((S.q : ℤ) - 2) * (S.p 2 : ℤ) +
          ∑ j ∈ Finset.Icc 3 (S.q - 2),
            ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ)) := by
    rw [hI, Finset.sum_union hdisj, Finset.sum_union hd12,
      Finset.sum_singleton, Finset.sum_singleton]
    norm_num
    ring
  -- Collect the two linear terms in the tail coefficient sum.
  have hC : (∑ j ∈ Finset.Icc 3 (S.q - 2),
      (-(k : ℤ) * ((j : ℤ) - 1) +
        (s : ℤ) * ((S.q : ℤ) - (j : ℤ))) * (S.p j : ℤ)) =
      -(k : ℤ) * (∑ j ∈ Finset.Icc 3 (S.q - 2),
        ((j : ℤ) - 1) * (S.p j : ℤ)) +
      (s : ℤ) * (∑ j ∈ Finset.Icc 3 (S.q - 2),
        ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  -- Prove that the substituted transfer expression is exactly the simplex one.
  have hExpand : Bq S.q k - (k : ℤ) * (Lp U : ℤ) +
      (s : ℤ) * ((1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
        ((S.q : ℤ) - (j : ℤ)) * (S.p j : ℤ)) + (S.Pleft.card : ℤ)) -
      (S.q : ℤ) * (s : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) =
      Bq S.q k + (s : ℤ) * (1 + ((k : ℤ) + (s : ℤ))) +
        (-(s : ℤ)) * (S.p 1 : ℤ) +
        (-(k : ℤ) - 2 * (s : ℤ)) * (S.p 2 : ℤ) +
        ∑ j ∈ Finset.Icc 3 (S.q - 2),
          (-(k : ℤ) * ((j : ℤ) - 1) +
            (s : ℤ) * ((S.q : ℤ) - (j : ℤ))) * (S.p j : ℤ) := by
    rw [show (Lp U : ℤ) = (S.p 2 : ℤ) +
      ∑ j ∈ Finset.Icc 3 (S.q - 2), ((j : ℤ) - 1) * (S.p j : ℤ) by
        dsimp [U]; exact topNS_Lp_eq_Z S hq]
    rw [hAZ, hC, hnZ]
    ring
  rw [hExpand] at htrans'
  exact le_trans hsimp htrans'

/-- **Paper 11, `lem:toplayermargin`**.  Here `k=n-s`, with
`n=|P∩L|` and `s=p_{q-1}`. -/
theorem lem_toplayermargin (S : NS)
    (hq : S.q = 10 ∨ S.q = 11 ∨ S.q = 12)
    (hs : 0 < S.p (S.q - 1)) :
    min (topLayerLB2 S.q (S.Pleft.card - S.p (S.q - 1)) (S.p (S.q - 1)))
        (topLayerLBlast S.q (S.Pleft.card - S.p (S.q - 1)) (S.p (S.q - 1))) ≤
      S.W0 - (S.rho : ℤ) := by
  -- Convert the low-primitive count to the paper's subtraction `n-s`.
  have hq4 : 4 ≤ S.q := by omega
  have hn := Pleft_card_eq_lowPrims_add_topPrims S hq4
  have hk : (lowPrims S).card = S.Pleft.card - S.p (S.q - 1) := by omega
  rw [← hk]
  exact topLayer_margin_general S hq4 hs


end
end Paper11
end NumericalSemigroup
