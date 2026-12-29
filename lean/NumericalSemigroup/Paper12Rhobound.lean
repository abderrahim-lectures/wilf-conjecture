import NumericalSemigroup.Paper12Core
import NumericalSemigroup.Paper12Window

/-!
# Paper 12: the level-three normalized-band bound (`lem:rhobound`)

This module proves part (i) of `lem:rhobound` of
`papers/wilf-depth10-threshold.tex`: for a depth-`q ≥ 4` semigroup with
`p_{q-1}=0`, if `p_1+p_2+p_3 < n`, then the normalized band entry
`lambda_{q-2,3}` is at most `(n-2)/(n+q-4)`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- The degree-one band at width three is `p_1+p_2+p_3-1` for `q ≥ 4`. -/
lemma gBand_one_three (S : NS) (hq : 4 ≤ S.q) :
    gBand S 3 1 = S.p 1 + S.p 2 + S.p 3 - 1 := by
  -- Use the general degree-one formula.
  have h := gBand_one_eq S (by omega : 2 ≤ S.q) (w := 3) (by norm_num)
  have hmin : min (S.q - 1) 3 = 3 := by omega
  rw [hmin] at h
  -- Evaluate the three-term sum explicitly.
  have hI : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hI] at h
  have hsum : (∑ j ∈ ({1, 2, 3} : Finset ℕ), S.p j) =
      S.p 1 + S.p 2 + S.p 3 := by
    rw [show ({1, 2, 3} : Finset ℕ) =
        insert 1 (insert 2 ({3} : Finset ℕ)) by rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    ring
  rw [hsum] at h
  exact h

/-- One-step ratio inequality for `lambda_{u,3}` from condensed Macaulay. -/
lemma lam_three_step (S : NS) (u : ℕ) (hq : 2 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card)
    (h1le : gBand S 3 1 ≤ S.Pleft.card - 2) (hu : 1 ≤ u) :
    gLam S (u + 1) 3 ≤
      ((S.Pleft.card : ℚ) + (u : ℚ) - 2) /
        ((S.Pleft.card : ℚ) + (u : ℚ) - 1) * gLam S u 3 := by
  -- Macaulay at degree `u+1`.
  have hm := gBandMacaulay S hq (w := 3) (r := u + 1) (by omega) (by norm_num)
  -- Simplify the right factor of the Macaulay inequality.
  have hm' : (u + 1) * gBand S 3 (u + 1) ≤
      (gBand S 3 1 + u) * gBand S 3 u := by
    simpa [Nat.add_sub_cancel] using hm
  -- Bound the degree-one factor `h_1 + u` by `n + u - 2`.
  have hfac : gBand S 3 1 + u ≤ S.Pleft.card + u - 2 := by omega
  have hm2 : (u + 1) * gBand S 3 (u + 1) ≤
      (S.Pleft.card + u - 2) * gBand S 3 u := by
    calc
      (u + 1) * gBand S 3 (u + 1) ≤
          (gBand S 3 1 + u) * gBand S 3 u := hm'
      _ ≤ (S.Pleft.card + u - 2) * gBand S 3 u :=
        Nat.mul_le_mul_right _ hfac
  -- Cast to `ℚ`.
  have hmQ : ((u + 1 : ℕ) : ℚ) * (gBand S 3 (u + 1) : ℚ) ≤
      (((S.Pleft.card + u - 2 : ℕ) : ℚ) * (gBand S 3 u : ℚ)) := by
    exact_mod_cast hm2
  -- Rewrite the band counts as `B * lambda`.
  have hB1 : (gB S.Pleft.card (u + 1) : ℚ) * gLam S (u + 1) 3 =
      (gBand S 3 (u + 1) : ℚ) :=
    gB_mul_gLam (S := S) hn (r := u + 1) (w := 3) (by norm_num)
  have hB0 : (gB S.Pleft.card u : ℚ) * gLam S u 3 =
      (gBand S 3 u : ℚ) :=
    gB_mul_gLam (S := S) hn (r := u) (w := 3) (by norm_num)
  rw [← hB1, ← hB0] at hmQ
  push_cast at hmQ
  -- Pascal relation `(u+1) B_{u+1} = (n+u-1) B_u`.
  have hrel := gB_mul_succ_cast (n := S.Pleft.card) hn (r := u + 1) (by omega)
  have hpred : u + 1 - 1 = u := by omega
  have harg : S.Pleft.card + (u + 1) - 2 = S.Pleft.card + u - 1 := by omega
  rw [hpred, harg] at hrel
  push_cast at hrel
  have hcastu : ((S.Pleft.card + u - 1 : ℕ) : ℚ) =
      (S.Pleft.card : ℚ) + (u : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.Pleft.card + u)]
    push_cast; ring
  have hrel' : (gB S.Pleft.card (u + 1) : ℚ) * ((u : ℚ) + 1) =
      (gB S.Pleft.card u : ℚ) * ((S.Pleft.card : ℚ) + (u : ℚ) - 1) := by
    rw [hcastu] at hrel
    exact hrel
  -- Positivity of `B_u` and of the denominators.
  have hBpos : (0 : ℚ) < (gB S.Pleft.card u : ℚ) := gB_cast_pos hn
  have hdenpos : (0 : ℚ) < (S.Pleft.card : ℚ) + (u : ℚ) - 1 := by
    have hnQ : (2 : ℚ) ≤ (S.Pleft.card : ℚ) := by exact_mod_cast hn
    have huQ : (1 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    linarith
  -- Rearrange the product inequality and cancel `B_u`.
  have hmul : (gB S.Pleft.card u : ℚ) *
        (((S.Pleft.card : ℚ) + (u : ℚ) - 1) * gLam S (u + 1) 3) ≤
      (gB S.Pleft.card u : ℚ) *
        (((S.Pleft.card : ℚ) + (u : ℚ) - 2) * gLam S u 3) := by
    have hleft : ((u : ℚ) + 1) *
          ((gB S.Pleft.card (u + 1) : ℚ) * gLam S (u + 1) 3) =
        (gB S.Pleft.card u : ℚ) *
          (((S.Pleft.card : ℚ) + (u : ℚ) - 1) * gLam S (u + 1) 3) := by
      calc
        ((u : ℚ) + 1) * ((gB S.Pleft.card (u + 1) : ℚ) * gLam S (u + 1) 3) =
            ((gB S.Pleft.card (u + 1) : ℚ) * ((u : ℚ) + 1)) *
              gLam S (u + 1) 3 := by ring
        _ = ((gB S.Pleft.card u : ℚ) * ((S.Pleft.card : ℚ) + (u : ℚ) - 1)) *
              gLam S (u + 1) 3 := by rw [hrel']
        _ = (gB S.Pleft.card u : ℚ) *
              (((S.Pleft.card : ℚ) + (u : ℚ) - 1) * gLam S (u + 1) 3) := by ring
    have hcast2 : ((S.Pleft.card + u - 2 : ℕ) : ℚ) =
        (S.Pleft.card : ℚ) + (u : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ S.Pleft.card + u)]
      push_cast; ring
    have hright : ((S.Pleft.card + u - 2 : ℕ) : ℚ) *
          ((gB S.Pleft.card u : ℚ) * gLam S u 3) =
        (gB S.Pleft.card u : ℚ) *
          (((S.Pleft.card : ℚ) + (u : ℚ) - 2) * gLam S u 3) := by
      rw [hcast2]
      ring
    rw [hright] at hmQ
    rw [hleft] at hmQ
    exact hmQ
  have hcancel : ((S.Pleft.card : ℚ) + (u : ℚ) - 1) * gLam S (u + 1) 3 ≤
      ((S.Pleft.card : ℚ) + (u : ℚ) - 2) * gLam S u 3 :=
    (mul_le_mul_iff_right₀ hBpos).mp hmul
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenpos]
  linarith

/-- **Lemma `lem:rhobound`(i)**: if the first three profile levels do not
contain all `n` left primitives, then `lambda_{q-2,3} ≤ (n-2)/(n+q-4)`. -/
theorem lem_rhobound_i (S : NS) (hq : 4 ≤ S.q)
    (hP3 : S.p 1 + S.p 2 + S.p 3 < S.Pleft.card) :
    gLam S (S.q - 2) 3 ≤
      ((S.Pleft.card : ℚ) - 2) /
        ((S.Pleft.card : ℚ) + (S.q : ℚ) - 4) := by
  have hp1 : 1 ≤ S.p 1 := p_one_pos (S := S)
  have hn2 : 2 ≤ S.Pleft.card := by omega
  -- The degree-one band is at most `n-2`.
  have h1le : gBand S 3 1 ≤ S.Pleft.card - 2 := by
    have h := gBand_one_three S hq
    omega
  -- Base case `u = 2`: `lambda_{2,3} ≤ (n-2)/n`.
  have hbase : gLam S 2 3 ≤
      ((S.Pleft.card : ℚ) - 2) / (S.Pleft.card : ℚ) := by
    have hm := gBandMacaulay S (by omega : 2 ≤ S.q) (w := 3) (r := 2)
      (by norm_num) (by norm_num)
    have hm' : 2 * gBand S 3 2 ≤
        (gBand S 3 1 + 1) * gBand S 3 1 := by
      simpa using hm
    -- Natural-number product bound `h_1(h_1+1) ≤ (n-2)(n-1)`.
    have hprod : gBand S 3 1 * (gBand S 3 1 + 1) ≤
        (S.Pleft.card - 2) * (S.Pleft.card - 1) := by
      apply Nat.mul_le_mul h1le
      omega
    have hm2 : 2 * gBand S 3 2 ≤
        (S.Pleft.card - 2) * (S.Pleft.card - 1) := by
      calc
        2 * gBand S 3 2 ≤ (gBand S 3 1 + 1) * gBand S 3 1 := hm'
        _ = gBand S 3 1 * (gBand S 3 1 + 1) := by ring
        _ ≤ _ := hprod
    -- Cast to `ℚ`: `h_2 ≤ (n-2)(n-1)/2`.
    have hm2Q : (gBand S 3 2 : ℚ) ≤
        ((S.Pleft.card : ℚ) - 2) * ((S.Pleft.card : ℚ) - 1) / 2 := by
      have hcast : ((2 * gBand S 3 2 : ℕ) : ℚ) ≤
          (((S.Pleft.card - 2) * (S.Pleft.card - 1) : ℕ) : ℚ) := by
        exact_mod_cast hm2
      have hsub2 : S.Pleft.card - 2 + 2 = S.Pleft.card := Nat.sub_add_cancel (by omega)
      have hsub1 : S.Pleft.card - 1 + 1 = S.Pleft.card := Nat.sub_add_cancel (by omega)
      have hnZ : ((S.Pleft.card : ℚ) - 2) =
          ((S.Pleft.card - 2 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ S.Pleft.card)]
        norm_num
      have hn1Z : ((S.Pleft.card : ℚ) - 1) =
          ((S.Pleft.card - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ S.Pleft.card)]
        norm_num
      push_cast at hcast
      rw [hnZ, hn1Z]
      nlinarith
    -- `B_2 = n(n-1)/2`.
    have hB2 : (gB S.Pleft.card 2 : ℚ) =
        (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) / 2 := by
      unfold gB
      have hchoose : S.Pleft.card + 2 - 2 = S.Pleft.card := by omega
      rw [hchoose]
      exact Nat.cast_choose_two (K := ℚ) S.Pleft.card
    have hBpos : (0 : ℚ) < (gB S.Pleft.card 2 : ℚ) := gB_cast_pos hn2
    have hnQ : (0 : ℚ) < (S.Pleft.card : ℚ) := by
      exact_mod_cast (by omega : 0 < S.Pleft.card)
    have hnm1 : (0 : ℚ) < (S.Pleft.card : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (S.Pleft.card : ℚ) := by exact_mod_cast hn2
      linarith
    rw [gLam_def (by norm_num : (3 : ℕ) ≠ 0), hB2]
    rw [div_le_div_iff₀ (by positivity : (0 : ℚ) <
        (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) / 2) hnQ]
    -- Goal: `h_2 * n ≤ (n-2) * (n(n-1)/2)`.
    nlinarith [hm2Q]
  -- Telescoping induction for all `u ≥ 2`.
  have hmain : ∀ u : ℕ, 2 ≤ u → gLam S u 3 ≤
      ((S.Pleft.card : ℚ) - 2) /
        ((S.Pleft.card : ℚ) + (u : ℚ) - 2) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
        have h : (S.Pleft.card : ℚ) + (2 : ℚ) - 2 =
            (S.Pleft.card : ℚ) := by ring
        simpa [h] using hbase
    | succ u hu ih =>
        have hstep := lam_three_step S u (by omega) hn2 h1le (by omega : 1 ≤ u)
        have hratio_nonneg : (0 : ℚ) ≤
            ((S.Pleft.card : ℚ) + (u : ℚ) - 2) /
              ((S.Pleft.card : ℚ) + (u : ℚ) - 1) := by
          apply div_nonneg <;> norm_num <;> nlinarith [show (2 : ℚ) ≤ (S.Pleft.card : ℚ) by exact_mod_cast hn2]
        calc
          gLam S (u + 1) 3 ≤
              ((S.Pleft.card : ℚ) + (u : ℚ) - 2) /
                ((S.Pleft.card : ℚ) + (u : ℚ) - 1) * gLam S u 3 := hstep
          _ ≤ ((S.Pleft.card : ℚ) + (u : ℚ) - 2) /
                ((S.Pleft.card : ℚ) + (u : ℚ) - 1) *
                (((S.Pleft.card : ℚ) - 2) /
                  ((S.Pleft.card : ℚ) + (u : ℚ) - 2)) :=
            mul_le_mul_of_nonneg_left ih hratio_nonneg
          _ = ((S.Pleft.card : ℚ) - 2) /
                ((S.Pleft.card : ℚ) + ((u + 1 : ℕ) : ℚ) - 2) := by
            have hnQ : (2 : ℚ) ≤ (S.Pleft.card : ℚ) := by exact_mod_cast hn2
            have hu2Q : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
            have hden1 : (0 : ℚ) < (S.Pleft.card : ℚ) + (u : ℚ) - 1 := by nlinarith
            have hden2 : (0 : ℚ) < (S.Pleft.card : ℚ) + (u : ℚ) - 2 := by nlinarith
            have hu1 : ((u + 1 : ℕ) : ℚ) = (u : ℚ) + 1 := by push_cast; ring
            rw [hu1]
            have hden_eq : (S.Pleft.card : ℚ) + ((u : ℚ) + 1) - 2 =
                (S.Pleft.card : ℚ) + (u : ℚ) - 1 := by ring
            rw [hden_eq]
            have hcancel : ((S.Pleft.card : ℚ) + (u : ℚ) - 2) /
                  ((S.Pleft.card : ℚ) + (u : ℚ) - 1) *
                  (((S.Pleft.card : ℚ) - 2) /
                    ((S.Pleft.card : ℚ) + (u : ℚ) - 2)) =
                ((S.Pleft.card : ℚ) - 2) /
                  ((S.Pleft.card : ℚ) + (u : ℚ) - 1) := by
              field_simp [ne_of_gt hden1, ne_of_gt hden2]
            exact hcancel
  -- Instantiate at `u = q - 2`.
  have hu2 : 2 ≤ S.q - 2 := by omega
  have hinst := hmain (S.q - 2) hu2
  have hden : (S.Pleft.card : ℚ) + ((S.q - 2 : ℕ) : ℚ) - 2 =
      (S.Pleft.card : ℚ) + (S.q : ℚ) - 4 := by
    have hcast : ((S.q - 2 : ℕ) : ℚ) = (S.q : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ S.q)]
      norm_num
    rw [hcast]; ring
  simpa [hden] using hinst

end

end Paper12
end NumericalSemigroup
