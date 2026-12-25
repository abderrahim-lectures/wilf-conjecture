import NumericalSemigroup.Q7BridgeRow

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

noncomputable def yRFrom (r : Rec) (k : Nat) : ℚ :=
  if 2 ≤ k ∧ k ≤ 7 then
    -((r.rsumW.getD (k - 2) 0 : ℚ) / (r.L : ℚ))
  else 0

noncomputable def yHFrom (r : Rec) (w rr : Nat) : ℚ :=
  if 2 ≤ rr ∧ rr ≤ 7 ∧ 1 ≤ w ∧ w ≤ 7 then
    -((rowWeight (r.hW.getD (rr - 2) []) w : ℚ) / (r.L : ℚ))
  else 0

lemma yRFrom_nonpos (r : Rec) (k : Nat) : yRFrom r k ≤ 0 := by
  unfold yRFrom
  split_ifs
  · have hLpos : 0 ≤ (r.L : ℚ) := by positivity
    have hw : 0 ≤ (r.rsumW.getD (k - 2) 0 : ℚ) := by positivity
    have hdiv : 0 ≤ (r.rsumW.getD (k - 2) 0 : ℚ) / (r.L : ℚ) := by
      by_cases hL : (r.L : ℚ) = 0
      · simp [hL]
      · exact div_nonneg hw (le_of_lt (lt_of_le_of_ne hLpos (Ne.symm hL)))
    linarith
  · rfl

lemma yHFrom_nonpos (r : Rec) (w rr : Nat) : yHFrom r w rr ≤ 0 := by
  unfold yHFrom
  split_ifs
  · have hw : 0 ≤ (rowWeight (r.hW.getD (rr - 2) []) w : ℚ) := by positivity
    have hLpos : 0 ≤ (r.L : ℚ) := by positivity
    by_cases hL : (r.L : ℚ) = 0
    · simp [hL]
    · have : 0 ≤ (rowWeight (r.hW.getD (rr - 2) []) w : ℚ) / (r.L : ℚ) :=
        div_nonneg hw (le_of_lt (lt_of_le_of_ne hLpos (Ne.symm hL)))
      linarith
  · rfl

lemma yHFrom_zero_ge_eight (r : Rec) (w rr : Nat) (hrr : 8 ≤ rr) :
    yHFrom r w rr = 0 := by
  unfold yHFrom
  rw [if_neg (by omega)]

lemma hCoeff_yHFrom (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (r : Rec) (hL : 0 < r.L) (hlen : r.hW.length = 6)
    {rr j : Nat} (hr2 : 2 ≤ rr) (hr7 : rr ≤ 7)
    (hj2 : 2 ≤ j) (hj7 : j ≤ 7) :
    (r.L : ℚ) * Paper5Q7Sound.hCoeff (fun w => GeneralProfileBands.gBand S w 1) (yHFrom r) rr j =
      (innerNeg (profileP S) (r.hW.getD (rr - 1) []) rr j : ℚ) -
      (innerPos (r.hW.getD (rr - 2) []) rr j : ℚ) := by
  have hLne : (r.L : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hL
  have hrow6 : r.hW.getD (rr - 1) [] = [] ∨ rr - 1 < 6 := by
    by_cases h : rr - 1 < 6
    · exact Or.inr h
    · left
      have hge : r.hW.length ≤ rr - 1 := by omega
      exact List.getD_eq_default _ _ hge
  unfold Paper5Q7Sound.hCoeff innerNeg innerPos
  rw [Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hw7 : w ≤ 7 := (Finset.mem_Icc.mp hw).2
  have hmincond : (j ≤ min 7 (rr + w - 1)) ↔ j ≤ rr + w - 1 := by
    rw [le_min_iff]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨hj7, h⟩
  by_cases hcond : j ≤ rr + w - 1
  · have hcond' : j ≤ min 7 (rr + w - 1) := hmincond.mpr hcond
    simp only [hcond, hcond', if_true]
    have hpos : yHFrom r w rr =
        -((rowWeight (r.hW.getD (rr - 2) []) w : ℚ) / (r.L : ℚ)) := by
      unfold yHFrom
      rw [if_pos (by omega)]
    have hneg : yHFrom r w (rr + 1) =
        -((rowWeight (r.hW.getD (rr - 1) []) w : ℚ) / (r.L : ℚ)) := by
      unfold yHFrom
      by_cases hle : rr + 1 ≤ 7
      · rw [if_pos (by omega)]
        have hidx : rr + 1 - 2 = rr - 1 := by omega
        rw [hidx]
      · rw [if_neg (by omega)]
        have hge : r.hW.length ≤ rr - 1 := by omega
        have hget : r.hW.getD (rr - 1) [] = [] := List.getD_eq_default _ _ hge
        rw [hget]
        simp [rowWeight]
    have hH1 : GeneralProfileBands.gBand S w 1 = H1 (profileP S) w :=
      gBand_eq_H1 S hq hp6 hw
    rw [hpos, hneg, hH1]
    field_simp [hLne]
    push_cast
    ring
  · have hcond' : ¬(j ≤ min 7 (rr + w - 1)) := fun h => hcond (hmincond.mp h)
    simp only [hcond, hcond', if_false]
    ring

end Q7Bridge
