import NumericalSemigroup.Paper16M5Gaps

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.NS

open Paper16.Moments

/-- `{0,6} ∪ [12,∞)`, the first witness in `prop:momentfalse`. -/
def S6 : NS where
  carrier := {n | n = 0 ∨ n = 6 ∨ 12 ≤ n}
  zero_mem := by simp
  add_mem := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rcases ha with (rfl | rfl | ha) <;> rcases hb with (rfl | rfl | hb) <;> omega
  finite_compl := by
    apply (Set.finite_Iic 11).subset
    intro n hn
    simp only [Set.mem_setOf_eq, Set.mem_Iic] at hn ⊢
    by_contra h
    have hn12 : 12 ≤ n := by omega
    apply hn
    exact Or.inr (Or.inr hn12)
  exists_gap := ⟨1, by simp⟩

lemma mult_S6 : S6.mult = 6 := by
  apply le_antisymm
  · apply S6.mult_le (x := 6) ?_ (by norm_num)
    change 6 = 0 ∨ 6 = 6 ∨ 12 ≤ 6
    exact Or.inr (Or.inl rfl)
  · have hm := S6.mult_mem
    have hp := S6.mult_pos
    change S6.mult = 0 ∨ S6.mult = 6 ∨ 12 ≤ S6.mult at hm
    omega

/-- `{0,25} ∪ [27,∞)`, the second witness in `prop:momentfalse`. -/
def S25 : NS where
  carrier := {n | n = 0 ∨ n = 25 ∨ 27 ≤ n}
  zero_mem := by simp
  add_mem := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rcases ha with (rfl | rfl | ha) <;> rcases hb with (rfl | rfl | hb) <;> omega
  finite_compl := by
    apply (Set.finite_Iic 26).subset
    intro n hn
    simp only [Set.mem_setOf_eq, Set.mem_Iic] at hn ⊢
    by_contra h
    have hn27 : 27 ≤ n := by omega
    apply hn
    exact Or.inr (Or.inr hn27)
  exists_gap := ⟨1, by simp⟩

lemma mult_S25 : S25.mult = 25 := by
  apply le_antisymm
  · apply S25.mult_le (x := 25) ?_ (by norm_num)
    change 25 = 0 ∨ 25 = 25 ∨ 27 ≤ 25
    exact Or.inr (Or.inl rfl)
  · have hm := S25.mult_mem
    have hp := S25.mult_pos
    change S25.mult = 0 ∨ S25.mult = 25 ∨ 27 ≤ S25.mult at hm
    omega

/-- The ten gaps of `S6`. -/
def gaps6 : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 9, 10, 11}

lemma gapsFinset_S6 : S6.gapsFinset = gaps6 := by
  ext n
  rw [S6.mem_gapsFinset]
  simp only [gaps6, Finset.mem_insert, Finset.mem_singleton]
  change (¬(n = 0 ∨ n = 6 ∨ 12 ≤ n)) ↔ _
  constructor <;> intro h
  · have hn : n ≠ 0 ∧ n ≠ 6 ∧ n < 12 := by simpa [not_or] using h
    omega
  · push_neg
    omega

/-- The twenty-five gaps of `S25`. -/
def gaps25 : Finset ℕ := insert 26 (Finset.Ico 1 25)

lemma gapsFinset_S25 : S25.gapsFinset = gaps25 := by
  ext n
  rw [S25.mem_gapsFinset]
  simp only [gaps25, Finset.mem_insert, Finset.mem_Ico]
  change (¬(n = 0 ∨ n = 25 ∨ 27 ≤ n)) ↔ _
  constructor <;> intro h
  · have hn : n ≠ 0 ∧ n ≠ 25 ∧ n < 27 := by simpa [not_or] using h
    omega
  · push_neg
    omega

lemma C6_zero : binomialMoment gaps6 0 = 10 := by
  norm_num [binomialMoment, gaps6, Nat.choose]
lemma C6_one : binomialMoment gaps6 1 = 60 := by
  norm_num [binomialMoment, gaps6, Nat.choose]
lemma C6_two : binomialMoment gaps6 2 = 205 := by
  norm_num [binomialMoment, gaps6, Nat.choose]

lemma C25_zero : binomialMoment gaps25 0 = 25 := by
  norm_num [binomialMoment, gaps25, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Nat.choose]
lemma C25_one : binomialMoment gaps25 1 = 326 := by
  norm_num [binomialMoment, gaps25, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Nat.choose]
lemma C25_two : binomialMoment gaps25 2 = 2625 := by
  norm_num [binomialMoment, gaps25, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Nat.choose]
lemma C25_three : binomialMoment gaps25 3 = 15250 := by
  norm_num [binomialMoment, gaps25, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Nat.choose]

/-- The fourth moment is not always nonpositive. -/
theorem tau_four_S6 : tau S6.gapMomentSequence 4 = 5 := by
  have hg : S6.gapMomentSequence = binomialMoment gaps6 := by
    simp only [gapMomentSequence, gapsFinset_S6]
  rw [hg, tau_four, C6_zero, C6_one, C6_two]
  norm_num

/-- The fifth moment is not always positive. -/
theorem tau_five_S25 : tau S25.gapMomentSequence 5 = -1651 := by
  have hg : S25.gapMomentSequence = binomialMoment gaps25 := by
    simp only [gapMomentSequence, gapsFinset_S25]
  rw [hg, tau_five, C25_zero, C25_one, C25_two, C25_three]
  norm_num

theorem moment_sign_claims_false :
    0 < tau S6.gapMomentSequence 4 ∧ tau S25.gapMomentSequence 5 < 0 := by
  rw [tau_four_S6, tau_five_S25]
  norm_num

end NumericalSemigroup.NS
