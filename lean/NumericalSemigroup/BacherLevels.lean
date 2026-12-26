import NumericalSemigroup.BacherCount

/-!
# Alpha counts, d_q and |L| for Bacher semigroups
-/

open scoped BigOperators
open NumericalSemigroup
open BacherOrdinaryFail

namespace BacherOrdinaryFail
namespace BacherData

variable (D : BacherData)

/-- Every reachable level of a length `k ≤ h` is at most `q`. -/
lemma level_le_q_of_le_h {k : ℕ} (hk : k ≤ D.h) :
    k * D.g / D.m ≤ D.q := by
  have hmul : k * D.g ≤ D.h * D.g := Nat.mul_le_mul_right D.g hk
  have hdivle : k * D.g / D.m ≤ D.h * D.g / D.m := Nat.div_le_div_right hmul
  rw [D.hlevel_h] at hdivle
  exact hdivle

/-- Fiber-sum formula for all Eliahou `alpha i`. -/
lemma alpha_fiber (i : ℕ) :
    D.NS.alpha i =
      ∑ k ∈ Finset.range (D.h + 1),
        if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0 := by
  unfold NumericalSemigroup.NS.alpha
  rw [D.q_eq]
  by_cases hi : i < D.q
  · rw [if_pos hi]
    exact D.Xlevel_card_fiber hi
  · rw [if_neg hi]
    by_cases hieq : i = D.q
    · rw [if_pos hieq]
      subst i
      rw [D.XqMinusP_card]
      symm
      rw [Finset.sum_eq_single D.h]
      · simp [D.hlevel_h]
      · intro k hkmem hne
        have hk_le : k ≤ D.h := by have := Finset.mem_range.1 hkmem; omega
        have hk_lt : k < D.h := by omega
        have hlt := D.level_lt_q_of_lt_h hk_lt
        have hnelevel : k * D.g / D.m ≠ D.q := by omega
        simp [hnelevel]
      · intro hnot
        have hmem : D.h ∈ Finset.range (D.h + 1) :=
          Finset.mem_range.mpr (by omega)
        exact absurd hmem hnot
    · rw [if_neg hieq]
      symm
      apply Finset.sum_eq_zero
      intro k hkmem
      have hk_le : k ≤ D.h := by have := Finset.mem_range.1 hkmem; omega
      have hlevel_le : k * D.g / D.m ≤ D.q := D.level_le_q_of_le_h hk_le
      have hne : k * D.g / D.m ≠ i := by omega
      simp [hne]

/-- `d_q` is the hockey-stick sum of binomial counts. -/
lemma dq_eq_sum_choose :
    D.NS.dq = ∑ k ∈ Finset.range (D.h + 1),
      Nat.choose (D.r + k - 1) k := by
  have hq2 : 2 ≤ D.NS.q := by rw [D.q_eq]; have := D.hq4; omega
  rw [N2Assembly.dq_eq_sum_alpha D.NS hq2, D.q_eq]
  calc
    (∑ i ∈ Finset.range (D.q + 1), D.NS.alpha i)
        = ∑ i ∈ Finset.range (D.q + 1),
            ∑ k ∈ Finset.range (D.h + 1),
              (if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          exact D.alpha_fiber i
    _ = ∑ k ∈ Finset.range (D.h + 1),
            ∑ i ∈ Finset.range (D.q + 1),
              (if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0) :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.range (D.h + 1), Nat.choose (D.r + k - 1) k := by
          apply Finset.sum_congr rfl
          intro k hkmem
          have hk_le : k ≤ D.h := by have := Finset.mem_range.1 hkmem; omega
          have hlevel_le : k * D.g / D.m ≤ D.q := D.level_le_q_of_le_h hk_le
          rw [Finset.sum_eq_single (k * D.g / D.m)]
          · simp
          · intro i _ hne
            have hne' : k * D.g / D.m ≠ i := fun h => hne h.symm
            simp [hne']
          · intro hnot
            have hmem : k * D.g / D.m ∈ Finset.range (D.q + 1) :=
              Finset.mem_range.mpr (by omega)
            exact absurd hmem hnot

/-- Closed hockey-stick form `d_q = C(h+r,r)`. -/
lemma dq_eq_choose :
    D.NS.dq = Nat.choose (D.h + D.r) D.r := by
  rw [D.dq_eq_sum_choose]
  have hr1 : 1 ≤ D.r := by have := D.hr2; omega
  have hsum : (∑ k ∈ Finset.range (D.h + 1), Nat.choose (D.r + k - 1) k) =
      ∑ k ∈ Finset.range (D.h + 1), Nat.choose (k + (D.r - 1)) (D.r - 1) := by
    apply Finset.sum_congr rfl
    intro k _
    have harg : D.r + k - 1 = k + (D.r - 1) := by omega
    rw [harg, Nat.choose_symm_add]
  rw [hsum]
  have h := Nat.sum_range_add_choose D.h (D.r - 1)
  have hang : D.h + (D.r - 1) + 1 = D.h + D.r := by omega
  have hkang : D.r - 1 + 1 = D.r := by omega
  simpa [hang, hkang] using h

/-- `|L|` as the finite binomial-weighted level sum. -/
lemma L_card_eq_sum :
    D.NS.L.card =
      ∑ k ∈ Finset.range D.h,
        (D.q - k * D.g / D.m) * Nat.choose (D.r + k - 1) k := by
  have hq2 : 2 ≤ D.NS.q := by rw [D.q_eq]; have := D.hq4; omega
  have hstep : (∑ i ∈ Finset.range D.q, (D.q - i) * D.NS.alpha i) =
      ∑ k ∈ Finset.range (D.h + 1),
        ∑ i ∈ Finset.range D.q,
          (D.q - i) * (if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0) := by
    calc
      (∑ i ∈ Finset.range D.q, (D.q - i) * D.NS.alpha i)
          = ∑ i ∈ Finset.range D.q,
              (D.q - i) * (∑ k ∈ Finset.range (D.h + 1),
                (if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [D.alpha_fiber i]
      _ = ∑ i ∈ Finset.range D.q,
              ∑ k ∈ Finset.range (D.h + 1),
                (D.q - i) * (if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (D.h + 1),
              ∑ i ∈ Finset.range D.q,
                (D.q - i) * (if k * D.g / D.m = i then Nat.choose (D.r + k - 1) k else 0) :=
            Finset.sum_comm
  rw [N2Assembly.L_card_eq_sum_alpha D.NS hq2, D.q_eq, hstep]
  rw [Finset.sum_range_succ]
  have hlast : (∑ i ∈ Finset.range D.q,
      (D.q - i) * (if D.h * D.g / D.m = i then
        Nat.choose (D.r + D.h - 1) D.h else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi_lt : i < D.q := Finset.mem_range.1 hi
    have hne : D.h * D.g / D.m ≠ i := by rw [D.hlevel_h]; omega
    simp [hne]
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro k hkmem
  have hk_lt : k < D.h := Finset.mem_range.1 hkmem
  have hlev_lt : k * D.g / D.m < D.q := D.level_lt_q_of_lt_h hk_lt
  rw [Finset.sum_eq_single (k * D.g / D.m)]
  · simp
  · intro i _ hne
    have hne' : k * D.g / D.m ≠ i := fun h => hne h.symm
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_range.mpr hlev_lt) hnot

end BacherData
end BacherOrdinaryFail
