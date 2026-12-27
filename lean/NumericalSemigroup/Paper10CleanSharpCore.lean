import NumericalSemigroup.Paper10Core

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10CleanSharp

/-- The `(n+1)`-fold symmetric sumset is the pairwise sum of the `n`-fold
sumset with the original set. -/
lemma mem_sumSetN_succ_iff {A : Finset ℕ} {n x : ℕ} :
    x ∈ Paper9.sumSetN A (n + 1) ↔
      ∃ y ∈ Paper9.sumSetN A n, ∃ a ∈ A, x = y + a := by
  classical
  rw [Paper9.mem_sumSetN_iff]
  constructor
  · rintro ⟨u, huA, hucard, rfl⟩
    obtain ⟨a, v, rfl, hvcard⟩ := Multiset.card_eq_succ_iff.mp hucard
    have hvA : ∀ b ∈ v, b ∈ A := by
      intro b hb
      exact huA b (Multiset.mem_cons_of_mem hb)
    have haA : a ∈ A := huA a (Multiset.mem_cons_self a v)
    refine ⟨v.sum, ?_, a, haA, by simp [Multiset.sum_cons, Nat.add_comm]⟩
    rw [Paper9.mem_sumSetN_iff]
    exact ⟨v, hvA, hvcard, rfl⟩
  · rintro ⟨y, hy, a, ha, rfl⟩
    rw [Paper9.mem_sumSetN_iff] at hy
    obtain ⟨v, hvA, hvcard, rfl⟩ := hy
    refine ⟨a ::ₘ v, ?_, ?_, ?_⟩
    · intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hvA b hb
    · simp [hvcard]
    · simp [Multiset.sum_cons, Nat.add_comm]

/-- Pairwise addition of two natural-number closed intervals gives exactly
the closed interval with added endpoints. -/
lemma Paper9_sumPairSet_Icc {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    Paper9.sumPairSet (Finset.Icc a b) (Finset.Icc c d) =
      Finset.Icc (a + c) (b + d) := by
  classical
  ext x
  rw [Paper9.mem_sumPairSet_iff]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hu' := Finset.mem_Icc.mp hu
    have hv' := Finset.mem_Icc.mp hv
    exact Finset.mem_Icc.mpr ⟨Nat.add_le_add hu'.1 hv'.1,
      Nat.add_le_add hu'.2 hv'.2⟩
  · intro hx
    have hx' := Finset.mem_Icc.mp hx
    let u := max a (x - d)
    have hu : u ∈ Finset.Icc a b := by
      apply Finset.mem_Icc.mpr
      dsimp [u]
      by_cases h : a ≤ x - d
      · rw [max_eq_right h]
        constructor <;> omega
      · have h' : x - d ≤ a := Nat.le_of_not_ge h
        rw [max_eq_left h']
        exact ⟨le_rfl, hab⟩
    refine ⟨u, hu, x - u, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      dsimp [u]
      by_cases h : a ≤ x - d
      · rw [max_eq_right h]
        constructor <;> omega
      · have h' : x - d ≤ a := Nat.le_of_not_ge h
        rw [max_eq_left h']
        constructor <;> omega
    · have hux : u ≤ x := by
        dsimp [u]
        by_cases h : a ≤ x - d
        · rw [max_eq_right h]
          omega
        · have h' : x - d ≤ a := Nat.le_of_not_ge h
          rw [max_eq_left h']
          omega
      omega

/-- Every iterated symmetric sumset of a natural-number interval is the
interval obtained by multiplying its endpoints. -/
lemma Paper9_sumSetN_Icc {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    Paper9.sumSetN (Finset.Icc a b) n = Finset.Icc (n * a) (n * b) := by
  classical
  induction n with
  | zero =>
      ext x
      rw [Paper9.mem_sumSetN_iff]
      simp only [Nat.zero_mul, Finset.Icc_self, Finset.mem_singleton]
      constructor
      · rintro ⟨u, -, hucard, husum⟩
        have hu0 : u = 0 := Multiset.card_eq_zero.mp hucard
        simp [hu0] at husum
        exact husum.symm
      · intro hx
        subst x
        exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
      ext x
      rw [mem_sumSetN_succ_iff]
      rw [← Paper9.mem_sumPairSet_iff]
      rw [ih, Paper9_sumPairSet_Icc (Nat.mul_le_mul_left n hab) hab]
      simp [Nat.succ_mul, Nat.add_comm]

/-- The sharp family uses the consecutive interval
`Δ_w = {2w+1, ..., 3w+1}`. -/
def sharpDelta (w : ℕ) : Finset ℕ :=
  Finset.Icc (2 * w + 1) (3 * w + 1)

/-- The interval `Δ_w` is nonempty, with its least endpoint as a member. -/
lemma sharpDelta_nonempty (w : ℕ) : (sharpDelta w).Nonempty := by
  refine ⟨2 * w + 1, Finset.mem_Icc.mpr ?_⟩
  omega

/-- The cardinality of `Δ_w` is `w+1`. -/
lemma sharpDelta_card (w : ℕ) : (sharpDelta w).card = w + 1 := by
  rw [sharpDelta, Nat.card_Icc]
  omega

/-- The two-fold sumset of `Δ_w` is exactly `[4w+2,6w+2]`. -/
lemma sharpDelta_sumSetN_two (w : ℕ) :
    Paper9.sumSetN (sharpDelta w) 2 = Finset.Icc (4 * w + 2) (6 * w + 2) := by
  rw [sharpDelta, Paper9_sumSetN_Icc (by omega : 2 * w + 1 ≤ 3 * w + 1)]
  congr 1 <;> omega

/-- The three-fold sumset of `Δ_w` is exactly `[6w+3,9w+3]`. -/
lemma sharpDelta_sumSetN_three (w : ℕ) :
    Paper9.sumSetN (sharpDelta w) 3 = Finset.Icc (6 * w + 3) (9 * w + 3) := by
  rw [sharpDelta, Paper9_sumSetN_Icc (by omega : 2 * w + 1 ≤ 3 * w + 1)]
  congr 1 <;> omega

/-- The two-fold sumset of `Δ_w` has cardinality `2w+1`. -/
lemma sharpDelta_sumSetN_two_card (w : ℕ) :
    (Paper9.sumSetN (sharpDelta w) 2).card = 2 * w + 1 := by
  rw [sharpDelta_sumSetN_two, Nat.card_Icc]
  omega

/-- The three-fold sumset of `Δ_w` has cardinality `3w+1`. -/
lemma sharpDelta_sumSetN_three_card (w : ℕ) :
    (Paper9.sumSetN (sharpDelta w) 3).card = 3 * w + 1 := by
  rw [sharpDelta_sumSetN_three, Nat.card_Icc]
  omega

/-- The least element of `Δ_w` is `2w+1`. -/
lemma sharpDelta_min (w : ℕ) :
    (sharpDelta w).min' (sharpDelta_nonempty w) = 2 * w + 1 := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [sharpDelta] <;> omega)
  · apply Finset.le_min'
    intro x hx
    exact (Finset.mem_Icc.mp hx).1

/-- The greatest element of `Δ_w` is `3w+1`. -/
lemma sharpDelta_max (w : ℕ) :
    (sharpDelta w).max' (sharpDelta_nonempty w) = 3 * w + 1 := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    exact (Finset.mem_Icc.mp hx).2
  · exact Finset.le_max' _ _ (by simp [sharpDelta] <;> omega)

/-- The numerical invariant formulas in `prop:cleansharp`, stated without any
semigroup interface so that the arithmetic is reusable by the NS wrapper. -/
theorem cleansharp_arithmetic (w : ℕ) :
    4 + (3 * (w + 1) + (2 * w + 1)) = 5 * w + 8 ∧
    9 * w + 4 - 1 - ((w + 1) + (2 * w + 1) + (3 * w + 1)) = 3 * w ∧
    3 * w = 3 * (w + 1) - 3 ∧
    (w + 1) + 1 + 3 * w = 4 * w + 2 ∧
    (9 * w + 4 : ℤ) - 3 * w = 6 * w + 4 ∧
    (w + 2 : ℤ) * (5 * w + 8) - 4 * (6 * w + 4) + (5 * w + 2) =
      5 * w ^ 2 - w + 2 ∧
    ((w + 1) + 1 + 3 * w : ℤ) * (5 * w + 8) - (4 * (9 * w + 4) - (5 * w + 2)) =
      20 * w ^ 2 + 11 * w + 2 := by
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · push_cast
    ring
  constructor
  · push_cast
    ring
  · push_cast
    ring

/-- Positivity of the two Wilf quantities for every `w≥1`. -/
theorem cleansharp_pos {w : ℕ} (hw : 1 ≤ w) :
    0 < (5 * (w : ℤ) ^ 2 - w + 2) ∧
      0 < (20 * (w : ℤ) ^ 2 + 11 * w + 2) := by
  have hwZ : (1 : ℤ) ≤ w := by exact_mod_cast hw
  constructor <;> nlinarith [sq_nonneg ((w : ℤ) - 1)]

/-- Every `S_∞` element has the normal form `j*m+σ`, where `σ` is a sum of
`t≤j` elements of `Δ`. -/
lemma exists_rep_of_Sinf {m n : ℕ} {Δ : Finset ℕ}
    (hn : Paper10.Sinf m Δ n) :
    ∃ j t σ : ℕ, t ≤ j ∧ σ ∈ Paper9.sumSetN Δ t ∧ n = j * m + σ := by
  classical
  rcases hn with ⟨l, hl, rfl⟩
  induction l with
  | nil =>
      refine ⟨0, 0, 0, le_rfl, ?_, by simp⟩
      rw [Paper9.mem_sumSetN_iff]
      exact ⟨0, by simp, rfl, rfl⟩
  | cons a l ih =>
      have ha : a ∈ Paper10.cleanGens m Δ := hl a (by simp)
      have hll : ∀ b ∈ l, b ∈ Paper10.cleanGens m Δ := by
        intro b hb
        exact hl b (by simp [hb])
      obtain ⟨j, t, σ, htj, hσ, hsum⟩ := ih hll
      rw [Paper10.cleanGens, Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · refine ⟨j + 1, t, σ, by omega, hσ, ?_⟩
        simp only [List.sum_cons]
        rw [hsum]
        ring
      · rw [Finset.mem_image] at ha
        obtain ⟨d, hd, rfl⟩ := ha
        refine ⟨j + 1, t + 1, σ + d, by omega, ?_, ?_⟩
        · exact mem_sumSetN_succ_iff.mpr ⟨σ, hσ, d, hd, rfl⟩
        · simp only [List.sum_cons]
          rw [hsum]
          ring

/-- All `s`-fold sumsets of the sharp interval have explicit endpoints. -/
lemma sharpDelta_sumSetN (w s : ℕ) :
    Paper9.sumSetN (sharpDelta w) s =
      Finset.Icc (s * (2 * w + 1)) (s * (3 * w + 1)) := by
  exact Paper9_sumSetN_Icc (by omega) s

/-- `minOf Δ_w` computes to the left endpoint `2w+1`. -/
lemma minOf_sharpDelta (w : ℕ) : Paper10.minOf (sharpDelta w) = 2 * w + 1 := by
  unfold Paper10.minOf
  rw [dif_pos (sharpDelta_nonempty w)]
  exact sharpDelta_min w

/-- `maxOf Δ_w` computes to the right endpoint `3w+1`. -/
lemma maxOf_sharpDelta (w : ℕ) : Paper10.maxOf (sharpDelta w) = 3 * w + 1 := by
  unfold Paper10.maxOf
  rw [dif_pos (sharpDelta_nonempty w)]
  exact sharpDelta_max w

/-- Condition (A), lower inequality, for the sharp family. -/
lemma sharp_conditionA_lower {w : ℕ} (hw : 1 ≤ w) :
    ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      ((s : ℤ) - 1) * ((9 * w + 4 : ℕ) : ℤ) - ((5 * w + 2 : ℕ) : ℤ) ≤
        (s : ℤ) * (Paper10.minOf (sharpDelta w) : ℤ) := by
  rw [minOf_sharpDelta]
  intro s hs1 hs2
  have hs : s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl <;> norm_num <;> push_cast <;> omega

/-- Condition (A), upper inequality, for the sharp family. -/
lemma sharp_conditionA_upper {w : ℕ} (hw : 1 ≤ w) :
    ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      (s : ℤ) * (Paper10.maxOf (sharpDelta w) : ℤ) <
        (s : ℤ) * ((9 * w + 4 : ℕ) : ℤ) - ((5 * w + 2 : ℕ) : ℤ) := by
  rw [maxOf_sharpDelta]
  intro s hs1 hs2
  have hs : s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl <;> norm_num <;> push_cast <;> omega

/-- Condition (B), lower inequality, for the sharp family. -/
lemma sharp_conditionB_lower {w : ℕ} (hw : 1 ≤ w) :
    (((2 : ℕ) : ℤ) - 1) * ((9 * w + 4 : ℕ) : ℤ) - ((5 * w + 2 : ℕ) : ℤ) ≤
      (((2 : ℕ) : ℤ) + 1) * (Paper10.minOf (sharpDelta w) : ℤ) := by
  rw [minOf_sharpDelta]
  norm_num
  push_cast
  omega

/-- Condition (B), upper inequality, for the sharp family. -/
lemma sharp_conditionB_upper {w : ℕ} (hw : 1 ≤ w) :
    (((2 : ℕ) : ℤ) + 1) * (Paper10.maxOf (sharpDelta w) : ℤ) <
      ((2 : ℕ) : ℤ) * ((9 * w + 4 : ℕ) : ℤ) - ((5 * w + 2 : ℕ) : ℤ) := by
  rw [maxOf_sharpDelta]
  norm_num
  push_cast
  omega

/-- Condition (C) for the sharp family: the three exceptional levels avoid
`S_∞`. -/
lemma sharp_conditionC {w : ℕ} (hw : 1 ≤ w) :
    ∀ s : ℕ, 1 ≤ s → s ≤ 2 + 1 → ∀ σ : ℕ,
      σ ∈ Paper9.sumSetN (sharpDelta w) s →
      ¬ Paper10.Sinf (9 * w + 4) (sharpDelta w) ((s - 1) * (9 * w + 4) + σ) := by
  intro s hs1 hs3 σ hσ hn
  obtain ⟨j, t, τ, htj, hτ, hnEq⟩ := exists_rep_of_Sinf hn
  rw [sharpDelta_sumSetN] at hσ hτ
  simp only [Finset.mem_Icc] at hσ hτ
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs with rfl | rfl | rfl
  · have hj : j ≤ 2 := by
      by_contra hj
      have hj3 : 3 ≤ j := by omega
      have hmul : 3 * (9 * w + 4) ≤ j * (9 * w + 4) :=
        Nat.mul_le_mul_right (9 * w + 4) hj3
      norm_num at hnEq hσ
      nlinarith
    interval_cases j <;> interval_cases t <;> norm_num at hnEq hτ <;> omega
  · have hj : j ≤ 2 := by
      by_contra hj
      have hj3 : 3 ≤ j := by omega
      have hmul : 3 * (9 * w + 4) ≤ j * (9 * w + 4) :=
        Nat.mul_le_mul_right (9 * w + 4) hj3
      norm_num at hnEq hσ
      nlinarith
    interval_cases j <;> interval_cases t <;> norm_num at hnEq hτ <;> omega
  · have hj : j ≤ 2 := by
      by_contra hj
      have hj3 : 3 ≤ j := by omega
      have hmul : 3 * (9 * w + 4) ≤ j * (9 * w + 4) :=
        Nat.mul_le_mul_right (9 * w + 4) hj3
      norm_num at hnEq hσ
      nlinarith
    interval_cases j <;> interval_cases t <;> norm_num at hnEq hτ <;> omega

/-- Condition (D) for the sharp family: the integer immediately below the
conductor threshold is not in `S_∞`. -/
lemma sharp_conditionD {w : ℕ} (hw : 1 ≤ w) :
    ¬ Paper10.Sinf (9 * w + 4) (sharpDelta w)
      (2 * 2 * (9 * w + 4) - (5 * w + 2) - 1) := by
  intro hn
  obtain ⟨j, t, τ, htj, hτ, hnEq⟩ := exists_rep_of_Sinf hn
  rw [sharpDelta_sumSetN] at hτ
  simp only [Finset.mem_Icc] at hτ
  have hj : j ≤ 3 := by
    by_contra hj
    have hj4 : 4 ≤ j := by omega
    have hmul := Nat.mul_le_mul_right (9 * w + 4) hj4
    omega
  interval_cases j <;> interval_cases t <;> norm_num at hnEq hτ <;> omega

/-- The full clean-allocation predicate (A)--(D) holds for the sharp family. -/
theorem sharpCleanAlloc {w : ℕ} (hw : 1 ≤ w) :
    Paper10.CleanAlloc 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) := by
  refine ⟨by omega, by omega, by omega, sharpDelta_nonempty w, ?_,
    sharp_conditionA_lower hw, sharp_conditionA_upper hw,
    sharp_conditionB_lower hw, sharp_conditionB_upper hw,
    sharp_conditionC hw, sharp_conditionD hw⟩
  intro d hd
  have hd' := Finset.mem_Icc.mp hd
  constructor <;> omega

end Paper10CleanSharp
end NumericalSemigroup
