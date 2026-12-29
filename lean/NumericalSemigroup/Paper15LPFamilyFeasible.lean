import NumericalSemigroup.Paper15LPArithmetic
/-!
# Paper 15: feasibility of the LP family's level-profile LP

For this family only the single type consisting of `r` level-one terms is
active.  Its window contains `r+1`.  The constraints below are exactly the
capacity/degree and level equations of `lem:lpfeasible`, followed by every
condensed-Macaulay inequality of `lem:lpmacaulay`, specialized to that single
active type.
-/

open scoped BigOperators
open Finset
namespace NumericalSemigroup
namespace Paper15
noncomputable section

/-- Band Hilbert function in the single-type LP.  The degree-one value is
`A`; higher values are the unique active variable when the band includes it. -/
def lpBand (q A : ℕ) (x : ℕ → ℕ → ℝ) (w r : ℕ) : ℝ :=
  if r = 1 then (A : ℝ)
  else if 2 ≤ w ∧ 2 ≤ r ∧ r ≤ q - 1 then x r (r + 1) else 0

/-- Feasibility of the level-profile Hilbert--Macaulay LP restricted to the
single active types of `def:lpfamily`. -/
def LPFamilyFeasible (q A : ℕ) : Prop :=
  ∃ x : ℕ → ℕ → ℝ,
    (∀ r j, 0 ≤ x r j) ∧
    (∀ r j, ¬ (2 ≤ r ∧ r ≤ q - 1 ∧ j = r + 1) → x r j = 0) ∧
    (∀ r, 2 ≤ r → r ≤ q →
      (if r = q then 0 else x r (r + 1)) ≤ (Nat.choose (A + r - 1) r : ℝ)) ∧
    (∀ j, 2 ≤ j → j ≤ q →
      (if j = 2 then 0 else x (j - 1) j) = (lpAlpha A j : ℝ)) ∧
    (∀ w r, 1 ≤ w → w ≤ q → 2 ≤ r → r ≤ q →
      (r : ℝ) * lpBand q A x w r ≤
        ((A : ℝ) + r - 1) * lpBand q A x w (r - 1))


/-- The explicit single-type point from the proof of `prop:lpfamily`. -/
def lpPoint (q A r j : ℕ) : ℝ :=
  if 2 ≤ r ∧ r ≤ q - 1 ∧ j = r + 1 then (Nat.choose (A + r - 1) r : ℝ) else 0

lemma lpPoint_nonneg (q A r j : ℕ) : 0 ≤ lpPoint q A r j := by
  unfold lpPoint
  split_ifs <;> positivity

lemma lpBand_nonneg (q A w r : ℕ) :
    0 ≤ lpBand q A (lpPoint q A) w r := by
  unfold lpBand
  split_ifs <;> try positivity
  exact lpPoint_nonneg q A r (r + 1)


lemma lpPoint_eq {q A r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q - 1) :
    lpPoint q A r (r + 1) = (Nat.choose (A + r - 1) r : ℝ) := by
  simp [lpPoint, hr2, hrq]

lemma lpPoint_eq_zero {q A r j : ℕ}
    (h : ¬ (2 ≤ r ∧ r ≤ q - 1 ∧ j = r + 1)) : lpPoint q A r j = 0 := by
  simp [lpPoint, h]

lemma choose_three_macaulay (A : ℕ) :
    Nat.choose (A + 2) 3 * 3 = (A + 2) * Nat.choose (A + 1) 2 := by
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  nlinarith

lemma choose_four_macaulay (A : ℕ) :
    Nat.choose (A + 3) 4 * 4 = (A + 3) * Nat.choose (A + 2) 3 := by
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  have h4 := choose_four_rec A
  nlinarith

lemma choose_five_macaulay (A : ℕ) :
    Nat.choose (A + 4) 5 * 5 = (A + 4) * Nat.choose (A + 3) 4 := by
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  have h4 := choose_four_rec A
  have h5 := choose_five_rec A
  nlinarith

lemma lpPoint_band_macaulay {q A w r : ℕ}
    (hq : q = 4 ∨ q = 5 ∨ q = 6) (hw : 1 ≤ w) (hr : 2 ≤ r) (hrq : r ≤ q) :
    (r : ℝ) * lpBand q A (lpPoint q A) w r ≤
      ((A : ℝ) + r - 1) * lpBand q A (lpPoint q A) w (r - 1) := by
  have hq4 : 4 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  by_cases hw1 : w = 1
  · subst w
    by_cases hr2 : r = 2
    · subst r
      norm_num [lpBand]
      have hnon : (0 : ℝ) ≤ ((A : ℝ) + 1) * A :=
        mul_nonneg (by positivity) (by positivity)
      convert hnon using 1 <;> ring
    · have hr3 : 3 ≤ r := by omega
      simp [lpBand, hr, show r ≠ 1 by omega, show r - 1 ≠ 1 by omega]
  · have hw2 : 2 ≤ w := by omega
    by_cases hrq' : r = q
    · subst r
      have hl : (q : ℝ) * lpBand q A (lpPoint q A) w q = 0 := by
        simp [lpBand, hw2, hr, show q ≠ 1 by omega, show ¬ q ≤ q - 1 by omega]
      rw [hl]
      have hb := lpBand_nonneg q A w (q - 1)
      have hA0 : (0 : ℝ) ≤ A := by positivity
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have hq4R : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      have hc : (0 : ℝ) ≤ (A : ℝ) + q - 1 := by linarith
      exact mul_nonneg hc hb
    · have hrle : r ≤ q - 1 := by omega
      have hr6 : r ≤ 5 := by rcases hq with rfl | rfl | rfl <;> omega
      have hrcases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hrcases with rfl | rfl | rfl | rfl
      · simp [lpBand, lpPoint, hw2, show 2 ≤ q - 1 by omega]
        have h0 : (Nat.choose (A + 1) 2 : ℝ) * 2 = ((A : ℝ) + 1) * A := by
          exact_mod_cast choose_two_rec A
        have h : (2 : ℝ) * (Nat.choose (A + 1) 2 : ℝ) = ((A : ℝ) + 1) * A := by
          nlinarith
        convert h.le using 1 <;> ring
      · simp [lpBand, lpPoint, hw2, show 2 ≤ q - 1 by omega, show 3 ≤ q - 1 by omega]
        have h0 : (Nat.choose (A + 2) 3 : ℝ) * 3 =
            ((A : ℝ) + 2) * (Nat.choose (A + 1) 2 : ℝ) := by
          exact_mod_cast choose_three_macaulay A
        have h : (3 : ℝ) * (Nat.choose (A + 2) 3 : ℝ) =
            ((A : ℝ) + 2) * (Nat.choose (A + 1) 2 : ℝ) := by
          nlinarith
        convert h.le using 1 <;> ring
      · simp [lpBand, lpPoint, hw2, show 2 ≤ q - 1 by omega,
          show 3 ≤ q - 1 by omega, show 4 ≤ q - 1 by omega]
        have h0 : (Nat.choose (A + 3) 4 : ℝ) * 4 =
            ((A : ℝ) + 3) * (Nat.choose (A + 2) 3 : ℝ) := by
          exact_mod_cast choose_four_macaulay A
        have h : (4 : ℝ) * (Nat.choose (A + 3) 4 : ℝ) =
            ((A : ℝ) + 3) * (Nat.choose (A + 2) 3 : ℝ) := by
          nlinarith
        convert h.le using 1 <;> ring
      · simp [lpBand, lpPoint, hw2, show 2 ≤ q - 1 by omega,
          show 3 ≤ q - 1 by omega, show 4 ≤ q - 1 by omega, show 5 ≤ q - 1 by omega]
        have h0 : (Nat.choose (A + 4) 5 : ℝ) * 5 =
            ((A : ℝ) + 4) * (Nat.choose (A + 3) 4 : ℝ) := by
          exact_mod_cast choose_five_macaulay A
        have h : (5 : ℝ) * (Nat.choose (A + 4) 5 : ℝ) =
            ((A : ℝ) + 4) * (Nat.choose (A + 3) 4 : ℝ) := by
          nlinarith
        convert h.le using 1 <;> ring

/-- The LP feasibility assertion in `prop:lpfamily`, witnessed explicitly. -/
theorem lpFamily_feasible {q A : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6) :
    LPFamilyFeasible q A := by
  refine ⟨lpPoint q A, lpPoint_nonneg q A, ?_, ?_, ?_, ?_⟩
  · intro r j h
    exact lpPoint_eq_zero h
  · intro r hr2 hrq
    by_cases hr : r = q
    · simp [hr]
    · have hrle : r ≤ q - 1 := by omega
      rw [if_neg hr, lpPoint_eq hr2 hrle]
  · intro j hj2 hjq
    by_cases hj : j = 2
    · subst j
      simp [lpAlpha]
    · have hj3 : 3 ≤ j := by omega
      have hrle : j - 1 ≤ q - 1 := by omega
      have hp := lpPoint_eq (q := q) (A := A) (r := j - 1)
        (by omega : 2 ≤ j - 1) hrle
      have hjform : j - 1 + 1 = j := by omega
      rw [hjform] at hp
      rw [if_neg hj, hp]
      have hform : lpAlpha A j = Nat.choose (A + j - 2) (j - 1) := by
        simp [lpAlpha, show j ≠ 0 by omega, show j ≠ 1 by omega, hj]
      rw [hform]
      congr 2 <;> omega
  · intro w r hw hwq hr hrq
    exact lpPoint_band_macaulay hq hw hr hrq


/-- **Proposition `prop:lpfamily`**.  The remainder is zero.  `RowArith`
includes `(N1)--(N5)`, the sharpened capacities, exact criterion and depth
bounds used by the project; `LPFamilyFeasible` is the explicit level-profile
Hilbert--Macaulay LP. -/
theorem prop_lpfamily {q A : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6)
    (hA : 4 ≤ A) :
    (def_lpfamily q A).W0 0 = Phi q (def_lpfamily q A).n ∧
      Phi q (def_lpfamily q A).n < 0 ∧
      (def_lpfamily q A).W0T 0 = Phi (q - 1) (def_lpfamily q A).nT ∧
      0 < lpWT (def_lpfamily q A) ∧
      RowArith (def_lpfamily q A).Lsum (def_lpfamily q A) 0 ∧
      LPFamilyFeasible q A := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  have hW : (def_lpfamily q A).W0 0 = Phi q (A + 1) := by
    rcases hq with rfl | rfl | rfl
    · exact lp4_W0 A
    · exact lp5_W0 A
    · exact lp6_W0 A
  have hWT : (def_lpfamily q A).W0T 0 = Phi (q - 1) (A + 1) := by
    rcases hq with rfl | rfl | rfl
    · exact lp4_W0T A
    · exact lp5_W0T A
    · exact lp6_W0T A
  refine ⟨?_, ?_, ?_, ?_, lp_rowArith hq hA, lpFamily_feasible hq⟩
  · rw [def_lpfamily_n hq2, hW]
  · rw [def_lpfamily_n hq2]
    rcases hq with rfl | rfl | rfl
    · exact lp4_phi_neg hA
    · exact lp5_phi_neg hA
    · exact lp6_phi_neg hA
  · rw [def_lpfamily_nT hq2, hWT]
  · rcases hq with rfl | rfl | rfl
    · exact lp4_WT_pos hA
    · exact lp5_WT_pos hA
    · exact lp6_WT_pos hA

end
end Paper15
end NumericalSemigroup
