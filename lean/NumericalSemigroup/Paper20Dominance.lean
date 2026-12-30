import Mathlib
import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper13Residue

/-!
# Paper 20, Section 4--5: dominance-failing arithmetic and residue closure

This module records the real-arithmetic proposition `prop:dominancefails`
(with its helper estimates), proves the residue closure lemma `lem:closure3`,
and provides the Section 5 statement predicates.  The helper lemmas for the
rational dominance inequality are proved over `ℝ`; no floating point is used
in any certificate assertion.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## Arithmetic helpers for `prop:dominancefails` -/

/-- The coefficient `g` in Proposition `prop:dominancefails`. -/
def dominanceG (A : ℕ) : ℝ :=
  if A = 1 then 1 else 1 / ((A : ℝ) - 1)

/-- The large-deficit contribution `Δ₀ = kq - ∑ Aᵢ`. -/
def dominanceDelta0 (k q : ℕ) (A : ℕ → ℕ) : ℝ :=
  (k : ℝ) * (q : ℝ) - ∑ i ∈ Finset.range k, (A i : ℝ)

/-- The largest residual deficit `R_max = ∑ Aᵢ - (k-2)q - 1`. -/
def dominanceRmax (k q : ℕ) (A : ℕ → ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, (A i : ℝ)) - ((k : ℝ) - 2) * (q : ℝ) - 1

/-- The sum of the coefficients `g(Aᵢ)`. -/
def dominanceGSum (k : ℕ) (A : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, dominanceG (A i)

/-- `g` is at most one on its intended domain. -/
lemma dominanceG_le_one {A : ℕ} (hA : 1 ≤ A) : dominanceG A ≤ 1 := by
  by_cases hA1 : A = 1
  · simp [dominanceG, hA1]
  · have hA2 : 2 ≤ A := by omega
    have hden : (1 : ℝ) ≤ (A : ℝ) - 1 := by exact_mod_cast (show 1 ≤ A - 1 by omega)
    rw [dominanceG, if_neg hA1]
    exact (div_le_iff₀ (by linarith : (0 : ℝ) < (A : ℝ) - 1)).2 (by linarith)

/-- Larger natural parameters give no larger coefficient. -/
lemma dominanceG_antitone {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    dominanceG B ≤ dominanceG A := by
  by_cases hA1 : A = 1
  · subst A
    simpa [dominanceG] using dominanceG_le_one (A := B) (by omega)
  · have hB1 : B ≠ 1 := by omega
    have hA2 : 2 ≤ A := by omega
    have hden : (0 : ℝ) < (A : ℝ) - 1 := by exact_mod_cast (show 0 < A - 1 by omega)
    rw [dominanceG, dominanceG, if_neg hA1, if_neg hB1]
    apply one_div_le_one_div_of_le hden
    have hABR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
    linarith

/-- Concavity in `R` reduces the target inequality to its two endpoints.
This is an algebraic secant argument, so no calculus library is needed. -/
lemma dominance_bound_of_endpoints {q D R M B G : ℝ}
    (hq : 0 ≤ q) (hD : 0 < q + D) (hR : 0 ≤ R) (hRM : R ≤ M)
    (h0 : B ≤ 20 * D / (q + D))
    (hM : B + M * G ≤ 20 * (D + M) / (q + D + M)) :
    B + R * G ≤ 20 * (D + R) / (q + D + R) := by
  have hM0 : 0 ≤ M := hR.trans hRM
  by_cases hMz : M = 0
  · have hRz : R = 0 := le_antisymm (by simpa [hMz] using hRM) hR
    simpa [hRz] using h0
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
    have hRden : 0 < q + D + R := by linarith
    have hMden : 0 < q + D + M := by linarith
    let t : ℝ := R / M
    have ht0 : 0 ≤ t := div_nonneg hR hM0
    have ht1 : t ≤ 1 := (div_le_one hMpos).2 hRM
    have hlinear : B + R * G = (1 - t) * B + t * (B + M * G) := by
      dsimp [t]
      field_simp
      ring
    have hchord : (1 - t) * B + t * (B + M * G) ≤
        (1 - t) * (20 * D / (q + D)) +
          t * (20 * (D + M) / (q + D + M)) := by
      have hleft := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 ht1)
      have hright := mul_le_mul_of_nonneg_left hM ht0
      linarith
    have hsecant :
        (1 - t) * (20 * D / (q + D)) +
            t * (20 * (D + M) / (q + D + M)) =
          20 * (D + R) / (q + D + R) -
            20 * q * R * (M - R) /
              ((q + D) * (q + D + R) * (q + D + M)) := by
      dsimp [t]
      field_simp
      ring
    have hrem : 0 ≤ 20 * q * R * (M - R) /
        ((q + D) * (q + D + R) * (q + D + M)) := by
      positivity
    rw [hlinear]
    linarith

/-- The common right-endpoint estimate at `R = R_max`. -/
lemma dominance_right_common {q : ℝ} (hq : 41 ≤ q) :
    (57 : ℝ) / 5 ≤ 20 * (2 * q - 1) / (3 * q - 1) := by
  have hden : 0 < 3 * q - 1 := by linarith
  apply (le_div_iff₀ hden).2
  nlinarith

/-- The one-variable bound behind `k = 2`. -/
lemma dominance_two_aux (u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 2 * u + 3) :
    3 + ((u : ℝ) + (v : ℝ) + 1) * (1 / (u : ℝ) + 1 / (v : ℝ)) ≤ 57 / 5 := by
  by_cases hu4 : 4 ≤ u
  · have huR : (4 : ℝ) ≤ u := by exact_mod_cast hu4
    have hvR : (u : ℝ) ≤ v := by exact_mod_cast huv
    have hvR' : (v : ℝ) ≤ 2 * (u : ℝ) + 3 := by exact_mod_cast hv
    have hu0 : (0 : ℝ) < u := by linarith
    have hv0 : (0 : ℝ) < v := by linarith
    have hinv : 1 / (v : ℝ) ≤ 1 / (u : ℝ) := one_div_le_one_div_of_le hu0 hvR
    have hmain : ((u : ℝ) + (v : ℝ) + 1) * (1 / (u : ℝ) + 1 / (v : ℝ)) ≤
        2 * ((u : ℝ) + (v : ℝ) + 1) / (u : ℝ) := by
      have hnonneg : 0 ≤ (u : ℝ) + (v : ℝ) + 1 := by positivity
      calc
        _ ≤ ((u : ℝ) + (v : ℝ) + 1) * (2 / (u : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hnonneg
          calc
            1 / (u : ℝ) + 1 / (v : ℝ) ≤ 1 / (u : ℝ) + 1 / (u : ℝ) :=
              add_le_add (le_refl (1 / (u : ℝ))) hinv
            _ = 2 / (u : ℝ) := by ring
        _ = 2 * ((u : ℝ) + (v : ℝ) + 1) / (u : ℝ) := by ring
    have hquot : 2 * ((u : ℝ) + (v : ℝ) + 1) / (u : ℝ) ≤ 8 := by
      apply (div_le_iff₀ hu0).2
      nlinarith
    linarith
  · have hu13 : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu13 with rfl | rfl | rfl <;> interval_cases v <;> norm_num

set_option maxHeartbeats 1200000 in
lemma dominance_k4
    (q : ℕ) (A : ℕ → ℕ) (hq : 41 ≤ (q : ℝ))
    (hApos : ∀ i, i < 4 → 1 ≤ A i)
    (hsort : ∀ i j, i ≤ j → j < 4 → A i ≤ A j)
    (hAle : ∀ i, i < 4 → 2 * A i ≤ q + 1)
    (hdom : A 1 ≤ 2 * A 0 + 2)
    (hRmax : 0 ≤ dominanceRmax 4 q A)
    (R : ℝ) (hR0 : 0 ≤ R) (hRM : R ≤ dominanceRmax 4 q A) :
    ((Nat.choose (4 + 1) 2 : ℕ) : ℝ) + R * dominanceGSum 4 A ≤
      20 * (dominanceDelta0 4 q A + R) /
        ((q : ℝ) + dominanceDelta0 4 q A + R) := by
  -- expand definitions
  have hG : dominanceGSum 4 A =
      dominanceG (A 0) + dominanceG (A 1) + dominanceG (A 2) + dominanceG (A 3) := by
    unfold dominanceGSum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hD : dominanceDelta0 4 q A =
      (4:ℝ)*(q:ℝ) - ((A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)+(A 3:ℝ)) := by
    unfold dominanceDelta0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast
    ring
  have hM : dominanceRmax 4 q A =
      ((A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)+(A 3:ℝ)) - (2:ℝ)*(q:ℝ) - 1 := by
    unfold dominanceRmax
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast
    ring
  have hB : ((Nat.choose (4 + 1) 2 : ℕ) : ℝ) = 10 := by
    have hb : Nat.choose 5 2 = 10 := by decide
    rw [show (4+1:ℕ) = 5 from rfl, hb]; norm_num
  -- individual bounds
  have hA0le : (A 0 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 0 (by norm_num)
    have hR : (2 * A 0 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    push_cast at hR
    nlinarith
  have hA1le : (A 1 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 1 (by norm_num)
    have hR : (2 * A 1 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    push_cast at hR
    nlinarith
  have hA2le : (A 2 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 2 (by norm_num)
    have hR : (2 * A 2 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    push_cast at hR
    nlinarith
  have hA3le : (A 3 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 3 (by norm_num)
    have hR : (2 * A 3 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    push_cast at hR
    nlinarith
  have hA1dom : (A 1 : ℝ) ≤ 2*(A 0 : ℝ) + 2 := by exact_mod_cast hdom
  have hSge : (2:ℝ)*(q:ℝ) + 1 ≤ (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)+(A 3:ℝ) := by
    rw [hM] at hRmax; linarith
  have hSle2 : (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)+(A 3:ℝ) ≤ 2*(q:ℝ)+2 := by linarith
  have hMle1 : dominanceRmax 4 q A ≤ 1 := by rw [hM]; linarith
  have hA0ge13 : (13:ℝ) ≤ (A 0:ℝ) := by
    have hA01 : (A 0:ℝ) ≤ (A 1:ℝ) := by exact_mod_cast hsort 0 1 (by norm_num) (by norm_num)
    nlinarith
  have hA0ge2 : 2 ≤ A 0 := by exact_mod_cast (show (2:ℝ) ≤ (A 0:ℝ) by linarith)
  have hsort01 : A 0 ≤ A 1 := hsort 0 1 (by norm_num) (by norm_num)
  have hsort02 : A 0 ≤ A 2 := hsort 0 2 (by norm_num) (by norm_num)
  have hsort03 : A 0 ≤ A 3 := hsort 0 3 (by norm_num) (by norm_num)
  have hA0ne1 : A 0 ≠ 1 := by omega
  have hg0 : dominanceG (A 0) = 1 / ((A 0 : ℝ) - 1) := by
    unfold dominanceG; rw [if_neg hA0ne1]
  have hg1 : dominanceG (A 1) ≤ dominanceG (A 0) :=
    dominanceG_antitone (by omega) hsort01
  have hg2 : dominanceG (A 2) ≤ dominanceG (A 0) :=
    dominanceG_antitone (by omega) hsort02
  have hg3 : dominanceG (A 3) ≤ dominanceG (A 0) :=
    dominanceG_antitone (by omega) hsort03
  have hGle : dominanceGSum 4 A ≤ 4 * (1 / ((A 0 : ℝ) - 1)) := by
    rw [hG]; rw [hg0] at hg1 hg2 hg3 ⊢; linarith
  have hA0m1 : (12:ℝ) ≤ (A 0:ℝ) - 1 := by linarith
  have hGle13 : dominanceGSum 4 A ≤ 1/3 := by
    have hinv : 1 / ((A 0:ℝ) - 1) ≤ 1/12 :=
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 12) hA0m1
    nlinarith
  have hMG : dominanceRmax 4 q A * dominanceGSum 4 A ≤ 1/3 := by
    have hG0 : 0 ≤ dominanceGSum 4 A := by
      unfold dominanceGSum
      apply Finset.sum_nonneg; intro i hi
      have hi4 : i < 4 := Finset.mem_range.mp hi
      have hAi : 1 ≤ A i := hApos i hi4
      unfold dominanceG
      by_cases h1 : A i = 1
      · simp [h1]
      · have hden : (0:ℝ) < (A i:ℝ) - 1 := by
          have : 2 ≤ A i := by omega
          exact_mod_cast (show 0 < A i - 1 by omega)
        rw [if_neg h1]
        exact div_nonneg (by norm_num) (le_of_lt hden)
    have hM0 := hRmax
    nlinarith
  have hleft : ((Nat.choose (4 + 1) 2 : ℕ) : ℝ) +
      dominanceRmax 4 q A * dominanceGSum 4 A ≤ 57/5 := by
    rw [hB]; linarith
  have hright := dominance_right_common (q := (q:ℝ)) hq
  -- apply endpoint lemma
  have hDpos : 0 < (q:ℝ) + dominanceDelta0 4 q A := by
    rw [hD]; nlinarith
  have h0 : ((Nat.choose (4 + 1) 2 : ℕ) : ℝ) ≤
      20 * dominanceDelta0 4 q A / ((q:ℝ) + dominanceDelta0 4 q A) := by
    rw [hB, le_div_iff₀ hDpos]
    have : dominanceDelta0 4 q A ≥ 2*(q:ℝ)-2 := by rw [hD]; linarith
    nlinarith
  have hMend : ((Nat.choose (4 + 1) 2 : ℕ) : ℝ) +
      dominanceRmax 4 q A * dominanceGSum 4 A ≤
      20 * (dominanceDelta0 4 q A + dominanceRmax 4 q A) /
        ((q:ℝ) + dominanceDelta0 4 q A + dominanceRmax 4 q A) := by
    have hDM : dominanceDelta0 4 q A + dominanceRmax 4 q A = 2*(q:ℝ) - 1 := by
      rw [hD, hM]; ring
    have hdenq : (q:ℝ) + dominanceDelta0 4 q A + dominanceRmax 4 q A =
        3*(q:ℝ) - 1 := by linarith [hDM]
    rw [hDM, hdenq]
    have hden : (0:ℝ) < 3*(q:ℝ) - 1 := by linarith
    rw [le_div_iff₀ hden]
    have hleft' : ((Nat.choose (4 + 1) 2 : ℕ) : ℝ) +
        dominanceRmax 4 q A * dominanceGSum 4 A ≤ 57/5 := hleft
    rw [hB] at hleft'
    have hrightm : (57/5) * (3*(q:ℝ) - 1) ≤ 20 * (2*(q:ℝ) - 1) := by
      have h := hright
      rw [le_div_iff₀ hden] at h
      linarith
    have hmul := mul_le_mul_of_nonneg_right hleft' (le_of_lt hden)
    rw [hB]
    linarith
  exact dominance_bound_of_endpoints (q := (q:ℝ)) (D := dominanceDelta0 4 q A)
    (R := R) (M := dominanceRmax 4 q A)
    (B := ((Nat.choose (4+1) 2 : ℕ):ℝ)) (G := dominanceGSum 4 A)
    (by positivity) hDpos hR0 hRM h0 hMend

set_option maxHeartbeats 1200000 in
lemma dominance_k2
    (q : ℕ) (A : ℕ → ℕ) (hq : 41 ≤ (q : ℝ))
    (hApos : ∀ i, i < 2 → 1 ≤ A i)
    (hsort : ∀ i j, i ≤ j → j < 2 → A i ≤ A j)
    (hAle : ∀ i, i < 2 → 2 * A i ≤ q + 1)
    (hdom : A 1 ≤ 2 * A 0 + 2)
    (hRmax : 0 ≤ dominanceRmax 2 q A)
    (R : ℝ) (hR0 : 0 ≤ R) (hRM : R ≤ dominanceRmax 2 q A) :
    ((Nat.choose (2 + 1) 2 : ℕ) : ℝ) + R * dominanceGSum 2 A ≤
      20 * (dominanceDelta0 2 q A + R) /
        ((q : ℝ) + dominanceDelta0 2 q A + R) := by
  have hG : dominanceGSum 2 A = dominanceG (A 0) + dominanceG (A 1) := by
    unfold dominanceGSum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hD : dominanceDelta0 2 q A = (2:ℝ)*(q:ℝ) - ((A 0:ℝ)+(A 1:ℝ)) := by
    unfold dominanceDelta0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast; ring
  have hM : dominanceRmax 2 q A = ((A 0:ℝ)+(A 1:ℝ)) - 1 := by
    unfold dominanceRmax
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast; ring
  have hB : ((Nat.choose (2 + 1) 2 : ℕ) : ℝ) = 3 := by
    have hb : Nat.choose 3 2 = 3 := by decide
    rw [show (2+1:ℕ)=3 from rfl, hb]; norm_num
  have hA0le : (A 0 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 0 (by norm_num)
    have hR : (2 * A 0 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    nlinarith
  have hA1le : (A 1 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 1 (by norm_num)
    have hR : (2 * A 1 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    nlinarith
  have hSle : (A 0:ℝ)+(A 1:ℝ) ≤ (q:ℝ)+1 := by linarith
  have hDge : (q:ℝ)-1 ≤ dominanceDelta0 2 q A := by rw [hD]; linarith
  have h0 : ((Nat.choose (2 + 1) 2 : ℕ) : ℝ) ≤
      20 * dominanceDelta0 2 q A / ((q:ℝ) + dominanceDelta0 2 q A) := by
    rw [hB, le_div_iff₀ (by rw [hD]; nlinarith)]
    nlinarith
  have hright := dominance_right_common (q := (q:ℝ)) hq
  have hleft : ((Nat.choose (2 + 1) 2 : ℕ) : ℝ) +
      dominanceRmax 2 q A * dominanceGSum 2 A ≤ 57/5 := by
    rw [hB, hG, hM]
    have hA1dom : (A 1 : ℝ) ≤ 2*(A 0 : ℝ) + 2 := by exact_mod_cast hdom
    have hsort01 : A 0 ≤ A 1 := hsort 0 1 (by norm_num) (by norm_num)
    have hA0pos : 1 ≤ A 0 := hApos 0 (by norm_num)
    have hA1pos : 1 ≤ A 1 := hApos 1 (by norm_num)
    by_cases hA0eq : A 0 = 1
    · have hA1le4 : A 1 ≤ 4 := by omega
      have hGle : dominanceG (A 0) + dominanceG (A 1) ≤ 2 := by
        have hg0 : dominanceG (A 0) = 1 := by simp [dominanceG, hA0eq]
        have hg1 := dominanceG_le_one hA1pos
        rw [hg0]; linarith
      have hMle4 : (A 0:ℝ)+(A 1:ℝ)-1 ≤ 4 := by
        have : (A 1:ℝ) ≤ 4 := by exact_mod_cast hA1le4
        have h0 : (A 0:ℝ) = 1 := by exact_mod_cast hA0eq
        linarith
      have hM0 : 0 ≤ (A 0:ℝ)+(A 1:ℝ)-1 := by rw [hM] at hRmax; exact hRmax
      have hprod : ((A 0:ℝ)+(A 1:ℝ)-1) *
          (dominanceG (A 0) + dominanceG (A 1)) ≤ 8 := by
        have hG0 : 0 ≤ dominanceG (A 0) + dominanceG (A 1) := by
          have h1 : 0 ≤ dominanceG (A 0) := by rw [show dominanceG (A 0)=1 from by simp [dominanceG,hA0eq]]; norm_num
          have h2 : 0 ≤ dominanceG (A 1) := by
            unfold dominanceG; by_cases h : A 1 =1
            · simp [h]
            · have : 2 ≤ A 1 := by omega
              have hden : (0:ℝ) < (A 1:ℝ)-1 := by exact_mod_cast (show 0 < A 1 -1 by omega)
              rw [if_neg h]; exact div_nonneg (by norm_num) (le_of_lt hden)
          linarith
        have hprod1 : ((A 0:ℝ)+(A 1:ℝ)-1) * (dominanceG (A 0) + dominanceG (A 1)) ≤
            ((A 0:ℝ)+(A 1:ℝ)-1) * 2 :=
          mul_le_mul_of_nonneg_left hGle hM0
        have hprod2 : ((A 0:ℝ)+(A 1:ℝ)-1) * 2 ≤ 8 := by linarith
        linarith
      linarith
    · have hA0ge2 : 2 ≤ A 0 := by omega
      have hA1ge2 : 2 ≤ A 1 := by omega
      let u : ℕ := A 0 - 1
      let v : ℕ := A 1 - 1
      have hu1 : 1 ≤ u := by omega
      have huv : u ≤ v := by dsimp [u, v]; omega
      have hv2 : v ≤ 2 * u + 3 := by dsimp [u, v]; omega
      have hdom2 := dominance_two_aux u v hu1 huv hv2
      have hA0eq' : (A 0 : ℝ) = (u:ℝ) + 1 := by
        dsimp [u]; have h : 1 ≤ A 0 := by omega
        rw [Nat.cast_sub h]; norm_num
      have hA1eq' : (A 1 : ℝ) = (v:ℝ) + 1 := by
        dsimp [v]; have h : 1 ≤ A 1 := by omega
        rw [Nat.cast_sub h]; norm_num
      have hg0 : dominanceG (A 0) = 1 / (u:ℝ) := by
        unfold dominanceG
        rw [if_neg hA0eq]
        congr 1
        dsimp [u]
        have h : 1 ≤ A 0 := by omega
        rw [Nat.cast_sub h]; norm_num
      have hg1 : dominanceG (A 1) = 1 / (v:ℝ) := by
        unfold dominanceG
        have hA1ne : A 1 ≠ 1 := by omega
        rw [if_neg hA1ne]
        congr 1
        dsimp [v]
        have h : 1 ≤ A 1 := by omega
        rw [Nat.cast_sub h]; norm_num
      rw [hg0, hg1, hA0eq', hA1eq']
      have hnum : (u:ℝ) + 1 + ((v:ℝ) + 1) - 1 = (u:ℝ) + (v:ℝ) + 1 := by ring
      rw [hnum]
      exact hdom2
  have hDpos : 0 < (q:ℝ) + dominanceDelta0 2 q A := by
    rw [hD]; nlinarith
  have hMend : ((Nat.choose (2 + 1) 2 : ℕ) : ℝ) +
      dominanceRmax 2 q A * dominanceGSum 2 A ≤
      20 * (dominanceDelta0 2 q A + dominanceRmax 2 q A) /
        ((q:ℝ) + dominanceDelta0 2 q A + dominanceRmax 2 q A) := by
    have hDM : dominanceDelta0 2 q A + dominanceRmax 2 q A = 2*(q:ℝ) - 1 := by
      rw [hD, hM]; ring
    have hdenq : (q:ℝ) + dominanceDelta0 2 q A + dominanceRmax 2 q A =
        3*(q:ℝ) - 1 := by linarith [hDM]
    rw [hB, hDM, hdenq]
    have hden : (0:ℝ) < 3*(q:ℝ) - 1 := by linarith
    rw [le_div_iff₀ hden]
    have hleft' : (3:ℝ) + dominanceRmax 2 q A * dominanceGSum 2 A ≤ 57/5 := by
      simpa [hB] using hleft
    have hrightm : (57/5) * (3*(q:ℝ) - 1) ≤ 20 * (2*(q:ℝ) - 1) := by
      have h := hright
      rw [le_div_iff₀ hden] at h
      linarith
    have hmul := mul_le_mul_of_nonneg_right hleft' (le_of_lt hden)
    linarith
  exact dominance_bound_of_endpoints (q := (q:ℝ)) (D := dominanceDelta0 2 q A)
    (R := R) (M := dominanceRmax 2 q A)
    (B := ((Nat.choose (2+1) 2 : ℕ):ℝ)) (G := dominanceGSum 2 A)
    (by positivity) hDpos hR0 hRM h0 hMend

set_option maxHeartbeats 1200000 in
lemma dominance_k3
    (q : ℕ) (A : ℕ → ℕ) (hq : 41 ≤ (q : ℝ))
    (hApos : ∀ i, i < 3 → 1 ≤ A i)
    (hsort : ∀ i j, i ≤ j → j < 3 → A i ≤ A j)
    (hAle : ∀ i, i < 3 → 2 * A i ≤ q + 1)
    (hdom : A 1 ≤ 2 * A 0 + 2)
    (hRmax : 0 ≤ dominanceRmax 3 q A)
    (R : ℝ) (hR0 : 0 ≤ R) (hRM : R ≤ dominanceRmax 3 q A) :
    ((Nat.choose (3 + 1) 2 : ℕ) : ℝ) + R * dominanceGSum 3 A ≤
      20 * (dominanceDelta0 3 q A + R) /
        ((q : ℝ) + dominanceDelta0 3 q A + R) := by
  have hG : dominanceGSum 3 A =
      dominanceG (A 0) + dominanceG (A 1) + dominanceG (A 2) := by
    unfold dominanceGSum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hD : dominanceDelta0 3 q A =
      (3:ℝ)*(q:ℝ) - ((A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)) := by
    unfold dominanceDelta0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast; ring
  have hM : dominanceRmax 3 q A =
      ((A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)) - (q:ℝ) - 1 := by
    unfold dominanceRmax
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast; ring
  have hqNat : 41 ≤ q := by exact_mod_cast hq
  have hB : ((Nat.choose (3 + 1) 2 : ℕ) : ℝ) = 6 := by
    have hb : Nat.choose 4 2 = 6 := by decide
    rw [show (3+1:ℕ)=4 from rfl, hb]; norm_num
  have hA0le : (A 0 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 0 (by norm_num)
    have hR : (2 * A 0 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    nlinarith
  have hA1le : (A 1 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 1 (by norm_num)
    have hR : (2 * A 1 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    nlinarith
  have hA2le : (A 2 : ℝ) ≤ ((q:ℝ)+1)/2 := by
    have h := hAle 2 (by norm_num)
    have hR : (2 * A 2 : ℝ) ≤ (q:ℝ) + 1 := by exact_mod_cast h
    nlinarith
  have hA1dom : (A 1 : ℝ) ≤ 2*(A 0 : ℝ) + 2 := by exact_mod_cast hdom
  have hSge : (q:ℝ) + 1 ≤ (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ) := by
    rw [hM] at hRmax; linarith
  have hSle2 : (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ) ≤ 3*((q:ℝ)+1)/2 := by linarith
  have hA0ge7n : 7 ≤ A 0 := by
    have hub : (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ) ≤ 3*(A 0:ℝ) + (q:ℝ)/2 + 5/2 := by
      nlinarith
    have h38R : (38:ℝ) ≤ 6*(A 0:ℝ) := by nlinarith
    have h38N : 38 ≤ 6 * A 0 := by exact_mod_cast h38R
    omega
  have hA0ge7 : (7:ℝ) ≤ (A 0:ℝ) := by exact_mod_cast hA0ge7n
  have hsort01 : A 0 ≤ A 1 := hsort 0 1 (by norm_num) (by norm_num)
  have hsort02 : A 0 ≤ A 2 := hsort 0 2 (by norm_num) (by norm_num)
  have hA0ne1 : A 0 ≠ 1 := by omega
  have hg0 : dominanceG (A 0) = 1 / ((A 0 : ℝ) - 1) := by
    unfold dominanceG; rw [if_neg hA0ne1]
  have hg1 : dominanceG (A 1) ≤ dominanceG (A 0) :=
    dominanceG_antitone (by omega) hsort01
  have hg2 : dominanceG (A 2) ≤ dominanceG (A 0) :=
    dominanceG_antitone (by omega) hsort02
  let t : ℝ := (A 0 : ℝ) - 1
  have ht6 : (6:ℝ) ≤ t := by dsimp [t]; linarith
  have htpos : 0 < t := by linarith
  have hGle : dominanceGSum 3 A ≤ 3 * (1 / t) := by
    rw [hG]; rw [hg0] at hg1 hg2 ⊢; dsimp [t]; linarith
  have hMlehalf : dominanceRmax 3 q A ≤ ((q:ℝ)+1)/2 := by
    rw [hM]; linarith
  have hMlelin : dominanceRmax 3 q A ≤ 3*t + (9-(q:ℝ))/2 := by
    have hub : (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ) ≤ 3*(A 0:ℝ) + (q:ℝ)/2 + 5/2 := by
      nlinarith
    rw [hM]; dsimp [t]; linarith
  have hMG : dominanceRmax 3 q A * dominanceGSum 3 A ≤ 27/5 := by
    have hprod := mul_le_mul_of_nonneg_left hGle hRmax
    have hM0 := hRmax
    have hbound : dominanceRmax 3 q A * (3 * (1 / t)) ≤ 27/5 := by
      by_cases hcase : (q:ℝ) ≤ 3*t + 4
      · have hcaseNat : q ≤ 3 * A 0 + 1 := by
          have hR : (q:ℝ) ≤ 3*(A 0:ℝ) + 1 := by dsimp [t] at hcase; linarith
          exact_mod_cast hR
        have hA0ge14 : 14 ≤ A 0 := by omega
        have ht13 : (13:ℝ) ≤ t := by
          dsimp [t]
          have h14 : (14:ℝ) ≤ (A 0:ℝ) := by exact_mod_cast hA0ge14
          linarith
        have h5M : 5 * dominanceRmax 3 q A ≤ 9 * t := by
          nlinarith [hMlehalf, hcase, ht13]
        have h3M : 3 * dominanceRmax 3 q A ≤ (27/5) * t := by nlinarith
        have hEq : dominanceRmax 3 q A * (3 * (1 / t)) =
            3 * dominanceRmax 3 q A / t := by
          field_simp
        rw [hEq]
        exact (div_le_iff₀ htpos).mpr h3M
      · have hcase' : 3*t + 4 ≤ (q:ℝ) := by linarith
        have h5M : 5 * dominanceRmax 3 q A ≤ 9 * t := by
          nlinarith [hMlelin, hcase', hq]
        have h3M : 3 * dominanceRmax 3 q A ≤ (27/5) * t := by nlinarith
        have hEq : dominanceRmax 3 q A * (3 * (1 / t)) =
            3 * dominanceRmax 3 q A / t := by
          field_simp
        rw [hEq]
        exact (div_le_iff₀ htpos).mpr h3M
    linarith
  have hright := dominance_right_common (q := (q:ℝ)) hq
  have hleft : ((Nat.choose (3 + 1) 2 : ℕ) : ℝ) +
      dominanceRmax 3 q A * dominanceGSum 3 A ≤ 57/5 := by
    rw [hB]; linarith
  have hDpos : 0 < (q:ℝ) + dominanceDelta0 3 q A := by
    rw [hD]; nlinarith
  have h0 : ((Nat.choose (3 + 1) 2 : ℕ) : ℝ) ≤
      20 * dominanceDelta0 3 q A / ((q:ℝ) + dominanceDelta0 3 q A) := by
    rw [hB, le_div_iff₀ hDpos]
    have hDge : (3*((q:ℝ)-1))/2 ≤ dominanceDelta0 3 q A := by rw [hD]; linarith
    nlinarith
  have hMend : ((Nat.choose (3 + 1) 2 : ℕ) : ℝ) +
      dominanceRmax 3 q A * dominanceGSum 3 A ≤
      20 * (dominanceDelta0 3 q A + dominanceRmax 3 q A) /
        ((q:ℝ) + dominanceDelta0 3 q A + dominanceRmax 3 q A) := by
    have hDM : dominanceDelta0 3 q A + dominanceRmax 3 q A = 2*(q:ℝ) - 1 := by
      rw [hD, hM]; ring
    have hdenq : (q:ℝ) + dominanceDelta0 3 q A + dominanceRmax 3 q A =
        3*(q:ℝ) - 1 := by linarith [hDM]
    rw [hB, hDM, hdenq]
    have hden : (0:ℝ) < 3*(q:ℝ) - 1 := by linarith
    rw [le_div_iff₀ hden]
    have hleft' : (6:ℝ) + dominanceRmax 3 q A * dominanceGSum 3 A ≤ 57/5 := by
      simpa [hB] using hleft
    have hrightm : (57/5) * (3*(q:ℝ) - 1) ≤ 20 * (2*(q:ℝ) - 1) := by
      have h := hright
      rw [le_div_iff₀ hden] at h
      exact h
    have hmul := mul_le_mul_of_nonneg_right hleft' (le_of_lt hden)
    exact le_trans hmul hrightm
  exact dominance_bound_of_endpoints (q := (q:ℝ)) (D := dominanceDelta0 3 q A)
    (R := R) (M := dominanceRmax 3 q A)
    (B := ((Nat.choose (3+1) 2 : ℕ):ℝ)) (G := dominanceGSum 3 A)
    (by positivity) hDpos hR0 hRM h0 hMend

/-- Exact statement of `prop:dominancefails` (with `k ∈ {2,3,4}`). -/
def DominanceFailsStatement : Prop :=
  ∀ (q k : ℕ) (A : ℕ → ℕ),
    41 ≤ q →
    (k = 2 ∨ k = 3 ∨ k = 4) →
    (∀ i, i < k → 1 ≤ A i) →
    (∀ i j, i ≤ j → j < k → A i ≤ A j) →
    (∀ i, i < k → 2 * A i ≤ q + 1) →
    A 1 ≤ 2 * A 0 + 2 →
    0 ≤ dominanceRmax k q A →
    ∀ R : ℝ, 0 ≤ R → R ≤ dominanceRmax k q A →
      ((Nat.choose (k + 1) 2 : ℕ) : ℝ) + R * dominanceGSum k A ≤
        20 * (dominanceDelta0 k q A + R) /
          ((q : ℝ) + dominanceDelta0 k q A + R)

/-- **Proposition `prop:dominancefails`**, proved outright from the endpoint
concavity argument and the `k = 2, 3, 4` estimates above. -/
theorem prop_dominancefails : DominanceFailsStatement := by
  intro q k A hq hk hApos hsort hAle hdom hRmax R hR0 hRM
  have hqR : 41 ≤ (q : ℝ) := by exact_mod_cast hq
  rcases hk with rfl | rfl | rfl
  · exact dominance_k2 q A hqR hApos hsort hAle hdom hRmax R hR0 hRM
  · exact dominance_k3 q A hqR hApos hsort hAle hdom hRmax R hR0 hRM
  · exact dominance_k4 q A hqR hApos hsort hAle hdom hRmax R hR0 hRM

/-! ## Lemma `lem:closure3` -/

/-- If `0 < n < 2m` and `m` divides `n`, then `n = m`. -/
lemma eq_of_dvd_of_lt_two_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlt : n < 2 * m) (hdvd : m ∣ n) : n = m := by
  have hmn : m ≤ n := Nat.le_of_dvd hn hdvd
  have hqpos : 0 < n / m := Nat.div_pos hmn hm
  have hqlt : n / m < 2 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hlt)
  have hq : n / m = 1 := by omega
  have hmod : n % m = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hdecomp := Nat.div_add_mod n m
  rw [hq, hmod] at hdecomp
  omega

/-- The quotient by `m` of a number below `2m` is either zero or one. -/
lemma div_eq_zero_or_one_of_lt_two_mul {m n : ℕ} (hm : 0 < m) (hn : n < 2 * m) :
    n / m = 0 ∨ n / m = 1 := by
  have hlt : n / m < 2 :=
    (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hn)
  generalize hq : n / m = q at hlt ⊢
  omega

lemma two_mul_div_eq_zero_or_one {m x : ℕ} (hm : 0 < m) (hx : x < m) :
    (2 * x) / m = 0 ∨ (2 * x) / m = 1 :=
  div_eq_zero_or_one_of_lt_two_mul hm (by omega)

/-- Elementary form of `lem:closure3`, using only the `2x` and `x+y`
relations; the `2y` relation is not needed. -/
lemma closure3_of_two {m x y : ℕ} (hm : 2 ≤ m)
    (hx1 : 1 ≤ x) (hxm : x < m) (hy1 : 1 ≤ y) (hym : y < m) (hxy : x ≠ y)
    (h2x : 2 * x % m = 0 ∨ 2 * x % m = x ∨ 2 * x % m = y)
    (hxy_mod : (x + y) % m = 0 ∨ (x + y) % m = x ∨ (x + y) % m = y) :
    3 ∣ m ∧ ((x = m / 3 ∧ y = 2 * (m / 3)) ∨
      (y = m / 3 ∧ x = 2 * (m / 3))) := by
  have hmpos : 0 < m := by omega
  have hxy_zero : (x + y) % m = 0 := by
    rcases hxy_mod with h0 | hx | hy
    · exact h0
    · have hdecomp := Nat.div_add_mod (x + y) m
      have hqlt : (x + y) / m < 2 :=
        (Nat.div_lt_iff_lt_mul hmpos).2 (by nlinarith)
      have hq01 : (x + y) / m = 0 ∨ (x + y) / m = 1 := by
        have hnn : 0 ≤ (x + y) / m := Nat.zero_le _
        omega
      rw [hx] at hdecomp
      rcases hq01 with hq0 | hq1
      · rw [hq0] at hdecomp; simp at hdecomp; omega
      · rw [hq1] at hdecomp; simp at hdecomp; omega
    · have hdecomp := Nat.div_add_mod (x + y) m
      have hqlt : (x + y) / m < 2 :=
        (Nat.div_lt_iff_lt_mul hmpos).2 (by nlinarith)
      have hq01 : (x + y) / m = 0 ∨ (x + y) / m = 1 := by
        have hnn : 0 ≤ (x + y) / m := Nat.zero_le _
        omega
      rw [hy] at hdecomp
      rcases hq01 with hq0 | hq1
      · rw [hq0] at hdecomp; simp at hdecomp; omega
      · rw [hq1] at hdecomp; simp at hdecomp; omega
  have hxy_sum : x + y = m := by
    apply eq_of_dvd_of_lt_two_mul hmpos (by omega) (by nlinarith)
    exact Nat.dvd_of_mod_eq_zero hxy_zero
  have h2xy : 2 * x % m = y := by
    rcases h2x with h0 | hx | hy
    · have h2xm : 2 * x = m :=
        eq_of_dvd_of_lt_two_mul hmpos (by omega) (by nlinarith)
          (Nat.dvd_of_mod_eq_zero h0)
      omega
    · have hdecomp := Nat.div_add_mod (2 * x) m
      have hq01 := two_mul_div_eq_zero_or_one hmpos hxm
      rw [hx] at hdecomp
      rcases hq01 with hq0 | hq1
      · rw [hq0] at hdecomp; simp at hdecomp; omega
      · rw [hq1] at hdecomp; simp at hdecomp; omega
    · exact hy
  have hdecomp := Nat.div_add_mod (2 * x) m
  have hq01 := two_mul_div_eq_zero_or_one hmpos hxm
  rcases hq01 with hq0 | hq1
  · rw [hq0, h2xy] at hdecomp
    have hm3 : 3 * x = m := by omega
    have hdiv : m / 3 = x := by
      rw [← hm3]
      exact Nat.mul_div_right x (by norm_num : 0 < 3)
    refine ⟨⟨x, by omega⟩, Or.inl ⟨hdiv.symm, ?_⟩⟩
    omega
  · rw [hq1, h2xy] at hdecomp
    have hm3 : 3 * y = m := by omega
    have hdiv : m / 3 = y := by
      rw [← hm3]
      exact Nat.mul_div_right y (by norm_num : 0 < 3)
    refine ⟨⟨y, by omega⟩, Or.inr ⟨hdiv.symm, ?_⟩⟩
    omega

/-- **Lemma `lem:closure3`.**  Nonzero distinct residues `x,y` with
`2x, x+y, 2y ∈ {0,x,y} mod m` are exactly `{m/3, 2m/3}`, and `3 ∣ m`. -/
theorem lem_closure3 {m x y : ℕ} (hm : 2 ≤ m)
    (hx1 : 1 ≤ x) (hxm : x < m) (hy1 : 1 ≤ y) (hym : y < m) (hxy : x ≠ y)
    (h2x : 2 * x % m = 0 ∨ 2 * x % m = x ∨ 2 * x % m = y)
    (hxy_mod : (x + y) % m = 0 ∨ (x + y) % m = x ∨ (x + y) % m = y)
    (_h2y : 2 * y % m = 0 ∨ 2 * y % m = x ∨ 2 * y % m = y) :
    3 ∣ m ∧ ((x = m / 3 ∧ y = 2 * (m / 3)) ∨
      (y = m / 3 ∧ x = 2 * (m / 3))) :=
  closure3_of_two hm hx1 hxm hy1 hym hxy h2x hxy_mod

end

end Paper20
end NumericalSemigroup
