import NumericalSemigroup.P1Ge2Arith2

/-!
# High-regime constant `M_H > 0` for depth-five `p_1 ≥ 2`
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2

noncomputable section

/-- `μ_{H0} = 2n(n+4)/((n+1)(Q_0+2))`. -/
def muH0 (n k s : ℕ) : ℚ :=
  (2 * (n : ℚ) * ((n : ℚ) + 4)) /
    (((n : ℚ) + 1) * (((k : ℚ) + (s : ℚ)) + 2))

def muH (n k s : ℕ) : ℚ := min (9 / 4 : ℚ) (muH0 n k s)

def tauH (n k s : ℕ) : ℚ := 9 - 4 * muH n k s

/-- `C_{4H} = C(Q_0+2, 4)` with `Q_0 = k+s`. -/
def C4H (k s : ℕ) : ℚ :=
  (((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
    (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24

/-- The constant term `M_H` of the high-regime identity. -/
def MH (n k s t : ℕ) : ℚ :=
  2 * Depth5GeneralP1Ge2.K (n : ℚ) + (n : ℚ) - 2 * (n : ℚ) * ((s : ℚ) + 2 * (t : ℚ))
    - 9 * ((n : ℚ) * ((n : ℚ) - 1) / 2)
    - 3 * ((n : ℚ) + 3) / ((n : ℚ) + 1) *
        (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6)
    - tauH n k s * C4H k s

lemma C4H_eq_choose (k s : ℕ) :
    C4H k s = (((k + s + 2).choose 4 : ℕ) : ℚ) := by
  unfold C4H
  rw [Depth5Bands.cast_choose_four (k + s + 2)]
  push_cast
  ring

lemma C4H_le (n k s t : ℕ) (hsum : k + s + t = n) :
    C4H k s ≤ (((n + 2).choose 4 : ℕ) : ℚ) := by
  rw [C4H_eq_choose]
  exact_mod_cast Nat.choose_le_choose 4 (by omega : k + s + 2 ≤ n + 2)

lemma tauH_bounds (n k s t : ℕ) (hn : 3 ≤ n) (hsum : k + s + t = n) :
    0 ≤ tauH n k s ∧ tauH n k s ≤ 1 := by
  have hμle : muH n k s ≤ 9 / 4 := min_le_left _ _
  have hμge : 2 ≤ muH n k s := by
    apply le_min
    · norm_num
    · unfold muH0
      have hden : 0 < ((n : ℚ) + 1) * (((k : ℚ) + (s : ℚ)) + 2) := by
        have hn0 : (0 : ℚ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
        have hk0 : (0 : ℚ) ≤ k := by exact_mod_cast (by omega : 0 ≤ k)
        have hs0 : (0 : ℚ) ≤ s := by exact_mod_cast (by omega : 0 ≤ s)
        positivity
      rw [le_div_iff₀ hden]
      have hks : (k : ℚ) + (s : ℚ) ≤ (n : ℚ) := by
        have h := congrArg (fun x : ℕ => (x : ℚ)) hsum
        push_cast at h
        have ht0 : (0 : ℚ) ≤ t := by positivity
        linarith
      have hnQ : (3 : ℚ) ≤ n := by exact_mod_cast hn
      nlinarith
  unfold tauH
  constructor <;> linarith

lemma TH_formula (n : ℕ) (hn1 : (n : ℚ) + 1 ≠ 0) :
    2 * Depth5GeneralP1Ge2.K (n : ℚ) + (n : ℚ)
      - 9 * ((n : ℚ) * ((n : ℚ) - 1) / 2)
      - 3 * ((n : ℚ) + 3) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6)
      = (n : ℚ) * ((n : ℚ) ^ 3 + 17 * (n : ℚ) - 6) / 12 := by
  unfold Depth5GeneralP1Ge2.K
  field_simp [hn1]
  ring

lemma MH_pos_ge8 (n k s t : ℕ) (hn : 8 ≤ n) (hk : 2 ≤ k) (hsum : k + s + t = n) :
    0 < MH n k s t := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨htau0, htau1⟩ := tauH_bounds n k s t hn3 hsum
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hC4H_nonneg : 0 ≤ C4H k s := by
    rw [C4H_eq_choose]
    positivity
  have hC4H_le := C4H_le n k s t hsum
  have hs2t : (s : ℚ) + 2 * (t : ℚ) ≤ 2 * (n : ℚ) - 4 := by
    have hkQ : (2 : ℚ) ≤ k := by exact_mod_cast hk
    have h := congrArg (fun x : ℕ => (x : ℚ)) hsum
    push_cast at h
    linarith
  have hN0 : (0 : ℚ) ≤ n := by positivity
  have hstep : MH n k s t ≥
      (n : ℚ) * ((n : ℚ) ^ 3 + 17 * (n : ℚ) - 6) / 12
        - 2 * (n : ℚ) * (2 * (n : ℚ) - 4) - (((n + 2).choose 4 : ℕ) : ℚ) := by
    unfold MH
    have h1 : 2 * (n : ℚ) * ((s : ℚ) + 2 * (t : ℚ)) ≤ 2 * (n : ℚ) * (2 * (n : ℚ) - 4) :=
      mul_le_mul_of_nonneg_left hs2t (by positivity)
    have h2 : tauH n k s * C4H k s ≤ (((n + 2).choose 4 : ℕ) : ℚ) := by
      calc tauH n k s * C4H k s ≤ 1 * C4H k s := by
            exact mul_le_mul_of_nonneg_right htau1 hC4H_nonneg
        _ = C4H k s := by ring
        _ ≤ _ := hC4H_le
    have hTH := TH_formula n hn1
    linarith [h1, h2, hTH]
  have hchoose : (((n + 2).choose 4 : ℕ) : ℚ) =
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 24 := by
    rw [Depth5Bands.cast_choose_four (n + 2)]
    push_cast
    ring
  have hfinal : (n : ℚ) * ((n : ℚ) ^ 3 + 17 * (n : ℚ) - 6) / 12
        - 2 * (n : ℚ) * (2 * (n : ℚ) - 4) - (((n + 2).choose 4 : ℕ) : ℚ)
      = (n : ℚ) * ((n : ℚ) - 7) * ((n : ℚ) ^ 2 + 5 * (n : ℚ) - 26) / 24 := by
    rw [hchoose]
    ring
  have hn8 : (8 : ℚ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℚ) * ((n : ℚ) - 7) * ((n : ℚ) ^ 2 + 5 * (n : ℚ) - 26) / 24 := by
    have h1 : (0 : ℚ) < (n : ℚ) := by linarith
    have h2 : (0 : ℚ) < (n : ℚ) - 7 := by linarith
    have h3 : (0 : ℚ) < (n : ℚ) ^ 2 + 5 * (n : ℚ) - 26 := by nlinarith
    positivity
  linarith [hstep, hfinal, hpos]

end

end Depth5Gen
end NumericalSemigroup

namespace NumericalSemigroup
namespace Depth5Gen

noncomputable section

lemma MH_pos_small (n k s t : ℕ) (hn : 3 ≤ n) (hn7 : n ≤ 7) (hk : 2 ≤ k)
    (hsum : k + s + t = n) : 0 < MH n k s t := by
  have hkub : k ≤ n := by omega
  have hsub : s ≤ n - k := by omega
  have ht : t = n - k - s := by omega
  subst ht
  interval_cases n <;> interval_cases k <;> interval_cases s <;>
    norm_num [MH, tauH, muH, muH0, C4H, Depth5GeneralP1Ge2.K]

end

end Depth5Gen
end NumericalSemigroup
