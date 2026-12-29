import NumericalSemigroup.Paper13Residue

/-!
# Exact arithmetic used in Paper 13, `thm:case1`

This file is independent of the semigroup development. It proves the rational
inequalities after the structural residue bounds have been applied.
-/

namespace NumericalSemigroup
namespace Paper13Case1

/-- The increasing function `Δ ↦ mΔ/(q+Δ)` used throughout the sparse range. -/
noncomputable def y (q m Δ : ℚ) : ℚ := m * Δ / (q + Δ)

/-- `h = m/2 - 1` in Case 1. -/
noncomputable def h (m : ℚ) : ℚ := m / 2 - 1

/-- `Δ_* = q-A+(A-1)(m/2-1)`. -/
noncomputable def deltaStar (q m A : ℚ) : ℚ := q - A + (A - 1) * h m

/-- The numerator in the displayed `Δ_*` estimate. -/
noncomputable def numerator (q m A : ℚ) : ℚ :=
  4 * q - A * (m + 2) + (A - 1) * (m ^ 2 / 2 - 2)

/-- The cleared difference `(A-1)mΔ-σ(q+Δ)`, with `Δ=q-A+σ`. -/
noncomputable def cleared (q m A σ : ℚ) : ℚ :=
  (A - 1) * m * (q - A + σ) - σ * (2 * q - A + σ)

lemma y_mono {q m x z : ℚ} (hq : 0 < q) (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hxz : x ≤ z) : y q m x ≤ y q m z := by
  have hxden : 0 < q + x := by positivity
  have hzden : 0 < q + z := by
    have hz : 0 ≤ z := hx.trans hxz
    positivity
  unfold y
  rw [div_le_div_iff₀ hxden hzden]
  have hp : 0 ≤ m * q * (z - x) :=
    mul_nonneg (mul_nonneg hm hq.le) (sub_nonneg.mpr hxz)
  nlinarith

lemma h_lt_y_of_threshold {q m Δ : ℚ} (hq : 0 < q) (hm : 2 ≤ m)
    (hΔ0 : 0 ≤ Δ) (hΔ : q * (m - 2) / (m + 2) < Δ) :
    h m < y q m Δ := by
  have hm2 : 0 < m + 2 := by linarith
  have hqΔ : 0 < q + Δ := by positivity
  have ht := (div_lt_iff₀ hm2).mp hΔ
  unfold h y
  rw [lt_div_iff₀ hqΔ]
  nlinarith

lemma deltaStar_sub_threshold {q m A : ℚ} (hm : 0 ≤ m) :
    deltaStar q m A - q * (m - 2) / (m + 2) = numerator q m A / (m + 2) := by
  have hm2 : m + 2 ≠ 0 := by positivity
  unfold deltaStar numerator h
  field_simp [hm2]
  ring

/-- The numerator is bounded below by its value at `m=20`. -/
lemma numerator_ge_endpoint {q m A : ℚ} (hm : 20 ≤ m) (hA : 2 ≤ A) :
    4 * q + 176 * A - 198 ≤ numerator q m A := by
  let B : ℚ := (A - 1) * (m + 20) / 2 - A
  have hp : 0 ≤ (A - 2) * (m + 18) :=
    mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ B := by
    dsimp [B]
    nlinarith
  have hprod : 0 ≤ (m - 20) * B :=
    mul_nonneg (by linarith) hB
  have hid : numerator q m A =
      4 * q + 176 * A - 198 + (m - 20) * B := by
    dsimp [B]
    unfold numerator
    ring
  rw [hid]
  linarith

lemma numerator_pos {q m A : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) :
    0 < numerator q m A := by
  have hge := numerator_ge_endpoint (q := q) hm hA
  nlinarith

lemma threshold_lt_deltaStar {q m A : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hA : 2 ≤ A) : q * (m - 2) / (m + 2) < deltaStar q m A := by
  have hid := deltaStar_sub_threshold (q := q) (A := A) (by linarith : 0 ≤ m)
  have hn := numerator_pos hq hm hA
  have hm2 : 0 < m + 2 := by linarith
  have hp : 0 < numerator q m A / (m + 2) := div_pos hn hm2
  linarith

lemma deltaStar_pos {q m A : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) :
    0 < deltaStar q m A := by
  have ht := threshold_lt_deltaStar hq hm hA
  have hnonneg : 0 ≤ q * (m - 2) / (m + 2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

lemma h_lt_y_deltaStar {q m A : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) :
    h m < y q m (deltaStar q m A) := by
  exact h_lt_y_of_threshold (by linarith) (by linarith)
    (deltaStar_pos hq hm hA).le (threshold_lt_deltaStar hq hm hA)

/-- Concavity replacement for the derivative argument for `R` in Subcase 1a. -/
lemma cleared_nonneg_of_endpoints {q m A T σ : ℚ}
    (hT : 0 < T) (hσ0 : 0 ≤ σ) (hσT : σ ≤ T)
    (h0 : 0 ≤ cleared q m A 0) (hTe : 0 ≤ cleared q m A T) :
    0 ≤ cleared q m A σ := by
  have hTσ : 0 ≤ T - σ := sub_nonneg.mpr hσT
  have hmix : 0 ≤ (T - σ) * cleared q m A 0 + σ * cleared q m A T +
      T * σ * (T - σ) := by
    exact add_nonneg
      (add_nonneg (mul_nonneg hTσ h0) (mul_nonneg hσ0 hTe))
      (mul_nonneg (mul_nonneg hT.le hσ0) hTσ)
  have hid : T * cleared q m A σ =
      (T - σ) * cleared q m A 0 + σ * cleared q m A T +
        T * σ * (T - σ) := by
    unfold cleared
    ring
  have hp : 0 ≤ T * cleared q m A σ := by rw [hid]; exact hmix
  exact nonneg_of_mul_nonneg_right hp hT

lemma cleared_zero_nonneg {q m A : ℚ} (hm : 0 ≤ m) (hA : 2 ≤ A)
    (hAq : A ≤ q) : 0 ≤ cleared q m A 0 := by
  unfold cleared
  have ha : 0 ≤ A - 1 := by linarith
  have hqa : 0 ≤ q - A + 0 := by linarith
  simpa using mul_nonneg (mul_nonneg ha hm) hqa

lemma cleared_pos_of_h_lt_y {q m A T : ℚ}
    (hA : 2 ≤ A) (hT : T = (A - 1) * h m) (hqΔ : 0 < 2 * q - A + T)
    (hy : h m < y q m (q - A + T)) : 0 < cleared q m A T := by
  have ha : 0 < A - 1 := by linarith
  have hh : T / (A - 1) = h m := by
    rw [hT]
    field_simp [ne_of_gt ha]
  have hy' : T / (A - 1) < y q m (q - A + T) := by rwa [hh]
  have hden : 0 < q + (q - A + T) := by nlinarith
  unfold y at hy'
  rw [div_lt_div_iff₀ ha hden] at hy'
  unfold cleared
  nlinarith

/-- The branch `σ ≥ σ_*` in Subcase 1a. -/
lemma h_le_y_of_sigmaStar_le {q m A σ : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A)
    (hσ : (A - 1) * h m ≤ σ) : h m ≤ y q m (q - A + σ) := by
  have hΔ : deltaStar q m A ≤ q - A + σ := by
    unfold deltaStar
    linarith
  have hΔ0 : 0 ≤ deltaStar q m A := (deltaStar_pos hq hm hA).le
  have hmono := y_mono (q := q) (m := m) (by linarith) (by linarith) hΔ0 hΔ
  exact le_of_lt ((h_lt_y_deltaStar hq hm hA).trans_le hmono)

/-- The upper endpoint estimate `y(q,m,2q-1)>m/2`. -/
lemma half_lt_y_upper {q m : ℚ} (hq : 1 < q) (hm : 0 < m) :
    m / 2 < y q m (2 * q - 1) := by
  have hΔ : 0 ≤ 2 * q - 1 := by linarith
  have hden : 0 < q + (2 * q - 1) := by positivity
  unfold y
  rw [lt_div_iff₀ hden]
  nlinarith

/-- The full analytic estimate in Subcase 1a. -/
theorem subcase1a_min_le {q m A σ : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) (hAq : A ≤ q)
    (hσ0 : 0 ≤ σ) (hσmax : σ ≤ q + A - 1) :
    min (h m) (σ / (A - 1)) ≤ y q m (q - A + σ) := by
  have ha : 0 < A - 1 := by linarith
  by_cases hlarge : (A - 1) * h m ≤ σ
  · exact (min_le_left _ _).trans (h_le_y_of_sigmaStar_le hq hm hA hlarge)
  · have hσle : σ ≤ (A - 1) * h m := le_of_not_ge hlarge
    apply (min_le_right _ _).trans
    have hc : 0 ≤ cleared q m A σ := by
      by_cases hstar : (A - 1) * h m ≤ q + A - 1
      · apply cleared_nonneg_of_endpoints (T := (A - 1) * h m)
          (by
            have hh : 0 < h m := by unfold h; linarith
            exact mul_pos ha hh)
          hσ0 hσle (cleared_zero_nonneg (by linarith) hA hAq)
        apply le_of_lt
        apply cleared_pos_of_h_lt_y hA rfl
        · have hd := deltaStar_pos hq hm hA
          unfold deltaStar at hd
          unfold h at hd ⊢
          nlinarith
        · exact h_lt_y_deltaStar hq hm hA
      · have hstar' : q + A - 1 < (A - 1) * h m := lt_of_not_ge hstar
        apply cleared_nonneg_of_endpoints (T := q + A - 1)
          (by nlinarith) hσ0 hσmax (cleared_zero_nonneg (by linarith) hA hAq)
        have hleft : (q + A - 1) / (A - 1) < h m := by
          rw [div_lt_iff₀ ha]
          nlinarith
        have hyupper : h m < y q m (2 * q - 1) := by
          have hh := half_lt_y_upper (q := q) (m := m) (by linarith) (by linarith)
          unfold h
          linarith
        have hyT : (q + A - 1) / (A - 1) <
            y q m (q - A + (q + A - 1)) := by
          have heq : q - A + (q + A - 1) = 2 * q - 1 := by ring
          rw [heq]
          exact hleft.trans hyupper
        have hdenT : 0 < q + (q - A + (q + A - 1)) := by nlinarith
        unfold y at hyT
        rw [div_lt_div_iff₀ ha hdenT] at hyT
        unfold cleared
        nlinarith
    have hden : 0 < q + (q - A + σ) := by nlinarith
    unfold y
    rw [div_le_div_iff₀ ha hden]
    unfold cleared at hc
    nlinarith

/-- Subcase 1b, small-multiplicity branch. -/
theorem subcase1b_h_le_y {q m Δ : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hmmax : m ≤ 4 * q - 2)
    (hΔ : q - 1 ≤ Δ) : h m ≤ y q m Δ := by
  have hx0 : 0 ≤ q - 1 := by linarith
  have hden : 0 < q + (q - 1) := by positivity
  have hh : h m ≤ y q m (q - 1) := by
    unfold h y
    rw [le_div_iff₀ hden]
    nlinarith
  exact hh.trans (y_mono (by linarith) (by linarith) hx0 hΔ)

/-- Subcase 1b, large-multiplicity branch, in cleared polynomial form. -/
lemma subcase1b_cleared_nonneg {q m σ : ℚ}
    (hq : 26 ≤ q) (hm : 4 * q - 1 ≤ m) (hσ0 : 0 ≤ σ) (hσq : σ ≤ q) :
    0 ≤ m * (q - 1 + σ) - σ * (2 * q - 1 + σ) := by
  have hp1 : 0 ≤ (m - (4 * q - 1)) * (q - 1 + σ) :=
    mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ (4 * q - 1) * (q - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hp3 : 0 ≤ σ * (2 * q - σ) :=
    mul_nonneg hσ0 (by linarith)
  have hid : m * (q - 1 + σ) - σ * (2 * q - 1 + σ) =
      (m - (4 * q - 1)) * (q - 1 + σ) +
        (4 * q - 1) * (q - 1) + σ * (2 * q - σ) := by ring
  rw [hid]
  positivity

theorem subcase1b_sigma_le_y {q m σ : ℚ}
    (hq : 26 ≤ q) (hm : 4 * q - 1 ≤ m) (hσ0 : 0 ≤ σ) (hσq : σ ≤ q) :
    σ ≤ y q m (q - 1 + σ) := by
  have hp := subcase1b_cleared_nonneg hq hm hσ0 hσq
  have hden : 0 < q + (q - 1 + σ) := by nlinarith
  unfold y
  rw [le_div_iff₀ hden]
  nlinarith

/-- Case 2. The strict lower bound on `A` gives a positive denominator. -/
theorem case2_div_le {q m A Δ : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : (q - 3) / 4 < A)
    (hΔ0 : 0 ≤ Δ) (hΔmax : Δ ≤ 2 * q - 1) :
    Δ / (A - 1) ≤ y q m Δ := by
  have ha : 0 < A - 1 := by linarith
  have hchain : q + Δ ≤ m * (A - 1) := by
    have hmul : 20 * (A - 1) ≤ m * (A - 1) :=
      mul_le_mul_of_nonneg_right hm ha.le
    nlinarith
  have hden : 0 < q + Δ := by positivity
  unfold y
  rw [div_le_div_iff₀ ha hden]
  have hp : 0 ≤ Δ * (m * (A - 1) - (q + Δ)) :=
    mul_nonneg hΔ0 (sub_nonneg.mpr hchain)
  nlinarith

/-- Integer-to-natural-floor wrapper for every analytic branch. -/
lemma nat_le_floor_of_rat_le {s : ℕ} {x : ℚ} (hs : (s : ℚ) ≤ x) :
    s ≤ ⌊x⌋₊ := Nat.le_floor hs

end Paper13Case1
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper13Case1

/-- Natural-input version of `subcase1a_min_le`.  The hypothesis `σ+1≤q+A`
is the untruncated natural form of `σ≤q+A-1`. -/
theorem subcase1a_min_le_nat {q m A σ : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) (hAq : A ≤ q)
    (hσmax : σ + 1 ≤ q + A) :
    min (h (m : ℚ)) ((σ : ℚ) / ((A : ℚ) - 1)) ≤
      y (q : ℚ) (m : ℚ) ((q : ℚ) - (A : ℚ) + (σ : ℚ)) := by
  apply subcase1a_min_le (by exact_mod_cast hq) (by exact_mod_cast hm)
    (by exact_mod_cast hA) (by exact_mod_cast hAq) (by positivity)
  have hσmax' : (σ : ℚ) + 1 ≤ (q : ℚ) + (A : ℚ) := by exact_mod_cast hσmax
  linarith

/-- Floor form of Subcase 1a.  `Δ+A=q+σ` avoids natural subtraction in
`Δ=q-A+σ`; the parity of `m` is not needed for this final arithmetic step. -/
theorem subcase1a_floor {q m A σ Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) (hAq : A ≤ q)
    (hσmax : σ + 1 ≤ q + A) (hΔ : Δ + A = q + σ)
    (hs : (s : ℚ) ≤ min (h (m : ℚ)) ((σ : ℚ) / ((A : ℚ) - 1))) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply nat_le_floor_of_rat_le
  apply hs.trans
  have hΔ' : (Δ : ℚ) = (q : ℚ) - (A : ℚ) + (σ : ℚ) := by
    have hΔcast : (Δ : ℚ) + (A : ℚ) = (q : ℚ) + (σ : ℚ) := by exact_mod_cast hΔ
    linarith
  rw [hΔ']
  exact subcase1a_min_le_nat hq hm hA hAq hσmax

/-- Floor form of Subcase 1b for `m≤4q-2`. -/
theorem subcase1b_floor_small_m {q m Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hmmax : m ≤ 4 * q - 2)
    (hΔ : q - 1 ≤ Δ) (hs : (s : ℚ) ≤ h (m : ℚ)) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply nat_le_floor_of_rat_le
  apply hs.trans
  apply subcase1b_h_le_y (by exact_mod_cast hq) (by exact_mod_cast hm)
  · have hc : ((4 * q - 2 : ℕ) : ℚ) = 4 * (q : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 4 * q)]
      push_cast
      ring
    rw [← hc]
    exact_mod_cast hmmax
  · have hc : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 :=
      Nat.cast_sub (by omega : 1 ≤ q)
    rw [← hc]
    exact_mod_cast hΔ

/-- Floor form of Subcase 1b for `m≥4q-1`, with `Δ=q-1+σ` encoded by
`Δ+1=q+σ`. -/
theorem subcase1b_floor_large_m {q m σ Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 4 * q - 1 ≤ m) (hσq : σ ≤ q)
    (hΔ : Δ + 1 = q + σ) (hs : (s : ℚ) ≤ (σ : ℚ)) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply nat_le_floor_of_rat_le
  apply hs.trans
  have hΔ' : (Δ : ℚ) = (q : ℚ) - 1 + (σ : ℚ) := by
    have hc : (Δ : ℚ) + 1 = (q : ℚ) + (σ : ℚ) := by exact_mod_cast hΔ
    linarith
  rw [hΔ']
  apply subcase1b_sigma_le_y (by exact_mod_cast hq) _ (by positivity) (by exact_mod_cast hσq)
  have hc : ((4 * q - 1 : ℕ) : ℚ) = 4 * (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * q)]
    push_cast
    ring
  rw [← hc]
  exact_mod_cast hm

/-- Floor form of Case 2.  For `q≥26`, `q<4A+3` is exactly the natural
translation of `(q-3)/4<A`, and `Δ+1≤2q` is `Δ≤2q-1`. -/
theorem case2_floor {q m A Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : q < 4 * A + 3)
    (hΔmax : Δ + 1 ≤ 2 * q)
    (hs : (s : ℚ) ≤ (Δ : ℚ) / ((A : ℚ) - 1)) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply nat_le_floor_of_rat_le
  apply hs.trans
  have hA' : ((q : ℚ) - 3) / 4 < (A : ℚ) := by
    have hc : (q : ℚ) < 4 * (A : ℚ) + 3 := by exact_mod_cast hA
    linarith
  have hΔmax' : (Δ : ℚ) ≤ 2 * (q : ℚ) - 1 := by
    have hc : (Δ : ℚ) + 1 ≤ 2 * (q : ℚ) := by exact_mod_cast hΔmax
    linarith
  exact case2_div_le (by exact_mod_cast hq) (by exact_mod_cast hm)
    hA' (by positivity) hΔmax'

end Paper13Case1
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper13Case1

/-- Cast a natural-division upper bound to the rational-division bound. -/
lemma rat_le_div_of_nat_le_div {s a b : ℕ} (hs : s ≤ a / b) :
    (s : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hs' : (s : ℚ) ≤ ((a / b : ℕ) : ℚ) := by exact_mod_cast hs
  exact hs'.trans Nat.cast_div_le

/-- Specialized form with denominator `A-1`, without truncated subtraction
after the cast. -/
lemma rat_le_div_of_nat_le_div_sub_one {s a A : ℕ} (hA : 1 ≤ A)
    (hs : s ≤ a / (A - 1)) : (s : ℚ) ≤ (a : ℚ) / ((A : ℚ) - 1) := by
  have hc : ((A - 1 : ℕ) : ℚ) = (A : ℚ) - 1 := Nat.cast_sub hA
  rw [← hc]
  exact rat_le_div_of_nat_le_div hs

/-- For even `m`, the rational `h` is exactly the cast of the natural
`m/2-1`. -/
lemma h_eq_natCast_of_even {m : ℕ} (hm : 2 ≤ m) (heven : 2 ∣ m) :
    h (m : ℚ) = ((m / 2 - 1 : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : 2 * k / 2 = k := by omega
  have hk : 1 ≤ k := by omega
  rw [hdiv, Nat.cast_sub hk]
  unfold h
  push_cast
  ring

/-- Subcase 1a with the natural-division structural bound as input. -/
theorem subcase1a_floor_natdiv {q m A σ Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A) (hAq : A ≤ q)
    (hσmax : σ + 1 ≤ q + A) (hΔ : Δ + A = q + σ) (heven : 2 ∣ m)
    (hs : s ≤ min (m / 2 - 1) (σ / (A - 1))) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply subcase1a_floor hq hm hA hAq hσmax hΔ
  apply le_min
  · rw [h_eq_natCast_of_even (by omega) heven]
    exact_mod_cast (le_min_iff.mp hs).1
  · exact rat_le_div_of_nat_le_div_sub_one (by omega) (le_min_iff.mp hs).2

/-- Small-`m` Subcase 1b with a natural `s≤m/2-1` hypothesis. -/
theorem subcase1b_floor_small_m_nat {q m Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hmmax : m ≤ 4 * q - 2)
    (hΔ : q - 1 ≤ Δ) (heven : 2 ∣ m) (hs : s ≤ m / 2 - 1) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply subcase1b_floor_small_m hq hm hmmax hΔ
  rw [h_eq_natCast_of_even (by omega) heven]
  exact_mod_cast hs

/-- Large-`m` Subcase 1b with a natural `s≤σ` hypothesis. -/
theorem subcase1b_floor_large_m_nat {q m σ Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 4 * q - 1 ≤ m) (hσq : σ ≤ q)
    (hΔ : Δ + 1 = q + σ) (hs : s ≤ σ) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  exact subcase1b_floor_large_m hq hm hσq hΔ (by exact_mod_cast hs)

/-- Case 2 with a natural-division structural bound as input. -/
theorem case2_floor_natdiv {q m A Δ s : ℕ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : q < 4 * A + 3)
    (hΔmax : Δ + 1 ≤ 2 * q) (hs : s ≤ Δ / (A - 1)) :
    s ≤ ⌊y (q : ℚ) (m : ℚ) (Δ : ℚ)⌋₊ := by
  apply case2_floor hq hm hA hΔmax
  exact rat_le_div_of_nat_le_div_sub_one (by omega) hs

end Paper13Case1
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper13

noncomputable section

open Paper13Case1

/-- The rational function `y(q,m,Δ)` with natural inputs equals the rational
cast of the natural division `mΔ/(q+Δ)`, so its natural floor is the
natural-number division. -/
lemma floor_y_eq_natdiv (q m Delta : ℕ) :
    ⌊Paper13Case1.y (q : ℚ) (m : ℚ) (Delta : ℚ)⌋₊ = m * Delta / (q + Delta) := by
  unfold Paper13Case1.y
  have hq : (q : ℚ) + (Delta : ℚ) = ((q + Delta : ℕ) : ℚ) := by push_cast; ring
  have hm : (m : ℚ) * (Delta : ℚ) = ((m * Delta : ℕ) : ℚ) := by push_cast; ring
  rw [hq, hm]
  exact Nat.floor_div_eq_div (m * Delta) (q + Delta)

/-- A residue with deficit `a1` and large-deficit threshold `≥ (q-1)/2` is
the unique large-deficit residue. -/
lemma eq_large_of_deficit_a1 (S : NS) {i r : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (hr : Paper9.deficit S r = a1 S)
    (hlarge : S.q - 1 ≤ 2 * Paper9.deficit S i) :
    r ∈ largeDeficitSet S := by
  rw [mem_largeDeficitSet]
  refine ⟨hr1, hrm, ?_⟩
  rw [hr, ← hdi]
  exact hlarge

/-- If `i` is the unique large-deficit residue, then `a1 = d_i` and the
maximum multiplicity in the deficit partition is one. -/
lemma case1_max_unique (S : NS) (hq : 26 ≤ S.q) {i : ℕ}
    (hiL : i ∈ largeDeficitSet S)
    (hone : largeDeficitSet S = {i}) :
    Paper9.deficit S i = a1 S ∧
      (Paper9.semigroupDeficitPartition S).count (a1 S) = 1 := by
  classical
  obtain ⟨hi1, him, hlarge⟩ := mem_largeDeficitSet.mp hiL
  have hq2 : 2 ≤ S.q := by omega
  have hdi_le_a1 : Paper9.deficit S i ≤ a1 S := deficit_le_a1 S hi1 him
  have hdi_pos : 0 < Paper9.deficit S i := by omega
  have hne : Paper9.semigroupDeficitPartition S ≠ [] := by
    intro hempty
    have hmem : Paper9.deficit S i ∈ Paper9.semigroupDeficitPartition S :=
      (mem_semigroupDeficitPartition_iff).mpr ⟨i, hi1, him, hdi_pos, rfl⟩
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨r, hr1, hrm, hdr_eq, hposr⟩ := exists_deficit_eq_a1 S hne
  have ha1_le_di : a1 S ≤ Paper9.deficit S i := by
    by_cases hri : r = i
    · rw [hri] at hdr_eq
      omega
    · have hrn : r ∉ largeDeficitSet S := by
        rw [hone]
        simp [hri]
      have hnot : ¬ (S.q - 1 ≤ 2 * Paper9.deficit S r) := by
        intro h
        exact hrn (mem_largeDeficitSet.mpr ⟨hr1, hrm, h⟩)
      have hlt : Paper9.deficit S r < Paper9.deficit S i := by omega
      omega
  have hdi_eq : Paper9.deficit S i = a1 S := le_antisymm hdi_le_a1 ha1_le_di
  -- Count of `a1` in the deficit partition is one: every residue with deficit `a1` lies in `largeDeficitSet`.
  have hcount_le : (Paper9.semigroupDeficitPartition S).count (a1 S) ≤ 1 := by
    rw [count_semigroupDeficitPartition_eq S (a1 S)]
    by_contra hgt
    have h2 : 2 ≤ ((Paper9.positiveDeficitResidues S).filter
        (fun r => Paper9.deficit S r = a1 S)).card := by omega
    have hsub : (Paper9.positiveDeficitResidues S).filter
        (fun r => Paper9.deficit S r = a1 S) ⊆ largeDeficitSet S := by
      intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨hrpos, hreq⟩ := hr
      obtain ⟨hr1, hrm, hdrpos⟩ := Paper9.mem_positiveDeficitResidues.mp hrpos
      exact eq_large_of_deficit_a1 S hi1 him hr1 hrm hdi_eq hreq hlarge
    have hcard := Finset.card_le_card hsub
    have honecard : (largeDeficitSet S).card = 1 := by rw [hone]; simp
    omega
  have hcount_pos : 0 < (Paper9.semigroupDeficitPartition S).count (a1 S) := by
    apply List.count_pos_iff.mpr
    exact (mem_semigroupDeficitPartition_iff).mpr ⟨i, hi1, him, hdi_pos, hdi_eq⟩
  have hcount_eq : (Paper9.semigroupDeficitPartition S).count (a1 S) = 1 := by omega
  exact ⟨hdi_eq, hcount_eq⟩

/-- If `i` is the unique large-deficit residue, then `s = s_i`: every
decomposable residue has a witnessing pair involving `i`. -/
lemma sparseDecomposableCard_eq_selfPairCount_of_unique_large (S : NS)
    (hq : 26 ≤ S.q) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hone : largeDeficitSet S = {i}) :
    sparseDecomposableCard S = selfPairCount S i := by
  classical
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hself : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  have hself_le : selfPairCount S i ≤ sparseDecomposableCard S := by
    rw [hself]
    unfold sparseDecomposableCard
    exact Finset.card_filter_le _ _
  have hs_le : sparseDecomposableCard S ≤ selfPairCount S i := by
    rw [hself]
    unfold sparseDecomposableCard
    apply Finset.card_le_card
    intro r hr
    apply Finset.mem_filter.mpr
    refine ⟨hr, ?_⟩
    obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hr
    obtain ⟨p, hp1, hple, hpm, hsum⟩ := Paper9.exists_ordered_apery_witness (r := r) hr
    have hp1m : p.1 < S.mult := lt_of_le_of_lt hple hpm
    have hp2_1 : 1 ≤ p.2 := by omega
    by_cases hp1i : p.1 = i
    · refine ⟨p.2, hp2_1, hpm, ?_⟩
      rw [hp1i] at hsum
      exact hsum
    · by_cases hp2i : p.2 = i
      · refine ⟨p.1, hp1, hp1m, ?_⟩
        rw [hp2i] at hsum
        rw [Nat.add_comm]
        exact hsum
      · exfalso
        have hnot1 : ¬ (S.q - 1 ≤ 2 * Paper9.deficit S p.1) := by
          intro h
          have hmem : p.1 ∈ largeDeficitSet S :=
            mem_largeDeficitSet.mpr ⟨hp1, hp1m, h⟩
          rw [hone] at hmem
          exact hp1i (by simpa using hmem)
        have hnot2 : ¬ (S.q - 1 ≤ 2 * Paper9.deficit S p.2) := by
          intro h
          have hmem : p.2 ∈ largeDeficitSet S :=
            mem_largeDeficitSet.mpr ⟨hp2_1, hpm, h⟩
          rw [hone] at hmem
          exact hp2i (by simpa using hmem)
        have hp := lem_pairsumbound S hp1 hp1m hp2_1 hpm hr1 hrm hsum
        omega
  exact le_antisymm hs_le hself_le

/-- When `A = 1` and `2i ≡ 0 (mod m)`, the cycle count satisfies
`s_i ≤ Δ - d_i`.  Every source is distinct from `i` and has positive deficit,
so `s_i` is at most the sum of the remaining deficits. -/
lemma selfPairCount_le_sigma_of_A_eq_one (S : NS) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = S.q - 1)
    (h2i : 2 * i % S.mult = 0) :
    selfPairCount S i ≤ sparseDelta S - Paper9.deficit S i := by
  classical
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hself : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  by_cases hWempty : W = ∅
  · have hz : selfPairCount S i = 0 := by rw [hself, hWempty]; simp
    rw [hz]
    exact Nat.zero_le _
  · obtain ⟨r0, hr0W⟩ := Finset.ne_empty_iff_nonempty.mp hWempty
    let src : ℕ → ℕ := fun r =>
      if h : r ∈ W then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hsrc_spec : ∀ r ∈ W, 1 ≤ src r ∧ src r < S.mult ∧
        Paper9.aperyW S i + Paper9.aperyW S (src r) = Paper9.aperyW S r := by
      intro r hr
      have hch : src r = Classical.choose (Finset.mem_filter.mp hr).2 := by
        simp [src, hr]
      rw [hch]
      exact Classical.choose_spec (Finset.mem_filter.mp hr).2
    have hsrc_inj : Set.InjOn src W := by
      intro r1 hr1 r2 hr2 heq
      obtain ⟨hr1Dec, _⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2Dec, _⟩ := Finset.mem_filter.mp hr2
      obtain ⟨hr11, hr1m, _⟩ := Paper9.mem_decomposableResidues.mp hr1Dec
      obtain ⟨hr21, hr2m, _⟩ := Paper9.mem_decomposableResidues.mp hr2Dec
      have hs1 := hsrc_spec r1 hr1
      have hs2 := hsrc_spec r2 hr2
      have hwr : Paper9.aperyW S r1 = Paper9.aperyW S r2 := by
        have h1 := hs1.2.2
        have h2 := hs2.2.2
        rw [heq] at h1
        omega
      calc
        r1 = Paper9.aperyW S r1 % S.mult := (Paper9.aperyW_mod hr1m).symm
        _ = Paper9.aperyW S r2 % S.mult := by rw [hwr]
        _ = r2 := Paper9.aperyW_mod hr2m
    have hsrc_ne_i : ∀ r ∈ W, src r ≠ i := by
      intro r hr hEq
      have hs := hsrc_spec r hr
      obtain ⟨hrDec, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
      have hs' := hs
      rw [hEq] at hs'
      have hmod := witnessVia_mod_eq S him him hrm hs'.2.2
      have hzero : (i + i) % S.mult = 0 := by
        rw [show i + i = 2 * i from by omega]
        exact h2i
      rw [hzero] at hmod
      omega
    have hsrc_pos : ∀ r ∈ W, 1 ≤ Paper9.deficit S (src r) := by
      intro r hr
      obtain ⟨hrDec, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
      have hs := hsrc_spec r hr
      have hd := Paper9.lem_deficit S hi1 him hs.1 hs.2.1 hr1 hrm hs.2.2
      exact hd.1.2
    have hcard_le_sum : W.card ≤ ∑ r ∈ W, Paper9.deficit S (src r) := by
      have h1 : W.card = ∑ r ∈ W, (1 : ℕ) := by
        rw [Finset.sum_const, Finset.card_eq_sum_ones]
        simp
      rw [h1]
      exact Finset.sum_le_sum (fun r hr => hsrc_pos r hr)
    have himage : (∑ r ∈ W, Paper9.deficit S (src r)) =
        ∑ j ∈ W.image src, Paper9.deficit S j := by
      exact (Finset.sum_image (f := fun j => Paper9.deficit S j) hsrc_inj).symm
    have hsub : W.image src ⊆ (Paper9.nonzeroResidues S).erase i := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      have hs := hsrc_spec r hr
      have hmem : src r ∈ Paper9.nonzeroResidues S :=
        Paper9.mem_nonzeroResidues.mpr ⟨hs.1, hs.2.1⟩
      exact Finset.mem_erase.mpr ⟨hsrc_ne_i r hr, hmem⟩
    have hiMem : i ∈ Paper9.nonzeroResidues S :=
      Paper9.mem_nonzeroResidues.mpr ⟨hi1, him⟩
    have hΔ : (∑ j ∈ W.image src, Paper9.deficit S j) ≤
        sparseDelta S - Paper9.deficit S i := by
      calc
        _ ≤ ∑ j ∈ (Paper9.nonzeroResidues S).erase i, Paper9.deficit S j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => Nat.zero_le _)
        _ = sparseDelta S - Paper9.deficit S i :=
          sum_erase_nonzeroResidues_deficit S hiMem
    rw [hself]
    exact le_trans hcard_le_sum (le_trans (by rw [himage]) hΔ)

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- **Theorem `thm:case1`.**  For `q ≥ 26`, `m ≥ 20`, `Δ ≤ 2q-1`, if the
large-deficit set `ℒ = {r : 2 d_r ≥ q-1}` has cardinality one, then
`s ≤ ⌊mΔ/(q+Δ)⌋`.  The proof connects the residue bounds of
`Paper13Residue` to the exact rational analysis in `Paper13Case1`. -/
theorem thm_case1 (S : NS) (hq : 26 ≤ S.q) (hm : 20 ≤ S.mult)
    (hDelta : sparseDelta S ≤ 2 * S.q - 1)
    (hL : (largeDeficitSet S).card = 1) :
    sparseDecomposableCard S ≤ S.mult * sparseDelta S / (S.q + sparseDelta S) := by
  classical
  obtain ⟨i, hiLset⟩ := Finset.card_eq_one.mp hL
  have hiL : i ∈ largeDeficitSet S := by
    rw [hiLset]
    simp
  have hone : largeDeficitSet S = {i} := hiLset
  obtain ⟨hi1, him, hlarge⟩ := mem_largeDeficitSet.mp hiL
  obtain ⟨hdi_a1, hcount1⟩ := case1_max_unique S hq hiL hone
  have hq2 : 2 ≤ S.q := by omega
  have ha1_le_q : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have hdi_pos : 0 < Paper9.deficit S i := by omega
  set A : ℕ := S.q - a1 S with hAdef
  have hA_ge_one : 1 ≤ A := by omega
  have hA_le_q : A ≤ S.q := by omega
  have hdi_qA : Paper9.deficit S i = S.q - A := by
    rw [hAdef]
    omega
  have hdi_le_Delta : Paper9.deficit S i ≤ sparseDelta S :=
    deficit_le_sparseDelta S hi1 him
  have hs_eq : sparseDecomposableCard S = selfPairCount S i :=
    sparseDecomposableCard_eq_selfPairCount_of_unique_large S hq hi1 him hone
  by_cases hdom : a2 S < S.q - 2 * A - 2
  · -- Case 1: dominance `a2 < q - 2A - 2`
    have hdom' : a2 S < S.q - 2 * (S.q - a1 S) - 2 := by
      simpa [hAdef] using hdom
    obtain ⟨h2i, hm2, hihalf⟩ := cor_selfpair S hi1 him hdi_a1 hdom'
    have hcycle : selfPairCount S i ≤ S.mult / 2 - 1 := lem_cycle S hi1 hm2
    have heven : 2 ∣ S.mult := ⟨i, hm2⟩
    let sig : ℕ := sparseDelta S - Paper9.deficit S i
    have hsig_le_Delta : sig ≤ sparseDelta S := Nat.sub_le _ _
    have hDelta_di : sparseDelta S = Paper9.deficit S i + sig := by
      unfold sig; omega
    by_cases hA2 : 2 ≤ A
    · -- Subcase 1a: `A ≥ 2`
      have hdrop : selfPairCount S i ≤ sig / (A - 1) := by
        simpa [sig] using lem_dropzero S hi1 him hA2 hdi_qA h2i
      have hsigma_max : sig + 1 ≤ S.q + A := by omega
      have hDelta_eq : sparseDelta S + A = S.q + sig := by omega
      have hs_bound : sparseDecomposableCard S ≤
          min (S.mult / 2 - 1) (sig / (A - 1)) := by
        rw [hs_eq]
        exact le_min hcycle hdrop
      have hfloor := Paper13Case1.subcase1a_floor_natdiv
        (q := S.q) (m := S.mult) (A := A) (σ := sig)
        (Δ := sparseDelta S) (s := sparseDecomposableCard S)
        hq hm hA2 hA_le_q hsigma_max hDelta_eq heven hs_bound
      simpa [floor_y_eq_natdiv] using hfloor
    · -- Subcase 1b: `A = 1`
      have hA1 : A = 1 := by omega
      have hdi_top : Paper9.deficit S i = S.q - 1 := by omega
      have hsig_le : selfPairCount S i ≤ sig := by
        simpa [sig] using selfPairCount_le_sigma_of_A_eq_one S hi1 him hdi_top h2i
      have hq1Δ : S.q - 1 ≤ sparseDelta S := by omega
      by_cases hmsmall : S.mult ≤ 4 * S.q - 2
      · have hs_bound : sparseDecomposableCard S ≤ S.mult / 2 - 1 := by
          rw [hs_eq]
          exact hcycle
        have hfloor := Paper13Case1.subcase1b_floor_small_m_nat
          (q := S.q) (m := S.mult) (Δ := sparseDelta S)
          (s := sparseDecomposableCard S) hq hm hmsmall hq1Δ heven hs_bound
        simpa [floor_y_eq_natdiv] using hfloor
      · have hmlarge : 4 * S.q - 1 ≤ S.mult := by omega
        have hσmaxq : sig ≤ S.q := by omega
        have hDelta_eq : sparseDelta S + 1 = S.q + sig := by omega
        have hs_bound : sparseDecomposableCard S ≤ sig := by
          rw [hs_eq]
          exact hsig_le
        have hfloor := Paper13Case1.subcase1b_floor_large_m_nat
          (q := S.q) (m := S.mult) (σ := sig) (Δ := sparseDelta S)
          (s := sparseDecomposableCard S) hq hmlarge hσmaxq hDelta_eq hs_bound
        simpa [floor_y_eq_natdiv] using hfloor
  · -- Case 2: dominance fails, `a2 ≥ q - 2A - 2`
    have hdom_ge : S.q - 2 * A - 2 ≤ a2 S := by omega
    -- The second largest deficit is below `(q-1)/2`.
    have ha2_half : 2 * a2 S < S.q - 1 := by
      by_cases h2zero : a2 S = 0
      · rw [h2zero]; omega
      · have h2pos : 0 < a2 S := Nat.pos_of_ne_zero h2zero
        have ha2mem : a2 S ∈ Paper9.semigroupDeficitPartition S := by
          unfold a2
          exact secondPart_mem_of_pos h2pos
        obtain ⟨r, hr1, hrm, hdrpos, hdr_eq⟩ :=
          mem_semigroupDeficitPartition_iff.mp ha2mem
        have ha1_pos : 0 < a1 S := by rw [← hdi_a1]; exact hdi_pos
        have ha2_lt_a1 : a2 S < a1 S := by
          unfold a2 a1
          exact secondPart_lt_maxPart_of_count_eq_one ha1_pos hcount1
        have hri : r ≠ i := by
          intro hEq
          rw [hEq, hdi_a1] at hdr_eq
          omega
        have hrn : r ∉ largeDeficitSet S := by
          rw [hone]
          simp [hri]
        have hnot : ¬ (S.q - 1 ≤ 2 * Paper9.deficit S r) := by
          intro h
          exact hrn (mem_largeDeficitSet.mpr ⟨hr1, hrm, h⟩)
        rw [hdr_eq] at hnot
        omega
    have hq_lt : S.q < 4 * A + 3 := by
      by_cases hqA : 2 * A + 2 ≤ S.q
      · omega
      · omega
    have hA2 : 2 ≤ A := by omega
    have hdrop : selfPairCount S i ≤ sparseDelta S / (A - 1) :=
      lem_drop_div S hi1 him hA2 hdi_qA
    have hΔmax : sparseDelta S + 1 ≤ 2 * S.q := by omega
    have hs_bound : sparseDecomposableCard S ≤ sparseDelta S / (A - 1) := by
      rw [hs_eq]
      exact hdrop
    have hfloor := Paper13Case1.case2_floor_natdiv
      (q := S.q) (m := S.mult) (A := A) (Δ := sparseDelta S)
      (s := sparseDecomposableCard S) hq hm hq_lt hΔmax hs_bound
    simpa [floor_y_eq_natdiv] using hfloor

end

end Paper13
end NumericalSemigroup
