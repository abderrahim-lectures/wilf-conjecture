import Mathlib

/-!
# General-profile arithmetic for depth four

This file is an independent extension of the central-profile calculation.  It
never assumes `p₃ = 0`.  The binomial polynomials are over `ℚ`; no numerical
semigroup or Macaulay statement is asserted as an axiom here.
-/

namespace GeneralProfileQ4

/-- The binomial polynomial `C(n,3)` over the rationals. -/
def C3 (n : ℚ) : ℚ := n * (n - 1) * (n - 2) / 6

/-- `R_n = 3n(n-1)+C(n,3)`. -/
def R (n : ℚ) : ℚ := 3 * n * (n - 1) + C3 n

/-- The direct general-profile expression for `G = W₀+C(n,3)-ρ`. -/
def directG (p₁ p₂ p₃ a u r b₂ b₃ b₄ : ℚ) : ℚ :=
  let n := p₁ + p₂ + p₃
  R n - n * p₂ - 2 * n * p₃ + (2 * n - 4) * a
    + (n - 4) * (u + r) - 4 * (b₂ + b₃ + b₄)

/-- The general-profile slack decomposition. -/
theorem slack_decomposition (p₁ p₂ p₃ a u r b₂ b₃ b₄ ov₃ o : ℚ) :
    let n := p₁ + p₂ + p₃
    let h := a + u
    let h₃ := r + b₃ + ov₃ + o
    let S₂ := R n + (n - 4) * h - 4 * h₃
    let S₃ := p₁ * (a + r) - 4 * b₄
    directG p₁ p₂ p₃ a u r b₂ b₃ b₄ =
      S₂ + S₃ + (p₂ + p₃) * (a + r) + 4 * ov₃ + 4 * o
        - n * p₂ - 2 * n * p₃ - 4 * b₂ := by
  intro n h h₃ S₂ S₃
  subst n h h₃ S₂ S₃
  simp only [directG, R, C3]
  ring

/-- Expansion of `H=m+2G` from the Apéry cardinality formula. -/
theorem H_expansion (p₁ p₂ p₃ a u r b₂ b₃ b₄ p₄ : ℚ) :
    let n := p₁ + p₂ + p₃
    let h := a + u
    let B := b₂ + b₃ + b₄
    let m := n + h + r + B + p₄
    m + 2 * directG p₁ p₂ p₃ a u r b₂ b₃ b₄ =
      2 * R n + n - 2 * n * p₂ - 4 * n * p₃ + p₄
        + 2 * n * a + (2 * n - 7) * (h + r) - 7 * B := by
  intro n h B m
  subst n h B m
  simp only [directG, R, C3]
  ring

/-- The polynomial simplification at the end of the high-`ρ` estimate. -/
theorem high_rho_constant (n : ℚ) :
    2 * R n + n - 7 * (n * (n - 1) / 2)
      - (n + 7) / 3 * (n * (n - 1) / 2) = C3 (n + 2) := by
  simp only [R, C3]
  ring

/-- Six times the universal high-`ρ` polynomial used for `n ≥ 19`. -/
theorem high_rho_large_n_polynomial (n : ℚ) :
    (n + 2) * (n + 1) * n - 24 * n * (n - 2)
      = n * ((n - 19) * (n - 2) + 12) := by
  ring

/-- Positivity of the last universal polynomial when `n ≥ 19`. -/
theorem high_rho_large_n_pos (n : ℚ) (hn : 19 ≤ n) :
    0 < C3 (n + 2) - 4 * n * (n - 2) := by
  have hnp : 0 < n := by linarith
  have hfac : 0 ≤ (n - 19) * (n - 2) := mul_nonneg (by linarith) (by linarith)
  have hpoly : 0 < (n + 2) * (n + 1) * n - 24 * n * (n - 2) := by
    rw [high_rho_large_n_polynomial]
    positivity
  have hid : C3 (n + 2) - 4 * n * (n - 2) =
      ((n + 2) * (n + 1) * n - 24 * n * (n - 2)) / 6 := by
    simp only [C3]
    ring
  rw [hid]
  linarith

/-- The general-profile high-`ρ` estimate.  The hypothesis `h6` is the
weakened consequence `3(r+b₃) ≤ (n+1)h` of `(6.6)` and `ov₃,o ≥ 0`. -/
theorem high_rho_H_lower_bound
    (p₁ p₂ p₃ n a u r b₂ b₃ b₄ p₄ : ℚ)
    (hn : n = p₁ + p₂ + p₃) (hp₁ : 2 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hb₂ : 0 ≤ b₂) (har : 0 ≤ a + r) (hp₄ : 0 ≤ p₄)
    (hU : a + u + b₂ ≤ n * (n - 1) / 2)
    (h6 : 3 * (r + b₃) ≤ (n + 1) * (a + u))
    (h7 : 4 * b₄ ≤ p₁ * (a + r)) :
    let H := 2 * R n + n - 2 * n * p₂ - 4 * n * p₃ + p₄
      + 2 * n * a + (2 * n - 7) * (a + u + r) - 7 * (b₂ + b₃ + b₄)
    C3 (n + 2) - 2 * n * p₂ - 4 * n * p₃ ≤ H := by
  intro H
  let U : ℚ := n * (n - 1) / 2
  have hn2 : 2 ≤ n := by linarith
  have hb2u : b₂ ≤ U - (a + u) := by dsimp [U]; linarith
  have hb3u : b₃ ≤ (n + 1) / 3 * (a + u) - r := by
    nlinarith
  have hsum : b₂ + b₃ + b₄ ≤ U + (n - 2) / 3 * (a + u) - r + b₄ := by
    nlinarith
  have hcoef : 0 ≤ 2 * n - (7 / 4 : ℚ) * p₁ := by
    rw [hn]
    nlinarith
  have hcombo : 0 ≤ 2 * n * (a + r) - 7 * b₄ := by
    have hnon : 0 ≤ (2 * n - (7 / 4 : ℚ) * p₁) * (a + r) :=
      mul_nonneg hcoef har
    nlinarith
  have hfirst : H ≥ 2 * R n + n - 2 * n * p₂ - 4 * n * p₃ + p₄ - 7 * U
      + 2 * n * (a + r) - 7 * b₄ - (n + 7) / 3 * (a + u) := by
    dsimp [H]
    nlinarith
  have hUle : a + u ≤ U := by linarith
  have hmul : 0 ≤ ((n + 7) / 3) * (U - (a + u)) := by
    apply mul_nonneg
    · linarith
    · linarith
  have hsecond : H ≥ 2 * R n + n - 2 * n * p₂ - 4 * n * p₃ - 7 * U
      - (n + 7) / 3 * U := by
    nlinarith
  have hconst : 2 * R n + n - 7 * U - (n + 7) / 3 * U = C3 (n + 2) := by
    dsimp [U]
    exact high_rho_constant n
  have hrewrite : 2 * R n + n - 2 * n * p₂ - 4 * n * p₃ - 7 * U
      - (n + 7) / 3 * U = C3 (n + 2) - 2 * n * p₂ - 4 * n * p₃ := by
    linarith
  rw [← hrewrite]
  exact hsecond

/-- Consequently the coarse high-`ρ` bound is uniformly positive for every
profile with `p₁ ≥ 2` and `n ≥ 19`. -/
theorem high_rho_large_n_profile_pos
    (p₁ p₂ p₃ : ℚ) (hp₁ : 2 ≤ p₁) (hp₂ : 0 ≤ p₂) (_hp₃ : 0 ≤ p₃)
    (hn : 19 ≤ p₁ + p₂ + p₃) :
    0 < C3 (p₁ + p₂ + p₃ + 2)
      - 2 * (p₁ + p₂ + p₃) * p₂ - 4 * (p₁ + p₂ + p₃) * p₃ := by
  let n := p₁ + p₂ + p₃
  have hsum : p₂ + p₃ ≤ n - 2 := by dsimp [n]; linarith
  have hweight : p₂ + 2 * p₃ ≤ 2 * (n - 2) := by linarith
  have hnnonneg : 0 ≤ n := by dsimp [n]; linarith
  have hmul : 2 * n * p₂ + 4 * n * p₃ ≤ 4 * n * (n - 2) := by
    have := mul_nonneg hnnonneg (sub_nonneg.mpr hweight)
    nlinarith
  have hp := high_rho_large_n_pos n hn
  dsimp [n] at hp ⊢
  change 0 < C3 (n + 2) - 2 * n * p₂ - 4 * n * p₃
  linarith

/-- A complete arithmetic certificate for the high-`ρ`, large-`n` regime.
Only the independently defined general-profile counts and their three Macaulay
bounds are needed to instantiate it. -/
theorem high_rho_certificate
    (p₁ p₂ p₃ a u r b₂ b₃ b₄ p₄ ρ : ℚ)
    (hp₁ : 2 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hn : 19 ≤ p₁ + p₂ + p₃)
    (hb₂ : 0 ≤ b₂) (har : 0 ≤ a + r) (hp₄ : 0 ≤ p₄)
    (hU : a + u + b₂ ≤ (p₁ + p₂ + p₃) * (p₁ + p₂ + p₃ - 1) / 2)
    (h6 : 3 * (r + b₃) ≤ (p₁ + p₂ + p₃ + 1) * (a + u))
    (h7 : 4 * b₄ ≤ p₁ * (a + r))
    (hρ : (p₁ + p₂ + p₃) + (a + u) + r + (b₂ + b₃ + b₄) + p₄ < 2 * ρ) :
    0 < ρ + directG p₁ p₂ p₃ a u r b₂ b₃ b₄ := by
  let n := p₁ + p₂ + p₃
  let H := 2 * R n + n - 2 * n * p₂ - 4 * n * p₃ + p₄
    + 2 * n * a + (2 * n - 7) * (a + u + r) - 7 * (b₂ + b₃ + b₄)
  have hlower : C3 (n + 2) - 2 * n * p₂ - 4 * n * p₃ ≤ H := by
    dsimp [H]
    exact high_rho_H_lower_bound p₁ p₂ p₃ n a u r b₂ b₃ b₄ p₄ rfl hp₁ hp₂ hp₃
      hb₂ har hp₄ hU h6 h7
  have hp : 0 < C3 (n + 2) - 2 * n * p₂ - 4 * n * p₃ := by
    dsimp [n]
    exact high_rho_large_n_profile_pos p₁ p₂ p₃ hp₁ hp₂ hp₃ hn
  have hH : 0 < H := lt_of_lt_of_le hp hlower
  have hexpand : n + (a + u) + r + (b₂ + b₃ + b₄) + p₄
      + 2 * directG p₁ p₂ p₃ a u r b₂ b₃ b₄ = H := by
    dsimp [H]
    exact H_expansion p₁ p₂ p₃ a u r b₂ b₃ b₄ p₄
  dsimp [n] at hexpand hρ
  nlinarith

end GeneralProfileQ4
