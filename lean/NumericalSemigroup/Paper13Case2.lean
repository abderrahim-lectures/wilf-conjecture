import NumericalSemigroup.Paper13Residue
import NumericalSemigroup.Paper13Case1

set_option maxHeartbeats 1000000

/-!
# Exact arithmetic for Paper 13, `thm:case2`

All numerical quantities in this file are rational numbers. The file is
standalone: it proves the analytic inequalities without numerical-semigroup
hypotheses. Casts from the natural parameters of the paper can be inserted at
the boundary.
-/

namespace NumericalSemigroup.Paper13.Case2

/-- `m / 2 - 1`, denoted `h` in the paper. -/
def h (m : ℚ) : ℚ := m / 2 - 1

/-- `m Δ / (q + Δ)`, with `Δ = q - A + σ`. -/
def y (q m A σ : ℚ) : ℚ := m * (q - A + σ) / (2 * q - A + σ)

/-- The drop-zero bound `σ / (A - 1)`. -/
def x (A σ : ℚ) : ℚ := σ / (A - 1)

/-- The concave function whose endpoint estimates are used in the paper. -/
def gap (q m A σ : ℚ) : ℚ := y q m A σ - x A σ

/-- The threshold `σ_* = (A - 1) h`. -/
def sigmaStar (A m : ℚ) : ℚ := (A - 1) * h m

/-- `Δ_* = q - A + σ_*`. -/
def deltaStar (q A m : ℚ) : ℚ := q - A + sigmaStar A m

/-- A Möbius term minus a linear term. -/
def mobiusLinear (m u v k σ : ℚ) : ℚ := m * (u + σ) / (v + σ) - σ / k

/-- Endpoint bounds for a concave Möbius-minus-linear function. -/
lemma le_mobiusLinear_of_endpoints {m u v k a b σ c : ℚ}
    (hm : 0 ≤ m) (huv : u ≤ v) (hk : k ≠ 0)
    (hva : 0 < v + a) (ha : a ≤ σ) (hσb : σ ≤ b)
    (hleft : c ≤ mobiusLinear m u v k a)
    (hright : c ≤ mobiusLinear m u v k b) :
    c ≤ mobiusLinear m u v k σ := by
  have hab : a ≤ b := ha.trans hσb
  have hvσ : 0 < v + σ := by linarith
  have hvb : 0 < v + b := by linarith
  by_cases hab_eq : a = b
  · have : σ = a := by linarith
    simpa [this] using hleft
  · have hab_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hab_eq)
    let t : ℚ := (σ - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hab_pos.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      exact (div_le_one hab_pos).2 (by linarith)
    have hσ_eq : σ = (1 - t) * a + t * b := by
      dsimp [t]
      field_simp [ne_of_gt hab_pos]
      <;> ring
    have hfactor : 0 ≤ m * (v - u) * t * (1 - t) * (b - a) ^ 2 := by
      positivity
    have hvconv : 0 < v + ((1 - t) * a + t * b) := by rwa [← hσ_eq]
    have hden : 0 < (v + ((1 - t) * a + t * b)) * (v + a) * (v + b) := by
      positivity
    have hid :
        mobiusLinear m u v k ((1 - t) * a + t * b) =
          (1 - t) * mobiusLinear m u v k a + t * mobiusLinear m u v k b +
            (m * (v - u) * t * (1 - t) * (b - a) ^ 2) /
              ((v + ((1 - t) * a + t * b)) * (v + a) * (v + b)) := by
      unfold mobiusLinear
      field_simp [hk, ne_of_gt hvconv, ne_of_gt hva, ne_of_gt hvb, ne_of_gt hden]
      <;> ring
    have havg : c ≤ (1 - t) * mobiusLinear m u v k a +
        t * mobiusLinear m u v k b := by
      calc
        c = (1 - t) * c + t * c := by ring
        _ ≤ (1 - t) * mobiusLinear m u v k a +
            t * mobiusLinear m u v k b :=
          add_le_add
            (mul_le_mul_of_nonneg_left hleft (by linarith))
            (mul_le_mul_of_nonneg_left hright ht0)
    rw [hσ_eq, hid]
    have hfrac : 0 ≤ (m * (v - u) * t * (1 - t) * (b - a) ^ 2) /
        ((v + ((1 - t) * a + t * b)) * (v + a) * (v + b)) :=
      div_nonneg hfactor hden.le
    linarith

/-- The target is increasing in `Δ`; here `Δ = q - A + σ`. -/
lemma y_mono {q m A σ τ : ℚ} (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hσ : σ ≤ τ) (hdenσ : 0 < 2 * q - A + σ) :
    y q m A σ ≤ y q m A τ := by
  have hdenτ : 0 < 2 * q - A + τ := by linarith
  have hprod : 0 ≤ m * q * (τ - σ) := by positivity
  unfold y
  apply (div_le_div_iff₀ hdenσ hdenτ).2
  nlinarith

/-- If `Δ ≥ q`, then the target is at least `m / 2`. -/
lemma half_le_y_of_delta_ge_q {q m A σ : ℚ} (hm : 0 ≤ m)
    (hdelta : q ≤ q - A + σ) (hden : 0 < 2 * q - A + σ) :
    m / 2 ≤ y q m A σ := by
  unfold y
  apply (le_div_iff₀ hden).2
  nlinarith

/-- `A + A₂ ≤ q`, from dominance and the second-large-deficit bound. -/
lemma A_add_A2_le_q {q A A₂ : ℚ} (hq : 26 ≤ q)
    (hdom : 2 * A + 3 ≤ A₂) (hA₂ : 2 * A₂ ≤ q + 1) :
    A + A₂ ≤ q := by
  nlinarith

/-- The arithmetic inequality `Δ_* ≥ q` used in both `A ≥ 2` subcases. -/
lemma q_le_deltaStar {q A m : ℚ} (hA : 2 ≤ A) (hm : 20 ≤ m) :
    q ≤ deltaStar q A m := by
  have hh : (9 : ℚ) ≤ h m := by unfold h; linarith
  have hp : 0 ≤ (A - 2) * (h m - 1) :=
    mul_nonneg (by linarith) (by linarith)
  unfold deltaStar sigmaStar
  nlinarith

/-- Consequence of `σ_* ≤ q + A - 1` in the form used by the paper. -/
lemma A_add_one_le_two_ratio {q A m : ℚ} (hm : 20 ≤ m)
    (hstar : sigmaStar A m ≤ q + A - 1) :
    A + 1 ≤ 2 * (q + m - 4) / (m - 4) := by
  have hm4 : 0 < m - 4 := by linarith
  apply (le_div_iff₀ hm4).2
  unfold sigmaStar h at hstar
  nlinarith

/-- The auxiliary inequality `q (m - 14) ≥ 2m - 8`. -/
lemma q_mul_m_sub_fourteen {q m : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m) :
    2 * m - 8 ≤ q * (m - 14) := by
  have hmul := mul_le_mul_of_nonneg_right hq (show (0 : ℚ) ≤ m - 14 by linarith)
  nlinarith

/-- Combined upper bound on `A + 1` in Subcase 1b, `σ ≥ σ_*`. -/
lemma A_add_one_le_q_ratio {q A m : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hstar : sigmaStar A m ≤ q + A - 1) :
    A + 1 ≤ q * (m - 12) / (m - 4) := by
  have hm4 : 0 < m - 4 := by linarith
  apply (le_div_iff₀ hm4).2
  have h₁ := A_add_one_le_two_ratio (q := q) (A := A) (m := m) hm hstar
  have h₁' := (le_div_iff₀ hm4).1 h₁
  have h₂ := q_mul_m_sub_fourteen hq hm
  nlinarith

/-- Cross-multiplied form of the `h + 3` target threshold. -/
lemma half_add_two_le_y_of_delta {q m A σ : ℚ} (hm : 20 ≤ m)
    (hden : 0 < 2 * q - A + σ)
    (hdelta : q * (m + 4) / (m - 4) ≤ q - A + σ) :
    m / 2 + 2 ≤ y q m A σ := by
  have hm4 : 0 < m - 4 := by linarith
  have hcross := (div_le_iff₀ hm4).1 hdelta
  unfold y
  apply (le_div_iff₀ hden).2
  nlinarith

/-- The polynomial endpoint check at `σ = σ_*` in Subcase 1b. -/
lemma deltaStar_ge_threshold {q A m : ℚ} (hA : 2 ≤ A) (hm : 20 ≤ m)
    (hstar : q - 1 ≤ sigmaStar A m) :
    q * (m + 4) / (m - 4) ≤ deltaStar q A m := by
  have hm4 : 0 < m - 4 := by linarith
  apply (div_le_iff₀ hm4).2
  have hm12 : (0 : ℚ) ≤ m - 12 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hstar hm12
  have hbracket : 0 ≤ ((m - 8) ^ 2 - 32) / 2 := by
    have hp : 0 ≤ (m - 20) * (m - 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hp : 0 ≤ (A - 2) * (((m - 8) ^ 2 - 32) / 2) :=
    mul_nonneg (by linarith) hbracket
  have hbase : 0 ≤ ((m - 8) ^ 2 - 32) / 2 - (m + 4) := by
    have hmprod : 0 ≤ (m - 20) * (m + 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold deltaStar sigmaStar h at *
  nlinarith

/-- Monotonicity in `A` gives the lower bound for `y` at `σ = q - 1`. -/
lemma y_q_sub_one_lower {q m A : ℚ} (hq : 1 ≤ q) (hm : 0 ≤ m)
    (hA : 2 * A ≤ q + 1) :
    m * (3 * q - 3) / (5 * q - 3) ≤ y q m A (q - 1) := by
  have hd₁ : 0 < 5 * q - 3 := by linarith
  have hd₂ : 0 < 3 * q - A - 1 := by linarith
  have heq : y q m A (q - 1) = m * (2 * q - A - 1) / (3 * q - A - 1) := by
    unfold y
    congr 1 <;> ring
  rw [heq]
  apply (div_le_div_iff₀ hd₁ hd₂).2
  have hp : 0 ≤ m * (q * (q + 1 - 2 * A)) := by positivity
  nlinarith

/-- The ceiling parameter `t` gives the paper's upper bound for `x(q-1)`. -/
lemma x_q_sub_one_le {q A m t : ℚ} (ht : 0 < t) (htA : t ≤ A - 1)
    (hq : 1 ≤ q) (hqt : q ≤ t * h m) :
    x A (q - 1) ≤ (t * h m - 1) / t := by
  have hApos : 0 < A - 1 := ht.trans_le htA
  unfold x
  apply (div_le_div_iff₀ hApos ht).2
  have h₁ : (q - 1) * t ≤ (q - 1) * (A - 1) :=
    mul_le_mul_of_nonneg_left htA (by linarith)
  have h₂ : (q - 1) * (A - 1) ≤ (t * h m - 1) * (A - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hApos.le
  linarith

/-- In particular, the same ceiling construction gives `x(q-1) < h`. -/
lemma x_q_sub_one_lt_h {q A m t : ℚ} (ht : 0 < t) (htA : t ≤ A - 1)
    (hq : 1 ≤ q) (hqt : q ≤ t * h m) :
    x A (q - 1) < h m := by
  have hx := x_q_sub_one_le ht htA hq hqt
  have hlast : (t * h m - 1) / t < h m := by
    apply (div_lt_iff₀ ht).2
    linarith
  exact hx.trans_lt hlast

/-- The uniform `m ≥ 24` estimate at `σ = q - 1`. -/
lemma three_lt_large_m_endpoint {q m : ℚ} (hq : 26 ≤ q) (hm : 24 ≤ m) :
    3 < m * (3 * q - 3) / (5 * q - 3) - h m := by
  have hd : 0 < 5 * q - 3 := by linarith
  have hp : 0 ≤ (m - 24) * (q - 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hcross : 4 * (5 * q - 3) < m * (q - 3) := by nlinarith
  unfold h
  rw [lt_sub_iff_add_lt]
  apply (lt_div_iff₀ hd).2
  nlinarith

/-- Exact `m = 20`, `h = 9` endpoint check, valid for every `t ≥ 3`. -/
lemma three_lt_twenty_endpoint {t : ℚ} (ht : 3 ≤ t) :
    3 < 20 * (27 * t - 27) / (45 * t - 43) - (9 * t - 1) / t := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < 45 * t - 43 := by linarith
  have hX : 3 + (9 * t - 1) / t = (12 * t - 1) / t := by
    field_simp [ne_of_gt ht0]
    <;> ring
  rw [lt_sub_iff_add_lt, hX]
  apply (div_lt_div_iff₀ ht0 hd).2
  nlinarith

/-- Exact `m = 22`, `h = 10` endpoint check, valid for every `t ≥ 3`. -/
lemma three_lt_twenty_two_endpoint {t : ℚ} (ht : 3 ≤ t) :
    3 < 22 * (30 * t - 30) / (50 * t - 48) - (10 * t - 1) / t := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < 50 * t - 48 := by linarith
  have hX : 3 + (10 * t - 1) / t = (13 * t - 1) / t := by
    field_simp [ne_of_gt ht0]
    <;> ring
  rw [lt_sub_iff_add_lt, hX]
  apply (div_lt_div_iff₀ ht0 hd).2
  have hfac : 0 < 5 * t - 8 := by linarith
  have hp : 0 < (t + 3) * (5 * t - 8) := mul_pos (by linarith) hfac
  nlinarith

/-- The other endpoint `σ = q + A - 1`, where `Δ = 2q - 1`. -/
lemma half_add_two_le_y_at_max {q m A : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m) :
    m / 2 + 2 ≤ y q m A (q + A - 1) := by
  have hd : 0 < 3 * q - 1 := by linarith
  have heq : y q m A (q + A - 1) = m * (2 * q - 1) / (3 * q - 1) := by
    unfold y
    congr 1 <;> ring
  rw [heq]
  apply (le_div_iff₀ hd).2
  have hp : 0 ≤ (m - 20) * (q - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- In the `σ ≥ σ_*` part of Subcase 1a, `Δ ≥ Δ_* ≥ q`. -/
lemma half_le_y_of_sigmaStar_le {q m A σ : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hA : 2 ≤ A) (hσ : sigmaStar A m ≤ σ) :
    m / 2 ≤ y q m A σ := by
  have hdstar := q_le_deltaStar (q := q) (A := A) (m := m) hA hm
  have hdenStar : 0 < 2 * q - A + sigmaStar A m := by
    unfold deltaStar at hdstar
    linarith
  have hmono := y_mono (q := q) (A := A) (m := m) (by linarith) (by linarith)
    hσ hdenStar
  have hhalf := half_le_y_of_delta_ge_q (q := q) (A := A) (m := m)
    (σ := sigmaStar A m) (by linarith) (by simpa [deltaStar] using hdstar) hdenStar
  exact hhalf.trans hmono

/-- The `σ ≥ σ_*` part of Subcase 1b, before applying the structural bound
`s ≤ h + 3`. -/
lemma half_add_two_le_y_of_sigmaStar_branch {q m A σ : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hstar : sigmaStar A m ≤ q + A - 1)
    (hdelta : 2 * q - A - 1 ≤ q - A + σ)
    (hden : 0 < 2 * q - A + σ) :
    m / 2 + 2 ≤ y q m A σ := by
  have hm4 : 0 < m - 4 := by linarith
  have hA := A_add_one_le_q_ratio (q := q) (A := A) hq hm hstar
  have hAcross := (le_div_iff₀ hm4).1 hA
  have hd : q * (m + 4) / (m - 4) ≤ 2 * q - A - 1 := by
    apply (div_le_iff₀ hm4).2
    nlinarith
  exact half_add_two_le_y_of_delta hm hden (hd.trans hdelta)

/-- Lower estimate on `Δ` when `A = 1` and the second deficit is large. -/
lemma q_le_delta_of_second_large {q A₂ : ℚ} (hq : 26 ≤ q)
    (hA₂ : 2 * A₂ ≤ q + 1) :
    q ≤ 2 * q - 1 - A₂ := by
  nlinarith

/-- The final `A = 1`, `R_s ≥ τ` endpoint inequality. -/
lemma half_add_two_lt_A_one_lower {q m : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m) :
    m / 2 + 2 < m * (2 * q - 2) / (3 * q - 2) := by
  have hd : 0 < 3 * q - 2 := by linarith
  apply (lt_div_iff₀ hd).2
  have hp : 0 ≤ (m - 20) * (q - 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Monotonicity of the lower ratio used at `σ = q - 1`. -/
lemma lowerRatio_mono {q₀ q m : ℚ} (hm : 0 ≤ m) (hq : q₀ ≤ q)
    (hd₀ : 0 < 5 * q₀ - 3) :
    m * (3 * q₀ - 3) / (5 * q₀ - 3) ≤ m * (3 * q - 3) / (5 * q - 3) := by
  have hd : 0 < 5 * q - 3 := by linarith
  apply (div_le_div_iff₀ hd₀ hd).2
  have hp : 0 ≤ m * (q - q₀) := mul_nonneg hm (by linarith)
  nlinarith

/-- The complete lower-endpoint estimate `y - x > 3` at `σ = q - 1`.
The hypotheses at `m = 20,22` are precisely the integer ceiling bounds in the
paper. For `m ≥ 24` they are not needed. -/
lemma three_lt_gap_q_sub_one {q m A t : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hcases : m = 20 ∨ m = 22 ∨ 24 ≤ m)
    (hA : 2 * A ≤ q + 1)
    (ht : 0 < t) (htA : t ≤ A - 1) (hqt : q ≤ t * h m)
    (h20 : m = 20 → 3 ≤ t ∧ 9 * t - 8 ≤ q)
    (h22 : m = 22 → 3 ≤ t ∧ 10 * t - 9 ≤ q) :
    3 < gap q m A (q - 1) := by
  have hy := y_q_sub_one_lower (q := q) (m := m) (A := A)
    (by linarith) (by linarith) hA
  have hx := x_q_sub_one_le (q := q) (A := A) (m := m) (t := t)
    ht htA (by linarith) hqt
  rcases hcases with rfl | rfl | hm24
  · obtain ⟨ht3, hq20⟩ := h20 rfl
    have hd₀ : (0 : ℚ) < 5 * (9 * t - 8) - 3 := by linarith
    have hym := lowerRatio_mono (q₀ := 9 * t - 8) (q := q) (m := 20)
      (by norm_num) hq20 hd₀
    norm_num [h] at hx hym
    have hx' : x A (q - 1) ≤ (9 * t - 1) / t := by
      simpa [mul_comm] using hx
    have hym' : 20 * (27 * t - 27) / (45 * t - 43) ≤
        20 * (3 * q - 3) / (5 * q - 3) := by
      convert hym using 1 <;> ring
    have hend := three_lt_twenty_endpoint ht3
    dsimp [gap]
    linarith
  · obtain ⟨ht3, hq22⟩ := h22 rfl
    have hd₀ : (0 : ℚ) < 5 * (10 * t - 9) - 3 := by linarith
    have hym := lowerRatio_mono (q₀ := 10 * t - 9) (q := q) (m := 22)
      (by norm_num) hq22 hd₀
    norm_num [h] at hx hym
    have hx' : x A (q - 1) ≤ (10 * t - 1) / t := by
      simpa [mul_comm] using hx
    have hym' : 22 * (30 * t - 30) / (50 * t - 48) ≤
        22 * (3 * q - 3) / (5 * q - 3) := by
      convert hym using 1 <;> ring
    have hend := three_lt_twenty_two_endpoint ht3
    dsimp [gap]
    linarith
  · have hx' := x_q_sub_one_lt_h (q := q) (A := A) (m := m) (t := t)
      ht htA (by linarith) hqt
    have hend := three_lt_large_m_endpoint hq hm24
    dsimp [gap]
    linarith

/-- Concavity interval for Subcase 1a (`A ≥ 2`, `R_s < τ`). -/
lemma one_le_gap_subcase1a {q m A A₂ σ : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A)
    (hdom : 2 * A + 3 ≤ A₂) (hA₂ : 2 * A₂ ≤ q + 1)
    (ha : q - A₂ ≤ σ)
    (hσb : σ ≤ min (sigmaStar A m) (q + A - 1))
    (hσstar : σ < sigmaStar A m) :
    1 ≤ gap q m A σ := by
  have hsum := A_add_A2_le_q hq hdom hA₂
  have hm0 : (0 : ℚ) ≤ m := by linarith
  have hA1 : 0 < A - 1 := by linarith
  have hstar_a : q - A₂ < sigmaStar A m := ha.trans_lt hσstar
  have hxa : x A (q - A₂) < h m := by
    unfold x
    apply (div_lt_iff₀ hA1).2
    simpa [sigmaStar, mul_comm] using hstar_a
  have hdena : 0 < 2 * q - A + (q - A₂) := by nlinarith
  have hya : m / 2 ≤ y q m A (q - A₂) :=
    half_le_y_of_delta_ge_q hm0 (by nlinarith) hdena
  have hleft : 1 ≤ gap q m A (q - A₂) := by
    dsimp [gap]
    unfold h at hxa
    linarith
  have hright : 1 ≤ gap q m A (min (sigmaStar A m) (q + A - 1)) := by
    by_cases hs : sigmaStar A m ≤ q + A - 1
    · rw [min_eq_left hs]
      have hd := q_le_deltaStar (q := q) (A := A) (m := m) hA hm
      have hden : 0 < 2 * q - A + sigmaStar A m := by
        unfold deltaStar at hd
        linarith
      have hy : m / 2 ≤ y q m A (sigmaStar A m) :=
        half_le_y_of_delta_ge_q hm0 (by simpa [deltaStar] using hd) hden
      have hx : x A (sigmaStar A m) = h m := by
        unfold x sigmaStar
        field_simp [ne_of_gt hA1]
        <;> ring
      dsimp [gap]
      rw [hx]
      unfold h at *
      linarith
    · have hs' : q + A - 1 ≤ sigmaStar A m := by linarith
      rw [min_eq_right hs']
      have hx : x A (q + A - 1) < h m := by
        unfold x
        apply (div_lt_iff₀ hA1).2
        have : q + A - 1 < sigmaStar A m := by linarith
        simpa [sigmaStar, mul_comm] using this
      have hy : m / 2 ≤ y q m A (q + A - 1) :=
        half_le_y_of_delta_ge_q hm0 (by linarith) (by nlinarith)
      dsimp [gap]
      unfold h at hx
      linarith
  simpa [gap, mobiusLinear, y, x] using
    (le_mobiusLinear_of_endpoints (m := m) (u := q - A) (v := 2 * q - A)
      (k := A - 1) (a := q - A₂) (b := min (sigmaStar A m) (q + A - 1))
      (σ := σ) (c := 1) hm0 (by linarith) (ne_of_gt hA1) hdena ha hσb
      (by simpa [gap, mobiusLinear, y, x] using hleft)
      (by simpa [gap, mobiusLinear, y, x] using hright))

/-- Full analytic estimate in Subcase 1a, given the structural bound
`s ≤ min(h,x) + 1`. -/
lemma subcase1a_target {q m A A₂ σ s : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A)
    (hdom : 2 * A + 3 ≤ A₂) (hA₂ : 2 * A₂ ≤ q + 1)
    (ha : q - A₂ ≤ σ) (hmax : σ ≤ q + A - 1)
    (hs : s ≤ min (h m) (x A σ) + 1) :
    s ≤ y q m A σ := by
  by_cases hσ : sigmaStar A m ≤ σ
  · have hy := half_le_y_of_sigmaStar_le (q := q) (A := A) (σ := σ) hq hm hA hσ
    have hs' : s ≤ h m + 1 := by
      have hmin := min_le_left (h m) (x A σ)
      linarith
    unfold h at hs'
    linarith
  · have hσstar : σ < sigmaStar A m := by linarith
    have hg := one_le_gap_subcase1a (q := q) (m := m) (A := A) (A₂ := A₂)
      (σ := σ) hq hm hA hdom hA₂ ha (le_min (by linarith) hmax) hσstar
    have hs' : s ≤ x A σ + 1 := by
      have hmin := min_le_right (h m) (x A σ)
      linarith
    dsimp [gap] at hg
    linarith

/-- Concavity interval for Subcase 1b (`A ≥ 2`, `R_s ≥ τ`). -/
lemma three_le_gap_subcase1b {q m A σ t : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A)
    (hAupper : 2 * A ≤ q + 1)
    (hcases : m = 20 ∨ m = 22 ∨ 24 ≤ m)
    (ha : q - 1 ≤ σ)
    (hσb : σ ≤ min (sigmaStar A m) (q + A - 1))
    (hσstar : σ < sigmaStar A m)
    (ht : 0 < t) (htA : t ≤ A - 1) (hqt : q ≤ t * h m)
    (h20 : m = 20 → 3 ≤ t ∧ 9 * t - 8 ≤ q)
    (h22 : m = 22 → 3 ≤ t ∧ 10 * t - 9 ≤ q) :
    3 ≤ gap q m A σ := by
  have hm0 : (0 : ℚ) ≤ m := by linarith
  have hA1 : 0 < A - 1 := by linarith
  have hstarLower : q - 1 < sigmaStar A m := ha.trans_lt hσstar
  have hdenLower : 0 < 2 * q - A + (q - 1) := by nlinarith
  have hleft : 3 ≤ gap q m A (q - 1) :=
    (three_lt_gap_q_sub_one hq hm hcases hAupper ht htA hqt h20 h22).le
  have hright : 3 ≤ gap q m A (min (sigmaStar A m) (q + A - 1)) := by
    by_cases hs : sigmaStar A m ≤ q + A - 1
    · rw [min_eq_left hs]
      have hd := deltaStar_ge_threshold (q := q) (A := A) (m := m)
        hA hm (by linarith)
      have hd' : q * (m + 4) / (m - 4) ≤ q - A + sigmaStar A m := by
        simpa [deltaStar] using hd
      have hthr : 0 < q * (m + 4) / (m - 4) :=
        div_pos (by nlinarith) (by nlinarith)
      have hden : 0 < 2 * q - A + sigmaStar A m := by linarith
      have hy := half_add_two_le_y_of_delta (q := q) (A := A) (m := m)
        (σ := sigmaStar A m) hm hden hd'
      have hx : x A (sigmaStar A m) = h m := by
        unfold x sigmaStar
        field_simp [ne_of_gt hA1]
      dsimp [gap]
      rw [hx]
      unfold h
      linarith
    · have hs' : q + A - 1 ≤ sigmaStar A m := by linarith
      rw [min_eq_right hs']
      have hx : x A (q + A - 1) < h m := by
        unfold x
        apply (div_lt_iff₀ hA1).2
        have hlt : q + A - 1 < sigmaStar A m := by linarith
        simpa [sigmaStar, mul_comm] using hlt
      have hy := half_add_two_le_y_at_max (q := q) (m := m) (A := A) hq hm
      have hh : h m = m / 2 - 1 := rfl
      dsimp [gap]
      linarith
  simpa [gap, mobiusLinear, y, x] using
    (le_mobiusLinear_of_endpoints (m := m) (u := q - A) (v := 2 * q - A)
      (k := A - 1) (a := q - 1) (b := min (sigmaStar A m) (q + A - 1))
      (σ := σ) (c := 3) hm0 (by linarith) (ne_of_gt hA1) hdenLower ha hσb
      (by simpa [gap, mobiusLinear, y, x] using hleft)
      (by simpa [gap, mobiusLinear, y, x] using hright))

/-- Full analytic estimate in Subcase 1b, given the structural bound
`s ≤ min(h,x) + 3`. -/
lemma subcase1b_target {q m A σ s t : ℚ}
    (hq : 26 ≤ q) (hm : 20 ≤ m) (hA : 2 ≤ A)
    (hAupper : 2 * A ≤ q + 1)
    (hcases : m = 20 ∨ m = 22 ∨ 24 ≤ m)
    (ha : q - 1 ≤ σ) (hmax : σ ≤ q + A - 1)
    (hdelta : 2 * q - A - 1 ≤ q - A + σ)
    (ht : 0 < t) (htA : t ≤ A - 1) (hqt : q ≤ t * h m)
    (h20 : m = 20 → 3 ≤ t ∧ 9 * t - 8 ≤ q)
    (h22 : m = 22 → 3 ≤ t ∧ 10 * t - 9 ≤ q)
    (hs : s ≤ min (h m) (x A σ) + 3) :
    s ≤ y q m A σ := by
  have hden : 0 < 2 * q - A + σ := by nlinarith
  by_cases hσ : sigmaStar A m ≤ σ
  · have hy := half_add_two_le_y_of_sigmaStar_branch (q := q) (A := A)
      (σ := σ) hq hm (hσ.trans hmax) hdelta hden
    have hs' : s ≤ h m + 3 := by
      have hmin := min_le_left (h m) (x A σ)
      linarith
    have hh : h m = m / 2 - 1 := rfl
    linarith
  · have hσstar : σ < sigmaStar A m := by linarith
    have hg := three_le_gap_subcase1b (q := q) (m := m) (A := A) (σ := σ)
      (t := t) hq hm hA hAupper hcases ha (le_min (by linarith) hmax) hσstar
      ht htA hqt h20 h22
    have hs' : s ≤ x A σ + 3 := by
      have hmin := min_le_right (h m) (x A σ)
      linarith
    dsimp [gap] at hg
    linarith

/-- The `A = 1`, `R_s < τ` target bound. -/
lemma A_one_small_rest_target {q m σ s : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hdelta : q ≤ q - 1 + σ) (hs : s ≤ h m + 1) :
    s ≤ y q m 1 σ := by
  have hden : 0 < 2 * q - 1 + σ := by linarith
  have hy := half_le_y_of_delta_ge_q (q := q) (m := m) (A := 1) (σ := σ)
    (by linarith) hdelta hden
  have hh : h m = m / 2 - 1 := rfl
  linarith

/-- The `A = 1`, `R_s ≥ τ` target bound. -/
lemma A_one_large_rest_target {q m σ s : ℚ} (hq : 26 ≤ q) (hm : 20 ≤ m)
    (hdelta : 2 * q - 2 ≤ q - 1 + σ) (hs : s ≤ h m + 3) :
    s ≤ y q m 1 σ := by
  have hσ : q - 1 ≤ σ := by linarith
  have hden₀ : 0 < 2 * q - 1 + (q - 1) := by linarith
  have hmono := y_mono (q := q) (m := m) (A := 1) (by linarith) (by linarith)
    hσ hden₀
  have heq : y q m 1 (q - 1) = m * (2 * q - 2) / (3 * q - 2) := by
    unfold y
    congr 1 <;> ring
  rw [heq] at hmono
  have hend := half_add_two_lt_A_one_lower hq hm
  have hh : h m = m / 2 - 1 := rfl
  linarith

/-- The natural ceiling parameter used at the lower endpoint. -/
def ceilParam (q H : ℕ) : ℕ := ⌈(q : ℚ) / (H : ℚ)⌉₊

/-- Exact rational specification of `ceilParam`. The last inequality is
`tH < q + H`, which specializes to the paper's `q ≥ 9t-8` and `q ≥ 10t-9`. -/
lemma ceilParam_spec {q A H : ℕ} (hq : 26 ≤ q) (hH : 0 < H) (hA : 1 ≤ A)
    (hstar : q - 1 < (A - 1) * H) :
    let t := (ceilParam q H : ℚ)
    0 < t ∧ t ≤ (A : ℚ) - 1 ∧ (q : ℚ) ≤ t * H ∧ t * H < q + H := by
  dsimp only
  have hHQ : (0 : ℚ) < H := by exact_mod_cast hH
  have hqQ : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have ht0Nat : 0 < ceilParam q H := by
    unfold ceilParam
    exact Nat.ceil_pos.mpr (div_pos hqQ hHQ)
  have ht0 : (0 : ℚ) < (ceilParam q H : ℚ) := by exact_mod_cast ht0Nat
  have hqt : (q : ℚ) ≤ (ceilParam q H : ℚ) * H := by
    have hc : (q : ℚ) / H ≤ (ceilParam q H : ℚ) := by
      simpa [ceilParam] using Nat.le_ceil ((q : ℚ) / (H : ℚ))
    exact (div_le_iff₀ hHQ).1 hc
  have hqle : q ≤ (A - 1) * H := by omega
  have htNat : ceilParam q H ≤ A - 1 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hHQ).2
    exact_mod_cast hqle
  have htA' : (ceilParam q H : ℚ) ≤ ((A - 1 : ℕ) : ℚ) := by exact_mod_cast htNat
  have htA : (ceilParam q H : ℚ) ≤ (A : ℚ) - 1 := by
    simpa [Nat.cast_sub hA] using htA'
  have hlt : (ceilParam q H : ℚ) < (q : ℚ) / H + 1 := by
    simpa [ceilParam] using Nat.ceil_lt_add_one (show (0 : ℚ) ≤ q / H by positivity)
  have hupper : (ceilParam q H : ℚ) * H < q + H := by
    calc
      (ceilParam q H : ℚ) * H < ((q : ℚ) / H + 1) * H :=
        mul_lt_mul_of_pos_right hlt hHQ
      _ = q + H := by field_simp [ne_of_gt hHQ]
  exact ⟨ht0, htA, hqt, hupper⟩

/-- For `H ≤ 10`, the hypothesis `q ≥ 26` forces the ceiling parameter to be
at least three. -/
lemma three_le_ceilParam {q H : ℕ} (hq : 26 ≤ q) (hH : 0 < H) (hH10 : H ≤ 10) :
    3 ≤ ceilParam q H := by
  by_contra hn
  have ht2 : ceilParam q H ≤ 2 := by omega
  have hHQ : (0 : ℚ) < H := by exact_mod_cast hH
  have hc : (q : ℚ) / H ≤ (2 : ℕ) := Nat.ceil_le.mp ht2
  have hqleQ : (q : ℚ) ≤ (2 : ℕ) * H := (div_le_iff₀ hHQ).1 hc
  have hqle : q ≤ 2 * H := by exact_mod_cast hqleQ
  omega

/-- An even `20 ≤ m < 24` is exactly `20` or `22`; this discharges the finite
case split without hiding odd exceptional multiplicities. -/
lemma even_twenty_or_twenty_two {m : ℕ} (hm : 20 ≤ m) (heven : 2 ∣ m)
    (hmlt : m < 24) : m = 20 ∨ m = 22 := by
  omega

/-- Final conversion from a rational upper bound to the displayed floor. -/
lemma nat_cast_le_floor {s : ℕ} {z : ℚ} (h : (s : ℚ) ≤ z) :
    (s : ℤ) ≤ ⌊z⌋ := by
  apply Int.le_floor.mpr
  exact_mod_cast h

/-- Subcase 1b with the ceiling parameter constructed internally. Here `H` is
the natural integer `h = m/2 - 1`; all other bounds remain in rational form so
that the structural semigroup estimates can be inserted directly. -/
lemma subcase1b_target_with_natural_ceiling {q A H : ℕ} {m σ s : ℚ}
    (hq : 26 ≤ (q : ℚ)) (hm : 20 ≤ m) (hA : 2 ≤ (A : ℚ))
    (hAupper : 2 * (A : ℚ) ≤ q + 1) (hHrel : h m = (H : ℚ))
    (hcases : m = 20 ∨ m = 22 ∨ 24 ≤ m)
    (hstarNat : q - 1 < (A - 1) * H)
    (ha : (q : ℚ) - 1 ≤ σ) (hmax : σ ≤ (q : ℚ) + A - 1)
    (hdelta : 2 * (q : ℚ) - A - 1 ≤ (q : ℚ) - A + σ)
    (hs : s ≤ min (h m) (x A σ) + 3) :
    s ≤ y q m A σ := by
  have hqNat : 26 ≤ q := by exact_mod_cast hq
  have hANat : 1 ≤ A := by exact_mod_cast (show (1 : ℚ) ≤ A by linarith)
  have hHposQ : (0 : ℚ) < H := by
    rw [← hHrel]
    unfold h
    linarith
  have hH : 0 < H := by exact_mod_cast hHposQ
  obtain ⟨ht, htA, hqt, hupper⟩ := ceilParam_spec hqNat hH hANat hstarNat
  have hqt' : (q : ℚ) ≤ (ceilParam q H : ℚ) * h m := by
    simpa [hHrel] using hqt
  apply subcase1b_target (t := (ceilParam q H : ℚ)) hq hm hA hAupper hcases
    ha hmax hdelta ht htA hqt'
  · intro hm20
    have hH9Q : (H : ℚ) = 9 := by
      rw [← hHrel, hm20]
      norm_num [h]
    have hH9 : H = 9 := by exact_mod_cast hH9Q
    subst H
    have ht3 := three_le_ceilParam hqNat hH (by norm_num)
    constructor
    · exact_mod_cast ht3
    · norm_num at hupper ⊢
      have huNat : ceilParam q 9 * 9 < q + 9 := by exact_mod_cast hupper
      have huNat' : 9 * ceilParam q 9 ≤ q + 8 := by omega
      have huQ : 9 * (ceilParam q 9 : ℚ) ≤ q + 8 := by exact_mod_cast huNat'
      linarith
  · intro hm22
    have hH10Q : (H : ℚ) = 10 := by
      rw [← hHrel, hm22]
      norm_num [h]
    have hH10 : H = 10 := by exact_mod_cast hH10Q
    subst H
    have ht3 := three_le_ceilParam hqNat hH (by norm_num)
    constructor
    · exact_mod_cast ht3
    · norm_num at hupper ⊢
      have huNat : ceilParam q 10 * 10 < q + 10 := by exact_mod_cast hupper
      have huNat' : 10 * ceilParam q 10 ≤ q + 9 := by omega
      have huQ : 10 * (ceilParam q 10 : ℚ) ≤ q + 9 := by exact_mod_cast huNat'
      linarith
  · exact hs

end NumericalSemigroup.Paper13.Case2

namespace NumericalSemigroup
namespace Paper13

noncomputable section

open Case2

/-- Under at least two large deficits, the positive-deficit partition is
nonempty. -/
lemma semigroupDeficitPartition_nonempty_of_large_two (S : NS) (hq : 26 ≤ S.q)
    (hlarge : 2 ≤ (largeDeficitSet S).card) :
    Paper9.semigroupDeficitPartition S ≠ [] := by
  have hcardpos : 0 < (largeDeficitSet S).card := by omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcardpos
  obtain ⟨hr1, hrm, hbig⟩ := mem_largeDeficitSet.mp hr
  have hdpos : 0 < Paper9.deficit S r := by omega
  have hmem : Paper9.deficit S r ∈ Paper9.semigroupDeficitPartition S :=
    (mem_semigroupDeficitPartition_iff).mpr ⟨r, hr1, hrm, hdpos, rfl⟩
  intro hempty
  rw [hempty] at hmem
  simp at hmem

/-- At least two large deficits force `2 a₂ ≥ q-1`. -/
lemma case2_a2_ge_half (S : NS) (hq : 26 ≤ S.q)
    (hlarge : 2 ≤ (largeDeficitSet S).card) :
    S.q - 1 ≤ 2 * a2 S := by
  have hne := semigroupDeficitPartition_nonempty_of_large_two S hq hlarge
  obtain ⟨i, hi1, him, hdi_a1, _hpos⟩ := exists_deficit_eq_a1 S hne
  obtain ⟨r, hr, t, ht, hrt⟩ := Finset.one_lt_card.mp hlarge
  have hget : ∃ x ∈ largeDeficitSet S, x ≠ i := by
    by_cases hri : r = i
    · refine ⟨t, ht, ?_⟩
      intro hti
      exact hrt (hri.trans hti.symm)
    · exact ⟨r, hr, hri⟩
  obtain ⟨x, hx, hxi⟩ := hget
  obtain ⟨hx1, hxm, hxbig⟩ := mem_largeDeficitSet.mp hx
  have hle := deficit_le_a2_of_ne_a1 S hx1 hxm hi1 him hxi hdi_a1
  omega

/-- Basic order and range facts for `a₁`, `a₂` and the two gap parameters. -/
lemma case2_a1_a2_basic (S : NS) (hq : 26 ≤ S.q)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2) :
    a2 S < a1 S ∧ a1 S ≤ S.q - 1 ∧ a2 S ≤ S.q - 1 ∧
      1 ≤ S.q - a1 S ∧ S.q - a1 S ≤ S.q ∧
      1 ≤ S.q - a2 S ∧ S.q - a2 S ≤ S.q := by
  have hq2 : 2 ≤ S.q := by omega
  have ha1le : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have ha2le_a1 : a2 S ≤ a1 S := by
    unfold a2 a1
    exact secondPart_le_maxPart _
  have hlt : a2 S < a1 S := by
    by_contra hnot
    have hle : a1 S ≤ a2 S := by omega
    have heq : a2 S = a1 S := le_antisymm ha2le_a1 hle
    -- `q - 2(q-a1) - 2` cannot exceed `a1`
    by_cases hcase : 2 * (S.q - a1 S) + 2 ≤ S.q
    · have hsub : S.q - 2 * (S.q - a1 S) - 2 = 2 * a1 S - S.q - 2 := by omega
      omega
    · have hzero : S.q - 2 * (S.q - a1 S) - 2 = 0 := by omega
      omega
  have ha2le : a2 S ≤ S.q - 1 := le_trans ha2le_a1 ha1le
  refine ⟨hlt, ha1le, ha2le, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The gap parameters satisfy `2A+3 ≤ A₂`, `2A₂ ≤ q+1` and `A+A₂ ≤ q`. -/
lemma case2_A_bounds (S : NS) (hq : 26 ≤ S.q)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2)
    (ha2half : S.q - 1 ≤ 2 * a2 S) :
    2 * (S.q - a1 S) + 3 ≤ S.q - a2 S ∧
      2 * (S.q - a2 S) ≤ S.q + 1 ∧
      (S.q - a1 S) + (S.q - a2 S) ≤ S.q := by
  obtain ⟨hlt, ha1le, ha2le, hA1, hAq, hA21, hA2q⟩ :=
    case2_a1_a2_basic S hq hdom
  have h1 : 2 * (S.q - a1 S) + 3 ≤ S.q - a2 S := by omega
  have h2 : 2 * (S.q - a2 S) ≤ S.q + 1 := by omega
  have hsum : (S.q - a1 S) + (S.q - a2 S) ≤ S.q := by
    have hA : (S.q - a1 S) ≤ (S.q - a2 S) := by omega
    -- From `2A+3 ≤ A₂` and `2A₂ ≤ q+1`.
    by_contra hgt
    have h3 : S.q + 1 < 2 * ((S.q - a1 S) + (S.q - a2 S)) := by omega
    nlinarith
  exact ⟨h1, h2, hsum⟩

/-- Existence of the maximal-deficit residue `i`, its double is `0 mod m`, and
all other residues have deficit at most `a₂`. -/
lemma case2_exists_residue_i (S : NS) (hq : 26 ≤ S.q)
    (hlarge : 2 ≤ (largeDeficitSet S).card)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2) :
    ∃ i : ℕ, 1 ≤ i ∧ i < S.mult ∧ Paper9.deficit S i = a1 S ∧
      2 * i % S.mult = 0 ∧ S.mult = 2 * i ∧ i = S.mult / 2 ∧
      (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ i → Paper9.deficit S r ≤ a2 S) := by
  have hne := semigroupDeficitPartition_nonempty_of_large_two S hq hlarge
  obtain ⟨i, hi1, him, hdi, _hpos⟩ := exists_deficit_eq_a1 S hne
  obtain ⟨h2i, hm2, hihalf⟩ := cor_selfpair S hi1 him hdi hdom
  refine ⟨i, hi1, him, hdi, h2i, hm2, hihalf, ?_⟩
  intro r hr1 hrm hri
  exact deficit_le_a2_of_ne_a1 S hr1 hrm hi1 him hri hdi

/-- `a₁ + a₂` is at most the total deficit `Δ`. -/
lemma case2_a1_add_a2_le_sparseDelta (S : NS) (hq : 26 ≤ S.q)
    (hlarge : 2 ≤ (largeDeficitSet S).card)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2) :
    a1 S + a2 S ≤ sparseDelta S := by
  classical
  have hne := semigroupDeficitPartition_nonempty_of_large_two S hq hlarge
  obtain ⟨i, hi1, him, hdi, _hpos⟩ := exists_deficit_eq_a1 S hne
  obtain ⟨hlt, ha1le, ha2le, _, _, _, _⟩ := case2_a1_a2_basic S hq hdom
  have ha2pos : 0 < a2 S := by
    have hhalf := case2_a2_ge_half S hq hlarge
    omega
  have hma2 : a2 S ∈ Paper9.semigroupDeficitPartition S := by
    unfold a2
    exact secondPart_mem_of_pos ha2pos
  obtain ⟨j, hj1, hjm, _, hdj⟩ := mem_semigroupDeficitPartition_iff.mp hma2
  have hji : j ≠ i := by
    intro hEq
    rw [hEq, hdi] at hdj
    omega
  have hset : ({i, j} : Finset ℕ) ⊆ Paper9.nonzeroResidues S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Paper9.mem_nonzeroResidues.mpr ⟨hi1, him⟩
    · exact Paper9.mem_nonzeroResidues.mpr ⟨hj1, hjm⟩
  have hpair : (∑ r ∈ ({i, j} : Finset ℕ), Paper9.deficit S r) =
      a1 S + a2 S := by
    rw [Finset.sum_pair (Ne.symm hji), hdi, hdj]
  calc
    a1 S + a2 S = ∑ r ∈ ({i, j} : Finset ℕ), Paper9.deficit S r := hpair.symm
    _ ≤ ∑ r ∈ Paper9.nonzeroResidues S, Paper9.deficit S r :=
      Finset.sum_le_sum_of_subset_of_nonneg hset (fun x _ _ => Nat.zero_le _)
    _ = sparseDelta S := sum_nonzeroResidues_deficit S

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

open Case2

/-- Decomposable residues that do not admit a witnessing pair involving `i`. -/
noncomputable def sRestSet (S : NS) (i : ℕ) : Finset ℕ := by
  classical
  exact (Paper9.decomposableResidues S).filter (fun r => ¬ witnessVia S i r)

/-- The number `s_rest` of decomposable residues not involving `i`. -/
noncomputable def sRest (S : NS) (i : ℕ) : ℕ := (sRestSet S i).card

lemma mem_sRestSet {S : NS} {i r : ℕ} :
    r ∈ sRestSet S i ↔ r ∈ Paper9.decomposableResidues S ∧ ¬ witnessVia S i r := by
  classical
  unfold sRestSet
  exact Finset.mem_filter

/-- The source-residue set `R = {r ≠ i : d_r ≥ τ}` used in `thm:case2`. -/
noncomputable def restSourceSet (S : NS) (i tau : ℕ) : Finset ℕ :=
  (Paper9.nonzeroResidues S).filter
    (fun r => r ≠ i ∧ tau ≤ Paper9.deficit S r)

/-- Split `s = s_i + s_rest`. -/
lemma sparseDecomposableCard_eq_selfPairCount_add_sRest (S : NS) (i : ℕ) :
    sparseDecomposableCard S = selfPairCount S i + sRest S i := by
  classical
  let p : ℕ → Prop := fun r => witnessVia S i r
  have h := Finset.card_filter_add_card_filter_not
    (s := Paper9.decomposableResidues S) (p := p)
  have h1 : selfPairCount S i =
      ((Paper9.decomposableResidues S).filter p).card := by
    unfold selfPairCount
    rfl
  have h2 : sRest S i =
      ((Paper9.decomposableResidues S).filter (fun r => ¬ p r)).card := by
    unfold sRest sRestSet
    rfl
  change (Paper9.decomposableResidues S).card = selfPairCount S i + sRest S i
  rw [h1, h2]
  omega

/-- Every residue in `s_rest` has an ordered witnessing pair whose two sources
lie in `R`. -/
lemma sRest_witness_pair (S : NS) (hq : 26 ≤ S.q) {i tau : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (ha2_other : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ i →
      Paper9.deficit S r ≤ a2 S)
    (htau : tau = S.q - 1 - a2 S) (htau_le : tau ≤ a2 S)
    {r : ℕ}
    (hr : r ∈ sRestSet S i) :
    ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < S.mult ∧
      Paper9.aperyW S p.1 + Paper9.aperyW S p.2 = Paper9.aperyW S r ∧
      p.1 ∈ restSourceSet S i tau ∧ p.2 ∈ restSourceSet S i tau := by
  classical
  obtain ⟨hrDec, hrNot⟩ := mem_sRestSet.mp hr
  obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
  obtain ⟨p, hp1, hple, hpm, hsum⟩ :=
    Paper9.exists_ordered_apery_witness (r := r) hrDec
  have hp1m : p.1 < S.mult := lt_of_le_of_lt hple hpm
  have hp2_1 : 1 ≤ p.2 := by omega
  have hp1i : p.1 ≠ i := by
    intro hEq
    apply hrNot
    refine ⟨p.2, hp2_1, hpm, ?_⟩
    rw [hEq] at hsum
    exact hsum
  have hp2i : p.2 ≠ i := by
    intro hEq
    apply hrNot
    refine ⟨p.1, hp1, hp1m, ?_⟩
    rw [hEq] at hsum
    rw [Nat.add_comm]
    exact hsum
  have hle1 := ha2_other p.1 hp1 hp1m hp1i
  have hle2 := ha2_other p.2 hp2_1 hpm hp2i
  have hpairs := lem_pairsumbound S hp1 hp1m hp2_1 hpm hr1 hrm hsum
  have hd1 : tau ≤ Paper9.deficit S p.1 := by omega
  have hd2 : tau ≤ Paper9.deficit S p.2 := by omega
  have hmem1 : p.1 ∈ restSourceSet S i tau := by
    unfold restSourceSet
    rw [Finset.mem_filter]
    exact ⟨Paper9.mem_nonzeroResidues.mpr ⟨hp1, hp1m⟩, hp1i, hd1⟩
  have hmem2 : p.2 ∈ restSourceSet S i tau := by
    unfold restSourceSet
    rw [Finset.mem_filter]
    exact ⟨Paper9.mem_nonzeroResidues.mpr ⟨hp2_1, hpm⟩, hp2i, hd2⟩
  exact ⟨p, hp1, hple, hpm, hsum, hmem1, hmem2⟩

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

open Case2

/-- Ordered source pairs `(a,b)` with `a ≤ b` from a finite set `R`. -/
noncomputable def orderedPairs (R : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (R.product R).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)

lemma mem_orderedPairs {R : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ orderedPairs R ↔ p.1 ∈ R ∧ p.2 ∈ R ∧ p.1 ≤ p.2 := by
  classical
  unfold orderedPairs
  simp [Finset.mem_product, and_assoc]

/-- The number `s_rest` is at most the number of ordered pairs from `R`. -/
lemma sRest_le_orderedPairs_card (S : NS) (hq : 26 ≤ S.q) {i tau : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (ha2_other : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ i →
      Paper9.deficit S r ≤ a2 S)
    (htau : tau = S.q - 1 - a2 S) (htau_le : tau ≤ a2 S) :
    sRest S i ≤ (orderedPairs (restSourceSet S i tau)).card := by
  classical
  let W := sRestSet S i
  let R := restSourceSet S i tau
  have hWcard : sRest S i = W.card := rfl
  -- Choose an ordered witness pair in `R` for every element of `W`.
  let pairFn : ℕ → ℕ × ℕ := fun r =>
    if h : r ∈ W then
      Classical.choose (sRest_witness_pair S hq hi1 him hdi ha2_other htau htau_le h)
    else (0, 0)
  have hpair_spec : ∀ r ∈ W,
      1 ≤ (pairFn r).1 ∧ (pairFn r).1 ≤ (pairFn r).2 ∧
        (pairFn r).2 < S.mult ∧
        Paper9.aperyW S (pairFn r).1 + Paper9.aperyW S (pairFn r).2 =
          Paper9.aperyW S r ∧
        (pairFn r).1 ∈ R ∧ (pairFn r).2 ∈ R := by
    intro r hr
    have hch : pairFn r =
        Classical.choose (sRest_witness_pair S hq hi1 him hdi ha2_other htau htau_le hr) := by
      simp [pairFn, hr]
    rw [hch]
    exact Classical.choose_spec
      (sRest_witness_pair S hq hi1 him hdi ha2_other htau htau_le hr)
  -- The chosen pairs give an injection from `W` into `orderedPairs R`.
  have hinj : Set.InjOn pairFn W := by
    intro r1 hr1 r2 hr2 heq
    obtain ⟨hr1Dec, _⟩ := mem_sRestSet.mp hr1
    obtain ⟨hr2Dec, _⟩ := mem_sRestSet.mp hr2
    obtain ⟨hr11, hr1m, _⟩ := Paper9.mem_decomposableResidues.mp hr1Dec
    obtain ⟨hr21, hr2m, _⟩ := Paper9.mem_decomposableResidues.mp hr2Dec
    have hs1 := hpair_spec r1 hr1
    have hs2 := hpair_spec r2 hr2
    have hwr : Paper9.aperyW S r1 = Paper9.aperyW S r2 := by
      have h1 := hs1.2.2.2.1
      have h2 := hs2.2.2.2.1
      rw [heq] at h1
      omega
    calc
      r1 = Paper9.aperyW S r1 % S.mult := (Paper9.aperyW_mod hr1m).symm
      _ = Paper9.aperyW S r2 % S.mult := by rw [hwr]
      _ = r2 := Paper9.aperyW_mod hr2m
  have himage_card : (W.image pairFn).card = W.card :=
    Finset.card_image_of_injOn hinj
  have hsub : W.image pairFn ⊆ orderedPairs R := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
    have hs := hpair_spec r hr
    rw [mem_orderedPairs]
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2, hs.2.1⟩
  calc
    sRest S i = W.card := hWcard
    _ = (W.image pairFn).card := himage_card.symm
    _ ≤ (orderedPairs R).card := Finset.card_le_card hsub

/-- Sum of deficits over the nonzero residues after erasing two distinct
residues. -/
lemma sum_erase_two_nonzero (S : NS) {i r2 : ℕ}
    (hiMem : i ∈ Paper9.nonzeroResidues S) (hr2Mem : r2 ∈ Paper9.nonzeroResidues S)
    (hne : r2 ≠ i) :
    (∑ r ∈ ((Paper9.nonzeroResidues S).erase i).erase r2, Paper9.deficit S r) =
      sparseDelta S - Paper9.deficit S i - Paper9.deficit S r2 := by
  have hr2Erase : r2 ∈ (Paper9.nonzeroResidues S).erase i :=
    Finset.mem_erase.mpr ⟨hne, hr2Mem⟩
  have h1 := Finset.add_sum_erase ((Paper9.nonzeroResidues S).erase i)
    (fun r => Paper9.deficit S r) hr2Erase
  have h2 := Finset.add_sum_erase (Paper9.nonzeroResidues S)
    (fun r => Paper9.deficit S r) hiMem
  have hΔ := sum_nonzeroResidues_deficit S
  omega

/-- Sum bound on `R \ {r₂}`: `τ · |R\{r₂}| ≤ Δ - a₁ - a₂`. -/
lemma restSource_erase_sum_le (S : NS) (hq : 26 ≤ S.q)
    {i r2 tau : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (hr2_1 : 1 ≤ r2) (hr2_m : r2 < S.mult) (hr2_ne_i : r2 ≠ i)
    (hr2R : r2 ∈ restSourceSet S i tau)
    (hr2_def : Paper9.deficit S r2 = a2 S)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2)
    (hΔ : sparseDelta S ≤ 2 * S.q - 1)
    (htau : tau = S.q - 1 - a2 S) (htau_le : tau ≤ a2 S) :
    tau * ((restSourceSet S i tau).erase r2).card ≤
      sparseDelta S - a1 S - a2 S := by
  classical
  let R := restSourceSet S i tau
  have hsum_const : tau * (R.erase r2).card = ∑ r ∈ R.erase r2, tau := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [Nat.mul_comm]
  have hsum_le : (∑ r ∈ R.erase r2, tau) ≤
      ∑ r ∈ R.erase r2, Paper9.deficit S r := by
    apply Finset.sum_le_sum
    intro r hr
    have hrR : r ∈ restSourceSet S i tau := Finset.mem_of_mem_erase hr
    obtain ⟨_hrNR, hri, htaule⟩ := Finset.mem_filter.mp hrR
    exact htaule
  have hsub : R.erase r2 ⊆ ((Paper9.nonzeroResidues S).erase i).erase r2 := by
    intro r hr
    have hrR : r ∈ R := Finset.mem_of_mem_erase hr
    have hrne : r ≠ r2 := by
      intro hEq; rw [hEq] at hr; simp at hr
    obtain ⟨hrNR, hri, _⟩ := Finset.mem_filter.mp hrR
    exact Finset.mem_erase.mpr ⟨hrne, Finset.mem_erase.mpr ⟨hri, hrNR⟩⟩
  have hle_diff : (∑ r ∈ R.erase r2, Paper9.deficit S r) ≤
      ∑ r ∈ ((Paper9.nonzeroResidues S).erase i).erase r2,
        Paper9.deficit S r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
  have hiMem : i ∈ Paper9.nonzeroResidues S :=
    Paper9.mem_nonzeroResidues.mpr ⟨hi1, him⟩
  have hr2Mem : r2 ∈ Paper9.nonzeroResidues S :=
    Paper9.mem_nonzeroResidues.mpr ⟨hr2_1, hr2_m⟩
  have hdouble := sum_erase_two_nonzero S hiMem hr2Mem hr2_ne_i
  have hdi' : Paper9.deficit S i = a1 S := hdi
  calc
    tau * (R.erase r2).card = ∑ r ∈ R.erase r2, tau := hsum_const
    _ ≤ ∑ r ∈ R.erase r2, Paper9.deficit S r := hsum_le
    _ ≤ ∑ r ∈ ((Paper9.nonzeroResidues S).erase i).erase r2,
          Paper9.deficit S r := hle_diff
    _ = sparseDelta S - Paper9.deficit S i - Paper9.deficit S r2 := hdouble
    _ = sparseDelta S - a1 S - a2 S := by rw [hdi', hr2_def]

/-- If `Δ - a₁ - a₂ < τ`, then `|R| ≤ 1`. -/
lemma restSource_card_le_one (S : NS) (hq : 26 ≤ S.q)
    {i r2 tau : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (hr2_1 : 1 ≤ r2) (hr2_m : r2 < S.mult) (hr2_ne_i : r2 ≠ i)
    (hr2R : r2 ∈ restSourceSet S i tau)
    (hr2_def : Paper9.deficit S r2 = a2 S)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2)
    (hΔ : sparseDelta S ≤ 2 * S.q - 1)
    (htau : tau = S.q - 1 - a2 S) (htau_le : tau ≤ a2 S)
    (hlt : sparseDelta S - a1 S - a2 S < tau) :
    (restSourceSet S i tau).card ≤ 1 := by
  classical
  let R := restSourceSet S i tau
  have hsum := restSource_erase_sum_le S hq hi1 him hdi hr2_1 hr2_m hr2_ne_i
    hr2R hr2_def hdom hΔ htau htau_le
  change tau * (R.erase r2).card ≤ sparseDelta S - a1 S - a2 S at hsum
  have hcard := Finset.card_erase_add_one (s := R) (a := r2) hr2R
  have htau_pos : 0 < tau := by
    obtain ⟨_, ha1le, ha2le, _, _, _, _⟩ := case2_a1_a2_basic S hq hdom
    omega
  change R.card ≤ 1
  by_contra hgt
  have hge : 2 ≤ R.card := by omega
  have herase : 1 ≤ (R.erase r2).card := by omega
  have hmul : tau ≤ tau * (R.erase r2).card := by
    calc
      tau = tau * 1 := (Nat.mul_one tau).symm
      _ ≤ tau * (R.erase r2).card := Nat.mul_le_mul_left tau herase
  omega

/-- If `τ ≤ Δ - a₁ - a₂`, then `|R| ≤ 2`. -/
lemma restSource_card_le_two (S : NS) (hq : 26 ≤ S.q)
    (hlarge : 2 ≤ (largeDeficitSet S).card)
    {i r2 tau : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (hr2_1 : 1 ≤ r2) (hr2_m : r2 < S.mult) (hr2_ne_i : r2 ≠ i)
    (hr2R : r2 ∈ restSourceSet S i tau)
    (hr2_def : Paper9.deficit S r2 = a2 S)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2)
    (hΔ : sparseDelta S ≤ 2 * S.q - 1)
    (htau : tau = S.q - 1 - a2 S) (htau_le : tau ≤ a2 S)
    (hge_tau : tau ≤ sparseDelta S - a1 S - a2 S) :
    (restSourceSet S i tau).card ≤ 2 := by
  classical
  let R := restSourceSet S i tau
  have hsum := restSource_erase_sum_le S hq hi1 him hdi hr2_1 hr2_m hr2_ne_i
    hr2R hr2_def hdom hΔ htau htau_le
  change tau * (R.erase r2).card ≤ sparseDelta S - a1 S - a2 S at hsum
  have hcard := Finset.card_erase_add_one (s := R) (a := r2) hr2R
  have hsumΔ := case2_a1_add_a2_le_sparseDelta S hq hlarge hdom
  have htau_pos : 0 < tau := by
    obtain ⟨_, ha1le, ha2le, _, _, _, _⟩ := case2_a1_a2_basic S hq hdom
    omega
  have hRs_le : sparseDelta S - a1 S - a2 S ≤ (S.q - a1 S) + tau := by
    rw [htau]
    omega
  have hA_lt_tau : S.q - a1 S < tau := by
    have hb := case2_A_bounds S hq hdom (case2_a2_ge_half S hq hlarge)
    omega
  change R.card ≤ 2
  by_contra hgt
  have hge : 3 ≤ R.card := by omega
  have herase : 2 ≤ (R.erase r2).card := by omega
  have hmul : 2 * tau ≤ tau * (R.erase r2).card := by
    calc
      2 * tau = tau * 2 := by ring
      _ ≤ tau * (R.erase r2).card := Nat.mul_le_mul_left tau herase
  omega

/-- `orderedPairs R` has at most one element when `|R| ≤ 1`. -/
lemma orderedPairs_card_le_one {R : Finset ℕ} (h : R.card ≤ 1) :
    (orderedPairs R).card ≤ 1 := by
  classical
  by_cases hcard0 : R.card = 0
  · have hR : R = ∅ := Finset.card_eq_zero.mp hcard0
    have : orderedPairs R = ∅ := by
      unfold orderedPairs
      simp [hR]
    rw [this]; simp
  · have hcard1 : R.card = 1 := by omega
    obtain ⟨x, hR⟩ := Finset.card_eq_one.mp hcard1
    have hsub : orderedPairs R ⊆ {((x, x) : ℕ × ℕ)} := by
      intro p hp
      rw [mem_orderedPairs] at hp
      have hp1 : p.1 = x := by
        have := hp.1
        rw [hR] at this
        simpa using this
      have hp2 : p.2 = x := by
        have := hp.2.1
        rw [hR] at this
        simpa using this
      rw [Finset.mem_singleton]
      exact Prod.ext hp1 hp2
    calc
      (orderedPairs R).card ≤ ({((x, x) : ℕ × ℕ)} : Finset (ℕ × ℕ)).card :=
        Finset.card_le_card hsub
      _ = 1 := by simp

/-- `orderedPairs R` has at most three elements when `|R| ≤ 2`. -/
lemma orderedPairs_card_le_three {R : Finset ℕ} (h : R.card ≤ 2) :
    (orderedPairs R).card ≤ 3 := by
  classical
  by_cases hle1 : R.card ≤ 1
  · exact le_trans (orderedPairs_card_le_one hle1) (by norm_num)
  · have hcard2 : R.card = 2 := by omega
    obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp hcard2
    have hsub : orderedPairs R ⊆
        ({((x, x) : ℕ × ℕ), ((x, y) : ℕ × ℕ), ((y, y) : ℕ × ℕ)} :
          Finset (ℕ × ℕ)) ∨
        orderedPairs R ⊆
        ({((y, y) : ℕ × ℕ), ((y, x) : ℕ × ℕ), ((x, x) : ℕ × ℕ)} :
          Finset (ℕ × ℕ)) := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · left
        intro p hp
        rw [mem_orderedPairs] at hp
        obtain ⟨hp1, hp2, hple⟩ := hp
        rw [hR] at hp1 hp2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 ⊢
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Or.inl (Prod.ext h1 h2))
        · omega
        · exact Or.inr (Or.inr (Prod.ext h1 h2))
      · right
        intro p hp
        rw [mem_orderedPairs] at hp
        obtain ⟨hp1, hp2, hple⟩ := hp
        rw [hR] at hp1 hp2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 ⊢
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exact Or.inr (Or.inr (Prod.ext h1 h2))
        · omega
        · exact Or.inr (Or.inl (Prod.ext h1 h2))
        · exact Or.inl (Prod.ext h1 h2)
    have hcard3 : ∀ a b c : ℕ × ℕ,
        ({a, b, c} : Finset (ℕ × ℕ)).card ≤ 3 := by
      intro a b c
      calc
        ({a, b, c} : Finset (ℕ × ℕ)).card ≤
            (insert b (insert c ∅) : Finset (ℕ × ℕ)).card + 1 :=
          Finset.card_insert_le a _
        _ ≤ ((insert c ∅ : Finset (ℕ × ℕ)).card + 1) + 1 := by
          have := Finset.card_insert_le b (insert c (∅ : Finset (ℕ × ℕ)))
          omega
        _ ≤ 3 := by
          have := Finset.card_insert_le c (∅ : Finset (ℕ × ℕ))
          simp at this ⊢
    rcases hsub with hsub | hsub
    · calc
        (orderedPairs R).card ≤
            ({((x, x) : ℕ × ℕ), ((x, y) : ℕ × ℕ), ((y, y) : ℕ × ℕ)} :
              Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
        _ ≤ 3 := hcard3 _ _ _
    · calc
        (orderedPairs R).card ≤
            ({((y, y) : ℕ × ℕ), ((y, x) : ℕ × ℕ), ((x, x) : ℕ × ℕ)} :
              Finset (ℕ × ℕ)).card := Finset.card_le_card hsub
        _ ≤ 3 := hcard3 _ _ _

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

open Case2

/-- Bridge from the rational function `y` of `Case2` to the natural-number
division `m Δ / (q + Δ)`. -/
lemma case2_floor_eq (q m A sigma Delta : ℕ)
    (hAq : A ≤ q) (hDelta : Delta + A = q + sigma) :
    ⌊Case2.y (q : ℚ) (m : ℚ) (A : ℚ) (sigma : ℚ)⌋₊ =
      m * Delta / (q + Delta) := by
  have hDeltaQ : (Delta : ℚ) + (A : ℚ) = (q : ℚ) + (sigma : ℚ) := by
    exact_mod_cast hDelta
  have hnum : (q : ℚ) - (A : ℚ) + (sigma : ℚ) = (Delta : ℚ) := by linarith
  have hden : 2 * (q : ℚ) - (A : ℚ) + (sigma : ℚ) =
      (q : ℚ) + (Delta : ℚ) := by linarith
  unfold Case2.y
  rw [hnum, hden]
  have hcast : (m : ℚ) * (Delta : ℚ) / ((q : ℚ) + (Delta : ℚ)) =
      ((m * Delta : ℕ) : ℚ) / ((q + Delta : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hcast]
  exact Nat.floor_div_eq_div (m * Delta) (q + Delta)

/-- The rational `h = m/2-1` equals the cast of the natural `m/2-1` for even
`m` (the `Case2` copy of the same scalar identity). -/
lemma case2_h_eq_natCast_of_even {m : ℕ} (hm : 2 ≤ m) (heven : 2 ∣ m) :
    Case2.h (m : ℚ) = ((m / 2 - 1 : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : 2 * k / 2 = k := by omega
  have hk : 1 ≤ k := by omega
  rw [Case2.h, hdiv, Nat.cast_sub hk]
  push_cast
  ring

/-- **Theorem `thm:case2`.**  For `q ≥ 26`, `m ≥ 20`, `Δ ≤ 2q-1`, at least
two large deficits and the dominance inequality `a₂ < q - 2A - 2`, one has
`s ≤ ⌊mΔ/(q+Δ)⌋`. -/
theorem thm_case2 (S : NS) (hq : 26 ≤ S.q) (hm : 20 ≤ S.mult)
    (hDelta : sparseDelta S ≤ 2 * S.q - 1)
    (hLarge : 2 ≤ (largeDeficitSet S).card)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2) :
    sparseDecomposableCard S ≤
      S.mult * sparseDelta S / (S.q + sparseDelta S) := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  obtain ⟨hlt_a2a1, ha1le, ha2le, hA1, hAq, hA21, hA2q⟩ :=
    case2_a1_a2_basic S hq hdom
  have ha2half := case2_a2_ge_half S hq hLarge
  obtain ⟨h2A3, h2A2, hAA2⟩ := case2_A_bounds S hq hdom ha2half
  have hsumDelta := case2_a1_add_a2_le_sparseDelta S hq hLarge hdom
  obtain ⟨i, hi1, him, hdi, h2i, hm2, hihalf, ha2_other⟩ :=
    case2_exists_residue_i S hq hLarge hdom
  let A : ℕ := S.q - a1 S
  let A2 : ℕ := S.q - a2 S
  let tau : ℕ := S.q - 1 - a2 S
  let sig : ℕ := sparseDelta S - a1 S
  let Rs : ℕ := sparseDelta S - a1 S - a2 S
  have htau_def : tau = S.q - 1 - a2 S := rfl
  have htau_le : tau ≤ a2 S := by
    unfold tau
    omega
  have htau_pos : 0 < tau := by
    have hA2_eq : A2 = tau + 1 := by unfold A2 tau; omega
    omega
  have ha2pos : 0 < a2 S := by omega
  have hma2 : a2 S ∈ Paper9.semigroupDeficitPartition S := by
    unfold a2
    exact secondPart_mem_of_pos ha2pos
  obtain ⟨r2, hr2_1, hr2_m, _, hdr2⟩ :=
    mem_semigroupDeficitPartition_iff.mp hma2
  have hr2_ne_i : r2 ≠ i := by
    intro hEq
    rw [hEq, hdi] at hdr2
    omega
  have hr2R : r2 ∈ restSourceSet S i tau := by
    unfold restSourceSet
    rw [Finset.mem_filter]
    refine ⟨Paper9.mem_nonzeroResidues.mpr ⟨hr2_1, hr2_m⟩, hr2_ne_i, ?_⟩
    rw [hdr2]
    exact htau_le
  have hs_split := sparseDecomposableCard_eq_selfPairCount_add_sRest S i
  have hrest_le_pairs := sRest_le_orderedPairs_card S hq hi1 him hdi ha2_other
    htau_def htau_le
  have hsig_le_Delta : sig ≤ sparseDelta S := by unfold sig; omega
  have hDelta_eq : sparseDelta S + A = S.q + sig := by
    unfold A sig
    omega
  have hsigma_max : sig ≤ S.q + A - 1 := by
    have := hDelta; unfold A sig; omega
  have hsigma_ge_A2 : S.q - A2 ≤ sig := by
    unfold A2 sig
    omega
  have hcycle : selfPairCount S i ≤ S.mult / 2 - 1 := lem_cycle S hi1 hm2
  have heven : 2 ∣ S.mult := ⟨i, hm2⟩
  have hsi_h : (selfPairCount S i : ℚ) ≤ h (S.mult : ℚ) := by
    rw [case2_h_eq_natCast_of_even (by omega : 2 ≤ S.mult) heven]
    exact_mod_cast hcycle
  have hQ_diff : (S.q : ℚ) - (A : ℚ) + (sig : ℚ) = (sparseDelta S : ℚ) := by
    have h := hDelta_eq
    have hQ : (sparseDelta S : ℚ) + (A : ℚ) = (S.q : ℚ) + (sig : ℚ) := by
      exact_mod_cast h
    linarith
  have hfloor_bridge : ⌊Case2.y (S.q : ℚ) (S.mult : ℚ) (A : ℚ) (sig : ℚ)⌋₊ =
      S.mult * sparseDelta S / (S.q + sparseDelta S) :=
    case2_floor_eq S.q S.mult A sig (sparseDelta S) hAq hDelta_eq
  -- Helper to finish from a rational bound.
  have finish : (sparseDecomposableCard S : ℚ) ≤
      Case2.y (S.q : ℚ) (S.mult : ℚ) (A : ℚ) (sig : ℚ) →
      sparseDecomposableCard S ≤
        S.mult * sparseDelta S / (S.q + sparseDelta S) := by
    intro hle
    have hle' := Nat.le_floor hle
    rwa [hfloor_bridge] at hle'
  have hsig_ge_A2Q : (S.q : ℚ) - (A2 : ℚ) ≤ (sig : ℚ) := by
    exact_mod_cast hsigma_ge_A2
  have hsigma_maxQ : (sig : ℚ) ≤ (S.q : ℚ) + (A : ℚ) - 1 := by
    have hQ : (sig : ℚ) ≤ ((S.q + A - 1 : ℕ) : ℚ) := by exact_mod_cast hsigma_max
    have hcast : ((S.q + A - 1 : ℕ) : ℚ) = (S.q : ℚ) + (A : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.q + A)]
      push_cast
      ring
    rwa [hcast] at hQ
  have hqQ : (26 : ℚ) ≤ (S.q : ℚ) := by exact_mod_cast hq
  have hmQ : (20 : ℚ) ≤ (S.mult : ℚ) := by exact_mod_cast hm
  by_cases hA2 : 2 ≤ A
  · -- Case `A ≥ 2`
    have hdi_qA : Paper9.deficit S i = S.q - A := by
      unfold A
      omega
    have hdropzero_nat : selfPairCount S i ≤ sig / (A - 1) := by
      have h := lem_dropzero S hi1 him hA2 hdi_qA h2i
      have hdi' : Paper9.deficit S i = a1 S := hdi
      simpa [sig, hdi'] using h
    have hsi_x : (selfPairCount S i : ℚ) ≤ Case2.x (A : ℚ) (sig : ℚ) := by
      unfold Case2.x
      exact Paper13Case1.rat_le_div_of_nat_le_div_sub_one (by omega : 1 ≤ A)
        hdropzero_nat
    have hA2Q : (2 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA2
    have hdomQ : 2 * (A : ℚ) + 3 ≤ (A2 : ℚ) := by exact_mod_cast h2A3
    have hA2Q2 : 2 * (A2 : ℚ) ≤ (S.q : ℚ) + 1 := by exact_mod_cast h2A2
    by_cases hRs_lt : Rs < tau
    · -- Subcase 1a: `R_s < τ`
      have hRle : (restSourceSet S i tau).card ≤ 1 :=
        restSource_card_le_one S hq hi1 him hdi hr2_1 hr2_m hr2_ne_i hr2R
          hdr2 hdom hDelta htau_def htau_le hRs_lt
      have hrest1 : sRest S i ≤ 1 :=
        le_trans hrest_le_pairs (orderedPairs_card_le_one hRle)
      have hs_min : (sparseDecomposableCard S : ℚ) ≤
          min (h (S.mult : ℚ)) (Case2.x (A : ℚ) (sig : ℚ)) + 1 := by
        have hmin : (selfPairCount S i : ℚ) ≤
            min (h (S.mult : ℚ)) (Case2.x (A : ℚ) (sig : ℚ)) :=
          le_min hsi_h hsi_x
        have hrest_cast : (sRest S i : ℚ) ≤ 1 := by exact_mod_cast hrest1
        have hsplitQ : (sparseDecomposableCard S : ℚ) =
            (selfPairCount S i : ℚ) + (sRest S i : ℚ) := by
          exact_mod_cast hs_split
        linarith
      have hy := Case2.subcase1a_target (q := (S.q : ℚ)) (m := (S.mult : ℚ))
        (A := (A : ℚ)) (A₂ := (A2 : ℚ)) (σ := (sig : ℚ))
        (s := (sparseDecomposableCard S : ℚ))
        hqQ hmQ hA2Q hdomQ hA2Q2 hsig_ge_A2Q hsigma_maxQ hs_min
      exact finish hy
    · -- Subcase 1b: `R_s ≥ τ`
      have hRs_ge : tau ≤ Rs := by omega
      have hRle : (restSourceSet S i tau).card ≤ 2 :=
        restSource_card_le_two S hq hLarge hi1 him hdi hr2_1 hr2_m hr2_ne_i
          hr2R hdr2 hdom hDelta htau_def htau_le hRs_ge
      have hrest3 : sRest S i ≤ 3 :=
        le_trans hrest_le_pairs (orderedPairs_card_le_three hRle)
      have hs_min3 : (sparseDecomposableCard S : ℚ) ≤
          min (h (S.mult : ℚ)) (Case2.x (A : ℚ) (sig : ℚ)) + 3 := by
        have hmin : (selfPairCount S i : ℚ) ≤
            min (h (S.mult : ℚ)) (Case2.x (A : ℚ) (sig : ℚ)) :=
          le_min hsi_h hsi_x
        have hrest_cast : (sRest S i : ℚ) ≤ 3 := by exact_mod_cast hrest3
        have hsplitQ : (sparseDecomposableCard S : ℚ) =
            (selfPairCount S i : ℚ) + (sRest S i : ℚ) := by
          exact_mod_cast hs_split
        linarith
      have hsig_q1 : S.q - 1 ≤ sig := by
        -- `σ = R_s + a₂ ≥ τ + a₂ = q - 1`.
        have hA2_eq : A2 = tau + 1 := by unfold A2 tau; omega
        have hsig_Rs : sig = Rs + a2 S := by
          unfold sig Rs
          omega
        omega
      have hdelta_nat : 2 * S.q - A - 1 ≤ S.q - A + sig := by
        unfold A
        omega
      have hdeltaQ : 2 * (S.q : ℚ) - (A : ℚ) - 1 ≤
          (S.q : ℚ) - (A : ℚ) + (sig : ℚ) := by
        have hnatQ : ((2 * S.q - A - 1 : ℕ) : ℚ) ≤
            ((S.q - A + sig : ℕ) : ℚ) := by exact_mod_cast hdelta_nat
        have hLcast : ((2 * S.q - A - 1 : ℕ) : ℚ) =
            2 * (S.q : ℚ) - (A : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * S.q - A),
            Nat.cast_sub (by omega : A ≤ 2 * S.q)]
          push_cast
          ring
        have hRcast : ((S.q - A + sig : ℕ) : ℚ) =
            (S.q : ℚ) - (A : ℚ) + (sig : ℚ) := by
          rw [Nat.cast_add, Nat.cast_sub hAq]
        rwa [hLcast, hRcast] at hnatQ
      have hdenQ : 0 < 2 * (S.q : ℚ) - (A : ℚ) + (sig : ℚ) := by
        have : (0 : ℚ) ≤ (sig : ℚ) := by positivity
        have hAqQ : (A : ℚ) ≤ (S.q : ℚ) := by exact_mod_cast hAq
        linarith
      by_cases hσstar : Case2.sigmaStar (A : ℚ) (S.mult : ℚ) ≤ (sig : ℚ)
      · have hstar_le : Case2.sigmaStar (A : ℚ) (S.mult : ℚ) ≤
            (S.q : ℚ) + (A : ℚ) - 1 := le_trans hσstar hsigma_maxQ
        have hy := Case2.half_add_two_le_y_of_sigmaStar_branch (q := (S.q : ℚ))
          (m := (S.mult : ℚ)) (A := (A : ℚ)) (σ := (sig : ℚ))
          hqQ hmQ hstar_le hdeltaQ hdenQ
        have hs_le : (sparseDecomposableCard S : ℚ) ≤
            (S.mult : ℚ) / 2 + 2 := by
          have hmin := min_le_left (h (S.mult : ℚ)) (Case2.x (A : ℚ) (sig : ℚ))
          unfold Case2.h at hmin hs_min3
          linarith
        exact finish (le_trans hs_le hy)
      · -- `σ < σ_*`: use the natural ceiling parameter.
        have hσlt : (sig : ℚ) < Case2.sigmaStar (A : ℚ) (S.mult : ℚ) := lt_of_not_ge hσstar
        have hcast_q : ((S.q - 1 : ℕ) : ℚ) = (S.q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
          norm_num
        have hsig_q1Q : (S.q : ℚ) - 1 ≤ (sig : ℚ) := by
          have hQ : ((S.q - 1 : ℕ) : ℚ) ≤ (sig : ℚ) := by exact_mod_cast hsig_q1
          rwa [hcast_q] at hQ
        let H : ℕ := S.mult / 2 - 1
        have hHrel : h (S.mult : ℚ) = (H : ℚ) := by
          dsimp [H]
          exact case2_h_eq_natCast_of_even (by omega : 2 ≤ S.mult) heven
        have hstarNat : S.q - 1 < (A - 1) * H := by
          have h1 : ((S.q - 1 : ℕ) : ℚ) ≤ (sig : ℚ) := by
            rw [hcast_q]; exact hsig_q1Q
          have h2 : (sig : ℚ) < ((A - 1) * H : ℕ) := by
            have hsigma : Case2.sigmaStar (A : ℚ) (S.mult : ℚ) =
                (((A - 1) * H : ℕ) : ℚ) := by
              unfold Case2.sigmaStar
              rw [hHrel]
              have hA1' : ((A - 1 : ℕ) : ℚ) = (A : ℚ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ A)]
                norm_num
              rw [← hA1']
              push_cast
              ring
            rw [hsigma] at hσlt
            exact hσlt
          have hltQ : ((S.q - 1 : ℕ) : ℚ) < (((A - 1) * H : ℕ) : ℚ) :=
            lt_of_le_of_lt h1 h2
          exact_mod_cast hltQ
        have hcases : (S.mult : ℚ) = 20 ∨ (S.mult : ℚ) = 22 ∨
            24 ≤ (S.mult : ℚ) := by
          by_cases hlt24 : S.mult < 24
          · have hc := Case2.even_twenty_or_twenty_two (m := S.mult) hm heven hlt24
            rcases hc with h20 | h22
            · left; exact_mod_cast h20
            · right; left; exact_mod_cast h22
          · right; right; exact_mod_cast (by omega : 24 ≤ S.mult)
        have hAupperQ : 2 * (A : ℚ) ≤ (S.q : ℚ) + 1 := by
          have hAupper_nat : 2 * A ≤ S.q + 1 := by omega
          exact_mod_cast hAupper_nat
        have hy := Case2.subcase1b_target_with_natural_ceiling
          (q := S.q) (A := A) (H := H) (m := (S.mult : ℚ))
          (σ := (sig : ℚ)) (s := (sparseDecomposableCard S : ℚ))
          hqQ hmQ hA2Q hAupperQ hHrel hcases hstarNat hsig_q1Q
          hsigma_maxQ hdeltaQ hs_min3
        exact finish hy
  · -- Case `A = 1`
    have hAeq1 : A = 1 := by omega
    have ha1_top : a1 S = S.q - 1 := by
      unfold A at hAeq1
      omega
    have hsig_ge_A2_nat : a2 S ≤ sig := by
      unfold sig
      omega
    by_cases hRs_lt : Rs < tau
    · -- `R_s < τ`: `s ≤ h + 1`
      have hRle : (restSourceSet S i tau).card ≤ 1 :=
        restSource_card_le_one S hq hi1 him hdi hr2_1 hr2_m hr2_ne_i hr2R
          hdr2 hdom hDelta htau_def htau_le hRs_lt
      have hrest1 : sRest S i ≤ 1 :=
        le_trans hrest_le_pairs (orderedPairs_card_le_one hRle)
      have hs_small : (sparseDecomposableCard S : ℚ) ≤ h (S.mult : ℚ) + 1 := by
        have hrest_cast : (sRest S i : ℚ) ≤ 1 := by exact_mod_cast hrest1
        have hsplitQ : (sparseDecomposableCard S : ℚ) =
            (selfPairCount S i : ℚ) + (sRest S i : ℚ) := by
          exact_mod_cast hs_split
        linarith
      have hdelta_small : (S.q : ℚ) ≤ (S.q : ℚ) - 1 + (sig : ℚ) := by
        have hsig1 : 1 ≤ sig := le_trans ha2pos hsig_ge_A2_nat
        have hsig1Q : (1 : ℚ) ≤ (sig : ℚ) := by exact_mod_cast hsig1
        linarith
      have hy := Case2.A_one_small_rest_target (q := (S.q : ℚ))
        (m := (S.mult : ℚ)) (σ := (sig : ℚ))
        (s := (sparseDecomposableCard S : ℚ)) hqQ hmQ hdelta_small hs_small
      have hy' : (sparseDecomposableCard S : ℚ) ≤
          Case2.y (S.q : ℚ) (S.mult : ℚ) (A : ℚ) (sig : ℚ) := by
        simpa [hAeq1] using hy
      exact finish hy'
    · -- `R_s ≥ τ`: `s ≤ h + 3`
      have hRs_ge : tau ≤ Rs := by omega
      have hRle : (restSourceSet S i tau).card ≤ 2 :=
        restSource_card_le_two S hq hLarge hi1 him hdi hr2_1 hr2_m hr2_ne_i
          hr2R hdr2 hdom hDelta htau_def htau_le hRs_ge
      have hrest3 : sRest S i ≤ 3 :=
        le_trans hrest_le_pairs (orderedPairs_card_le_three hRle)
      have hs_large : (sparseDecomposableCard S : ℚ) ≤ h (S.mult : ℚ) + 3 := by
        have hrest_cast : (sRest S i : ℚ) ≤ 3 := by exact_mod_cast hrest3
        have hsplitQ : (sparseDecomposableCard S : ℚ) =
            (selfPairCount S i : ℚ) + (sRest S i : ℚ) := by
          exact_mod_cast hs_split
        linarith
      have hsig_q1 : S.q - 1 ≤ sig := by
        have hsig_Rs : sig = Rs + a2 S := by unfold sig Rs; omega
        have hA2_eq : A2 = tau + 1 := by unfold A2 tau; omega
        omega
      have hsig_q1Q : (S.q : ℚ) - 1 ≤ (sig : ℚ) := by
        have hcast_q : ((S.q - 1 : ℕ) : ℚ) = (S.q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
          norm_num
        have hQ : ((S.q - 1 : ℕ) : ℚ) ≤ (sig : ℚ) := by exact_mod_cast hsig_q1
        rwa [hcast_q] at hQ
      have hdelta_large : 2 * (S.q : ℚ) - 2 ≤ (S.q : ℚ) - 1 + (sig : ℚ) := by
        linarith
      have hy := Case2.A_one_large_rest_target (q := (S.q : ℚ))
        (m := (S.mult : ℚ)) (σ := (sig : ℚ))
        (s := (sparseDecomposableCard S : ℚ)) hqQ hmQ hdelta_large hs_large
      have hy' : (sparseDecomposableCard S : ℚ) ≤
          Case2.y (S.q : ℚ) (S.mult : ℚ) (A : ℚ) (sig : ℚ) := by
        simpa [hAeq1] using hy
      exact finish hy'

end

end Paper13
end NumericalSemigroup
