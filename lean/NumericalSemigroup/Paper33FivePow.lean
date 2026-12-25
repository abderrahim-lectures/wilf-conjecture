import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import NumericalSemigroup.Paper33WildFamily

/-!
# Paper 33 v4, Wave 3: the five-power arithmetic statement

This file proves the arithmetic statement

```
def FivePowNoSolution : Prop :=
  ∀ q e : ℕ, 4 ≤ q → Even q → q * q + 1 = 5 ^ e → False
```

which is the only explicit bridge hypothesis of `thm:wildfamily`
(`NumericalSemigroup.Paper33.thm_wildfamily`, see `Paper33WildFamily.lean`).
The proof is unconditional and uses only the standard axioms (in fact only
propext, Classical.choice and Quot.sound).
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open Zsqrtd

/-! ## Elementary arithmetic lemmas -/

/- The target proposition `FivePowNoSolution` is the definition imported from
`NumericalSemigroup.Paper33WildFamily`; the theorem below proves it. -/

/-- `5` is a prime integer: from `5 ∣ a*b` one gets `5 ∣ a` or `5 ∣ b`.
This is the only prime fact used in the Gaussian descent. -/
lemma five_dvd_mul (a b : ℤ) (h : (5 : ℤ) ∣ a * b) :
    (5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b := by
  have h5 : Nat.Prime 5 := by decide
  have h' : 5 ∣ (a * b).natAbs := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at h'
  rcases h5.dvd_mul.mp h' with ha | hb
  · exact Or.inl (Int.natCast_dvd.mpr ha)
  · exact Or.inr (Int.natCast_dvd.mpr hb)

/-! ## Gaussian integer notation and coordinate computations -/

/-- The Gaussian integer `2 + i`. -/
def gPi : GaussianInt := ⟨2, 1⟩

/-- The Gaussian integer `2 - i`. -/
def gPibar : GaussianInt := ⟨2, -1⟩

/-- The Gaussian integer `1 - 2i`. -/
def gOne : GaussianInt := ⟨1, -2⟩

/-- The Gaussian integer `i`. -/
def gI : GaussianInt := ⟨0, 1⟩

@[simp] lemma gPi_re : gPi.re = 2 := rfl
@[simp] lemma gPi_im : gPi.im = 1 := rfl
@[simp] lemma gPibar_re : gPibar.re = 2 := rfl
@[simp] lemma gPibar_im : gPibar.im = -1 := rfl
@[simp] lemma gOne_re : gOne.re = 1 := rfl
@[simp] lemma gOne_im : gOne.im = -2 := rfl
@[simp] lemma gI_re : gI.re = 0 := rfl
@[simp] lemma gI_im : gI.im = 1 := rfl

/-- `(2+i)(2-i) = 5`. -/
lemma gPi_mul_gPibar : gPi * gPibar = (5 : GaussianInt) := by
  apply Zsqrtd.ext_iff.mpr
  constructor <;> simp [gPi, gPibar, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- Norm of `2+i` is `5`. -/
lemma gPi_norm : gPi.norm = 5 := by
  simp [gPi, Zsqrtd.norm_def]

/-- Norm of `2-i` is `5`. -/
lemma gPibar_norm : gPibar.norm = 5 := by
  simp [gPibar, Zsqrtd.norm_def]

/-- `(2+i) = i(1-2i)`. -/
lemma gPi_eq_gI_mul_gOne : gPi = gI * gOne := by
  apply Zsqrtd.ext_iff.mpr
  constructor <;> simp [gPi, gI, gOne, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- `(2-i) = star (2+i)`. -/
lemma gPibar_eq_star_gPi : gPibar = star gPi := by
  apply Zsqrtd.ext_iff.mpr
  constructor <;> simp [gPibar, gPi, Zsqrtd.star_mk]

/-- `i^2 = -1`. -/
lemma gI_mul_gI : gI * gI = (-1 : GaussianInt) := by
  apply Zsqrtd.ext_iff.mpr
  constructor <;> simp [gI, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-! ## Divisibility by `2 ± i` -/

/-- An integer divisible by `2+i` in `ℤ[i]` is divisible by `5` in `ℤ`. -/
lemma gPi_dvd_intCast_iff (m : ℤ) :
    gPi ∣ (m : GaussianInt) ↔ (5 : ℤ) ∣ m := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h
    have hnorm := congrArg Zsqrtd.norm hw
    simp only [Zsqrtd.norm_mul, gPi_norm, Zsqrtd.norm_intCast] at hnorm
    have h5 : (5 : ℤ) ∣ m * m := ⟨w.norm, by rw [hnorm]⟩
    rcases five_dvd_mul m m h5 with hm | hm
    · exact hm
    · exact hm
  · intro h
    obtain ⟨k, hk⟩ := h
    have hcast : (m : GaussianInt) = (5 : GaussianInt) * (k : GaussianInt) := by
      rw [hk]
      push_cast
      ring
    refine ⟨gPibar * (k : GaussianInt), ?_⟩
    rw [hcast, ← gPi_mul_gPibar, mul_assoc]

/-- An integer divisible by `2-i` in `ℤ[i]` is divisible by `5` in `ℤ`. -/
lemma gPibar_dvd_intCast_iff (m : ℤ) :
    gPibar ∣ (m : GaussianInt) ↔ (5 : ℤ) ∣ m := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h
    have hnorm := congrArg Zsqrtd.norm hw
    simp only [Zsqrtd.norm_mul, gPibar_norm, Zsqrtd.norm_intCast] at hnorm
    have h5 : (5 : ℤ) ∣ m * m := ⟨w.norm, by rw [hnorm]⟩
    rcases five_dvd_mul m m h5 with hm | hm
    · exact hm
    · exact hm
  · intro h
    obtain ⟨k, hk⟩ := h
    have hcast : (m : GaussianInt) = (5 : GaussianInt) * (k : GaussianInt) := by
      rw [hk]
      push_cast
      ring
    refine ⟨gPi * (k : GaussianInt), ?_⟩
    rw [hcast, ← gPi_mul_gPibar, mul_comm gPi gPibar, mul_assoc]

/-- The explicit decomposition `z = (z.re - 2 z.im) + z.im·(2+i)`. -/
lemma gPi_decomp (z : GaussianInt) :
    z = ((z.re - 2 * z.im : ℤ) : GaussianInt) + (z.im : GaussianInt) * gPi := by
  apply Zsqrtd.ext_iff.mpr
  constructor <;> simp [gPi, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- The explicit decomposition `z = (z.re + 2 z.im) - z.im·(2-i)`. -/
lemma gPibar_decomp (z : GaussianInt) :
    z = ((z.re + 2 * z.im : ℤ) : GaussianInt) - (z.im : GaussianInt) * gPibar := by
  apply Zsqrtd.ext_iff.mpr
  constructor <;> simp [gPibar, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- `2+i ∣ z` iff `5 ∣ z.re - 2 z.im`. -/
lemma gPi_dvd_iff (z : GaussianInt) :
    gPi ∣ z ↔ (5 : ℤ) ∣ z.re - 2 * z.im := by
  have hdiv : gPi ∣ (z.im : GaussianInt) * gPi :=
    ⟨(z.im : GaussianInt), by rw [mul_comm]⟩
  have h1 : gPi ∣ z ↔ gPi ∣ ((z.re - 2 * z.im : ℤ) : GaussianInt) := by
    constructor
    · intro h
      have hsum : gPi ∣ ((z.re - 2 * z.im : ℤ) : GaussianInt) +
          (z.im : GaussianInt) * gPi := by
        rw [← gPi_decomp z]
        exact h
      have := dvd_sub hsum hdiv
      convert this using 1
      ring
    · intro hA
      rw [gPi_decomp z]
      exact dvd_add hA hdiv
  rw [h1, gPi_dvd_intCast_iff]

/-- `2-i ∣ z` iff `5 ∣ z.re + 2 z.im`. -/
lemma gPibar_dvd_iff (z : GaussianInt) :
    gPibar ∣ z ↔ (5 : ℤ) ∣ z.re + 2 * z.im := by
  have hdiv : gPibar ∣ (z.im : GaussianInt) * gPibar :=
    ⟨(z.im : GaussianInt), by rw [mul_comm]⟩
  have h1 : gPibar ∣ z ↔ gPibar ∣ ((z.re + 2 * z.im : ℤ) : GaussianInt) := by
    constructor
    · intro h
      have hsum : gPibar ∣ ((z.re + 2 * z.im : ℤ) : GaussianInt) -
          (z.im : GaussianInt) * gPibar := by
        rw [← gPibar_decomp z]
        exact h
      have h2 := dvd_add hsum hdiv
      convert h2 using 1
      ring
    · intro hA
      rw [gPibar_decomp z]
      exact dvd_sub hA hdiv
  rw [h1, gPibar_dvd_intCast_iff]

/-- If the norm of `z` is `5^e` with `e ≥ 1`, then `2+i` or `2-i` divides `z`.
The proof is the elementary identity
`(z.re-2z.im)(z.re+2z.im) = z.norm - 5 z.im^2`. -/
lemma gPi_or_gPibar_dvd (z : GaussianInt) (e : ℕ) (he : 1 ≤ e)
    (hnorm : z.norm = (5 : ℤ) ^ e) : gPi ∣ z ∨ gPibar ∣ z := by
  have hnorm' : z.re * z.re + z.im * z.im = (5 : ℤ) ^ e := by
    have h := hnorm
    simp only [Zsqrtd.norm_def] at h
    linarith
  have hpow : (5 : ℤ) ^ e = 5 * (5 : ℤ) ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    exact pow_succ' (5 : ℤ) (e - 1)
  have hprod : (z.re - 2 * z.im) * (z.re + 2 * z.im) =
      5 * ((5 : ℤ) ^ (e - 1) - z.im * z.im) := by
    nlinarith [hnorm', hpow]
  have h5 : (5 : ℤ) ∣ (z.re - 2 * z.im) * (z.re + 2 * z.im) :=
    ⟨(5 : ℤ) ^ (e - 1) - z.im * z.im, hprod⟩
  rcases five_dvd_mul _ _ h5 with h1 | h2
  · exact Or.inl ((gPi_dvd_iff z).mpr h1)
  · exact Or.inr ((gPibar_dvd_iff z).mpr h2)

/-! ## The Gaussian descent -/

/-- `AssocTo z w` means `z = u * w` for a unit `u` of `ℤ[i]`. -/
def AssocTo (z w : GaussianInt) : Prop :=
  ∃ u : GaussianInt, IsUnit u ∧ z = u * w

/-- Descent: if `N(z) = 5^e`, `e ≥ 1`, and `5 ∤ z` in `ℤ[i]`, then `z` is a
unit multiple of `(2+i)^e` or of `(2-i)^e`. -/
lemma gaussDescent : ∀ (n : ℕ) (z : GaussianInt),
    z.norm = (5 : ℤ) ^ (n + 1) → ¬ ((5 : ℤ) : GaussianInt) ∣ z →
    AssocTo z (gPi ^ (n + 1)) ∨ AssocTo z (gPibar ^ (n + 1)) := by
  intro n
  induction n with
  | zero =>
      intro z hnorm hnot5
      rcases gPi_or_gPibar_dvd z 1 (by omega) (by simpa using hnorm) with hπ | hπb
      · left
        obtain ⟨w, hw⟩ := hπ
        have hwnorm : w.norm = 1 := by
          have h := congrArg Zsqrtd.norm hw
          simp only [Zsqrtd.norm_mul, gPi_norm] at h
          rw [hnorm] at h
          norm_num at h
          linarith
        have hwunit : IsUnit w := (Zsqrtd.norm_eq_one_iff' (by norm_num) w).mp hwnorm
        refine ⟨w, hwunit, ?_⟩
        rw [hw, pow_one, mul_comm]
      · right
        obtain ⟨w, hw⟩ := hπb
        have hwnorm : w.norm = 1 := by
          have h := congrArg Zsqrtd.norm hw
          simp only [Zsqrtd.norm_mul, gPibar_norm] at h
          rw [hnorm] at h
          norm_num at h
          linarith
        have hwunit : IsUnit w := (Zsqrtd.norm_eq_one_iff' (by norm_num) w).mp hwnorm
        refine ⟨w, hwunit, ?_⟩
        rw [hw, pow_one, mul_comm]
  | succ n ih =>
      intro z hnorm hnot5
      rcases gPi_or_gPibar_dvd z (n + 2) (by omega) (by simpa using hnorm) with hπ | hπb
      · obtain ⟨w, hw⟩ := hπ
        have hwnorm : w.norm = (5 : ℤ) ^ (n + 1) := by
          have h := congrArg Zsqrtd.norm hw
          simp only [Zsqrtd.norm_mul, gPi_norm] at h
          rw [hnorm] at h
          have hp : (5 : ℤ) ^ (n + 2) = 5 * (5 : ℤ) ^ (n + 1) := by
            rw [pow_succ']
          rw [hp] at h
          exact (mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) h).symm
        have hw5 : ¬ ((5 : ℤ) : GaussianInt) ∣ w := by
          intro hd
          apply hnot5
          rw [hw]
          exact dvd_mul_of_dvd_right hd gPi
        rcases ih w hwnorm hw5 with hwpi | hwpib
        · left
          obtain ⟨u, hu, hwu⟩ := hwpi
          refine ⟨u, hu, ?_⟩
          rw [hw, hwu, ← mul_assoc, mul_comm gPi u, mul_assoc, ← pow_succ']
        · exfalso
          obtain ⟨u, hu, hwu⟩ := hwpib
          apply hnot5
          rw [hw, hwu]
          -- pi * (u * pibar^(n+1)) = u * (5 * pibar^n) (up to comm)
          have h5dvd : ((5 : ℤ) : GaussianInt) ∣ gPi * (u * gPibar ^ (n + 1)) := by
            refine ⟨u * gPibar ^ n, ?_⟩
            calc gPi * (u * gPibar ^ (n + 1))
                = (gPi * gPibar) * (u * gPibar ^ n) := by rw [pow_succ]; ring
              _ = ((5 : ℤ) : GaussianInt) * (u * gPibar ^ n) := by
                    rw [gPi_mul_gPibar]
                    simp
          exact h5dvd
      · obtain ⟨w, hw⟩ := hπb
        have hwnorm : w.norm = (5 : ℤ) ^ (n + 1) := by
          have h := congrArg Zsqrtd.norm hw
          simp only [Zsqrtd.norm_mul, gPibar_norm] at h
          rw [hnorm] at h
          have hp : (5 : ℤ) ^ (n + 2) = 5 * (5 : ℤ) ^ (n + 1) := by
            rw [pow_succ']
          rw [hp] at h
          exact (mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) h).symm
        have hw5 : ¬ ((5 : ℤ) : GaussianInt) ∣ w := by
          intro hd
          apply hnot5
          rw [hw]
          exact dvd_mul_of_dvd_right hd gPibar
        rcases ih w hwnorm hw5 with hwpi | hwpib
        · exfalso
          obtain ⟨u, hu, hwu⟩ := hwpi
          apply hnot5
          rw [hw, hwu]
          have h5dvd : ((5 : ℤ) : GaussianInt) ∣ gPibar * (u * gPi ^ (n + 1)) := by
            refine ⟨u * gPi ^ n, ?_⟩
            calc gPibar * (u * gPi ^ (n + 1))
                = (gPibar * gPi) * (u * gPi ^ n) := by rw [pow_succ]; ring
              _ = ((5 : ℤ) : GaussianInt) * (u * gPi ^ n) := by
                    rw [mul_comm gPibar gPi, gPi_mul_gPibar]
                    simp
          exact h5dvd
        · right
          obtain ⟨u, hu, hwu⟩ := hwpib
          refine ⟨u, hu, ?_⟩
          rw [hw, hwu, ← mul_assoc, mul_comm gPibar u, mul_assoc, ← pow_succ']


/-! ## Coordinatewise congruences in `ℤ[i]` -/

/-- `CongMod k z w` means that both coordinates of `z` and `w` agree modulo
`k`, i.e. `k ∣ z.re - w.re` and `k ∣ z.im - w.im`. -/
def CongMod (k : ℤ) (z w : GaussianInt) : Prop :=
  k ∣ z.re - w.re ∧ k ∣ z.im - w.im

/-- Congruence modulo `k` is reflexive. -/
lemma CongMod.refl (k : ℤ) (z : GaussianInt) : CongMod k z z :=
  ⟨by simp, by simp⟩

/-- A congruence modulo `k` implies a congruence modulo any divisor `k'` of `k`. -/
lemma CongMod.mono {k k' : ℤ} (h : k' ∣ k) {z w : GaussianInt}
    (hzw : CongMod k z w) : CongMod k' z w :=
  ⟨dvd_trans h hzw.1, dvd_trans h hzw.2⟩

/-- Congruence modulo `k` is transitive. -/
lemma CongMod.trans {k : ℤ} {z w t : GaussianInt}
    (h1 : CongMod k z w) (h2 : CongMod k w t) : CongMod k z t := by
  constructor
  · have h := dvd_add h1.1 h2.1
    convert h using 1
    ring
  · have h := dvd_add h1.2 h2.2
    convert h using 1
    ring

/-- Congruence modulo `k` is preserved by addition. -/
lemma CongMod.add {k : ℤ} {z z' w w' : GaussianInt}
    (hz : CongMod k z z') (hw : CongMod k w w') :
    CongMod k (z + w) (z' + w') := by
  constructor
  · have h1 := hz.1
    have h2 := hw.1
    have heq : (z + w).re - (z' + w').re =
        (z.re - z'.re) + (w.re - w'.re) := by
      rw [Zsqrtd.re_add, Zsqrtd.re_add]
      ring
    rw [heq]
    exact dvd_add h1 h2
  · have h1 := hz.2
    have h2 := hw.2
    have heq : (z + w).im - (z' + w').im =
        (z.im - z'.im) + (w.im - w'.im) := by
      rw [Zsqrtd.im_add, Zsqrtd.im_add]
      ring
    rw [heq]
    exact dvd_add h1 h2

/-- Congruence modulo `k` is preserved by negation. -/
lemma CongMod.neg {k : ℤ} {z w : GaussianInt}
    (hzw : CongMod k z w) : CongMod k (-z) (-w) := by
  constructor
  · have heq : (-z).re - (-w).re = -(z.re - w.re) := by
      rw [Zsqrtd.re_neg, Zsqrtd.re_neg]
      ring
    rw [heq]
    exact dvd_neg.mpr hzw.1
  · have heq : (-z).im - (-w).im = -(z.im - w.im) := by
      rw [Zsqrtd.im_neg, Zsqrtd.im_neg]
      ring
    rw [heq]
    exact dvd_neg.mpr hzw.2

/-- Congruence modulo `k` is preserved by multiplication. -/
lemma CongMod.mul {k : ℤ} {z z' w w' : GaussianInt}
    (hz : CongMod k z z') (hw : CongMod k w w') :
    CongMod k (z * w) (z' * w') := by
  constructor
  · have heq : (z * w).re - (z' * w').re =
        ((z.re - z'.re) * w.re + z'.re * (w.re - w'.re)) -
          ((z.im - z'.im) * w.im + z'.im * (w.im - w'.im)) := by
      simp only [Zsqrtd.re_mul]
      ring
    rw [heq]
    exact dvd_sub
      (dvd_add (dvd_mul_of_dvd_left hz.1 w.re) (dvd_mul_of_dvd_right hw.1 z'.re))
      (dvd_add (dvd_mul_of_dvd_left hz.2 w.im) (dvd_mul_of_dvd_right hw.2 z'.im))
  · have heq : (z * w).im - (z' * w').im =
        ((z.re - z'.re) * w.im + z'.re * (w.im - w'.im)) +
          ((z.im - z'.im) * w.re + z'.im * (w.re - w'.re)) := by
      simp only [Zsqrtd.im_mul]
      ring
    rw [heq]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left hz.1 w.im) (dvd_mul_of_dvd_right hw.2 z'.re))
      (dvd_add (dvd_mul_of_dvd_left hz.2 w.re) (dvd_mul_of_dvd_right hw.1 z'.im))

/-- Congruence modulo `k` is preserved by taking powers. -/
lemma CongMod.pow {k : ℤ} {z w : GaussianInt}
    (hzw : CongMod k z w) : ∀ n : ℕ, CongMod k (z ^ n) (w ^ n) := by
  intro n
  induction n with
  | zero => simpa using CongMod.refl k (1 : GaussianInt)
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact ih.mul hzw

/-! ## The squaring and odd-power congruence steps -/

/-- Squaring step: if `z ≡ (1+2m) + 2m i (mod 4m)`, then
`z^2 ≡ (1+4m) + 4m i (mod 8m)`. -/
lemma cong_sq_step (m : ℤ) (z : GaussianInt)
    (hz : CongMod (4 * m) z ⟨1 + 2 * m, 2 * m⟩) :
    CongMod (8 * m) (z * z) ⟨1 + 4 * m, 4 * m⟩ := by
  obtain ⟨a, ha⟩ := hz.1
  obtain ⟨b, hb⟩ := hz.2
  have hzre : z.re = 1 + 2 * m + 4 * m * a := by linarith
  have hzim : z.im = 2 * m + 4 * m * b := by linarith
  constructor
  · -- real part: `(1+2m+4ma)^2 - (2m+4mb)^2 = 1+4m + 8m*(...)`
    refine ⟨(1 + 2 * m) * a - 2 * m * b + 2 * m * (a ^ 2 - b ^ 2), ?_⟩
    rw [Zsqrtd.re_mul, hzre, hzim]
    ring
  · -- imaginary part: `2(1+2m+4ma)(2m+4mb) = 4m + 8m*(...)`
    refine ⟨b + m + 2 * m * (a + b) + 4 * m * a * b, ?_⟩
    rw [Zsqrtd.im_mul, hzre, hzim]
    ring

/-- Consequence: if `z ≡ (1+2m) + 2m i (mod 4m)` then `z^2 ≡ 1 (mod 4m)`. -/
lemma cong_sq_step_one (m : ℤ) (z : GaussianInt)
    (hz : CongMod (4 * m) z ⟨1 + 2 * m, 2 * m⟩) :
    CongMod (4 * m) (z * z) 1 := by
  have h := cong_sq_step m z hz
  have hmono : CongMod (4 * m) (z * z) ⟨1 + 4 * m, 4 * m⟩ :=
    CongMod.mono (show (4 * m) ∣ (8 * m) from ⟨2, by ring⟩) h
  have ht : CongMod (4 * m) (⟨1 + 4 * m, 4 * m⟩ : GaussianInt) 1 := by
    constructor
    · show (4 * m) ∣ (1 + 4 * m) - (1 : GaussianInt).re
      simp
    · show (4 * m) ∣ 4 * m - (1 : GaussianInt).im
      simp
  exact hmono.trans ht

/-- Odd-power step: if `z ≡ (1+2m) + 2m i (mod 4m)`, then
`z^(2u+1) ≡ (1+2m) + 2m i (mod 4m)` for every `u`. -/
lemma cong_odd_pow (m : ℤ) (z : GaussianInt)
    (hz : CongMod (4 * m) z ⟨1 + 2 * m, 2 * m⟩) (u : ℕ) :
    CongMod (4 * m) (z ^ (2 * u + 1)) ⟨1 + 2 * m, 2 * m⟩ := by
  induction u with
  | zero => simpa using hz
  | succ u ih =>
      have hsq : CongMod (4 * m) (z * z) 1 := cong_sq_step_one m z hz
      have hpow : z ^ (2 * (u + 1) + 1) = z ^ (2 * u + 1) * (z * z) := by
        rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, pow_add, sq]
      rw [hpow]
      have hm := ih.mul hsq
      simpa using hm

/-! ## Powers of `1 - 2i` modulo powers of `2` -/

/-- Base computation: `(1-2i)^2 = -3-4i ≡ 5+4i (mod 8)`. -/
lemma gOne_sq_cong : CongMod 8 (gOne ^ 2) ⟨5, 4⟩ := by
  have hsq : gOne ^ 2 = (⟨-3, -4⟩ : GaussianInt) := by
    apply Zsqrtd.ext_iff.mpr
    constructor <;> norm_num [pow_two, gOne, Zsqrtd.re_mul, Zsqrtd.im_mul]
  constructor
  · refine ⟨-1, ?_⟩
    rw [hsq]
    norm_num
  · refine ⟨-1, ?_⟩
    rw [hsq]
    norm_num

/-- For every `t`, `(1-2i)^(2^(t+1)) ≡ 1 + 2^(t+2) + 2^(t+2) i (mod 2^(t+3))`,
written as `CongMod (4·2^(t+1)) (gOne^(2^(t+1))) ⟨1+2·2^(t+1), 2·2^(t+1)⟩`. -/
lemma gOne_pow_two_pow_cong (t : ℕ) :
    CongMod (4 * (2 : ℤ) ^ (t + 1)) (gOne ^ (2 ^ (t + 1)))
      ⟨1 + 2 * (2 : ℤ) ^ (t + 1), 2 * (2 : ℤ) ^ (t + 1)⟩ := by
  induction t with
  | zero =>
      simpa using gOne_sq_cong
  | succ t ih =>
      -- square the congruence for `2^(t+1)` to reach `2^(t+2)`
      have hstep := cong_sq_step ((2 : ℤ) ^ (t + 1)) (gOne ^ (2 ^ (t + 1))) ih
      have hpow : gOne ^ (2 ^ (t + 1)) * gOne ^ (2 ^ (t + 1)) =
          gOne ^ (2 ^ (t + 2)) := by
        rw [← sq]
        have h2 : 2 ^ (t + 2) = 2 ^ (t + 1) * 2 := by
          rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]
        rw [h2, ← pow_mul]
      rw [hpow] at hstep
      have hmod : (4 : ℤ) * (2 : ℤ) ^ (t + 2) = 8 * (2 : ℤ) ^ (t + 1) := by
        rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]
        ring
      have hre_t : 1 + 2 * (2 : ℤ) ^ (t + 2) = 1 + 4 * (2 : ℤ) ^ (t + 1) := by
        rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]
        ring
      have him_t : 2 * (2 : ℤ) ^ (t + 2) = 4 * (2 : ℤ) ^ (t + 1) := by
        rw [show t + 2 = (t + 1) + 1 by omega, pow_succ]
        ring
      have htarg : (⟨1 + 2 * (2 : ℤ) ^ (t + 2), 2 * (2 : ℤ) ^ (t + 2)⟩ : GaussianInt) =
          ⟨1 + 4 * (2 : ℤ) ^ (t + 1), 4 * (2 : ℤ) ^ (t + 1)⟩ := by
        apply Zsqrtd.ext_iff.mpr
        exact ⟨hre_t, him_t⟩
      rw [hmod, htarg]
      exact hstep

/-- Every positive natural number is a power of two times an odd number. -/
lemma exists_two_pow_mul_odd (n : ℕ) (hn : n ≠ 0) :
    ∃ s u : ℕ, n = 2 ^ s * u ∧ Odd u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases Nat.even_or_odd n with hev | hod
      · obtain ⟨m, hm⟩ := hev
        have hn2 : n = 2 * m := by omega
        have hm0 : m ≠ 0 := by omega
        have hmlt : m < n := by omega
        obtain ⟨s, u, hu, huodd⟩ := ih m hmlt hm0
        refine ⟨s + 1, u, ?_, huodd⟩
        rw [hn2, hu, pow_succ']
        ring
      · exact ⟨0, n, by simp, hod⟩

/-- Congruence for even exponents: if `e ≥ 1` is even, then for some integer
`m ≥ 2` (a power of two), `(1-2i)^e ≡ 1+2m+2m i (mod 4m)`. -/
lemma gOne_even_cong (e : ℕ) (he : Even e) (he0 : e ≠ 0) :
    ∃ m : ℤ, 2 ≤ m ∧ CongMod (4 * m) (gOne ^ e) ⟨1 + 2 * m, 2 * m⟩ := by
  obtain ⟨s, u, hsu, huodd⟩ := exists_two_pow_mul_odd e he0
  have hs : 1 ≤ s := by
    by_contra h
    have hs0 : s = 0 := by omega
    have heq : e = u := by simp [hsu, hs0]
    rcases he with ⟨a, ha⟩
    rcases huodd with ⟨b, hb⟩
    omega
  have hm2 : 2 ≤ (2 : ℤ) ^ s := by
    have hs1 : s = (s - 1) + 1 := by omega
    rw [hs1, pow_succ']
    have hpos : 0 < (2 : ℤ) ^ (s - 1) := pow_pos (by norm_num) _
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, s = t + 1 := ⟨s - 1, by omega⟩
  subst ht
  have hbase := gOne_pow_two_pow_cong t
  rcases huodd with ⟨k, hk⟩
  have huw : u = 2 * k + 1 := by omega
  have hodd := cong_odd_pow ((2 : ℤ) ^ (t + 1)) (gOne ^ (2 ^ (t + 1))) hbase k
  have heq : (gOne ^ (2 ^ (t + 1))) ^ (2 * k + 1) = gOne ^ e := by
    rw [hsu, huw, pow_mul]
  refine ⟨(2 : ℤ) ^ (t + 1), hm2, ?_⟩
  rw [← heq]
  exact hodd

/-- Congruence for odd exponents `e ≥ 3`: for some integer `m ≥ 2`,
`(1-2i)^e ≡ (1+2m) - (2+2m) i (mod 4m)`. -/
lemma gOne_odd_cong (e : ℕ) (he : Odd e) (he3 : 3 ≤ e) :
    ∃ m : ℤ, 2 ≤ m ∧
      CongMod (4 * m) (gOne ^ e) ⟨1 + 2 * m, -(2 + 2 * m)⟩ := by
  have hprev_even : Even (e - 1) := by
    rcases he with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hprev0 : e - 1 ≠ 0 := by omega
  obtain ⟨m, hm2, hcong⟩ := gOne_even_cong (e - 1) hprev_even hprev0
  have hg : (⟨1 + 2 * m, 2 * m⟩ : GaussianInt) * gOne = ⟨1 + 6 * m, -2 - 2 * m⟩ := by
    apply Zsqrtd.ext_iff.mpr
    constructor <;> simp [gOne, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have hmul : CongMod (4 * m) (gOne ^ e)
      ⟨1 + 6 * m, -2 - 2 * m⟩ := by
    have hpowe : gOne ^ e = gOne ^ (e - 1) * gOne := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega]
      exact pow_succ gOne (e - 1)
    rw [hpowe]
    have := hcong.mul (CongMod.refl (4 * m) gOne)
    rwa [hg] at this
  have hres : CongMod (4 * m) (⟨1 + 6 * m, -2 - 2 * m⟩ : GaussianInt)
      ⟨1 + 2 * m, -(2 + 2 * m)⟩ := by
    constructor
    · refine ⟨1, ?_⟩
      ring
    · refine ⟨0, ?_⟩
      ring
  refine ⟨m, hm2, hmul.trans hres⟩

/-! ## Avoiding `±1` for `(2+i)^e` -/

/-- If `m ≥ 2`, none of `2m-1, 2m, 2m+1, 2m+2, 2m+3` is divisible by `4m`. -/
lemma four_m_not_dvd_small (m : ℤ) (hm : 2 ≤ m) :
    ¬ ((4 * m) ∣ 2 * m - 1) ∧ ¬ ((4 * m) ∣ 2 * m) ∧
    ¬ ((4 * m) ∣ 2 * m + 1) ∧ ¬ ((4 * m) ∣ 2 * m + 2) ∧
    ¬ ((4 * m) ∣ 2 * m + 3) := by
  have hkabs : ((4 * m).natAbs : ℤ) = 4 * m := Int.natAbs_of_nonneg (by omega)
  have key : ∀ z : ℤ, 0 < z → z < 4 * m → ¬ ((4 * m) ∣ z) := by
    intro z hz hzlt hd
    have h1 := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
    have h1' : ((4 * m).natAbs : ℤ) ≤ (z.natAbs : ℤ) := by exact_mod_cast h1
    rw [hkabs, Int.natAbs_of_nonneg (by omega)] at h1'
    omega
  refine ⟨key (2 * m - 1) (by omega) (by omega), key (2 * m) (by omega) (by omega),
    key (2 * m + 1) (by omega) (by omega), key (2 * m + 2) (by omega) (by omega),
    key (2 * m + 3) (by omega) (by omega)⟩

/-- If `k ∣ z - R` and `k ∤ R - 1`, then `z ≠ 1`. -/
lemma ne_one_of_dvd_sub {k z R : ℤ} (h : k ∣ z - R) (hR : ¬ k ∣ R - 1) :
    z ≠ 1 := by
  intro hz
  apply hR
  rw [hz] at h
  have h' := dvd_neg.mpr h
  convert h' using 1
  ring

/-- If `k ∣ z - R` and `k ∤ R + 1`, then `z ≠ -1`. -/
lemma ne_neg_one_of_dvd_sub {k z R : ℤ} (h : k ∣ z - R) (hR : ¬ k ∣ R + 1) :
    z ≠ -1 := by
  intro hz
  apply hR
  rw [hz] at h
  have h' := dvd_neg.mpr h
  convert h' using 1
  ring

/-- For `m ≥ 2`, an integer congruent modulo `4m` to one of
`±(1+2m), ±2m, ±(2+2m)` is never `±1`. -/
lemma not_pm_one_of_cong_residue (m z R : ℤ) (hm : 2 ≤ m)
    (h : (4 * m) ∣ z - R)
    (hR : R = 1 + 2 * m ∨ R = -(1 + 2 * m) ∨ R = 2 * m ∨ R = -(2 * m) ∨
      R = 2 * m + 2 ∨ R = -(2 * m + 2)) :
    z ≠ 1 ∧ z ≠ -1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := four_m_not_dvd_small m hm
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · apply ne_one_of_dvd_sub h
      rw [show (1 + 2 * m) - 1 = 2 * m by ring]
      exact h2
    · apply ne_neg_one_of_dvd_sub h
      rw [show (1 + 2 * m) + 1 = 2 * m + 2 by ring]
      exact h4
  · constructor
    · apply ne_one_of_dvd_sub h
      rw [show -(1 + 2 * m) - 1 = -(2 * m + 2) by ring, dvd_neg]
      exact h4
    · apply ne_neg_one_of_dvd_sub h
      rw [show -(1 + 2 * m) + 1 = -(2 * m) by ring, dvd_neg]
      exact h2
  · constructor
    · apply ne_one_of_dvd_sub h
      rw [show 2 * m - 1 = 2 * m - 1 by ring]
      exact h1
    · apply ne_neg_one_of_dvd_sub h
      rw [show 2 * m + 1 = 2 * m + 1 by ring]
      exact h3
  · constructor
    · apply ne_one_of_dvd_sub h
      rw [show -(2 * m) - 1 = -(2 * m + 1) by ring, dvd_neg]
      exact h3
    · apply ne_neg_one_of_dvd_sub h
      rw [show -(2 * m) + 1 = -(2 * m - 1) by ring, dvd_neg]
      exact h1
  · constructor
    · apply ne_one_of_dvd_sub h
      rw [show 2 * m + 2 - 1 = 2 * m + 1 by ring]
      exact h3
    · apply ne_neg_one_of_dvd_sub h
      rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring]
      exact h5
  · constructor
    · apply ne_one_of_dvd_sub h
      rw [show -(2 * m + 2) - 1 = -(2 * m + 3) by ring, dvd_neg]
      exact h5
    · apply ne_neg_one_of_dvd_sub h
      rw [show -(2 * m + 2) + 1 = -(2 * m + 1) by ring, dvd_neg]
      exact h3

/-- Every unit of `ℤ[i]` is one of `1, -1, i, -i`. -/
lemma isUnit_cases (u : GaussianInt) (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = gI ∨ u = -gI := by
  have hnorm : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    have h := hnorm
    simp only [Zsqrtd.norm_def] at h
    linarith
  have hre_abs : -1 ≤ u.re ∧ u.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have him_abs : -1 ≤ u.im ∧ u.im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hre_cases : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  have him_cases : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases hre_cases with hre | hre | hre <;> rcases him_cases with him | him | him
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · right; left
    apply Zsqrtd.ext_iff.mpr
    constructor <;> simp [hre, him]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · right; right; right
    apply Zsqrtd.ext_iff.mpr
    constructor <;> simp [hre, him, gI]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · right; right; left
    apply Zsqrtd.ext_iff.mpr
    constructor <;> simp [hre, him, gI]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq
  · left
    apply Zsqrtd.ext_iff.mpr
    constructor <;> simp [hre, him]
  · exfalso; rw [hre, him] at hsq; norm_num at hsq

/-- `(-1)^k` is `1` or `-1` in `ℤ[i]`. -/
lemma neg_one_pow_gauss_or (k : ℕ) :
    ((-1 : GaussianInt) ^ k = 1) ∨ ((-1 : GaussianInt) ^ k = -1) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h
      · right; rw [h]; ring
      · left; rw [h]; ring

/-- For even `e`, `i^e = ±1`. -/
lemma gI_pow_even (e : ℕ) (he : Even e) : gI ^ e = 1 ∨ gI ^ e = -1 := by
  obtain ⟨k, hk⟩ := he
  have he2 : e = 2 * k := by omega
  have hpow : gI ^ e = (gI * gI) ^ k := by
    rw [he2, ← pow_two gI, ← pow_mul]
  rw [hpow, gI_mul_gI]
  exact neg_one_pow_gauss_or k

/-- For odd `e`, `i^e = ±i`. -/
lemma gI_pow_odd (e : ℕ) (he : Odd e) : gI ^ e = gI ∨ gI ^ e = -gI := by
  obtain ⟨k, hk⟩ := he
  have he2 : e = 2 * k + 1 := by omega
  have hpow : gI ^ e = gI ^ (2 * k) * gI := by
    rw [he2, pow_succ]
  rw [hpow]
  have heven : Even (2 * k) := ⟨k, by omega⟩
  rcases gI_pow_even (2 * k) heven with h | h
  · left; rw [h, one_mul]
  · right; rw [h]; ring

/-- For `e ≥ 2`, neither coordinate of `(2+i)^e` is `1` or `-1`. -/
lemma gPi_pow_ne_pm_one (e : ℕ) (he : 2 ≤ e) :
    (gPi ^ e).re ≠ 1 ∧ (gPi ^ e).re ≠ -1 ∧
    (gPi ^ e).im ≠ 1 ∧ (gPi ^ e).im ≠ -1 := by
  have hpipow : gPi ^ e = gI ^ e * gOne ^ e := by
    rw [gPi_eq_gI_mul_gOne, mul_pow]
  rcases Nat.even_or_odd e with heven | hodd
  · obtain ⟨m, hm2, hcong⟩ := gOne_even_cong e heven (by omega)
    rcases gI_pow_even e heven with hI | hI
    · have hpi : gPi ^ e = gOne ^ e := by rw [hpipow, hI, one_mul]
      rw [hpi]
      have hre := hcong.1
      have him := hcong.2
      have hre' : ((gOne ^ e).re ≠ 1 ∧ (gOne ^ e).re ≠ -1) :=
        not_pm_one_of_cong_residue m (gOne ^ e).re (1 + 2 * m) hm2 hre (Or.inl rfl)
      have him' : ((gOne ^ e).im ≠ 1 ∧ (gOne ^ e).im ≠ -1) :=
        not_pm_one_of_cong_residue m (gOne ^ e).im (2 * m) hm2 him
          (Or.inr (Or.inr (Or.inl rfl)))
      exact ⟨hre'.1, hre'.2, him'.1, him'.2⟩
    · have hpi : gPi ^ e = -(gOne ^ e) := by
        rw [hpipow, hI]
        ring
      rw [hpi]
      have hneg := hcong.neg
      -- the coordinates of `-⟨1+2m,2m⟩` are `-(1+2m)` and `-2m`
      have hre_cong : (4 * m) ∣ (-(gOne ^ e)).re - (-(1 + 2 * m)) := by
        simpa using hneg.1
      have him_cong : (4 * m) ∣ (-(gOne ^ e)).im - (-(2 * m)) := by
        simpa using hneg.2
      have hre' := not_pm_one_of_cong_residue m (-(gOne ^ e)).re (-(1 + 2 * m)) hm2 hre_cong
        (Or.inr (Or.inl rfl))
      have him' := not_pm_one_of_cong_residue m (-(gOne ^ e)).im (-(2 * m)) hm2 him_cong
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      exact ⟨hre'.1, hre'.2, him'.1, him'.2⟩
  · have hodd3 : 3 ≤ e := by
      rcases hodd with ⟨k, hk⟩
      omega
    obtain ⟨m, hm2, hcong⟩ := gOne_odd_cong e hodd hodd3
    -- multiply the congruence of gOne^e by gI or -gI
    have hmul : ∀ z w : GaussianInt, CongMod (4 * m) z w →
        CongMod (4 * m) (gI * z) ⟨-w.im, w.re⟩ := by
      intro z w hzw
      have h := (CongMod.refl (4 * m) gI).mul hzw
      have hcoord : gI * w = ⟨-w.im, w.re⟩ := by
        apply Zsqrtd.ext_iff.mpr
        constructor <;> simp [gI, Zsqrtd.re_mul, Zsqrtd.im_mul]
      rwa [hcoord] at h
    rcases gI_pow_odd e hodd with hI | hI
    · have hpi : gPi ^ e = gI * gOne ^ e := by rw [hpipow, hI]
      have hc := hmul (gOne ^ e) ⟨1 + 2 * m, -(2 + 2 * m)⟩ hcong
      have heq : (⟨-(⟨1 + 2 * m, -(2 + 2 * m)⟩ : GaussianInt).im,
          (⟨1 + 2 * m, -(2 + 2 * m)⟩ : GaussianInt).re⟩ : GaussianInt) =
          ⟨2 * m + 2, 1 + 2 * m⟩ := by
        apply Zsqrtd.ext_iff.mpr
        constructor
        · simp; ring
        · simp
      rw [heq] at hc
      have hc_re : CongMod (4 * m) (gPi ^ e) ⟨2 * m + 2, 1 + 2 * m⟩ := by
        rw [hpi]
        exact hc
      have hre' := not_pm_one_of_cong_residue m (gPi ^ e).re (2 * m + 2) hm2 hc_re.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have him' := not_pm_one_of_cong_residue m (gPi ^ e).im (1 + 2 * m) hm2 hc_re.2
        (Or.inl rfl)
      exact ⟨hre'.1, hre'.2, him'.1, him'.2⟩
    · have hpi : gPi ^ e = -(gI * gOne ^ e) := by
        rw [hpipow, hI]
        ring
      have hc := hmul (gOne ^ e) ⟨1 + 2 * m, -(2 + 2 * m)⟩ hcong
      have hc_neg := hc.neg
      have heq : -(⟨-(⟨1 + 2 * m, -(2 + 2 * m)⟩ : GaussianInt).im,
          (⟨1 + 2 * m, -(2 + 2 * m)⟩ : GaussianInt).re⟩ : GaussianInt) =
          ⟨-(2 * m + 2), -(1 + 2 * m)⟩ := by
        apply Zsqrtd.ext_iff.mpr
        constructor
        · simp; ring
        · simp
      rw [heq] at hc_neg
      have hc_re : CongMod (4 * m) (gPi ^ e) ⟨-(2 * m + 2), -(1 + 2 * m)⟩ := by
        rw [hpi]
        exact hc_neg
      have hre' := not_pm_one_of_cong_residue m (gPi ^ e).re (-(2 * m + 2)) hm2 hc_re.1
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      have him' := not_pm_one_of_cong_residue m (gPi ^ e).im (-(1 + 2 * m)) hm2 hc_re.2
        (Or.inr (Or.inl rfl))
      exact ⟨hre'.1, hre'.2, him'.1, him'.2⟩

/-- The same avoidance for `(2-i)^e`: conjugation preserves the real part and
negates the imaginary part. -/
lemma gPibar_pow_ne_pm_one (e : ℕ) (he : 2 ≤ e) :
    (gPibar ^ e).re ≠ 1 ∧ (gPibar ^ e).re ≠ -1 ∧
    (gPibar ^ e).im ≠ 1 ∧ (gPibar ^ e).im ≠ -1 := by
  have hstar : gPibar ^ e = star (gPi ^ e) := by
    rw [gPibar_eq_star_gPi, star_pow]
  have h := gPi_pow_ne_pm_one e he
  rw [hstar, Zsqrtd.re_star, Zsqrtd.im_star]
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro hz
    apply h.2.2.2
    omega
  · intro hz
    apply h.2.2.1
    omega


/-- If `(u*w).im = 1` for a unit `u`, then some coordinate of `w` is `±1`. -/
lemma im_mul_unit_eq_one_cases (u w : GaussianInt) (hu : IsUnit u)
    (h : (u * w).im = 1) :
    w.re = 1 ∨ w.re = -1 ∨ w.im = 1 ∨ w.im = -1 := by
  rcases isUnit_cases u hu with rfl | rfl | rfl | rfl
  · right; right; left
    simpa using h
  · right; right; right
    simp only [neg_one_mul, Zsqrtd.im_neg] at h
    omega
  · left
    simpa [gI, Zsqrtd.im_mul] using h
  · right; left
    have h2 : (gI * w).im = w.re := by simp [gI, Zsqrtd.im_mul]
    simp only [neg_mul, Zsqrtd.im_neg] at h
    rw [h2] at h
    omega

/-- The main theorem of the workstream: no even `q ≥ 4` satisfies
`q^2 + 1 = 5^e`. -/
theorem fivePowNoSolution (q e : ℕ) (hq : 4 ≤ q) (he : Even q)
    (h : q * q + 1 = 5 ^ e) : False := by
  -- `e` cannot be `0` nor `1` because `q ≥ 4`.
  have he0 : e ≠ 0 := by
    intro h0
    subst h0
    norm_num at h
    nlinarith
  have he1 : e ≠ 1 := by
    intro h1
    subst h1
    norm_num at h
    nlinarith
  have he2 : 2 ≤ e := by omega
  rcases Nat.even_or_odd e with heven | hodd
  · -- Even `e`: `5^e` is a square, and two positive squares cannot differ by `1`.
    obtain ⟨k, hk⟩ := heven
    have hek : e = 2 * k := by omega
    have h5sq : (5 ^ k) * (5 ^ k) = q * q + 1 := by
      rw [← pow_add]
      have hkk : k + k = 2 * k := by omega
      rw [hkk, ← hek]
      exact h.symm
    have hsqZ : ((5 : ℤ) ^ k) * ((5 : ℤ) ^ k) = (q : ℤ) * (q : ℤ) + 1 := by
      exact_mod_cast h5sq
    have hfacZ : (((5 : ℤ) ^ k) - (q : ℤ)) * (((5 : ℤ) ^ k) + (q : ℤ)) = 1 := by
      nlinarith [hsqZ]
    have hk1 : 1 ≤ k := by omega
    have ha5 : (5 : ℕ) ≤ 5 ^ k := by
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ']
      have hpos : 1 ≤ 5 ^ t := by
        have := pow_pos (by norm_num : (0:ℕ) < 5) t
        omega
      nlinarith
    have hgt : q < 5 ^ k := by
      by_contra hge
      have hge' : 5 ^ k ≤ q := le_of_not_gt hge
      have hmul : (5 ^ k) * (5 ^ k) ≤ q * q := Nat.mul_le_mul hge' hge'
      omega
    have hgtZ : (q : ℤ) < (5 : ℤ) ^ k := by exact_mod_cast hgt
    have hdiff_pos : 1 ≤ ((5 : ℤ) ^ k) - (q : ℤ) := by omega
    have hsum_ge : 2 ≤ ((5 : ℤ) ^ k) + (q : ℤ) := by
      have : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      omega
    have hmul2 : (1 : ℤ) * 2 ≤ (((5 : ℤ) ^ k) - (q : ℤ)) * (((5 : ℤ) ^ k) + (q : ℤ)) := by
      exact mul_le_mul hdiff_pos hsum_ge (by norm_num) (by omega)
    omega
  · -- Odd `e ≥ 3`: Gaussian descent and the 2-adic coordinate estimate.
    have he3 : 3 ≤ e := by
      rcases hodd with ⟨k, hk⟩
      omega
    -- embed `q + i` into the Gaussian integers
    let z : GaussianInt := ⟨(q : ℤ), 1⟩
    have hznorm : z.norm = (5 : ℤ) ^ e := by
      have hqZ : (q : ℤ) * (q : ℤ) + 1 = (5 : ℤ) ^ e := by exact_mod_cast h
      simp only [z, Zsqrtd.norm_def]
      norm_num
      linarith
    have hnot5 : ¬ ((5 : ℤ) : GaussianInt) ∣ z := by
      intro hd
      have h5im : (5 : ℤ) ∣ z.im := ((Zsqrtd.intCast_dvd (5 : ℤ) z).mp hd).2
      simp [z] at h5im
    have hdesc := gaussDescent (e - 1) z (by
      rw [show e - 1 + 1 = e by omega]
      exact hznorm) hnot5
    rw [show e - 1 + 1 = e by omega] at hdesc
    -- The imaginary part of `z` is `1`; multiplying by a unit gives `±1`
    -- in one coordinate of `(2±i)^e`, contradicting the estimate.
    have hz_im : z.im = 1 := rfl
    rcases hdesc with ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩
    · have him : (u * gPi ^ e).im = 1 := by
        have := congrArg Zsqrtd.im hzu
        simpa [z, hz_im] using this.symm
      have hcases := im_mul_unit_eq_one_cases u (gPi ^ e) hu him
      have hp := gPi_pow_ne_pm_one e he2
      rcases hcases with hre | hre | him' | him'
      · exact hp.1 hre
      · exact hp.2.1 hre
      · exact hp.2.2.1 him'
      · exact hp.2.2.2 him'
    · have him : (u * gPibar ^ e).im = 1 := by
        have := congrArg Zsqrtd.im hzu
        simpa [z, hz_im] using this.symm
      have hcases := im_mul_unit_eq_one_cases u (gPibar ^ e) hu him
      have hp := gPibar_pow_ne_pm_one e he2
      rcases hcases with hre | hre | him' | him'
      · exact hp.1 hre
      · exact hp.2.1 hre
      · exact hp.2.2.1 him'
      · exact hp.2.2.2 him'

/-- The bridge `Prop` itself, proved unconditionally. -/
theorem fivePowNoSolution_prop : FivePowNoSolution :=
  fun q e hq he h => fivePowNoSolution q e hq he h

end NumericalSemigroup.Paper33
