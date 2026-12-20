import NumericalSemigroup.Section5

/-!
# q=4 from the uniform low-degree Macaulay bands

The three bounds in `MacaulayBoundsFor` do not need the full condensed
Macaulay theorem.  They follow from the uniform band inequalities in degrees
two, three and four.  This file contains only elementary natural-number
arithmetic, including the exact binomial identity for `R k`.
-/

namespace NumericalSemigroup.Section5

/-- The degree-three band implies the two-sided consequence used to pass from
`h₄` to `k * (h₂ + h₃)`. -/
lemma two_mul_le_of_degree_three_band {k a b : ℕ} (hk : 2 ≤ k)
    (h3 : 3 * b ≤ (k + 1) * a) : 2 * b ≤ k * a := by
  have hcoeff : 2 * (k + 1) ≤ 3 * k := by omega
  have hm := Nat.mul_le_mul_right a hcoeff
  have h6 : 3 * (2 * b) ≤ 3 * (k * a) := calc
    3 * (2 * b) = 2 * (3 * b) := by ring
    _ ≤ 2 * ((k + 1) * a) := Nat.mul_le_mul_left 2 h3
    _ = (2 * (k + 1)) * a := by ring
    _ ≤ (3 * k) * a := hm
    _ = 3 * (k * a) := by ring
  exact Nat.le_of_mul_le_mul_left h6 (by omega)

/-- Lemmas one and three of the paper follow from the degree-three and
four uniform band inequalities alone. -/
theorem four_mul_degree_four_le_of_bands {k a b c : ℕ} (hk : 2 ≤ k)
    (h3 : 3 * b ≤ (k + 1) * a) (h4 : 4 * c ≤ (k + 2) * b) :
    4 * c ≤ k * (a + b) := by
  have h2 : 2 * b ≤ k * a := two_mul_le_of_degree_three_band hk h3
  calc
    4 * c ≤ (k + 2) * b := h4
    _ = k * b + 2 * b := by ring
    _ ≤ k * b + k * a := Nat.add_le_add_left h2 _
    _ = k * (a + b) := by ring

/-- Descending factorial at three, written without division. -/
lemma six_mul_choose_three (k : ℕ) :
    k * (k - 1) * (k - 2) = 6 * Nat.choose k 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using h

/-- The elementary identity needed for lemma two. -/
lemma six_R_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (k + 16) * k * (k - 1) = 6 * R k := by
  have hk1 : 1 ≤ k := by omega
  have hprod : (k + 16) * k * (k - 1) =
      18 * k * (k - 1) + k * (k - 1) * (k - 2) := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hk]
    ring
  calc
    (k + 16) * k * (k - 1) =
        18 * k * (k - 1) + k * (k - 1) * (k - 2) := hprod
    _ = 18 * k * (k - 1) + 6 * Nat.choose k 3 := by rw [six_mul_choose_three]
    _ = 6 * R k := by simp only [R]; ring

/-- Lemma two of the paper follows from the degree-two and degree-three
uniform band inequalities.  The proof avoids divisions by clearing the
numerical factor `6`. -/
theorem four_mul_degree_three_le_of_bands {k a b : ℕ} (hk : 4 ≤ k)
    (h2 : 2 * a ≤ k * (k - 1)) (h3 : 3 * b ≤ (k + 1) * a) :
    4 * b ≤ R k + (k - 4) * a := by
  have hk2 : 2 ≤ k := by omega
  have hR : (k + 16) * k * (k - 1) = 6 * R k := six_R_of_two_le hk2
  have h3' : 24 * b ≤ 8 * (k + 1) * a := by
    calc
      24 * b = 8 * (3 * b) := by ring
      _ ≤ 8 * ((k + 1) * a) := Nat.mul_le_mul_left 8 h3
      _ = 8 * (k + 1) * a := by ring
  have h2' : 2 * (k + 16) * a ≤ 6 * R k := by
    calc
      2 * (k + 16) * a = (k + 16) * (2 * a) := by ring
      _ ≤ (k + 16) * (k * (k - 1)) := Nat.mul_le_mul_left _ h2
      _ = (k + 16) * k * (k - 1) := by ring
      _ = 6 * R k := hR
  have hcoef : 8 * (k + 1) = 2 * (k + 16) + 6 * (k - 4) := by omega
  have hmain : 24 * b ≤ 6 * (R k + (k - 4) * a) := by
    calc
      24 * b ≤ 8 * (k + 1) * a := h3'
      _ = (2 * (k + 16) + 6 * (k - 4)) * a := by rw [hcoef]
      _ = 2 * (k + 16) * a + 6 * (k - 4) * a := by ring
      _ ≤ 6 * R k + 6 * (k - 4) * a := Nat.add_le_add_right h2' _
      _ = 6 * (R k + (k - 4) * a) := by ring
  apply Nat.le_of_mul_le_mul_left (c := 6) _ (by omega)
  calc
    6 * (4 * b) = 24 * b := by ring
    _ ≤ 6 * (R k + (k - 4) * a) := hmain

/-- Discharge the q=4 interface from the weak low-degree Macaulay bands.
Here `k = |Pleft|`.  The hypotheses are respectively the degree `2,3` bands
for the first Apéry quotient, the degree `3,4` bands for `J₀`, and the degree
`3,4` bands for the cumulative quotient. -/
theorem macaulayBoundsFor_of_lowDegreeBands {S : NS} (hk : 4 ≤ S.Pleft.card)
    (hJap2 : 2 * (S.alpha 2 + u S) ≤ S.Pleft.card * (S.Pleft.card - 1))
    (hJap3 : 3 * (v S + w S) ≤
      (S.Pleft.card + 1) * (S.alpha 2 + u S))
    (hJ0_3 : 3 * v S ≤ (S.Pleft.card + 1) * S.alpha 2)
    (hJ0_4 : 4 * z S ≤ (S.Pleft.card + 2) * v S)
    (hcum3 : 3 * (v S - ov3 S) ≤ (S.Pleft.card + 1) * S.alpha 2)
    (hcum4 : 4 * (z S - ov4 S) ≤
      (S.Pleft.card + 2) * (v S - ov3 S)) :
    MacaulayBoundsFor S where
  hk := hk
  lemma_one := four_mul_degree_four_le_of_bands (by omega) hJ0_3 hJ0_4
  lemma_two := four_mul_degree_three_le_of_bands hk hJap2 hJap3
  lemma_three := four_mul_degree_four_le_of_bands (by omega) hcum3 hcum4

/-- Paper-facing `thm:C` with only the weak low-degree bands as premises. -/
theorem theorem_C_concentrated_of_lowDegreeBands {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card)
    (hJap2 : 2 * (S.alpha 2 + u S) ≤ S.Pleft.card * (S.Pleft.card - 1))
    (hJap3 : 3 * (v S + w S) ≤
      (S.Pleft.card + 1) * (S.alpha 2 + u S))
    (hJ0_3 : 3 * v S ≤ (S.Pleft.card + 1) * S.alpha 2)
    (hJ0_4 : 4 * z S ≤ (S.Pleft.card + 2) * v S)
    (hcum3 : 3 * (v S - ov3 S) ≤ (S.Pleft.card + 1) * S.alpha 2)
    (hcum4 : 4 * (z S - ov4 S) ≤
      (S.Pleft.card + 2) * (v S - ov3 S)) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (R S.Pleft.card : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) :=
  theorem_C_concentrated hq hconc
    (macaulayBoundsFor_of_lowDegreeBands hk hJap2 hJap3 hJ0_3 hJ0_4 hcum3 hcum4)

end NumericalSemigroup.Section5

#print axioms NumericalSemigroup.Section5.theorem_C_concentrated_of_lowDegreeBands
#print axioms NumericalSemigroup.Section5.macaulayBoundsFor_of_lowDegreeBands
#print axioms NumericalSemigroup.Section5.four_mul_degree_four_le_of_bands
#print axioms NumericalSemigroup.Section5.four_mul_degree_three_le_of_bands
