import Q1112Arithmetic

/-!
# Conditional assembly lemmas for q = 11 and q = 12

These instantiate `Q1112.assembly_of_base_margins` with the exact margin
tables `marginBound11`, `marginBound12` (targets up to `n ≤ 12` and `n ≤ 13`)
and with the zero-margin specialization for `n ≤ 6`.
-/

namespace Q1112

/-- All profiles with `n ≤ 6` at q=11 satisfy `W_0 ≥ B_11(n)`, assuming the
base-profile bound, the top-layer transfer inequality, and that removing the
top layer yields a base profile with `1 ≤ n_U`. -/
theorem assembly_n_le_6_q11
    {T : Type} (n s : T → ℕ) (red : T → T) (W0 : T → ℤ)
    (hN : ∀ x, n x ≤ 6)
    (hred_n : ∀ x, s x > 0 → n (red x) + s x = n x)
    (hred_zero : ∀ x, s x > 0 → s (red x) = 0)
    (hred_pos : ∀ x, s x > 0 → 1 ≤ n (red x))
    (hbase : ∀ x, s x = 0 → (Bq 11 (n x) : ℚ) ≤ (W0 x : ℚ))
    (htransfer : ∀ x, s x > 0 → (W0 x : ℚ) ≥ (W0 (red x) : ℚ) +
      ((Phi 11 (n x) - Phi 11 (n (red x)) : ℤ) : ℚ) +
      ((s x * (3 * s x + 1) : ℕ) : ℚ) / 2) :
    ∀ x, (Bq 11 (n x) : ℚ) ≤ (W0 x : ℚ) := by
  intro x
  by_cases hs : s x = 0
  · have hb := hbase x hs
    simpa using hb
  · have hspos : 0 < s x := Nat.pos_of_ne_zero hs
    have hredn := hred_n x hspos
    have hredz := hred_zero x hspos
    have hredp := hred_pos x hspos
    have hb := hbase (red x) hredz
    have hm := requiredMargin_nonpos_q11_n_le_6 hredp hspos (by have := hN x; omega)
    have htr := htransfer x hspos
    have hny : n x = n (red x) + s x := by omega
    unfold requiredMargin at hm
    rw [← hny] at hm
    push_cast at hb htr hm ⊢
    linarith

/-- All profiles with `n ≤ 6` at q=12. -/
theorem assembly_n_le_6_q12
    {T : Type} (n s : T → ℕ) (red : T → T) (W0 : T → ℤ)
    (hN : ∀ x, n x ≤ 6)
    (hred_n : ∀ x, s x > 0 → n (red x) + s x = n x)
    (hred_zero : ∀ x, s x > 0 → s (red x) = 0)
    (hred_pos : ∀ x, s x > 0 → 1 ≤ n (red x))
    (hbase : ∀ x, s x = 0 → (Bq 12 (n x) : ℚ) ≤ (W0 x : ℚ))
    (htransfer : ∀ x, s x > 0 → (W0 x : ℚ) ≥ (W0 (red x) : ℚ) +
      ((Phi 12 (n x) - Phi 12 (n (red x)) : ℤ) : ℚ) +
      ((s x * (3 * s x + 1) : ℕ) : ℚ) / 2) :
    ∀ x, (Bq 12 (n x) : ℚ) ≤ (W0 x : ℚ) := by
  intro x
  by_cases hs : s x = 0
  · have hb := hbase x hs
    simpa using hb
  · have hspos : 0 < s x := Nat.pos_of_ne_zero hs
    have hredn := hred_n x hspos
    have hredz := hred_zero x hspos
    have hredp := hred_pos x hspos
    have hb := hbase (red x) hredz
    have hm := requiredMargin_nonpos_q12_n_le_6 hredp hspos (by have := hN x; omega)
    have htr := htransfer x hspos
    have hny : n x = n (red x) + s x := by omega
    unfold requiredMargin at hm
    rw [← hny] at hm
    push_cast at hb htr hm ⊢
    linarith

/-- Conditional all-profile assembly at q=11 up to `n ≤ 12`, assuming base
margins dominate the exact table `marginBound11`. -/
theorem assembly_to_12_q11
    {T : Type} (n s : T → ℕ) (red : T → T) (W0 : T → ℤ)
    (hN : ∀ x, n x ≤ 12)
    (hred_n : ∀ x, s x > 0 → n (red x) + s x = n x)
    (hred_zero : ∀ x, s x > 0 → s (red x) = 0)
    (hbase : ∀ x, s x = 0 → (Bq 11 (n x) : ℚ) + marginBound11 (n x) ≤ (W0 x : ℚ))
    (htransfer : ∀ x, s x > 0 → (W0 x : ℚ) ≥ (W0 (red x) : ℚ) +
      ((Phi 11 (n x) - Phi 11 (n (red x)) : ℤ) : ℚ) +
      ((s x * (3 * s x + 1) : ℕ) : ℚ) / 2) :
    ∀ x, (Bq 11 (n x) : ℚ) ≤ (W0 x : ℚ) := by
  apply assembly_of_base_margins 11 12 n s red W0 marginBound11 hN hred_n hred_zero
  · exact marginBound11_nonneg
  · exact hbase
  · intro nU p hp hn
    exact requiredMargin_le_marginBound11 (by omega) hp hn
  · exact htransfer

/-- Conditional all-profile assembly at q=12 up to `n ≤ 13`. -/
theorem assembly_to_13_q12
    {T : Type} (n s : T → ℕ) (red : T → T) (W0 : T → ℤ)
    (hN : ∀ x, n x ≤ 13)
    (hred_n : ∀ x, s x > 0 → n (red x) + s x = n x)
    (hred_zero : ∀ x, s x > 0 → s (red x) = 0)
    (hbase : ∀ x, s x = 0 → (Bq 12 (n x) : ℚ) + marginBound12 (n x) ≤ (W0 x : ℚ))
    (htransfer : ∀ x, s x > 0 → (W0 x : ℚ) ≥ (W0 (red x) : ℚ) +
      ((Phi 12 (n x) - Phi 12 (n (red x)) : ℤ) : ℚ) +
      ((s x * (3 * s x + 1) : ℕ) : ℚ) / 2) :
    ∀ x, (Bq 12 (n x) : ℚ) ≤ (W0 x : ℚ) := by
  apply assembly_of_base_margins 12 13 n s red W0 marginBound12 hN hred_n hred_zero
  · exact marginBound12_nonneg
  · exact hbase
  · intro nU p hp hn
    exact requiredMargin_le_marginBound12 (by omega) hp hn
  · exact htransfer

end Q1112
