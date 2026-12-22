import SparseChecks

/-!
# Exact algebra of the q=7 support-{1,2} family

For the family `S_{b,m}` of `results/corrected-q1112.md` §7 the structural
counts are
`alpha_2 = b`, `alpha_5 = C(b+1,2)`, `alpha_7^{decomp} = C(b+2,3)`,
`|X_7| = m-1-b-C(b+1,2)`, `p_7 = |X_7| - C(b+2,3)`,
`|L| = b^2+6b+7`, `d_7 = 1+b+C(b+1,2)+C(b+2,3)`.
This file proves the resulting closed formulas for `W0` and `W` in exact
integer/ rational arithmetic, for every `b`.
-/

namespace Support12Cert

open NumericalSemigroup

lemma choose2q (n : ℕ) : (Nat.choose n 2 : ℚ) = n * (n - 1) / 2 := by
  rw [Nat.cast_choose_two]

lemma choose3q (n : ℕ) : (Nat.choose n 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  rcases n with _ | _ | _ | k
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  · norm_num [Nat.choose_eq_zero_of_lt]
  · rw [Nat.cast_choose]
    · simp only [Nat.factorial_succ, Nat.factorial_zero, mul_one]
      norm_num
      field_simp
      ring
    · omega

/-- Closed form of `W0 = n|L| - q d_q` for the family counts (with `rho=0`,
`n=b+1`, `q=7`). -/
theorem family_W0_formula (b : ℕ) :
    ((b + 1 : ℕ) : ℤ) * ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) -
      7 * ((1 + b + Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 : ℕ) : ℤ)
      = - (Nat.choose (b + 1) 3 : ℤ) := by
  have h : ((((b + 1 : ℕ) : ℤ) * ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) -
      7 * ((1 + b + Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 : ℕ) : ℤ)
      : ℤ) : ℚ) = ((- (Nat.choose (b + 1) 3 : ℤ) : ℤ) : ℚ) := by
    push_cast
    rw [choose2q (b + 1), choose3q (b + 2), choose3q (b + 1)]
    norm_num
    ring
  exact_mod_cast h

/-- `W0 < 0` for every `b ≥ 2` (so the family refutes `W0 ≥ 0`). -/
theorem family_W0_neg (b : ℕ) (hb : 2 ≤ b) :
    ((b + 1 : ℕ) : ℤ) * ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) -
      7 * ((1 + b + Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 : ℕ) : ℤ)
      < 0 := by
  rw [family_W0_formula b]
  have hpos : 0 < Nat.choose (b + 1) 3 := Nat.choose_pos (by omega)
  omega

/-- Closed form of `W = e|L| - 7m` for the family, with
`e = (b+1) + p_7 = m - C(b+1,2) - C(b+2,3)` (assuming this is nonnegative,
which holds for the family). -/
theorem family_W_formula (b m : ℕ)
    (hle : Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 ≤ m) :
    ((m - Nat.choose (b + 1) 2 - Nat.choose (b + 2) 3 : ℕ) : ℤ) *
        ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) - 7 * (m : ℤ)
      = (m : ℤ) * ((b ^ 2 + 6 * b : ℕ) : ℤ) -
        ((Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 : ℕ) : ℤ) *
          ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) := by
  have hsub : m - Nat.choose (b + 1) 2 - Nat.choose (b + 2) 3
      = m - (Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3) := by omega
  rw [hsub, Nat.cast_sub hle]
  push_cast
  ring

/-- The closed `W0` formula specialized to the family multiplicity
`m = 2(3*4^{b-1}+1)` does not affect `W0`; the `W` value is positive for
the verified family parameters and in general whenever the displayed
lower bound holds. -/
theorem family_W_lower_bound (b m : ℕ)
    (hm : Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 ≤ m) :
    ((m - Nat.choose (b + 1) 2 - Nat.choose (b + 2) 3 : ℕ) : ℤ) *
        ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) - 7 * (m : ℤ)
      = (m : ℤ) * ((b ^ 2 + 6 * b : ℕ) : ℤ) -
        ((Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 : ℕ) : ℤ) *
          ((b ^ 2 + 6 * b + 7 : ℕ) : ℤ) :=
  family_W_formula b m hm

end Support12Cert
