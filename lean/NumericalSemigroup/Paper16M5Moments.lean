import Mathlib

open scoped BigOperators
open PowerSeries

namespace Paper16.Moments

/-- The coefficient sequence `c`, regarded as a formal power series. -/
noncomputable def coeffSeries (c : ℕ → ℤ) : ℤ⟦X⟧ := PowerSeries.mk c

/-- The denominator `1 + t * Σ c_j t^j` in the moment generating function. -/
noncomputable def momentDenominator (c : ℕ → ℤ) : ℤ⟦X⟧ := 1 + PowerSeries.X * coeffSeries c

/-- `M(1+t) = -t / (1 + t * Σ c_j t^j)`, over the integers. -/
noncomputable def momentSeries (c : ℕ → ℤ) : ℤ⟦X⟧ :=
  -PowerSeries.X * PowerSeries.invOfUnit (momentDenominator c) 1

/-- The Möbius moments associated with a gap-moment sequence `c`. -/
noncomputable def tau (c : ℕ → ℤ) (k : ℕ) : ℤ := PowerSeries.coeff k (momentSeries c)

lemma constantCoeff_momentDenominator (c : ℕ → ℤ) :
    PowerSeries.constantCoeff (momentDenominator c) = 1 := by
  simp [momentDenominator]

lemma momentDenominator_mul_momentSeries (c : ℕ → ℤ) :
    momentDenominator c * momentSeries c = -PowerSeries.X := by
  rw [momentSeries, ← mul_assoc, mul_comm (momentDenominator c) (-PowerSeries.X),
    mul_assoc, PowerSeries.mul_invOfUnit _ _ (constantCoeff_momentDenominator c), mul_one]

lemma coeff_momentDenominator_zero (c : ℕ → ℤ) :
    PowerSeries.coeff 0 (momentDenominator c) = 1 := by
  simp [momentDenominator]

lemma coeff_momentDenominator_succ (c : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (momentDenominator c) = c n := by
  simp [momentDenominator, coeffSeries]

lemma tau_zero (c : ℕ → ℤ) : tau c 0 = 0 := by
  simp [tau, momentSeries]

/-- The coefficient recurrence encoded by `(1 + t C(t)) M(t) = -t`. -/
lemma tau_recurrence (c : ℕ → ℤ) (n : ℕ) :
    tau c (n + 1) + ∑ j ∈ Finset.range n, c j * tau c (n - j) =
      if n = 0 then -1 else 0 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (momentDenominator_mul_momentSeries c)
  rw [momentDenominator, add_mul, one_mul, mul_assoc] at h
  simp only [map_add, map_neg, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X] at h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeffSeries, PowerSeries.coeff_mk] at h
  rw [Finset.sum_range_succ] at h
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Nat.sub_self] at h
  change tau c (n + 1) + (∑ j ∈ Finset.range n, c j * tau c (n - j) + c n * tau c 0) = _ at h
  rw [tau_zero, mul_zero, add_zero] at h
  by_cases hn : n = 0 <;> simp [hn] at h ⊢ <;> exact h


/-- `thm:momentlow`, first moment. -/
lemma tau_one (c : ℕ → ℤ) : tau c 1 = -1 := by
  have h := tau_recurrence c 0
  norm_num at h
  exact h

/-- `thm:momentlow`, second moment. -/
lemma tau_two (c : ℕ → ℤ) : tau c 2 = c 0 := by
  have h := tau_recurrence c 1
  norm_num [Finset.sum_range_succ, tau_one] at h
  linear_combination h

/-- `thm:momentlow`, third moment. -/
lemma tau_three (c : ℕ → ℤ) : tau c 3 = c 1 - (c 0) ^ 2 := by
  have h := tau_recurrence c 2
  norm_num [Finset.sum_range_succ, tau_one, tau_two] at h
  linear_combination h

/-- `thm:momentlow`, fourth moment. -/
lemma tau_four (c : ℕ → ℤ) :
    tau c 4 = c 2 - 2 * c 0 * c 1 + (c 0) ^ 3 := by
  have h := tau_recurrence c 3
  norm_num [Finset.sum_range_succ, tau_one, tau_two, tau_three] at h
  linear_combination h

/-- `thm:momentlow`, fifth moment. -/
lemma tau_five (c : ℕ → ℤ) :
    tau c 5 = c 3 - 2 * c 0 * c 2 - (c 1) ^ 2 +
      3 * (c 0) ^ 2 * c 1 - (c 0) ^ 4 := by
  have h := tau_recurrence c 4
  norm_num [Finset.sum_range_succ, tau_one, tau_two, tau_three, tau_four] at h
  linear_combination h


/-- Binomial moments of a finite set of natural numbers. -/
noncomputable def binomialMoment (v : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ w ∈ v, (w.choose j : ℤ)

@[simp] lemma binomialMoment_zero (v : Finset ℕ) :
    binomialMoment v 0 = v.card := by
  simp [binomialMoment]

/-- The binomial theorem, packaged as the coefficient series of a finite set. -/
lemma coeffSeries_binomialMoment (v : Finset ℕ) :
    coeffSeries (binomialMoment v) = ∑ w ∈ v, (1 + PowerSeries.X : ℤ⟦X⟧) ^ w := by
  ext j
  simp only [coeffSeries, binomialMoment, PowerSeries.coeff_mk, map_sum]
  have h (w : ℕ) :
      (1 + PowerSeries.X : ℤ⟦X⟧) ^ w =
        (((1 + Polynomial.X) ^ w : Polynomial ℤ) : ℤ⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  simp_rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- `lem:momentrecur`.  The sole analytic input is the Hilbert-product identity
`A(1+t) M(1+t) = 1-(1+t)^m`; all coefficient manipulations are proved here. -/
lemma apery_moment_recurrence (c s : ℕ → ℤ) (m k : ℕ)
    (hAM : coeffSeries s * momentSeries c =
      1 - (1 + PowerSeries.X : ℤ⟦X⟧) ^ m)
    (hs : s 0 = m) (hk : 1 ≤ k) :
    m * tau c k + ∑ j ∈ Finset.Ico 1 k, s j * tau c (k - j) =
      -(m.choose k : ℤ) := by
  have hp : (1 + PowerSeries.X : ℤ⟦X⟧) ^ m =
      (((1 + Polynomial.X) ^ m : Polynomial ℤ) : ℤ⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  have h := congrArg (PowerSeries.coeff k) hAM
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeffSeries, PowerSeries.coeff_mk] at h
  change (∑ j ∈ Finset.range (k + 1), s j * tau c (k - j)) = _ at h
  rw [hp, map_sub, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow] at h
  have hk0 : k ≠ 0 := by omega
  rw [PowerSeries.coeff_one, if_neg hk0] at h
  simp only [zero_sub] at h
  rw [Finset.sum_range_succ, Nat.sub_self, tau_zero, mul_zero, add_zero,
    Finset.sum_range_eq_add_Ico _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)] at h
  simpa [hs] using h

end Paper16.Moments
