import Mathlib

/-! Arithmetic behind the n=2 compression proof.  We use integers so that
subtraction in the interval endpoints needs no side conditions. -/
section
variable (m a rho c : ℤ)

/-- If 5a is Apery in I5, then the preceding multiples lie in I2,I3,I4.
Apery heredity is a separate one-line semigroup argument in proof.md; this
theorem certifies all interval inequalities. -/
theorem n2_top5_levels
    (hrho0 : 0 ≤ rho) (hma : m < a)
    (hc : c = 5*m-rho) (hlo : c ≤ 5*a) (hhi : 5*a < c+m) :
    (2*m-rho ≤ 2*a ∧ 2*a < 3*m-rho) ∧
    (3*m-rho ≤ 3*a ∧ 3*a < 4*m-rho) ∧
    (4*m-rho ≤ 4*a ∧ 4*a < 5*m-rho) := by
  subst c
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- If 3a has reached I5 then 4a is beyond the Apery range. -/
theorem n2_top3_four_out
    (hma : m < a)
    (hc : c = 5*m-rho) (hlo : c ≤ 3*a) : c+m < 4*a := by
  subst c
  omega

/-- The three residual subcases used in the n=2 argument. -/
theorem n2_residual_top5 (e2 e3 e4 e5 : ℤ)
    (h2 : e2 = 2) (h3 : e3 = 2) (h4 : e4 = 2) (h5 : e5 = -5) :
    0 ≤ e2+e3+e4+e5 := by omega

theorem n2_residual_top3 (e2 e3 e4 e5 : ℤ)
    (h2 : 0 ≤ e2) (h3 : e3 = -2) (h4 : e4 = 5) (h5 : e5 = 0) :
    0 ≤ e2+e3+e4+e5 := by omega

theorem n2_residual_plain (e2 e3 e4 e5 : ℤ)
    (h2 : 0 ≤ e2) (h3 : 0 ≤ e3) (h4 : 0 ≤ e4) (h5 : e5 = 0) :
    0 ≤ e2+e3+e4+e5 := by omega

/-- Phi_5(2)=-1, written as an exact integer arithmetic check. -/
theorem phi5_two : -(2*(2-1)*(2-1))/2 = -1 := by norm_num

end
