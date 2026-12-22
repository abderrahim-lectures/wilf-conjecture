import Mathlib

/-- The exact sparse-deficit form of the Wilf number. -/
theorem wilf_deficit_identity (m D q delta rho : Int) :
    (m - D) * (q + delta) - (q * m - rho) =
      m * delta + rho - D * (q + delta) := by
  ring

/-- Nonnegativity follows from the pair bound and the tabulated margin. -/
theorem sparse_wilf_nonneg (m D q delta rho p : Int)
    (hD : D <= p) (hrho : 0 <= rho) (hL : 0 <= q + delta)
    (hmargin : 0 <= m * delta - p * (q + delta)) :
    0 <= (m - D) * (q + delta) - (q * m - rho) := by
  rw [wilf_deficit_identity]
  have hmul : D * (q + delta) <= p * (q + delta) :=
    mul_le_mul_of_nonneg_right hD hL
  linarith

/-- The last-strip correction identity, written with `p+d=m`. -/
theorem last_strip_identity (n ell q d rho p m : Int) (hpd : p + d = m) :
    n * ell - q * d + rho + p * (ell - q) =
      (n + p) * ell - (q * m - rho) := by
  rw [← hpd]
  ring

/-- A lower bound on `p` can be inserted into the positive correction. -/
theorem correction_bound (w0 p m B ell q : Int)
    (hell : 0 <= ell - q) (hp : m - B <= p) :
    w0 + (m - B) * (ell - q) <= w0 + p * (ell - q) := by
  simpa [add_comm] using
    (add_le_add_left (mul_le_mul_of_nonneg_right hp hell) w0)
