import Mathlib

/-!
# Arithmetic certificates for the proof of Eliahou–Fromentin Conjecture 4.2 at q = 4

These lemmas machine-check the polynomial identities and inequalities used in
`research/general-q4/proof.md` (the central case `(p1,p2,0)`, `p1 ≥ 2`, `p2 ≥ 1`,
and the final case analysis).  All variables are integers; binomial coefficients
`C(n,3)` are cleared by multiplying identities by 6.
-/

namespace GeneralQ4

/-- `6 * binom(n,3)` as a polynomial. -/
def sixC3 (n : ℤ) : ℤ := n * (n - 1) * (n - 2)

/-- `6 * R_n = 6 * (3 n(n-1) + binom(n,3))`. -/
def sixR (n : ℤ) : ℤ := 18 * n * (n - 1) + sixC3 n

/-- Central-case direct and slack identity, cleared by 6. -/
theorem slack_identity_cleared (p1 p2 a u r b2 b3 b4 ov3 o rho : ℤ) :
    let n := p1 + p2
    let h := a + u
    let h3 := r + b3 + ov3 + o
    let alpha4 := b2 + b3 + b4
    let S2 := sixR n + 6 * (n - 4) * h - 24 * h3
    let S3 := 6 * p1 * (a + r) - 24 * b4
    let W := 6 * rho + sixR n - 6 * n * p2 + 6 * (2 * n - 4) * a
             + 6 * (n - 4) * (u + r) - 24 * alpha4
    let G := S2 + S3 + 6 * p2 * (a + r) + 24 * ov3 + 24 * o
             - 6 * n * p2 - 24 * b2
    W = 6 * rho + G := by
  intro n h h3 alpha4 S2 S3 W G
  subst n h h3 alpha4 S2 S3 W G
  simp only [sixR, sixC3]
  ring

/-- The expansion `H = m + 2 G`, cleared by 6. -/
theorem H_identity_cleared (p1 p2 a u r b2 b3 b4 p4 : ℤ) :
    let n := p1 + p2
    let h := a + u
    let alpha4 := b2 + b3 + b4
    let m := n + h + r + alpha4 + p4
    let G := sixR n - 6 * n * p2 + 6 * (2 * n - 4) * a
             + 6 * (n - 4) * (u + r) - 24 * alpha4
    let H := 6 * m + 2 * G
    H = 2 * sixR n + 6 * n - 12 * n * p2 + 6 * p4 + 12 * n * a
        + 6 * (2 * n - 7) * (h + r) - 42 * alpha4 := by
  intro n h alpha4 m G H
  subst n h alpha4 m G H
  simp only [sixR, sixC3]
  ring

/-- The representation-count polynomial identity for `K2 + K3 - n p2`,
cleared by 6:
`3 (p1-1) p2 (p2+1) + (p2+2)(p2+1)p2 - 6(p1+p2)p2
 = p2 (3 p1(p2-1) - 3(p2+1) + (p2-1)(p2-2))`. -/
theorem K_identity_cleared (p1 p2 : ℤ) :
    3 * (p1 - 1) * p2 * (p2 + 1) + (p2 + 2) * (p2 + 1) * p2
        - 6 * (p1 + p2) * p2
      = p2 * (3 * p1 * (p2 - 1) - 3 * (p2 + 1) + (p2 - 1) * (p2 - 2)) := by
  ring

/-- `6 D = 6 (R_n - 4 C(n,2)) = (n+4) n (n-1)`. -/
theorem D_cleared (n : ℤ) :
    sixR n - 12 * n * (n - 1) = (n + 4) * n * (n - 1) := by
  simp only [sixR, sixC3]
  ring

/-- Case 2 polynomial: `6 (C(n+2,3) - 2 n (n-2)) = n (n^2 - 9 n + 26)`. -/
theorem case2_polynomial (n : ℤ) :
    (n + 2) * (n + 1) * n - 12 * n * (n - 2) = n * (n ^ 2 - 9 * n + 26) := by
  ring

/-- The quadratic `n^2 - 9n + 26` is positive. -/
theorem case2_quadratic_pos (n : ℤ) : 0 < n ^ 2 - 9 * n + 26 := by
  nlinarith [sq_nonneg (2 * n - 9)]

/-- For `p2 = 1`, the lower bound is `(n+4)/(n+1) - 2 > -1`. -/
theorem case1_p2_one (n : ℚ) (hn : 3 ≤ n) :
    -1 < (n + 4) / (n + 1) - 2 := by
  have hpos : (0 : ℚ) < n + 1 := by linarith
  have h : (n + 4) / (n + 1) - 2 = -(n - 2) / (n + 1) := by
    field_simp
    ring
  rw [h, lt_div_iff₀ hpos]
  linarith

/-- For `p2 = 2`, `K2 + K3 - n p2 = p1 - 3`. -/
theorem case1_p2_two (p1 : ℤ) :
    3 * (p1 - 1) + 4 - 2 * (p1 + 2) = p1 - 3 := by
  ring

/-- At `p1 = p2 = 2`, the lower bound `K2 + (8/5) K3 - n p2` equals `7/5`. -/
theorem case1_p1p2_two : (3 : ℚ) + (8 / 5 : ℚ) * 4 - 8 = 7 / 5 := by
  norm_num

/-- Positivity of the Case 1 lower bound for `p2 ≥ 3` follows from the
displayed polynomial expression: for `p1 ≥ 2` and `p2 ≥ 3`, both summands are
nonnegative. -/
theorem case1_p2_ge_three (p1 p2 : ℤ) (hp1 : 2 ≤ p1) (hp2 : 3 ≤ p2) :
    0 ≤ p2 * (3 * p1 * (p2 - 1) - 3 * (p2 + 1) + (p2 - 1) * (p2 - 2)) := by
  have h1 : 0 ≤ p1 * (p2 - 1) - p2 - 1 := by nlinarith
  have h2 : 0 ≤ (p2 - 1) * (p2 - 2) := by nlinarith
  have h3 : 0 ≤ p2 := by linarith
  -- rewrite the bracket as 3*(p1*(p2-1)-p2-1) + (p2-1)*(p2-2)
  have hbr : 3 * p1 * (p2 - 1) - 3 * (p2 + 1) + (p2 - 1) * (p2 - 2)
      = 3 * (p1 * (p2 - 1) - p2 - 1) + (p2 - 1) * (p2 - 2) := by ring
  rw [hbr]
  positivity


/-- Section 4 identity `(eq:p1eq1)`, cleared by 6:
`rho + R_n + (n-4)u - 4w - n a - 2 n b - 4 b2 + 4 o`
equals the expanded form with `n = a+b+1`, `s = a+b` and `alpha3 = u+b`. -/
theorem p1eq1_identity_cleared (a b u w b2 o rho : ℤ) :
    6 * rho + sixR (a + b + 1)
        + 6 * ((a + b - 3) * u - 4 * w - (a + b + 1) * a
            - 2 * (a + b + 1) * b - 4 * b2 + 4 * o)
      = 6 * rho + sixC3 (a + b + 1) + 24 * (a + b)
          + 6 * (2 * (a + b + 1) - 4) * a
          + 6 * (a + b - 3) * (u + b) - 24 * (b2 + w - o) := by
  simp only [sixR, sixC3]
  ring

/-- Section 4.1 identity for the subcase `w = 0`, cleared by 6:
`R_n - n a - 2 n b - 4(Q + P) = C(n,3) + b(b+1-a)` with
`n = a+b+1`, `2Q = a(a+1)`, `P = ab`. -/
theorem wzero_identity_cleared (a b : ℤ) :
    sixR (a + b + 1) - 6 * (a + b + 1) * a - 12 * (a + b + 1) * b
        - 12 * (a * (a + 1)) - 24 * (a * b)
      = sixC3 (a + b + 1) + 6 * b * (b + 1 - a) := by
  simp only [sixR, sixC3]
  ring

/-- Section 4.2 identity `12(K3 - Q)`, cleared by 12:
with `n = a+b+1`, `s = a+b`, `2Q = a(a+1)`, `P = ab`. -/
theorem K3Q_identity_cleared (a b : ℤ) :
    2 * sixR (a + b + 1) - 27 * (a * (a + 1)) - 42 * (a * b)
        + 6 * (1 + (a + b)) - 12 * (a + b + 1) * a - 24 * (a + b + 1) * b
      = a * (a - 1) * (2 * a - 1) + 6 * a * b * (a - 1) + 6 * a * b ^ 2
        + 2 * b ^ 3 + 12 * b ^ 2 + 16 * b + 6 := by
  simp only [sixR, sixC3]
  ring

/-- The derivation of `S_2' >= 0` from (6.5), (6.6) and
`R_n = (n+16) n(n-1)/6`, cleared by 6. -/
theorem S2_nonneg_cleared (n h h3 : ℤ) (hn : 3 ≤ n) (_hh : 0 ≤ h)
    (hU : 2 * h ≤ n * (n - 1)) (h6 : 3 * h3 ≤ (n + 1) * h) :
    0 ≤ sixR n + 6 * (n - 4) * h - 24 * h3 := by
  have h24 : 24 * h3 ≤ 8 * (n + 1) * h := by linarith
  have hfac : sixR n + 6 * (n - 4) * h - 24 * h3
      ≥ sixR n + 6 * (n - 4) * h - 8 * (n + 1) * h := by linarith
  have hrew : sixR n + 6 * (n - 4) * h - 8 * (n + 1) * h
      = (n + 16) * (n * (n - 1) - 2 * h) + (sixR n - n * (n - 1) * (n + 16)) := by
    ring
  have hzero : sixR n - n * (n - 1) * (n + 16) = 0 := by
    simp only [sixR, sixC3]
    ring
  have hnon : 0 ≤ (n + 16) * (n * (n - 1) - 2 * h) := by
    have h1 : 0 ≤ n + 16 := by linarith
    have h2 : 0 ≤ n * (n - 1) - 2 * h := by linarith
    positivity
  rw [hrew, hzero, add_zero] at hfac
  linarith

end GeneralQ4
