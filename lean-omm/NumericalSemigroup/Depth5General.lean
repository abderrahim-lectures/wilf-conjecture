import Mathlib

/-!
Arithmetic certificates for the depth-five `p_1 = 1` theorem and the
refutation of the strong `W_0 - rho >= Phi_5(n)` form.

The analytic parts (the exact dimension count of the band quotients,
Eliahou's condensed Macaulay theorem, and the geometric bounds `e <= 2*rho`,
`g = 0` or `g <= 3*rho - 2*m`) are proved in the project notes; this file
checks the rational-arithmetic identities and their nonnegative slack
decompositions exactly, together with the profile-bonus inequalities.
-/

namespace Depth5General

/-- `C(n,4) + n(n-1)(n+5)/2`. -/
def H (n : ℚ) : ℚ :=
  n*(n-1)*(n-2)*(n-3)/24 + n*(n-1)*(n+5)/2

/-- The margin `W_0 - Phi_5(n)` in the `p_1 = 1` stratum notation. -/
def G (n z b u v d e g rho : ℚ) : ℚ :=
  H n - n*z + (2*n-5)*b + (n-5)*(u+d) - 5*(v+e+g) + rho

def T2 (n b u v : ℚ) : ℚ := n*(n-1)/2 - b - u - v

/-- The admissible triple-multiset cap `C(a+2,3) + z*C(a+1,2)`,
with `a = n - 1 - z`. -/
def C3 (n z : ℚ) : ℚ :=
  let a := n - 1 - z
  (a+2)*(a+1)*a/6 + z*(a+1)*a/2

def T3 (n z d e : ℚ) : ℚ := C3 n z - d - e

/-- The mixed triple surplus `B_3 - C_3 = z(z+1)(3n-1-2z)/6`. -/
def Q (n z : ℚ) : ℚ := z*(z+1)*(3*n-1-2*z)/6

def M23 (n b d : ℚ) : ℚ := (n+1)*b - 3*d
def M24 (n d g : ℚ) : ℚ := (n+2)*d - 4*g
def M33 (n b u d e : ℚ) : ℚ := (n+1)*(b+u) - 3*(d+e)

def lam0 (n : ℚ) : ℚ := 3*(n+3)/(2*(n+1))
def R0 (n : ℚ) : ℚ := n*(n-1)*(n-2)*(n-3)/24 + n*(n-1)*(n-3)/4

def lam1 (n : ℚ) : ℚ := (4*n+13)/(3*(n+1))
def R1 (n : ℚ) : ℚ :=
  n*(n-1)*(n-2)*(n-3)/24 + (5*n^3 - 12*n^2 + 19*n)/18

theorem low_identity (n z b u v d e rho : ℚ) (hn : 3 ≤ n) :
    G n z b u v d e 0 rho =
      R0 n - n*z + lam0 n * Q n z + n*b + (n - 1/2)*d
      + 5*T2 n b u v + lam0 n*T3 n z d e
      + (n/(n+1))*M33 n b u d e + (1/2)*(2*rho - e) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  simp only [G, H, R0, lam0, Q, T2, T3, C3, M33]
  field_simp [hn1]
  ring

theorem high_identity (n z b u v d e g rho p5 : ℚ) (hn : 3 ≤ n) :
    G n z b u v d e g rho =
      R1 n - n*z + lam1 n * Q n z + (n-2)/3*b + (2/3)*p5
      + (13/3)*T2 n b u v + lam1 n*T3 n z d e
      + (1/3)*(3*rho - 2*(n+b+u+v+d+e+g+p5) - g)
      + (2/3)*M23 n b d + M24 n d g + (n/(n+1))*M33 n b u d e := by
  have hn1 : n + 1 ≠ 0 := by linarith
  simp only [G, H, R1, lam1, Q, T2, T3, C3, M23, M24, M33]
  field_simp [hn1]
  ring

/-- Low-rho certificate: all slacks nonnegative gives `W_0 >= Phi_5(n)`. -/
theorem low_nonneg (n z b u v d e rho : ℚ)
    (hn : 3 ≤ n) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (he0 : 0 ≤ e) (hrho : 0 ≤ rho)
    (hT2 : 0 ≤ T2 n b u v) (hT3 : 0 ≤ T3 n z d e)
    (hM33 : 0 ≤ M33 n b u d e) (he : e ≤ 2*rho)
    (hbonus : n*z ≤ lam0 n * Q n z) :
    0 ≤ G n z b u v d e 0 rho := by
  have hR0 : 0 ≤ R0 n := by
    unfold R0
    have hn0 : 0 ≤ n := by linarith
    have h1n : 0 ≤ n - 1 := by linarith
    have h2n : 0 ≤ n - 2 := by linarith
    have h3n : 0 ≤ n - 3 := by linarith
    have h1 : 0 ≤ n*(n-1)*(n-2)*(n-3)/24 := by positivity
    have h2 : 0 ≤ n*(n-1)*(n-3)/4 := by positivity
    linarith
  have hQ : 0 ≤ lam0 n * Q n z - n*z := by linarith
  have hb' : 0 ≤ n*b := by positivity
  have hd' : 0 ≤ (n - 1/2)*d := by
    have : 0 ≤ n - 1/2 := by linarith
    positivity
  have hT2' : 0 ≤ 5*T2 n b u v := by positivity
  have hT3' : 0 ≤ lam0 n*T3 n z d e := by
    have hl : 0 ≤ lam0 n := by
      unfold lam0
      apply div_nonneg <;> nlinarith
    positivity
  have hM33' : 0 ≤ (n/(n+1))*M33 n b u d e := by
    have hl : 0 ≤ n/(n+1) := by positivity
    positivity
  have he' : 0 ≤ (1/2)*(2*rho - e) := by linarith
  rw [low_identity n z b u v d e rho hn]
  linarith

/-- High-rho certificate: all slacks nonnegative gives `W_0 > Phi_5(n)`. -/
theorem high_nonneg (n z b u v d e g rho p5 : ℚ)
    (hn : 3 ≤ n) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (he0 : 0 ≤ e) (hg : 0 ≤ g) (hrho : 0 ≤ rho)
    (hp5 : 0 ≤ p5)
    (hT2 : 0 ≤ T2 n b u v) (hT3 : 0 ≤ T3 n z d e)
    (hM23 : 0 ≤ M23 n b d) (hM24 : 0 ≤ M24 n d g)
    (hM33 : 0 ≤ M33 n b u d e)
    (hmg : g ≤ 3*rho - 2*(n+b+u+v+d+e+g+p5))
    (hbonus : n*z ≤ lam1 n * Q n z) :
    0 ≤ G n z b u v d e g rho := by
  have hR1 : 0 ≤ R1 n := by
    unfold R1
    have hn0 : 0 ≤ n := by linarith
    have h1n : 0 ≤ n - 1 := by linarith
    have h2n : 0 ≤ n - 2 := by linarith
    have h3n : 0 ≤ n - 3 := by linarith
    have hc : 0 ≤ n*(n-1)*(n-2)*(n-3)/24 := by positivity
    have hpoly : 0 ≤ 5*n^3 - 12*n^2 + 19*n := by
      have hu : 2 ≤ n - 1 := by linarith
      nlinarith [sq_nonneg (n-1), sq_nonneg (n-2)]
    have h2 : 0 ≤ (5*n^3 - 12*n^2 + 19*n)/18 := by positivity
    linarith
  have hQ : 0 ≤ lam1 n * Q n z - n*z := by linarith
  have hb' : 0 ≤ (n-2)/3*b := by
    have : 0 ≤ (n-2)/3 := by linarith
    positivity
  have hp5' : 0 ≤ (2/3)*p5 := by positivity
  have hT2' : 0 ≤ (13/3)*T2 n b u v := by positivity
  have hT3' : 0 ≤ lam1 n*T3 n z d e := by
    have hl : 0 ≤ lam1 n := by
      unfold lam1
      apply div_nonneg <;> nlinarith
    positivity
  have hmg' : 0 ≤ (1/3)*(3*rho - 2*(n+b+u+v+d+e+g+p5) - g) := by
    have : 0 ≤ 3*rho - 2*(n+b+u+v+d+e+g+p5) - g := by linarith
    positivity
  have hM23' : 0 ≤ (2/3)*M23 n b d := by positivity
  have hM24' : 0 ≤ M24 n d g := hM24
  have hM33' : 0 ≤ (n/(n+1))*M33 n b u d e := by
    have hl : 0 ≤ n/(n+1) := by positivity
    positivity
  rw [high_identity n z b u v d e g rho p5 hn]
  linarith

/-- Concavity identity behind the first profile-bonus inequality. -/
theorem bonus0_aux (n z : ℚ) (hn : 3 ≤ n) (hz : 1 ≤ z) (hzn : z ≤ n - 1) :
    0 ≤ lam0 n * Q n z - n*z := by
  have hn2 : 0 < n - 2 := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hn0 : 0 ≤ n := by linarith
  have h1n : 0 ≤ n - 1 := by linarith
  have hg1 : 0 ≤ 2*(n^2 + 4*n - 9) := by nlinarith
  have hgn1 : 0 ≤ n*(n-1)*(n+1) := by positivity
  have hz1 : 0 ≤ z - 1 := by linarith
  have hzn0 : 0 ≤ n - 1 - z := by linarith
  have hid : (n-2)*((n+3)*(z+1)*(3*n-1-2*z) - 4*n*(n+1)) =
      (n-1-z)*(2*(n^2 + 4*n - 9)) + (z-1)*(n*(n-1)*(n+1))
        + 2*(n+3)*(z-1)*(n-1-z)*(n-2) := by ring
  have hg : 0 ≤ (n+3)*(z+1)*(3*n-1-2*z) - 4*n*(n+1) := by
    have hsum : 0 ≤ (n-1-z)*(2*(n^2 + 4*n - 9)) + (z-1)*(n*(n-1)*(n+1))
        + 2*(n+3)*(z-1)*(n-1-z)*(n-2) := by positivity
    rw [← hid] at hsum
    exact nonneg_of_mul_nonneg_right hsum (by linarith)
  have hdiff : lam0 n * Q n z - n*z =
      z*((n+3)*(z+1)*(3*n-1-2*z) - 4*n*(n+1))/(4*(n+1)) := by
    unfold lam0 Q
    have hn1 : n + 1 ≠ 0 := by linarith
    field_simp [hn1]
    ring
  rw [hdiff]
  apply div_nonneg
  · exact mul_nonneg hz0 hg
  · positivity

/-- Concavity identity behind the second profile-bonus inequality. -/
theorem bonus1_aux (n z : ℚ) (hn : 3 ≤ n) (hz : 1 ≤ z) (hzn : z ≤ n - 1) :
    0 ≤ lam1 n * Q n z - n*z := by
  have hn2 : 0 < n - 2 := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hg1 : 0 ≤ 6*(n^2 + 6*n - 13) := by nlinarith
  have h4n : 0 ≤ 4*n - 5 := by linarith
  have hgn1 : 0 ≤ n*(n+1)*(4*n-5) := by positivity
  have hz1 : 0 ≤ z - 1 := by linarith
  have hzn0 : 0 ≤ n - 1 - z := by linarith
  have hid : (n-2)*((4*n+13)*(z+1)*(3*n-1-2*z) - 18*n*(n+1)) =
      (n-1-z)*(6*(n^2 + 6*n - 13)) + (z-1)*(n*(n+1)*(4*n-5))
        + 2*(4*n+13)*(z-1)*(n-1-z)*(n-2) := by ring
  have hg : 0 ≤ (4*n+13)*(z+1)*(3*n-1-2*z) - 18*n*(n+1) := by
    have hsum : 0 ≤ (n-1-z)*(6*(n^2 + 6*n - 13)) + (z-1)*(n*(n+1)*(4*n-5))
        + 2*(4*n+13)*(z-1)*(n-1-z)*(n-2) := by positivity
    rw [← hid] at hsum
    exact nonneg_of_mul_nonneg_right hsum (by linarith)
  have hdiff : lam1 n * Q n z - n*z =
      z*((4*n+13)*(z+1)*(3*n-1-2*z) - 18*n*(n+1))/(18*(n+1)) := by
    unfold lam1 Q
    have hn1 : n + 1 ≠ 0 := by linarith
    field_simp [hn1]
    ring
  rw [hdiff]
  apply div_nonneg
  · exact mul_nonneg hz0 hg
  · positivity

end Depth5General
