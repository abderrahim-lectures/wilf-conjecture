import Mathlib

/-!
Arithmetic certificates for the `p_1 >= 2`, `p_4 = 0` depth-five bound.

The analytic part (band quotients, Eliahou's condensed Macaulay theorem and
the interval/counting caps) is proved in `results/depth5-phi5-general.md`.
This file checks the two rational identities (LOW/HIGH) and the finite
low-rho table exactly.
-/

namespace Depth5GeneralP1Ge2

/-- `K_n = C(n,4) + n(n-1)(n+7)/2`. -/
def K (n : ℚ) : ℚ :=
  n*(n-1)*(n-2)*(n-3)/24 + n*(n-1)*(n+7)/2

def Obj (n a b x y c d e f g h : ℚ) : ℚ :=
  (3*n-5)*a + (2*n-5)*(b+c) + (n-5)*(x+d+f) - 5*(y+e+g+h)

def T14 (k c f : ℚ) : ℚ := (k+2)*c - 4*f
def T15 (k f h : ℚ) : ℚ := (k+3)*f - 5*h
def T23 (k s a b c d : ℚ) : ℚ := (k+s+1)*(a+b) - 3*(c+d)
def T24 (k s c d f g : ℚ) : ℚ := (k+s+2)*(c+d) - 4*(f+g)
def T33 (n a b x c d e : ℚ) : ℚ := (n+1)*(a+b+x) - 3*(c+d+e)
def T2 (n a b x y : ℚ) : ℚ := n*(n-1)/2 - a - b - x - y
def T3 (n c d e : ℚ) : ℚ := (n+1)*n*(n-1)/6 - c - d - e

/-- The low-rho constant `ML` with free multiplier `mu` and `C4`. -/
def ML (n k s t mu c4 : ℚ) : ℚ :=
  K n - n*s - 2*n*t - 5*(n*(n-1)/2) - (2*n+5)/(n+1)*((n+1)*n*(n-1)/6)
    - (5 - 4*mu)*c4 + 2

def C4k (k s : ℚ) : ℚ :=
  (k+2)*(k+1)*k*(k-1)/24 + s*((k+1)*k*(k-1)/6)

/-- Exact LOW-rho identity of `results/depth5-phi5-general.md`. -/
theorem low_identity (n k s t a b x y c d e f g h rho z mu : ℚ) (hn : 3 ≤ n) :
    K n - n*s - 2*n*t + rho + Obj n a b x y c d e f g h =
      ML n k s t mu (C4k k s) + (rho - 2 - z)
      + (1/2)*T14 k c f + T15 k f h
      + (n/(n+1))*(T23 k s a b c d + T33 n a b x c d e)
      + mu*T24 k s c d f g + 5*T2 n a b x y
      + ((2*n+5)/(n+1))*T3 n c d e
      + (5 - 4*mu)*(C4k k s + z - f - g)
      + ( n*(2*n-(k+s)+1)/(n+1)*a
        + n*(n-(k+s))/(n+1)*b
        - (k*(n+1) + 2*mu*(n+1)*(k+s+2) - 4*n^2 - 8*n + 2)/(2*(n+1))*c
        + (n*(n+4) - mu*(k+s+2)*(n+1))/(n+1)*d
        + (n-k-1)*f + (1 - (5 - 4*mu))*z ) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  simp only [K, Obj, ML, C4k, T14, T15, T23, T24, T33, T2, T3]
  field_simp [hn1]
  ring

/-- Exact HIGH-rho identity of `results/depth5-phi5-general.md`. -/
theorem high_identity (n k s t a b x y c d e f g h rho p5 A B mu : ℚ)
    (hn : 3 ≤ n) :
    2*(K n - n*s - 2*n*t + rho + Obj n a b x y c d e f g h)
      - 2*rho + (n + (a+b+x+y+c+d+e+f+g+h)) =
      ( 2*K n + n - 2*n*s - 4*n*t
        - 9*(n*(n-1)/2) - 3*(n+3)/(n+1)*((n+1)*n*(n-1)/6)
        - (9 - 4*mu)*(k+s+2)*(k+s+1)*(k+s)*(k+s-1)/24 )
      + ( A*T14 k c f + B*T15 k f h
          + (2*n/(n+1))*(T23 k s a b c d + T33 n a b x c d e)
          + mu*T24 k s c d f g + 9*T2 n a b x y
          + (3*(n+3)/(n+1))*T3 n c d e
          + (9 - 4*mu)*((k+s+2)*(k+s+1)*(k+s)*(k+s-1)/24 - f - g) )
      + ( 2*n*(2*n-(k+s)+1)/(n+1)*a
        + 2*n*(n-(k+s))/(n+1)*b
        + (2*n - A*(k+2))*c
        + (2*n*(n+4) - mu*(n+1)*(k+s+2))/(n+1)*(c+d)
        + (2*n + 4*A - B*(k+3))*f
        + (5*B - 9)*h ) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  simp only [K, Obj, T14, T15, T23, T24, T33, T2, T3]
  field_simp [hn1]
  ring

/-- Exact rational value of `ML` at natural arguments `(n,k,s,t)` with the
project's choice `mu = min(5/4, n(n+4)/((n+1)(k+s+2)))`. -/
def MLq (n k s t : ℕ) : ℚ :=
  let N : ℚ := n
  let S : ℚ := s
  let T : ℚ := t
  let Kq : ℚ := N*(N-1)*(N-2)*(N-3)/24 + N*(N-1)*(N+7)/2
  let q : ℚ := (k:ℚ) + S
  let mu0 : ℚ := N*(N+4)/((N+1)*(q+2))
  let mu : ℚ := min (5/4) mu0
  let zeta : ℚ := 5 - 4*mu
  let C4 : ℚ :=
    ((k+2 : ℕ) : ℚ) * ((k+1 : ℕ) : ℚ) * (k : ℚ) * ((k-1 : ℕ) : ℚ) / 24
      + S * (((k+1 : ℕ) : ℚ) * (k : ℚ) * ((k-1 : ℕ) : ℚ) / 6)
  Kq - N*S - 2*N*T - 5*(N*(N-1)/2)
    - (2*N+5)/(N+1)*((N+1)*N*(N-1)/6) - zeta*C4 + 2

def excCode (n k s t : ℕ) : ℕ := n*1000 + k*100 + s*10 + t

def exceptions : List ℕ :=
  [excCode 3 2 0 1, excCode 3 2 1 0, excCode 4 2 0 2,
   excCode 4 2 1 1, excCode 5 2 0 3]

def finiteCheck : Bool :=
  (List.range 9).all (fun i =>
    let n := i + 3
    (List.range (n-1)).all (fun kk =>
      let k := kk + 2
      (List.range (n-k+1)).all (fun s =>
        let t := n - k - s
        if s + t == 0 then true
        else if exceptions.contains (excCode n k s t) then true
        else decide ((2 : ℚ) ≤ MLq n k s t))))

/-- Exact finite table: for `3 <= n <= 11`, every non-concentrated profile
with `p_1 >= 2` outside the five displayed exceptions has `ML >= 2`. -/
theorem finite_ML : finiteCheck = true := by native_decide

theorem exception_values :
    MLq 3 2 0 1 = 0 ∧ MLq 3 2 1 0 = 7/5 ∧ MLq 4 2 0 2 = -3 ∧
      MLq 4 2 1 1 = 1 ∧ MLq 5 2 0 3 = -3 := by
  native_decide

end Depth5GeneralP1Ge2
