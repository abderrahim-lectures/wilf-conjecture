import Mathlib

/-!
Axioms-first arithmetic audit for the depth-five Phi_5 problem.
These theorems make no numerical-semigroup axioms: the semigroup identities
needed as hypotheses are stated explicitly.  Exact examples are checked in
`FamilyCert.lean` and independently in `b4_family.py`.
-/

namespace Depth5Audit

/-- Phi_5 with the denominator cleared. -/
def Phi24 (n : ℤ) : ℤ := -n*(n-1)*(n^2+7*n-6)

lemma Phi24_eq (n : ℤ) :
    Phi24 n = -(n*(n-1)*(n-2)*(n-3)) - 12*n*(n-1)^2 := by
  simp only [Phi24]
  ring

/-- The exact q=5 expansion follows from Eliahou's two displayed identities. -/
theorem general_expansion
    (n ell dq rho a0 a1 a2 a3 a4 a5 : ℤ)
    (h0 : a0 = 1)
    (hdq : dq = a0+a1+a2+a3+a4+a5)
    (hell : ell = 5*a0+4*a1+3*a2+2*a3+a4) :
    n*ell-5*dq+rho-rho =
      5*(n-1)+(4*n-5)*a1+(3*n-5)*a2+(2*n-5)*a3+(n-5)*a4-5*a5 := by
  rw [hdq, hell, h0]
  ring

/-- Concentrated specialization, using alpha_1=n-1. -/
theorem concentrated_expansion
    (n a2 a3 a4 a5 : ℤ) :
    5*(n-1)+(4*n-5)*(n-1)+(3*n-5)*a2+(2*n-5)*a3+(n-5)*a4-5*a5 =
      4*n*(n-1)+(3*n-5)*a2+(2*n-5)*a3+(n-5)*a4-5*a5 := by
  ring

/-- Boolean band counts suffice for the n=2 concentrated target. -/
theorem n2_concentrated_arithmetic (a2 a3 a4 a5 : ℤ)
    (h20 : 0 ≤ a2) (h21 : a2 ≤ 1)
    (h30 : 0 ≤ a3) (h31 : a3 ≤ 1)
    (h40 : 0 ≤ a4) (h41 : a4 ≤ 1)
    (h50 : 0 ≤ a5) (h51 : a5 ≤ 1) :
    -1 ≤ 8+a2-a3-3*a4-5*a5 := by
  omega

/-- Arithmetic used when the second non-multiplicity primitive lies in I_2.
The two geometric implications are proved in `small-n.md`. -/
theorem n2_band2_arithmetic (rho a3 a4 a5 : ℤ)
    (hr : 0 ≤ rho)
    (h30 : 0 ≤ a3) (h31 : a3 ≤ 1)
    (h40 : 0 ≤ a4) (h41 : a4 ≤ 1)
    (h50 : 0 ≤ a5) (h51 : a5 ≤ 1)
    (h45 : a4 = 1 → a5 = 1 → 1 ≤ rho)
    (h345 : a3 = 1 → a4 = 1 → a5 = 1 → 2 ≤ rho) :
    -1 ≤ 6+rho-a3-3*a4-5*a5 := by
  omega

/-- Arithmetic used when the second primitive lies in I_3. -/
theorem n2_band3_arithmetic (rho a5 : ℤ)
    (hr : 0 ≤ rho) (h50 : 0 ≤ a5) (h51 : a5 ≤ 1) :
    -1 ≤ 4+rho-5*a5 := by
  omega

/-- Substituting the shifted-B_4 strata gives exactly Phi_5, with denominator
cleared by 24.  Here a3=C(n,2), a4=C(n+1,3), a5=C(n+2,4). -/
theorem shifted_b4_value (n : ℚ) :
    24 * (4*n*(n-1)
      + (2*n-5)*(n*(n-1)/2)
      + (n-5)*((n+1)*n*(n-1)/6)
      - 5*((n+2)*(n+1)*n*(n-1)/24)) =
      -n*(n-1)*(n^2+7*n-6) := by
  ring

end Depth5Audit

#print axioms Depth5Audit.Phi24_eq
#print axioms Depth5Audit.general_expansion
#print axioms Depth5Audit.n2_concentrated_arithmetic
#print axioms Depth5Audit.n2_band2_arithmetic
#print axioms Depth5Audit.n2_band3_arithmetic
#print axioms Depth5Audit.shifted_b4_value
