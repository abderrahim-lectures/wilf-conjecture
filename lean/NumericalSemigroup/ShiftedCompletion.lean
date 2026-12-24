import Mathlib

/-!
# Exact arithmetic for completion on the shifted family

The first theorem is the algebraic core of a proof that every numerical
semigroup in the general shifted family has Wilf number at least two.  The
semigroup identities are recorded separately in `report.md`; this file proves
all subsequent inequalities in exact rational arithmetic.  No `sorry`, `admit`,
or floating-point computation is used.  The general theorems introduce no new
axioms; the separate finite test uses Lean's `native_decide` trust primitive.
-/

namespace ShiftedCompletion

/-- Twice the minimal possible left count, divided by two. -/
def L0 (q : ℚ) : ℚ := (q^2 - q + 4) / 2

/-- Coefficient of `m` after removing the conductor. -/
def U (q : ℚ) : ℚ := L0 q - q + 1

/-- Coefficient of `D` in the crude sumset-count upper bound. -/
def B (q : ℚ) : ℚ := q * (q - 1) / 2 - 1

/-- Coefficient of the slack in `K`. -/
def A (q : ℚ) : ℚ := (q - 1) * U q - 2

/-- Coefficient of `D` after inserting the least admissible `K`. -/
def C (q : ℚ) : ℚ := (q - 2) * A q + (q - 1) * U q - B q * L0 q

/-- Exact `rB`-interval upper bound, omitting the degree-one term. -/
def sumMax (q D : ℚ) : ℚ := B q * D + q - 2

/-- Least integer parameter `K` allowed by the shifted construction. -/
def Kmin (q D : ℚ) : ℚ := (q - 2) * D + 1

/-- Least integer parameter `m` for a given `K,D`. -/
def mmin (q K D : ℚ) : ℚ := (q - 1) * (K + D) + 1

lemma U_eq (q : ℚ) : U q = (q^2 - 3*q + 6) / 2 := by
  simp only [U, L0]
  ring

lemma U_nonneg {q : ℚ} (hq : 4 ≤ q) : 0 ≤ U q := by
  rw [U_eq]
  have h : 0 ≤ q^2 - 3*q + 6 := by nlinarith [sq_nonneg (q - 2)]
  linarith

lemma L0_nonneg {q : ℚ} (hq : 4 ≤ q) : 0 ≤ L0 q := by
  simp only [L0]
  have h : 0 ≤ q^2 - q + 4 := by nlinarith [sq_nonneg (q - 1)]
  linarith

lemma A_eq (q : ℚ) : A q = (q - 2) * (q^2 - 2*q + 5) / 2 := by
  simp only [A, U_eq]
  ring

lemma A_nonneg {q : ℚ} (hq : 4 ≤ q) : 0 ≤ A q := by
  rw [A_eq]
  have h : 0 ≤ q^2 - 2*q + 5 := by nlinarith [sq_nonneg (q - 1)]
  exact div_nonneg (mul_nonneg (by linarith) h) (by norm_num)

lemma C_eq (q : ℚ) :
    C q = (q - 3) * (q^3 - 5*q^2 + 8*q - 12) / 4 := by
  simp only [C, A, B, U, L0]
  ring

lemma cubic_positive {q : ℚ} (hq : 4 ≤ q) :
    0 ≤ q^3 - 5*q^2 + 8*q - 12 := by
  have hid : q^3 - 5*q^2 + 8*q - 12 =
      (q - 4)^3 + 7*(q - 4)^2 + 16*(q - 4) + 4 := by ring
  rw [hid]
  positivity

lemma C_nonneg {q : ℚ} (hq : 4 ≤ q) : 0 ≤ C q := by
  rw [C_eq]
  exact div_nonneg (mul_nonneg (by linarith) (cubic_positive hq)) (by norm_num)

/-- Exact embedding-dimension slack certificate. -/
lemma embedding_certificate (q D K m s : ℚ) :
    m - s = 2 + (L0 q - q) * D + (m - mmin q K D) +
      (q - 1) * (K - Kmin q D) + (sumMax q D - s) := by
  simp only [mmin, Kmin, sumMax, B, L0]
  ring

lemma embedding_at_least_two {q D K m s : ℚ}
    (hq : 4 ≤ q) (hD : 0 ≤ D)
    (hK : Kmin q D ≤ K) (hm : mmin q K D ≤ m)
    (hs : s ≤ sumMax q D) : 2 ≤ m - s := by
  rw [embedding_certificate q D K m s]
  have hLM : 0 ≤ L0 q - q := by
    simp only [L0]
    nlinarith [sq_nonneg (q - 2)]
  have h1 := mul_nonneg hLM hD
  have h2 : 0 ≤ m - mmin q K D := by linarith
  have h3 := mul_nonneg (show 0 ≤ q - 1 by linarith)
    (show 0 ≤ K - Kmin q D by linarith)
  have h4 : 0 ≤ sumMax q D - s := by linarith
  linarith

/-- Exact minimal-margin certificate. -/
lemma margin_certificate (q D K m : ℚ) :
    (m - sumMax q D) * L0 q - ((q - 1)*m + 2*K) - 2 =
      (m - mmin q K D) * U q + (K - Kmin q D) * A q + D * C q := by
  simp only [sumMax, mmin, Kmin, C, A, B, U, L0]
  ring

lemma minimal_margin_at_least_two {q D K m : ℚ}
    (hq : 4 ≤ q) (hD : 0 ≤ D)
    (hK : Kmin q D ≤ K) (hm : mmin q K D ≤ m) :
    2 ≤ (m - sumMax q D) * L0 q - ((q - 1)*m + 2*K) := by
  have hcert := margin_certificate q D K m
  have h1 := mul_nonneg (show 0 ≤ m - mmin q K D by linarith) (U_nonneg hq)
  have h2 := mul_nonneg (show 0 ≤ K - Kmin q D by linarith) (A_nonneg hq)
  have h3 := mul_nonneg hD (C_nonneg hq)
  linarith

/-- General arithmetic completion theorem for every shifted-family parameter
choice.  Here `s = ∑_{r=2}^{q-1} |rB|`, `m-s` is the embedding dimension,
and `(q-1)m+2K` is the conductor. -/
theorem shifted_family_margin {q D K m s ell : ℚ}
    (hq : 4 ≤ q) (hD : 0 ≤ D)
    (hK : Kmin q D ≤ K) (hm : mmin q K D ≤ m)
    (hs : s ≤ sumMax q D) (hell : L0 q ≤ ell) :
    2 + D*C q ≤ (m - s) * ell - ((q - 1)*m + 2*K) := by
  have he2 := embedding_at_least_two hq hD hK hm hs
  have he0 : 0 ≤ m - s := by linarith
  have hbase := minimal_margin_at_least_two hq hD hK hm
  have hcert := margin_certificate q D K m
  have hL0 := L0_nonneg hq
  have hs' : 0 ≤ sumMax q D - s := by linarith
  have hmuls := mul_le_mul_of_nonneg_right hs' hL0
  have hmull := mul_le_mul_of_nonneg_left hell he0
  have h1 := mul_nonneg (show 0 ≤ m - mmin q K D by linarith) (U_nonneg hq)
  have h2 := mul_nonneg (show 0 ≤ K - Kmin q D by linarith) (A_nonneg hq)
  linarith

/-- In particular every shifted-family numerical semigroup satisfies Wilf's
inequality with margin at least two. -/
theorem shifted_family_margin_at_least_two {q D K m s ell : ℚ}
    (hq : 4 ≤ q) (hD : 0 ≤ D)
    (hK : Kmin q D ≤ K) (hm : mmin q K D ≤ m)
    (hs : s ≤ sumMax q D) (hell : L0 q ≤ ell) :
    2 ≤ (m - s) * ell - ((q - 1)*m + 2*K) := by
  have h := shifted_family_margin hq hD hK hm hs hell
  have hDC := mul_nonneg hD (C_nonneg hq)
  linarith

/-- The shifted lower bound is actually linear in `D` after the other
minima are imposed. -/
theorem explicit_margin_bound {q D : ℚ} (hq : 4 ≤ q) (hD : 0 ≤ D) :
    2 + D*C q ≤
      ((mmin q (Kmin q D) D) - sumMax q D) * L0 q -
        ((q - 1) * mmin q (Kmin q D) D + 2 * Kmin q D) := by
  have h := margin_certificate q D (Kmin q D) (mmin q (Kmin q D) D)
  simp only [sub_self, zero_mul, zero_add, add_zero] at h
  linarith

/-- Exact `W0` correction using only `p_q+d_q=m` and `c=qm-rho`. -/
theorem W0_eq_left_deficit_add_correction {n ell q rho c m dq pq w0 : ℤ}
    (hdq : dq + pq = m) (hc : c = q*m - rho)
    (hw0 : w0 = n*ell - q*dq + rho) :
    w0 = n*ell - c + q*pq := by
  rw [hw0, hc]
  have hdq' : dq = m - pq := by omega
  rw [hdq']
  ring

/-- In a near-miss, `q*pq` is below the left-primitive deficit. -/
theorem near_miss_iff {n ell q c pq w0 : ℤ}
    (hw : w0 = n*ell - c + q*pq) :
    w0 < 0 ↔ q*pq < c - n*ell := by
  rw [hw]
  omega

/-- The embedding-dimension form of the completion target. -/
theorem completion_target_iff {n ell c pq w : ℤ}
    (hw : w = pq*ell - (c - n*ell)) : 0 ≤ w ↔ c - n*ell ≤ pq*ell := by
  rw [hw]
  omega

/-- Exact reduction of completion to a top-layer count after the Key Lemma. -/
theorem key_bound_completion {phi pq R w0 : ℤ}
    (hphi : phi ≤ w0) (hR : 0 < R) (hpq : -phi ≤ pq*R) :
    0 ≤ w0 + pq*R := by
  omega

/-- Arithmetic in the `n=2` case: if `p_q>=1`, the Key Lemma and the
standard left-count bound `|L|>=2q-1` give Wilf margin at least three. -/
theorem n2_completion_with_pq {q rho w0 pq ell : ℤ}
    (hq : 4 ≤ q) (hkey : 4 - q ≤ w0 - rho) (hrho : 0 ≤ rho)
    (hell : 2*q - 1 ≤ ell) (hpq : 1 ≤ pq) :
    3 ≤ w0 + pq*(ell-q) := by
  have hR : q - 1 ≤ ell - q := by omega
  have hR0 : 0 ≤ ell - q := by omega
  have hp0 : 0 ≤ pq - 1 := by omega
  have hmul := mul_nonneg hp0 hR0
  nlinarith

/-- Integer form of the conservative minimum margin used in the finite check. -/
def minimalMarginNat (q D : ℕ) : ℤ :=
  let K : ℤ := ((q - 2 : ℕ) : ℤ) * D + 1
  let m : ℤ := ((q - 1 : ℕ) : ℤ) * (K + D) + 1
  let ell0 : ℤ := ((q*q - q + 4 : ℕ) : ℤ) / 2
  let smax : ℤ := (((q*(q-1) : ℕ) : ℤ) / 2 - 1) * D + (q : ℤ) - 2
  (m - smax)*ell0 - (((q : ℤ)-1)*m + 2*K)

/-- Exact finite corroboration at the least `K,m`: depths 4 through 30 and
all `D` through 50.  The general rational theorem above is stronger. -/
def finiteMinParameters : Bool :=
  (List.range 27).all fun i =>
    (List.range 51).all fun D => decide (2 ≤ minimalMarginNat (i+4) D)

theorem finiteMinParameters_checked : finiteMinParameters = true := by
  native_decide

end ShiftedCompletion

#print axioms ShiftedCompletion.shifted_family_margin
#print axioms ShiftedCompletion.explicit_margin_bound
#print axioms ShiftedCompletion.W0_eq_left_deficit_add_correction
#print axioms ShiftedCompletion.n2_completion_with_pq
#print axioms ShiftedCompletion.finiteMinParameters_checked
