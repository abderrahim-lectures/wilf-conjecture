import GeneralProfileArithmetic

/-!
# Arithmetic for the low-rho general-profile representation bound

`phi` is defined by `lambda*(M(n)-M(k))-2*n*d = d*phi`, where `d=n-k`.
The lemmas below check the two positivity estimates used to prove the full
profile bound for `n ≥ 8`.  They contain no semigroup hypotheses or axioms.
-/

namespace GeneralProfileQ4

/-- `M(n) = C(n+1,3)`. -/
def M (n : ℚ) : ℚ := n * (n - 1) * (n + 1) / 6

/-- `(n+4)/(n+1)`. -/
def lam (n : ℚ) : ℚ := (n + 4) / (n + 1)

/-- `K₂=(p₁-1)C(p₂+1,2)`. -/
def K2 (p₁ p₂ : ℚ) : ℚ := (p₁ - 1) * p₂ * (p₂ + 1) / 2

/-- `K₃=C(p₂+2,3)`. -/
def K3 (p₂ : ℚ) : ℚ := p₂ * (p₂ + 1) * (p₂ + 2) / 6

/-- The increment coefficient after removing one factor `d=n-k`. -/
def phi (n k : ℚ) : ℚ :=
  lam n * ((n*n + n*k + k*k - 1) / 6) - 2*n

/-- `C=K₂+K₃-kp₂`. -/
def Cbase (k p₂ : ℚ) : ℚ := K2 (k-p₂) p₂ + K3 p₂ - k*p₂

/-- The final profile-only lower bound for the low-rho argument. -/
def lowB (p₁ p₂ p₃ : ℚ) : ℚ :=
  let n := p₁+p₂+p₃
  let k := p₁+p₂
  K2 p₁ p₂ + lam n * (K3 p₂ + M n - M k) - n*p₂ - 2*n*p₃

/-- `M(n)-M(k)` has the factored increment used in `phi`. -/
theorem M_increment (n k d : ℚ) (h : n = k+d) :
    M n - M k = d * (n*n + n*k + k*k - 1) / 6 := by
  simp only [M]
  rw [h]
  ring

/-- Decomposition into the central base, the positive lambda correction, and
an increment term.  In applications `d=p₃` and `k=p₁+p₂`. -/
theorem lowB_decomposition (p₁ p₂ p₃ : ℚ) :
    lowB p₁ p₂ p₃ = Cbase (p₁+p₂) p₂ + (lam (p₁+p₂+p₃)-1) * K3 p₂
      + p₃ * (phi (p₁+p₂+p₃) (p₁+p₂) - p₂) := by
  simp only [lowB, Cbase, phi, lam, M, K2, K3]
  field_simp
  ring

/-- The central polynomial used when `p₁≥2` and `p₂≥3`. -/
theorem Cbase_large_p2 (p₁ p₂ : ℚ) :
    Cbase (p₁+p₂) p₂ =
      (p₂/2) * (p₁*(p₂-1)-p₂-1) + p₂*(p₂-1)*(p₂-2)/6 := by
  simp only [Cbase, K2, K3]
  ring

theorem Cbase_large_p2_nonneg (p₁ p₂ : ℚ) (hp₁ : 2 ≤ p₁) (hp₂ : 3 ≤ p₂) :
    0 ≤ Cbase (p₁+p₂) p₂ := by
  rw [Cbase_large_p2]
  have hb : 0 ≤ p₁*(p₂-1)-p₂-1 := by nlinarith
  have h1 : 0 ≤ (p₂/2) * (p₁*(p₂-1)-p₂-1) :=
    mul_nonneg (by linarith) hb
  have hp : 0 ≤ p₂*(p₂-1)*(p₂-2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ p₂*(p₂-1)*(p₂-2)/6 := div_nonneg hp (by norm_num)
  linarith

theorem Cbase_p2_zero (p₁ : ℚ) : Cbase p₁ 0 = 0 := by
  simp [Cbase, K2, K3]

theorem Cbase_p2_one (p₁ : ℚ) : Cbase (p₁+1) 1 = -1 := by
  simp only [Cbase, K2, K3]
  norm_num

theorem Cbase_p2_two (p₁ : ℚ) : Cbase (p₁+2) 2 = p₁-3 := by
  simp only [Cbase, K2, K3]
  ring

theorem Cbase_p1_one (p₂ : ℚ) :
    Cbase (1+p₂) p₂ = p₂*(p₂+1)*(p₂-4)/6 := by
  simp only [Cbase, K2, K3]
  ring

/-- Exact cleared identity for the base estimate at `k=2`. -/
theorem phi_two_sub_two_identity (n : ℚ) (hn : n+1 ≠ 0) :
    phi n 2 - 2 = n*(n^2-6*n-13)/(6*(n+1)) := by
  simp only [phi, lam]
  field_simp [hn]
  ring

theorem phi_two_ge (n : ℚ) (hn : 8 ≤ n) : 2 ≤ phi n 2 := by
  have hni : n+1 ≠ 0 := by linarith
  have hfac : 0 < n*(n^2-6*n-13) := by
    have h1 : 0 ≤ (n-8)*(n+2) := mul_nonneg (by linarith) (by linarith)
    have h2 : n^2-6*n-13 = (n-8)*(n+2)+3 := by ring
    rw [h2]
    positivity
  have hid := phi_two_sub_two_identity n hni
  have hfrac : 0 < n*(n^2-6*n-13)/(6*(n+1)) := by positivity
  linarith

/-- The first difference of `phi` in `k`. -/
theorem phi_step_identity (n k : ℚ) (hn : n+1 ≠ 0) :
    phi n (k+1) - phi n k = lam n * (n+2*k+1)/6 := by
  simp only [phi, lam]
  field_simp [hn]
  ring

theorem phi_step_gt_one (n k : ℚ) (hn : 8 ≤ n) (hk : 2 ≤ k) :
    1 < phi n (k+1) - phi n k := by
  have hni : n+1 ≠ 0 := by linarith
  have hid : phi n (k+1) - phi n k - 1 =
      (n^2+(2*k-1)*n+8*k-2)/(6*(n+1)) := by
    simp only [phi, lam]
    field_simp [hni]
    ring
  have hN : 0 < n^2+(2*k-1)*n+8*k-2 := by
    have h1 : 0 < n^2 := by nlinarith
    have h2 : 0 ≤ (2*k-1)*n := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hfrac : 0 < (n^2+(2*k-1)*n+8*k-2)/(6*(n+1)) := by positivity
  linarith

theorem phi_three_gt (n : ℚ) (hn : 8 ≤ n) : 3 < phi n 3 := by
  have hstep := phi_step_gt_one n 2 hn (by norm_num)
  have hbase := phi_two_ge n hn
  norm_num at hstep ⊢
  linarith

theorem phi_four_gt (n : ℚ) (hn : 8 ≤ n) : 4 < phi n 4 := by
  have hstep := phi_step_gt_one n 3 hn (by norm_num)
  have hbase := phi_three_gt n hn
  norm_num at hstep ⊢
  linarith

/-- Nonnegativity of the quadratic in the large-`k` estimate. -/
theorem large_quadratic_nonneg (n k : ℚ) (hn : 8 ≤ n) (hk : 5 ≤ k)
    (hkn : k ≤ n) : 0 ≤ n^2+n*k+k^2-12*n-6*k+5 := by
  rcases le_total k 8 with hk8 | hk8
  · have hmul : 0 ≤ (n-8)*(n+k-4) :=
      mul_nonneg (by linarith) (by linarith)
    have hbase : 0 ≤ (k-5)*(k+7)+8 := by
      have : 0 ≤ (k-5)*(k+7) := mul_nonneg (by linarith) (by linarith)
      linarith
    nlinarith
  · have hmul : 0 ≤ (n-k)*(n+2*k-12) :=
      mul_nonneg (by linarith) (by linarith)
    have hmul2 : 0 ≤ 3*k*(k-6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Exact decomposition behind `phi>k-1` for `k≥5`. -/
theorem phi_large_identity (n k : ℚ) (hn : n+1 ≠ 0) :
    phi n k - (k-1) =
      (n^2+n*k+k^2-12*n-6*k+5)/6
        + (n*n+n*k+k*k-1)/(2*(n+1)) := by
  simp only [phi, lam]
  field_simp [hn]
  ring

theorem phi_large_gt (n k : ℚ) (hn : 8 ≤ n) (hk : 5 ≤ k) (hkn : k ≤ n) :
    k-1 < phi n k := by
  have hni : n+1 ≠ 0 := by linarith
  have hid := phi_large_identity n k hni
  have hQ := large_quadratic_nonneg n k hn hk hkn
  have hnpos : 0 < n := by linarith
  have hkpos : 0 < k := by linarith
  have hnk : 0 < n*k := mul_pos hnpos hkpos
  have hS : 0 < n*n+n*k+k*k-1 := by nlinarith [sq_pos_of_pos hnpos, sq_pos_of_pos hkpos]
  have hfrac : 0 < (n*n+n*k+k*k-1)/(2*(n+1)) := by positivity
  have hQfrac : 0 ≤ (n^2+n*k+k^2-12*n-6*k+5)/6 := by positivity
  linarith

end GeneralProfileQ4
