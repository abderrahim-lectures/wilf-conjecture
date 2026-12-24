import NumericalSemigroup.Section5
import NumericalSemigroup.CondensedMacaulay

/-!
# General-profile depth-four Eliahou--Fromentin theorem: formalization start

This file starts the Lean 4 development of the all-profile depth-four theorem

`q(S) = 4 → W₀(S) ≥ -C(|P ∩ L|, 3)`

of `results/general-q4-complete.md`.  It does three things:

* records the exact arithmetic identities and polynomial inequalities used by
  the five-case proof (general expansion, `p₂ = 0`, `p₁ = 1`, `P₃`
  elimination, central low/high `ρ` estimates);
* defines the three central Hilbert functions both as explicit finite sequences
  and as cardinalities of the actual monomial-survivor finsets of
  `NumericalSemigroup.Section5`, and proves their degree-`≥ 5` vanishing for
  general `A ⊆ S` (not only the concentrated profile);
* proves the small-`k` finite `b+c` relaxation for the concentrated case in
  the kernel (with standard axioms only).

The remaining analytic inputs (standard-graded quotient Hilbert functions and
condensed Macaulay, Eliahou Theorem 5.10) are explicit hypotheses in
`CondensedMacaulay.lean` / `ConcentratedMacaulayBridge.lean`; they are not
new axioms and are recorded as library tasks in `tasks/LIB-numerical-semigroup.md`.
-/

namespace NumericalSemigroup
namespace GeneralQ4

open Section5

/-! ## 1. Exact arithmetic certificates -/

/-- `6 * C(n,3)` as a polynomial over the integers. -/
def sixC3 (n : ℤ) : ℤ := n * (n - 1) * (n - 2)

/-- `6 * R_n`, where `R_n = 3n(n-1) + C(n,3)`. -/
def sixR (n : ℤ) : ℤ := 18 * n * (n - 1) + sixC3 n

/-- General-profile expansion `(eq:W0gen)`, cleared by six. -/
theorem general_expansion_cleared (n a1 a2 a3 a4 : ℤ) :
    6 * (n * (4 + 3*a1 + 2*a2 + a3) - 4*(1 + a1 + a2 + a3 + a4)) =
      24*(n-1) + 6*(3*n-4)*a1 + 6*(2*n-4)*a2 +
        6*(n-4)*a3 - 24*a4 := by
  ring

/-- Concentrated-profile identity, using `|L|=1+3k+2α₂+α₃` and
`d₄=k+α₂+α₃+α₄`, cleared by six. -/
theorem concentrated_expansion_cleared (k a2 a3 a4 : ℤ) :
    6 * (k * (1 + 3*k + 2*a2 + a3) - 4*(k + a2 + a3 + a4)) =
      18*k*(k-1) + 6*(2*k-4)*a2 + 6*(k-4)*a3 - 24*a4 := by
  ring

/-- Section 4 identity `(eq:p1eq1)`, independently expanded and cleared by six. -/
theorem p1eq1_identity_cleared (a b u w b2 o rho : ℤ) :
    6*rho + sixR (a+b+1) +
        6*((a+b-3)*u - 4*w - (a+b+1)*a - 2*(a+b+1)*b - 4*b2 + 4*o) =
      6*rho + sixC3 (a+b+1) + 24*(a+b) +
        6*(2*(a+b+1)-4)*a + 6*(a+b-3)*(u+b) - 24*(b2+w-o) := by
  simp only [sixR, sixC3]
  ring

/-- The final identity in the `w=0` subcase of Section 4. -/
theorem wzero_identity_cleared (a b : ℤ) :
    sixR (a+b+1) - 6*(a+b+1)*a - 12*(a+b+1)*b -
        12*(a*(a+1)) - 24*(a*b) =
      sixC3 (a+b+1) + 6*b*(b+1-a) := by
  simp only [sixR, sixC3]
  ring

/-- The exact polynomial form of `12(K₃-Q)` in Section 4.2. -/
theorem K3Q_identity_cleared (a b : ℤ) :
    2*sixR (a+b+1) - 27*(a*(a+1)) - 42*(a*b) + 6*(1+(a+b)) -
        12*(a+b+1)*a - 24*(a+b+1)*b =
      a*(a-1)*(2*a-1) + 6*a*b*(a-1) + 6*a*b^2 + 2*b^3 +
        12*b^2 + 16*b + 6 := by
  simp only [sixR, sixC3]
  ring

/-- Positivity of the displayed Section 4.2 polynomial. -/
theorem K3Q_polynomial_pos (a b : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b) :
    0 < a*(a-1)*(2*a-1) + 6*a*b*(a-1) + 6*a*b^2 + 2*b^3 +
      12*b^2 + 16*b + 6 := by
  have ha0 : 0 ≤ a := by omega
  have ha1 : 0 ≤ a - 1 := by omega
  have ha2 : 0 ≤ 2*a - 1 := by omega
  have h1 : 0 ≤ a*(a-1)*(2*a-1) := mul_nonneg (mul_nonneg ha0 ha1) ha2
  have h2 : 0 ≤ 6*a*b*(a-1) := by positivity
  have h3 : 0 ≤ 6*a*b^2 := by positivity
  have h4 : 0 ≤ 2*b^3 := by positivity
  have h5 : 0 ≤ 12*b^2 := by positivity
  have h6 : 0 ≤ 16*b := by positivity
  omega

/-- The one-parameter special case `6t ≤ 6*C(t+2,3)` for `t ≥ 0`. -/
lemma sixC3_two_ge (t : ℤ) (ht : 0 ≤ t) : 6*t ≤ sixC3 (t+2) := by
  by_cases ht0 : t = 0
  · subst t
    simp [sixC3]
  have ht1 : 1 ≤ t := by omega
  have hfac : 0 ≤ (t+1)*(t+2) - 6 := by
    nlinarith [sq_nonneg (t-1)]
  have hp := mul_nonneg ht hfac
  simp only [sixC3]
  nlinarith

/-- Nonnegativity of the cleared cubic binomial coefficient for `n ≥ 1`. -/
lemma sixC3_nonneg {n : ℤ} (hn : 1 ≤ n) : 0 ≤ sixC3 n := by
  by_cases hn1 : n = 1
  · subst n
    simp [sixC3]
  have hn2 : 2 ≤ n := by omega
  unfold sixC3
  positivity

/-- Key binomial estimate `ab ≤ C(a+b+1,3)`, cleared by six (Section 4.1). -/
theorem sixC3_ge_six_mul (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    6*a*b ≤ sixC3 (a+b+1) := by
  by_cases ha0 : a = 0
  · subst a
    simpa using sixC3_nonneg (n := b+1) (by omega)
  by_cases hb0 : b = 0
  · subst b
    simpa using sixC3_nonneg (n := a+1) (by omega)
  by_cases ha1 : a = 1
  · subst a
    simpa [add_assoc, add_comm, add_left_comm] using sixC3_two_ge b hb
  by_cases hb1 : b = 1
  · subst b
    simpa [add_assoc, add_comm, add_left_comm] using sixC3_two_ge a ha
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hn0 : 0 ≤ a+b+1 := by omega
  have hn1 : 0 ≤ a+b := by omega
  have hfac : 0 ≤ a+b-4 := by omega
  have hprod : 0 ≤ (a+b+1)*(a+b)*(a+b-4) := by positivity
  have hsum : 0 ≤ (a+b+1)*(a+b) - 2*a*b := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hsum3 : 0 ≤ 3*((a+b+1)*(a+b) - 2*a*b) := by positivity
  simp only [sixC3]
  nlinarith

/-- Exact finite-difference formula for `6*C(n,3)`. -/
theorem sixC3_add_sub (k s : ℤ) :
    sixC3 (k+s) - sixC3 k =
      s*(3*k^2 + 3*k*s - 6*k + s^2 - 3*s + 2) := by
  simp only [sixC3]
  ring

/-- The binomial-difference lower bound used in the cutoff reductions. -/
theorem sixC3_add_sub_lower (k s : ℤ) (hk : 1 ≤ k) (hs : 0 ≤ s) :
    3*s*k*(k-1) ≤ sixC3 (k+s) - sixC3 k := by
  by_cases hs0 : s = 0
  · subst s
    simp [sixC3]
  have hs1 : 1 ≤ s := by omega
  have hk0 : 0 ≤ k := by omega
  have hs0' : 0 ≤ s := hs
  have hfac : 0 ≤ 3*k+s-2 := by omega
  have hp : 0 ≤ s*(s-1)*(3*k+s-2) := by positivity
  simp only [sixC3]
  nlinarith

/-- Final polynomial step of Section 5 (`P₃` elimination), cleared by six. -/
theorem p3_elimination_polynomial (k p2 s : ℤ)
    (hk : 3 ≤ k) (hp2 : p2 ≤ k-2) (hs : 1 ≤ s) :
    6*s*(s+1) ≤ (sixC3 (k+s) - sixC3 k) + 6*s*(1+s-p2) := by
  have hk1 : 1 ≤ k := by omega
  have hs0 : 0 ≤ s := by omega
  have hbin := sixC3_add_sub_lower k s hk1 hs0
  have hk10 : 0 ≤ k-1 := by omega
  have hk20 : 0 ≤ k-2 := by omega
  have hquad : 0 ≤ k^2 - 3*k + 4 := by
    nlinarith [mul_nonneg hk10 hk20]
  have hbr : 0 ≤ k^2-k-2*p2 := by nlinarith
  have hp : 0 ≤ 3*s*(k^2-k-2*p2) := by positivity
  nlinarith

/-- Monotonicity of `C(n,3)` in the range needed by Section 3. -/
theorem sixC3_add_nonneg (k s : ℤ) (hk : 1 ≤ k) (hs : 0 ≤ s) :
    0 ≤ sixC3 (k+s) - sixC3 k := by
  have hk0 : 0 ≤ k := by omega
  have hprod : 0 ≤ 3*s*k*(k-1) := by positivity
  linarith [sixC3_add_sub_lower k s hk hs]

/-- At depth four the nominal endpoint `ρ = m-1` is impossible. -/
theorem rho_ne_mult_sub_one_q4 {S : NS} (hq : S.q = 4) :
    S.rho ≠ S.mult - 1 := by
  intro hr
  have hcm := S.conductor_add_rho
  have hm := S.mult_pos
  have heq : S.conductor - 1 = 3*S.mult := by
    rw [hq] at hcm
    omega
  have hnot : S.conductor - 1 ∉ S := by
    simpa [NS.conductor] using S.frob_not_mem
  apply hnot
  rw [heq]
  exact S.mul_mult_mem 3

/-! ### Rational identities for the central case -/

/-- `C(n,3)` as a polynomial over `ℚ`. -/
def C3 (n : ℚ) : ℚ := n * (n - 1) * (n - 2) / 6

/-- `R_n = 3n(n-1)+C(n,3)`. -/
def Rq (n : ℚ) : ℚ := 3 * n * (n - 1) + C3 n

/-- `R_n = 3n(n-1)+C(n,3)` (cleared by six). -/
theorem sixR_eq (n : ℤ) : sixR n = 18*n*(n-1) + n*(n-1)*(n-2) := by
  simp [sixR, sixC3]

/-- The identity `R_n = (n+16)/3 * C(n,2)` in polynomial form. -/
theorem R_U_identity (n : ℚ) :
    Rq n = (n + 16) / 3 * (n * (n - 1) / 2) := by
  simp only [Rq, C3]
  ring

/-- The identity `D = λ M` of Section 6.2. -/
theorem D_lambda_M (n : ℚ) (hn : n + 1 ≠ 0) :
    n * (n - 1) + C3 n = (n + 4) / (n + 1) * (n * (n + 1) * (n - 1) / 6) := by
  simp only [C3]
  field_simp [hn]
  ring

/-- Exact slack decomposition `G = W₀ + C(n,3) - ρ` for general profiles. -/
def directG (p1 p2 p3 a u r b2 b3 b4 : ℚ) : ℚ :=
  let n := p1 + p2 + p3
  Rq n - n * p2 - 2 * n * p3 + (2 * n - 4) * a
    + (n - 4) * (u + r) - 4 * (b2 + b3 + b4)

/-- General-profile slack decomposition (central case `p₃ = 0` is the special
case used in Section 6.1). -/
theorem slack_decomposition (p1 p2 p3 a u r b2 b3 b4 ov3 o : ℚ) :
    let n := p1 + p2 + p3
    let h := a + u
    let h3 := r + b3 + ov3 + o
    let S2 := Rq n + (n - 4) * h - 4 * h3
    let S3 := p1 * (a + r) - 4 * b4
    directG p1 p2 p3 a u r b2 b3 b4 =
      S2 + S3 + (p2 + p3) * (a + r) + 4 * ov3 + 4 * o
        - n * p2 - 2 * n * p3 - 4 * b2 := by
  intro n h h3 S2 S3
  subst n h h3 S2 S3
  simp only [directG, Rq, C3]
  ring

/-- Expansion of `H = m + 2G` from the Apéry cardinality formula. -/
theorem H_expansion (p1 p2 p3 a u r b2 b3 b4 p4 : ℚ) :
    let n := p1 + p2 + p3
    let h := a + u
    let B := b2 + b3 + b4
    let m := n + h + r + B + p4
    m + 2 * directG p1 p2 p3 a u r b2 b3 b4 =
      2 * Rq n + n - 2 * n * p2 - 4 * n * p3 + p4
        + 2 * n * a + (2 * n - 7) * (h + r) - 7 * B := by
  intro n h B m
  subst n h B m
  simp only [directG, Rq, C3]
  ring

/-- The low-`ρ` minimization over `h` (Section 6.2). -/
theorem low_rho_h_minimum (n h C D : ℚ) (hn : 0 < n) :
    D - (n + 4) / (n + 1) * C ≤
      D + n * h - 4 * min ((n + 1) / 3 * h) C := by
  have hn1 : (0 : ℚ) < n + 1 := by linarith
  by_cases hcase : (n + 1) / 3 * h ≤ C
  · rw [min_eq_left hcase]
    have hCh : 0 ≤ 3 * C - (n + 1) * h := by nlinarith
    have hfac : 0 ≤ (n + 4) / (3 * (n + 1)) * (3 * C - (n + 1) * h) := by positivity
    have hid : (n + 4) / (n + 1) * C - (n + 4) / 3 * h =
        (n + 4) / (3 * (n + 1)) * (3 * C - (n + 1) * h) := by
      field_simp
      <;> ring
    nlinarith
  · have hcase' : C ≤ (n + 1) / 3 * h := le_of_lt (lt_of_not_ge hcase)
    rw [min_eq_right hcase']
    have hCh : 0 ≤ (n + 1) * h - 3 * C := by nlinarith
    have hfac : 0 ≤ n / (n + 1) * ((n + 1) * h - 3 * C) := by positivity
    have hid : n * h - (4 - (n + 4) / (n + 1)) * C =
        n / (n + 1) * ((n + 1) * h - 3 * C) := by
      field_simp
      <;> ring
    nlinarith

/-- The low-`ρ` minimization over `ρ` (Section 6.2). -/
theorem low_rho_rho_minimum (n rho K2 K3 : ℚ) (hn : 0 < n) :
    K2 + (n + 4) / (n + 1) * K3 ≤
      rho + (n + 4) / (n + 1) * (K3 + K2 - min rho K2) := by
  have hn1 : (0 : ℚ) < n + 1 := by linarith
  have hlam : 0 ≤ (n + 4) / (n + 1) - 1 := by
    have : (1 : ℚ) ≤ (n + 4) / (n + 1) := (le_div_iff₀ hn1).2 (by linarith)
    linarith
  by_cases hcase : rho ≤ K2
  · rw [min_eq_left hcase]
    have hfac : 0 ≤ ((n + 4) / (n + 1) - 1) * (K2 - rho) :=
      mul_nonneg hlam (sub_nonneg.mpr hcase)
    nlinarith
  · have hcase' : K2 ≤ rho := le_of_lt (lt_of_not_ge hcase)
    rw [min_eq_right hcase']
    linarith

/-- Dropping the `b₄` term in the high-`ρ` estimate is legitimate. -/
theorem high_rho_b4_term_nonneg (p1 p2 a r b4 : ℚ)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (har : 0 ≤ a + r)
    (hb4 : 4 * b4 ≤ p1 * (a + r)) :
    0 ≤ 2 * (p1 + p2) * (a + r) - 7 * b4 := by
  have hpos : 0 ≤ (p1 + 8 * p2) / 4 * (a + r) := by positivity
  nlinarith

/-- Final strict positivity in Section 6.3. -/
theorem high_rho_profile_polynomial_pos (n p2 : ℚ) (hn : 3 ≤ n)
    (hp2 : p2 ≤ n - 2) :
    0 < (n + 2) * (n + 1) * n / 6 - 2 * n * p2 := by
  have hnpos : (0 : ℚ) < n := by linarith
  have hquad : 0 < n ^ 2 - 9 * n + 26 := by
    nlinarith [sq_nonneg (2 * n - 9)]
  have hfac : 0 ≤ n * (n ^ 2 - 9 * n + 26) / 6 := by positivity
  have hrewrite :
      (n + 2) * (n + 1) * n / 6 - 2 * n * p2 ≥
        n * (n ^ 2 - 9 * n + 26) / 6 := by
    have : 2 * n * (n - 2 - p2) ≥ 0 := by
      have : 0 ≤ n := by linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hp2)
    nlinarith
  have hpos : 0 < n * (n ^ 2 - 9 * n + 26) / 6 := by positivity
  linarith

/-- Corrected boundary identity for `p₂ ≥ 3` in Section 6.2. -/
theorem low_K_identity_cleared (p1 p2 : ℤ) :
    3*(p1-1)*p2*(p2+1) + p2*(p2+2)*(p2+1) - 6*(p1+p2)*p2 =
      p2*(3*p1*(p2-1)-3*(p2+1)+(p2-1)*(p2-2)) := by
  ring

/-- Nonnegativity of the `p₂ ≥ 3` boundary expression. -/
theorem low_K_nonneg (p1 p2 : ℤ) (hp1 : 2 ≤ p1) (hp2 : 3 ≤ p2) :
    0 ≤ p2*(3*p1*(p2-1)-3*(p2+1)+(p2-1)*(p2-2)) := by
  have hA : 0 ≤ p1*(p2-1)-p2-1 := by nlinarith
  have hB : 0 ≤ (p2-1)*(p2-2) := by nlinarith
  have hp20 : 0 ≤ p2 := by linarith
  have heq : 3*p1*(p2-1)-3*(p2+1)+(p2-1)*(p2-2) =
      3*(p1*(p2-1)-p2-1)+(p2-1)*(p2-2) := by ring
  rw [heq]
  exact mul_nonneg hp20 (by positivity)

/-- The final high-`ρ` quadratic is strictly positive over `ℤ`. -/
theorem high_quadratic_pos (n : ℤ) : 0 < n^2-9*n+26 := by
  nlinarith [sq_nonneg (2*n-9)]

/-! ## 2. The three central Hilbert functions

The functions `H1Seq`, `H1'Seq`, `H2Seq` are the finite sequences occurring in
Lemma 6.1.  The cardinality versions `H1Card`, `H1'Card`, `H2Card` are the
actual monomial-survivor counts in `Section5`; the vanishing theorems at the
end are proved for general `A ⊆ S` (no concentrated-profile assumption).
-/

/-- `H₁ = (1, n-1, a+u+b₂, v+w, z, 0, …)`. -/
def H1Seq (n a u b2 v w z : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n-1
  | 2 => a+u+b2
  | 3 => v+w
  | 4 => z
  | _ => 0

/-- `H₁' = (1, n-1, a+u, v+w, z, 0, …)`. -/
def H1'Seq (n a u v w z : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n-1
  | 2 => a+u
  | 3 => v+w
  | 4 => z
  | _ => 0

/-- `H₂ = (1, p₁-1, a, r, b₄, 0, …)`. -/
def H2Seq (p1 a r b4 : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => p1-1
  | 2 => a
  | 3 => r
  | 4 => b4
  | _ => 0

/-- Apéry monomials of exact degree `j` in the ordinary algebra. -/
noncomputable def ordinarySurvivors (S : NS) (A : Finset ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (sumExact A j).filter S.IsApery

/-- Exponents killed by multiples of the high degree-two monomials. -/
def highTwoMultiple (S : NS) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  2 ≤ j ∧ ∃ μ ∈ sumExact A 2, S.conductor ≤ μ ∧
    ∃ γ ∈ sumExact A (j - 2), μ + γ = ν

/-- First Hilbert function `H₁` as a survivor cardinality. -/
noncomputable def H1Card (S : NS) (A : Finset ℕ) (j : ℕ) : ℕ :=
  (ordinarySurvivors S A j).card

/-- Hilbert function `H₁'` as a survivor cardinality. -/
noncomputable def H1'Card (S : NS) (A : Finset ℕ) (j : ℕ) : ℕ := by
  classical
  exact ((ordinarySurvivors S A j).filter
    (fun ν => ¬ highTwoMultiple S A j ν)).card

/-- Second Hilbert function `H₂` as a survivor cardinality. -/
noncomputable def H2Card (S : NS) (A : Finset ℕ) (j : ℕ) : ℕ :=
  (cumSurvivors S A j).card

@[simp] lemma ordinarySurvivors_zero (S : NS) (A : Finset ℕ) :
    ordinarySurvivors S A 0 = {0} := by
  classical
  ext ν
  simp only [ordinarySurvivors, Finset.mem_filter, mem_sumExact_zero,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hν, -⟩
    exact hν
  · intro hν
    subst ν
    exact ⟨rfl, S.isApery_zero⟩

@[simp] lemma H1Card_zero (S : NS) (A : Finset ℕ) : H1Card S A 0 = 1 := by
  simp [H1Card]

@[simp] lemma H1'Card_zero (S : NS) (A : Finset ℕ) : H1'Card S A 0 = 1 := by
  classical
  simp [H1'Card, H1Card, highTwoMultiple]

@[simp] lemma H2Card_zero (S : NS) (A : Finset ℕ) : H2Card S A 0 = 1 := by
  simp [H2Card, cumSurvivors_zero]

lemma H1'Card_le_H1Card (S : NS) (A : Finset ℕ) (j : ℕ) :
    H1'Card S A j ≤ H1Card S A j := by
  classical
  apply Finset.card_le_card
  intro ν hν
  exact (Finset.mem_filter.mp hν).1

/-- No ordinary Apéry monomial survives in degree five or higher at `q = 4`.
Only the lower bound on `A` is needed; this is not a concentrated theorem. -/
lemma ordinarySurvivors_ge_five_empty {S : NS} (hq : S.q = 4)
    {A : Finset ℕ} (hAge : ∀ a ∈ A, S.mult ≤ a)
    {j : ℕ} (hj : 5 ≤ j) : ordinarySurvivors S A j = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  rw [ordinarySurvivors, Finset.mem_filter] at hν
  have hge : j * S.mult ≤ ν := sumExact_ge hAge hν.1
  have hlt : ν < S.conductor + S.mult := S.apery_lt_conductor_add_mult hν.2
  have htop := S.q_succ_mul_sub_rho
  rw [hq] at htop
  have hrho := S.rho_lt_mult
  have hmul : 5 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj
  omega

lemma H1Card_ge_five {S : NS} (hq : S.q = 4) {A : Finset ℕ}
    (hAge : ∀ a ∈ A, S.mult ≤ a) {j : ℕ} (hj : 5 ≤ j) : H1Card S A j = 0 := by
  rw [H1Card, ordinarySurvivors_ge_five_empty hq hAge hj]
  rfl

lemma H1'Card_ge_five {S : NS} (hq : S.q = 4) {A : Finset ℕ}
    (hAge : ∀ a ∈ A, S.mult ≤ a) {j : ℕ} (hj : 5 ≤ j) : H1'Card S A j = 0 := by
  classical
  rw [H1'Card, ordinarySurvivors_ge_five_empty hq hAge hj]
  rfl

/-- General-profile version of the cumulative tail argument (no concentrated
profile hypothesis). -/
lemma cumSurvivors_ge_five_empty_general {S : NS} (hq : S.q = 4)
    {A : Finset ℕ} (hAS : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    {j : ℕ} (hj : 5 ≤ j) : cumSurvivors S A j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  rw [mem_cumSurvivors] at hν
  rcases hν with ⟨hle, hnotbad⟩
  have hnota : ¬ (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) :=
    fun h => hnotbad (Or.inl h)
  have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
    fun h => hnotbad (Or.inr (Or.inl h))
  rw [mem_sumLe] at hle
  rcases hle with ⟨r, hrj, hνr⟩
  have hreq : r = j := by
    by_contra hne
    apply hnota
    refine ⟨by omega, ?_⟩
    rw [mem_sumLe]
    exact ⟨r, by omega, hνr⟩
  subst r
  have hνge : j * S.mult ≤ ν := sumExact_ge hAge hνr
  have hνS : ν ∈ S := sumExact_subset_of_subset hAS hνr
  have hνmult : S.mult ≤ ν := by
    calc
      S.mult = 1 * S.mult := (one_mul _).symm
      _ ≤ j * S.mult := Nat.mul_le_mul_right S.mult (by omega)
      _ ≤ ν := hνge
  have hνAp : S.IsApery ν := by
    refine ⟨hνS, Or.inr ?_⟩
    intro hsub
    exact hnotb ⟨hνmult, hsub⟩
  have hlt := S.apery_lt_conductor_add_mult hνAp
  have htop := S.q_succ_mul_sub_rho
  rw [hq] at htop
  have hrho := S.rho_lt_mult
  have hmul : 5 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj
  omega

lemma H2Card_ge_five {S : NS} (hq : S.q = 4) {A : Finset ℕ}
    (hAS : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    {j : ℕ} (hj : 5 ≤ j) : H2Card S A j = 0 := by
  rw [H2Card, cumSurvivors_ge_five_empty_general hq hAS hAge hj]
  rfl

/-! ## 3. Kernel-checked small-`k` finite `b+c` relaxation

This is the separate `finitebc` lemma needed in Section 2 for concentrated
profiles with `k ≤ 3`.  The tables `raise2small`, `raise3small` are the
Macaulay raises on the bounded inputs forced by `a+c ≤ C(k,2) ≤ 3`.
-/

/-- `R(k) = 3k(k-1)+C(k,3)` in natural-number form. -/
def bigR (k : ℕ) : ℕ := 3 * k * (k - 1) + Nat.choose k 3

/-- Degree-two Macaulay raise on inputs `≤ 3`: `0,1,2,4`. -/
def raise2small : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | _ => 0

/-- Degree-three Macaulay raise on inputs `≤ 4`: `0,1,2,3,5`. -/
def raise3small : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | _ => 0

/-- The exact small-`k` `finitebc` implication: for `1 ≤ k ≤ 3` and all
nonnegative tuples satisfying the four Macaulay constraints,
`4(d+e) ≤ R(k)+(2k-4)a+(k-4)(b+c)`. -/
theorem finitebc_k_le_three
    (k a b c d e : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (hac : a + c ≤ Nat.choose k 2)
    (hb : b ≤ raise2small a)
    (hbd : b + d ≤ raise2small (a + c))
    (he : e ≤ raise3small b) :
    (4 : ℤ) * (d + e) ≤ (bigR k : ℤ) + (2 * (k : ℤ) - 4) * (a : ℤ)
      + ((k : ℤ) - 4) * ((b : ℤ) + (c : ℤ)) := by
  interval_cases k
  all_goals
    norm_num [Nat.choose] at hac
    have ha : a ≤ 3 := by omega
    have hc : c ≤ 3 := by omega
    interval_cases a <;>
      (norm_num [raise2small] at hb; have hb4 : b ≤ 4 := by omega) <;>
      interval_cases c <;>
      norm_num [raise2small, raise3small, bigR, Nat.choose] at *
    all_goals interval_cases b <;> norm_num [raise2small, raise3small] at * <;> omega

/-! ## 4. Statement and missing interfaces -/

/-- The all-profile depth-four theorem as a proposition over the project `NS`
API.  Its proof is complete in `results/general-q4-complete.md`; the Lean
proof still needs the standard-graded quotient Hilbert identifications and
condensed Macaulay (see `miss_general_q4_lean` in `axiom-path/axiom-path.json`). -/
def GeneralQ4Statement : Prop :=
  ∀ S : NS, S.q = 4 →
    (S.Pleft.card : ℤ) * (S.L.card : ℤ) - 4 * (S.dq : ℤ) + (S.rho : ℤ) ≥
      -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ)

end GeneralQ4
end NumericalSemigroup
