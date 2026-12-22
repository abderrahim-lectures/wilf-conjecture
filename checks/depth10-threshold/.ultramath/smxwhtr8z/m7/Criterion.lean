/-
  Machine-checked integer form of the exact top-heavy p_q-interval criterion
  (Theorem 3.1 of results/near-miss-topheavy.md, member m6 of swarm smxwagqtv),
  with its two parameter-free necessary inequalities and the witness choice
  rho = max(0,B).

  Setting (all integers): q, n, D (= H - n), a (= alpha_q), d (= delta),
  p (= p_q).  Derived quantities
      H  = n + D              (H = sum_{i<q} alpha_i)
      m0 = H + a              (m0 = H + alpha_q)
      m  = m0 + p             (multiplicity)
      e  = n + p              (embedding dimension)
      LT = q - 1 + d          (|L(T)|)
      L  = H + LT             (|L|)
      A  = q m - e L          (so W(S) = rho - A)
      B  = (q-1) m - (e+a) LT (so W(T) = rho - B)
  The criterion states that there are integers p >= 0 and rho in [0,m-1]
  with W(S) < 0 <= W(T) iff [p_min,p_max] is nonempty, where A0, B0 are the
  p-free parts of A and B.

  Everything is proved over ℤ in Lean 4 + Mathlib; no `native_decide`.
-/
import Mathlib

namespace TopHeavyCriterion

/-- `H = n + D` (H = sum of the level Apéry counts alpha_0..alpha_{q-1}). -/
def Hf (n D : ℤ) : ℤ := n + D

/-- `m0 = H + alpha_q`. -/
def m0f (n D a : ℤ) : ℤ := Hf n D + a

/-- interior length `|L(T)| = q - 1 + delta`. -/
def LTf (q d : ℤ) : ℤ := q - 1 + d

/-- interior length `|L| = H + |L(T)|`. -/
def Lf (q n D d : ℤ) : ℤ := Hf n D + LTf q d

/-- multiplicity `m = H + alpha_q + p_q`. -/
def mf (n D a p : ℤ) : ℤ := m0f n D a + p

/-- embedding dimension `e = n + p_q`. -/
def ef (n p : ℤ) : ℤ := n + p

/-- `A = q m - e L = -W(S) + rho`. -/
def Af (q n D a d p : ℤ) : ℤ := q * mf n D a p - ef n p * Lf q n D d

/-- `B = (q-1) m - (e + alpha_q) |L(T)| = -W(T) + rho`. -/
def Bf (q n D a d p : ℤ) : ℤ :=
  (q - 1) * mf n D a p - (ef n p + a) * LTf q d

/-- p-free part of `A`. -/
def A0f (q n D a d : ℤ) : ℤ := (q - n) * D + q * a - n * (n - 1 + d)

/-- p-free part of `B`. -/
def B0f (q n D a d : ℤ) : ℤ := (q - 1) * D - (n + a) * d

/-- exact ceiling division `⌈a/b⌉` for `b > 0` (Lean's `/` on ℤ is floor). -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

/-- The `p`-dependence of `A` (identity (3.1) of the report). -/
theorem A_eq (q n D a d p : ℤ) :
    Af q n D a d p = A0f q n D a d - p * (Hf n D + d - 1) := by
  simp only [Af, A0f, mf, ef, Lf, LTf, m0f, Hf]
  ring

/-- The `p`-dependence of `B` (identity (3.2) of the report). -/
theorem B_eq (q n D a d p : ℤ) :
    Bf q n D a d p = B0f q n D a d - p * d := by
  simp only [Bf, B0f, mf, ef, LTf, m0f, Hf]
  ring

/-- `A0 - B0 = alpha_q (q + delta) - (n-1) H`. -/
theorem A0_sub_B0 (q n D a d : ℤ) :
    A0f q n D a d - B0f q n D a d = a * (q + d) - (n - 1) * Hf n D := by
  simp only [A0f, B0f, Hf]
  ring

/-- Fully expanded `A`. -/
theorem A_expand (q n D a d p : ℤ) :
    Af q n D a d p = (q - n) * D + q * a - n * (n - 1 + d) - p * (n + D + d - 1) := by
  simp only [Af, mf, ef, Lf, LTf, m0f, Hf]
  ring

/-- Fully expanded `B`. -/
theorem B_expand (q n D a d p : ℤ) :
    Bf q n D a d p = (q - 1) * D - (n + a) * d - p * d := by
  simp only [Bf, mf, ef, LTf, m0f, Hf]
  ring

/-- Fully expanded multiplicity. -/
theorem m_expand (n D a p : ℤ) : mf n D a p = n + D + a + p := by
  simp only [mf, m0f, Hf]

/-- Admissible `rho` for given `A, B, m`: exactly the integers
`max 0 B <= rho <= min (A-1) (m-1)`. -/
theorem rho_iff (A B m : ℤ) :
    (∃ r : ℤ, 0 ≤ r ∧ r ≤ m - 1 ∧ r < A ∧ B ≤ r) ↔
      max 0 B ≤ min (A - 1) (m - 1) := by
  constructor
  · rintro ⟨r, h0, hm, hA, hB⟩
    exact max_le (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  · intro h
    refine ⟨max 0 B, le_max_left _ _, le_trans h (min_le_right _ _), ?_, le_max_right _ _⟩
    exact lt_of_le_of_lt (le_trans h (min_le_left _ _)) (by omega)

/-- **Exact criterion, division-free form.**  For integers `q, n, D, a, d` with
`0 ≤ d`, `1 ≤ a`, `2 ≤ H = n + D`, there exist integers `p ≥ 0` and
`rho ∈ [0, m-1]` with `W(S) = rho - A < 0 ≤ W(T) = rho - B` iff the three
linear inequalities
  `B0 - m0 + 1 ≤ p (d+1)`,  `p (H+d-1) ≤ A0 - 1`,  `p (H-1) ≤ A0 - B0 - 1`
have a common integer solution `p ≥ 0`. -/
theorem criterion_iff (q n D a d : ℤ) (hd : 0 ≤ d) (ha : 1 ≤ a) (hH : 2 ≤ Hf n D) :
    (∃ p r : ℤ, 0 ≤ p ∧ 0 ≤ r ∧ r ≤ mf n D a p - 1 ∧ r < Af q n D a d p ∧
        Bf q n D a d p ≤ r) ↔
      ∃ p : ℤ, 0 ≤ p ∧ B0f q n D a d - m0f n D a + 1 ≤ p * (d + 1) ∧
        p * (Hf n D + d - 1) ≤ A0f q n D a d - 1 ∧
        p * (Hf n D - 1) ≤ A0f q n D a d - B0f q n D a d - 1 := by
  have hH' : 2 ≤ n + D := hH
  have hd1 : ∀ p : ℤ, p * (d + 1) = p * d + p := fun p => by ring
  constructor
  · rintro ⟨p, r, hp, hr0, hrm, hrA, hBr⟩
    refine ⟨p, hp, ?_, ?_, ?_⟩
    · -- B <= m-1
      have h : Bf q n D a d p ≤ mf n D a p - 1 := le_trans hBr hrm
      rw [B_expand, m_expand] at h
      rw [hd1 p]
      simp only [B0f, m0f, Hf]
      nlinarith
    · -- A >= 1
      have h : 1 ≤ Af q n D a d p := by omega
      rw [A_expand] at h
      have h0 : (0:ℤ) ≤ p * (n + D + d - 1) := by
        have h0' : (0:ℤ) ≤ n + D + d - 1 := by omega
        exact mul_nonneg hp h0'
      simp only [A0f, Hf]
      nlinarith
    · -- A >= B + 1
      have h : Bf q n D a d p + 1 ≤ Af q n D a d p := by omega
      rw [A_expand, B_expand] at h
      simp only [A0f, B0f, Hf]
      nlinarith
  · rintro ⟨p, hp, h1, h2, h3⟩
    have hAexp : 1 ≤ Af q n D a d p := by
      rw [A_expand]
      simp only [A0f, Hf] at h2
      nlinarith
    have hABexp : Bf q n D a d p + 1 ≤ Af q n D a d p := by
      rw [A_expand, B_expand]
      simp only [A0f, B0f, Hf] at h3
      nlinarith
    have hBmexp : Bf q n D a d p ≤ mf n D a p - 1 := by
      rw [B_expand, m_expand]
      simp only [B0f, m0f, Hf] at h1
      rw [hd1 p] at h1
      nlinarith
    have hm1 : (0:ℤ) ≤ mf n D a p - 1 := by
      rw [m_expand]; omega
    refine ⟨p, max 0 (Bf q n D a d p), hp, le_max_left _ _, ?_, ?_, le_max_right _ _⟩
    · exact max_le hm1 hBmexp
    · rcases le_total 0 (Bf q n D a d p) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega

/-- Ceiling-division helper: `⌈c/k⌉ ≤ p ↔ c ≤ p k` for `k > 0`. -/
theorem cdiv_le_iff (c k p : ℤ) (hk : 0 < k) : cdiv c k ≤ p ↔ c ≤ p * k := by
  simp only [cdiv]
  constructor
  · intro h
    have h' : -p ≤ (-c) / k := by omega
    have := (Int.le_ediv_iff_mul_le (a := -p) (b := -c) (c := k) hk).1 h'
    nlinarith
  · intro h
    have h' : -p ≤ (-c) / k :=
      (Int.le_ediv_iff_mul_le (a := -p) (b := -c) (c := k) hk).2 (by nlinarith)
    omega

/-- **Exact criterion, floor/ceil form** (Theorem 3.1 (3.3) of the report). -/
theorem criterion_interval (q n D a d : ℤ) (hd : 0 ≤ d) (hH : 2 ≤ Hf n D) :
    (∃ p : ℤ, 0 ≤ p ∧ B0f q n D a d - m0f n D a + 1 ≤ p * (d + 1) ∧
        p * (Hf n D + d - 1) ≤ A0f q n D a d - 1 ∧
        p * (Hf n D - 1) ≤ A0f q n D a d - B0f q n D a d - 1) ↔
      max 0 (cdiv (B0f q n D a d - m0f n D a + 1) (d + 1)) ≤
        min ((A0f q n D a d - 1) / (Hf n D + d - 1))
          ((A0f q n D a d - B0f q n D a d - 1) / (Hf n D - 1)) := by
  have hδ1 : (0:ℤ) < d + 1 := by omega
  have hA1 : (0:ℤ) < Hf n D + d - 1 := by simp only [Hf] at hH ⊢; omega
  have hB1 : (0:ℤ) < Hf n D - 1 := by simp only [Hf] at hH ⊢; omega
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    have hp1 : cdiv (B0f q n D a d - m0f n D a + 1) (d + 1) ≤ p :=
      (cdiv_le_iff _ _ _ hδ1).2 h1
    have hp2 : p ≤ (A0f q n D a d - 1) / (Hf n D + d - 1) :=
      (Int.le_ediv_iff_mul_le hA1).2 h2
    have hp3 : p ≤ (A0f q n D a d - B0f q n D a d - 1) / (Hf n D - 1) :=
      (Int.le_ediv_iff_mul_le hB1).2 h3
    exact le_trans (max_le hp hp1) (le_min hp2 hp3)
  · intro h
    refine ⟨max 0 (cdiv (B0f q n D a d - m0f n D a + 1) (d + 1)), le_max_left _ _, ?_, ?_, ?_⟩
    · exact (cdiv_le_iff _ _ _ hδ1).1 (le_max_right _ _)
    · exact (Int.le_ediv_iff_mul_le hA1).1 (le_trans h (min_le_left _ _))
    · exact (Int.le_ediv_iff_mul_le hB1).1 (le_trans h (min_le_right _ _))

/-- Necessary inequality (3.5): `(q-n) D + q a ≥ n (n-1+d) + 1`. -/
theorem necessary_ineq1 (q n D a d p r : ℤ)
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hr0 : 0 ≤ r) (hr : r < Af q n D a d p)
    (hH : 2 ≤ Hf n D) :
    (q - n) * D + q * a ≥ n * (n - 1 + d) + 1 := by
  have hH' : 2 ≤ n + D := hH
  have hA : 1 ≤ Af q n D a d p := by omega
  rw [A_expand] at hA
  have h : (q - n) * D + q * a - n * (n - 1 + d) ≥ 1 := by
    have hp0 : (0:ℤ) ≤ p * (n + D + d - 1) := by
      have : (0:ℤ) ≤ n + D + d - 1 := by omega
      exact mul_nonneg hp this
    nlinarith
  omega

/-- Necessary inequality (3.6): `a (q + d) > (n-1) H`. -/
theorem necessary_ineq2 (q n D a d p r : ℤ)
    (hp : 0 ≤ p) (hr0 : 0 ≤ r) (hr : r < Af q n D a d p) (hB : Bf q n D a d p ≤ r)
    (hH : 2 ≤ Hf n D) :
    a * (q + d) > (n - 1) * Hf n D := by
  have hH' : 2 ≤ n + D := hH
  have hAB : Bf q n D a d p + 1 ≤ Af q n D a d p := by omega
  rw [A_expand, B_expand] at hAB
  have h0 : a * (q + d) - (n - 1) * Hf n D ≥ 1 := by
    simp only [Hf]
    have hp0 : (0:ℤ) ≤ p * (n + D - 1) := by
      have : (0:ℤ) ≤ n + D - 1 := by omega
      exact mul_nonneg hp this
    nlinarith
  omega

/-- The witness choice `rho = max 0 B` at any feasible `p` really works. -/
theorem witness_rho (q n D a d p : ℤ) (hp : 0 ≤ p) (_hd : 0 ≤ d) (ha : 1 ≤ a)
    (hH : 2 ≤ Hf n D)
    (h1 : B0f q n D a d - m0f n D a + 1 ≤ p * (d + 1))
    (h2 : p * (Hf n D + d - 1) ≤ A0f q n D a d - 1)
    (h3 : p * (Hf n D - 1) ≤ A0f q n D a d - B0f q n D a d - 1) :
    0 ≤ max 0 (Bf q n D a d p) ∧
      max 0 (Bf q n D a d p) ≤ mf n D a p - 1 ∧
      max 0 (Bf q n D a d p) < Af q n D a d p ∧
      Bf q n D a d p ≤ max 0 (Bf q n D a d p) := by
  have hH' : 2 ≤ n + D := hH
  have hd1 : p * (d + 1) = p * d + p := by ring
  have hA : 1 ≤ Af q n D a d p := by
    rw [A_expand]; simp only [A0f, Hf] at h2; nlinarith
  have hAB : Bf q n D a d p + 1 ≤ Af q n D a d p := by
    rw [A_expand, B_expand]; simp only [A0f, B0f, Hf] at h3; nlinarith
  have hBm : Bf q n D a d p ≤ mf n D a p - 1 := by
    rw [B_expand, m_expand]
    simp only [B0f, m0f, Hf] at h1
    rw [hd1] at h1
    nlinarith
  have hm1 : (0:ℤ) ≤ mf n D a p - 1 := by rw [m_expand]; omega
  refine ⟨le_max_left _ _, ?_, ?_, le_max_right _ _⟩
  · exact max_le hm1 hBm
  · rcases le_total 0 (Bf q n D a d p) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega

/-! ### Depth-4 concentrated `n = 3` arithmetic (Theorem B stratum)

Here `q = 4`, `n = 3`, the profile is concentrated `(3,0,0)`, so
`p_1 = 3`, `p_2 = p_3 = 0`, `alpha_1 = p_1 - 1 = 2`, `alpha_2, alpha_3,
alpha_4` are the free level counts, `p_4 = p`.  Then
`H = 1 + 2 + alpha_2 + alpha_3`, `|L| = 4 + 3*2 + 2*alpha_2 + alpha_3`,
`d_4 = H + alpha_4`, `|L(T)| = |L| - H`, `D = H - n = alpha_2 + alpha_3`,
`delta = |L(T)| - 3 = 4 + alpha_2`.
-/

/-- `H = 3 + a2 + a3` in the concentrated `q=4, n=3` stratum. -/
theorem q4n3_H (a2 a3 : ℤ) : Hf 3 (a2 + a3) = 3 + a2 + a3 := by
  simp only [Hf]; ring

/-- Interior length `|L| = 10 + 2 a2 + a3` with `delta = 4 + a2`. -/
theorem q4n3_L (a2 a3 : ℤ) : Lf 4 3 (a2 + a3) (4 + a2) = 10 + 2 * a2 + a3 := by
  simp only [Lf, Hf, LTf]; ring

/-- `|L(T)| = 7 + a2`, i.e. `delta = 4 + a2`. -/
theorem q4n3_LT (a2 : ℤ) : LTf 4 (4 + a2) = 7 + a2 := by
  simp only [LTf]; ring

/-- The `W_0` identity of Theorem B: `W_0 = rho + 18 + 2 a2 - a3 - 4 a4`. -/
theorem q4n3_W0 (a2 a3 a4 rho : ℤ) :
    rho + 18 + 2 * a2 - a3 - 4 * a4 =
      (3 : ℤ) * (10 + 2 * a2 + a3) - 4 * (3 + a2 + a3 + a4) + rho := by
  ring

/-- In the rigid signature `(a2,a3,a4) = (0,3,4)` the criterion forces
`p_4 = 0` (hence `m = 10`, contradicting `m >= 20`). -/
theorem rigid_signature_p_zero (p : ℤ) (hp : 0 ≤ p)
    (h2 : p * (Hf 3 3 + 4 - 1) ≤ A0f 4 3 3 4 4 - 1) : p = 0 := by
  have hA : A0f 4 3 3 4 4 - 1 = 0 := by
    simp only [A0f]; norm_num
  have hH : Hf 3 3 + 4 - 1 = 9 := by simp only [Hf]; norm_num
  rw [hA, hH] at h2
  nlinarith

/-- The rigid signature has `m = 10`. -/
theorem rigid_signature_m : mf 3 3 4 0 = 10 := by
  simp only [mf, m0f, Hf]; norm_num

/-- Combining: in the rigid signature `(1,2,0,3,4)` no minimal-depth
counterexample with `m >= 20` exists; any solution of the criterion has
`p_4 = 0`, `rho = 0`, `m = 10` and `W(S) = -1`. -/
theorem rigid_signature_dichotomy (p rho : ℤ) (hp : 0 ≤ p)
    (hr0 : 0 ≤ rho) (hrm : rho ≤ mf 3 3 4 p - 1)
    (hrA : rho < Af 4 3 3 4 4 p) (hB : Bf 4 3 3 4 4 p ≤ rho)
    (h2 : p * (Hf 3 3 + 4 - 1) ≤ A0f 4 3 3 4 4 - 1) :
    p = 0 ∧ rho = 0 ∧ mf 3 3 4 p = 10 ∧ Af 4 3 3 4 4 p = 1 := by
  have hp0 : p = 0 := rigid_signature_p_zero p hp h2
  subst hp0
  have hA : Af 4 3 3 4 4 0 = 1 := by
    rw [A_eq]; simp only [A0f, Hf]; norm_num
  have hrho : rho = 0 := by
    rw [hA] at hrA
    omega
  exact ⟨rfl, hrho, rigid_signature_m, hA⟩

/-- Coefficients of the criterion in the rigid stratum `(q,n,D,a,d)=(4,3,3,4,4)`. -/
theorem rigid_signature_A0 : A0f 4 3 3 4 4 = 1 := by simp only [A0f]; norm_num
theorem rigid_signature_B0 : B0f 4 3 3 4 4 = -19 := by simp only [B0f]; norm_num

/-! ### Completion identity and its equivalence with Wilf

With `c = q*m - rho`, `e = n + p`, `W = e*L - c`, `W_0 = n*L - q*(m-p) + rho`
(these are the definitions of `W`, `W_0` in terms of `d_q = m - p_q`), one has
`W = W_0 + p*(L-q)` and `q*W = L*W_0 - (L-q)*(n*L-c)`; hence for `q > 0`
the completion inequality `L*W_0 >= (L-q)*(n*L-c)` is equivalent to `W >= 0`.
-/

/-- `W = W_0 + p_q (|L| - q)`. -/
theorem wilf_decomposition (n p L q m rho : ℤ) :
    (n + p) * L - (q * m - rho) =
      (n * L - q * (m - p) + rho) + p * (L - q) := by ring

/-- `q W = |L| W_0 - (|L| - q)(n |L| - c)`. -/
theorem completion_identity (n p L q m rho : ℤ) :
    q * ((n + p) * L - (q * m - rho)) =
      L * (n * L - q * (m - p) + rho)
        - (L - q) * (n * L - (q * m - rho)) := by ring

/-- For `q > 0`: `|L| W_0 >= (|L| - q)(n|L| - c)  <->  W >= 0`. -/
theorem completion_iff_wilf (n p L q m rho : ℤ) (hq : 0 < q) :
    L * (n * L - q * (m - p) + rho) >= (L - q) * (n * L - (q * m - rho)) ↔
      0 ≤ (n + p) * L - (q * m - rho) := by
  have h := completion_identity n p L q m rho
  constructor
  · intro hge
    nlinarith
  · intro hW
    nlinarith

end TopHeavyCriterion
