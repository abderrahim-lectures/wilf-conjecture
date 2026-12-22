import Mathlib

/-!
# Top-heavy conductor-truncation arithmetic (member m4, swarm smxwagqtv)

Self-contained integer-arithmetic layer, proved in Lean 4 with Mathlib.
The semigroup-level facts that feed these hypotheses are proved elsewhere in
the project (`results/wilf-completion.md` §2b, `research/wilf-completion/m7-proof.md`,
`results/general-profiles.md` §1); this file machine-checks every arithmetic
identity and implication used in the top-heavy branch of conductor truncation.

Conventions (all quantities are integers):
* `q` depth, `m` multiplicity, `c` conductor, `rho = q*m - c`,
* `n = |P cap L|`, `pq = p_q`, `pq1 = p_{q-1}`,
* `H = sum_{i=0}^{q-1} alpha_i = d_q - alpha_q`, `aq = alpha_q`,
* `L = |L(S)|`, `LT = |L(T)|`, `e = n + pq`.

The conductor truncation is `T = (S cap [0, c-m)) union [c-m, infty)`; the
semigroup-level theorem (`results/wilf-completion.md` §2b) gives
`LT = L - H`, `e(T) = e + aq`, `c(T) = c - m`, `n(T) = n - pq1`,
`d_q(S) = H + aq`, `d_{q-1}(T) = H - pq1`.
-/

namespace WilfTopHeavy

/-! ## 1. Completion identities -/

/-- `W(S) = e |L| - c` with `e = n + p_q`. -/
def W (e L c : ℤ) : ℤ := e * L - c

/-- `W_0(S) = n |L| - c + q p_q`. -/
def W0 (n L c q pq : ℤ) : ℤ := n * L - c + q * pq

/-- The exact completion identities of `results/wilf-completion.md` §1. -/
theorem completion_identities (n L c q pq : ℤ) :
    W (n + pq) L c = W0 n L c q pq + pq * (L - q) ∧
    q * W (n + pq) L c = L * W0 n L c q pq - (L - q) * (n * L - c) := by
  constructor <;> simp [W, W0] <;> ring

/-- Equivalent deficit form: `W = p_q |L| - (c - n|L|)`. -/
theorem W_eq_pq_mul_L_sub_deficit (n L c pq : ℤ) :
    W (n + pq) L c = pq * L - (c - n * L) := by
  simp [W]; ring

/-- Near-miss rewrite: `W_0 < 0 ↔ q p_q < c - n |L|`. -/
theorem near_miss_rewrite (n L c q pq W0v : ℤ)
    (hW0 : W0v = n * L - c + q * pq) :
    W0v < 0 ↔ q * pq < c - n * L := by
  constructor <;> intro h <;> linarith

/-- `W < 0 ↔ p_q |L| < c - n |L|` in the near-miss range. -/
theorem W_neg_iff (n L c pq Wv : ℤ)
    (hW : Wv = (n + pq) * L - c) :
    Wv < 0 ↔ pq * L < c - n * L := by
  constructor <;> intro h <;> linarith

/-! ## 2. Conductor-truncation identities -/

/-- `W_0(S)` written through `d_q = H + aq`. -/
def W0S (n L q H aq rho : ℤ) : ℤ := n * L - q * (H + aq) + rho

/-- `W_0(T)` written through `n(T) = n - pq1`, `d_{q-1}(T) = H - pq1`. -/
def W0T (n pq1 H LT q rho : ℤ) : ℤ :=
  (n - pq1) * LT - (q - 1) * (H - pq1) + rho

/-- General-profile conductor-truncation identity for `W_0` (exact). -/
theorem W0_truncation (q n pq1 H aq L LT rho : ℤ)
    (hL : LT = L - H) :
    W0S n L q H aq rho - W0T n pq1 H LT q rho
      = pq1 * L + (n - pq1 - 1) * H - q * aq - (q - 1) * pq1 := by
  unfold W0S W0T
  rw [hL]
  ring

/-- General conductor-truncation identity for `W` (exact):
if `e(T) = e + aq`, `c(T) = c - m` and `|L| = LT + H`, then
`W(S) - W(T) = e H - m - aq LT`. -/
theorem W_truncation (e aq LT c m H : ℤ) :
    ((e * (LT + H) - c) - ((e + aq) * LT - (c - m))) = e * H - m - aq * LT := by
  ring

/-- Expanded form used in the top-heavy branch: with `e = n + pq`,
`m = H + aq + pq` and `|L| = LT + H`,
`W(S) = W(T) + (n-1) H + pq (H-1) - aq (LT + 1)`. -/
theorem W_truncation_expanded_form (n pq H aq LT c WTv : ℤ)
    (hW : WTv = (n + pq + aq) * LT - (c - (H + aq + pq))) :
    ((n + pq) * (LT + H) - c) - WTv
      = (n - 1) * H + pq * (H - 1) - aq * (LT + 1) := by
  rw [hW]; ring

/-- The `W` truncation identity specialized to `e = n + pq`, `m = H + aq + pq`,
`|L| = LT + H` in the form used for the top-heavy reduction. -/
theorem W_truncation_rel (n pq H aq LT c m : ℤ)
    (hm : m = H + aq + pq) :
    ((n + pq) * (LT + H) - c) = ((n + pq + aq) * LT - (c - m))
      + ((n + pq) * H - m - aq * LT) := by
  subst hm; ring

/-! ## 3. Top-heavy reduction -/

/-- `e H - m = (n-1) H + pq (H-1) ≥ 0` when `aq = 0`, `n ≥ 1`, `H ≥ 1`,
`pq ≥ 0` (with `e = n + pq`, `m = H + aq + pq`). -/
theorem eH_sub_m_nonneg (n pq H aq : ℤ) (hn : 1 ≤ n) (hpq : 0 ≤ pq)
    (hH : 1 ≤ H) (haq : aq = 0) :
    0 ≤ (n + pq) * H - (H + aq + pq) := by
  subst haq
  nlinarith [mul_nonneg hpq (by linarith : (0 : ℤ) ≤ H - 1)]

/-- Top-heavy reduction: if `W(S) = W(T) + e H - m - aq LT`, `W(T) ≥ 0`,
`aq = 0`, `n ≥ 1`, `H ≥ 1`, `pq ≥ 0`, then `W(S) ≥ 0`. -/
theorem top_heavy_reduction (n pq H aq LT WSv WTv : ℤ)
    (hn : 1 ≤ n) (hpq : 0 ≤ pq) (hH : 1 ≤ H)
    (hrel : WSv = WTv + ((n + pq) * H - (H + aq + pq) - aq * LT))
    (hWT : 0 ≤ WTv) (haq : aq = 0) : 0 ≤ WSv := by
  subst haq
  have h := eH_sub_m_nonneg n pq H 0 hn hpq hH rfl
  rw [hrel]; linarith

/-- Contrapositive form: a minimal-depth counterexample is top-heavy.
If `W(S) < 0 ≤ W(T)`, the truncation relation holds and `0 ≤ aq`, then
`1 ≤ aq`. -/
theorem top_heavy_of_counterexample (n pq H aq LT WSv WTv : ℤ)
    (hn : 1 ≤ n) (hpq : 0 ≤ pq) (hH : 1 ≤ H) (haq0 : 0 ≤ aq)
    (hrel : WSv = WTv + ((n + pq) * H - (H + aq + pq) - aq * LT))
    (hWT : 0 ≤ WTv) (hWS : WSv < 0) : 1 ≤ aq := by
  by_contra h
  have haq : aq = 0 := by omega
  have h' := top_heavy_reduction n pq H aq LT WSv WTv hn hpq hH hrel hWT haq
  omega

/-! ## 4. Master inequality from `W(S) < 0 ≤ W(T)` -/

/-- If `W(S) < 0 ≤ W(T)` with `W(S) = e (LT + H) - c`, `c = q m - rho`,
`W(T) = (e + aq) LT - (c - m)`, then `e H (e + aq) < m (e + q aq)`. -/
theorem master_inequality (q m rho e aq H LT : ℤ)
    (he : 0 ≤ e) (heaq : 0 < e + aq) (haq : 0 ≤ aq) (_hH : 0 ≤ H)
    (hrho : 0 ≤ rho)
    (hS : e * (LT + H) < q * m - rho)
    (hT : (q - 1) * m - rho ≤ (e + aq) * LT) :
    e * H * (e + aq) < m * (e + q * aq) := by
  have h1 : e * LT < q * m - rho - e * H := by linarith
  have h2 : (e + aq) * (e * LT) < (e + aq) * (q * m - rho - e * H) :=
    mul_lt_mul_of_pos_left h1 heaq
  have h3 : e * ((q - 1) * m - rho) ≤ e * ((e + aq) * LT) :=
    mul_le_mul_of_nonneg_left hT he
  have h4 : e * H * (e + aq) < m * (e + q * aq) - aq * rho := by
    nlinarith [h2, h3]
  nlinarith [h4, mul_nonneg haq hrho]

/-- A useful corollary: if `0 ≤ rho`, then `e H (e + aq) < m (e + q aq)`
implies `e H (e + aq) < m (e + q aq)` and hence the constraint is sharp. -/
theorem master_inequality_consequence (q m rho e aq H LT : ℤ)
    (he : 0 ≤ e) (heaq : 0 < e + aq) (haq : 0 ≤ aq) (hH : 0 ≤ H)
    (hrho : 0 ≤ rho)
    (hS : e * (LT + H) < q * m - rho)
    (hT : (q - 1) * m - rho ≤ (e + aq) * LT) :
    e * H < m * (e + q * aq) := by
  have h := master_inequality q m rho e aq H LT he heaq haq hH hrho hS hT
  have heH : 0 ≤ e * H := mul_nonneg he hH
  nlinarith [h, heH, heaq]

end WilfTopHeavy
