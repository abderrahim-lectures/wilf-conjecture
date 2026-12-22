import Mathlib

/-!
# Depth-4 concentrated `n = 3` near-miss classification in the interval region
(member m4, swarm smxwagqtv)

Arithmetic corollary of the structural theorem of
`research/wilf-completion/m7-proof.md` (Lemma 2.1): for a concentrated
depth-4 semigroup with `n = |P ∩ L| = 3`, `D = X_1 - m = {α < β}` and
`2α ≥ m`, `2β < m + α`, one has
`α_2 = 0`, `α_3 ∈ {2,3}` (`α_3 = |2D| - [m ∈ 2D]`), `α_4 ≤ 4`.
Then `W_0 = 18 - α_3 - 4 α_4 + rho ≥ -1`, with equality iff
`rho = 0`, `α_3 = 3`, `α_4 = 4`; in the equality case
`|L| = 13`, `d_4 = 10`, `p_4 = m - 10`, `e = m - 7`, `W = 9m - 91 ≥ 8`.
-/

namespace RegionQ4

/-- `W_0 = 3 |L| - 4 d_4 + rho` with `|L| = 10 + u` and `d_4 = 3 + u + v`
in the concentrated depth-4 `n=3` interval region, where `u = α_3 ≤ 3`
and `v = α_4 ≤ 4`. -/
theorem W0_region (u v rho : ℤ) (_hu0 : 0 ≤ u) (hu3 : u ≤ 3)
    (_hv0 : 0 ≤ v) (hv4 : v ≤ 4) (hrho : 0 ≤ rho) :
    -1 ≤ 3 * (10 + u) - 4 * (3 + u + v) + rho := by
  linarith

/-- Equality classification in the region. -/
theorem W0_region_eq (u v rho : ℤ) (_hu0 : 0 ≤ u) (hu3 : u ≤ 3)
    (_hv0 : 0 ≤ v) (hv4 : v ≤ 4) (hrho : 0 ≤ rho)
    (h : 3 * (10 + u) - 4 * (3 + u + v) + rho = -1) :
    rho = 0 ∧ u = 3 ∧ v = 4 := by
  have h1 : u + 4 * v = 19 + rho := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- In the equality case, `|L| = 13`, `d_4 = 10`, `p_4 = m - 10` and
`W = 9m - 91` (with `e = n + p_4 = m - 7` and `c = 4m`). -/
theorem W_equality_case (m : ℤ) :
    let u : ℤ := 3
    let v : ℤ := 4
    let L : ℤ := 10 + u
    let d4 : ℤ := 3 + u + v
    let p4 : ℤ := m - d4
    let e : ℤ := 3 + p4
    let c : ℤ := 4 * m
    L = 13 ∧ d4 = 10 ∧ p4 = m - 10 ∧ e * L - c = 9 * m - 91 := by
  intro u v L d4 p4 e c
  refine ⟨by norm_num [u, L], by norm_num [v, u, d4], by ring, ?_⟩
  ring

/-- Integer form: in the equality case `W = 9m - 91`, which is `> 0` once
`m ≥ 11` (and `m = 10` would give `W = -1`, excluded by `e ≤ 4 ⇒ W ≥ 0`,
Svoray 2026 Thm A(3), since then `e = 3`). -/
theorem W_positive_equality_case (m : ℤ) (hm : 11 ≤ m) :
    0 < 9 * m - 91 := by
  linarith

/-- The rigid invariant vector in the equality case. -/
theorem invariant_vector :
    (3 : ℤ) * 13 - 4 * 10 + 0 = -1 ∧ (13 : ℤ) - 4 = 9 ∧
    (3 : ℤ) + (10 - 10) = 3 := by
  norm_num

end RegionQ4
