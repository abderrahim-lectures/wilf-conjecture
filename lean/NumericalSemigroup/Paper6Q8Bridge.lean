import NumericalSemigroup.Paper6Q8LP
import NumericalSemigroup.N2FinalConditional

/-!
# Paper 6: assembly of Lemma `lem:q8lp` from the finite LP certificate

This module isolates the two inputs of Lemma `lem:q8lp` of Paper 6
(`papers/wilf-corrected-concentrated-bound.tex`, Section `sec:depth8`):

* `Q8SemanticReduction` — the analytic reduction from a numerical semigroup
  `S` with `q = 8`, `p_7 = 0`, `3 ≤ n ≤ 8` to a profile-cell integer feasible
  point `(x, z)` of `Paper6Q8.Q8Feasible` whose linear objective `Lin` is at
  most the gap `W_0(S) - Φ_8(n)`;
* `Paper6Q8.Q8LPCertificate` — the finite exact dual/branch-tree statement
  checked in `research/formalization-paper6/verify_q8lp.py`.

From the two, `-1 < Lin ≤ G_8(S)` and integrality of `G_8(S)` give
`0 ≤ G_8(S)`, i.e. `Φ_8(n) ≤ W_0(S)`.  No extra assumption is hidden: the
finite certificate enters as an explicit `Prop` hypothesis, never as an axiom.
-/

open scoped BigOperators

namespace Paper6Q8

/-- The analytic semantic reduction for `lem:q8lp`: from a depth-eight
semigroup with `p_7 = 0` and `3 ≤ n ≤ 8`, produce its profile `p`, a Farey
cell `c` containing `ρ/m`, and an integer feasible point `(x,z)` of the LP
relaxation whose objective `Lin` is at most the exact gap
`W_0(S) - Φ_8(|P ∩ L|)`. -/
def Q8SemanticReduction : Prop :=
  ∀ S : NumericalSemigroup.NS,
    S.q = 8 → S.p 7 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      ∃ (p : Fin 6 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (z : ℕ → ℕ → ℕ),
        IsQ8Profile p ∧ c ∈ cells ∧ Q8Feasible p c x z ∧
          Lin p c x ≤
            (((S.W0 - NumericalSemigroup.FinalConditional.Phi 8 S.Pleft.card : ℤ)) : ℚ)

/-- **Lemma `lem:q8lp`**, conditional on the analytic semantic reduction and
the exact finite LP certificate: for every numerical semigroup `S` with
`q(S) = 8`, `p_7(S) = 0` and `3 ≤ |P ∩ L| ≤ 8`, one has
`W_0(S) ≥ Φ_8(|P ∩ L|)`. -/
theorem lem_q8lp_of_semantic
    (hsem : Q8SemanticReduction) (hcert : Q8LPCertificate) :
    ∀ S : NumericalSemigroup.NS, S.q = 8 → S.p 7 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      NumericalSemigroup.FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
  intro S hq hp7 hn3 hn8
  -- Obtain the profile-cell feasible point from the analytic reduction.
  obtain ⟨p, c, x, z, hp, hc, hfeas, hlin⟩ := hsem S hq hp7 hn3 hn8
  -- Apply the finite certificate: the LP objective is strictly above `-1`.
  have hgt : (-1 : ℚ) < Lin p c x := hcert p hp c hc x z hfeas
  -- Combine with `Lin ≤ G_8(S)` to get `-1 < G_8(S)` in `ℚ`.
  have hGQ : (-1 : ℚ) <
      (((S.W0 - NumericalSemigroup.FinalConditional.Phi 8 S.Pleft.card : ℤ)) : ℚ) :=
    lt_of_lt_of_le hgt hlin
  -- Since `G_8(S)` is an integer, `-1 < G_8(S)` forces `0 ≤ G_8(S)`.
  have hGZ : (-1 : ℤ) <
      S.W0 - NumericalSemigroup.FinalConditional.Phi 8 S.Pleft.card := by
    exact_mod_cast hGQ
  -- Rearrange to the paper's inequality `Φ_8(n) ≤ W_0(S)`.
  omega

end Paper6Q8
