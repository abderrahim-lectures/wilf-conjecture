import NumericalSemigroup.Paper8Q9Semantic
import NumericalSemigroup.Paper8Depth9

/-!
# Paper 8 (`wilf-corrected-general-profiles`, v2): the depth-nine bridge

This module connects the concrete semantic reduction of
`Paper8Q9Semantic.lean` to the abstract finite-bridge assembly of
`Paper8Depth9.lean`, and exposes the paper-labelled declarations
`lem:q9lp` and `thm:depth9` in the `NumericalSemigroup.Paper8` namespace.

The only non-proved input is the explicit finite certificate predicate
`Paper8Q9.Q9MarginCertificate` (the exact rational dual certificates checked
by the two independent exact scripts in `research/closest-key-lemmas/`).
Every analytic and semantic step is unconditional.
-/

open scoped BigOperators
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper8

/-- The concrete semantic reduction for the depth-nine LP, obtained from the
unconditional construction `Paper8Q9.q9SemanticFeasibility`. -/
theorem concreteQ9SemanticReduction :
    Paper8Depth9.ConcreteQ9SemanticReduction := by
  intro S hq hp8 hn3 hn8
  -- Obtain the cell and the explicit semigroup point `xNat S`.
  obtain ⟨c, hc, x, hfeas, hlin⟩ :=
    Paper8Q9.q9SemanticFeasibility S hq hp8 hn3 hn8
  refine ⟨Paper8Q9.pOf S, c, x, ?_, hc, hfeas, ?_, hlin⟩
  · -- The profile is valid.
    exact Paper8Q9.isQ9Profile_pOf_semantic hq hp8 hn3 hn8
  · -- The profile sum is the number of left primitives.
    exact Paper8Q9.profileSum_pOf hq hp8

/-- **Lemma `lem:q9lp`** (Paper 8), under the explicit finite certificate
`Q9MarginCertificate`: for `q = 9`, `p_8 = 0` and `3 ≤ n ≤ 8`,
`B_9(n) + μ(n) ≤ W_0(S)`, equivalently `W_0(S) - B_9(n) ≥ μ(n)` with
`μ(3)=27/5`, `μ(4)=1264/63`, `μ(5)=673/14`, `μ(6)=90`, `μ(7)=147`,
`μ(8)=224`. -/
theorem lem_q9lp (hcert : Paper8Q9.Q9MarginCertificate) :
    ∀ S : NS, S.q = 9 → S.p 8 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      (Paper6Corrected.Bq 9 S.Pleft.card : ℚ) +
        Paper8Q9.margin S.Pleft.card ≤ (S.W0 : ℚ) := by
  intro S hq hp8 hn3 hn8
  have h := Paper8Depth9.lem_q9lp_concrete concreteQ9SemanticReduction hcert
    S hq hp8 hn3 hn8
  -- Convert `Paper8Depth9.mu` to the definitional margin table `Paper8Q9.margin`.
  have hm := Paper8Depth9.margin_eq_mu S.Pleft.card
  rw [← hm] at h
  exact h

/-- Paper-facing integer form of `lem:q9lp`: in the same range,
`W_0(S) ≥ B_9(n)`. -/
theorem lem_q9lp_bound (hcert : Paper8Q9.Q9MarginCertificate) :
    ∀ S : NS, S.q = 9 → S.p 8 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      Paper6Corrected.Bq 9 S.Pleft.card ≤ S.W0 := by
  intro S hq hp8 hn3 hn8
  have h := lem_q9lp hcert S hq hp8 hn3 hn8
  have hmargin : (0 : ℚ) ≤ Paper8Q9.margin S.Pleft.card := by
    -- All certified margins are nonnegative in the range `3..8`.
    have hn : S.Pleft.card = 3 ∨ S.Pleft.card = 4 ∨ S.Pleft.card = 5 ∨
        S.Pleft.card = 6 ∨ S.Pleft.card = 7 ∨ S.Pleft.card = 8 := by omega
    rcases hn with h | h | h | h | h | h <;>
      rw [h] <;> norm_num [Paper8Q9.margin]
  have hQ : (Paper6Corrected.Bq 9 S.Pleft.card : ℚ) ≤ (S.W0 : ℚ) := by linarith
  exact_mod_cast hQ

/-- Explicit-`n` form of **Lemma `lem:q9lp`**. -/
theorem lem_q9lp_explicit (hcert : Paper8Q9.Q9MarginCertificate) :
    ∀ S : NS, ∀ n : ℕ, S.q = 9 → S.p 8 = 0 → S.Pleft.card = n →
      3 ≤ n → n ≤ 8 →
      (Paper6Corrected.Bq 9 n : ℚ) + Paper8Q9.margin n ≤ (S.W0 : ℚ) := by
  intro S n hq hp8 hn hn3 hn8
  subst n
  exact lem_q9lp hcert S hq hp8 hn3 hn8

/-- The six certified rational margins at depth nine. -/
lemma margin_values :
    Paper8Q9.margin 3 = 27 / 5 ∧
    Paper8Q9.margin 4 = 1264 / 63 ∧
    Paper8Q9.margin 5 = 673 / 14 ∧
    Paper8Q9.margin 6 = 90 ∧
    Paper8Q9.margin 7 = 147 ∧
    Paper8Q9.margin 8 = 224 := by
  norm_num [Paper8Q9.margin]

/-- **Theorem `thm:depth9`** (Paper 8), under the explicit finite
certificate `Q9MarginCertificate`: for every numerical semigroup with
`q(S) = 9` and `1 ≤ n = |P ∩ L| ≤ 8`, one has `W_0(S) ≥ B_9(n)`. -/
theorem thm_depth9 (hcert : Paper8Q9.Q9MarginCertificate) :
    ∀ S : NS, S.q = 9 → 1 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      Paper6Corrected.Bq 9 S.Pleft.card ≤ S.W0 := by
  intro S hq hn1 hn8
  exact Paper8Depth9.thm_depth9_concrete concreteQ9SemanticReduction hcert
    S S.Pleft.card hq rfl hn1 hn8

/-- Explicit-`n` form of **Theorem `thm:depth9`**. -/
theorem thm_depth9_explicit (hcert : Paper8Q9.Q9MarginCertificate) :
    ∀ S : NS, ∀ n : ℕ, S.q = 9 → S.Pleft.card = n → 1 ≤ n → n ≤ 8 →
      Paper6Corrected.Bq 9 n ≤ S.W0 := by
  intro S n hq hn hn1 hn8
  subst n
  exact thm_depth9 hcert S hq hn1 hn8

#print axioms concreteQ9SemanticReduction
#print axioms lem_q9lp
#print axioms lem_q9lp_bound
#print axioms lem_q9lp_explicit
#print axioms margin_values
#print axioms thm_depth9
#print axioms thm_depth9_explicit

end Paper8
end NumericalSemigroup
