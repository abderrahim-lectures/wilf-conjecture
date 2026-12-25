import NumericalSemigroup.Paper28Witnesses
import NumericalSemigroup.Paper28TreeCertificates
import NumericalSemigroup.Paper28Family

/-!
# Paper 28: single-declaration wrappers for composite paper statements

Several paper statements are conjunctions of identities proved in separate
lemmas of the companion modules.  This module packages them as one Lean
theorem each, with the same hypotheses, so that the status table has a single
declaration per paper label.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper28

open Sumsets TreeTransforms

/-- **Theorem `thm:carrykunz`** (packaged): the carry-Kunz residue inequality,
the carried-sum level bound, and the cumulative level-set inclusion. -/
theorem carrykunz (S : NS) :
    (∀ a b : ℕ, a < S.mult → b < S.mult →
      (ell S ((a + b) % S.mult) : ℤ) ≤
        (ell S a : ℤ) + (ell S b : ℤ) + kappaRes S a b) ∧
    (∀ i j : ℕ, ∀ x y : ℤ, x ∈ A S i → y ∈ A S j →
      carrySum S x y ∈ A S (ell S (resOf S (carrySum S x y))) ∧
      (ell S (resOf S (carrySum S x y)) : ℤ) ≤
        min (S.q : ℤ) ((i : ℤ) + (j : ℤ) + kappaXY S x y)) ∧
    (∀ a b : ℕ, a + b + 1 ≤ S.q - 1 →
      sumsetMod S.mult (Lcum S a) (Lcum S b) ⊆ Lcum S (a + b + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    exact carrykunz_res_ineq S ha hb
  · intro i j x y hx hy
    exact carrykunz_carry S hx hy
  · intro a b hab
    exact carrykunz_Lcum_subset S a b hab

/-- **Lemma `lem:btransform`** (packaged): the B-transform preserves `c` and
`|L|`, and `W(B(S)) = W(S) + (e(B(S))-e(S)) |L(S)| ≥ W(S)`. -/
theorem btransform {S T : NS} (h : IsBStep S T) :
    T.W = S.W + ((T.embeddingDim : ℤ) - (S.embeddingDim : ℤ)) *
        (S.L.card : ℤ) ∧ S.W ≤ T.W :=
  ⟨BStep_W_eq h, BStep_W_ge h⟩

/-- **Theorem `thm:cistoremark511`** (packaged): the explicit semigroup `T`
has genus 20, `|L| = 18`, `m = 12`, `c = 38`, `e = 7`, `ρ = 10`, `W = 88`;
its unique `A`-child is `S` with `e = 8` and `W = 106`; hence every child has
larger embedding dimension than `T`. -/
theorem cistoremark511 :
    nsT.genus = 20 ∧ nsT.L.card = 18 ∧ nsT.mult = 12 ∧
    nsT.conductor = 38 ∧ nsT.embeddingDim = 7 ∧ nsT.rho = 10 ∧
    nsT.W = 88 ∧ IsAStep nsS nsT ∧ nsS.embeddingDim = 8 ∧
    nsS.W = 106 ∧
    (∀ U : NS, IsAStep U nsT → U = nsS) ∧
    (∀ U : NS, IsAStep U nsT → nsT.embeddingDim < U.embeddingDim) := by
  refine ⟨nsT_g, nsT_L, nsT_mult, nsT_c, nsT_e, nsT_rho, nsT_W,
    nsS_isAStep_nsT, nsS_e, nsS_W, ?_, ?_⟩
  · intro U hU
    exact nsS_unique_A_child U hU
  · intro U hU
    have hUS : U = nsS := nsS_unique_A_child U hU
    rw [hUS, nsT_e, nsS_e]
    norm_num

end Paper28
end NumericalSemigroup
