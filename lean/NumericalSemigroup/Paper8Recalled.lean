import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.Paper5Audit
import NumericalSemigroup.Paper5Done
import NumericalSemigroup.Paper5Assembly
import NumericalSemigroup.N2Paper4
import NumericalSemigroup.Paper31Core

/-!
# Paper 8: recalled results

This module gives stable Paper-8 names to the fifteen results recalled from
Papers 4--7, 29 and 31.  The wrappers do not introduce axioms.  Two external
inputs remain explicit hypotheses: Svoray's theorem and the sparse-range
theorem.  The large-`n` corollary also retains the all-profile induction
hypothesis needed by the existing proof at depths at least nine.

The project Apéry identities use the established range `2 ≤ S.q`; the
normalized-band statement uses `2 ≤ S.Pleft.card`, so that its denominators
are nonzero.  These are the same range conventions as `Paper5Audit` and
`Paper7Identities`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper8

/-- Recalled `prop:45`: Eliahou's two Apéry-count identities, together with
`α₀ = 1`.  The project form of these identities has the range `2 ≤ S.q`. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 := by
  exact ⟨(Paper7.prop_45 S hq).1, (Paper7.prop_45 S hq).2,
    Paper7.lem_alpha S hq |>.1⟩

/-- Recalled `prop:22`: the relation between the Wilf number and `W₀`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper7.prop_22 S

/-- Recalled `lem:expansion`: both forms of the general-profile expansion. -/
theorem lem_expansion (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ))) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) +
        ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) *
          (GeneralProfileBands.Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Jtotal S : ℤ) :=
  Paper5Audit.lem_expansion S hq

/-- Recalled `lem:phi`: the defining sum and the closed form of `Φ_q(n)`. -/
theorem lem_phi (q n : ℕ) (hq : 4 ≤ q) :
    FinalConditional.Phi q n =
      (-(n.choose 3 : ℤ) -
        ∑ r ∈ Finset.Ico 4 q, ((n + r - 2).choose r : ℤ)) ∧
    FinalConditional.Phi q n =
      (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ) :=
  Paper5Audit.lem_phi q n hq

/-- Recalled `lem:bands`: the Hilbert functions of the band quotients. -/
theorem lem_bands (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 0 = 1 ∧
    GeneralProfileBands.gBand S w 1 =
      (∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j) - 1 ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gBand S w r =
        ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
          Depth5Gen.gbeta S S.Pleft j r) :=
  Paper5Audit.lem_bands S hq w hw

/-- Recalled `lem:bandmac`: the condensed Macaulay inequalities. -/
theorem lem_bandmac (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 1 ≤ S.Pleft.card - 1 ∧
    (∀ r : ℕ, 2 ≤ r →
      r * GeneralProfileBands.gBand S w r ≤
        (GeneralProfileBands.gBand S w 1 + r - 1) *
          GeneralProfileBands.gBand S w (r - 1)) :=
  Paper5Audit.lem_bandmac S hq w hw

/-- Recalled `lem:lambda`: normalized-band inequalities and the two exact
mass identities.  As in `Paper5Audit`, `2 ≤ S.Pleft.card` makes every `B_r`
denominator nonzero. -/
theorem lem_lambda (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      0 ≤ GeneralProfileBands.gLam S r w ∧
        GeneralProfileBands.gLam S r w ≤ 1) ∧
    (∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gLam S r w ≤
        GeneralProfileBands.gLam S r (w + 1)) ∧
    (∀ r w : ℕ, 3 ≤ r → r ≤ S.q →
      GeneralProfileBands.gLam S r w ≤
        GeneralProfileBands.gLam S (r - 1) w) ∧
    (∀ r : ℕ, GeneralProfileBands.gLam S r 0 = 0) ∧
    (S.alpha S.q : ℚ) =
      ∑ r ∈ Finset.Icc 2 S.q,
        (GeneralProfileBands.gB S.Pleft.card r : ℚ) *
          (GeneralProfileBands.gLam S r (S.q + 1 - r) -
            GeneralProfileBands.gLam S r (S.q - r)) ∧
    ((∑ i ∈ Finset.range S.q, S.alpha i : ℕ) : ℚ) =
      (S.Pleft.card : ℚ) +
        ∑ r ∈ Finset.Icc 2 (S.q - 1),
          (GeneralProfileBands.gB S.Pleft.card r : ℚ) *
            GeneralProfileBands.gLam S r (S.q - r) :=
  Paper5Audit.lem_lambda S hq hn

/-- Recalled `lem:toplayer`: invariants of the cutoff semigroup and the
rational top-layer transfer inequality. -/
theorem lem_toplayer (S : NS) (hq : 4 ≤ S.q) (hs : 0 < S.p (S.q - 1)) :
    let U := TopLayerGeneral.topNS S hq
    let s := S.p (S.q - 1)
    let k := (TopLayerGeneral.lowPrims S).card
    let n := S.Pleft.card
    U.mult = S.mult ∧
    U.conductor = S.conductor ∧
    U.q = S.q ∧
    U.rho = S.rho ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → U.p j = S.p j) ∧
    U.p (S.q - 1) = 0 ∧
    n = k + s ∧
    U.Pleft.card = k ∧
    (s : ℚ) * (3 * (s : ℚ) + 1) / 2 ≤
      ((S.W0 - U.W0 : ℤ) : ℚ) +
        ((FinalConditional.Phi S.q k : ℤ) : ℚ) -
        ((FinalConditional.Phi S.q n : ℤ) : ℚ) ∧
    (2 : ℚ) ≤
      ((S.W0 - U.W0 : ℤ) : ℚ) +
        ((FinalConditional.Phi S.q k : ℤ) : ℚ) -
        ((FinalConditional.Phi S.q n : ℤ) : ℚ) :=
  Paper5Audit.lem_toplayer S hq hs

/-- The induction input consumed by the existing large-`n` truncation proof
at depth `q`.  It is deliberately all-profile: truncation does not preserve
the hypothesis that the penultimate profile entry vanishes. -/
def LargeNInductionAt (q : ℕ) : Prop :=
  ∀ T : NS, T.q = q - 1 → q + 1 ≤ T.Pleft.card →
    FinalConditional.Phi (q - 1) T.Pleft.card ≤ T.W0

/-- Recalled `cor:largen`.  Depths six, seven and eight are discharged by the
existing unconditional theorems.  At depth at least nine, `hprev` is exactly
the all-profile large-`n` induction hypothesis at depth `q - 1`; it is not
asserted as an axiom. -/
theorem cor_largen (S : NS) (hq : 6 ≤ S.q)
    (hp : S.p (S.q - 1) = 0) (hn : S.q + 1 ≤ S.Pleft.card)
    (hprev : 9 ≤ S.q → LargeNInductionAt S.q) :
    FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 := by
  by_cases hq6 : S.q = 6
  · rw [hq6]
    exact Paper5Done.thm_depth6 S hq6
  by_cases hq7 : S.q = 7
  · have hp6 : S.p 6 = 0 := by simpa [hq7] using hp
    have hn8 : 8 ≤ S.Pleft.card := by omega
    rw [hq7]
    exact Paper5Done.cor_largen_q7 S hq7 hp6 hn8
  by_cases hq8 : S.q = 8
  · have hp7 : S.p 7 = 0 := by simpa [hq8] using hp
    have hn9 : 9 ≤ S.Pleft.card := by omega
    rw [hq8]
    exact Paper5Done.cor_largen_q8 S hq8 hp7 hn9
  · have hq9 : 9 ≤ S.q := by omega
    exact Paper5Assembly.cor_largen_step S.q (by omega) (hprev hq9)
      S rfl hp hn

/-- Unconditional recalled `cor:largen` in the three currently established
base depths. -/
theorem cor_largen_base (S : NS) (hq : S.q = 6 ∨ S.q = 7 ∨ S.q = 8)
    (hp : S.p (S.q - 1) = 0) (hn : S.q + 1 ≤ S.Pleft.card) :
    FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 := by
  apply cor_largen S (by rcases hq with h | h | h <;> omega) hp hn
  intro hq9
  rcases hq with h | h | h <;> omega

/-- Recalled `thm:n2`: the two-left-primitive bound for `W₀`. -/
theorem thm_n2 (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2) :
    0 ≤ S.W0 :=
  N2Paper4.theorem_n2 S hq hn

/-- Recalled `lem:completion`: the exact completion identity. -/
theorem lem_completion (S : NS) :
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) :=
  (Paper7.lem_rewriteW S).2.2

/-- Recalled `cor:sign`: the sign criterion and the completion equivalence. -/
theorem cor_sign (S : NS) :
    ((S.Pleft.card : ℤ) * (S.L.card : ℤ) ≥ (S.conductor : ℤ) →
      S.W ≥ 0 ∧ S.W0 ≥ 0) ∧
    ((S.Pleft.card : ℤ) * (S.L.card : ℤ) < (S.conductor : ℤ) →
      (0 ≤ S.W ↔
        (S.L.card : ℤ) * S.W0 ≥
          ((S.L.card : ℤ) - (S.q : ℤ)) *
            ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)))) := by
  refine ⟨(Paper7.cor_sign S).1, ?_⟩
  intro hlt
  exact ((Paper7.cor_sign S).2 hlt).1

/-- Recalled `thm:svoray`, with Svoray's external theorem retained as the
existing explicit predicate `Paper31.RecSvoray`. -/
theorem thm_svoray (hSvoray : Paper31.RecSvoray) (S : NS)
    (hn : S.Pleft.card ≤ 4) : 0 ≤ S.W :=
  hSvoray S hn

/-- The external sparse-range theorem recalled by Paper 8.  This is a
predicate used as an explicit hypothesis, not an axiom or a proved claim. -/
def RecSparse : Prop :=
  ∀ S : NS, 4 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 3 * S.q - 1 → 0 ≤ S.W

/-- Recalled `thm:sparse`, conditional on the explicit `RecSparse` input. -/
theorem thm_sparse (hsparse : RecSparse) (S : NS)
    (hq4 : 4 ≤ S.q) (hq25 : S.q ≤ 25) (hL : S.L.card ≤ 3 * S.q - 1) :
    0 ≤ S.W :=
  hsparse S hq4 hq25 hL

/-- Recalled `cor:n2compl`: Wilf and the completion inequality when `n = 2`. -/
theorem cor_n2compl (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2) :
    0 ≤ S.W ∧
      (S.L.card : ℤ) * S.W0 ≥
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) :=
  N2Paper4.corollary_n2wilf S hq hn

end Paper8
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper8.prop_45
#print axioms NumericalSemigroup.Paper8.prop_22
#print axioms NumericalSemigroup.Paper8.lem_expansion
#print axioms NumericalSemigroup.Paper8.lem_phi
#print axioms NumericalSemigroup.Paper8.lem_bands
#print axioms NumericalSemigroup.Paper8.lem_bandmac
#print axioms NumericalSemigroup.Paper8.lem_lambda
#print axioms NumericalSemigroup.Paper8.lem_toplayer
#print axioms NumericalSemigroup.Paper8.cor_largen
#print axioms NumericalSemigroup.Paper8.thm_n2
#print axioms NumericalSemigroup.Paper8.lem_completion
#print axioms NumericalSemigroup.Paper8.cor_sign
#print axioms NumericalSemigroup.Paper8.thm_svoray
#print axioms NumericalSemigroup.Paper8.cor_n2compl
#print axioms NumericalSemigroup.Paper8.thm_sparse
