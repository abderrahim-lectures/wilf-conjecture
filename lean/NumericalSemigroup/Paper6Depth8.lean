import NumericalSemigroup.FinalConditional
import NumericalSemigroup.N2General
import NumericalSemigroup.N2Paper4
import NumericalSemigroup.Paper5Done
import NumericalSemigroup.TopLayerGeneral

/-!
# Paper 6 (`wilf-corrected-concentrated-bound`): depth-eight assembly

This module formalizes the assembly part of Theorem `thm:depth8` of Paper 6
(v3).  The paper proves `W_0(S) ≥ Φ_8(|P ∩ L|)` for every numerical semigroup
of depth eight by induction on `n = |P ∩ L|`:

* if `p_7 > 0`, the top-layer transfer (`lem:toplayer`, proved in
  `TopLayerGeneral.toplayer_transfer`) reduces to the cutoff semigroup
  `topNS S` with fewer left primitives;
* if `p_7 = 0` and `n = 1`, then `W_0(S) = ρ(S) ≥ 0 = Φ_8(1)`
  (`N2General.n1_W0_eq_rho`);
* if `p_7 = 0` and `n = 2`, Theorem `thm:n2` (`N2Paper4.theorem_n2`) gives
  `W_0(S) ≥ 0 ≥ -4 = Φ_8(2)`;
* if `p_7 = 0` and `n ≥ 9`, Corollary `cor:largen` (`Paper5Done.cor_largen_q8`)
  applies;
* if `p_7 = 0` and `3 ≤ n ≤ 8`, the paper invokes `lem:q8lp`, which is the
  exact rational-certificate input owned by the `q = 8` LP directions.

Everything except the `lem:q8lp` input is proved here unconditionally.  The
statement `Q8LP` below records the exact formal interface for `lem:q8lp`; the
theorem `thm_depth8_of_q8lp` then assembles the complete paper statement of
`thm:depth8` from that single explicit hypothesis.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper6Audit

/-! ## The exact `lem:q8lp` interface -/

/-- The exact statement of Lemma `lem:q8lp` of Paper 6 (v3), with
`n = |P ∩ L| = S.Pleft.card`: for a numerical semigroup `S` with `q(S) = 8`,
`p_7(S) = 0` and `3 ≤ n ≤ 8`, one has `W_0(S) ≥ Φ_8(n)`. -/
def Q8LP : Prop :=
  ∀ S : NS, S.q = 8 → S.p 7 = 0 → 3 ≤ S.Pleft.card →
    S.Pleft.card ≤ 8 → FinalConditional.Phi 8 S.Pleft.card ≤ S.W0

/-! ## Integer transfer wrapper for the top layer -/

/-- Integer form of `TopLayerGeneral.toplayer_bound`: if `q ≥ 4`,
`p_{q-1}(S) > 0`, and the cutoff semigroup `topNS S hq` satisfies the
`Φ_q` bound at `k = |lowPrims S|`, then `S` satisfies the `Φ_q` bound at
`n = |Pleft S|`.  This is the induction step of the proof of `thm:depth8`,
stated in integers (the library lemma is stated over `ℚ`). -/
theorem toplayer_bound_int (S : NS) (hq : 4 ≤ S.q) (hs : 0 < S.p (S.q - 1))
    (hU : FinalConditional.Phi S.q (TopLayerGeneral.lowPrims S).card ≤
      (TopLayerGeneral.topNS S hq).W0) :
    FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 := by
  -- Cast the integer hypothesis on `U = topNS S hq` to `ℚ`.
  have hUQ : (FinalConditional.Phi S.q (TopLayerGeneral.lowPrims S).card : ℚ) ≤
      ((TopLayerGeneral.topNS S hq).W0 : ℚ) := by
    exact_mod_cast hU
  -- Apply the library rational top-layer transfer.
  have hQ := TopLayerGeneral.toplayer_bound S hq hs hUQ
  -- Cast the rational conclusion back to the integer inequality.
  exact_mod_cast hQ

/-! ## The three elementary ranges of `thm:depth8` -/

/-- If `|P ∩ L| = 1`, then `P ∩ L = {m}` (since `m ∈ P ∩ L` whenever
`|P ∩ L|` is positive). -/
lemma Pleft_eq_singleton_of_card_one (S : NS) (hn : S.Pleft.card = 1) :
    S.Pleft = {S.mult} := by
  -- Extract the unique element of `Pleft`.
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn
  -- `m` belongs to `Pleft` because `Pleft` is nonempty.
  have hm : S.mult ∈ S.Pleft :=
    N2General.mult_mem_Pleft_of_pos_card (S := S) (by omega)
  -- Rewrite membership in the singleton `{a}` to identify `a = m`.
  rw [ha] at hm
  have hma : S.mult = a := Finset.mem_singleton.mp hm
  -- Hence `Pleft = {m}`.
  rw [ha, hma]

/-- Every element of `Pleft` is below the conductor, hence for `|Pleft| = 1`
we have `m < conductor`. -/
lemma mult_lt_conductor_of_Pleft_card_one (S : NS) (hn : S.Pleft.card = 1) :
    S.mult < S.conductor := by
  have hm : S.mult ∈ S.Pleft :=
    N2General.mult_mem_Pleft_of_pos_card (S := S) (by omega)
  exact ((S.mem_Pleft).1 hm).2

/-- Paper's `n = 1` computation of `|L|`: if `q(S) = 8` and `|P ∩ L| = 1`,
then `|L| = 8` (`N2General.L_card_eq_q_single` gives the general-depth form
`|L| = q`). -/
theorem depth8_n1_L_card (S : NS) (hq : S.q = 8) (hn : S.Pleft.card = 1) :
    S.L.card = 8 := by
  -- `Pleft = {m}` and `m < conductor`.
  have hPeq : S.Pleft = {S.mult} := Pleft_eq_singleton_of_card_one S hn
  have hmc : S.mult < S.conductor := mult_lt_conductor_of_Pleft_card_one S hn
  -- The general `n = 1` left-part formula gives `|L| = q = 8`.
  have hL := N2General.L_card_eq_q_single (S := S) hPeq hmc
  simpa [hq] using hL

/-- Paper's `n = 1` computation of `d_q`: if `|P ∩ L| = 1`, then the last
Apéry level has `D_q = {q m}` and `d_q = 1` (`N2General.Dq_eq_single_and_dq`). -/
theorem depth8_n1_dq (S : NS) (_hq : S.q = 8) (hn : S.Pleft.card = 1) :
    S.dq = 1 := by
  -- `Pleft = {m}` and `m < conductor`.
  have hPeq : S.Pleft = {S.mult} := Pleft_eq_singleton_of_card_one S hn
  have hmc : S.mult < S.conductor := mult_lt_conductor_of_Pleft_card_one S hn
  -- Read the second component of `D_q = {q m} ∧ d_q = 1`.
  exact (N2General.Dq_eq_single_and_dq (S := S) hPeq hmc).2

/-- Paper's `n = 1` identity `W_0(S) = ρ(S)`: combining `|P ∩ L| = 1`,
`|L| = q` and `d_q = 1` in the definition
`W_0 = n |L| - q d_q + ρ`. -/
theorem depth8_n1_W0_eq_rho (S : NS) (hq : S.q = 8) (hn : S.Pleft.card = 1) :
    S.W0 = (S.rho : ℤ) := by
  -- Get the two cardinality evaluations `|L| = 8` and `d_8 = 1`.
  have hL : S.L.card = 8 := depth8_n1_L_card S hq hn
  have hD : S.dq = 1 := depth8_n1_dq S hq hn
  -- Substitute into the definition of `W_0` and simplify `8 - 8 = 0`.
  unfold NS.W0
  rw [hn, hL, hD, hq]
  push_cast
  ring

/-- Base case `n = 1` of `thm:depth8`: if `q(S) = 8` and `|P ∩ L| = 1`, then
`W_0(S) = ρ(S) ≥ 0 = Φ_8(1)`. -/
theorem depth8_n1 (S : NS) (_hq : S.q = 8) (hn : S.Pleft.card = 1) :
    FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
  -- Evaluate the integer `Φ_8(1) = 1 - C(7, 7) = 0`.
  have hphi : FinalConditional.Phi 8 1 = 0 := by
    unfold FinalConditional.Phi
    decide
  -- The depth-eight `n = 1` computation gives `W_0(S) = ρ(S)`.
  have hw : S.W0 = (S.rho : ℤ) := depth8_n1_W0_eq_rho S _hq hn
  rw [hn, hphi, hw]
  -- `ρ(S)` is a natural number cast to `ℤ`, hence nonnegative.
  exact_mod_cast Nat.zero_le S.rho

/-- Case `n = 2` of `thm:depth8`: if `q(S) = 8` and `|P ∩ L| = 2`, then
`0 ≤ W_0(S)` by Theorem `thm:n2` (`N2Paper4.theorem_n2`), while
`Φ_8(2) = 4 - C(8, 7) = -4 ≤ 0`. -/
theorem depth8_n2 (S : NS) (hq : S.q = 8) (hn : S.Pleft.card = 2) :
    FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
  -- Evaluate the integer `Φ_8(2) = 2² - C(8, 7) = 4 - 8 = -4`.
  have hphi : FinalConditional.Phi 8 2 = -4 := by
    unfold FinalConditional.Phi
    decide
  -- Theorem `thm:n2` needs `q ≥ 2`, which follows from `q = 8`.
  have hw : (0 : ℤ) ≤ S.W0 :=
    N2Paper4.theorem_n2 S (by omega) hn
  rw [hn, hphi]
  omega

/-- Case `n ≥ 9`, `p_7 = 0` of `thm:depth8`: this is precisely
Corollary `cor:largen` at `q = 8`, already proved unconditionally in
`Paper5Done.cor_largen_q8`. -/
theorem depth8_large (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    (hn : 9 ≤ S.Pleft.card) :
    FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 :=
  Paper5Done.cor_largen_q8 S hq hp7 hn

/-! ## Assembly of `thm:depth8` -/

/-- **Theorem `thm:depth8` of Paper 6 (v3), assembled from Lemma `lem:q8lp`.**
If `Q8LP` holds, then every numerical semigroup of depth eight satisfies
`W_0(S) ≥ Φ_8(n)` with `n = |P ∩ L| = S.Pleft.card`.

The proof is strong induction on `n = S.Pleft.card`.  The top-layer case uses
`TopLayerGeneral.toplayer_bound`/`toplayer_bound_int`; the remaining cases are
`n = 1`, `n = 2`, `3 ≤ n ≤ 8` (`Q8LP`), and `n ≥ 9`
(`Paper5Done.cor_largen_q8`). -/
theorem thm_depth8_of_q8lp (hq8lp : Q8LP) :
    ∀ S : NS, S.q = 8 → FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
  -- Introduce the statement `P n`: every depth-eight `S` with `|Pleft| = n`
  -- satisfies the `Φ_8` bound.
  have hmain : ∀ n : ℕ, ∀ S : NS, S.q = 8 → S.Pleft.card = n →
      FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
    -- Strong induction on `n`.
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      -- Fix `S` of depth eight with `|Pleft| = n`.
      intro S hq hn
      -- At depth eight, `m ∈ Pleft`, so `n ≥ 1`.
      have hnpos : 1 ≤ n := by
        rw [← hn]
        exact Finset.card_pos.mpr
          ⟨S.mult, TopLayerGeneral.mult_mem_Pleft_gen (S := S) (by omega)⟩
      -- Split on whether the top layer `p_7 = p_{q-1}` is nonempty.
      by_cases hs : 0 < S.p (S.q - 1)
      · -- Top-layer case: form the cutoff semigroup `T = topNS S`.
        have hq4 : 4 ≤ S.q := by omega
        let T : NS := TopLayerGeneral.topNS S hq4
        -- `T` has the same depth eight as `S`.
        have hTq : T.q = 8 := by
          dsimp [T]
          rw [TopLayerGeneral.topNS_q S hq4, hq]
        -- `T` has `k = |lowPrims S|` left primitives.
        have hTP : T.Pleft.card = (TopLayerGeneral.lowPrims S).card := by
          dsimp [T]
          rw [TopLayerGeneral.topNS_Pleft S hq4]
        -- `n = |Pleft S| = k + p_{q-1}` with `p_{q-1} > 0`, hence `k < n`.
        have hklt : T.Pleft.card < n := by
          have hns : S.Pleft.card =
              (TopLayerGeneral.lowPrims S).card + S.p (S.q - 1) :=
            TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims S hq4
          rw [hTP]
          omega
        -- Apply the strong induction hypothesis to `T` (same `q = 8`,
        -- smaller number `k` of left primitives).
        have ihT : FinalConditional.Phi 8 T.Pleft.card ≤ T.W0 :=
          ih T.Pleft.card hklt T hTq rfl
        -- Package it as the hypothesis of `toplayer_bound`.
        have hU : FinalConditional.Phi S.q (TopLayerGeneral.lowPrims S).card ≤
            (TopLayerGeneral.topNS S hq4).W0 := by
          rw [hq, ← hTP]
          exact ihT
        -- Transfer the bound from `U = topNS S` back to `S`.
        have hres := toplayer_bound_int S hq4 hs hU
        -- Replace `q` by `8` in the conclusion.
        simpa [hq] using hres
      · -- No top-layer primitives: deduce `p_7(S) = 0`.
        have hp7 : S.p 7 = 0 := by
          have hzero : S.p (S.q - 1) = 0 := by omega
          simpa [hq] using hzero
        -- Split the possible values of `n = |Pleft S|`.
        by_cases h1 : S.Pleft.card = 1
        · -- `n = 1` base case.
          exact depth8_n1 S hq h1
        by_cases h2 : S.Pleft.card = 2
        · -- `n = 2` base case from Theorem `thm:n2`.
          exact depth8_n2 S hq h2
        by_cases hle8 : S.Pleft.card ≤ 8
        · -- `3 ≤ n ≤ 8`: the `lem:q8lp` interface.
          have hn3 : 3 ≤ S.Pleft.card := by omega
          exact hq8lp S hq hp7 hn3 hle8
        · -- `n ≥ 9`: Corollary `cor:largen` at `q = 8`.
          have hn9 : 9 ≤ S.Pleft.card := by omega
          exact Paper5Done.cor_largen_q8 S hq hp7 hn9
  -- Instantiate the induction statement at `n = S.Pleft.card`.
  intro S hq
  exact hmain S.Pleft.card S hq rfl

/-- **Paper-statement form of Theorem `thm:depth8`**: for every numerical
semigroup `S` of depth eight and every `n` with `n = |P ∩ L|`, one has
`W_0(S) ≥ Φ_8(n)`.  This is `thm_depth8_of_q8lp` with the cardinality
equality written explicitly. -/
theorem thm_depth8 (hq8lp : Q8LP) :
    ∀ S : NS, ∀ n : ℕ, S.q = 8 → S.Pleft.card = n →
      FinalConditional.Phi 8 n ≤ S.W0 := by
  intro S n hq hn
  -- Rewrite `n` as `S.Pleft.card` and apply the assembled theorem.
  subst hn
  exact thm_depth8_of_q8lp hq8lp S hq

end Paper6Audit
end NumericalSemigroup

/-! ## Axiom audit for every declaration of this module -/

#print axioms NumericalSemigroup.Paper6Audit.Q8LP
#print axioms NumericalSemigroup.Paper6Audit.toplayer_bound_int
#print axioms NumericalSemigroup.Paper6Audit.Pleft_eq_singleton_of_card_one
#print axioms NumericalSemigroup.Paper6Audit.mult_lt_conductor_of_Pleft_card_one
#print axioms NumericalSemigroup.Paper6Audit.depth8_n1_L_card
#print axioms NumericalSemigroup.Paper6Audit.depth8_n1_dq
#print axioms NumericalSemigroup.Paper6Audit.depth8_n1_W0_eq_rho
#print axioms NumericalSemigroup.Paper6Audit.depth8_n1
#print axioms NumericalSemigroup.Paper6Audit.depth8_n2
#print axioms NumericalSemigroup.Paper6Audit.depth8_large
#print axioms NumericalSemigroup.Paper6Audit.thm_depth8_of_q8lp
#print axioms NumericalSemigroup.Paper6Audit.thm_depth8
