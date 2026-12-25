import NumericalSemigroup.FinalConditional
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.TopLayerGeneral
import NumericalSemigroup.Paper5Depth5
import NumericalSemigroup.Paper5Witnesses
import NumericalSemigroup.Paper5RealBoolean
import NumericalSemigroup.Depth7Capacity
import NumericalSemigroup.BooleanAllQ
import NumericalSemigroup.FamilyQ12N5
import NumericalSemigroup.N2General

/-!
# Paper 5 (`wilf-general-profiles`, v3): audit wrappers

This file is a paper-statement audit for
`papers/wilf-general-profiles.tex`.  It does not reprove any mathematics:
each declaration below is a thin paper-named wrapper around an accepted
declaration in `lean/NumericalSemigroup/`, with the paper's normalization
`FinalConditional.Phi` for `Φ_q(n)` and with hypotheses matching the paper.

Labels that are not yet proved in accepted modules are listed in the
companion file `Paper5Audit.md`; none of them is postulated here.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace Paper5Audit

/-- **Lemma `lem:expansion`** (general-profile expansion of `W_0 - ρ`).
Both displayed equalities of the paper are included: the Apéry-count form
and the `L_p, D, J` form. -/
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
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Jtotal S : ℤ) := by
  refine ⟨?_, ?_⟩
  · exact GeneralProfileBands.expansion_alpha S (by omega : 2 ≤ S.q)
  · exact GeneralProfileBands.expansion_beta_DJ S hq

/-- **Lemma `lem:phi`**: the two closed forms of `Φ_q(n)` agree. -/
theorem lem_phi (q n : ℕ) (hq : 4 ≤ q) :
    FinalConditional.Phi q n =
      (-(n.choose 3 : ℤ) -
        ∑ r ∈ Finset.Ico 4 q, ((n + r - 2).choose r : ℤ)) ∧
    FinalConditional.Phi q n =
      (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
  refine ⟨rfl, ?_⟩
  exact GeneralProfileBands.Phi_closed_form q n hq

/-- **Lemma `lem:bands`**: degree-zero, degree-one and general-degree band
Hilbert numbers `h_r^{(w)}`. -/
theorem lem_bands (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 0 = 1 ∧
    GeneralProfileBands.gBand S w 1 =
      (∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j) - 1 ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gBand S w r =
        ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
          Depth5Gen.gbeta S S.Pleft j r) := by
  refine ⟨GeneralProfileBands.gBand_zero S w,
    GeneralProfileBands.gBand_one_eq S hq hw, ?_⟩
  intro r hr _hrq
  exact GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ r) hw

/-- **Lemma `lem:bandmac`**: the condensed Macaulay bound for the bands. -/
theorem lem_bandmac (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 1 ≤ S.Pleft.card - 1 ∧
    (∀ r : ℕ, 2 ≤ r →
      r * GeneralProfileBands.gBand S w r ≤
        (GeneralProfileBands.gBand S w 1 + r - 1) *
          GeneralProfileBands.gBand S w (r - 1)) := by
  refine ⟨GeneralProfileBands.gBand_one_le S hq hw, ?_⟩
  intro r hr
  exact GeneralProfileBands.gBandMacaulay S hq (by omega : 1 ≤ r) hw

/-- **Lemma `lem:lambda`**: the normalized band table inequalities and the
two sum identities for `α_q` and `C = Σ_{i<q} α_i`.
The formal statement keeps the paper's implicit `2 ≤ |P ∩ L|` hypothesis,
which ensures `B_r ≠ 0`; for `n = 1` the intended conclusion is trivial. -/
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
            GeneralProfileBands.gLam S r (S.q - r) := by
  obtain ⟨h1, h2, h3, h4, _h5⟩ :=
    GeneralProfileBands.lambda_inequalities S hq hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r w hr hrq
    exact ⟨h1 r w hr hrq, h2 r w hr hrq⟩
  · intro r w hr hrq
    exact h3 r w hr hrq
  · intro r w hr hrq
    exact h4 r w hr hrq
  · intro r
    exact GeneralProfileBands.gLam_zero S r
  · exact GeneralProfileBands.alpha_q_eq_sum_B_lambda S hq hn
  · exact GeneralProfileBands.C_eq_n_add_sum_B_lambda S hq hn

/-- **Lemma `lem:truncate`** (conductor truncation), including its carrier
description `T = (S ∩ [0,c-m)) ∪ [c-m,∞)` and the profile comparison. -/
theorem lem_truncate (S : NS) (hq : 4 ≤ S.q) (hplast : S.p (S.q - 1) = 0) :
    let T := GeneralTruncation.truncNS S hq
    (∀ x : ℕ, x ∈ T ↔
      (x < S.conductor - S.mult ∧ x ∈ S) ∨ S.conductor - S.mult ≤ x) ∧
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    T.Pleft = S.Pleft ∧
    T.Pleft.card = S.Pleft.card ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → T.p j = S.p j) ∧
    (∀ i : ℕ, i ≤ S.q - 1 → T.alpha i = S.alpha i) ∧
    (∀ i : Fin (S.q - 2),
      T.profile ⟨i.1, by rw [GeneralTruncation.truncNS_q S hq]; omega⟩ =
        S.profile ⟨i.1, by have := i.2; omega⟩) := by
  intro T
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    GeneralTruncation.lem_truncate S hq hplast
  refine ⟨?_, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  · intro x
    exact GeneralTruncation.mem_truncNS_iff hq x
  · intro i
    exact GeneralTruncation.truncNS_profile_eq S hq hplast i

/-- **Lemma `lem:gaprec`**: exact `W_0` difference and gap recurrence under
truncation, stated with the paper's `G_q(S) = W_0(S) - Φ_q(|P ∩ L|)`. -/
theorem lem_gaprec (S : NS) (hq : 5 ≤ S.q) (hplast : S.p (S.q - 1) = 0) :
    let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
    let C : ℤ := ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)
    S.W0 - T.W0 = ((S.Pleft.card : ℤ) - 1) * C -
      (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
    (S.W0 - FinalConditional.Phi S.q S.Pleft.card) =
      (T.W0 - FinalConditional.Phi (S.q - 1) T.Pleft.card) +
        (((S.Pleft.card : ℤ) - 1) * C -
          (S.q : ℤ) * (S.alpha S.q : ℤ) +
          (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ)) := by
  intro T C
  obtain ⟨h1, h2, h3⟩ := GeneralTruncation.lem_gaprec S hq hplast
  refine ⟨h1, ?_⟩
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S (by omega)
  have hTP : T.Pleft.card = S.Pleft.card := by
    rw [GeneralTruncation.truncNS_Pleft S (by omega) hplast]
  have hgap := h2
  unfold GeneralTruncation.gapG at hgap
  rw [hTq, hTP] at hgap
  rw [Paper5RealBoolean.GeneralTruncation_Phi_eq,
    Paper5RealBoolean.GeneralTruncation_Phi_eq] at hgap
  have h3' : GeneralTruncation.truncDefect S =
      ((S.Pleft.card : ℤ) - 1) * C -
        (S.q : ℤ) * (S.alpha S.q : ℤ) +
        (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) := by
    simp [GeneralTruncation.truncDefect, C]
  rw [h3'] at hgap
  rw [hTP]
  simpa [T] using hgap

/-- **Lemma `lem:toplayer`** (top-layer transfer).  The cutoff semigroup is
`TopLayerGeneral.topNS S hq`, which is `⟨lowPrims S⟩ ∪ [c,∞)`; the paper's
profile `(p_1,...,p_{q-2},0)` is expressed by the pointwise `p` equalities. -/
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
  TopLayerGeneral.toplayer_transfer S hq hs

/-! ## Depth five (`lem:d5*`, `thm:depth5`, `prop:d5strong`) -/

/-- Bridge from the rational depth-five `Φ_5` to the integer
`FinalConditional.Phi 5`. -/
lemma phi5_le_W0_of_rat {S : NS}
    (h : Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ)) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 := by
  have hQ : ((FinalConditional.Phi 5 S.Pleft.card : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
    rw [← Paper5Depth5.phi5_eq_FinalConditional]
    exact h
  exact_mod_cast hQ

/-- **Equation `eq:d5id`** (depth-five `W_0 - ρ` expansion in `α`). -/
theorem eq_d5id (S : NS) (hq : S.q = 5) :
    S.W0 - (S.rho : ℤ) =
      (5 : ℤ) * ((S.Pleft.card : ℤ) - 1) +
      (4 * (S.Pleft.card : ℤ) - 5) * (S.alpha 1 : ℤ) +
      (3 * (S.Pleft.card : ℤ) - 5) * (S.alpha 2 : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 5) * (S.alpha 3 : ℤ) +
      ((S.Pleft.card : ℤ) - 5) * (S.alpha 4 : ℤ) -
      5 * (S.alpha 5 : ℤ) := by
  have h := GeneralProfileBands.expansion_alpha S (by omega : 2 ≤ S.q)
  rw [hq] at h
  have hα0 := N2Assembly.alpha_zero_NS S (by omega : 1 ≤ S.q)
  rw [h]
  simp [Finset.sum_range_succ, hα0]
  ring

/-- **Lemma `lem:d5p1eq`** (`p_1 = 1` depth-five identities), with the gap
written via `FinalConditional.Phi 5`. -/
theorem lem_d5p1eq (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : S.p 1 = 1) (hst : 0 < S.p 2 + S.p 3) :
    S.alpha 2 = S.p 2 ∧
      S.alpha 3 = S.p 3 + Depth5Gen.gbeta S S.Pleft 3 2 ∧
      S.alpha 4 = Depth5Gen.gbeta S S.Pleft 4 2 +
        Depth5Gen.gbeta S S.Pleft 4 3 ∧
      S.alpha 5 = Depth5Gen.gbeta S S.Pleft 5 2 +
        Depth5Gen.gbeta S S.Pleft 5 3 + Depth5Gen.gbeta S S.Pleft 5 4 ∧
      S.p 2 + S.p 3 = S.Pleft.card - 1 ∧
      (S.W0 : ℚ) - (FinalConditional.Phi 5 S.Pleft.card : ℚ) =
        Depth5General.H (S.Pleft.card : ℚ) -
          (S.Pleft.card : ℚ) * (S.p 3 : ℚ) +
          (2 * (S.Pleft.card : ℚ) - 5) *
            (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ) +
          ((S.Pleft.card : ℚ) - 5) *
            ((Depth5Gen.gbeta S S.Pleft 4 2 : ℚ) +
              (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)) -
          5 * ((Depth5Gen.gbeta S S.Pleft 5 2 : ℚ) +
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ) +
            (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ)) +
          (S.rho : ℚ) := by
  have h := Paper5Depth5.lem_d5p1eq (S := S) hq hp4 hp1 hst
  rwa [Paper5Depth5.phi5_eq_FinalConditional] at h

/-- **Equation `eq:d5band`** (the four band inequalities in the `p_1 = 1`
case). -/
theorem eq_d5band (S : NS) (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp4 : S.p 4 = 0) :
    (3 * Depth5Gen.gbeta S S.Pleft 4 3 ≤
        (S.p 2 + 2) * Depth5Gen.gbeta S S.Pleft 3 2) ∧
    (4 * Depth5Gen.gbeta S S.Pleft 5 4 ≤
        (S.p 2 + 3) * Depth5Gen.gbeta S S.Pleft 4 3) ∧
    (3 * (Depth5Gen.gbeta S S.Pleft 4 3 +
          Depth5Gen.gbeta S S.Pleft 5 3) ≤
        (S.Pleft.card + 1) *
          (Depth5Gen.gbeta S S.Pleft 3 2 +
            Depth5Gen.gbeta S S.Pleft 4 2)) ∧
    Depth5Gen.gbeta S S.Pleft 5 3 ≤ 2 * S.rho := by
  obtain ⟨h1, h2, h3⟩ := Depth5Gen.p1one_band_ineqs (S := S) hq hp1 hp4
  exact ⟨h1, h2, h3,
    Depth5Gen.gbeta_five_three_le_two_rho (S := S) hq hp1 hp4⟩

/-- **Lemma `lem:d5p1`**: depth-five bound for `p_1 = 1`, `p_4 = 0`. -/
theorem lem_d5p1 (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : S.p 1 = 1) (hst : 0 < S.p 2 + S.p 3) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 :=
  phi5_le_W0_of_rat (Paper5Depth5.lem_d5p1 (S := S) hq hp4 hp1 hst)

/-- **Equation `eq:d5low`**: the low case `3ρ ≤ 2m` expansion for
`G = W_0 - Φ_5(n)` in the `p_1 = 1` case. -/
theorem eq_d5low (n z b u v d e rho : ℚ) (hn : 3 ≤ n) :
    Depth5General.G n z b u v d e 0 rho =
      Depth5General.R0 n - n * z +
        Depth5General.lam0 n * Depth5General.Q n z +
        n * b + (n - 1 / 2) * d +
        5 * Depth5General.T2 n b u v +
        Depth5General.lam0 n * Depth5General.T3 n z d e +
        (n / (n + 1)) * Depth5General.M33 n b u d e +
        (1 / 2) * (2 * rho - e) :=
  Depth5General.low_identity n z b u v d e rho hn

/-- **Equation `eq:d5high`**: the high case `3ρ > 2m` expansion for
`G = W_0 - Φ_5(n)` in the `p_1 = 1` case. -/
theorem eq_d5high (n z b u v d e g rho p5 : ℚ) (hn : 3 ≤ n) :
    Depth5General.G n z b u v d e g rho =
      Depth5General.R1 n - n * z +
        Depth5General.lam1 n * Depth5General.Q n z +
        (n - 2) / 3 * b + (2 / 3) * p5 +
        (13 / 3) * Depth5General.T2 n b u v +
        Depth5General.lam1 n * Depth5General.T3 n z d e +
        (1 / 3) * (3 * rho -
          2 * (n + b + u + v + d + e + g + p5) - g) +
        (2 / 3) * Depth5General.M23 n b d +
        Depth5General.M24 n d g +
        (n / (n + 1)) * Depth5General.M33 n b u d e :=
  Depth5General.high_identity n z b u v d e g rho p5 hn

/-- **Lemma `lem:d5p1ge2eq`** (`p_1 ≥ 2` depth-five identities), with the
gap written via `FinalConditional.Phi 5`. -/
theorem lem_d5p1ge2eq (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) :
    S.alpha 1 = S.p 1 - 1 ∧
      S.alpha 2 = S.p 2 + Depth5Gen.gbeta S S.Pleft 2 2 ∧
      S.alpha 3 = S.p 3 + Depth5Gen.gbeta S S.Pleft 3 2 +
        Depth5Gen.gbeta S S.Pleft 3 3 ∧
      S.alpha 4 = Depth5Gen.gbeta S S.Pleft 4 2 +
        Depth5Gen.gbeta S S.Pleft 4 3 + Depth5Gen.gbeta S S.Pleft 4 4 ∧
      S.alpha 5 = Depth5Gen.gbeta S S.Pleft 5 2 +
        Depth5Gen.gbeta S S.Pleft 5 3 + Depth5Gen.gbeta S S.Pleft 5 4 +
        Depth5Gen.gbeta S S.Pleft 5 5 ∧
      S.Pleft.card = S.p 1 + S.p 2 + S.p 3 ∧
      (S.W0 : ℚ) - (FinalConditional.Phi 5 S.Pleft.card : ℚ) =
        Depth5GeneralP1Ge2.K (S.Pleft.card : ℚ) -
          (S.Pleft.card : ℚ) * (S.p 2 : ℚ) -
          2 * (S.Pleft.card : ℚ) * (S.p 3 : ℚ) + (S.rho : ℚ) +
          Depth5GeneralP1Ge2.Obj (S.Pleft.card : ℚ)
            (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 5 : ℚ) := by
  have h := Paper5Depth5.lem_d5p1ge2eq (S := S) hq hp4 hp1
  rwa [Paper5Depth5.phi5_eq_FinalConditional] at h

/-- **Lemma `lem:d5highreg`**: depth-five bound in the high regime
`2ρ > m` for `p_1 ≥ 2`. -/
theorem lem_d5highreg (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) (hhigh : S.mult < 2 * S.rho) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 :=
  phi5_le_W0_of_rat (Paper5Depth5.lem_d5highreg (S := S) hq hp4 hp1 hhigh)

/-- **Equation `eq:d5H`** (the high-regime expansion for `p_1 ≥ 2`). -/
theorem eq_d5H (n k s t a b x y c d e f g h rho p5 A B mu : ℚ)
    (hn : 3 ≤ n) :
    2 * (Depth5GeneralP1Ge2.K n - n * s - 2 * n * t + rho +
        Depth5GeneralP1Ge2.Obj n a b x y c d e f g h) -
      2 * rho + (n + (a + b + x + y + c + d + e + f + g + h)) =
      (2 * Depth5GeneralP1Ge2.K n + n - 2 * n * s - 4 * n * t -
        9 * (n * (n - 1) / 2) -
        3 * (n + 3) / (n + 1) * ((n + 1) * n * (n - 1) / 6) -
        (9 - 4 * mu) * (k + s + 2) * (k + s + 1) * (k + s) * (k + s - 1) / 24) +
      (A * Depth5GeneralP1Ge2.T14 k c f +
        B * Depth5GeneralP1Ge2.T15 k f h +
        (2 * n / (n + 1)) *
          (Depth5GeneralP1Ge2.T23 k s a b c d +
            Depth5GeneralP1Ge2.T33 n a b x c d e) +
        mu * Depth5GeneralP1Ge2.T24 k s c d f g +
        9 * Depth5GeneralP1Ge2.T2 n a b x y +
        (3 * (n + 3) / (n + 1)) * Depth5GeneralP1Ge2.T3 n c d e +
        (9 - 4 * mu) *
          ((k + s + 2) * (k + s + 1) * (k + s) * (k + s - 1) / 24 -
            f - g)) +
      (2 * n * (2 * n - (k + s) + 1) / (n + 1) * a +
        2 * n * (n - (k + s)) / (n + 1) * b +
        (2 * n - A * (k + 2)) * c +
        (2 * n * (n + 4) - mu * (n + 1) * (k + s + 2)) / (n + 1) * (c + d) +
        (2 * n + 4 * A - B * (k + 3)) * f +
        (5 * B - 9) * h) :=
  Depth5GeneralP1Ge2.high_identity n k s t a b x y c d e f g h rho p5 A B mu hn

/-- **Equation `eq:d5MH`** (positivity of the high-regime constant `M_H`). -/
theorem eq_d5MH (n k s t : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hsum : k + s + t = n) :
    0 < Depth5Gen.MH n k s t :=
  Depth5Gen.MH_pos n k s t hn hk hsum

/-- **Lemma `lem:d5fourfold`**: the fourfold cap in the low regime. -/
theorem lem_d5fourfold (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) (hlow : 2 * S.rho ≤ S.mult) :
    Depth5Gen.gbeta S S.Pleft 4 4 + Depth5Gen.gbeta S S.Pleft 5 4 ≤
      (S.p 1 + 2).choose 4 + S.p 2 * (S.p 1 + 1).choose 3 +
        max 0 (S.rho - 2) :=
  Paper5Depth5.lem_d5fourfold (S := S) hq hp4 hp1 hlow

/-- **Lemma `lem:d5ML`** (paper form), re-exported under the paper name. -/
theorem lem_d5ML :
    (∀ n k s t : ℕ, 6 ≤ n → 2 ≤ k → k + s + t = n → 1 ≤ s + t →
      2 ≤ Paper5Depth5.MLPaper n k s t) ∧
    (∀ n k s t : ℕ, 3 ≤ n → n ≤ 5 → 2 ≤ k → k + s + t = n → 1 ≤ s + t →
      2 ≤ Paper5Depth5.MLPaper n k s t ∨
        (n = 3 ∧ k = 2 ∧ s = 0 ∧ t = 1) ∨
        (n = 3 ∧ k = 2 ∧ s = 1 ∧ t = 0) ∨
        (n = 4 ∧ k = 2 ∧ s = 0 ∧ t = 2) ∨
        (n = 4 ∧ k = 2 ∧ s = 1 ∧ t = 1) ∨
        (n = 5 ∧ k = 2 ∧ s = 0 ∧ t = 3)) ∧
    Paper5Depth5.MLPaper 3 2 0 1 = 0 ∧
    Paper5Depth5.MLPaper 3 2 1 0 = 7 / 5 ∧
    Paper5Depth5.MLPaper 4 2 0 2 = -3 ∧
    Paper5Depth5.MLPaper 4 2 1 1 = 1 ∧
    Paper5Depth5.MLPaper 5 2 0 3 = -3 :=
  Paper5Depth5.lem_d5ML

/-- **Lemma `lem:d5lowrho`** (low-rho identity `eq:d5L`) with the gap written
via `FinalConditional.Phi 5`. -/
theorem lem_d5lowrho (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) (hlow : 2 * S.rho ≤ S.mult) :
    (S.W0 : ℚ) - (FinalConditional.Phi 5 S.Pleft.card : ℚ) =
      Depth5GeneralP1Ge2.ML (S.Pleft.card : ℚ) (S.p 1 : ℚ) (S.p 2 : ℚ)
        (S.p 3 : ℚ)
        (Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2))
        ((((S.p 1 + 2).choose 4 : ℕ) : ℚ) +
          (S.p 2 : ℚ) * (((S.p 1 + 1).choose 3 : ℕ) : ℚ)) +
        ((S.rho : ℚ) - 2 - ((max 0 (S.rho - 2) : ℕ) : ℚ)) +
        (1 / 2) * Depth5GeneralP1Ge2.T14 (S.p 1 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ) +
        Depth5GeneralP1Ge2.T15 (S.p 1 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 5 5 : ℚ) +
        ((S.Pleft.card : ℚ) / ((S.Pleft.card : ℚ) + 1)) *
          (Depth5GeneralP1Ge2.T23 (S.p 1 : ℚ) (S.p 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ) +
            Depth5GeneralP1Ge2.T33 (S.Pleft.card : ℚ)
            (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ)) +
        Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2) *
          Depth5GeneralP1Ge2.T24 (S.p 1 : ℚ) (S.p 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ) +
        5 * Depth5GeneralP1Ge2.T2 (S.Pleft.card : ℚ)
          (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 5 2 : ℚ) +
        ((2 * (S.Pleft.card : ℚ) + 5) / ((S.Pleft.card : ℚ) + 1)) *
          Depth5GeneralP1Ge2.T3 (S.Pleft.card : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ) +
        (5 - 4 * Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2)) *
          ((((S.p 1 + 2).choose 4 : ℕ) : ℚ) +
            (S.p 2 : ℚ) * (((S.p 1 + 1).choose 3 : ℕ) : ℚ) +
            ((max 0 (S.rho - 2) : ℕ) : ℚ) -
            (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ) -
            (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ)) +
        Paper5Depth5.RLPaper (S.Pleft.card : ℚ) (S.p 1 : ℚ) (S.p 2 : ℚ)
          (S.p 3 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
          ((max 0 (S.rho - 2) : ℕ) : ℚ)
          (Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2)) := by
  have h := Paper5Depth5.lem_d5lowrho (S := S) hq hp4 hp1 hlow
  rwa [Paper5Depth5.phi5_eq_FinalConditional] at h

/-- **Lemma `lem:d5five`**: the five exceptional profiles. -/
theorem lem_d5five (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) (hlow : 2 * S.rho ≤ S.mult)
    (hn5 : S.Pleft.card ≤ 5) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 :=
  phi5_le_W0_of_rat
    (Paper5Depth5.lem_d5five (S := S) hq hp4 hp1 hlow hn5)

/-- **Lemma `lem:d5p1ge2`**: depth-five bound for `p_1 ≥ 2`, `p_4 = 0`. -/
theorem lem_d5p1ge2 (S : NS) (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 :=
  phi5_le_W0_of_rat (Paper5Depth5.lem_d5p1ge2 (S := S) hq hp4 hp1)

/-- **Theorem `thm:depth5`**: the depth-five bound for every profile. -/
theorem thm_depth5 (S : NS) (hq : S.q = 5) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 :=
  Paper5Depth5.thm_depth5_Phi (S := S) hq

/-- **Proposition `prop:d5strong`**: for every `n ≥ 3` there is a depth-five
semigroup of profile `(1,n-1,0,0)` violating the strong form
`W_0 - ρ ≥ Φ_5(n)`. -/
theorem prop_d5strong (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : NS, S.q = 5 ∧ S.Pleft.card = n ∧
      S.p 1 = 1 ∧ S.p 2 = n - 1 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi 5 n := by
  obtain ⟨S, hq, hP, hp1, hp2, hp3, hp4, hlt⟩ :=
    PropD5Strong.prop_d5strong n hn
  refine ⟨S, hq, hP, hp1, hp2, hp3, hp4, ?_⟩
  rw [← Depth5Formal.Phi5Int_eq_FinalConditional] at hlt
  linarith

/-! ## Depth six and seven Boolean defects and capacities -/

/-- **Lemma `lem:d6bool`**: depth-six Boolean truncation defect. -/
theorem lem_d6bool (S : NS) (hq : S.q = 6) (_hp5 : S.p 5 = 0)
    (hn : 7 ≤ S.Pleft.card) :
    (6 : ℤ) * (S.alpha 6 : ℤ) ≤
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range 6, (S.alpha i : ℤ)) +
      (Nat.choose (S.Pleft.card + 3) 5 : ℤ) :=
  Paper5RealBoolean.lem_d6bool S hq hn

/-- **Corollary `cor:d6large`**: the depth-six bound for `p_5 = 0`,
`n ≥ 7`. -/
theorem cor_d6large (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0)
    (hn : 7 ≤ S.Pleft.card) :
    FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 :=
  Paper5RealBoolean.cor_d6large S hq hp5 hn

/-- Part `n = 2` of Lemma `lem:d6lp`, from the unconditional `n = 2` bound
and `Φ_6(2) = -2`. -/
theorem lem_d6lp_n2_partial (S : NS) (_hq : S.q = 6)
    (hn : S.Pleft.card = 2) :
    FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 := by
  have h0 : 0 ≤ S.W0 := N2General.n2_general_W0_nonneg S hn
  have hphi : FinalConditional.Phi 6 2 = -2 := by
    unfold FinalConditional.Phi
    decide
  rw [hn, hphi]
  omega

/-- **Lemma `lem:d7bool`**: depth-seven Boolean truncation defect. -/
theorem lem_d7bool (S : NS) (hq : S.q = 7) (_hp6 : S.p 6 = 0)
    (hn : 8 ≤ S.Pleft.card) :
    (7 : ℤ) * (S.alpha 7 : ℤ) ≤
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range 7, (S.alpha i : ℤ)) +
      (Nat.choose (S.Pleft.card + 4) 6 : ℤ) :=
  Paper5RealBoolean.lem_d7bool S hq hn

/-- **Lemma `lem:d7capacity`**, nonempty-strata case. -/
theorem lem_d7capacity_nonempty (S : NS) (hq : S.q = 7)
    {r s u v : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hUne : (GeneralProfilesD7.AStrata S u r).Nonempty)
    (hVne : (GeneralProfilesD7.AStrata S v s).Nonempty) :
    (GeneralProfilesD7.AStrata S u r).card +
        (GeneralProfilesD7.AStrata S v s).card +
        ∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
          Depth5Gen.gbeta S (GeneralProfilesD7.Bset S) ell (r + s)
      ≤ Nat.choose (S.Pleft.card + (r + s) - 2) (r + s) + 1 :=
  GeneralProfilesD7.capacity_ineq_of_nonempty (S := S) hq hr hs hu hv hUne hVne

/-- Empty-stratum ingredient of `lem:d7capacity`: the `β`-sum alone is
bounded by `B_t`. -/
theorem lem_d7capacity_beta_sum (S : NS) (hq : S.q = 7)
    {r s u v : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (GeneralProfilesD7.Bset S) ell (r + s)
      ≤ Nat.choose (S.Pleft.card + (r + s) - 2) (r + s) :=
  GeneralProfilesD7.beta_sum_le (S := S) hq hr hs

/-- Part `n = 2` of Lemma `lem:d7n267`, from `N2General` and
`Φ_7(2) = -3`. -/
theorem lem_d7n267_n2_partial (S : NS) (_hq : S.q = 7)
    (hn : S.Pleft.card = 2) :
    FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  have h0 : 0 ≤ S.W0 := N2General.n2_general_W0_nonneg S hn
  have hphi : FinalConditional.Phi 7 2 = -3 := by
    unfold FinalConditional.Phi
    decide
  rw [hn, hphi]
  omega

/-! ## Boolean truncation defect (inequality part of `prop:boolallq`) -/

/-- Inequality part of **Proposition `prop:boolallq`** for Boolean tables. -/
theorem prop_boolallq_ineq {n q : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    {lam : ℕ → ℕ → ℤ} (h : BooleanAllQ.IsBoolTable q lam) :
    BooleanAllQ.Fval n q lam ≤ 0 :=
  BooleanAllQ.Fval_nonpos hq hn h

/-- Semigroup form of the Boolean truncation defect for a Boolean table:
`q α_q(λ) ≤ (n-1) C(λ) + binom(n+q-3,q-1)`. -/
theorem prop_boolallq_defect {n q : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    {lam : ℕ → ℕ → ℤ} (h : BooleanAllQ.IsBoolTable q lam) :
    (q : ℤ) * BooleanAllQ.alphaQ n q lam ≤
      ((n : ℤ) - 1) * BooleanAllQ.Cval n q lam +
        (Nat.choose (n + q - 3) (q - 1) : ℤ) :=
  BooleanAllQ.bool_truncation_defect hq hn h

/-- Real normalized-table form of the inequality part of
**Proposition `prop:boolallq`**. -/
theorem prop_boolallq_real_ineq {n q : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    {lam : ℕ → ℕ → ℝ} (hlam : Paper5RealBoolean.IsNormTable q lam) :
    Paper5RealBoolean.FqR n q lam ≤ 0 :=
  Paper5RealBoolean.real_table_defect hq hn hlam

/-- Semigroup form of the Boolean truncation defect at arbitrary depth. -/
theorem semigroup_defect_int (S : NS) (hq : 4 ≤ S.q)
    (hn : S.q + 1 ≤ S.Pleft.card) :
    (S.q : ℤ) * (S.alpha S.q : ℤ) ≤
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) +
      (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) :=
  Paper5RealBoolean.semigroup_defect_int S hq hn

end Paper5Audit

/-! ## Axiom audit for every wrapper above -/

#print axioms Paper5Audit.lem_expansion
#print axioms Paper5Audit.lem_phi
#print axioms Paper5Audit.lem_bands
#print axioms Paper5Audit.lem_bandmac
#print axioms Paper5Audit.lem_lambda
#print axioms Paper5Audit.lem_truncate
#print axioms Paper5Audit.lem_gaprec
#print axioms Paper5Audit.lem_toplayer
#print axioms Paper5Audit.phi5_le_W0_of_rat
#print axioms Paper5Audit.eq_d5id
#print axioms Paper5Audit.lem_d5p1eq
#print axioms Paper5Audit.eq_d5band
#print axioms Paper5Audit.lem_d5p1
#print axioms Paper5Audit.eq_d5low
#print axioms Paper5Audit.eq_d5high
#print axioms Paper5Audit.lem_d5p1ge2eq
#print axioms Paper5Audit.lem_d5highreg
#print axioms Paper5Audit.eq_d5H
#print axioms Paper5Audit.eq_d5MH
#print axioms Paper5Audit.lem_d5fourfold
#print axioms Paper5Audit.lem_d5ML
#print axioms Paper5Audit.lem_d5lowrho
#print axioms Paper5Audit.lem_d5five
#print axioms Paper5Audit.lem_d5p1ge2
#print axioms Paper5Audit.thm_depth5
#print axioms Paper5Audit.prop_d5strong
#print axioms Paper5Audit.lem_d6bool
#print axioms Paper5Audit.cor_d6large
#print axioms Paper5Audit.lem_d6lp_n2_partial
#print axioms Paper5Audit.lem_d7bool
#print axioms Paper5Audit.lem_d7capacity_nonempty
#print axioms Paper5Audit.lem_d7capacity_beta_sum
#print axioms Paper5Audit.lem_d7n267_n2_partial
#print axioms Paper5Audit.prop_boolallq_ineq
#print axioms Paper5Audit.prop_boolallq_defect
#print axioms Paper5Audit.prop_boolallq_real_ineq
#print axioms Paper5Audit.semigroup_defect_int
