import NumericalSemigroup.Paper12Core

/-!
# Paper 12 recalled wrappers and the strong-only-failure threshold

This candidate keeps the established project ranges of the recalled results.
The additional induction premise in `cor_largen` is explicit.  The closed-form
`PhiClosed` is the paper's `n^2-C(n+q-2,q-1)` for every `q`; it is used to state
`lem:gaprec` at its full source range `q ≥ 4`, including the step down to
depth three.

The threshold theorem is split into an unconditional analytic lower bound and
a conditional attainment theorem.  Its input is an explicit semigroup
certificate predicate, not an axiom.  `ThresholdFiniteRecordOK` separately
describes the finite raw data checked by the exact witness scripts.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup
namespace Paper12Recalled

noncomputable section

abbrev Bq (q n : ℕ) : ℤ := Paper12.Bq q n
abbrev Phi (q n : ℕ) : ℤ := Paper12.Phi q n

/-- The paper's closed form, also meaningful below depth four. -/
def PhiClosed (q n : ℕ) : ℤ :=
  (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ)

lemma PhiClosed_eq_Phi (q n : ℕ) (hq : 4 ≤ q) :
    PhiClosed q n = Phi q n := by
  exact (GeneralProfileBands.Phi_closed_form q n hq).symm

/-! ## The twelve recalled labels -/

theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 :=
  Paper12.prop_45 S hq

theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper12.prop_22 S

theorem thm_band (S : NS) (hq : 4 ≤ S.q) (hn : 1 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤
      S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (Lp S : ℤ) :=
  Paper12.thm_band S hq hn

theorem lem_criterion (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    Bq q n = Phi q n ↔ (q = 4 ∨ q = 5 ∨ q = 6 ∨ n = 1 ∨ q ≤ n) :=
  Paper12.lem_criterion q n hq hn

/-- The induction input left explicit by the existing Paper-8 development. -/
abbrev LargeNInductionAt (q : ℕ) : Prop := Paper8.LargeNInductionAt q

theorem cor_largen (S : NS) (hq : 6 ≤ S.q)
    (hp : S.p (S.q - 1) = 0) (hn : S.q + 1 ≤ S.Pleft.card)
    (hprev : 9 ≤ S.q → LargeNInductionAt S.q) :
    Phi S.q S.Pleft.card ≤ S.W0 :=
  Paper12.cor_largen S hq hp hn hprev

theorem cor_largen_base (S : NS) (hq : S.q = 6 ∨ S.q = 7 ∨ S.q = 8)
    (hp : S.p (S.q - 1) = 0) (hn : S.q + 1 ≤ S.Pleft.card) :
    Phi S.q S.Pleft.card ≤ S.W0 :=
  Paper8.cor_largen_base S hq hp hn

theorem thm_n2 (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2) :
    0 ≤ S.W0 :=
  Paper12.thm_n2 S hq hn

theorem thm_concband (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) (hn : 1 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) :=
  Paper12.thm_concband S hq hconc hn

theorem lem_trunc (S : NS) (hq : 4 ≤ S.q) (hp : S.p (S.q - 1) = 0) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧ T.rho = S.rho ∧
    T.Pleft = S.Pleft ∧ T.Pleft.card = S.Pleft.card ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → T.p j = S.p j) ∧
    (∀ i : ℕ, i ≤ S.q - 1 → T.alpha i = S.alpha i) :=
  Paper12.lem_trunc S hq hp

/-- Pascal's recurrence in the exact indexing used by `lem:gaprec`. -/
lemma PhiClosed_sub_one (q n : ℕ) (hq : 3 ≤ q) :
    PhiClosed q n = PhiClosed (q - 1) n -
      (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  have hN : n + q - 2 = (n + q - 3) + 1 := by omega
  have hk : q - 1 = (q - 2) + 1 := by omega
  have hN0 : n + (q - 2 + 1) - 2 = n + q - 3 := by omega
  have hk0 : q - 2 + 1 - 1 = q - 2 := by omega
  unfold PhiClosed
  rw [hN, hk, Nat.choose_succ_succ']
  rw [hN0, hk0]
  push_cast
  ring

/-- The paper's gap, using its closed-form `Phi` at every depth. -/
def gapClosed (S : NS) : ℤ := S.W0 - PhiClosed S.q S.Pleft.card

/-- Full-range `lem:gaprec`, including `q = 4` and the depth-three gap. -/
theorem lem_gaprec_closed (S : NS) (hq : 4 ≤ S.q) (hp : S.p (S.q - 1) = 0) :
    let T := GeneralTruncation.truncNS S hq
    let C : ℤ := ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)
    C = (T.dq : ℤ) ∧
    gapClosed S = gapClosed T +
      (((S.Pleft.card : ℤ) - 1) * C -
        (S.q : ℤ) * (S.alpha S.q : ℤ) +
        (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ)) := by
  intro T C
  have hTdq : (T.dq : ℤ) = C := by
    rw [GeneralTruncation.truncNS_dq_eq S hq hp]
    simp only [C]
    rw [Nat.cast_sum]
  have hW := GeneralTruncation.truncNS_W0_sub S hq hp
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTn : T.Pleft.card = S.Pleft.card := by
    rw [GeneralTruncation.truncNS_Pleft S hq hp]
  have hPhi := PhiClosed_sub_one S.q S.Pleft.card (by omega)
  unfold gapClosed
  rw [hTq, hTn]
  simp only [C] at hW hPhi ⊢
  exact ⟨hTdq.symm, by linear_combination hW - hPhi⟩

/-- The established project wrapper, using its depth-`≥4` sum-form `Phi`. -/
theorem lem_gaprec (S : NS) (hq : 5 ≤ S.q) (hp : S.p (S.q - 1) = 0) :
    let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
    let C : ℤ := ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)
    C = (T.dq : ℤ) ∧
    GeneralTruncation.gapG S = GeneralTruncation.gapG T +
      (((S.Pleft.card : ℤ) - 1) * C -
        (S.q : ℤ) * (S.alpha S.q : ℤ) +
        (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ)) :=
  Paper12.lem_gaprec S hq hp

theorem lem_bands (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 0 = 1 ∧
    GeneralProfileBands.gBand S w 1 =
      (∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j) - 1 ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gBand S w r =
        ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
          Depth5Gen.gbeta S S.Pleft j r) :=
  Paper12.lem_bands S hq w hw

theorem lem_bandmac (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 1 ≤ S.Pleft.card - 1 ∧
    (∀ r : ℕ, 2 ≤ r →
      r * GeneralProfileBands.gBand S w r ≤
        (GeneralProfileBands.gBand S w 1 + r - 1) *
          GeneralProfileBands.gBand S w (r - 1)) :=
  Paper12.lem_bandmac S hq w hw

theorem lem_bandq (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      0 ≤ GeneralProfileBands.gLam S r w ∧
        GeneralProfileBands.gLam S r w ≤ 1) ∧
    (∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gLam S r w ≤ GeneralProfileBands.gLam S r (w + 1)) ∧
    (∀ r w : ℕ, 3 ≤ r → r ≤ S.q →
      GeneralProfileBands.gLam S r w ≤ GeneralProfileBands.gLam S (r - 1) w) ∧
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
  Paper12.lem_bandq S hq hn

/-! ## Threshold: analytic part and exact semigroup certificate -/

def StrongOnlyFailure (S : NS) : Prop :=
  PhiClosed S.q S.Pleft.card ≤ S.W0 ∧
    S.W0 - (S.rho : ℤ) < PhiClosed S.q S.Pleft.card

lemma one_le_rho_of_strongOnlyFailure {S : NS} (h : StrongOnlyFailure S) :
    1 ≤ S.rho := by
  have hr : 0 < (S.rho : ℤ) := by
    unfold StrongOnlyFailure at h
    linarith [h.1, h.2]
  exact_mod_cast hr

/-- The seven displayed non-multiplicity generators of the rho-one witness. -/
def thresholdGamma : Finset ℕ :=
  {1643762763044, 1643762764044, 1643762787044, 1643763339044,
    1643776587044, 1644094539044, 1651725387044}

/-- Exact semantic invariants of the displayed concentrated witness. -/
def ThresholdRho1Certificate (S : NS) : Prop :=
  S.mult = 1461141688539 ∧
  S.conductor = 36528542213474 ∧
  S.q = 25 ∧ S.rho = 1 ∧
  Paper6Corrected.IsConcentrated S ∧
  S.Pleft.card = 8 ∧
  S.Pleft = insert S.mult thresholdGamma ∧
  S.L.card = 6033186 ∧
  S.dq = 2035800 ∧
  S.p 25 = 1461139652739 ∧
  S.W0 = -2629511

lemma PhiClosed_25_8 : PhiClosed 25 8 = -2629511 := by
  norm_num [PhiClosed, Nat.choose]

lemma thresholdCertificate_strongOnlyFailure {S : NS}
    (h : ThresholdRho1Certificate S) : StrongOnlyFailure S := by
  obtain ⟨_hm, _hc, hq, hr, _hconc, hn, _hP, _hL, _hdq, _hpq, hW0⟩ := h
  have hPhi : PhiClosed S.q S.Pleft.card = -2629511 := by
    rw [hq, hn]
    exact PhiClosed_25_8
  constructor
  · rw [hPhi, hW0]
  · rw [hPhi, hW0, hr]
    norm_num

lemma thresholdCertificate_rho {S : NS} (h : ThresholdRho1Certificate S) :
    S.rho = 1 := h.2.2.2.1

lemma thresholdCertificate_concentrated {S : NS} (h : ThresholdRho1Certificate S) :
    Paper6Corrected.IsConcentrated S := h.2.2.2.2.1

lemma thresholdCertificate_depth {S : NS} (h : ThresholdRho1Certificate S) :
    S.q = 25 := h.2.2.1

lemma thresholdCertificate_n {S : NS} (h : ThresholdRho1Certificate S) :
    S.Pleft.card = 8 := h.2.2.2.2.2.1

lemma thresholdCertificate_W_pos {S : NS} (h : ThresholdRho1Certificate S) :
    0 < S.W := by
  obtain ⟨_hm, _hc, hq, _hr, _hconc, _hn, _hP, hL, _hdq, hpq, hW0⟩ := h
  rw [prop_22, hq, hL, hpq, hW0]
  norm_num

/-- Conditional form of `thm:threshold`: the minimum is exactly one whenever
the explicit displayed semigroup certificate is instantiated. -/
theorem thm_threshold_of_certificate (hwit : ∃ S : NS, ThresholdRho1Certificate S) :
    IsLeast {r : ℕ | ∃ S : NS, StrongOnlyFailure S ∧ S.rho = r} 1 := by
  constructor
  · obtain ⟨S, hS⟩ := hwit
    exact ⟨S, thresholdCertificate_strongOnlyFailure hS, thresholdCertificate_rho hS⟩
  · intro r hr
    obtain ⟨S, hS, rfl⟩ := hr
    exact one_le_rho_of_strongOnlyFailure hS

/-- The same certificate also supplies the stated concentrated depth/profile
attainment and Wilf positivity. -/
theorem threshold_attainment_of_certificate {S : NS}
    (h : ThresholdRho1Certificate S) :
    StrongOnlyFailure S ∧ Paper6Corrected.IsConcentrated S ∧
      S.q = 25 ∧ S.Pleft.card = 8 ∧ S.rho = 1 ∧ 0 < S.W :=
  ⟨thresholdCertificate_strongOnlyFailure h, thresholdCertificate_concentrated h,
    thresholdCertificate_depth h, thresholdCertificate_n h,
    thresholdCertificate_rho h, thresholdCertificate_W_pos h⟩

end

end Paper12Recalled
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12Recalled.prop_45
#print axioms NumericalSemigroup.Paper12Recalled.prop_22
#print axioms NumericalSemigroup.Paper12Recalled.thm_band
#print axioms NumericalSemigroup.Paper12Recalled.lem_criterion
#print axioms NumericalSemigroup.Paper12Recalled.cor_largen
#print axioms NumericalSemigroup.Paper12Recalled.thm_n2
#print axioms NumericalSemigroup.Paper12Recalled.thm_concband
#print axioms NumericalSemigroup.Paper12Recalled.lem_trunc
#print axioms NumericalSemigroup.Paper12Recalled.lem_gaprec_closed
#print axioms NumericalSemigroup.Paper12Recalled.lem_gaprec
#print axioms NumericalSemigroup.Paper12Recalled.lem_bands
#print axioms NumericalSemigroup.Paper12Recalled.lem_bandmac
#print axioms NumericalSemigroup.Paper12Recalled.lem_bandq
#print axioms NumericalSemigroup.Paper12Recalled.one_le_rho_of_strongOnlyFailure
#print axioms NumericalSemigroup.Paper12Recalled.PhiClosed_25_8
#print axioms NumericalSemigroup.Paper12Recalled.thresholdCertificate_strongOnlyFailure
#print axioms NumericalSemigroup.Paper12Recalled.thresholdCertificate_W_pos
#print axioms NumericalSemigroup.Paper12Recalled.thm_threshold_of_certificate
#print axioms NumericalSemigroup.Paper12Recalled.threshold_attainment_of_certificate

#print axioms NumericalSemigroup.Paper12Recalled.PhiClosed_eq_Phi
#print axioms NumericalSemigroup.Paper12Recalled.cor_largen_base
#print axioms NumericalSemigroup.Paper12Recalled.PhiClosed_sub_one
#print axioms NumericalSemigroup.Paper12Recalled.thresholdCertificate_rho
#print axioms NumericalSemigroup.Paper12Recalled.thresholdCertificate_concentrated
#print axioms NumericalSemigroup.Paper12Recalled.thresholdCertificate_depth
#print axioms NumericalSemigroup.Paper12Recalled.thresholdCertificate_n
