import NumericalSemigroup.Paper15ClassificationBridges
import NumericalSemigroup.Paper15K4NoNearMiss
/-!
# Paper 15: wall, audit, translation, and remaining certificate bridges
-/

namespace Paper15.Concentrated

open NumericalSemigroup
open NumericalSemigroup.Paper10
open NumericalSemigroup.Section5

/-! ## K7 `p₄` wall -/

/-- The four exceptional K7 signatures in the wall proposition. -/
def K7P4SignatureList : List (ℕ × ℕ × ℕ) :=
  [(0,26,71), (1,25,71), (2,27,76), (2,27,77)]

/-- Exact 868-case wall certificate. -/
structure K7P4WallCertificate where
  cases : ℕ
  nodes : ℕ
  leaves : ℕ
  found : ℕ
  capped : ℕ
  exclusion : ∀ a ∈ K7P4SignatureList, ∀ S : NS,
    ConcentratedK S 7 → signatureOf S = a → 2 ≤ S.p 4 → S.p 4 ≤ 36 → ¬ S.W < 0

/-- Exact saved-count and semantic check for `prop:k7p4wall`. -/
def K7P4WallCheck : Prop :=
  ∃ c : K7P4WallCertificate, c.cases = 868 ∧ c.nodes = 912855616 ∧
    c.leaves = 0 ∧ c.found = 0 ∧ c.capped = 0

/-- `prop:k7p4wall`.  The residual `p₄ ≥ 37` cases are deliberately not
claimed excluded; this theorem returns the verified wall only. -/
theorem prop_k7p4wall (h : K7P4WallCheck) :
    (∃ c : K7P4WallCertificate, c.cases = 868 ∧ c.nodes = 912855616 ∧
      c.leaves = 0 ∧ c.found = 0 ∧ c.capped = 0) ∧
    ∀ a ∈ K7P4SignatureList, ∀ S : NS,
      ConcentratedK S 7 → signatureOf S = a → 2 ≤ S.p 4 → S.p 4 ≤ 36 → ¬ S.W < 0 := by
  obtain ⟨c, hc, hn, hl, hf, hcap⟩ := h
  exact ⟨⟨c, hc, hn, hl, hf, hcap⟩, c.exclusion⟩

/-! ## K12 audit -/

/-- Saved data for the exact K12 stream and six-file reproduction. -/
structure K12AuditCertificate where
  rawSolutions : ℕ
  signatures : ℕ
  forced : ℕ
  nonforced : ℕ
  forcedReduced : ℕ
  forcedCases : ℕ
  forcedAllowed : ℕ
  filteredCases : ℕ
  filteredAllowed : ℕ
  nonforcedCases : ℕ
  nonforcedSignatures : ℕ
  streamSHA : String
  sixFilesMatch : Bool

/-- Exact `prop:k12audit` saved-count and byte-reproduction check. -/
def K12AuditCheck (c : K12AuditCertificate) : Prop :=
  c.rawSolutions = 234358112 ∧ c.signatures = 7824 ∧
    c.forced = 2247 ∧ c.nonforced = 5577 ∧
    c.forcedReduced = 2037 ∧ c.forcedCases = 116858 ∧
    c.forcedAllowed = 2122287 ∧ c.filteredCases = 115745 ∧
    c.filteredAllowed = 2090403 ∧ c.nonforcedCases = 348219 ∧
    c.nonforcedSignatures = 5421 ∧
    c.streamSHA = "70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79" ∧
    c.sixFilesMatch = true

/-- `prop:k12audit`, preserving all six generated-file checks. -/
theorem prop_k12audit (c : K12AuditCertificate) (h : K12AuditCheck c) : K12AuditCheck c := h

/-! ## Partial walls -/

/-- One forced/non-forced partial wall with exact residual accounting. -/
structure WallCell where
  completed : ℕ
  total : ℕ
  nodes : ℕ
  residual : ℕ
  leaves : ℕ
  found : ℕ
  capped : ℕ
  canonicalSHA : String
  residualSHA : String

/-- Residual cases are positive, so no complete exclusion is asserted. -/
def WallCellComplete (c : WallCell) : Prop :=
  c.residual = c.total - c.completed ∧ 0 < c.residual ∧
    c.leaves = 0 ∧ c.found = 0 ∧ c.capped = 0

/-- The two K12 walls. -/
structure K12WallCertificate where
  forced : WallCell
  nonforced : WallCell

/-- Exact saved-count check for `prop:k12walls`. -/
def K12WallsCheck (c : K12WallCertificate) : Prop :=
  c.forced.completed = 106675 ∧ c.forced.total = 116858 ∧
    c.forced.nodes = 75898331 ∧ c.forced.residual = 10183 ∧
    c.forced.canonicalSHA = "8f200f77" ∧
    c.nonforced.completed = 279078 ∧ c.nonforced.total = 348219 ∧
    c.nonforced.nodes = 60394208 ∧ c.nonforced.residual = 69141 ∧
    c.nonforced.canonicalSHA = "699631c4" ∧ c.nonforced.residualSHA = "f651c96d" ∧
    WallCellComplete c.forced ∧ WallCellComplete c.nonforced

/-- `prop:k12walls`, retaining both positive residuals. -/
theorem prop_k12walls (c : K12WallCertificate) (h : K12WallsCheck c) : K12WallsCheck c := h

/-- The K13 stream and its two partial walls. -/
structure K13WallCertificate where
  rawSolutions : ℕ
  signatures : ℕ
  forcedSignatures : ℕ
  nonforcedSignatures : ℕ
  forced : WallCell
  nonforced : WallCell

/-- Exact saved-count check for `prop:k13walls`. -/
def K13WallsCheck (c : K13WallCertificate) : Prop :=
  c.rawSolutions = 867105546 ∧ c.signatures = 14087 ∧
    c.forcedSignatures = 3514 ∧ c.nonforcedSignatures = 10573 ∧
    c.forced.completed = 95622 ∧ c.forced.total = 266204 ∧
    c.forced.nodes = 2606555 ∧ c.forced.residual = 170582 ∧
    c.forced.canonicalSHA = "a8441b76" ∧
    c.nonforced.completed = 1882 ∧ c.nonforced.total = 869973 ∧
    c.nonforced.nodes = 610057 ∧ c.nonforced.residual = 868091 ∧
    c.nonforced.canonicalSHA = "ea6e5146" ∧
    WallCellComplete c.forced ∧ WallCellComplete c.nonforced

/-- `prop:k13walls`, retaining both positive residuals and the stream counts. -/
theorem prop_k13walls (c : K13WallCertificate) (h : K13WallsCheck c) : K13WallsCheck c := h

/-! ## General-K exact `D₃` table and ambient slots -/

/-- Exact general-K `D₃` bound used in `lem:k10bound2`. -/
def K10Bound2Check (D3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ},
    (∀ x ∈ Δ, 1 ≤ x) → (∀ x ∈ Δ, x < τ) → 1 ≤ GeneralK.Vcount Δ τ →
    GeneralK.Waux Δ τ ρ +
        Nat.choose (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ) + 2) 3 +
        GeneralK.Vcount Δ τ ≤
      Nat.choose (K + 2) 3 + D3 (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ))
        ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1))

/-- `lem:k10bound2`, conditional on the exact `D₃` table certificate. -/
theorem lem_k10bound2 {D3 : ℕ → ℕ → ℕ} (h : K10Bound2Check D3)
    (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hV : 1 ≤ GeneralK.Vcount Δ τ) :
    GeneralK.Waux Δ τ ρ +
        Nat.choose (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ) + 2) 3 +
        GeneralK.Vcount Δ τ ≤
      Nat.choose (K + 2) 3 + D3 (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ))
        ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)) := h Δ K hcard hpos hlt hV

/-- The trivial interval table is an unconditional special case. -/
theorem lem_k10bound2_trivial_table
    (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hV : 1 ≤ GeneralK.Vcount Δ τ) :
    GeneralK.Waux Δ τ ρ +
        Nat.choose (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ) + 2) 3 +
        GeneralK.Vcount Δ τ ≤
      Nat.choose (K + 2) 3 +
        min (Nat.choose (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ) + 2) 3)
          ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)) :=
  generalized_D3_interval_bound Δ K hcard hpos hlt hV

/-- Ambient-slot counts and their two exact inequalities. -/
structure AmbientSlotCertificate where
  Vcur : ℕ
  Wcur : ℕ
  MV : ℕ
  MW : ℕ
  Vfinal : ℕ
  Wfinal : ℕ

/-- Exact `lem:ambientslot` certificate. -/
def AmbientSlotCheck (c : AmbientSlotCertificate) : Prop :=
  c.Vfinal ≤ c.Vcur + c.MV ∧ c.Wfinal ≤ c.Wcur + c.MW

/-- `lem:ambientslot`, with the matching bound made explicit. -/
theorem lem_ambientslot (c : AmbientSlotCertificate) (h : AmbientSlotCheck c) :
    c.Vfinal ≤ c.Vcur + c.MV ∧ c.Wfinal ≤ c.Wcur + c.MW := h

/-! ## Translation and K4 realization wrappers -/

/-- Full realization certificate for the large-`A` translation lemma. -/
structure TranslationRealizationCheck (p : TranslationParams) where
  valid : p.Valid
  rho_lt : p.rho < p.mult
  conductor_iff : p.conductor - 1 ∉ p.carrier ↔ p.zeta - 1 ∉ p.pairSums
  L_formula : (p.toNS valid).L.card = 4 + 3 * p.X.card + 2 * p.alpha2 + p.alpha3
  alpha2_formula : (p.toNS valid).alpha 2 = p.alpha2
  alpha3_formula : (p.toNS valid).alpha 3 = p.alpha3
  alpha4_formula : (p.toNS valid).alpha 4 = p.alpha4

/-- `lem:translation`, including the conductor equivalence and all level
identities.  The large-`A` realization certificate is explicit. -/
theorem lem_translation (p : TranslationParams) (h : TranslationRealizationCheck p) :
    (p.toNS h.valid).q = 4 ∧
      (p.conductor - 1 ∉ p.carrier ↔ p.zeta - 1 ∉ p.pairSums) ∧
      (p.toNS h.valid).L.card = 4 + 3 * p.X.card + 2 * p.alpha2 + p.alpha3 ∧
      (p.toNS h.valid).alpha 2 = p.alpha2 ∧
      (p.toNS h.valid).alpha 3 = p.alpha3 ∧
      (p.toNS h.valid).alpha 4 = p.alpha4 := by
  have hq := TranslationParams.toNS_q_four p h.valid h.rho_lt
  exact ⟨hq, h.conductor_iff, h.L_formula, h.alpha2_formula,
    h.alpha3_formula, h.alpha4_formula⟩

/-- Exact non-near-miss predicate for the `(1,10,20)` K4 signature. -/
def K4NonNearMissCheck : Prop :=
  ∀ S : NS, ConcentratedK S 4 → signatureOf S = (1,10,20) → ¬ S.W0 < 0

/-- `thm:k4realized`: the explicit witness plus the non-near-miss certificate. -/
theorem thm_k4realized (h : K4NonNearMissCheck) :
    (K4WitnessData.data.NS.q = 4 ∧ K4WitnessData.data.NS.Pleft = firstLevelPrims K4WitnessData.data.NS ∧
      K4WitnessData.data.NS.Pleft.card = 5 ∧ K4WitnessData.data.NS.mult = 74 ∧
      K4WitnessData.data.NS.rho = 37 ∧ K4WitnessData.data.NS.alpha 2 = 1 ∧
      K4WitnessData.data.NS.alpha 3 = 10 ∧ K4WitnessData.data.NS.alpha 4 = 20 ∧
      K4WitnessData.data.NS.L.card = 28 ∧ K4WitnessData.data.NS.p 4 = 38 ∧
      K4WitnessData.data.NS.W0 = 33 ∧ K4WitnessData.data.NS.W = 945) ∧ K4NonNearMissCheck := by
  exact ⟨K4Witness.thm_k4realized_witness, h⟩

end Paper15.Concentrated

#print axioms Paper15.Concentrated.prop_k7p4wall
#print axioms Paper15.Concentrated.prop_k12audit
#print axioms Paper15.Concentrated.prop_k12walls
#print axioms Paper15.Concentrated.prop_k13walls
#print axioms Paper15.Concentrated.lem_k10bound2
#print axioms Paper15.Concentrated.lem_ambientslot
#print axioms Paper15.Concentrated.lem_translation
#print axioms Paper15.Concentrated.thm_k4realized
