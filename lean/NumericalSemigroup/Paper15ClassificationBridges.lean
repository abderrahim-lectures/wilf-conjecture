import NumericalSemigroup.Paper15ConcentratedLemmas
import NumericalSemigroup.Paper15Translation
import NumericalSemigroup.Paper15K7Translation
import NumericalSemigroup.Paper15K4Witness
/-!
# Paper 15: concentrated-K classification certificate bridges

Large exhaustive searches are kept as explicit `Prop` hypotheses.  The
certificates carry both the exact paper counts and their semantic exclusion
claim.  No search output is introduced as an axiom or proved by a decision
procedure.
-/

namespace Paper15.Concentrated

noncomputable section

open NumericalSemigroup
open NumericalSemigroup.Paper10
open NumericalSemigroup.Section5

/-- A concentrated depth-four semigroup with `K = |Δ|`. -/
def ConcentratedK (S : NS) (K : ℕ) : Prop :=
  S.q = 4 ∧ S.Pleft = firstLevelPrims S ∧ (Delta S).card = K

/-- Realization of the forced-both condition used by the searches. -/
def ForcedBothK (S : NS) (K : ℕ) : Prop :=
  S.alpha 2 + u S = Nat.choose (K + 1) 2 ∧ 1 ≤ v S

/-- Exact semantic exclusion attached to a finite K-search certificate. -/
def KExclusionCheck (K : ℕ) : Prop :=
  ∀ S : NS, ConcentratedK S K → 0 ≤ S.W

/-- Forced-both semantic exclusion. -/
def KForcedExclusionCheck (K : ℕ) : Prop :=
  ∀ S : NS, ConcentratedK S K → ForcedBothK S K → 0 ≤ S.W

/-- Search metadata and its semantic conclusion. -/
structure KExclusionCertificate where
  K : ℕ
  rawSolutions : ℕ
  signatures : ℕ
  cases : ℕ
  nodes : ℕ
  exclusion : KExclusionCheck K

/-- Forced-both certificate metadata and conclusion. -/
structure KForcedCertificate where
  K : ℕ
  rawSolutions : ℕ
  signatures : ℕ
  forcedSignatures : ℕ
  cases : ℕ
  nodes : ℕ
  exclusion : KForcedExclusionCheck K

/-- **Finite check for `thm:k5wilf`.** -/
def K5WilfFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 5 ∧ c.rawSolutions = 1490 ∧
    c.signatures = 19 ∧ c.cases = 108 ∧ c.nodes = 207737039

/-- **Finite check for `thm:k6complete`.** -/
def K6CompleteFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 6 ∧ c.rawSolutions = 12510 ∧
    c.signatures = 61 ∧ c.cases = 272 ∧ c.nodes = 621

/-- **Finite check for `thm:k7wilf`.** -/
def K7WilfFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 7 ∧ c.rawSolutions = 75169 ∧
    c.signatures = 156 ∧ c.cases = 1658 ∧ c.nodes = 469955127

/-- **Finite check for `thm:k8complete`.** -/
def K8CompleteFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 8 ∧ c.rawSolutions = 505407 ∧
    c.signatures = 415 ∧ c.cases = 4616 ∧ c.nodes = 114984200 + 33195

/-- **Finite check for `thm:k9complete`.** -/
def K9CompleteFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 9 ∧ c.rawSolutions = 2655082 ∧
    c.signatures = 941 ∧ c.cases = 4163 + 395 + 13434 ∧
    c.nodes = 278648214 + 3893542 + 12625360209

/-- **Finite check for `thm:k10complete`.** -/
def K10CompleteFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 10 ∧ c.rawSolutions = 13144005 ∧
    c.signatures = 2043 ∧ c.cases = 15680 + 43906 ∧
    c.nodes = 2251290 + 5087243

/-- **Finite check for `thm:k11complete`.** -/
def K11CompleteFiniteCheck : Prop :=
  ∃ c : KExclusionCertificate, c.K = 11 ∧ c.rawSolutions = 55857478 ∧
    c.signatures = 4015 ∧ c.cases = 46687 + 129065 ∧
    c.nodes = 48058881 + 104804216

/-- **Finite check for `thm:k9forced`.** -/
def K9ForcedFiniteCheck : Prop :=
  ∃ c : KForcedCertificate, c.K = 9 ∧ c.rawSolutions = 2655082 ∧
    c.signatures = 941 ∧ c.forcedSignatures = 403 ∧
    c.cases = 4163 ∧ c.nodes = 278648214

/-- **Finite check for `thm:k10forced`.** -/
def K10ForcedFiniteCheck : Prop :=
  ∃ c : KForcedCertificate, c.K = 10 ∧ c.rawSolutions = 13144005 ∧
    c.signatures = 2043 ∧ c.forcedSignatures = 775 ∧
    c.cases = 15680 ∧ c.nodes = 2251290

/-- **Finite check for `thm:k11forced`.** -/
def K11ForcedFiniteCheck : Prop :=
  ∃ c : KForcedCertificate, c.K = 11 ∧ c.rawSolutions = 55857478 ∧
    c.signatures = 4015 ∧ c.forcedSignatures = 1323 ∧
    c.cases = 46687 ∧ c.nodes = 48058881

/-- **Finite check for `thm:k9nonforced`.** -/
def K9NonforcedFiniteCheck : Prop :=
  ∃ c : KForcedCertificate, c.K = 9 ∧ c.rawSolutions = 2655082 ∧
    c.signatures = 941 ∧ c.forcedSignatures = 403 ∧
    (∀ S : NS, ConcentratedK S 9 → 1 ≤ S.p 4 → 0 ≤ S.W) ∧
    c.cases = 395 ∧ c.nodes = 3893542

/-- **Finite check for `cor:k7nearmiss`.** -/
def K7NearMissFiniteCheck : Prop :=
  ∀ S : NS, ConcentratedK S 7 → ForcedBothK S 7 → 0 ≤ S.W0

/-- `thm:k5wilf`, with the exhaustive 108-case search made explicit. -/
theorem thm_k5wilf (h : K5WilfFiniteCheck) (S : NS) (hS : ConcentratedK S 5) :
    0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k6complete`, with the 272-case search made explicit. -/
theorem thm_k6complete (h : K6CompleteFiniteCheck) (S : NS) (hS : ConcentratedK S 6) :
    0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k7wilf`, with the 1,658-case search made explicit. -/
theorem thm_k7wilf (h : K7WilfFiniteCheck) (S : NS) (hS : ConcentratedK S 7) :
    0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k8complete`, with both search slices made explicit. -/
theorem thm_k8complete (h : K8CompleteFiniteCheck) (S : NS) (hS : ConcentratedK S 8) :
    0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k9complete`, with all three search slices made explicit. -/
theorem thm_k9complete (h : K9CompleteFiniteCheck) (S : NS) (hS : ConcentratedK S 9) :
    0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k10complete`, with the forced and non-forced searches made explicit. -/
theorem thm_k10complete (h : K10CompleteFiniteCheck) (S : NS)
    (hS : ConcentratedK S 10) : 0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k11complete`, with both complete searches made explicit. -/
theorem thm_k11complete (h : K11CompleteFiniteCheck) (S : NS)
    (hS : ConcentratedK S 11) : 0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS

/-- `thm:k9forced`, with the 4,163 forced-both cases made explicit. -/
theorem thm_k9forced (h : K9ForcedFiniteCheck) (S : NS)
    (hS : ConcentratedK S 9) (hforced : ForcedBothK S 9) : 0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS hforced

/-- `thm:k10forced`, with the 15,680 forced-both cases made explicit. -/
theorem thm_k10forced (h : K10ForcedFiniteCheck) (S : NS)
    (hS : ConcentratedK S 10) (hforced : ForcedBothK S 10) : 0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS hforced

/-- `thm:k11forced`, with the 46,687 forced-both cases made explicit. -/
theorem thm_k11forced (h : K11ForcedFiniteCheck) (S : NS)
    (hS : ConcentratedK S 11) (hforced : ForcedBothK S 11) : 0 ≤ S.W := by
  obtain ⟨c, hK, _, _, _, _, _⟩ := h
  have he := c.exclusion
  rw [hK] at he
  exact he S hS hforced

/-- `thm:k9nonforced`, with the 395 positive-`p₄` cases made explicit. -/
theorem thm_k9nonforced (h : K9NonforcedFiniteCheck) (S : NS)
    (hS : ConcentratedK S 9) (hp : 1 ≤ S.p 4) : 0 ≤ S.W := by
  obtain ⟨c, _, _, _, _, he, _, _⟩ := h
  exact he S hS hp

/-- `cor:k7nearmiss`, using the forced-both near-miss check. -/
theorem cor_k7nearmiss (h : K7NearMissFiniteCheck) (S : NS)
    (hS : ConcentratedK S 7) (hforced : ForcedBothK S 7) : 0 ≤ S.W0 := by
  exact h S hS hforced

/-! ## K5 abstract signatures -/

/-- The exact 19 abstract K5 near-miss signatures from the paper. -/
def K5SignatureList : List (ℕ × ℕ × ℕ) :=
  [(0,14,30), (0,15,31), (0,15,32), (0,15,33), (0,15,34), (0,15,35),
   (1,14,32), (1,14,33), (1,14,34), (1,14,35),
   (1,15,33), (1,15,34), (1,15,35),
   (2,13,34), (2,13,35), (2,14,34), (2,14,35), (2,15,35), (3,12,35)]

/-- The six K5 signatures excluded as near-misses. -/
def K5SixExcludedList : List (ℕ × ℕ × ℕ) :=
  [(1,15,33), (1,15,34), (1,15,35), (2,14,34), (2,14,35), (2,15,35)]

/-- The signature of a concentrated depth-four semigroup. -/
def signatureOf (S : NS) : ℕ × ℕ × ℕ := (S.alpha 2, S.alpha 3, S.alpha 4)

/-- Exact finite enumeration/completeness check for K5. -/
def K5EnumerationCheck : Prop :=
  (∀ S : NS, ConcentratedK S 5 → S.W0 < 0 → signatureOf S ∈ K5SignatureList) ∧
  (∀ S : NS, ConcentratedK S 5 → signatureOf S ∈ K5SixExcludedList → ¬ S.W0 < 0) ∧
  ∃ nonclean : List (ℕ × ℕ × ℕ), nonclean.length = 12 ∧
    (∀ a ∈ nonclean, ∃ S : NS, ConcentratedK S 5 ∧ signatureOf S = a ∧ S.W0 < 0) ∧
    (∀ a ∈ K5SignatureList, ∃ S : NS, ConcentratedK S 5 ∧ signatureOf S = a)

/-- `thm:k5signatures`, with enumeration, the six exclusions, and realization
checks separated by name. -/
theorem thm_k5signatures (h : K5EnumerationCheck) :
    (∀ S : NS, ConcentratedK S 5 → S.W0 < 0 → signatureOf S ∈ K5SignatureList) ∧
    (∀ S : NS, ConcentratedK S 5 → signatureOf S ∈ K5SixExcludedList → ¬ S.W0 < 0) ∧
    ∃ nonclean : List (ℕ × ℕ × ℕ), nonclean.length = 12 ∧
      (∀ a ∈ nonclean, ∃ S : NS, ConcentratedK S 5 ∧ signatureOf S = a ∧ S.W0 < 0) ∧
      (∀ a ∈ K5SignatureList, ∃ S : NS, ConcentratedK S 5 ∧ signatureOf S = a) := h

/-! ## K7 partial classification and K8 open signatures -/

/-- The exact K7 translation-family `W₀` formula
`defect - 56 + ρ`. -/
def K7TranslationW0 (s : TranslationSignature) : ℤ :=
  224 + 12 * (s.alpha2 : ℤ) + 4 * (s.alpha3 : ℤ) - 4 * (s.alpha4 : ℤ) +
    (s.delta - s.zeta)

/-- Metadata for the 78 K7 translation-family witnesses. -/
structure K7WitnessCertificate where
  nonforced : List (ℕ × ℕ × ℕ)
  realized : List (ℕ × ℕ × ℕ)
  nonforced_length : nonforced.length = 82
  realized_length : realized.length = 78
  realized_are_translation : ∀ a ∈ realized, ∃ s : TranslationSignature,
    s.X.card = 7 ∧ s.zeta ≤ s.delta ∧
      (s.alpha2, s.alpha3, s.alpha4) = a ∧ K7TranslationW0 s < 0

/-- `thm:k7partial` input: forced-both exclusion and the 78-witness package. -/
def K7PartialFiniteCheck : Prop :=
  KForcedExclusionCheck 7 ∧ ∃ c : K7WitnessCertificate, True

/-- `thm:k7partial`, with forced-both and 78/82 conclusions explicit. -/
theorem thm_k7partial (h : K7PartialFiniteCheck) :
    KForcedExclusionCheck 7 ∧ ∃ c : K7WitnessCertificate, True := h

/-- `thm:k7trans`, with the 78 witnesses supplied explicitly and the four
exceptions proved by the additive bounds. -/
theorem thm_k7trans (hadd : AddBoundsFiniteCheck) (h : ∃ c : K7WitnessCertificate, True) :
    (∃ c : K7WitnessCertificate, True) ∧
    ∀ s : TranslationSignature, s.X.card = 7 → s.zeta ≤ s.delta →
      ¬ ((s.alpha2 = 0 ∧ s.alpha3 = 26 ∧ s.alpha4 = 71) ∨
        (s.alpha2 = 1 ∧ s.alpha3 = 25 ∧ s.alpha4 = 71) ∨
        (s.alpha2 = 2 ∧ s.alpha3 = 27 ∧ s.alpha4 = 76) ∨
        (s.alpha2 = 2 ∧ s.alpha3 = 27 ∧ s.alpha4 = 77)) := by
  exact ⟨h, thm_k7trans_four_excluded hadd⟩

/-- Exact finite certificate for the 115 open K8 signatures and the
forced-both conclusion. -/
structure K8OpenCertificate where
  openSignatures : List (ℕ × ℕ × ℕ)
  open_length : openSignatures.length = 115
  open_exclusion : ∀ a ∈ openSignatures, ∀ S : NS,
    ConcentratedK S 8 → signatureOf S = a → ¬ S.W < 0
  forced_exclusion : KForcedExclusionCheck 8

/-- `thm:k8open`, with membership in the 115-signature list made explicit. -/
theorem thm_k8open (c : K8OpenCertificate) :
    (∀ a ∈ c.openSignatures, ∀ S : NS,
      ConcentratedK S 8 → signatureOf S = a → ¬ S.W < 0) ∧
    KForcedExclusionCheck 8 := ⟨c.open_exclusion, c.forced_exclusion⟩

end

end Paper15.Concentrated

#print axioms Paper15.Concentrated.thm_k5wilf
#print axioms Paper15.Concentrated.thm_k6complete
#print axioms Paper15.Concentrated.thm_k7wilf
#print axioms Paper15.Concentrated.thm_k8complete
#print axioms Paper15.Concentrated.thm_k9complete
#print axioms Paper15.Concentrated.thm_k10complete
#print axioms Paper15.Concentrated.thm_k11complete
#print axioms Paper15.Concentrated.thm_k9forced
#print axioms Paper15.Concentrated.thm_k10forced
#print axioms Paper15.Concentrated.thm_k11forced
#print axioms Paper15.Concentrated.thm_k9nonforced
#print axioms Paper15.Concentrated.cor_k7nearmiss
#print axioms Paper15.Concentrated.thm_k5signatures
#print axioms Paper15.Concentrated.thm_k7partial
#print axioms Paper15.Concentrated.thm_k7trans
#print axioms Paper15.Concentrated.thm_k8open
