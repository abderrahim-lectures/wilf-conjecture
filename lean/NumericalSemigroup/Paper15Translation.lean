import NumericalSemigroup.Paper15GeneralKReduction
import NumericalSemigroup.AperyCertificate

/-!
# Paper 15: separated translation families

The parameters are natural numbers with `ζ ≤ δ`; this is the nonnegative
normal form of the integer definition after a common translation.  The
semigroup constructor requires exactly the conductor-gap condition needed by
`AperyCertificate.ofGenerators`.
-/

namespace Paper15.Concentrated

noncomputable section

open NumericalSemigroup

/-- Parameters `X, ζ, δ, A` of a translation family. -/
structure TranslationParams where
  X : Finset ℕ
  zeta : ℕ
  delta : ℕ
  A : ℕ
  zeta_le_delta : zeta ≤ delta

/-- **Paper 15, `def:translation`**: the complete parameter type of a
translation family. -/
abbrev TranslationFamily := TranslationParams

namespace TranslationParams

/-- `ρ = δ - ζ`. -/
def rho (p : TranslationParams) : ℕ := p.delta - p.zeta

/-- `m = 2A + δ`. -/
def mult (p : TranslationParams) : ℕ := 2 * p.A + p.delta

/-- `Δ = A + X`. -/
def offsets (p : TranslationParams) : Finset ℕ := p.X.image (fun x => p.A + x)

/-- `c = 4m - ρ`. -/
def conductor (p : TranslationParams) : ℕ := 4 * p.mult - p.rho

/-- The generators `m, m + Δ` as a finset. -/
def shiftedGenerators (p : TranslationParams) : Finset ℕ :=
  p.offsets.image (fun d => p.mult + d)

/-- The generator list used by the generic Apéry-certificate API. -/
def generators (p : TranslationParams) : List ℕ :=
  p.mult :: p.shiftedGenerators.toList

/-- `S = ⟨m,m+Δ⟩ ∪ [c,∞)` at the level of carriers. -/
def carrier (p : TranslationParams) : Set ℕ :=
  AperyCertificate.genCarrier p.generators p.conductor

/-- The distinct unordered pair sums `2X`, including doubles. -/
def pairSums (p : TranslationParams) : Finset ℕ :=
  p.X.sym2.image GeneralK.pairSum

/-- The distinct unordered triple sums `3X`. -/
def tripleSums (p : TranslationParams) : Finset ℕ :=
  (p.X.sym 3).image GeneralK.tripleSum

/-- `α₂ = |2X ∩ [0,ζ)|` in the nonnegative normal form. -/
def alpha2 (p : TranslationParams) : ℕ :=
  (p.pairSums.filter (fun s => s < p.zeta)).card

/-- `α₃ = |2X| - α₂ - 1_{δ∈2X}`. -/
def alpha3 (p : TranslationParams) : ℕ :=
  p.pairSums.card - p.alpha2 - (if p.delta ∈ p.pairSums then 1 else 0)

/-- `α₄ = |3X| - |(X+δ) ∩ 3X|`. -/
def alpha4 (p : TranslationParams) : ℕ :=
  p.tripleSums.card - ((p.X.image (fun x => x + p.delta)) ∩ p.tripleSums).card


/-- Exact arithmetic identity `α₂ + α₃ + 1_{δ∈2X} = |2X|`. -/
lemma alpha2_add_alpha3_add_indicator (p : TranslationParams) :
    p.alpha2 + p.alpha3 + (if p.delta ∈ p.pairSums then 1 else 0) =
      p.pairSums.card := by
  classical
  have hfilter := Finset.card_filter_add_card_filter_not
    (s := p.pairSums) (p := fun s => s < p.zeta)
  by_cases hδ : p.delta ∈ p.pairSums
  · have hδnot : p.delta ∉ p.pairSums.filter (fun s => s < p.zeta) := by
      simp only [Finset.mem_filter]
      exact fun h => (Nat.not_lt_of_ge p.zeta_le_delta h.2)
    have hsub : insert p.delta (p.pairSums.filter (fun s => s < p.zeta)) ⊆
        p.pairSums := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hδ
      · exact (Finset.mem_filter.mp hs).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hδnot] at hcard
    simp only [alpha2, alpha3, hδ, ite_true]
    omega
  · simp only [alpha2, alpha3, hδ, ite_false]
    omega

/-- Validity conditions needed to turn a translation carrier into an `NS`.
The gap condition is precisely the one characterized by
`ζ - 1 ∉ 2X` in `lem:translation` for large `A`. -/
structure Valid (p : TranslationParams) : Prop where
  two_le_mult : 2 ≤ p.mult
  mult_le_conductor : p.mult ≤ p.conductor
  conductor_gap : p.conductor - 1 ∉ p.carrier

lemma mult_pos (p : TranslationParams) (h : p.Valid) : 0 < p.mult := by
  have hm := h.two_le_mult
  omega

lemma two_le_conductor (p : TranslationParams) (h : p.Valid) : 2 ≤ p.conductor := by
  have hm := h.two_le_mult
  have hc := h.mult_le_conductor
  omega

lemma generator_ge_mult (p : TranslationParams) :
    ∀ g ∈ p.generators, p.mult ≤ g := by
  intro g hg
  simp only [generators, List.mem_cons, shiftedGenerators, Finset.mem_toList,
    Finset.mem_image] at hg
  rcases hg with rfl | ⟨d, hd, rfl⟩
  · exact le_rfl
  · exact Nat.le_add_right p.mult d

lemma mult_mem_generators (p : TranslationParams) : p.mult ∈ p.generators := by
  simp [generators]

/-- The numerical semigroup attached to a valid translation family. -/
def toNS (p : TranslationParams) (h : p.Valid) : NS :=
  AperyCertificate.ofGenerators p.mult (mult_pos p h) h.two_le_mult p.generators
    (generator_ge_mult p) (mult_mem_generators p) p.conductor
    (two_le_conductor p h) h.mult_le_conductor

lemma toNS_mult (p : TranslationParams) (h : p.Valid) :
    (p.toNS h).mult = p.mult := by
  exact AperyCertificate.mult_ofGenerators p.mult (mult_pos p h) h.two_le_mult
    p.generators (generator_ge_mult p) (mult_mem_generators p) p.conductor
    (two_le_conductor p h) h.mult_le_conductor

lemma toNS_conductor (p : TranslationParams) (h : p.Valid) :
    (p.toNS h).conductor = p.conductor := by
  exact AperyCertificate.conductor_ofGenerators p.mult (mult_pos p h) h.two_le_mult
    p.generators (generator_ge_mult p) (mult_mem_generators p) p.conductor
    (two_le_conductor p h) h.mult_le_conductor h.conductor_gap

lemma toNS_q_formula (p : TranslationParams) (h : p.Valid) :
    (p.toNS h).q = (p.conductor + p.mult - 1) / p.mult := by
  exact AperyCertificate.q_ofGenerators p.mult (mult_pos p h) h.two_le_mult
    p.generators (generator_ge_mult p) (mult_mem_generators p) p.conductor
    (two_le_conductor p h) h.mult_le_conductor h.conductor_gap

lemma toNS_rho_formula (p : TranslationParams) (h : p.Valid) :
    (p.toNS h).rho = ((p.conductor + p.mult - 1) / p.mult) * p.mult - p.conductor := by
  exact AperyCertificate.rho_ofGenerators p.mult (mult_pos p h) h.two_le_mult
    p.generators (generator_ge_mult p) (mult_mem_generators p) p.conductor
    (two_le_conductor p h) h.mult_le_conductor h.conductor_gap

lemma toNS_q_four (p : TranslationParams) (h : p.Valid) (hr : p.rho < p.mult) :
    (p.toNS h).q = 4 := by
  rw [toNS_q_formula p h]
  apply Nat.div_eq_of_lt_le
  · have hm := mult_pos p h
    unfold conductor
    omega
  · have hm := mult_pos p h
    unfold conductor
    omega

lemma toNS_rho (p : TranslationParams) (h : p.Valid) (hr : p.rho < p.mult) :
    (p.toNS h).rho = p.rho := by
  rw [toNS_rho_formula p h, ← toNS_q_formula p h, toNS_q_four p h hr]
  unfold conductor
  omega

end TranslationParams

end

end Paper15.Concentrated

#print axioms Paper15.Concentrated.TranslationParams.alpha2_add_alpha3_add_indicator
#print axioms Paper15.Concentrated.TranslationParams.toNS_mult
#print axioms Paper15.Concentrated.TranslationParams.toNS_conductor
#print axioms Paper15.Concentrated.TranslationParams.toNS_q_four
#print axioms Paper15.Concentrated.TranslationParams.toNS_rho
