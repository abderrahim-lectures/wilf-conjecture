import NumericalSemigroup.Paper15Wneg
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper15Capacity

/-!
# Paper 15, Section `sec:formal`: additive obstruction

The finite notation follows `papers/wilf-topheavy-boundary.tex`, lines
2076--2103.  `AdditiveCollisionTripleBound` is the remaining finite
collision--triple assertion, and `LevelOneAdditiveInterpretation` is the
semantic assertion identifying the level counts.  They are explicit `Prop`
parameters, not axioms.  The polynomial exclusion and all ratio calculations
in this file are unconditional.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Sum of an unordered triple with repetition. -/
def tripleSum (z : Sym ℕ 3) : ℕ := (z : Multiset ℕ).sum

/-- All pair sums, with multiplicities forgotten. -/
def pairSums (Δ : Finset ℕ) : Finset ℕ := Δ.sym2.image pairSum

/-- Pair sums below the cutoff `τ`. -/
def lowPairSums (Δ : Finset ℕ) (τ : ℕ) : Finset ℕ :=
  (pairSums Δ).filter (fun s => s < τ)

/-- The good pair sums: below `τ` and not absorbed by `Δ`. -/
def goodPairSums (Δ : Finset ℕ) (τ : ℕ) : Finset ℕ :=
  lowPairSums Δ τ \ Δ

/-- All triple sums, with multiplicities forgotten. -/
def tripleSums (Δ : Finset ℕ) : Finset ℕ := (Δ.sym 3).image tripleSum

/-- Triple sums below `τ`. -/
def lowTripleSums (Δ : Finset ℕ) (τ : ℕ) : Finset ℕ :=
  (tripleSums Δ).filter (fun s => s < τ)

/-- New triple sums: below `τ`, but neither an element of `Δ` nor a low
pair sum.  This is the paper's `D_new`. -/
def newTripleSums (Δ : Finset ℕ) (τ : ℕ) : Finset ℕ :=
  lowTripleSums Δ τ \ (Δ ∪ lowPairSums Δ τ)

/-- Number of unordered pairs with repetition, `N₂`. -/
def pairCount (Δ : Finset ℕ) : ℕ := Δ.sym2.card

/-- Number of unordered triples with repetition, `N₃`. -/
def tripleCount (Δ : Finset ℕ) : ℕ := (Δ.sym 3).card

lemma card_pairCount (Δ : Finset ℕ) :
    pairCount Δ = Nat.choose (Δ.card + 1) 2 := by
  exact Finset.card_sym2 Δ

/-- General cardinality of `Δ.sym n`; the proof is the finite `Sym`/`Sym2`
argument also used in `research/topheavy-beyond-8/Formal_K9_reduction`. -/
lemma card_sym_finset (Δ : Finset ℕ) (n : ℕ) :
    (Δ.sym n).card = Nat.choose (Δ.card + n - 1) n := by
  classical
  let T : Type := Sym {x // x ∈ Δ} n
  have hbij : (Finset.univ : Finset T).card = (Δ.sym n).card := by
    refine Finset.card_bij
      (fun (w : T) (_ : w ∈ Finset.univ) => Sym.map (Subtype.val : {x // x ∈ Δ} → ℕ) w)
      ?_ ?_ ?_
    · intro w _
      rw [Finset.mem_sym_iff]
      intro a ha
      rw [Sym.mem_map] at ha
      obtain ⟨b, _, rfl⟩ := ha
      exact b.2
    · intro w₁ _ w₂ _ h
      exact Sym.map_injective Subtype.val_injective n h
    · intro z hz
      have hzmem : ∀ a ∈ z, a ∈ Δ := Finset.mem_sym_iff.mp hz
      let f : {x // x ∈ z} → {x // x ∈ Δ} := fun x => ⟨x.1, hzmem x.1 x.2⟩
      refine ⟨Sym.map f z.attach, Finset.mem_univ _, ?_⟩
      have hcomp : (Subtype.val : {x // x ∈ Δ} → ℕ) ∘ f =
          (Subtype.val : {x // x ∈ z} → ℕ) := rfl
      rw [Sym.map_map, hcomp, Sym.attach_map_coe]
  rw [← hbij, Finset.card_univ]
  have hcardT : Fintype.card T = Nat.choose (Δ.card + n - 1) n := by
    rw [Sym.card_sym_eq_choose]
    congr 1
    rw [Fintype.card_coe]
  exact hcardT

lemma card_tripleCount (Δ : Finset ℕ) :
    tripleCount Δ = Nat.choose (Δ.card + 2) 3 := by
  rw [tripleCount, card_sym_finset]
  congr 2

lemma newTripleSums_card_le (Δ : Finset ℕ) (τ : ℕ) :
    (newTripleSums Δ τ).card ≤ tripleCount Δ := by
  calc
    (newTripleSums Δ τ).card ≤ (tripleSums Δ).card := by
      apply Finset.card_le_card
      intro s hs
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1
    _ ≤ tripleCount Δ := Finset.card_image_le

/-- The exact finite estimate remaining from the proof of `prop:additive`:
with `r_s` the pair multiplicities and `t_y` the triple multiplicities,
`(N₂ - |goodPairSums|) |Δ| ≤ 3 (N₃ - |D_new|)`.
Source: `papers/wilf-topheavy-boundary.tex`, proof of Proposition
`prop:additive`, equations (1)--(8).  The exact external validation is
`.ultramath/smxxp4gfx/m2/verify_improved.py` (4,875 cases) and the exhaustive
checker `.ultramath/smxxp4gfx/m2/exh.cpp` (τ ≤ 20). -/
def AdditiveCollisionTripleBound : Prop :=
  ∀ (Δ : Finset ℕ) (τ : ℕ),
    (∀ d ∈ Δ, 1 ≤ d ∧ d < τ) →
      (pairCount Δ - (goodPairSums Δ τ).card) * Δ.card ≤
        3 * (tripleCount Δ - (newTripleSums Δ τ).card)

/-- The semantic input used in the last step of `prop:additive`: level two is
exactly the good pair sums, and level three has at most the new triple sums
plus one offset for every pair multiset.  This is the assertion in Sections
1.1 and 1.6 of `.ultramath/smxxp4gfx/m2/REPORT.md`. -/
def LevelOneAdditiveInterpretation : Prop :=
  ∀ (S : NS) (Δ : Finset ℕ), 4 ≤ S.q → 1 ≤ Δ.card →
    (∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho) →
    S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d)) →
      S.alpha 2 = (goodPairSums Δ (S.mult - S.rho)).card ∧
      S.alpha 3 ≤ (newTripleSums Δ (S.mult - S.rho)).card + pairCount Δ

lemma levelOne_alpha_one_eq_card (S : NS) (Δ : Finset ℕ) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S)
    (hΔcard : 1 ≤ Δ.card)
    (hΔlt : ∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho)
    (hPleft : S.Pleft = insert S.mult
      (Δ.image (fun d => S.mult + d))) : S.alpha 1 = Δ.card := by
  have hmnot : S.mult ∉ Δ.image (fun d => S.mult + d) := by
    intro hm
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hm
    have hdpos := (hΔlt d hd).1
    omega
  have himg : (Δ.image (fun d => S.mult + d)).card = Δ.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact Nat.add_left_cancel hab
  have hn : nLeft S = Δ.card + 1 := by
    unfold nLeft
    rw [hPleft, Finset.card_insert_of_notMem hmnot, himg]
  have ha := levelOne_alpha_one S hq hcone
  omega

/-- Proposition `prop:additive`, conditional only on the two explicitly named
finite/semantic inputs above. -/
theorem prop_additive (hcollision : AdditiveCollisionTripleBound)
    (hinterp : LevelOneAdditiveInterpretation) (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    (Nat.choose (S.alpha 1 + 1) 2 - S.alpha 2) * S.alpha 1 ≤
      3 * (Nat.choose (S.alpha 1 + 2) 3 - S.alpha 3 +
        Nat.choose (S.alpha 1 + 1) 2) := by
  rcases hcone with ⟨Δ, hΔcard, hΔlt, hPleft⟩
  have hcone' : IsLevelOneConcentrated S := ⟨Δ, hΔcard, hΔlt, hPleft⟩
  have hA : S.alpha 1 = Δ.card :=
    levelOne_alpha_one_eq_card S Δ hq hcone' hΔcard hΔlt hPleft
  have hi := hinterp S Δ hq hΔcard hΔlt hPleft
  have hc := hcollision Δ (S.mult - S.rho) hΔlt
  have hD := newTripleSums_card_le Δ (S.mult - S.rho)
  rw [hA, hi.1]
  rw [← card_pairCount Δ, ← card_tripleCount Δ]
  apply le_trans hc
  apply Nat.mul_le_mul_left
  omega

/-- Integer/rational additive gap: the left side minus three times the right
side.  Unlike natural subtraction, this records the paper's polynomial gap
without truncation. -/
def additiveGapQ (A a2 a3 : ℕ) : ℚ :=
  (((Nat.choose (A + 1) 2 : ℕ) : ℚ) - a2) * A -
    3 * (((Nat.choose (A + 2) 3 : ℕ) : ℚ) - a3 +
      ((Nat.choose (A + 1) 2 : ℕ) : ℚ))

lemma cast_N2 (A : ℕ) :
    ((Nat.choose (A + 1) 2 : ℕ) : ℚ) = A * (A + 1) / 2 := by
  rw [ConcentratedAudit.cast_choose_two]
  push_cast
  ring

lemma cast_N3 (A : ℕ) :
    ((Nat.choose (A + 2) 3 : ℕ) : ℚ) = A * (A + 1) * (A + 2) / 6 := by
  rw [ConcentratedAudit.cast_choose_three]
  push_cast
  ring

/-- The `(α₁,α₂,α₃)` entries of `σ₅(t)`. -/
def formal5A (t : ℕ) : ℕ := 600 * t
def formal5B (t : ℕ) : ℕ := 90000 * t ^ 2
def formal5C (t : ℕ) : ℕ := 36000000 * t ^ 3

/-- The `(α₁,α₂,α₃)` entries of `σ₆(t)`. -/
def formal6A (t : ℕ) : ℕ := 3600 * t
def formal6B (t : ℕ) : ℕ := 3240000 * t ^ 2
/-- `A³/6-A²/100` for `A=3600t`, written without natural subtraction. -/
def formal6C (t : ℕ) : ℕ := 129600 * t ^ 2 * (60000 * t - 1)

/-- Corollary `cor:additiveexclude`: both formal families have strictly
positive additive gap. -/
theorem cor_additiveexclude (t : ℕ) (ht : 1 ≤ t) :
    0 < additiveGapQ (formal5A t) (formal5B t) (formal5C t) ∧
    0 < additiveGapQ (formal6A t) (formal6B t) (formal6C t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hN2five := cast_N2 (formal5A (s + 1))
  have hN3five := cast_N3 (formal5A (s + 1))
  have hN2six := cast_N2 (formal6A (s + 1))
  have hN3six := cast_N3 (formal6A (s + 1))
  have hfive : additiveGapQ (formal5A (s + 1)) (formal5B (s + 1))
      (formal5C (s + 1)) =
      53098500 + 160198500 * (s : ℚ) + 161100000 * (s : ℚ) ^ 2 +
        54000000 * (s : ℚ) ^ 3 := by
    rw [additiveGapQ, hN2five, hN3five]
    simp only [formal5A, formal5B, formal5C]
    push_cast
    ring
  have hsub6 : 1 ≤ 60000 * (s + 1) := by omega
  have hsix : additiveGapQ (formal6A (s + 1)) (formal6B (s + 1))
      (formal6C (s + 1)) =
      11631202200 + 34926413400 * (s : ℚ) + 34959211200 * (s : ℚ) ^ 2 +
        11664000000 * (s : ℚ) ^ 3 := by
    rw [additiveGapQ, hN2six, hN3six]
    simp only [formal6A, formal6B, formal6C]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hsub6]
    push_cast
    ring
  rw [hfive, hsix]
  constructor <;> positivity

end

end Paper15
end NumericalSemigroup
