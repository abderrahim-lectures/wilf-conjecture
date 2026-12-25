import NumericalSemigroup.Paper28GoodCore

namespace Wilf28
open NumericalSemigroup

namespace GoodSemigroup
variable (S : GoodSemigroup)

/-- A shift `(d1,d2)` whose full quadrant lies in `S`. -/
def QuadrantConductor (d1 d2 : ℕ) : Prop :=
  ∀ a b : ℕ, d1 ≤ a → d2 ≤ b → S.mem a b

lemma quadrant_conductor_min {d1 d2 e1 e2 : ℕ}
    (hd : S.QuadrantConductor d1 d2) (he : S.QuadrantConductor e1 e2) :
    S.QuadrantConductor (min d1 e1) (min d2 e2) := by
  intro a b ha hb
  let y1 := if d1 ≤ e1 then a else max a d1
  let z1 := if d1 ≤ e1 then max a e1 else a
  let y2 := if d2 ≤ e2 then b else max b d2
  let z2 := if d2 ≤ e2 then max b e2 else b
  have hy1 : d1 ≤ y1 := by
    dsimp [y1]; split_ifs with h
    · simpa [Nat.min_eq_left h] using ha
    · exact le_max_right _ _
  have hz1 : e1 ≤ z1 := by
    dsimp [z1]; split_ifs with h
    · exact le_max_right _ _
    · have hle : e1 ≤ d1 := le_of_not_ge h
      simpa [Nat.min_eq_right hle] using ha
  have hy2 : d2 ≤ y2 := by
    dsimp [y2]; split_ifs with h
    · simpa [Nat.min_eq_left h] using hb
    · exact le_max_right _ _
  have hz2 : e2 ≤ z2 := by
    dsimp [z2]; split_ifs with h
    · exact le_max_right _ _
    · have hle : e2 ≤ d2 := le_of_not_ge h
      simpa [Nat.min_eq_right hle] using hb
  have hmin1 : min y1 z1 = a := by
    dsimp [y1, z1]; split_ifs with h
    · exact min_eq_left (le_max_left _ _)
    · exact min_eq_right (le_max_left _ _)
  have hmin2 : min y2 z2 = b := by
    dsimp [y2, z2]; split_ifs with h
    · exact min_eq_left (le_max_left _ _)
    · exact min_eq_right (le_max_left _ _)
  have hy : S.mem y1 y2 := hd y1 y2 hy1 hy2
  have hz : S.mem z1 z2 := he z1 z2 hz1 hz2
  have hm := S.mem_min hy hz
  rwa [hmin1, hmin2] at hm

/-- The conductor `(c1,c2)` of `S` is a quadrant conductor. -/
lemma conductor_quadrant : S.QuadrantConductor S.c1 S.c2 := by
  intro a b ha hb
  exact S.mem_of_ge ha hb

/-- The conductor is the least quadrant conductor in the componentwise order. -/
lemma conductor_le_of_quadrant {d1 d2 : ℕ} (hd : S.QuadrantConductor d1 d2) :
    S.c1 ≤ d1 ∧ S.c2 ≤ d2 := by
  by_contra hnot
  have hne : ¬ (S.c1 ≤ d1 ∧ S.c2 ≤ d2) := hnot
  -- min of the two conductors is a conductor, and is strictly below c
  have hmin := S.quadrant_conductor_min (S.conductor_quadrant) hd
  let m1 := min S.c1 d1
  let m2 := min S.c2 d2
  have hm1le : m1 ≤ S.c1 := min_le_left _ _
  have hm2le : m2 ≤ S.c2 := min_le_left _ _
  have hneq : (m1, m2) ≠ (S.c1, S.c2) := by
    intro h
    apply hnot
    constructor
    · by_cases h1 : S.c1 ≤ d1
      · exact h1
      · have hm : m1 = d1 := Nat.min_eq_right (le_of_not_ge h1)
        have hc : m1 = S.c1 := congrArg Prod.fst h
        omega
    · by_cases h2 : S.c2 ≤ d2
      · exact h2
      · have hm : m2 = d2 := Nat.min_eq_right (le_of_not_ge h2)
        have hc : m2 = S.c2 := congrArg Prod.snd h
        omega
  -- m1,m2 are positive, otherwise local contradiction
  have hm1pos : 1 ≤ m1 := by
    by_contra h0
    have hzero : m1 = 0 := by omega
    have hmem := hmin 0 S.c2 (by omega) hm2le
    have hloc := S.mem_local hmem (Or.inl rfl)
    have h2 : S.c2 = 0 := hloc.2
    have := S.hc2
    omega
  have hm2pos : 1 ≤ m2 := by
    by_contra h0
    have hzero : m2 = 0 := by omega
    have hmem := hmin S.c1 0 hm1le (by omega)
    have hloc := S.mem_local hmem (Or.inr rfl)
    have h1 : S.c1 = 0 := hloc.1
    have := S.hc1
    omega
  obtain ⟨x, y, hx1, hx2, hy1, hy2, hnotmem⟩ :=
    S.cond_min m1 m2 hm1pos hm1le hm2pos hm2le hneq
  have hmem := hmin x y hx1 hy1
  unfold GoodSemigroup.mem at hmem
  rw [Nat.min_eq_left hx2, Nat.min_eq_left hy2] at hmem
  exact hnotmem hmem

/-- The first projection length contribution `l₁ = |{a < c1 : ∃b, (a,b)∈S}|`. -/
def l1 : ℕ :=
  ((Finset.range S.c1).filter (fun a => ∃ b, b ≤ S.c2 ∧ (a, b) ∈ S.small)).card

/-- The second projection length contribution `l₂ = |{b < c2 : (c1,b)∈S}|`. -/
def l2 : ℕ :=
  ((Finset.range S.c2).filter (fun b => (S.c1, b) ∈ S.small)).card

/-- Length `ℓ(S) = l₁ + l₂`, matching Proposition 1.6 of Maugeri--Zito for d=2. -/
def length : ℕ := S.l1 + S.l2

/-- `c_S = c1 + c2`. -/
def cS : ℕ := S.c1 + S.c2

/-- Genus `g(S) = c_S - ℓ(S)` (Maugeri--Zito Remark 1.4). -/
def genus : ℕ := S.cS - S.length

lemma l1_le : S.l1 ≤ S.c1 := by
  unfold l1
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

lemma l2_le : S.l2 ≤ S.c2 := by
  unfold l2
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

lemma length_le_cS : S.length ≤ S.cS := by
  unfold length cS
  have h1 := S.l1_le
  have h2 := S.l2_le
  omega

lemma genus_add_length : S.genus + S.length = S.cS := by
  unfold genus
  have h := S.length_le_cS
  omega

lemma length_eq_of_components {n1 n2 : ℕ} (h1 : S.l1 = n1) (h2 : S.l2 = n2) :
    S.length = n1 + n2 := by
  unfold length; rw [h1, h2]

/-- `Delta^S(α) = ∅` for `α ∈ [0,c1]×[0,c2]`, expressed as a bounded decidable
predicate.  This is the finite equivalent of Delgado's criterion used in the
census of Proposition `prop:goodcensus`. -/
def DeltaEmptyAt (a b : ℕ) : Prop :=
  (a = S.c1 ∨ ∀ y ∈ Finset.range (S.c2 + 1),
      ((S.c2 : ℤ) - 1 - (b : ℤ) < (y : ℤ)) → ¬ S.mem (S.c1 - 1 - a) y) ∧
  (b = S.c2 ∨ ∀ x ∈ Finset.range (S.c1 + 1),
      ((S.c1 : ℤ) - 1 - (a : ℤ) < (x : ℤ)) → ¬ S.mem x (S.c2 - 1 - b))

/-- Delgado symmetry criterion, checked on the finite box `[0,c1]×[0,c2]`.
For a local good semigroup this is equivalent to the unbounded criterion
`α∈S ↔ Δ^S(f-α)=∅` for all `α∈ℤ²`; see the audit/report for the clipping
argument (the truth value only depends on `min α_i c_i`). -/
def Symmetric : Prop :=
  ∀ a ∈ Finset.range (S.c1 + 1), ∀ b ∈ Finset.range (S.c2 + 1),
    S.mem a b ↔ S.DeltaEmptyAt a b

end GoodSemigroup

end Wilf28
