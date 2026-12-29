import NumericalSemigroup.Paper16HeightTwo
import NumericalSemigroup.Paper16M4FamilyCount

open NumericalSemigroup

namespace Paper16

noncomputable section

variable {ι : Type*} [PartialOrder ι] [Fintype ι] [DecidableEq ι]
local instance : DecidableLE ι := Classical.decRel _
local instance : DecidableLT ι := Classical.decRel _
local instance : Fintype (HeightTwo.QHat ι) := HeightTwo.instFintypeQHat
local instance : LocallyFiniteOrder (HeightTwo.QHat ι) := HeightTwo.instLocallyFiniteOrderQHat

/-- The nonzero Apéry elements as a finite type. A wrapper avoids the
natural order inherited by a subtype of `ℕ`. -/
structure Q (S : NS) where
  val : ℕ
  mem : val ∈ S.apery.erase 0
  deriving DecidableEq

@[ext] lemma Q.ext {S : NS} {x y : Q S} (h : x.1 = y.1) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The wrapper is equivalent to the underlying finset subtype. -/
def QEquiv (S : NS) : Q S ≃ ↥(S.apery.erase 0) where
  toFun q := ⟨q.1, q.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (S : NS) : Fintype (Q S) := Fintype.ofEquiv _ (QEquiv S).symm

/-- Semigroup divisibility order. -/
def SemigroupLE (S : NS) (x y : ℕ) : Prop := ∃ d : ℕ, d ∈ S ∧ x + d = y

instance (S : NS) : PartialOrder (Q S) where
  le x y := SemigroupLE S x.1 y.1
  le_refl x := ⟨0, S.zero_mem, by simp⟩
  lt x y := SemigroupLE S x.1 y.1 ∧ ¬SemigroupLE S y.1 x.1
  le_trans := by
    rintro x y z ⟨d, hd, hxy⟩ ⟨e, he, hyz⟩
    refine ⟨d + e, S.add_mem hd he, ?_⟩
    change x.1 + (d + e) = z.1
    omega
  le_antisymm := by
    rintro x y ⟨d, hd, hxy⟩ ⟨e, he, hyx⟩
    apply Q.ext
    change x.1 = y.1
    omega
  lt_iff_le_not_ge _ _ := Iff.rfl

lemma Q_lt_iff (S : NS) {x y : Q S} :
    x < y ↔ StrictSemigroupOrder S x.1 y.1 := by
  constructor
  · rintro ⟨hxy, hyx⟩
    have hxy' : x.1 ≤ y.1 := by
      rcases hxy with ⟨d, hd, eq⟩
      omega
    have hne : x.1 ≠ y.1 := by
      intro h
      apply hyx
      change SemigroupLE S y.1 x.1
      rw [h]
      exact ⟨0, S.zero_mem, by simp⟩
    refine ⟨by omega, ?_⟩
    rcases hxy with ⟨d, hd, eq⟩
    have hd' : y.1 - x.1 = d := by omega
    rwa [hd']
  · rintro ⟨hxy, hd⟩
    have hle : SemigroupLE S x.1 y.1 := by
      refine ⟨y.1 - x.1, hd, ?_⟩
      omega
    refine ⟨hle, ?_⟩
    intro hyx
    have : y.1 ≤ x.1 := by
      rcases hyx with ⟨e, he, eq⟩
      omega
    omega

/-- Residue index of a nonzero Apéry element. -/
def QResidue (S : NS) (x : Q S) : Fin S.mult :=
  ⟨x.1 % S.mult, Nat.mod_lt x.1 S.mult_pos⟩

lemma QResidue_rep (S : NS) (x : Q S) : S.aperyRep (QResidue S x) = x.1 :=
  (S.eq_aperyRep_of_mem_apery (Finset.mem_erase.mp x.2).2).symm

lemma QResidue_ne_zero (S : NS) (x : Q S) : (QResidue S x).1 ≠ 0 := by
  intro hr
  have hrep := QResidue_rep S x
  have hz : S.aperyRep (QResidue S x) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply S.aperyRep_le _ S.zero_mem
    change 0 = (QResidue S x).1
    exact hr.symm
  have hx0 : x.1 = 0 := by rw [← hrep, hz]
  exact (Finset.mem_erase.mp x.2).1 hx0

lemma Q_card (S : NS) : Fintype.card (Q S) = S.mult - 1 := by
  rw [Fintype.card_congr (QEquiv S), Fintype.card_coe, Finset.card_erase_of_mem]
  · rw [S.apery_card]
  · exact S.mem_apery.mpr S.isApery_zero

/-- The first and second levels of the explicit family. -/
def FamilyFirst (a b : ℕ) (x : ℕ) : Prop :=
  ∃ i : ℕ, i ∈ Finset.Icc 1 a ∧ (a + b + 1) + i = x

def FamilySecond (a b : ℕ) (x : ℕ) : Prop :=
  ∃ j : ℕ, j ∈ Finset.Icc 1 b ∧ 2 * (a + b + 1) + a + j = x

lemma family_q_cases (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Q (familyNS a b ha)) :
    FamilyFirst a b x.1 ∨ FamilySecond a b x.1 := by
  have hx : x.1 ∈ familyApery a b := by
    rw [← familyNS_apery a b ha hb]
    exact (Finset.mem_erase.mp x.2).2
  have hx0 : x.1 ≠ 0 := (Finset.mem_erase.mp x.2).1
  simp only [familyApery, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image] at hx
  rcases hx with hx | hx
  · exact (hx0 hx).elim
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

lemma family_lt_levels (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {x y : Q (familyNS a b ha)} (hxy : x < y) :
    FamilyFirst a b x.1 ∧ FamilySecond a b y.1 := by
  have hs := (Q_lt_iff (familyNS a b ha)).mp hxy
  rcases family_q_cases a b ha hb x with hx | hx <;>
    rcases family_q_cases a b ha hb y with hy | hy
  · rcases hx with ⟨i, hi, hix⟩
    rcases hy with ⟨j, hj, hjy⟩
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    exfalso
    have hd : y.1 - x.1 = j - i := by omega
    have hno := family_no_same_level_comparability a b ha hs.1 hd (by omega)
    exact hno hs
  · exact ⟨hx, hy⟩
  · exfalso
    rcases hx with ⟨i, hi, hix⟩
    rcases hy with ⟨j, hj, hjy⟩
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have hge : x.1 ≥ y.1 := by
      calc
        x.1 = 2 * (a + b + 1) + a + i := hix.symm
        _ ≥ (a + b + 1) + j := by omega
        _ = y.1 := hjy
    exact (Nat.not_lt_of_ge hge) hs.1
  · rcases hx with ⟨i, hi, hix⟩
    rcases hy with ⟨j, hj, hjy⟩
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    exfalso
    have hd : y.1 - x.1 = j - i := by omega
    have hno := family_no_same_level_comparability a b ha hs.1 hd (by omega)
    exact hno hs

lemma family_predecessorsMinimal (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    HeightTwo.PredecessorsMinimal (Q (familyNS a b ha)) := by
  intro x y hxy hy
  by_contra hx
  rcases not_isMin_iff.mp hx with ⟨z, hzx⟩
  have hxy' := family_lt_levels a b ha hb hxy
  have hzx' := family_lt_levels a b ha hb hzx
  rcases hxy'.1 with ⟨i, hi, hix⟩
  rcases hzx'.2 with ⟨j, hj, hjx⟩
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  omega

/-- First-level element of the family Apéry poset. -/
def familyFirstQ (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 a) : Q (familyNS a b ha) := by
  have hi' := Finset.mem_Icc.mp hi
  refine ⟨(a + b + 1) + i, Finset.mem_erase.mpr ⟨by omega, ?_⟩⟩
  rw [familyNS_apery a b ha hb]
  simp only [familyApery, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨i, hi, rfl⟩)

/-- Second-level element of the family Apéry poset. -/
def familySecondQ (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 b) : Q (familyNS a b ha) := by
  have hj' := Finset.mem_Icc.mp hj
  refine ⟨2 * (a + b + 1) + a + j, Finset.mem_erase.mpr ⟨by omega, ?_⟩⟩
  rw [familyNS_apery a b ha hb]
  simp only [familyApery, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr ⟨j, hj, rfl⟩)

lemma family_strictComparable_card (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (HeightTwo.strictComparable (Q (familyNS a b ha))).card = familyE a b := by
  symm
  unfold familyE HeightTwo.strictComparable
  apply Finset.card_bij
    (fun p hp => (familyFirstQ a b ha hb (i := p.1) (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
      familySecondQ a b ha hb (j := p.2) (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    apply (Q_lt_iff (familyNS a b ha)).mpr
    apply (family_comparability_iff a b ha
      (Finset.mem_product.mp hp'.1).1 (Finset.mem_product.mp hp'.1).2).mpr
    exact hp'.2
  · intro p hp r hr heq
    apply Prod.ext
    · have h := congrArg (fun z => z.1.1) heq
      dsimp [familyFirstQ] at h
      change p.1 = r.1
      omega
    · have h := congrArg (fun z => z.2.1) heq
      dsimp [familySecondQ] at h
      change p.2 = r.2
      omega
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hlt := hz'.2
    have hlev := family_lt_levels a b ha hb hlt
    rcases hlev.1 with ⟨i, hi, hix⟩
    rcases hlev.2 with ⟨j, hj, hjx⟩
    have hcomp : j ≤ i := by
      have hsraw := (Q_lt_iff (familyNS a b ha)).mp hlt
      rw [← hix, ← hjx] at hsraw
      exact (family_comparability_iff a b ha hi hj).mp hsraw
    refine ⟨(i, j), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hcomp⟩
    · apply Prod.ext
      · apply Q.ext
        exact hix
      · apply Q.ext
        exact hjx

/-- **Actual Möbius formula for the explicit family (`thm:depth2mu`).** -/
theorem family_reducedMu (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (IncidenceAlgebra.mu ℤ)
      (⊥ : HeightTwo.QHat (Q (familyNS a b ha))) (⊤ : HeightTwo.QHat (Q (familyNS a b ha))) =
      ((a + b + 1 : ℕ) : ℤ) - 2 - (familyE a b : ℤ) := by
  rw [HeightTwo.reducedMu_eq_card_sub_one_sub_comparabilities
    (family_predecessorsMinimal a b ha hb), Q_card, family_strictComparable_card a b ha hb,
    familyNS_mult]
  push_cast
  ring

end
end Paper16
