import Mathlib

/-!
# The uniform weighted-shadow bound for monomials

A degree `r + 1` monomial is represented by `Sym α (r + 1)`, a multiset of
`r + 1` variables.  Every occurrence of a variable gives one weighted face.
The total weight of a face `b` in the fibre over `b` and a variable `i` is
`count i b + 1`.  Summing over `i` gives `card α + r`, proving the elementary
`Macaulay band` bound without using Kruskal--Katona or Macaulay's theorem.
-/

namespace MonomialBand

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The faces of the monomials in `A`, counted with multiplicity in the proof
of `weightedShadow_band` but as a finset here. -/
def downShadow {r : ℕ} (A : Finset (Sym α (r + 1))) : Finset (Sym α r) :=
  A.biUnion fun m =>
    (Finset.univ : Finset {i // i ∈ m}).image fun i => m.erase i.1 i.2

/-- Weighted occurrences in a given monomial. -/
abbrev WeightedFaces {r : ℕ} (A : Finset (Sym α (r + 1))) :=
  Σ m : A, Σ i : α, Fin (Multiset.count i (m.1 : Multiset α))

/-- Possible weights above a given face. -/
abbrev WeightAbove {r : ℕ} (A : Finset (Sym α (r + 1))) :=
  Σ b : downShadow A, Σ i : α,
    Fin (Multiset.count i (b.1 : Multiset α) + 1)

namespace WeightedFaces

variable {r : ℕ} {A : Finset (Sym α (r + 1))}

/-- Map a weighted face to its face, its variable, and its copy. -/
def toAbove : WeightedFaces A → WeightAbove A
  | ⟨m, i, j⟩ =>
      have hi : i ∈ m.1 := Multiset.count_pos.mp j.pos
      have hc : Multiset.count i (m.1.erase i hi : Multiset α) + 1 =
          Multiset.count i (m.1 : Multiset α) := by
        rw [Sym.coe_erase, Multiset.count_erase_self]
        exact Nat.sub_add_cancel (Multiset.count_pos.mpr hi)
      let b : downShadow A := ⟨m.1.erase i hi, by
        apply Finset.mem_biUnion.mpr
        refine ⟨m.1, m.2, Finset.mem_image.mpr ?_⟩
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩⟩
      ⟨b, i, Fin.cast hc.symm j⟩

lemma toAbove_injective : Function.Injective (toAbove (A := A)) := by
  rintro ⟨m, i, j⟩ ⟨n, k, l⟩ h
  have hb : m.1.erase i (Multiset.count_pos.mp j.pos) =
      n.1.erase k (Multiset.count_pos.mp l.pos) := by
    exact congrArg (fun z : WeightAbove A => z.1.1) h
  have hik : i = k := congrArg (fun z : WeightAbove A => z.2.1) h
  subst k
  have hmn : m = n := by
    apply Subtype.ext
    apply Sym.coe_injective
    have hb' := congrArg (fun z : Sym α r => (z : Multiset α)) hb
    simp only [Sym.coe_erase] at hb'
    calc
      (m.1 : Multiset α) = i ::ₘ (m.1.erase i (Multiset.count_pos.mp j.pos) : Multiset α) :=
        (Multiset.cons_erase (Multiset.count_pos.mp j.pos)).symm
      _ = i ::ₘ (n.1.erase i (Multiset.count_pos.mp l.pos) : Multiset α) :=
        congrArg (fun t : Multiset α => i ::ₘ t) hb'
      _ = (n.1 : Multiset α) := Multiset.cons_erase (Multiset.count_pos.mp l.pos)
  subst n
  have hjl : j = l := by
    apply Fin.ext
    exact congrArg (fun z : WeightAbove A => (z.2.2 : ℕ)) h
  subst l
  rfl

lemma card_weightedFaces :
    Fintype.card (WeightedFaces A) = A.card * (r + 1) := by
  classical
  simp only [WeightedFaces, Fintype.card_sigma, Fintype.card_fin]
  calc
    (∑ m : A, ∑ _i : α, Multiset.count _i (m.1 : Multiset α)) =
        ∑ _m : A, (r + 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
      exact m.1.2
    _ = A.card * (r + 1) := by simp [mul_comm]

lemma card_weightAbove :
    Fintype.card (WeightAbove A) = (downShadow A).card * (Fintype.card α + r) := by
  classical
  simp only [WeightAbove, Fintype.card_sigma, Fintype.card_fin]
  calc
    (∑ b : downShadow A, ∑ i : α, (Multiset.count i (b.1 : Multiset α) + 1)) =
        ∑ _b : downShadow A, (Fintype.card α + r) := by
      apply Finset.sum_congr rfl
      intro b hb
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      rw [Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
      simp [Nat.add_comm]
    _ = (downShadow A).card * (Fintype.card α + r) := by simp

end WeightedFaces

/-- **Weighted shadow lemma.** -/
theorem weightedShadow_band {r : ℕ} (A : Finset (Sym α (r + 1))) :
    (r + 1) * A.card ≤ (Fintype.card α + r) * (downShadow A).card := by
  have h := Fintype.card_le_of_injective WeightedFaces.toAbove
    (WeightedFaces.toAbove_injective (A := A))
  rw [WeightedFaces.card_weightedFaces, WeightedFaces.card_weightAbove] at h
  nlinarith

end MonomialBand

namespace MonomialBand

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite level family closed under all variable-divisor faces. -/
def IsMulticomplex (L : ∀ r, Finset (Sym α r)) : Prop :=
  ∀ r, downShadow (L (r + 1)) ⊆ L r

/-- The band bound at every consecutive pair of levels of a finite
multicomplex. -/
theorem band_of_isMulticomplex {L : ∀ r, Finset (Sym α r)}
    (hL : IsMulticomplex L) (r : ℕ) :
    (r + 1) * (L (r + 1)).card ≤
      (Fintype.card α + r) * (L r).card := by
  calc
    (r + 1) * (L (r + 1)).card ≤
        (Fintype.card α + r) * (downShadow (L (r + 1))).card :=
      weightedShadow_band (L (r + 1))
    _ ≤ (Fintype.card α + r) * (L r).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card (hL r))

/-- Every degree-`r` level is bounded by the full polynomial-ring level. -/
theorem card_le_full_level {r : ℕ} (A : Finset (Sym α r)) :
    A.card ≤ (Fintype.card α + r - 1).choose r := by
  calc
    A.card ≤ (Finset.univ : Finset (Sym α r)).card := Finset.card_le_univ _
    _ = Fintype.card (Sym α r) := Finset.card_univ
    _ = (Fintype.card α + r - 1).choose r := Sym.card_sym_eq_choose r

end MonomialBand

#print axioms MonomialBand.card_le_full_level
#print axioms MonomialBand.weightedShadow_band
#print axioms MonomialBand.band_of_isMulticomplex
