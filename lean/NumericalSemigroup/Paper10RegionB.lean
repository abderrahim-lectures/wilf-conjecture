import NumericalSemigroup.Paper9BlockConstruction
import NumericalSemigroup.Paper10Core

/-!
# Paper 10, Region B

This module develops the finite-sumset part of `thm:regionb` and its
specialized semigroup construction.  All computations are parametric in the
`B₃` input; no finite enumeration is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10
namespace RegionB

open Paper9

/-- The two-sum set after adjoining the distant point `w`. -/
noncomputable def twoSum (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
  sumSetN (insert w A) 2

/-- The two-sums which survive the two Apéry obstructions. -/
noncomputable def sigma (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
  twoSum A w \ {0, 2 * w}

/-- Residues of sums of a generator and a surviving level-three element. -/
noncomputable def topResidues (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
  ((sumPairSet (insert w A) (sigma A w)).filter (fun t => t < 2 * w)) \
    (insert w A)

/-- The corrected unfiltered decomposition of the top residues. -/
noncomputable def topSum (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
  (sumSetN A 3).erase 0 ∪ (sumSetN A 2).image (fun a => w + a)

/-- Membership in `insert w A`, in the order used by the case splits. -/
lemma mem_insert_iff' {A : Finset ℕ} {w x : ℕ} :
    x ∈ insert w A ↔ x = w ∨ x ∈ A := by
  simp [eq_comm]

/-- Every element of `A` is an element of the enlarged set. -/
lemma mem_insert_of_mem {A : Finset ℕ} {w x : ℕ} (hx : x ∈ A) :
    x ∈ insert w A := by
  exact Finset.mem_insert_of_mem hx

/-- The point `w` belongs to the enlarged set. -/
lemma w_mem_insert (A : Finset ℕ) (w : ℕ) : w ∈ insert w A := by
  exact Finset.mem_insert_self w A

/-- Two-sums of `A` embed in two-sums of `insert w A`. -/
lemma twoSum_subset_of_mem {A : Finset ℕ} {w s : ℕ}
    (hs : s ∈ sumSetN A 2) : s ∈ twoSum A w := by
  rw [twoSum, mem_sumSetN_two_iff]
  rw [mem_sumSetN_two_iff] at hs
  rcases hs with ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, rfl⟩

/-- Membership in the removed two-element set, as two inequalities. -/
lemma mem_not_pair_iff {s w : ℕ} :
    s ∉ ({0, 2 * w} : Finset ℕ) ↔ s ≠ 0 ∧ s ≠ 2 * w := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, and_comm]

/-- Set-theoretic decomposition `2X = 2A ∪ (w+A) ∪ {2w}`. -/
lemma twoSum_eq (A : Finset ℕ) (w : ℕ) :
    twoSum A w = (sumSetN A 2 ∪ (A.image fun a => w + a)) ∪ {2 * w} := by
  classical
  ext t
  rw [twoSum, mem_sumSetN_two_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_insert_iff'] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inr (by ring)
    · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
    · exact Or.inl (Or.inr ⟨x, hx, by omega⟩)
    · exact Or.inl (Or.inl (mem_sumSetN_two_iff.mpr ⟨x, hx, y, hy, rfl⟩))
  · intro ht
    rcases ht with (ht | ⟨a, ha, rfl⟩) | rfl
    · rw [mem_sumSetN_two_iff] at ht
      rcases ht with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, rfl⟩
    · exact ⟨w, w_mem_insert A w, a, mem_insert_of_mem ha, rfl⟩
    · exact ⟨w, w_mem_insert A w, w, w_mem_insert A w, by ring⟩

/-- The three parts of `twoSum` are pairwise separated when `3a < w` on `A`. -/
lemma twoSum_card {A : Finset ℕ} {w : ℕ}
    (hA : ∀ a ∈ A, 3 * a < w) :
    (twoSum A w).card = (sumSetN A 2).card + A.card + 1 := by
  classical
  rw [twoSum_eq]
  have hleft : Disjoint (sumSetN A 2) (A.image fun a => w + a) := by
    rw [Finset.disjoint_left]
    intro t h2 hw'
    rw [mem_sumSetN_two_iff] at h2
    rcases h2 with ⟨a, ha, b, hb, rfl⟩
    rw [Finset.mem_image] at hw'
    rcases hw' with ⟨c, hc, heq⟩
    have ha' := hA a ha
    have hb' := hA b hb
    have hc' := hA c hc
    omega
  have hpair : Disjoint (sumSetN A 2 ∪ (A.image fun a => w + a)) {2 * w} := by
    rw [Finset.disjoint_left]
    intro t ht hs
    rw [Finset.mem_singleton] at hs
    subst t
    rw [Finset.mem_union] at ht
    rcases ht with ht | ht
    · rw [mem_sumSetN_two_iff] at ht
      rcases ht with ⟨a, ha, b, hb, heq⟩
      have ha' := hA a ha
      have hb' := hA b hb
      omega
    · rw [Finset.mem_image] at ht
      rcases ht with ⟨a, ha, heq⟩
      have ha' := hA a ha
      omega
  rw [Finset.card_union_of_disjoint hpair, Finset.card_union_of_disjoint hleft,
    Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),
    Finset.card_singleton]

/-- Zero is a two-sum whenever `0 ∈ A`. -/
lemma zero_mem_twoSum {A : Finset ℕ} {w : ℕ} (h0 : 0 ∈ A) :
    0 ∈ twoSum A w := by
  rw [twoSum, mem_sumSetN_two_iff]
  exact ⟨0, mem_insert_of_mem h0, 0, mem_insert_of_mem h0, rfl⟩

/-- The sum `2w` belongs to `twoSum`. -/
lemma two_w_mem_twoSum (A : Finset ℕ) (w : ℕ) :
    2 * w ∈ twoSum A w := by
  rw [twoSum, mem_sumSetN_two_iff]
  exact ⟨w, w_mem_insert A w, w, w_mem_insert A w, by ring⟩

/-- Cardinality of the surviving level-three residues. -/
lemma sigma_card {A : Finset ℕ} {w : ℕ} (h0 : 0 ∈ A) (hw : 0 < w)
    (hA : ∀ a ∈ A, 3 * a < w) :
    (sigma A w).card = (sumSetN A 2).card + A.card - 1 := by
  classical
  unfold sigma
  rw [Finset.card_sdiff]
  have hinter : ({0, 2 * w} : Finset ℕ) ∩ twoSum A w = {0, 2 * w} := by
    apply Finset.inter_eq_left.mpr
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_twoSum h0
    · exact two_w_mem_twoSum A w
  rw [hinter]
  have hne : 0 ≠ 2 * w := by omega
  rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton,
    twoSum_card hA]
  omega

/-- A nonzero three-sum is represented with a nonzero two-sum tail. -/
lemma three_sum_mem_topSum {A : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hne : a + b + c ≠ 0) :
    a + b + c ∈ (sumSetN A 3).erase 0 := by
  exact Finset.mem_erase.mpr ⟨hne,
    mem_sumSetN_three_iff.mpr ⟨a, ha, b, hb, c, hc, rfl⟩⟩

/-- Every `w`-translate of a two-sum lies in the second top-sum block. -/
lemma translated_two_mem_topSum {A : Finset ℕ} {w s : ℕ}
    (hs : s ∈ sumSetN A 2) : w + s ∈ (sumSetN A 2).image (fun a => w + a) := by
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

/-- The corrected filtered top-sum decomposition. -/
lemma filter_sumPair_sigma_eq_topSum {A : Finset ℕ} {w : ℕ}
    (h0 : 0 ∈ A) (hA : ∀ a ∈ A, 3 * a < w) :
    (sumPairSet (insert w A) (sigma A w)).filter (fun t => t < 2 * w) =
      topSum A w := by
  classical
  have hw : 0 < w := by
    have := hA 0 h0
    omega
  ext t
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨ht, hlt⟩
    rw [mem_sumPairSet_iff] at ht
    rcases ht with ⟨x, hx, s, hs, rfl⟩
    unfold sigma at hs
    rw [Finset.mem_sdiff] at hs
    have hs0 : s ≠ 0 := (mem_not_pair_iff.mp hs.2).1
    have hs2w : s ≠ 2 * w := (mem_not_pair_iff.mp hs.2).2
    unfold twoSum at hs
    rw [mem_sumSetN_two_iff] at hs
    rcases hs with ⟨⟨y, hy, z, hz, rfl⟩, -⟩
    rw [mem_insert_iff'] at hx hy hz
    by_cases hyw : y = w
    · subst y
      by_cases hzw : z = w
      · subst z
        exact False.elim (hs2w (by ring))
      · have hzA : z ∈ A := hz.resolve_left hzw
        by_cases hxw : x = w
        · subst x
          exfalso
          omega
        · have hxA : x ∈ A := hx.resolve_left hxw
          apply Finset.mem_union_right
          rw [show x + (w + z) = w + (x + z) by ring]
          apply translated_two_mem_topSum
          rw [mem_sumSetN_two_iff]
          exact ⟨x, hxA, z, hzA, rfl⟩
    · have hyA : y ∈ A := hy.resolve_left hyw
      by_cases hzw : z = w
      · subst z
        by_cases hxw : x = w
        · subst x
          exfalso
          omega
        · have hxA : x ∈ A := hx.resolve_left hxw
          apply Finset.mem_union_right
          rw [show x + (y + w) = w + (x + y) by ring]
          apply translated_two_mem_topSum
          rw [mem_sumSetN_two_iff]
          exact ⟨x, hxA, y, hyA, rfl⟩
      · have hzA : z ∈ A := hz.resolve_left hzw
        by_cases hxw : x = w
        · subst x
          apply Finset.mem_union_right
          apply translated_two_mem_topSum
          rw [mem_sumSetN_two_iff]
          exact ⟨y, hyA, z, hzA, rfl⟩
        · have hxA : x ∈ A := hx.resolve_left hxw
          apply Finset.mem_union_left
          rw [← Nat.add_assoc]
          apply three_sum_mem_topSum hxA hyA hzA
          omega
  · intro ht
    unfold topSum at ht
    rw [Finset.mem_union] at ht
    have hA_X : ∀ a ∈ A, a ∈ insert w A := fun _ ha => mem_insert_of_mem ha
    have hsmall : ∀ a ∈ A, a < w := by
      intro a ha
      have := hA a ha
      omega
    have htwo_ne : ∀ s ∈ sumSetN A 2, s ≠ 2 * w := by
      intro s hs
      rw [mem_sumSetN_two_iff] at hs
      rcases hs with ⟨a, ha, b, hb, rfl⟩
      have ha' := hA a ha
      have hb' := hA b hb
      omega
    rcases ht with ht | ht
    · rw [Finset.mem_erase, mem_sumSetN_three_iff] at ht
      rcases ht with ⟨ht0, a, ha, b, hb, c, hc, rfl⟩
      have hlt : a + b + c < 2 * w := by
        have ha' := hA a ha
        have hb' := hA b hb
        have hc' := hA c hc
        omega
      by_cases hbc : b + c = 0
      · have hb0 : b = 0 := by omega
        have hc0 : c = 0 := by omega
        subst b
        subst c
        simp only [Nat.add_zero] at ht0 ⊢
        refine ⟨?_, hlt⟩
        rw [mem_sumPairSet_iff]
        refine ⟨0, hA_X 0 h0, a + 0, ?_, by simp⟩
        apply Finset.mem_sdiff.mpr
        constructor
        · exact twoSum_subset_of_mem
            (mem_sumSetN_two_iff.mpr ⟨a, ha, 0, h0, rfl⟩)
        · apply mem_not_pair_iff.mpr
          exact ⟨ht0, by have := hsmall a ha; omega⟩
      · refine ⟨?_, hlt⟩
        rw [mem_sumPairSet_iff]
        refine ⟨a, hA_X a ha, b + c, ?_, by ring⟩
        apply Finset.mem_sdiff.mpr
        constructor
        · exact twoSum_subset_of_mem
            (mem_sumSetN_two_iff.mpr ⟨b, hb, c, hc, rfl⟩)
        · apply mem_not_pair_iff.mpr
          exact ⟨hbc, htwo_ne (b + c) (mem_sumSetN_two_iff.mpr ⟨b, hb, c, hc, rfl⟩)⟩
    · rw [Finset.mem_image] at ht
      rcases ht with ⟨s, hs, rfl⟩
      rw [mem_sumSetN_two_iff] at hs
      rcases hs with ⟨a, ha, b, hb, rfl⟩
      have ha' := hA a ha
      have hb' := hA b hb
      have hlt : w + (a + b) < 2 * w := by omega
      by_cases hab : a + b = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst a
        subst b
        simp only [Nat.add_zero]
        refine ⟨?_, by omega⟩
        rw [mem_sumPairSet_iff]
        refine ⟨0, hA_X 0 h0, w + 0, ?_, by simp⟩
        apply Finset.mem_sdiff.mpr
        constructor
        · unfold twoSum
          rw [mem_sumSetN_two_iff]
          exact ⟨w, w_mem_insert A w, 0, hA_X 0 h0, rfl⟩
        · apply mem_not_pair_iff.mpr
          omega
      · refine ⟨?_, hlt⟩
        rw [mem_sumPairSet_iff]
        refine ⟨w, w_mem_insert A w, a + b, ?_, rfl⟩
        apply Finset.mem_sdiff.mpr
        constructor
        · exact twoSum_subset_of_mem
            (mem_sumSetN_two_iff.mpr ⟨a, ha, b, hb, rfl⟩)
        · apply mem_not_pair_iff.mpr
          exact ⟨hab, by omega⟩

/-- The top residues are the corrected top sum with `X` removed. -/
lemma topResidues_eq {A : Finset ℕ} {w : ℕ}
    (h0 : 0 ∈ A) (hA : ∀ a ∈ A, 3 * a < w) :
    topResidues A w = topSum A w \ insert w A := by
  unfold topResidues
  rw [filter_sumPair_sigma_eq_topSum h0 hA]

/-- Zero belongs to every three-sum set when `0 ∈ A`. -/
lemma zero_mem_sumSetN_three {A : Finset ℕ} (h0 : 0 ∈ A) :
    0 ∈ sumSetN A 3 := by
  rw [mem_sumSetN_three_iff]
  exact ⟨0, h0, 0, h0, 0, h0, rfl⟩

/-- Every element of `A` is a three-sum, by padding with zero. -/
lemma mem_sumSetN_three_of_mem {A : Finset ℕ} {a : ℕ}
    (h0 : 0 ∈ A) (ha : a ∈ A) : a ∈ sumSetN A 3 := by
  rw [mem_sumSetN_three_iff]
  exact ⟨a, ha, 0, h0, 0, h0, by simp⟩

/-- Every three-sum is small under the scale-separation hypothesis. -/
lemma sumSetN_three_lt {A : Finset ℕ} {w t : ℕ}
    (hA : ∀ a ∈ A, 3 * a < w) (ht : t ∈ sumSetN A 3) : t < w := by
  rw [mem_sumSetN_three_iff] at ht
  rcases ht with ⟨a, ha, b, hb, c, hc, rfl⟩
  have ha' := hA a ha
  have hb' := hA b hb
  have hc' := hA c hc
  omega

/-- The intersection of `X` with the corrected top sum has exactly `A` minus
zero together with `w`. -/
lemma insert_inter_topSum {A : Finset ℕ} {w : ℕ}
    (h0 : 0 ∈ A) (hwA : w ∉ A) (hA : ∀ a ∈ A, 3 * a < w) :
    insert w A ∩ topSum A w = A.erase 0 ∪ {w} := by
  classical
  have hw : 0 < w := by have := hA 0 h0; omega
  ext t
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase,
    Finset.mem_singleton, mem_insert_iff']
  constructor
  · rintro ⟨htX, htU⟩
    have ht0 : t ≠ 0 := by
      intro ht0
      subst t
      unfold topSum at htU
      rw [Finset.mem_union] at htU
      rcases htU with htU | htU
      · exact (Finset.mem_erase.mp htU).1 rfl
      · rw [Finset.mem_image] at htU
        rcases htU with ⟨s, hs, heq⟩
        omega
    rcases htX with rfl | htA
    · exact Or.inr rfl
    · exact Or.inl ⟨ht0, htA⟩
  · intro ht
    rcases ht with ⟨ht0, htA⟩ | rfl
    · refine ⟨Or.inr htA, ?_⟩
      apply Finset.mem_union_left
      exact Finset.mem_erase.mpr ⟨ht0, mem_sumSetN_three_of_mem h0 htA⟩
    · refine ⟨Or.inl rfl, ?_⟩
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨0, mem_sumSetN_two_iff.mpr ⟨0, h0, 0, h0, rfl⟩, by simp⟩

/-- Cardinality of the top residues in terms of the two- and three-sum sets. -/
lemma topResidues_card {A : Finset ℕ} {w : ℕ}
    (h0 : 0 ∈ A) (hwA : w ∉ A) (hA : ∀ a ∈ A, 3 * a < w) :
    (topResidues A w).card =
      (sumSetN A 3).card + (sumSetN A 2).card - A.card - 1 := by
  classical
  have hw : 0 < w := by have := hA 0 h0; omega
  rw [topResidues_eq h0 hA, Finset.card_sdiff, insert_inter_topSum h0 hwA hA]
  have hdisj : Disjoint ((sumSetN A 3).erase 0)
      ((sumSetN A 2).image (fun a => w + a)) := by
    rw [Finset.disjoint_left]
    intro t h3 h2
    have h3' := sumSetN_three_lt hA (Finset.mem_erase.mp h3).2
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨s, hs, rfl⟩
    omega
  have hcardU : (topSum A w).card =
      (sumSetN A 3).card - 1 + (sumSetN A 2).card := by
    unfold topSum
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),
      Finset.card_erase_of_mem (zero_mem_sumSetN_three h0)]
  rw [hcardU]
  have hdisjV : Disjoint (A.erase 0) ({w} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro a ha hAw
    rw [Finset.mem_singleton] at hAw
    subst a
    exact hwA (Finset.mem_erase.mp ha).2
  rw [Finset.card_union_of_disjoint hdisjV, Finset.card_singleton,
    Finset.card_erase_of_mem h0]
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
  have h3pos : 0 < (sumSetN A 3).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_sumSetN_three h0⟩
  omega

end RegionB
end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10
namespace RegionB

open Paper9

/-- Exact parameters of the Region-B family in Paper 10. -/
structure Input where
  /-- The base `B₃` multiset set. -/
  A : Finset ℕ
  /-- A common upper bound for the elements of `A`. -/
  D : ℕ
  /-- The cardinality of `A`. -/
  k : ℕ
  /-- The distant scale parameter. -/
  w : ℕ
  /-- The paper assumes `k ≥ 6`. -/
  hk : 6 ≤ k
  /-- The set has the displayed cardinality. -/
  card_A : A.card = k
  /-- Zero belongs to the base set. -/
  zero_mem : 0 ∈ A
  /-- Every element is bounded by `D`. -/
  max_le : ∀ a ∈ A, a ≤ D
  /-- All unordered triple sums are distinct. -/
  B3 : IsB3 A
  /-- The scale separation `w > 3D`. -/
  hw : 3 * D < w

namespace Input

/-- The paper's `K = k+1`. -/
def K (I : Input) : ℕ := I.k + 1

/-- The enlarged residue set `X = A ∪ {w}`. -/
def X (I : Input) : Finset ℕ := insert I.w I.A

/-- The non-`m` generators, written as `6w+x`, `x ∈ X`. -/
def G (I : Input) : Finset ℕ := I.X.image (fun x => 6 * I.w + x)

/-- The level-three Apéry elements in actual semigroup coordinates. -/
noncomputable def X3 (I : Input) : Finset ℕ :=
  (sigma I.A I.w).image (fun s => 12 * I.w + s)

/-- The decomposable top Apéry elements in actual semigroup coordinates. -/
noncomputable def top (I : Input) : Finset ℕ :=
  (topResidues I.A I.w).image (fun t => 18 * I.w + t)

/-- The upper bound on `D` forced by six distinct nonnegative elements. -/
lemma five_le_D (I : Input) : 5 ≤ I.D := by
  have hsub : I.A ⊆ Finset.range (I.D + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (by have := I.max_le a ha; omega)
  have hc := Finset.card_le_card hsub
  rw [I.card_A, Finset.card_range] at hc
  have hk := I.hk
  omega

/-- The scale is positive (and in fact at least sixteen). -/
lemma w_pos (I : Input) : 0 < I.w := by
  have hD := I.five_le_D
  have hw := I.hw
  omega

/-- The scale is at least sixteen. -/
lemma sixteen_le_w (I : Input) : 16 ≤ I.w := by
  have hD := I.five_le_D
  have hw := I.hw
  omega

/-- The multiplicity denominator required by `blockNS`. -/
lemma hm2 (I : Input) : 2 ≤ 4 * I.w := by
  have := I.w_pos
  omega

/-- The distant point is not in `A`. -/
lemma w_notMem_A (I : Input) : I.w ∉ I.A := by
  intro hwA
  have hle := I.max_le I.w hwA
  have hw := I.hw
  omega

/-- Every base element satisfies the stronger scale estimate `3a < w`. -/
lemma three_mul_lt_w (I : Input) : ∀ a ∈ I.A, 3 * a < I.w := by
  intro a ha
  have hle := I.max_le a ha
  have hw := I.hw
  omega

/-- The enlarged set has cardinality `K`. -/
lemma X_card (I : Input) : I.X.card = I.K := by
  unfold X K
  rw [Finset.card_insert_of_notMem I.w_notMem_A, I.card_A]

/-- Zero belongs to `X`. -/
lemma zero_mem_X (I : Input) : 0 ∈ I.X := by
  exact mem_insert_of_mem I.zero_mem

/-- The point `w` belongs to `X`. -/
lemma w_mem_X (I : Input) : I.w ∈ I.X := by
  exact w_mem_insert I.A I.w

/-- Every element of `X` is at most `w`. -/
lemma le_w_of_mem_X (I : Input) : ∀ x ∈ I.X, x ≤ I.w := by
  intro x hx
  unfold X at hx
  rw [mem_insert_iff'] at hx
  rcases hx with rfl | hx
  · exact le_rfl
  · have hle := I.max_le x hx
    have hw := I.hw
    omega

/-- The non-`m` generators are bounded below by `4w`. -/
lemma G_lower (I : Input) : ∀ g ∈ I.G, 4 * I.w ≤ g := by
  intro g hg
  unfold G at hg
  rw [Finset.mem_image] at hg
  rcases hg with ⟨x, hx, rfl⟩
  omega

/-- Membership in the generator block in residue coordinates. -/
lemma mem_G_iff (I : Input) {g : ℕ} :
    g ∈ I.G ↔ ∃ x ∈ I.X, g = 6 * I.w + x := by
  unfold G
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Every non-`m` generator lies between `6w` and `7w`. -/
lemma G_bounds (I : Input) {g : ℕ} (hg : g ∈ I.G) :
    6 * I.w ≤ g ∧ g ≤ 7 * I.w := by
  rw [mem_G_iff] at hg
  rcases hg with ⟨x, hx, rfl⟩
  have hxw := I.le_w_of_mem_X x hx
  omega

/-- The generator block has cardinality `K`. -/
lemma G_card (I : Input) : I.G.card = I.K := by
  unfold G
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h), I.X_card]

/-- The generated numerical semigroup with tail `[16w,∞)`. -/
noncomputable def semigroup (I : Input) : NumericalSemigroup.NS :=
  Paper9.blockNS (4 * I.w) I.G ∅ I.hm2 I.G_lower (by simp)

/-- Membership is the generic block-carrier membership. -/
lemma mem_semigroup_iff (I : Input) {n : ℕ} :
    n ∈ I.semigroup ↔ n ∈ Paper9.blockCarrier (4 * I.w) I.G ∅ := Iff.rfl

/-- Every integer from `16w` onward belongs to the semigroup. -/
lemma mem_of_ge (I : Input) {n : ℕ} (hn : 16 * I.w ≤ n) : n ∈ I.semigroup := by
  apply Or.inr
  omega

/-- A representation by `m`-multiples and generator multisets gives membership. -/
lemma mem_of_rep (I : Input) {k : ℕ} {u : Multiset ℕ}
    (hu : ∀ x ∈ u, x ∈ I.G) : k * (4 * I.w) + u.sum ∈ I.semigroup := by
  exact Or.inl ⟨k, u, 0, hu, by simp, by simp⟩

/-- The multiplicity `4w` belongs to the semigroup. -/
lemma m_mem (I : Input) : 4 * I.w ∈ I.semigroup := by
  have h := I.mem_of_rep (k := 1) (u := 0) (by simp)
  simpa using h

/-- Every generator belongs to the semigroup. -/
lemma G_mem (I : Input) {g : ℕ} (hg : g ∈ I.G) : g ∈ I.semigroup := by
  have h := I.mem_of_rep (k := 0) (u := {g}) (by simpa using hg)
  simpa using h

/-- Every sum of two generators belongs to the semigroup. -/
lemma two_G_mem (I : Input) {n : ℕ} (hn : n ∈ sumSetN I.G 2) : n ∈ I.semigroup := by
  rw [mem_sumSetN_two_iff] at hn
  rcases hn with ⟨a, ha, b, hb, rfl⟩
  have h := I.mem_of_rep (k := 0) (u := {a, b}) (by
    intro x hx
    have hx' : x = a ∨ x = b := by simpa using hx
    rcases hx' with rfl | rfl
    · exact ha
    · exact hb)
  simpa [Multiset.sum_cons] using h

/-- A multiset drawn from the empty block is empty. -/
lemma multiset_eq_empty_of_mem_empty {v : Multiset ℕ}
    (hv : ∀ x ∈ v, x ∈ (∅ : Finset ℕ)) : v = 0 := by
  induction v using Multiset.induction_on with
  | empty => rfl
  | cons a v ih =>
      exact False.elim (by simpa using hv a (Multiset.mem_cons_self a v))

/-- Below `16w`, every element is a multiple of `4w`, a translate of one
generator by at most `8w`, or a sum of two generators. -/
lemma mem_lt_classify (I : Input) {n : ℕ} (hnS : n ∈ I.semigroup)
    (hn : n < 16 * I.w) :
    n = 0 ∨ n = 4 * I.w ∨ n = 8 * I.w ∨ n = 12 * I.w ∨
      n ∈ I.G ∨ (∃ g ∈ I.G, n = 4 * I.w + g) ∨
      (∃ g ∈ I.G, n = 8 * I.w + g) ∨ n ∈ sumSetN I.G 2 := by
  rcases hnS with ⟨k, u, v, hu, hv, heq⟩ | htail
  · have hv0 := multiset_eq_empty_of_mem_empty hv
    subst v
    simp only [Multiset.sum_zero, Nat.add_zero] at heq
    have hulow : u.card * (6 * I.w) ≤ u.sum :=
      Paper9.sum_ge_card_mul (fun x hx => by
        have := (I.G_bounds (hu x hx)).1
        exact this)
    have hucard : u.card ≤ 2 := by
      by_contra h
      have h3 : 3 ≤ u.card := by omega
      have hmul : 3 * (6 * I.w) ≤ u.card * (6 * I.w) :=
        Nat.mul_le_mul_right (6 * I.w) h3
      omega
    have hcases : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 := by omega
    rcases hcases with hcard | hcard | hcard
    · have hu0 : u = 0 := Multiset.card_eq_zero.mp hcard
      subst u
      simp only [Multiset.sum_zero, Nat.add_zero] at heq
      have hk : k ≤ 3 := by
        by_contra h
        have h4 : 4 ≤ k := by omega
        have hmul : 4 * (4 * I.w) ≤ k * (4 * I.w) :=
          Nat.mul_le_mul_right (4 * I.w) h4
        omega
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      subst n
      rcases hk' with rfl | rfl | rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · rcases Multiset.card_eq_one.mp hcard with ⟨g, rfl⟩
      have hg : g ∈ I.G := hu g (by simp)
      simp only [Multiset.sum_singleton] at heq hulow
      have hk : k ≤ 2 := by
        by_contra h
        have h3 : 3 ≤ k := by omega
        have hmul : 3 * (4 * I.w) ≤ k * (4 * I.w) :=
          Nat.mul_le_mul_right (4 * I.w) h3
        have hg6 := (I.G_bounds hg).1
        omega
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      subst n
      rcases hk' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hg)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨g, hg, by ring⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨g, hg, by ring⟩))))))
    · rcases Multiset.card_eq_two.mp hcard with ⟨a, b, rfl⟩
      have ha : a ∈ I.G := hu a (by simp)
      have hb : b ∈ I.G := hu b (by simp)
      have hk : k = 0 := by
        by_contra h
        have h1 : 1 ≤ k := by omega
        have hmul : 1 * (4 * I.w) ≤ k * (4 * I.w) :=
          Nat.mul_le_mul_right (4 * I.w) h1
        simp at hulow heq
        omega
      subst k
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      rw [mem_sumSetN_two_iff]
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [Nat.zero_mul, Nat.zero_add, Multiset.sum_cons,
        Multiset.sum_singleton] at heq
      exact heq.symm
  · have ht : 16 * I.w ≤ n := by omega
    exact False.elim ((Nat.not_le_of_lt hn) ht)

/-- Two generator sums have the residue form `12w + 2X`. -/
lemma sumSetN_G_two_eq (I : Input) :
    sumSetN I.G 2 = (twoSum I.A I.w).image (fun s => 12 * I.w + s) := by
  classical
  ext n
  rw [mem_sumSetN_two_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_G_iff] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨x + y, ?_, by ring⟩
    unfold twoSum
    rw [mem_sumSetN_two_iff]
    exact ⟨x, hx, y, hy, rfl⟩
  · intro hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨s, hs, rfl⟩
    unfold twoSum at hs
    rw [mem_sumSetN_two_iff] at hs
    rcases hs with ⟨x, hx, y, hy, rfl⟩
    refine ⟨6 * I.w + x, ?_, 6 * I.w + y, ?_, by ring⟩
    · rw [mem_G_iff]
      exact ⟨x, hx, rfl⟩
    · rw [mem_G_iff]
      exact ⟨y, hy, rfl⟩

/-- The multiplicity is `m = 4w`. -/
lemma mult_eq (I : Input) : I.semigroup.mult = 4 * I.w := by
  exact Paper9.blockNS_mult (4 * I.w) I.G ∅ I.hm2 I.G_lower (by simp)

end Input
end RegionB
end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10
namespace RegionB
namespace Input

open Paper9

/-- Every two-generator sum lies between `12w` and `14w`. -/
lemma two_G_bounds (I : Input) {n : ℕ} (hn : n ∈ sumSetN I.G 2) :
    12 * I.w ≤ n ∧ n ≤ 14 * I.w := by
  rw [mem_sumSetN_two_iff] at hn
  rcases hn with ⟨a, ha, b, hb, rfl⟩
  have ha' := I.G_bounds ha
  have hb' := I.G_bounds hb
  omega

/-- Twice the multiplicity belongs to the semigroup. -/
lemma two_m_mem (I : Input) : 8 * I.w ∈ I.semigroup := by
  have heq : 8 * I.w = 4 * I.w + 4 * I.w := by ring
  rw [heq]
  exact I.semigroup.add_mem I.m_mem I.m_mem

/-- Three times the multiplicity belongs to the semigroup. -/
lemma three_m_mem (I : Input) : 12 * I.w ∈ I.semigroup := by
  have heq : 12 * I.w = 8 * I.w + 4 * I.w := by ring
  rw [heq]
  exact I.semigroup.add_mem I.two_m_mem I.m_mem

/-- Every `m`-translate of a generator belongs to the semigroup. -/
lemma m_add_G_mem (I : Input) {g : ℕ} (hg : g ∈ I.G) :
    4 * I.w + g ∈ I.semigroup := by
  exact I.semigroup.add_mem I.m_mem (I.G_mem hg)

/-- Every `2m`-translate of a generator belongs to the semigroup. -/
lemma two_m_add_G_mem (I : Input) {g : ℕ} (hg : g ∈ I.G) :
    8 * I.w + g ∈ I.semigroup := by
  exact I.semigroup.add_mem I.two_m_mem (I.G_mem hg)

/-- Every residue in `2X` is at most `2w`. -/
lemma twoSum_le (I : Input) {s : ℕ} (hs : s ∈ twoSum I.A I.w) : s ≤ 2 * I.w := by
  unfold twoSum at hs
  rw [mem_sumSetN_two_iff] at hs
  rcases hs with ⟨x, hx, y, hy, rfl⟩
  have hx' := I.le_w_of_mem_X x hx
  have hy' := I.le_w_of_mem_X y hy
  omega

/-- The only Apéry obstructions among shifted two-sums are `s=0,2w`. -/
lemma mem_eight_add_twoSum_iff (I : Input) {s : ℕ} (hs : s ∈ twoSum I.A I.w) :
    8 * I.w + s ∈ I.semigroup ↔ s = 0 ∨ s = 2 * I.w := by
  have hsle := I.twoSum_le hs
  have hw := I.w_pos
  constructor
  · intro hn
    have hlt : 8 * I.w + s < 16 * I.w := by omega
    rcases I.mem_lt_classify hn hlt with h | h | h | h | h | h | h | h
    · omega
    · omega
    · exact Or.inl (by omega)
    · omega
    · have hb := I.G_bounds h
      omega
    · rcases h with ⟨g, hg, heq⟩
      have hb := I.G_bounds hg
      omega
    · rcases h with ⟨g, hg, heq⟩
      rw [mem_G_iff] at hg
      rcases hg with ⟨x, hx, rfl⟩
      have hxle := I.le_w_of_mem_X x hx
      right
      omega
    · have hb := I.two_G_bounds h
      omega
  · intro h
    rcases h with rfl | rfl
    · simpa using I.two_m_mem
    · have hg : 6 * I.w ∈ I.G := by
        rw [mem_G_iff]
        exact ⟨0, I.zero_mem_X, rfl⟩
      have heq : 8 * I.w + 2 * I.w = 4 * I.w + 6 * I.w := by ring
      rw [heq]
      exact I.m_add_G_mem hg

/-- The predecessor of `16w` is a gap. -/
lemma sixteen_w_sub_one_not_mem (I : Input) : 16 * I.w - 1 ∉ I.semigroup := by
  intro hn
  have hw := I.w_pos
  have hw16 := I.sixteen_le_w
  have hlt : 16 * I.w - 1 < 16 * I.w := by omega
  rcases I.mem_lt_classify hn hlt with h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · have hb := I.G_bounds h
    omega
  · rcases h with ⟨g, hg, heq⟩
    have hb := I.G_bounds hg
    omega
  · rcases h with ⟨g, hg, heq⟩
    have heq' : 16 * I.w - 1 = 8 * I.w + g := heq
    have hb1 := (I.G_bounds hg).1
    have hb2 := (I.G_bounds hg).2
    exfalso
    have heq_add : 16 * I.w = 8 * I.w + g + 1 :=
      (Nat.sub_eq_iff_eq_add (show 1 ≤ 16 * I.w by omega)).mp heq'
    linarith
  · have hb := I.two_G_bounds h
    omega

/-- The Frobenius number is `16w-1`. -/
lemma frob_eq (I : Input) : I.semigroup.frob = 16 * I.w - 1 := by
  have hw := I.w_pos
  apply le_antisymm
  · classical
    unfold NumericalSemigroup.NS.frob
    apply Finset.max'_le
    intro n hn
    have hngap : n ∉ I.semigroup := (I.semigroup.mem_gapsFinset).1 hn
    have hnot : ¬16 * I.w ≤ n := fun hc => hngap (I.mem_of_ge hc)
    omega
  · exact I.semigroup.le_frob I.sixteen_w_sub_one_not_mem

/-- The conductor is `4m = 16w`. -/
lemma conductor_eq (I : Input) : I.semigroup.conductor = 16 * I.w := by
  have hw := I.w_pos
  unfold NumericalSemigroup.NS.conductor
  rw [I.frob_eq]
  omega

/-- The depth is four. -/
lemma q_eq (I : Input) : I.semigroup.q = 4 := by
  have hw := I.w_pos
  unfold NumericalSemigroup.NS.q
  rw [I.conductor_eq, I.mult_eq]
  have h : 16 * I.w + 4 * I.w - 1 = 4 * (4 * I.w) + (4 * I.w - 1) := by omega
  rw [h]
  apply Nat.div_eq_of_lt_le (k := 4) (n := 4 * I.w)
  · omega
  · omega

/-- The conductor offset `rho` is zero. -/
lemma rho_eq (I : Input) : I.semigroup.rho = 0 := by
  unfold NumericalSemigroup.NS.rho
  rw [I.q_eq, I.mult_eq, I.conductor_eq]
  omega

/-- Level intervals in the Region-B coordinates. -/
lemma inLevel_iff (I : Input) (j n : ℕ) :
    I.semigroup.inLevel j n ↔
      j * (4 * I.w) ≤ n ∧ n < (j + 1) * (4 * I.w) := by
  unfold NumericalSemigroup.NS.inLevel
  rw [I.mult_eq, I.rho_eq]
  simp

/-- Apéry subtraction is outside the semigroup for elements at least `m`. -/
lemma sub_not_mem_of_apery (I : Input) {x : ℕ} (hx : x ∈ I.semigroup.apery)
    (hm : 4 * I.w ≤ x) : x - 4 * I.w ∉ I.semigroup := by
  have hx' := (I.semigroup.mem_apery).1 hx
  unfold NumericalSemigroup.NS.IsApery at hx'
  rw [I.mult_eq] at hx'
  rcases hx'.2 with hlt | hnot
  · exact False.elim ((Nat.not_lt_of_ge hm) hlt)
  · exact hnot

/-- The multiplicity is primitive. -/
lemma m_isPrimitive (I : Input) : I.semigroup.IsPrimitive (4 * I.w) := by
  have hw := I.w_pos
  refine ⟨I.m_mem, by omega, ?_⟩
  intro y z hy hz hy0 hz0 heq
  have hym : 4 * I.w ≤ y := by
    rw [← I.mult_eq]
    exact I.semigroup.mult_le hy hy0
  have hzm : 4 * I.w ≤ z := by
    rw [← I.mult_eq]
    exact I.semigroup.mult_le hz hz0
  omega

/-- Every non-`m` generator is primitive. -/
lemma G_isPrimitive (I : Input) {g : ℕ} (hg : g ∈ I.G) :
    I.semigroup.IsPrimitive g := by
  have hw := I.w_pos
  have hb := I.G_bounds hg
  refine ⟨I.G_mem hg, by omega, ?_⟩
  intro y z hy hz hy0 hz0 heq
  have hym : 4 * I.w ≤ y := by
    rw [← I.mult_eq]
    exact I.semigroup.mult_le hy hy0
  have hzm : 4 * I.w ≤ z := by
    rw [← I.mult_eq]
    exact I.semigroup.mult_le hz hz0
  omega

/-- The left primitive set is exactly `{m} ∪ G`. -/
lemma Pleft_eq (I : Input) : I.semigroup.Pleft = insert (4 * I.w) I.G := by
  classical
  ext x
  rw [I.semigroup.mem_Pleft]
  simp only [Finset.mem_insert]
  constructor
  · rintro ⟨hp, hlt⟩
    have hp' := (I.semigroup.mem_primitives).1 hp
    have hxS := hp'.1
    rw [I.conductor_eq] at hlt
    rcases I.mem_lt_classify hxS hlt with h | h | h | h | h | h | h | h
    · subst x
      exact False.elim (by have := hp'.2.1; omega)
    · exact Or.inl h
    · exfalso
      apply hp'.2.2 (4 * I.w) (4 * I.w) I.m_mem I.m_mem
      · have := I.w_pos; omega
      · have := I.w_pos; omega
      · omega
    · exfalso
      apply hp'.2.2 (8 * I.w) (4 * I.w) I.two_m_mem I.m_mem
      · have := I.w_pos; omega
      · have := I.w_pos; omega
      · omega
    · exact Or.inr h
    · exfalso
      rcases h with ⟨g, hg, rfl⟩
      exact hp'.2.2 (4 * I.w) g I.m_mem (I.G_mem hg)
        (by have := I.w_pos; omega) (by have := (I.G_bounds hg).1; omega) rfl
    · exfalso
      rcases h with ⟨g, hg, rfl⟩
      apply hp'.2.2 (4 * I.w) (4 * I.w + g) I.m_mem (I.m_add_G_mem hg)
      · have := I.w_pos; omega
      · have := (I.G_bounds hg).1; have := I.w_pos; omega
      · ring
    · exfalso
      rw [mem_sumSetN_two_iff] at h
      rcases h with ⟨a, ha, b, hb, rfl⟩
      exact hp'.2.2 a b (I.G_mem ha) (I.G_mem hb)
        (by have := (I.G_bounds ha).1; have := I.w_pos; omega)
        (by have := (I.G_bounds hb).1; have := I.w_pos; omega) rfl
  · intro hx
    rcases hx with rfl | hx
    · exact ⟨(I.semigroup.mem_primitives).2 I.m_isPrimitive, by
        rw [I.conductor_eq]; have := I.w_pos; omega⟩
    · exact ⟨(I.semigroup.mem_primitives).2 (I.G_isPrimitive hx), by
        rw [I.conductor_eq]
        have := (I.G_bounds hx).2
        have := I.w_pos
        omega⟩

/-- The number of left primitives is `K+1`. -/
lemma Pleft_card (I : Input) : I.semigroup.Pleft.card = I.K + 1 := by
  rw [I.Pleft_eq, Finset.card_insert_of_notMem, I.G_card]
  intro hm
  have hb := (I.G_bounds hm).1
  have := I.w_pos
  omega

/-- The first Apéry level is exactly `G`. -/
lemma Xlevel_one_eq (I : Input) : I.semigroup.Xlevel 1 = I.G := by
  classical
  ext x
  rw [I.semigroup.mem_Xlevel]
  constructor
  · rintro ⟨hxap, hlev⟩
    have hb := (I.inLevel_iff 1 x).1 hlev
    have hxS := (I.semigroup.mem_apery.mp hxap).1
    have hw := I.w_pos
    have hlt : x < 16 * I.w := by omega
    rcases I.mem_lt_classify hxS hlt with h | h | h | h | h | h | h | h
    · omega
    · exfalso
      have hnot := I.sub_not_mem_of_apery hxap (by omega)
      apply hnot
      rw [h]
      have heq : 4 * I.w - 4 * I.w = 0 := by omega
      rw [heq]
      exact I.semigroup.zero_mem
    · omega
    · omega
    · exact h
    · rcases h with ⟨g, hg, heq⟩
      have hg' := I.G_bounds hg
      omega
    · rcases h with ⟨g, hg, heq⟩
      have hg' := I.G_bounds hg
      omega
    · have h2 := I.two_G_bounds h
      omega
  · intro hx
    have hb := I.G_bounds hx
    have hw := I.w_pos
    refine ⟨?_, (I.inLevel_iff 1 x).2 (by omega)⟩
    apply I.semigroup.mem_apery.mpr
    refine ⟨I.G_mem hx, Or.inr ?_⟩
    rw [I.mult_eq]
    intro hsub
    have hlt : x - 4 * I.w < 4 * I.w := by omega
    have hz := I.semigroup.eq_zero_of_mem_lt_mult hsub (by rwa [I.mult_eq])
    omega

/-- The second Apéry level is empty. -/
lemma Xlevel_two_eq (I : Input) : I.semigroup.Xlevel 2 = ∅ := by
  classical
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hx' := I.semigroup.mem_Xlevel.mp hx
  have hb := (I.inLevel_iff 2 x).1 hx'.2
  have hxS := (I.semigroup.mem_apery.mp hx'.1).1
  have hnot := I.sub_not_mem_of_apery hx'.1 (by omega)
  have hlt : x < 16 * I.w := by omega
  rcases I.mem_lt_classify hxS hlt with h | h | h | h | h | h | h | h
  · omega
  · omega
  · apply hnot
    rw [h]
    have heq : 8 * I.w - 4 * I.w = 4 * I.w := by omega
    rw [heq]
    exact I.m_mem
  · omega
  · have hg := I.G_bounds h
    omega
  · rcases h with ⟨g, hg, rfl⟩
    apply hnot
    have heq : 4 * I.w + g - 4 * I.w = g := by omega
    rw [heq]
    exact I.G_mem hg
  · rcases h with ⟨g, hg, heq⟩
    have hg' := I.G_bounds hg
    omega
  · have h2 := I.two_G_bounds h
    omega

/-- The third Apéry level is `12w + (2X \ {0,2w})`. -/
lemma Xlevel_three_eq (I : Input) : I.semigroup.Xlevel 3 = I.X3 := by
  classical
  ext x
  rw [I.semigroup.mem_Xlevel]
  constructor
  · rintro ⟨hxap, hlev⟩
    have hb := (I.inLevel_iff 3 x).1 hlev
    have hxS := (I.semigroup.mem_apery.mp hxap).1
    have hnot := I.sub_not_mem_of_apery hxap (by omega)
    have hlt : x < 16 * I.w := by omega
    rcases I.mem_lt_classify hxS hlt with h | h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exfalso
      apply hnot
      rw [h]
      have heq : 12 * I.w - 4 * I.w = 8 * I.w := by omega
      rw [heq]
      exact I.two_m_mem
    · have hg := I.G_bounds h
      omega
    · rcases h with ⟨g, hg, heq⟩
      have hg' := I.G_bounds hg
      omega
    · exfalso
      rcases h with ⟨g, hg, rfl⟩
      apply hnot
      have heq : 8 * I.w + g - 4 * I.w = 4 * I.w + g := by omega
      rw [heq]
      exact I.m_add_G_mem hg
    · rw [I.sumSetN_G_two_eq] at h
      rw [Finset.mem_image] at h
      rcases h with ⟨s, hs, rfl⟩
      unfold X3
      apply Finset.mem_image.mpr
      refine ⟨s, ?_, rfl⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨hs, mem_not_pair_iff.mpr ?_⟩
      constructor
      · intro hs0
        subst s
        apply hnot
        have heq : 12 * I.w + 0 - 4 * I.w = 8 * I.w := by omega
        rw [heq]
        exact I.two_m_mem
      · intro hs2
        subst s
        apply hnot
        have hg : 6 * I.w ∈ I.G := by
          rw [mem_G_iff]
          exact ⟨0, I.zero_mem_X, rfl⟩
        have heq : 12 * I.w + 2 * I.w - 4 * I.w = 4 * I.w + 6 * I.w := by omega
        rw [heq]
        exact I.m_add_G_mem hg
  · intro hx
    unfold X3 at hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hs2 := (Finset.mem_sdiff.mp hs).1
    have hsle := I.twoSum_le hs2
    have hmem2 : 12 * I.w + s ∈ sumSetN I.G 2 := by
      rw [I.sumSetN_G_two_eq]
      exact Finset.mem_image.mpr ⟨s, hs2, rfl⟩
    have hnot : ¬ (8 * I.w + s ∈ I.semigroup) := by
      intro hmem
      have hc := (I.mem_eight_add_twoSum_iff hs2).1 hmem
      have hsne := mem_not_pair_iff.mp (Finset.mem_sdiff.mp hs).2
      rcases hc with h0 | h2
      · exact hsne.1 h0
      · exact hsne.2 h2
    refine ⟨?_, (I.inLevel_iff 3 (12 * I.w + s)).2 (by have := I.w_pos; omega)⟩
    apply I.semigroup.mem_apery.mpr
    refine ⟨I.two_G_mem hmem2, Or.inr ?_⟩
    rw [I.mult_eq]
    have heq : 12 * I.w + s - 4 * I.w = 8 * I.w + s := by omega
    rw [heq]
    exact hnot

end Input
end RegionB
end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10
namespace RegionB
namespace Input

open Paper9

/-- A below-conductor Apéry element is zero, a generator, or in `X₃`. -/
lemma apery_lt_classify (I : Input) {x : ℕ} (hxap : x ∈ I.semigroup.apery)
    (hlt : x < 16 * I.w) : x = 0 ∨ x ∈ I.G ∨ x ∈ I.X3 := by
  have hxS := (I.semigroup.mem_apery.mp hxap).1
  rcases I.mem_lt_classify hxS hlt with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exfalso
    have hnot := I.sub_not_mem_of_apery hxap (by omega)
    apply hnot
    rw [h]
    have heq : 4 * I.w - 4 * I.w = 0 := by omega
    rw [heq]
    exact I.semigroup.zero_mem
  · exfalso
    have hnot := I.sub_not_mem_of_apery hxap (by omega)
    apply hnot
    rw [h]
    have heq : 8 * I.w - 4 * I.w = 4 * I.w := by omega
    rw [heq]
    exact I.m_mem
  · exfalso
    have hnot := I.sub_not_mem_of_apery hxap (by omega)
    apply hnot
    rw [h]
    have heq : 12 * I.w - 4 * I.w = 8 * I.w := by omega
    rw [heq]
    exact I.two_m_mem
  · exact Or.inr (Or.inl h)
  · exfalso
    rcases h with ⟨g, hg, rfl⟩
    have hnot := I.sub_not_mem_of_apery hxap (by
      have := (I.G_bounds hg).1
      omega)
    apply hnot
    have heq : 4 * I.w + g - 4 * I.w = g := by omega
    rw [heq]
    exact I.G_mem hg
  · exfalso
    rcases h with ⟨g, hg, rfl⟩
    have hnot := I.sub_not_mem_of_apery hxap (by
      have := (I.G_bounds hg).1
      have := I.w_pos
      omega)
    apply hnot
    have heq : 8 * I.w + g - 4 * I.w = 4 * I.w + g := by omega
    rw [heq]
    exact I.m_add_G_mem hg
  · apply Or.inr
    apply Or.inr
    rw [I.sumSetN_G_two_eq] at h
    rw [Finset.mem_image] at h
    rcases h with ⟨s, hs, rfl⟩
    unfold X3
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, rfl⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨hs, mem_not_pair_iff.mpr ?_⟩
    have hnot := I.sub_not_mem_of_apery hxap (by
      have := I.twoSum_le hs
      have := I.w_pos
      omega)
    constructor
    · intro hs0
      subst s
      apply hnot
      have heq : 12 * I.w + 0 - 4 * I.w = 8 * I.w := by omega
      rw [heq]
      exact I.two_m_mem
    · intro hs2
      subst s
      apply hnot
      have hg : 6 * I.w ∈ I.G := by
        rw [mem_G_iff]
        exact ⟨0, I.zero_mem_X, rfl⟩
      have heq : 12 * I.w + 2 * I.w - 4 * I.w = 4 * I.w + 6 * I.w := by omega
      rw [heq]
      exact I.m_add_G_mem hg

/-- A mixed generator/`X₃` sum gives a top residue whenever it is Apéry and
lies below `20w`. -/
lemma G_add_X3_mem_top (I : Input) {r s : ℕ} (hr : r ∈ I.X)
    (hs : s ∈ sigma I.A I.w) (hxap : 18 * I.w + (r + s) ∈ I.semigroup.apery)
    (hlt : 18 * I.w + (r + s) < 20 * I.w) : 18 * I.w + (r + s) ∈ I.top := by
  unfold top
  apply Finset.mem_image.mpr
  refine ⟨r + s, ?_, rfl⟩
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · rw [mem_sumPairSet_iff]
      exact ⟨r, hr, s, hs, rfl⟩
    · omega
  · intro hX
    have hnot := I.sub_not_mem_of_apery hxap (by have := I.w_pos; omega)
    apply hnot
    have hg : 6 * I.w + (r + s) ∈ I.G := by
      rw [mem_G_iff]
      exact ⟨r + s, hX, rfl⟩
    have heq : 18 * I.w + (r + s) - 4 * I.w =
        8 * I.w + (6 * I.w + (r + s)) := by omega
    rw [heq]
    exact I.two_m_add_G_mem hg

/-- The decomposable top Apéry layer is exactly `18w + topResidues`. -/
lemma XqMinusP_eq (I : Input) : I.semigroup.XqMinusP = I.top := by
  classical
  ext x
  constructor
  · intro hx
    unfold NumericalSemigroup.NS.XqMinusP at hx
    rw [I.q_eq, Finset.mem_filter] at hx
    rcases hx with ⟨hxX, hxnot⟩
    have hx' := I.semigroup.mem_Xlevel.mp hxX
    have hxap := hx'.1
    have hb := (I.inLevel_iff 4 x).1 hx'.2
    have hxS := (I.semigroup.mem_apery.mp hxap).1
    have hxpos : 0 < x := by have := I.w_pos; omega
    have hxD : x ∈ Paper7.Dset I.semigroup :=
      (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2 (fun hp =>
        hxnot ((I.semigroup.mem_primitives).2 hp))
    obtain ⟨a, b, haap, hbap, ha0, hb0, hxab⟩ :=
      Paper9.lem_apersum_exists hxap hxD
    have haS := (I.semigroup.mem_apery.mp haap).1
    have hbS := (I.semigroup.mem_apery.mp hbap).1
    have ham : 4 * I.w ≤ a := by
      rw [← I.mult_eq]
      exact I.semigroup.mult_le haS ha0
    have hbm : 4 * I.w ≤ b := by
      rw [← I.mult_eq]
      exact I.semigroup.mult_le hbS hb0
    have halt : a < 16 * I.w := by omega
    have hblt : b < 16 * I.w := by omega
    have ha := I.apery_lt_classify haap halt
    have hb' := I.apery_lt_classify hbap hblt
    have haX : a = 0 ∨ a ∈ I.G ∨ a ∈ I.X3 := ha
    have hbX : b = 0 ∨ b ∈ I.G ∨ b ∈ I.X3 := hb'
    rcases haX with rfl | haG | ha3 <;> rcases hbX with rfl | hbG | hb3
    · omega
    · omega
    · omega
    · omega
    · exfalso
      have h2 : a + b ∈ sumSetN I.G 2 :=
        mem_sumSetN_two_iff.mpr ⟨a, haG, b, hbG, rfl⟩
      have h2b := I.two_G_bounds h2
      omega
    · rw [mem_G_iff] at haG
      rcases haG with ⟨r, hr, haEq⟩
      unfold X3 at hb3
      rw [Finset.mem_image] at hb3
      rcases hb3 with ⟨s, hs, hbEq⟩
      have hxform : x = 18 * I.w + (r + s) := by omega
      rw [hxform] at hxap hb ⊢
      exact I.G_add_X3_mem_top hr hs hxap (by omega)
    · omega
    · rw [mem_G_iff] at hbG
      rcases hbG with ⟨r, hr, hbEq⟩
      unfold X3 at ha3
      rw [Finset.mem_image] at ha3
      rcases ha3 with ⟨s, hs, haEq⟩
      have hxform : x = 18 * I.w + (s + r) := by omega
      have hxform' : x = 18 * I.w + (r + s) := by omega
      rw [hxform'] at hxap hb ⊢
      exact I.G_add_X3_mem_top hr hs hxap (by omega)
    · exfalso
      unfold X3 at ha3 hb3
      rw [Finset.mem_image] at ha3 hb3
      rcases ha3 with ⟨s, hs, haEq⟩
      rcases hb3 with ⟨t, ht, hbEq⟩
      omega
  · intro hx
    unfold top at hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_sdiff.mp ht
    have htf := Finset.mem_filter.mp ht'.1
    rw [mem_sumPairSet_iff] at htf
    rcases htf with ⟨⟨r, hr, s, hs, rfl⟩, hlt⟩
    have hs2 := (Finset.mem_sdiff.mp hs).1
    have ht0 : r + s ≠ 0 := by
      intro h0
      exact ht'.2 (by rw [h0]; exact I.zero_mem_X)
    unfold NumericalSemigroup.NS.XqMinusP
    rw [I.q_eq, Finset.mem_filter]
    have hxform : 18 * I.w + (r + s) =
        (6 * I.w + r) + (12 * I.w + s) := by ring
    have hmem2 : 12 * I.w + s ∈ sumSetN I.G 2 := by
      rw [I.sumSetN_G_two_eq]
      exact Finset.mem_image.mpr ⟨s, hs2, rfl⟩
    have hXlevel : 18 * I.w + (r + s) ∈ I.semigroup.Xlevel 4 := by
      apply I.semigroup.mem_Xlevel.mpr
      constructor
      · apply I.semigroup.mem_apery.mpr
        constructor
        · exact I.mem_of_ge (by omega)
        · apply Or.inr
          rw [I.mult_eq]
          have heq : 18 * I.w + (r + s) - 4 * I.w = 14 * I.w + (r + s) := by omega
          rw [heq]
          intro hmem
          have hsmall : 14 * I.w + (r + s) < 16 * I.w := by omega
          rcases I.mem_lt_classify hmem hsmall with h | h | h | h | h | h | h | h
          · have := I.w_pos; omega
          · have := I.w_pos; omega
          · have := I.w_pos; omega
          · have := I.w_pos; omega
          · have hg := I.G_bounds h
            have := I.w_pos
            omega
          · rcases h with ⟨g, hg, heq'⟩
            have hg' := I.G_bounds hg
            have := I.w_pos
            omega
          · rcases h with ⟨g, hg, heq'⟩
            rw [mem_G_iff] at hg
            rcases hg with ⟨u, hu, rfl⟩
            apply ht'.2
            have heqX : r + s = u := by omega
            rw [heqX]
            exact hu
          · rw [I.sumSetN_G_two_eq] at h
            rw [Finset.mem_image] at h
            rcases h with ⟨u, hu, heq'⟩
            have hule := I.twoSum_le hu
            have htzero : r + s = 0 := by omega
            exact ht0 htzero
      · exact (I.inLevel_iff 4 _).2 (by have := I.w_pos; omega)
    refine ⟨hXlevel, ?_⟩
    intro hp
    have hp' := (I.semigroup.mem_primitives).1 hp
    apply hp'.2.2 (6 * I.w + r) (12 * I.w + s)
    · apply I.G_mem
      rw [mem_G_iff]
      exact ⟨r, hr, rfl⟩
    · exact I.two_G_mem hmem2
    · have := I.w_pos
      omega
    · have := I.twoSum_le hs2
      have := I.w_pos
      omega
    · exact hxform

end Input
end RegionB
end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10
namespace RegionB
namespace Input

open Paper9

/-- The zeroth Apéry count is one. -/
lemma alpha_zero_eq (I : Input) : I.semigroup.alpha 0 = 1 := by
  exact (Paper9.prop_45 I.semigroup (by rw [I.q_eq]; norm_num)).2.2

/-- The first Apéry count is `K`. -/
lemma alpha_one_eq (I : Input) : I.semigroup.alpha 1 = I.K := by
  have hlt : 1 < I.semigroup.q := by rw [I.q_eq]; norm_num
  unfold NumericalSemigroup.NS.alpha
  rw [if_pos hlt, I.Xlevel_one_eq, I.G_card]

/-- The second Apéry count is zero. -/
lemma alpha_two_eq (I : Input) : I.semigroup.alpha 2 = 0 := by
  have hlt : 2 < I.semigroup.q := by rw [I.q_eq]; norm_num
  unfold NumericalSemigroup.NS.alpha
  rw [if_pos hlt, I.Xlevel_two_eq, Finset.card_empty]

/-- The third Apéry count is `C(K+1,2)-2`. -/
lemma alpha_three_eq (I : Input) :
    I.semigroup.alpha 3 = (I.K + 1).choose 2 - 2 := by
  have hlt : 3 < I.semigroup.q := by rw [I.q_eq]; norm_num
  have hB2 : IsB2 I.A := Paper9.isB2_of_isB3_of_zero_mem I.B3 I.zero_mem
  have h2 := card_sumSetN_of_injective hB2
  rw [I.card_A] at h2
  have hc : (I.k + 2).choose 2 = (I.k + 1).choose 2 + (I.k + 1) := by
    have h := Nat.choose_succ_succ (I.k + 1) 1
    have hi : (I.k + 1).succ = I.k + 2 := by omega
    rw [hi] at h
    norm_num [Nat.choose_one_right] at h
    omega
  have hcard : I.X3.card = (sumSetN I.A 2).card + I.A.card - 1 := by
    unfold X3
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),
      sigma_card I.zero_mem I.w_pos I.three_mul_lt_w]
  unfold NumericalSemigroup.NS.alpha
  rw [if_pos hlt, I.Xlevel_three_eq, hcard, h2, I.card_A]
  have hkn : I.k + 2 - 1 = I.k + 1 := by omega
  rw [hkn]
  unfold K
  rw [show I.k + 1 + 1 = I.k + 2 by omega, hc]
  have hk := I.hk
  omega

/-- The fourth Apéry count is `C(K+2,3)-2K`. -/
lemma alpha_four_eq (I : Input) :
    I.semigroup.alpha 4 = (I.K + 2).choose 3 - 2 * I.K := by
  have hnlt : ¬4 < I.semigroup.q := by rw [I.q_eq]; norm_num
  have heq : 4 = I.semigroup.q := I.q_eq.symm
  have hB2 : IsB2 I.A := Paper9.isB2_of_isB3_of_zero_mem I.B3 I.zero_mem
  have h2 := card_sumSetN_of_injective hB2
  have h3 := card_sumSetN_of_injective I.B3
  rw [I.card_A] at h2 h3
  have hc2 : (I.k + 2).choose 2 = (I.k + 1).choose 2 + (I.k + 1) := by
    have h := Nat.choose_succ_succ (I.k + 1) 1
    have hi : (I.k + 1).succ = I.k + 2 := by omega
    rw [hi] at h
    norm_num [Nat.choose_one_right] at h
    omega
  have hc3 : (I.k + 3).choose 3 = (I.k + 2).choose 3 + (I.k + 2).choose 2 := by
    have h := Nat.choose_succ_succ (I.k + 2) 2
    have hi : (I.k + 2).succ = I.k + 3 := by omega
    rw [hi] at h
    norm_num at h
    omega
  have hcard : I.top.card =
      (sumSetN I.A 3).card + (sumSetN I.A 2).card - I.A.card - 1 := by
    unfold top
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),
      topResidues_card I.zero_mem I.w_notMem_A I.three_mul_lt_w]
  unfold NumericalSemigroup.NS.alpha
  rw [if_neg hnlt, if_pos heq, I.XqMinusP_eq, hcard, h2, h3, I.card_A]
  have hk2 : I.k + 2 - 1 = I.k + 1 := by omega
  have hk3 : I.k + 3 - 1 = I.k + 2 := by omega
  rw [hk2, hk3]
  unfold K
  rw [show I.k + 1 + 2 = I.k + 3 by omega, hc3, hc2]
  have hk := I.hk
  omega

/-- The depth-four `d₄` formula in binomial coordinates. -/
lemma dq_choose (I : Input) : I.semigroup.dq =
    1 + I.K + ((I.K + 1).choose 2 - 2) + ((I.K + 2).choose 3 - 2 * I.K) := by
  have h := (Paper9.prop_45 I.semigroup (by rw [I.q_eq]; norm_num)).1
  rw [I.q_eq] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [I.alpha_zero_eq, I.alpha_one_eq, I.alpha_two_eq, I.alpha_three_eq,
    I.alpha_four_eq]
  omega

/-- The cardinality of `L` in binomial coordinates. -/
lemma L_choose (I : Input) : I.semigroup.L.card = 4 + 3 * I.K +
    ((I.K + 1).choose 2 - 2) := by
  have h := (Paper9.prop_45 I.semigroup (by rw [I.q_eq]; norm_num)).2.1
  rw [I.q_eq] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [I.alpha_zero_eq, I.alpha_one_eq, I.alpha_two_eq, I.alpha_three_eq]
  ring

/-- The tetrahedral coefficient is large enough to cancel `2K`. -/
lemma two_mul_K_le_choose_three (I : Input) :
    2 * I.K ≤ (I.K + 2).choose 3 := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have h3 := Paper9.MixedInput.six_mul_choose_three I.K
  have hfac : 12 ≤ (I.K + 1) * (I.K + 2) := by nlinarith
  have hmul := Nat.mul_le_mul_left I.K hfac
  nlinarith

/-- The polynomial `d₄` identity, with a factor of six. -/
lemma six_mul_dq (I : Input) : 6 * I.semigroup.dq =
    (I.K + 1) * (I.K + 6) * (I.K - 1) := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have h2 := Paper9.MixedInput.two_mul_choose_two I.K
  have h3 := Paper9.MixedInput.six_mul_choose_three I.K
  have hC2 : 2 ≤ (I.K + 1).choose 2 := by nlinarith
  have hC4 : 2 * I.K ≤ (I.K + 2).choose 3 := I.two_mul_K_le_choose_three
  have hC2' : (I.K + 1).choose 2 - 2 + 2 = (I.K + 1).choose 2 := by omega
  have hC4' : (I.K + 2).choose 3 - 2 * I.K + 2 * I.K =
      (I.K + 2).choose 3 := by omega
  have hKm : I.K - 1 + 1 = I.K := by omega
  rw [I.dq_choose]
  nlinarith

/-- The displayed polynomial `d₄` formula. -/
lemma dq_eq (I : Input) : I.semigroup.dq =
    (I.K + 1) * (I.K + 6) * (I.K - 1) / 6 := by
  have h := I.six_mul_dq
  omega

/-- Twice `|L|` is `K²+7K+4`. -/
lemma two_mul_L (I : Input) : 2 * I.semigroup.L.card =
    I.K ^ 2 + 7 * I.K + 4 := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have h2 := Paper9.MixedInput.two_mul_choose_two I.K
  have hC2 : 2 ≤ (I.K + 1).choose 2 := by nlinarith
  have hC2' : (I.K + 1).choose 2 - 2 + 2 = (I.K + 1).choose 2 := by omega
  rw [I.L_choose]
  nlinarith

/-- The displayed `|L|` formula. -/
lemma L_card_eq (I : Input) : I.semigroup.L.card =
    (I.K ^ 2 + 7 * I.K + 4) / 2 := by
  have h := I.two_mul_L
  omega

/-- Six times `W₀` is `(K+1)(36+K-K²)`. -/
lemma six_mul_W0 (I : Input) : 6 * I.semigroup.W0 =
    ((I.K : ℤ) + 1) * (36 + (I.K : ℤ) - (I.K : ℤ) ^ 2) := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have hC2 : 2 ≤ (I.K + 1).choose 2 := by
    have h2 := Paper9.MixedInput.two_mul_choose_two I.K
    nlinarith
  have hC4 : 2 * I.K ≤ (I.K + 2).choose 3 := I.two_mul_K_le_choose_three
  have hα3 : (I.semigroup.alpha 3 : ℤ) = ((I.K + 1).choose 2 : ℤ) - 2 := by
    rw [I.alpha_three_eq, Nat.cast_sub hC2]
    norm_num
  have hα4 : (I.semigroup.alpha 4 : ℤ) = ((I.K + 2).choose 3 : ℤ) - 2 * I.K := by
    rw [I.alpha_four_eq, Nat.cast_sub hC4]
    push_cast
    ring
  have h := Paper9.q4_slack I.semigroup I.q_eq
  rw [I.rho_eq, I.Pleft_card, I.alpha_one_eq, I.alpha_two_eq, hα3, hα4] at h
  have h2 := Paper9.MixedInput.two_mul_choose_two I.K
  have h3 := Paper9.MixedInput.six_mul_choose_three I.K
  have h2Z : 2 * ((I.K + 1).choose 2 : ℤ) = (I.K : ℤ) * ((I.K : ℤ) + 1) := by
    exact_mod_cast h2
  have h3Z : 6 * ((I.K + 2).choose 3 : ℤ) =
      (I.K : ℤ) * ((I.K : ℤ) + 1) * ((I.K : ℤ) + 2) := by exact_mod_cast h3
  push_cast at h
  nlinarith

/-- The displayed exact `W₀` formula. -/
lemma W0_eq (I : Input) : I.semigroup.W0 =
    ((I.K : ℤ) + 1) * (36 + (I.K : ℤ) - (I.K : ℤ) ^ 2) / 6 := by
  have h := I.six_mul_W0
  omega

/-- The top profile entry is `4w-d₄`. -/
lemma p_four_eq (I : Input) : I.semigroup.p 4 = 4 * I.w - I.semigroup.dq := by
  have h := I.semigroup.p_q_add_dq
  rw [I.q_eq, I.mult_eq] at h
  omega

end Input
end RegionB
end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10
namespace RegionB
namespace Input

open Paper9

/-- The distinct three-sums pack into `[0,3D]`. -/
lemma choose_three_le_three_D_add_one (I : Input) :
    (I.K + 1).choose 3 ≤ 3 * I.D + 1 := by
  have hsub : sumSetN I.A 3 ⊆ Finset.range (3 * I.D + 1) := by
    intro x hx
    rw [mem_sumSetN_three_iff] at hx
    rcases hx with ⟨a, ha, b, hb, c, hc, rfl⟩
    have haD := I.max_le a ha
    have hbD := I.max_le b hb
    have hcD := I.max_le c hc
    rw [Finset.mem_range]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, card_sumSetN_of_injective I.B3, I.card_A] at hcard
  have hr : I.k + 3 - 1 = I.k + 2 := by omega
  rw [hr] at hcard
  simpa [K] using hcard

/-- The scale is at least `C(K+1,3)`. -/
lemma choose_three_le_w (I : Input) : (I.K + 1).choose 3 ≤ I.w := by
  have h := I.choose_three_le_three_D_add_one
  have hw := I.hw
  omega

/-- The doubled lower bound for `p₄`, in integer arithmetic. -/
lemma p_four_lower (I : Input) :
    ((I.K : ℤ) + 1) * ((I.K : ℤ) - 1) * ((I.K : ℤ) - 2) ≤
      2 * (I.semigroup.p 4 : ℤ) := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have hpNat : I.semigroup.p 4 + I.semigroup.dq = 4 * I.w := by
    have h := I.semigroup.p_q_add_dq
    rwa [I.q_eq, I.mult_eq] at h
  have hpZ : (I.semigroup.p 4 : ℤ) + (I.semigroup.dq : ℤ) = 4 * (I.w : ℤ) := by
    exact_mod_cast hpNat
  have hwC : ((I.K + 1).choose 3 : ℤ) ≤ (I.w : ℤ) := by
    exact_mod_cast I.choose_three_le_w
  have hdqNat := I.six_mul_dq
  have hCnat : 6 * (I.K + 1).choose 3 = (I.K - 1) * I.K * (I.K + 1) := by
    have h := Paper9.MixedInput.six_mul_choose_three (I.K - 1)
    have h1 : I.K - 1 + 1 = I.K := by omega
    have h2 : I.K - 1 + 2 = I.K + 1 := by omega
    rw [h1, h2] at h
    exact h
  have hdqZ : 6 * (I.semigroup.dq : ℤ) =
      ((I.K : ℤ) + 1) * ((I.K : ℤ) + 6) * ((I.K : ℤ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hdqNat
    push_cast at h
    rw [Nat.cast_sub (by omega : 1 ≤ I.K)] at h
    exact h
  have hCZ : 6 * ((I.K + 1).choose 3 : ℤ) =
      ((I.K : ℤ) - 1) * (I.K : ℤ) * ((I.K : ℤ) + 1) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hCnat
    push_cast at h
    rw [Nat.cast_sub (by omega : 1 ≤ I.K)] at h
    exact h
  have hKZ : (7 : ℤ) ≤ (I.K : ℤ) := by exact_mod_cast hK
  have hmain : 6 * (((I.K : ℤ) + 1) * ((I.K : ℤ) - 1) * ((I.K : ℤ) - 2)) ≤
      12 * (I.semigroup.p 4 : ℤ) := by
    have hwC' : ((I.K : ℤ) - 1) * (I.K : ℤ) * ((I.K : ℤ) + 1) ≤
        6 * (I.w : ℤ) := by nlinarith [hCZ, hwC]
    nlinarith [hpZ, hdqZ]
  linarith

/-- Twice `|L|-4` in integer arithmetic. -/
lemma two_L_sub_four (I : Input) : 2 * ((I.semigroup.L.card : ℤ) - 4) =
    (I.K : ℤ) ^ 2 + 7 * (I.K : ℤ) - 4 := by
  have h := I.two_mul_L
  have hZ : 2 * (I.semigroup.L.card : ℤ) =
      (I.K : ℤ) ^ 2 + 7 * (I.K : ℤ) + 4 := by exact_mod_cast h
  linarith

/-- `W₀` is negative throughout the family (recall `K ≥ 7`). -/
lemma W0_negative (I : Input) : I.semigroup.W0 < 0 := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have hKZ : (7 : ℤ) ≤ (I.K : ℤ) := by exact_mod_cast hK
  have h := I.six_mul_W0
  have hfac : 36 + (I.K : ℤ) - (I.K : ℤ) ^ 2 < 0 := by nlinarith
  have hpos : 0 < (I.K : ℤ) + 1 := by linarith
  have hneg : ((I.K : ℤ) + 1) * (36 + (I.K : ℤ) - (I.K : ℤ) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hpos hfac
  linarith

/-- The Wilf number is strictly positive throughout the Region-B family. -/
lemma W_positive (I : Input) : 0 < I.semigroup.W := by
  have hK : 7 ≤ I.K := by unfold K; have := I.hk; omega
  have hKZ : (7 : ℤ) ≤ (I.K : ℤ) := by exact_mod_cast hK
  have hp := I.p_four_lower
  have hL := I.two_L_sub_four
  have hW0 := I.six_mul_W0
  have hW := Paper9.prop_22 I.semigroup
  rw [I.q_eq] at hW
  let K : ℤ := (I.K : ℤ)
  let N : ℤ := (K + 1) * (36 + K - K ^ 2)
  let P : ℤ := (K + 1) * (K - 1) * (K - 2)
  let Q : ℤ := K ^ 2 + 7 * K - 4
  have hQ0 : 0 ≤ Q := by dsimp [Q, K]; nlinarith
  have hP0 : 0 ≤ P := by
    dsimp [P, K]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hprod : P * Q ≤ (2 * (I.semigroup.p 4 : ℤ)) * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ0
    exact hp
  have hExact : 12 * I.semigroup.W =
      2 * N + 3 * (2 * (I.semigroup.p 4 : ℤ)) * Q := by
    calc
      12 * I.semigroup.W = 12 * (I.semigroup.W0 +
          (I.semigroup.p 4 : ℤ) * ((I.semigroup.L.card : ℤ) - 4)) := by rw [hW]; ring
      _ = 2 * (6 * I.semigroup.W0) +
          3 * (2 * (I.semigroup.p 4 : ℤ)) *
            (2 * ((I.semigroup.L.card : ℤ) - 4)) := by ring
      _ = 2 * N + 3 * (2 * (I.semigroup.p 4 : ℤ)) * Q := by
        rw [hW0, hL]
  have hpoly : 2 * N + 3 * P * Q =
      3 * (K - 7) ^ 5 + 120 * (K - 7) ^ 4 + 1831 * (K - 7) ^ 3 +
        13470 * (K - 7) ^ 2 + 48176 * (K - 7) + 67584 := by
    dsimp [N, P, Q]
    ring
  have ht : 0 ≤ K - 7 := by dsimp [K]; linarith
  have hpolypos : 0 < 2 * N + 3 * P * Q := by
    rw [hpoly]
    positivity
  have hbig : 0 < 2 * N + 3 * (2 * (I.semigroup.p 4 : ℤ)) * Q := by
    nlinarith [hprod]
  rw [← hExact] at hbig
  linarith

/-- The semigroup is concentrated at depth four. -/
lemma concentrated (I : Input) : ConcentratedQ4 I.semigroup := by
  refine ⟨I.q_eq, ?_⟩
  unfold Section5.firstLevelPrims
  rw [I.mult_eq, I.Xlevel_one_eq, I.Pleft_eq]

/-- The project `Delta` is exactly `2w+X`. -/
lemma Delta_eq (I : Input) : Delta I.semigroup = I.X.image (fun x => 2 * I.w + x) := by
  classical
  ext d
  rw [mem_Delta, I.mult_eq, I.Xlevel_one_eq, mem_G_iff, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, heq⟩
    exact ⟨x, hx, by omega⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by ring⟩

/-- The minimum residue is `α=2w`. -/
lemma alphaDelta_eq (I : Input) : alphaDelta I.semigroup = 2 * I.w := by
  unfold alphaDelta
  rw [I.Delta_eq]
  have hne : (I.X.image (fun x => 2 * I.w + x)).Nonempty := by
    exact ⟨2 * I.w, Finset.mem_image.mpr ⟨0, I.zero_mem_X, rfl⟩⟩
  apply le_antisymm
  · apply minOf_le
    exact Finset.mem_image.mpr ⟨0, I.zero_mem_X, rfl⟩
  · have hm := minOf_mem hne
    rw [Finset.mem_image] at hm
    rcases hm with ⟨x, hx, heq⟩
    omega

/-- The maximum residue is `β=3w`. -/
lemma betaDelta_eq (I : Input) : betaDelta I.semigroup = 3 * I.w := by
  unfold betaDelta
  rw [I.Delta_eq]
  have hne : (I.X.image (fun x => 2 * I.w + x)).Nonempty := by
    exact ⟨2 * I.w, Finset.mem_image.mpr ⟨0, I.zero_mem_X, rfl⟩⟩
  apply le_antisymm
  · have hm := maxOf_mem hne
    rw [Finset.mem_image] at hm
    rcases hm with ⟨x, hx, heq⟩
    have hxw := I.le_w_of_mem_X x hx
    omega
  · apply le_maxOf
    exact Finset.mem_image.mpr ⟨I.w, I.w_mem_X, by ring⟩

/-- The family lies exactly on the boundary of Region B. -/
lemma regionB (I : Input) : RegionBQ4 I.semigroup := by
  refine ⟨I.concentrated, ?_, ?_⟩
  · rw [I.alphaDelta_eq, I.mult_eq]
    ring_nf
    exact le_rfl
  · rw [I.betaDelta_eq, I.alphaDelta_eq, I.mult_eq]
    ring_nf
    exact le_rfl

/-- **Paper `thm:regionb`**, with all displayed invariants and positivity. -/
theorem thm_regionb (I : Input) :
    I.semigroup.mult = 4 * I.w ∧ I.semigroup.conductor = 16 * I.w ∧
    I.semigroup.q = 4 ∧ I.semigroup.rho = 0 ∧ ConcentratedQ4 I.semigroup ∧
    I.semigroup.alpha 1 = I.K ∧ I.semigroup.alpha 2 = 0 ∧
    I.semigroup.alpha 3 = (I.K + 1).choose 2 - 2 ∧
    I.semigroup.alpha 4 = (I.K + 2).choose 3 - 2 * I.K ∧
    I.semigroup.L.card = (I.K ^ 2 + 7 * I.K + 4) / 2 ∧
    I.semigroup.dq = (I.K + 1) * (I.K + 6) * (I.K - 1) / 6 ∧
    I.semigroup.W0 =
      ((I.K : ℤ) + 1) * (36 + (I.K : ℤ) - (I.K : ℤ) ^ 2) / 6 ∧
    I.semigroup.p 4 = 4 * I.w - I.semigroup.dq ∧ 0 < I.semigroup.W := by
  exact ⟨I.mult_eq, I.conductor_eq, I.q_eq, I.rho_eq, I.concentrated,
    I.alpha_one_eq, I.alpha_two_eq, I.alpha_three_eq, I.alpha_four_eq,
    I.L_card_eq, I.dq_eq, I.W0_eq, I.p_four_eq, I.W_positive⟩

/-- **Paper `cor:regionbsign`**: boundary equalities, negative `W₀`, and
strictly positive Wilf number. -/
theorem cor_regionbsign (I : Input) :
    RegionBQ4 I.semigroup ∧ I.semigroup.W0 < 0 ∧ 0 < I.semigroup.W :=
  ⟨I.regionB, I.W0_negative, I.W_positive⟩

end Input
end RegionB
end Paper10
end NumericalSemigroup

