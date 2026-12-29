import NumericalSemigroup.Paper15Wneg
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper11Concentrated

/-!
# Paper 15: the perfect-basis obstruction

This module formalizes the finite-group lemma of Bajnok--Berson--Just and
its application to the saturated concentrated profiles of Section
`sec:formal` of `wilf-topheavy-boundary`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- A bounded unordered representation: a multiset of cardinality `h ≤ s`,
all of whose entries lie in `A`. -/
def BoundedRep {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (s : ℕ) :=
  Σ h : Fin (s + 1), ↥(A.sym h.1)

/-- The sum represented by a bounded multiset. -/
def boundedRepSum {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {s : ℕ} : BoundedRep A s → G
  | ⟨_, M⟩ => (M.1 : Multiset G).sum

/-- `A` is a perfect `s`-basis of `G` when every group element has exactly
one unordered representation by at most `s` elements of `A`, repetitions
allowed.  The empty multiset represents zero. -/
def PerfectBasis {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (s : ℕ) : Prop :=
  Function.Bijective (boundedRepSum (A := A) (s := s))

/-- The set of sums of exactly `h` elements of `A`, unordered and with
repetitions allowed. -/
noncomputable def exactSums {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (h : ℕ) : Finset G :=
  (A.sym h).image (fun M : Sym G h => ((M : Multiset G).sum))

lemma mem_exactSums {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {h : ℕ} {x : G} :
    x ∈ exactSums A h ↔ ∃ M : Sym G h, M ∈ A.sym h ∧ (M : Multiset G).sum = x := by
  classical
  simp [exactSums]

lemma exactSums_zero {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) : exactSums A 0 = {0} := by
  classical
  ext x
  rw [mem_exactSums]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨M, hM, hsum⟩
    have hzero : M = ∅ := Sym.eq_nil_of_card_zero M
    subst M
    change (0 : G) = x at hsum
    exact hsum.symm
  · rintro rfl
    refine ⟨∅, by simp, ?_⟩
    change (0 : Multiset G).sum = 0
    simp

lemma cons_mem_sym {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {h : ℕ} {a : G} {M : Sym G h}
    (hM : M ∈ A.sym h) (ha : a ∈ A) : Sym.cons a M ∈ A.sym (h + 1) := by
  exact Finset.mem_sym_iff.mpr fun b hb => by
    rw [Sym.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ha
    · exact Finset.mem_sym_iff.mp hM b hb

lemma cons_mem_exactSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {h : ℕ} {x a : G}
    (hx : x ∈ exactSums A h) (ha : a ∈ A) :
    x + a ∈ exactSums A (h + 1) := by
  classical
  rcases mem_exactSums.mp hx with ⟨M, hM, rfl⟩
  refine mem_exactSums.mpr ⟨Sym.cons a M, cons_mem_sym hM ha, ?_⟩
  simp [Sym.coe_cons, add_comm]

/-- Package an exact representation as a bounded representation. -/
def mkBoundedRep {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (M : Sym G h) (hh : h ≤ s)
    (hM : M ∈ A.sym h) : BoundedRep A s :=
  ⟨⟨h, by omega⟩, ⟨M, hM⟩⟩

@[simp] lemma mkBoundedRep_sum {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (M : Sym G h) (hh : h ≤ s)
    (hM : M ∈ A.sym h) :
    boundedRepSum (mkBoundedRep M hh hM) = (M : Multiset G).sum := rfl

/-- Two exact representations of the same element, both within the perfect
basis bound, give equal bounded representations. -/
lemma PerfectBasis.rep_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h h' : ℕ} (hperfect : PerfectBasis A s)
    {M : Sym G h} {N : Sym G h'} (hM : M ∈ A.sym h) (hN : N ∈ A.sym h')
    (hh : h ≤ s) (hh' : h' ≤ s)
    (hsum : (M : Multiset G).sum = (N : Multiset G).sum) :
    mkBoundedRep M hh hM = mkBoundedRep N hh' hN := by
  apply hperfect.1
  simpa using hsum

/-- The sum map on every fixed degree at most `s` is injective. -/
lemma PerfectBasis.exactSums_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s) (hh : h ≤ s) :
    (exactSums A h).card = (A.sym h).card := by
  classical
  unfold exactSums
  apply Finset.card_image_of_injOn
  intro M hM N hN heq
  have hr := hperfect.rep_eq hM hN hh hh heq
  cases hr
  rfl

/-- Stars and bars for a finite set in any type with decidable equality. -/
lemma card_sym_general {G : Type*} [DecidableEq G] (A : Finset G) (h : ℕ) :
    (A.sym h).card = (A.card + h - 1).choose h := by
  let e : ↥A ↪ G := Function.Embedding.subtype _
  have hmap : Finset.univ.map e = A := by
    ext x
    simp [e]
  have hs := Finset.sym_map e (Finset.univ : Finset ↥A) (n := h)
  rw [hmap, Finset.sym_univ] at hs
  rw [hs, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

lemma exactSums_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : exactSums A 1 = A := by
  classical
  ext x
  rw [mem_exactSums]
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨a, N, hMN⟩ := M.exists_eq_cons_of_succ
    have hN : N = ∅ := Sym.eq_nil_of_card_zero N
    subst N
    have ha : a ∈ A := Finset.mem_sym_iff.mp hM a (by rw [hMN]; simp)
    rw [hMN]
    change a + (0 : Multiset G).sum ∈ A
    simpa using ha
  · intro hx
    let M : Sym G 1 := Sym.cons x ∅
    refine ⟨M, ?_, ?_⟩
    · exact Finset.mem_sym_iff.mpr fun a ha => by
        dsimp [M] at ha
        rw [Sym.mem_cons] at ha
        change a = x ∨ a ∈ (0 : Multiset G) at ha
        have hax : a = x := by simpa using ha
        simpa [hax] using hx
    · change x + (0 : Multiset G).sum = x
      simp

lemma PerfectBasis.exists_exactSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s : ℕ} (hperfect : PerfectBasis A s) (x : G) :
    ∃ h ≤ s, x ∈ exactSums A h := by
  rcases hperfect.2 x with ⟨⟨h, M⟩, hsum⟩
  refine ⟨h.1, by omega, ?_⟩
  exact mem_exactSums.mpr ⟨M.1, M.2, hsum⟩

lemma PerfectBasis.exactSums_disjoint {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h h' : ℕ} (hperfect : PerfectBasis A s)
    (hh : h ≤ s) (hh' : h' ≤ s) (hne : h ≠ h') :
    Disjoint (exactSums A h) (exactSums A h') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases mem_exactSums.mp hx with ⟨M, hM, hsum⟩
  rcases mem_exactSums.mp hx' with ⟨N, hN, hsum'⟩
  have hr := hperfect.rep_eq hM hN hh hh' (hsum.trans hsum'.symm)
  have hf := congrArg (fun R : BoundedRep A s => R.1.1) hr
  exact hne hf

lemma PerfectBasis.card_group {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {A : Finset G} {s : ℕ} (hperfect : PerfectBasis A s) :
    Fintype.card G = ∑ h ∈ Finset.range (s + 1), (A.card + h - 1).choose h := by
  classical
  let U : Finset G := (Finset.range (s + 1)).biUnion (exactSums A)
  have hU : U = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    rcases hperfect.exists_exactSums x with ⟨h, hh, hx⟩
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr (by omega), hx⟩
  have hdisj : ∀ h ∈ Finset.range (s + 1), ∀ h' ∈ Finset.range (s + 1),
      h ≠ h' → Disjoint (exactSums A h) (exactSums A h') := by
    intro h hh h' hh' hne
    exact hperfect.exactSums_disjoint (by simp at hh; omega) (by simp at hh'; omega) hne
  calc
    Fintype.card G = U.card := by rw [hU, Finset.card_univ]
    _ = ∑ h ∈ Finset.range (s + 1), (exactSums A h).card :=
      Finset.card_biUnion hdisj
    _ = ∑ h ∈ Finset.range (s + 1), (A.sym h).card := by
      apply Finset.sum_congr rfl
      intro h hh
      exact hperfect.exactSums_card (by simp at hh; omega)
    _ = ∑ h ∈ Finset.range (s + 1), (A.card + h - 1).choose h := by
      apply Finset.sum_congr rfl
      intro h hh
      exact card_sym_general A h

/-- Differences of an `h`-sum and one basis element. -/
noncomputable def diffSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (h : ℕ) : Finset G :=
  ((exactSums A h) ×ˢ A).image (fun p => p.1 - p.2)

lemma mem_diffSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {h : ℕ} {x : G} :
    x ∈ diffSums A h ↔ ∃ y ∈ exactSums A h, ∃ a ∈ A, y - a = x := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_product] at hp
    exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · rintro ⟨y, hy, a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨(y, a), Finset.mem_product.mpr ⟨hy, ha⟩, rfl⟩

/-- In a perfect basis, two pairs with the same difference are either equal
or their common difference already has a representation of length `h-1`. -/
lemma PerfectBasis.diff_collision {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s)
    (hh1 : 1 ≤ h) (hhs : h + 1 ≤ s)
    {y y' a a' : G} (hy : y ∈ exactSums A h) (hy' : y' ∈ exactSums A h)
    (ha : a ∈ A) (ha' : a' ∈ A) (hdiff : y - a = y' - a') :
    (y = y' ∧ a = a') ∨ y - a ∈ exactSums A (h - 1) := by
  classical
  rcases mem_exactSums.mp hy with ⟨M, hM, hMy⟩
  rcases mem_exactSums.mp hy' with ⟨N, hN, hNy⟩
  have hsum : (Sym.cons a' M : Multiset G).sum = (Sym.cons a N : Multiset G).sum := by
    simp only [Sym.coe_cons, Multiset.sum_cons]
    rw [hMy, hNy]
    have hzero : (a' + y) - (a + y') = 0 := by
      calc
        (a' + y) - (a + y') = (y - a) - (y' - a') := by abel
        _ = 0 := sub_eq_zero.mpr hdiff
    exact sub_eq_zero.mp hzero
  have hr := hperfect.rep_eq (cons_mem_sym hM ha') (cons_mem_sym hN ha)
    hhs hhs hsum
  have hcons : Sym.cons a' M = Sym.cons a N := by
    apply Subtype.ext
    exact congrArg (fun R : BoundedRep A s => (R.2.1 : Multiset G)) hr
  have hcoe := congrArg (fun Q : Sym G (h + 1) => (Q : Multiset G)) hcons
  change a' ::ₘ (M : Multiset G) = a ::ₘ (N : Multiset G) at hcoe
  rcases Multiset.cons_eq_cons.mp hcoe with ⟨haa, hMN⟩ | ⟨hne, U, hMU, hNU⟩
  · left
    have haa' : a = a' := haa.symm
    subst a'
    have hMN' : M = N := Subtype.ext hMN
    subst N
    exact ⟨by rw [← hMy, ← hNy], rfl⟩
  · right
    have hUcard : U.card = h - 1 := by
      have hMc : (M : Multiset G).card = h := M.2
      rw [hMU, Multiset.card_cons] at hMc
      omega
    let U' : Sym G (h - 1) := ⟨U, hUcard⟩
    have hUmem : U' ∈ A.sym (h - 1) := by
      apply Finset.mem_sym_iff.mpr
      intro b hb
      apply Finset.mem_sym_iff.mp hM b
      change b ∈ (M : Multiset G)
      rw [hMU]
      exact Multiset.mem_cons_of_mem hb
    refine mem_exactSums.mpr ⟨U', hUmem, ?_⟩
    change U.sum = y - a
    rw [← hMy, hMU, Multiset.sum_cons]
    abel

/-- The fiber of `y ↦ y-a` over a lower-degree sum is in bijection with `A`. -/
lemma PerfectBasis.diff_fiber_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s)
    (hh1 : 1 ≤ h) (hhs : h + 1 ≤ s) {x : G}
    (hx : x ∈ exactSums A (h - 1)) :
    (((exactSums A h) ×ˢ A).filter (fun p => p.1 - p.2 = x)).card = A.card := by
  classical
  let f : G → G × G := fun a => (x + a, a)
  have himage : ((exactSums A h) ×ˢ A).filter (fun p => p.1 - p.2 = x) =
      A.image f := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hy, ha⟩, hdiff⟩
      have hsum : p.1 = x + p.2 := (sub_eq_iff_eq_add).mp hdiff
      refine Finset.mem_image.mpr ⟨p.2, ha, ?_⟩
      exact Prod.ext hsum.symm rfl
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have hxa : x + a ∈ exactSums A h := by
        have hx' := cons_mem_exactSums hx ha
        rwa [Nat.sub_add_cancel hh1] at hx'
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hxa, ha⟩, by dsimp [f]; abel⟩
  rw [himage]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact congrArg Prod.snd hab

/-- Away from the lower-degree sumset, a nonempty difference fiber is a
singleton. -/
lemma PerfectBasis.diff_fiber_not_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s)
    (hh1 : 1 ≤ h) (hhs : h + 1 ≤ s) {x : G}
    (hxD : x ∈ diffSums A h) (hx : x ∉ exactSums A (h - 1)) :
    (((exactSums A h) ×ˢ A).filter (fun p => p.1 - p.2 = x)).card = 1 := by
  classical
  rcases mem_diffSums.mp hxD with ⟨y, hy, a, ha, hya⟩
  rw [Finset.card_eq_one]
  refine ⟨(y, a), ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hy', ha'⟩, hdiff⟩
    have heq : p.1 - p.2 = y - a := hdiff.trans hya.symm
    rcases hperfect.diff_collision hh1 hhs hy' hy ha' ha heq with h | hlower
    · exact Prod.ext h.1 h.2
    · exact False.elim (hx (hdiff ▸ hlower))
  · rintro rfl
    exact ⟨⟨hy, ha⟩, hya⟩

/-- Exact difference-set count used in the BBJ telescoping argument. -/
lemma PerfectBasis.diffSums_card_relation {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s)
    (hA : A.Nonempty) (hh1 : 1 ≤ h) (hhs : h + 1 ≤ s) :
    A.card * (exactSums A h).card =
      (diffSums A h).card + (A.card - 1) * (exactSums A (h - 1)).card := by
  classical
  let D := (exactSums A h) ×ˢ A
  let f : G × G → G := fun p => p.1 - p.2
  have hmap : ∀ p ∈ D, f p ∈ diffSums A h := by
    intro p hp
    exact Finset.mem_image_of_mem f hp
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber : ∀ x ∈ diffSums A h,
      (D.filter (fun p => f p = x)).card =
        if x ∈ exactSums A (h - 1) then A.card else 1 := by
    intro x hx
    by_cases hxlow : x ∈ exactSums A (h - 1)
    · rw [if_pos hxlow]
      exact hperfect.diff_fiber_lower hh1 hhs hxlow
    · rw [if_neg hxlow]
      exact hperfect.diff_fiber_not_lower hh1 hhs hx hxlow
  have hfilter : (diffSums A h).filter (fun x => x ∈ exactSums A (h - 1)) =
      exactSums A (h - 1) := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      apply Finset.mem_filter.mpr
      refine ⟨?_, hx⟩
      rcases hA with ⟨a, ha⟩
      refine mem_diffSums.mpr ⟨x + a, ?_, a, ha, by abel⟩
      have hxa := cons_mem_exactSums hx ha
      rwa [Nat.sub_add_cancel hh1] at hxa
  have hsum2 : D.card = ∑ x ∈ diffSums A h,
      (if x ∈ exactSums A (h - 1) then A.card else 1) :=
    hsum.trans (Finset.sum_congr rfl hfiber)
  rw [Finset.sum_ite, hfilter] at hsum2
  have hsub : exactSums A (h - 1) ⊆ diffSums A h := by
    intro x hx
    have : x ∈ (diffSums A h).filter (fun x => x ∈ exactSums A (h - 1)) := by
      rw [hfilter]
      exact hx
    exact Finset.mem_filter.mp this |>.1
  have hcardle := Finset.card_le_card hsub
  have hpart := Finset.card_filter_add_card_filter_not
    (s := diffSums A h) (fun x => x ∈ exactSums A (h - 1))
  rw [hfilter] at hpart
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum2
  dsimp [D] at hsum2
  rw [Finset.card_product] at hsum2
  simp only [Nat.mul_comm] at hsum2 ⊢
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hA)
  rw [hk] at hsum2 ⊢
  simp only [Nat.succ_sub_one, Nat.succ_mul] at hsum2 ⊢
  omega

/-- Negatives of the basis elements. -/
noncomputable def negSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : Finset G := A.image (fun a => -a)

lemma negSums_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : (negSums A).card = A.card := by
  classical
  unfold negSums
  exact Finset.card_image_of_injective _ neg_injective

/-- The difference layers `hA-A`, `1 ≤ h ≤ s-1`. -/
noncomputable def middleSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : ℕ) : Finset G :=
  (Finset.Icc 1 (s - 1)).biUnion (diffSums A)

/-- The enlarged union in the BBJ argument. -/
noncomputable def bbjUnion {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s : ℕ) : Finset G :=
  (negSums A ∪ middleSums A s) ∪ exactSums A (s - 1)

lemma PerfectBasis.neg_disjoint_diff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s)
    (hh1 : 1 ≤ h) (hhs : h + 1 ≤ s) :
    Disjoint (negSums A) (diffSums A h) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hxd
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases mem_diffSums.mp hxd with ⟨y, hy, a', ha', hdiff⟩
  have hyeq : y = -a + a' := (sub_eq_iff_eq_add).mp hdiff
  have hcommon : y + a = a' := by rw [hyeq]; abel
  have hya : y + a ∈ exactSums A (h + 1) := cons_mem_exactSums hy ha
  have ha1 : a' ∈ exactSums A 1 := by rw [exactSums_one]; exact ha'
  have hd := hperfect.exactSums_disjoint (h := h + 1) (h' := 1)
    hhs (by omega) (by omega)
  exact Finset.disjoint_left.mp hd (hcommon ▸ hya) ha1

lemma PerfectBasis.neg_disjoint_top {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s : ℕ} (hperfect : PerfectBasis A s) (hs : 2 ≤ s) :
    Disjoint (negSums A) (exactSums A (s - 1)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hxt
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  have hz := cons_mem_exactSums hxt ha
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hz
  have hz0 : 0 ∈ exactSums A s := by simpa using hz
  have h00 : 0 ∈ exactSums A 0 := by rw [exactSums_zero]; simp
  have hd := hperfect.exactSums_disjoint (h := s) (h' := 0)
    (by omega) (by omega) (by omega)
  exact Finset.disjoint_left.mp hd hz0 h00

lemma PerfectBasis.diff_disjoint_diff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h h' : ℕ} (hperfect : PerfectBasis A s)
    (hhs : h + 1 ≤ s) (hh's : h' + 1 ≤ s) (hne : h ≠ h') :
    Disjoint (diffSums A h) (diffSums A h') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases mem_diffSums.mp hx with ⟨y, hy, a, ha, hya⟩
  rcases mem_diffSums.mp hx' with ⟨y', hy', a', ha', hy'a'⟩
  have heq : y - a = y' - a' := hya.trans hy'a'.symm
  have hzero : (y + a') - (y' + a) = 0 := by
    calc
      (y + a') - (y' + a) = (y - a) - (y' - a') := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hcommon : y + a' = y' + a := sub_eq_zero.mp hzero
  have h1 : y + a' ∈ exactSums A (h + 1) := cons_mem_exactSums hy ha'
  have h2 : y' + a ∈ exactSums A (h' + 1) := cons_mem_exactSums hy' ha
  have hd := hperfect.exactSums_disjoint (h := h + 1) (h' := h' + 1)
    hhs hh's (by omega)
  exact Finset.disjoint_left.mp hd h1 (hcommon ▸ h2)

lemma PerfectBasis.diff_disjoint_top {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s h : ℕ} (hperfect : PerfectBasis A s)
    (hh1 : 1 ≤ h) (hhs : h ≤ s - 1) :
    Disjoint (diffSums A h) (exactSums A (s - 1)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hxt
  rcases mem_diffSums.mp hx with ⟨y, hy, a, ha, hya⟩
  have heq : y - a = x := hya
  have hcommon : y = x + a := (sub_eq_iff_eq_add).mp heq
  have hza : x + a ∈ exactSums A s := by
    have hz := cons_mem_exactSums hxt ha
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hz
  have hd := hperfect.exactSums_disjoint (h := h) (h' := s)
    (by omega) (by omega) (by omega)
  exact Finset.disjoint_left.mp hd hy (hcommon ▸ hza)

lemma PerfectBasis.bbjUnion_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s : ℕ} (hperfect : PerfectBasis A s) (hs : 2 ≤ s) :
    (bbjUnion A s).card = A.card +
      (∑ h ∈ Finset.Icc 1 (s - 1), (diffSums A h).card) +
      (exactSums A (s - 1)).card := by
  classical
  have hnm : Disjoint (negSums A) (middleSums A s) := by
    rw [Finset.disjoint_left]
    intro x hx hxm
    rcases Finset.mem_biUnion.mp hxm with ⟨h, hh, hxd⟩
    have hh' := Finset.mem_Icc.mp hh
    exact Finset.disjoint_left.mp
      (hperfect.neg_disjoint_diff hh'.1 (by omega)) hx hxd
  have hnt : Disjoint (negSums A ∪ middleSums A s) (exactSums A (s - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    rcases Finset.mem_union.mp hx with hxn | hxm
    · exact Finset.disjoint_left.mp (hperfect.neg_disjoint_top hs) hxn hxt
    · rcases Finset.mem_biUnion.mp hxm with ⟨h, hh, hxd⟩
      have hh' := Finset.mem_Icc.mp hh
      exact Finset.disjoint_left.mp
        (hperfect.diff_disjoint_top hh'.1 hh'.2) hxd hxt
  have hdd : ∀ h ∈ Finset.Icc 1 (s - 1), ∀ h' ∈ Finset.Icc 1 (s - 1),
      h ≠ h' → Disjoint (diffSums A h) (diffSums A h') := by
    intro h hh h' hh' hne
    exact hperfect.diff_disjoint_diff (by have := (Finset.mem_Icc.mp hh).2; omega)
      (by have := (Finset.mem_Icc.mp hh').2; omega) hne
  rw [bbjUnion, Finset.card_union_of_disjoint hnt, Finset.card_union_of_disjoint hnm,
    middleSums, Finset.card_biUnion hdd, negSums_card]

/-- Telescoped cardinality of the BBJ union. -/
lemma PerfectBasis.bbjUnion_card_formula {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {s : ℕ} (hperfect : PerfectBasis A s)
    (hk : 2 ≤ A.card) (hs : 2 ≤ s) :
    (bbjUnion A s).card =
      (∑ h ∈ Finset.range s, (exactSums A h).card) +
        A.card * (exactSums A (s - 1)).card := by
  classical
  let a : ℕ → ℕ := fun h => (exactSums A h).card
  let d : ℕ → ℕ := fun h => (diffSums A h).card
  let S1 := ∑ h ∈ Finset.Icc 1 (s - 1), a h
  let S0 := ∑ h ∈ Finset.Icc 1 (s - 1), a (h - 1)
  let D := ∑ h ∈ Finset.Icc 1 (s - 1), d h
  let T := ∑ h ∈ Finset.Icc 1 (s - 2), a h
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hrel : A.card * S1 = D + (A.card - 1) * S0 := by
    calc
      A.card * S1 = ∑ h ∈ Finset.Icc 1 (s - 1), A.card * a h := by
        dsimp [S1]
        rw [Finset.mul_sum]
      _ = ∑ h ∈ Finset.Icc 1 (s - 1), (d h + (A.card - 1) * a (h - 1)) := by
        apply Finset.sum_congr rfl
        intro h hh
        have hh' := Finset.mem_Icc.mp hh
        exact hperfect.diffSums_card_relation hA hh'.1 (by omega)
      _ = D + (A.card - 1) * S0 := by
        dsimp [D, S0]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hS1 : S1 = T + a (s - 1) := by
    dsimp [S1, T]
    simpa only [show s - 2 + 1 = s - 1 by omega] using
      (Finset.sum_Icc_succ_top (a := 1) (b := s - 2) (by omega) a)
  have hprev : S0 = ∑ h ∈ Finset.range (s - 1), a h := by
    refine Finset.sum_bij' (s := Finset.Icc 1 (s - 1))
      (t := Finset.range (s - 1)) (f := fun h => a (h - 1)) (g := a)
      (fun h _ => h - 1) (fun h _ => h + 1) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      have hh' := Finset.mem_Icc.mp hh
      exact Finset.mem_range.mpr (by omega)
    · intro h hh
      have hh' := Finset.mem_range.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h hh
      have hh' := Finset.mem_Icc.mp hh
      exact Nat.sub_add_cancel hh'.1
    · intro h hh
      simp
    · intro h hh
      rfl
  have hS0 : S0 = 1 + T := by
    have hrange : Finset.range (s - 1) = insert 0 (Finset.Icc 1 (s - 2)) := by
      ext h
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 (s - 2) := by simp
    have ha0 : a 0 = 1 := by simp [a, exactSums_zero]
    rw [hprev, hrange, Finset.sum_insert hnot, ha0]
  have htotal : (∑ h ∈ Finset.range s, a h) = 1 + S1 := by
    have hrange : Finset.range s = insert 0 (Finset.Icc 1 (s - 1)) := by
      ext h
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 (s - 1) := by simp
    have ha0 : a 0 = 1 := by simp [a, exactSums_zero]
    rw [hrange, Finset.sum_insert hnot, ha0]
  change (bbjUnion A s).card = (∑ h ∈ Finset.range s, a h) + A.card * a (s - 1)
  rw [hperfect.bbjUnion_card hs]
  change A.card + D + a (s - 1) = _
  rw [htotal, hS1]
  rw [hS1, hS0] at hrel
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.card ≠ 0)
  rw [hk'] at hrel ⊢
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_add, Nat.add_mul] at hrel ⊢
  omega

/-- The strict binomial inequality at the end of the BBJ proof. -/
lemma bbj_choose_strict {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) :
    (k + s - 1).choose s < k * (k + (s - 1) - 1).choose (s - 1) := by
  have hn1 : k + (s - 1) - 1 = k + s - 2 := by omega
  have hn2 : k + s - 2 + 1 = k + s - 1 := by omega
  have hs1 : s - 1 + 1 = s := by omega
  have hchoose := Nat.add_one_mul_choose_eq (k + s - 2) (s - 1)
  have hrel : (k + s - 1) * (k + (s - 1) - 1).choose (s - 1) =
      s * (k + s - 1).choose s := by
    simpa only [hn1, hn2, hs1, Nat.mul_comm] using hchoose
  have hpos : 0 < (k + (s - 1) - 1).choose (s - 1) := by
    apply Nat.choose_pos
    omega
  have hksZ : (k : ℤ) + (s : ℤ) - 1 < (s : ℤ) * (k : ℤ) := by
    have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hsZ : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    nlinarith [mul_pos (sub_pos.mpr (show (1 : ℤ) < k by linarith))
      (sub_pos.mpr (show (1 : ℤ) < s by linarith))]
  have hksCast : ((k + s - 1 : ℕ) : ℤ) < ((s * k : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k + s), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact hksZ
  have hks : k + s - 1 < s * k := by
    exact_mod_cast hksCast
  have hmul := Nat.mul_lt_mul_of_pos_left hks hpos
  have hcancel : s * (k + s - 1).choose s <
      s * (k * (k + (s - 1) - 1).choose (s - 1)) := by
    rw [← hrel]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hcancel

/-- **Lemma `lem:bbj`** (Bajnok--Berson--Just).  No finite abelian group
has a perfect `s`-basis with at least two elements and `s ≥ 2`. -/
theorem lem_bbj {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {A : Finset G} {s : ℕ} (hk : 2 ≤ A.card) (hs : 2 ≤ s)
    (hperfect : PerfectBasis A s) : False := by
  classical
  have hU := hperfect.bbjUnion_card_formula hk hs
  have hG := hperfect.card_group (s := s)
  rw [Finset.sum_range_succ] at hG
  have hsum : (∑ h ∈ Finset.range s, (exactSums A h).card) =
      ∑ h ∈ Finset.range s, (A.card + h - 1).choose h := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [hperfect.exactSums_card (by have := Finset.mem_range.mp hh; omega),
      card_sym_general]
  rw [hsum, hperfect.exactSums_card (h := s - 1) (by omega), card_sym_general] at hU
  have hstrict := bbj_choose_strict hk hs
  have hle : (bbjUnion A s).card ≤ Fintype.card G := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

end

end Paper15
end NumericalSemigroup
