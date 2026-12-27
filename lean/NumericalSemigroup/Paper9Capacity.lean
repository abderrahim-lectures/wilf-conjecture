import NumericalSemigroup.Paper9Bottleneck

/-!
# Paper 9, Lemma `lem:capacity`

This file proves the level-refined capacity bound.  A chosen primitive
representation is mapped to its multiset of levels.  For a fixed level
multiset, filtering the representation at each level gives an injection into
a product of symmetric powers; stars and bars gives the product formula.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- Representation multisets of cardinality `r` over `A` whose level multiset
is exactly `lambda`. -/
noncomputable def levelFiber (A : Finset ℕ) (r : ℕ) (ell : ℕ → ℕ)
    (lambda : Multiset ℕ) : Finset (Multiset ℕ) := by
  classical
  exact ((A.sym r).image (fun s : Sym ℕ r => s.toMultiset)).filter
    (fun m => m.map ell = lambda)

/-- Membership in `levelFiber` unfolds to support, cardinality, and level
profile conditions. -/
lemma mem_levelFiber {A : Finset ℕ} {r : ℕ} {ell : ℕ → ℕ}
    {lambda : Multiset ℕ} {m : Multiset ℕ} :
    m ∈ levelFiber A r ell lambda ↔
      m.card = r ∧ (∀ p ∈ m, p ∈ A) ∧ m.map ell = lambda := by
  classical
  unfold levelFiber
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hmap⟩
    exact ⟨s.property, fun p hp => Finset.mem_sym_iff.mp hs p hp, hmap⟩
  · rintro ⟨hcard, hsupp, hmap⟩
    refine ⟨⟨Sym.mk m hcard, ?_, rfl⟩, hmap⟩
    exact Finset.mem_sym_iff.mpr hsupp

/-- **Fiber stars-and-bars bound.**  Fix a finite set `s` of levels and sets
`B i` of admissible elements at level `i`.  If every element of `A` belongs to
the set at its own level, then the number of representation multisets with a
fixed level profile is at most the product of the symmetric-power sizes. -/
lemma card_levelFiber_le (A : Finset ℕ) (r : ℕ) (ell : ℕ → ℕ)
    (lambda : Multiset ℕ) (s : Finset ℕ) (B : ℕ → Finset ℕ)
    (hlambda : ∀ i ∈ lambda, i ∈ s)
    (hA : ∀ p ∈ A, p ∈ B (ell p)) :
    (levelFiber A r ell lambda).card ≤
      ∏ i ∈ s, ((B i).card + lambda.count i - 1).choose (lambda.count i) := by
  classical
  -- Split a representation into its filtered multiset at each level.
  let f : ↥(levelFiber A r ell lambda) →
      ∀ i : ↥s, Sym {p // p ∈ B i.val} (lambda.count i.val) := fun m i =>
    let u : Multiset ℕ := m.val.filter (fun p => i.val = ell p)
    let v : Multiset {p // p ∈ B i.val} := u.attach.map (fun p =>
      ⟨p.val, by
        have hm := mem_levelFiber.mp m.property
        have hp := Multiset.mem_filter.mp p.property
        have hpA := hm.2.1 p.val hp.1
        have hlevel : ell p.val = i.val := hp.2.symm
        simpa only [hlevel] using hA p.val hpA⟩)
    have hv : v.card = lambda.count i.val := by
      have hm := mem_levelFiber.mp m.property
      dsimp only [v]
      rw [Multiset.card_map, Multiset.card_attach]
      dsimp only [u]
      rw [← Multiset.count_map, hm.2.2]
    ⟨v, hv⟩
  -- Forgetting the subtype at a coordinate recovers the original filter.
  have f_val (m : ↥(levelFiber A r ell lambda)) (i : ↥s) :
      (f m i).val.map Subtype.val = m.val.filter (fun p => i.val = ell p) := by
    simp only [f, Multiset.map_map, Function.comp_apply,
      Multiset.attach_map_val]
  -- The split is injective: any occurring element has its level in `s`, so
  -- its multiplicity is read off from the corresponding filtered multiset.
  have hf : Function.Injective f := by
    intro m n hmn
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro p
    have hm := mem_levelFiber.mp m.property
    have hn := mem_levelFiber.mp n.property
    by_cases hpm : p ∈ m.val
    · have hell : ell p ∈ s := by
        apply hlambda
        rw [← hm.2.2]
        exact Multiset.mem_map.mpr ⟨p, hpm, rfl⟩
      let i : ↥s := ⟨ell p, hell⟩
      have hi := congrFun hmn i
      have hfilters : m.val.filter (fun a => i.val = ell a) =
          n.val.filter (fun a => i.val = ell a) := by
        rw [← f_val m i, ← f_val n i, hi]
      have hc := congrArg (Multiset.count p) hfilters
      have hpred : i.val = ell p := rfl
      rw [Multiset.count_filter_of_pos (p := fun a => i.val = ell a)
          (a := p) (s := m.val) hpred,
        Multiset.count_filter_of_pos (p := fun a => i.val = ell a)
          (a := p) (s := n.val) hpred] at hc
      exact hc
    · by_cases hpn : p ∈ n.val
      · have hell : ell p ∈ s := by
          apply hlambda
          rw [← hn.2.2]
          exact Multiset.mem_map.mpr ⟨p, hpn, rfl⟩
        let i : ↥s := ⟨ell p, hell⟩
        have hi := congrFun hmn i
        have hfilters : m.val.filter (fun a => i.val = ell a) =
            n.val.filter (fun a => i.val = ell a) := by
          rw [← f_val m i, ← f_val n i, hi]
        have hc := congrArg (Multiset.count p) hfilters
        have hpred : i.val = ell p := rfl
        rw [Multiset.count_filter_of_pos (p := fun a => i.val = ell a)
            (a := p) (s := m.val) hpred,
          Multiset.count_filter_of_pos (p := fun a => i.val = ell a)
            (a := p) (s := n.val) hpred] at hc
        exact hc
      · rw [Multiset.count_eq_zero.mpr hpm, Multiset.count_eq_zero.mpr hpn]
  -- Compute the finite product cardinality by stars and bars.
  calc
    (levelFiber A r ell lambda).card =
        Fintype.card ↥(levelFiber A r ell lambda) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (∀ i : ↥s, Sym {p // p ∈ B i.val}
        (lambda.count i.val)) := Fintype.card_le_of_injective f hf
    _ = ∏ i : ↥s, ((B i.val).card + lambda.count i.val - 1).choose
        (lambda.count i.val) := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      rw [Sym.card_sym_eq_choose, Fintype.card_coe]
    _ = ∏ i ∈ s, ((B i).card + lambda.count i - 1).choose
        (lambda.count i) := by
      simpa using Finset.prod_attach s
        (fun i => ((B i).card + lambda.count i - 1).choose (lambda.count i))


/-- The primitive elements available at level `i`, excluding the multiplicity
`m`.  At level one this is `P₁ \ {m}`; at every other positive level the
multiplicity is already absent. -/
noncomputable def levelPrims (S : NS) (i : ℕ) : Finset ℕ :=
  (S.Plevel i).erase S.mult

/-- The paper's profile capacities `b₁ = p₁ - 1` and `bᵢ = pᵢ` for `i ≠ 1`. -/
noncomputable def profileB (S : NS) (i : ℕ) : ℕ :=
  if i = 1 then S.p 1 - 1 else S.p i

/-- Cardinality of the available primitives at a left level. -/
lemma card_levelPrims (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ S.q - 1) :
    (levelPrims S i).card = profileB S i := by
  classical
  by_cases hi : i = 1
  · subst i
    unfold levelPrims profileB
    rw [if_pos rfl, Finset.card_erase_of_mem (mult_mem_Plevel_one S)]
    rfl
  · have hi2 : 2 ≤ i := by omega
    have hnot : S.mult ∉ S.Plevel i := mult_not_mem_Plevel_of_ne_one hi1 hi
    unfold levelPrims profileB
    rw [if_neg hi, Finset.erase_eq_of_notMem hnot]
    rfl

/-- At level one the profile capacity is exactly `α₁`. -/
lemma profileB_one (S : NS) (hq : 2 ≤ S.q) :
    profileB S 1 = S.alpha 1 := by
  unfold profileB
  rw [if_pos rfl, p_one_sub_one_eq_alpha_one S hq]

/-- The finite set `Lambda_{j,r}`: multisets of `r` levels between `1` and
`q-1`, with sum in the primitive-level window for level `j`. -/
noncomputable def levelWindow (S : NS) (j r : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (((Finset.Icc 1 (S.q - 1)).sym r).image
    (fun s : Sym ℕ r => s.toMultiset)).filter
    (fun lambda => j + 1 - r ≤ lambda.sum ∧ lambda.sum ≤ j + r - 1)

/-- Membership in `levelWindow` records its cardinality, support, and window. -/
lemma mem_levelWindow {S : NS} {j r : ℕ} {lambda : Multiset ℕ} :
    lambda ∈ levelWindow S j r ↔
      lambda.card = r ∧ (∀ i ∈ lambda, i ∈ Finset.Icc 1 (S.q - 1)) ∧
        j + 1 - r ≤ lambda.sum ∧ lambda.sum ≤ j + r - 1 := by
  classical
  unfold levelWindow
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hwin⟩
    exact ⟨s.property, fun i hi => Finset.mem_sym_iff.mp hs i hi, hwin⟩
  · rintro ⟨hcard, hsupp, hwin⟩
    exact ⟨⟨Sym.mk lambda hcard, Finset.mem_sym_iff.mpr hsupp, rfl⟩, hwin⟩

/-- The capacity `C(lambda)` attached to one level multiset. -/
noncomputable def capacityWeight (S : NS) (lambda : Multiset ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 (S.q - 1),
    (profileB S i + lambda.count i - 1).choose (lambda.count i)

/-- The full capacity sum at level `j`, with `2 ≤ r ≤ j`. -/
noncomputable def capacityBound (S : NS) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 j, ∑ lambda ∈ levelWindow S j r,
    capacityWeight S lambda

/-- The natural level sum, cast to the integers, is the integer level sum used
by `window_multiset`. -/
lemma cast_levelOf_sum (S : NS) (m : Multiset ℕ) :
    ((m.map (fun p => Paper28Section2.levelOf S p)).sum : ℤ) =
      (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum := by
  have h := sum_map_natCast (m.map (fun p => Paper28Section2.levelOf S p))
  simpa only [Multiset.map_map, Function.comp_apply] using h.symm

/-- The chosen representation has a level multiset in `Lambda_{j,r}`. -/
lemma levelOf_map_mem_levelWindow {S : NS} {j : ℕ} (hjq : j ≤ S.q)
    {x : ℕ} (hx : x ∈ S.Xlevel j) (hxD : x ∈ Paper7.Dset S)
    {m : Multiset ℕ} (hmP : ∀ p ∈ m, p ∈ S.Pleft)
    (hmcard : 2 ≤ m.card) (hmsum : m.sum = x) :
    m.map (fun p => Paper28Section2.levelOf S p) ∈ levelWindow S j m.card := by
  let lambda := m.map (fun p => Paper28Section2.levelOf S p)
  have hwin := window_multiset (S := S) (j := j) hjq hx hxD hmP hmcard hmsum
  have hcard : lambda.card = m.card := Multiset.card_map _ _
  have hsupp : ∀ i ∈ lambda, i ∈ Finset.Icc 1 (S.q - 1) := by
    intro i hi
    rcases Multiset.mem_map.mp hi with ⟨p, hp, rfl⟩
    have hlev := Pleft_mem_Plevel_levelOf (hmP p hp)
    exact Finset.mem_Icc.mpr ⟨hlev.1, hlev.2.1⟩
  have hcast : (lambda.sum : ℤ) =
      (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum := by
    exact cast_levelOf_sum S m
  have hlo : j + 1 - m.card ≤ lambda.sum := by
    have hz : ((j + 1 - m.card : ℕ) : ℤ) ≤ (lambda.sum : ℤ) := by
      rw [Nat.cast_sub (by omega : m.card ≤ j + 1), hcast]
      push_cast
      exact hwin.1
    exact_mod_cast hz
  have hhi : lambda.sum ≤ j + m.card - 1 := by
    have hz : (lambda.sum : ℤ) ≤ ((j + m.card - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j + m.card), hcast]
      push_cast
      exact hwin.2.1
    exact_mod_cast hz
  exact mem_levelWindow.mpr ⟨hcard, hsupp, hlo, hhi⟩

/-- Every left primitive other than `m` is available at its own level. -/
lemma mem_levelPrims_levelOf {S : NS} {p : ℕ}
    (hp : p ∈ leftPrimsNoM S) :
    p ∈ levelPrims S (Paper28Section2.levelOf S p) := by
  rcases Finset.mem_erase.mp hp with ⟨hne, hPleft⟩
  have hlev := Pleft_mem_Plevel_levelOf hPleft
  exact Finset.mem_erase.mpr ⟨hne, hlev.2.2⟩

/-- Fiber bound specialized to the profile capacities of a numerical
semigroup. -/
lemma card_levelFiber_le_capacityWeight (S : NS) (r : ℕ)
    {lambda : Multiset ℕ} (hlambda : ∀ i ∈ lambda, i ∈ Finset.Icc 1 (S.q - 1)) :
    (levelFiber (leftPrimsNoM S) r (fun p => Paper28Section2.levelOf S p)
      lambda).card ≤ capacityWeight S lambda := by
  classical
  calc
    (levelFiber (leftPrimsNoM S) r (fun p => Paper28Section2.levelOf S p)
        lambda).card ≤
      ∏ i ∈ Finset.Icc 1 (S.q - 1),
        ((levelPrims S i).card + lambda.count i - 1).choose
          (lambda.count i) :=
      card_levelFiber_le (leftPrimsNoM S) r
        (fun p => Paper28Section2.levelOf S p) lambda
        (Finset.Icc 1 (S.q - 1)) (levelPrims S) hlambda
        (fun _ hp => mem_levelPrims_levelOf hp)
    _ = capacityWeight S lambda := by
      unfold capacityWeight
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      rw [card_levelPrims S hi'.1 hi'.2]

/-- **Capacity form of the decomposable-level count.**  Choosing one
left-primitive representation for each decomposable Apéry element gives an
injection into the windowed representation fibers. -/
lemma decompAt_card_le_capacity (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    (decompAt S j).card ≤ capacityBound S j := by
  classical
  let ell : ℕ → ℕ := fun p => Paper28Section2.levelOf S p
  -- The finite union of all representation fibers in the window.
  let F : Finset (Multiset ℕ) := (Finset.Icc 2 j).biUnion (fun r =>
    (levelWindow S j r).biUnion (fun lambda =>
      levelFiber (leftPrimsNoM S) r ell lambda))
  -- Every decomposable element has a representation in this union.
  have hrep : ∀ x ∈ decompAt S j, ∃ m : Multiset ℕ,
      m.sum = x ∧ m ∈ F := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxnotprim⟩
    have hxap : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
    have hxS : x ∈ S := (S.mem_apery.mp hxap).1
    have hxpos : 0 < x := Xlevel_pos_of_one_le (by omega) hxX
    have hxD : x ∈ Paper7.Dset S :=
      (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mpr
        (fun hp => hxnotprim ((S.mem_primitives).mpr hp))
    obtain ⟨m, hmP, hmcard, hmsum⟩ := exists_left_primitive_multiset hxap hxD
    have hmPleft : ∀ p ∈ m, p ∈ S.Pleft := fun p hp => (hmP p hp).1
    have hwin := window_multiset (S := S) (j := j) hjq hxX hxD
      hmPleft hmcard hmsum
    have hlambda := levelOf_map_mem_levelWindow hjq hxX hxD hmPleft hmcard hmsum
    have hmA : ∀ p ∈ m, p ∈ leftPrimsNoM S := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨(hmP p hp).2, (hmP p hp).1⟩
    refine ⟨m, hmsum, ?_⟩
    dsimp only [F]
    rw [Finset.mem_biUnion]
    refine ⟨m.card, Finset.mem_Icc.mpr ⟨hmcard, hwin.2.2⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨m.map ell, hlambda, ?_⟩
    exact mem_levelFiber.mpr ⟨rfl, hmA, rfl⟩
  -- Choose one representation for each element.
  let rep : ℕ → Multiset ℕ := fun x =>
    if hx : x ∈ decompAt S j then Classical.choose (hrep x hx) else 0
  have hrep_spec (x : ℕ) (hx : x ∈ decompAt S j) :
      (rep x).sum = x ∧ rep x ∈ F := by
    dsimp only [rep]
    rw [dif_pos hx]
    exact Classical.choose_spec (hrep x hx)
  have hmaps : Set.MapsTo rep (↑(decompAt S j) : Set ℕ)
      (↑F : Set (Multiset ℕ)) := by
    intro x hx
    have hx' : x ∈ decompAt S j := by simpa using hx
    exact (hrep_spec x hx').2
  have hinj : (↑(decompAt S j) : Set ℕ).InjOn rep := by
    intro x hx y hy hxy
    have hx' : x ∈ decompAt S j := by simpa using hx
    have hy' : y ∈ decompAt S j := by simpa using hy
    rw [← (hrep_spec x hx').1, ← (hrep_spec y hy').1, hxy]
  -- Bound the union cardinally, then each fiber by stars and bars.
  calc
    (decompAt S j).card ≤ F.card := Finset.card_le_card_of_injOn rep hmaps hinj
    _ ≤ ∑ r ∈ Finset.Icc 2 j,
        ((levelWindow S j r).biUnion (fun lambda =>
          levelFiber (leftPrimsNoM S) r ell lambda)).card := by
      dsimp only [F]
      exact Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.Icc 2 j, ∑ lambda ∈ levelWindow S j r,
        (levelFiber (leftPrimsNoM S) r ell lambda).card := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.card_biUnion_le
    _ ≤ capacityBound S j := by
      unfold capacityBound
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro lambda hlambda
      apply card_levelFiber_le_capacityWeight
      exact (mem_levelWindow.mp hlambda).2.1

/-- **Lemma `lem:capacity` (Paper 9).**  For `2 ≤ j ≤ q-1`,
`αⱼ-pⱼ` is at most the sum of `C(lambda)` over `Lambda_{j,r}`, `2 ≤ r ≤ j`;
at the top level the same sum bounds `α_q`. -/
theorem lem_capacity (S : NS) (hq : 2 ≤ S.q) :
    (∀ j, 2 ≤ j → j ≤ S.q - 1 → S.alpha j - S.p j ≤ capacityBound S j) ∧
      S.alpha S.q ≤ capacityBound S S.q := by
  constructor
  · intro j hj2 hjq1
    have hjq : j ≤ S.q := by omega
    have hcard := decompAt_card_le_capacity S hq hj2 hjq
    have heta := eta_eq_card_decomp S hj2 hjq
    unfold eta at heta
    rw [if_neg (by omega : j ≠ S.q)] at heta
    rw [heta]
    exact hcard
  · have hcard := decompAt_card_le_capacity S hq (by omega : 2 ≤ S.q)
      (le_refl S.q)
    rw [Paper7.alpha_q_eq_XqMinusP_card S]
    exact hcard


/-- Interior-level form of `lem:capacity`, for direct rewriting in later
profile arguments. -/
theorem lem_capacity_interior (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) :
    S.alpha j - S.p j ≤ capacityBound S j :=
  (lem_capacity S hq).1 j hj2 hjq

/-- Top-level form of `lem:capacity`. -/
theorem lem_capacity_top (S : NS) (hq : 2 ≤ S.q) :
    S.alpha S.q ≤ capacityBound S S.q :=
  (lem_capacity S hq).2

end Paper9
end NumericalSemigroup
