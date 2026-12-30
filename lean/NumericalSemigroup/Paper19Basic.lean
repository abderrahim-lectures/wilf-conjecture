import NumericalSemigroup.Section5

/-!
# Graph-type identity and Apéry-poset structure

Machine-checked Lean 4 formalization of results of the graph/type direction
(`results/graph-type.md`):
* pseudo-Frobenius numbers `PF(S)` and type `t(S)`;
* the Apéry poset `Q(S)` on `Ap(S,m) \ {0}`;
* Eliahou's loopy graph vertex set `V(G(S))`;
* Theorem 1: `V(G(S)) = Ap(S,m) \ ({0} ∪ Max Q(S))`, hence
  `|V(G(S))| = m - 1 - t(S)`;
* Corollary: `V(G) = ∅ ↔ t = m - 1 ↔ e = m`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

open Section5

variable {S : NS}

/-! ## Pseudo-Frobenius numbers and type -/

/-- Pseudo-Frobenius numbers: gaps `f` with `f + s ∈ S` for every `s ∈ S*`. -/
def IsPF (S : NS) (f : ℕ) : Prop :=
  f ∉ S ∧ ∀ s : ℕ, s ∈ S → 0 < s → f + s ∈ S

lemma isPF_lt_conductor {f : ℕ} (hf : S.IsPF f) : f < S.conductor := by
  by_contra h
  exact hf.1 (S.mem_of_conductor_le (Nat.le_of_not_gt h))

noncomputable def PF (S : NS) : Finset ℕ := by
  classical
  exact (Finset.range S.conductor).filter (fun f => S.IsPF f)

lemma mem_PF {f : ℕ} : f ∈ S.PF ↔ S.IsPF f := by
  classical
  unfold PF
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (isPF_lt_conductor h), h⟩

/-- The type `t(S) = |PF(S)|`. -/
noncomputable def type (S : NS) : ℕ := S.PF.card

/-! ## The Apéry poset `Q(S)` -/

/-- Strict order of the Apéry poset `Q(S)` on `Ap(S,m) \ {0}`:
`x ≺ y` iff `x, y ∈ Ap`, `x < y`, and `y - x ∈ S`. -/
def AperyLt (S : NS) (x y : ℕ) : Prop :=
  x ∈ S.apery ∧ y ∈ S.apery ∧ x ≠ 0 ∧ y ≠ 0 ∧ x < y ∧ y - x ∈ S

/-- Maximal elements of `Q(S)` (within `Ap(S,m) \ {0}`). -/
def IsAperyMax (S : NS) (x : ℕ) : Prop :=
  x ∈ S.apery ∧ x ≠ 0 ∧ ∀ y : ℕ, ¬ AperyLt S x y

/-- Minimal elements of `Q(S)` (within `Ap(S,m) \ {0}`). -/
def IsAperyMin (S : NS) (x : ℕ) : Prop :=
  x ∈ S.apery ∧ x ≠ 0 ∧ ∀ y : ℕ, ¬ AperyLt S y x

noncomputable def MaxApery (S : NS) : Finset ℕ := by
  classical
  exact S.apery.filter (fun x => x ≠ 0 ∧ ∀ y : ℕ, ¬ AperyLt S x y)

lemma mem_MaxApery {x : ℕ} :
    x ∈ S.MaxApery ↔ S.IsAperyMax x := by
  classical
  simp only [MaxApery, IsAperyMax, Finset.mem_filter]

/-- Lemma 13 of Eliahou 2020: a summand of an Apéry element is Apéry. -/
lemma mem_apery_of_add_eq {x y z : ℕ} (hx : x ∈ S.apery) (hy : y ∈ S) (hz : z ∈ S)
    (hz0 : 0 < z) (h : x = y + z) : y ∈ S.apery := by
  have hx' : S.IsApery x := (S.mem_apery).1 hx
  have hxmem : x ∈ S := hx'.1
  have hxpos : 0 < x := by omega
  have hxge : S.mult ≤ x := S.mult_le hxmem hxpos
  refine (S.mem_apery).2 ⟨hy, ?_⟩
  by_cases hlt : y < S.mult
  · exact Or.inl hlt
  · apply Or.inr
    intro hsub
    have hxm : x - S.mult = (y - S.mult) + z := by omega
    have hmem : x - S.mult ∈ S := by
      rw [hxm]
      exact S.add_mem hsub hz
    rcases hx'.2 with hlt' | hnot
    · omega
    · exact hnot hmem

/-! ## Eliahou's graph vertex set -/

/-- `x` is a vertex of Eliahou's loopy graph `G(S)`:
`x ∈ Ap(S,m)\{0}` and `x + y ∈ Ap(S,m)\{0}` for some `y ∈ Ap(S,m)\{0}`. -/
def IsGraphVertex (S : NS) (x : ℕ) : Prop :=
  x ∈ S.apery ∧ x ≠ 0 ∧
    ∃ y : ℕ, y ∈ S.apery ∧ y ≠ 0 ∧ x + y ∈ S.apery ∧ x + y ≠ 0

noncomputable def graphVerts (S : NS) : Finset ℕ := by
  classical
  exact S.apery.filter (fun x => x ≠ 0 ∧
    ∃ y : ℕ, y ∈ S.apery ∧ y ≠ 0 ∧ x + y ∈ S.apery ∧ x + y ≠ 0)

lemma mem_graphVerts {x : ℕ} : x ∈ S.graphVerts ↔ S.IsGraphVertex x := by
  classical
  simp only [graphVerts, IsGraphVertex, Finset.mem_filter]

/-! ## Theorem 1: the graph–type identity -/

/-- Theorem 1 (m1): `V(G(S)) = Ap(S,m) \ ({0} ∪ Max Q(S))`. -/
theorem isGraphVertex_iff_not_isAperyMax {x : ℕ} :
    S.IsGraphVertex x ↔ x ∈ S.apery ∧ x ≠ 0 ∧ ¬ S.IsAperyMax x := by
  constructor
  · rintro ⟨hx, hne, y, hy, hyne, hxy, hxyne⟩
    refine ⟨hx, hne, ?_⟩
    intro hmax
    have hsub : x + y - x = y := by omega
    exact hmax.2.2 (x + y) ⟨hx, hxy, hne, by omega, by omega, by rw [hsub]; exact ((S.mem_apery).1 hy).1⟩
  · rintro ⟨hx, hne, hnotmax⟩
    classical
    -- there exists `y` with `x ≺ y`
    have hex : ∃ y : ℕ, S.AperyLt x y := by
      by_contra h
      exact hnotmax ⟨hx, hne, fun y hy => h ⟨y, hy⟩⟩
    let y := Nat.find hex
    have hy : S.AperyLt x y := Nat.find_spec hex
    have hymin : ∀ z < y, ¬ S.AperyLt x z := by
      intro z hz
      have hz' : z < Nat.find hex := hz
      exact Nat.find_min hex hz'
    rcases hy with ⟨hxX, hyX, hxne', hyne', hxy, hsub⟩
    set s := y - x with hsdef
    have hsS : s ∈ S := hsub
    have hs_pos : 0 < s := by omega
    have hxs : x + s = y := by omega
    -- `s ≠ m`
    have hs_ne_m : s ≠ S.mult := by
      intro hsm
      have hyge : S.mult ≤ y := by omega
      have hxm : y - S.mult = x := by omega
      have hy' : S.IsApery y := (S.mem_apery).1 hyX
      have hxS : x ∈ S := ((S.mem_apery).1 hxX).1
      rcases hy'.2 with hlt | hnot
      · omega
      · exact hnot (by rw [hxm]; exact hxS)
    -- `s` is primitive
    have hs_prim : S.IsPrimitive s := by
      refine ⟨hsS, hs_pos, ?_⟩
      intro u v hu hv hu0 hv0 hsum
      -- `x + u ∈ Ap`
      have hxuS : x + u ∈ S := by
        have hxS : x ∈ S := ((S.mem_apery).1 hxX).1
        exact S.add_mem hxS hu
      have hxuX : x + u ∈ S.apery := by
        refine (S.mem_apery).2 ⟨hxuS, ?_⟩
        by_cases hlt : x + u < S.mult
        · exact Or.inl hlt
        · apply Or.inr
          intro hsubm
          have hym : y - S.mult = (x + u - S.mult) + v := by omega
          have hmem : y - S.mult ∈ S := by
            rw [hym]
            exact S.add_mem hsubm hv
          have hy' : S.IsApery y := (S.mem_apery).1 hyX
          have hyge : S.mult ≤ y := by
            have hxS : x ∈ S := ((S.mem_apery).1 hxX).1
            have := S.mult_le (S.add_mem (S.add_mem hxS hu) hv) (by omega)
            omega
          rcases hy'.2 with hlt' | hnot
          · omega
          · exact hnot hmem
      have hlt2 : x + u < y := by omega
      exact hymin (x + u) hlt2 ⟨hxX, hxuX, hne, by omega, by omega, by simpa using hu⟩
    -- `s ∈ Ap`
    have hsX : s ∈ S.apery := by
      refine (S.mem_apery).2 ⟨hsS, ?_⟩
      by_cases hlt : s < S.mult
      · exact Or.inl hlt
      · apply Or.inr
        intro hsubm
        have hxm : y - S.mult = x + (s - S.mult) := by omega
        have hmem : y - S.mult ∈ S := by
          rw [hxm]
          have hxS : x ∈ S := ((S.mem_apery).1 hxX).1
          exact S.add_mem hxS hsubm
        have hy' : S.IsApery y := (S.mem_apery).1 hyX
        have hyge : S.mult ≤ y := by
          have hxS : x ∈ S := ((S.mem_apery).1 hxX).1
          have := S.mult_le (S.add_mem hxS hsS) (by omega)
          omega
        rcases hy'.2 with hlt' | hnot
        · omega
        · exact hnot hmem
    refine ⟨hx, hne, s, hsX, by omega, ?_, by omega⟩
    rw [hxs]
    exact hyX

/-- Maximal Apéry elements are exactly `f + m` with `f` pseudo-Frobenius. -/
lemma isAperyMax_add_mult {f : ℕ} (hf : S.IsPF f) : S.IsAperyMax (f + S.mult) := by
  have hfmS : f + S.mult ∈ S := hf.2 S.mult S.mult_mem S.mult_pos
  have hX : f + S.mult ∈ S.apery := by
    refine (S.mem_apery).2 ⟨hfmS, Or.inr ?_⟩
    have hsub : f + S.mult - S.mult = f := by omega
    rw [hsub]
    exact hf.1
  refine ⟨hX, ?_, ?_⟩
  · have := S.mult_pos; omega
  · intro y hlt
    rcases hlt with ⟨_, hyX, _, hyne, hygt, hysub⟩
    set s := y - (f + S.mult) with hsdef
    have hs_pos : 0 < s := by omega
    have hsS : s ∈ S := hysub
    have hfs : f + s ∈ S := hf.2 s hsS hs_pos
    have hym : y - S.mult = f + s := by omega
    have hy' : S.IsApery y := (S.mem_apery).1 hyX
    rcases hy'.2 with hltm | hnot
    · omega
    · exact hnot (by rw [hym]; exact hfs)

/-- Conversely, a maximal Apéry element minus `m` is pseudo-Frobenius. -/
lemma isPF_sub_mult_of_isAperyMax {x : ℕ} (hx : S.IsAperyMax x) :
    S.IsPF (x - S.mult) := by
  have hxX : x ∈ S.apery := hx.1
  have hxne : x ≠ 0 := hx.2.1
  have hxmem : x ∈ S := ((S.mem_apery).1 hxX).1
  have hxpos : 0 < x := by omega
  have hxge : S.mult ≤ x := S.mult_le hxmem hxpos
  have hnot : x - S.mult ∉ S := by
    rcases ((S.mem_apery).1 hxX).2 with hlt | hnot
    · omega
    · exact hnot
  refine ⟨hnot, ?_⟩
  intro s hsS hs_pos
  by_contra hns
  have hxsS : x + s ∈ S := S.add_mem hxmem hsS
  have hxsX : x + s ∈ S.apery := by
    refine (S.mem_apery).2 ⟨hxsS, Or.inr ?_⟩
    have hsub : x + s - S.mult = (x - S.mult) + s := by omega
    rw [hsub]
    exact hns
  exact hx.2.2 (x + s) ⟨hxX, hxsX, hxne, by omega, by omega, by simpa using hsS⟩

lemma image_add_mult_PF_eq_maxApery :
    S.PF.image (fun f => f + S.mult) = S.MaxApery := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    exact (mem_MaxApery).2 (isAperyMax_add_mult ((S.mem_PF).1 hf))
  · intro hx
    have hmax := (mem_MaxApery).1 hx
    have hxmem : x ∈ S := ((S.mem_apery).1 hmax.1).1
    have hxpos : 0 < x := by
      by_contra h
      have : x = 0 := by omega
      exact hmax.2.1 this
    have hxge : S.mult ≤ x := S.mult_le hxmem hxpos
    refine Finset.mem_image.mpr ⟨x - S.mult, ?_, by omega⟩
    exact (S.mem_PF).2 (isPF_sub_mult_of_isAperyMax hmax)

lemma card_maxApery : S.MaxApery.card = S.type := by
  classical
  rw [← image_add_mult_PF_eq_maxApery]
  rw [Finset.card_image_of_injective]
  · rfl
  · intro a b h
    have h' : a + S.mult = b + S.mult := h
    omega

/-- Theorem 1 (m1), cardinal form: `|V(G(S))| = m - 1 - t(S)`. -/
theorem card_graphVerts : S.graphVerts.card = S.mult - 1 - S.type := by
  classical
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsub : S.MaxApery ⊆ S.apery.erase 0 := by
    intro x hx
    have hmax := (mem_MaxApery).1 hx
    exact Finset.mem_erase.mpr ⟨hmax.2.1, hmax.1⟩
  have hset : S.graphVerts = S.apery.erase 0 \ S.MaxApery := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, mem_graphVerts]
    constructor
    · intro hx
      have h := isGraphVertex_iff_not_isAperyMax.1 hx
      exact ⟨⟨h.2.1, h.1⟩, fun hmem => h.2.2 ((mem_MaxApery).1 hmem)⟩
    · rintro ⟨⟨hne, hx⟩, hnotmax⟩
      exact isGraphVertex_iff_not_isAperyMax.2 ⟨hx, hne,
        fun hmax => hnotmax ((mem_MaxApery).2 hmax)⟩
  rw [hset, Finset.card_sdiff_of_subset hsub]
  have herase : (S.apery.erase 0).card = S.mult - 1 := by
    rw [Finset.card_erase_of_mem h0, S.apery_card]
  rw [herase, card_maxApery]

/-! ## Basic facts about the multiplicity and minimal generators -/

lemma mult_not_mem_apery : S.mult ∉ S.apery := by
  intro h
  have h' : S.IsApery S.mult := (S.mem_apery).1 h
  rcases h'.2 with hlt | hnot
  · exact Nat.lt_irrefl _ hlt
  · apply hnot
    have : S.mult - S.mult = 0 := Nat.sub_self _
    rw [this]
    exact S.zero_mem

lemma mult_mem_primitives : S.mult ∈ S.primitives := by
  refine (S.mem_primitives).2 ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hy0 hz0 h
  have hy' := S.mult_le hy hy0
  have hz' := S.mult_le hz hz0
  omega

lemma primitive_mem_apery {x : ℕ} (hx : S.IsPrimitive x) (hne : x ≠ S.mult) :
    x ∈ S.apery := by
  refine (S.mem_apery).2 ⟨hx.1, ?_⟩
  by_cases hlt : x < S.mult
  · exact Or.inl hlt
  · apply Or.inr
    have hmle : S.mult ≤ x := Nat.le_of_not_gt hlt
    intro hsub
    have hpos : 0 < x - S.mult := by
      by_contra h0
      have h0' : x - S.mult = 0 := by omega
      exact hne (by omega)
    exact hx.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos (by omega)

/-- Proposition 8(1): the minimal elements of `Q(S)` are `P \ {m}`. -/
theorem isAperyMin_iff_primitive {x : ℕ} :
    S.IsAperyMin x ↔ S.IsPrimitive x ∧ x ≠ S.mult := by
  constructor
  · rintro ⟨hxX, hxne, hmin⟩
    have hxmem : x ∈ S := ((S.mem_apery).1 hxX).1
    have hxpos : 0 < x := by
      by_contra h
      exact hxne (by omega)
    refine ⟨⟨hxmem, hxpos, ?_⟩, ?_⟩
    · intro y z hy hz hy0 hz0 hsum
      have hyX : y ∈ S.apery := S.mem_apery_of_add_eq hxX hy hz hz0 hsum
      have hxy : x - y = z := by omega
      exact hmin y ⟨hyX, hxX, by omega, hxne, by omega, by rw [hxy]; exact hz⟩
    · intro hxm
      rw [hxm] at hxX
      exact mult_not_mem_apery hxX
  · rintro ⟨hprim, hne⟩
    have hxX : x ∈ S.apery := primitive_mem_apery hprim hne
    refine ⟨hxX, ?_, ?_⟩
    · exact hprim.2.1.ne'
    · intro y hlt
      rcases hlt with ⟨hyX, hxX', hyne, hxne, hylt, hsub⟩
      have hyS : y ∈ S := ((S.mem_apery).1 hyX).1
      have hypos : 0 < y := by
        by_contra h
        exact hyne (by omega)
      have hsubpos : 0 < x - y := by omega
      exact hprim.2.2 y (x - y) hyS hsub hypos hsubpos (by omega)

/-- `t(S) ≤ m - 1`. -/
theorem type_le : S.type ≤ S.mult - 1 := by
  classical
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsub : S.MaxApery ⊆ S.apery.erase 0 := by
    intro x hx
    have hmax := (mem_MaxApery).1 hx
    exact Finset.mem_erase.mpr ⟨hmax.2.1, hmax.1⟩
  have hle := Finset.card_le_card hsub
  rw [card_maxApery, Finset.card_erase_of_mem h0, S.apery_card] at hle
  exact hle

/-- Proposition 8(4): `t(S) = m - 1 ↔ e(S) = m` (maximal embedding dimension). -/
theorem type_eq_mult_sub_one_iff :
    S.type = S.mult - 1 ↔ S.embeddingDim = S.mult := by
  classical
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsub : S.MaxApery ⊆ S.apery.erase 0 := by
    intro x hx
    have hmax := (mem_MaxApery).1 hx
    exact Finset.mem_erase.mpr ⟨hmax.2.1, hmax.1⟩
  have herase : (S.apery.erase 0).card = S.mult - 1 := by
    rw [Finset.card_erase_of_mem h0, S.apery_card]
  have hcard : S.MaxApery.card = S.type := card_maxApery
  have hprim_sub : S.primitives.erase S.mult ⊆ S.apery.erase 0 := by
    intro x hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hxne, hxprim⟩ := hx
    rw [Finset.mem_erase]
    have hxp : S.IsPrimitive x := (S.mem_primitives).1 hxprim
    exact ⟨hxp.2.1.ne', primitive_mem_apery hxp hxne⟩
  have heraseP : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    rw [Finset.card_erase_of_mem S.mult_mem_primitives]
    rfl
  constructor
  · intro htype
    have heq : S.MaxApery = S.apery.erase 0 := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard, herase, htype]
    have hsubP : S.apery.erase 0 ⊆ S.primitives.erase S.mult := by
      intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨hx0, hxX⟩ := hx
      have hxmax : x ∈ S.MaxApery := by rw [heq]; exact Finset.mem_erase.mpr ⟨hx0, hxX⟩
      have hxmem : x ∈ S := ((S.mem_apery).1 hxX).1
      have hxpos : 0 < x := by
        by_contra h
        exact hx0 (by omega)
      have hxprim : S.IsPrimitive x := by
        refine ⟨hxmem, hxpos, ?_⟩
        intro y z hy hz hy0 hz0 hsum
        have hyX : y ∈ S.apery := S.mem_apery_of_add_eq hxX hy hz hz0 hsum
        have hy0ne : y ≠ 0 := by omega
        have hxy : x - y = z := by omega
        have hlt : S.AperyLt y x := ⟨hyX, hxX, hy0ne, hx0, by omega, by rw [hxy]; exact hz⟩
        have hyMax : y ∈ S.MaxApery := by
          rw [heq]
          exact Finset.mem_erase.mpr ⟨hy0ne, hyX⟩
        exact ((mem_MaxApery).1 hyMax).2.2 x hlt
      rw [Finset.mem_erase]
      refine ⟨?_, (S.mem_primitives).2 hxprim⟩
      intro hxm
      rw [hxm] at hxX
      exact mult_not_mem_apery hxX
    have hcardP : (S.primitives.erase S.mult).card = (S.apery.erase 0).card := by
      rw [Finset.Subset.antisymm hsubP hprim_sub]
    rw [heraseP, herase] at hcardP
    have hepos : 1 ≤ S.embeddingDim :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩)
    have hmpos : 1 ≤ S.mult := S.mult_pos
    omega
  · intro he
    have hcardP : (S.primitives.erase S.mult).card = (S.apery.erase 0).card := by
      rw [heraseP, herase]
      rw [he]
    have heqP : S.primitives.erase S.mult = S.apery.erase 0 := by
      apply Finset.eq_of_subset_of_card_le hprim_sub
      rw [hcardP]
    have hsubMax : S.apery.erase 0 ⊆ S.MaxApery := by
      intro x hx
      have hxP : x ∈ S.primitives.erase S.mult := by rw [heqP]; exact hx
      rw [Finset.mem_erase] at hx hxP
      obtain ⟨hx0, hxX⟩ := hx
      obtain ⟨hxne, hxprim⟩ := hxP
      refine (mem_MaxApery).2 ⟨hxX, hx0, ?_⟩
      intro y hlt
      rcases hlt with ⟨hxX', hyX', hyne, hxne', hylt, hsub⟩
      have hyP : y ∈ S.primitives.erase S.mult := by
        rw [heqP]
        exact Finset.mem_erase.mpr ⟨hxne', hyX'⟩
      have hyprim : S.IsPrimitive y := (S.mem_primitives).1 (Finset.mem_erase.mp hyP).2
      have hyS : y ∈ S := ((S.mem_apery).1 hyX').1
      have hxS : x ∈ S := ((S.mem_apery).1 hxX).1
      have hxpos : 0 < x := by
        by_contra h
        exact hx0 (by omega)
      have hsubpos : 0 < y - x := by omega
      exact hyprim.2.2 x (y - x) hxS hsub hxpos hsubpos (by omega)
    have heq : S.MaxApery = S.apery.erase 0 :=
      Finset.Subset.antisymm hsub hsubMax
    rw [← hcard, heq, herase]

/-- Corollary: `V(G(S)) = ∅ ↔ t(S) = m - 1 ↔ e(S) = m`. -/
theorem graphVerts_eq_empty_iff :
    S.graphVerts = ∅ ↔ S.type = S.mult - 1 := by
  rw [← Finset.card_eq_zero, card_graphVerts]
  have hle := type_le (S := S)
  omega

theorem graphVerts_eq_empty_iff_embeddingDim :
    S.graphVerts = ∅ ↔ S.embeddingDim = S.mult := by
  rw [graphVerts_eq_empty_iff, type_eq_mult_sub_one_iff]

/-- Proposition 8(2): the top level `X_q` consists of maximal Apéry elements. -/
theorem Xlevel_q_subset_MaxApery {x : ℕ} (hx : x ∈ S.Xlevel S.q) :
    x ∈ S.MaxApery := by
  have hxX : x ∈ S.apery := ((S.mem_Xlevel).1 hx).1
  have hlev : S.inLevel S.q x := ((S.mem_Xlevel).1 hx).2
  have hxc : S.conductor ≤ x := ((S.inLevel_q_iff).1 hlev).1
  have hxne : x ≠ 0 := by
    have := S.conductor_pos
    omega
  refine (mem_MaxApery).2 ⟨hxX, hxne, ?_⟩
  intro y hlt
  rcases hlt with ⟨_, hyX, _, _, hxy, hsub⟩
  have hspos : 0 < y - x := by omega
  have hsge : S.mult ≤ y - x := S.mult_le hsub hspos
  have hyge : x + S.mult ≤ y := by omega
  have hymax : y ≤ S.frob + S.mult := S.apery_le_frob_add_mult hyX
  have hcdef : S.conductor = S.frob + 1 := rfl
  omega


/-! ## Top-run decomposition and the sharp offset inequality -/

lemma zero_mem_L : (0 : ℕ) ∈ S.L := by
  rw [S.mem_L]
  exact ⟨S.zero_mem, S.conductor_pos⟩

/-- `ℓ = max L`. -/
noncomputable def maxL (S : NS) : ℕ := S.L.max' ⟨0, zero_mem_L⟩

lemma maxL_mem_L : S.maxL ∈ S.L := Finset.max'_mem _ _

lemma le_maxL {x : ℕ} (hx : x ∈ S.L) : x ≤ S.maxL := Finset.le_max' _ _ hx

lemma maxL_mem_S : S.maxL ∈ S := ((S.mem_L).1 S.maxL_mem_L).1

lemma maxL_lt_conductor : S.maxL < S.conductor := ((S.mem_L).1 S.maxL_mem_L).2

lemma maxL_le_frob : S.maxL ≤ S.frob := by
  have hcdef : S.conductor = S.frob + 1 := rfl
  have := S.maxL_lt_conductor
  omega

/-- `K = F - ℓ`. -/
noncomputable def Ktop (S : NS) : ℕ := S.frob - S.maxL

/-- Proposition 9(1): `m ≥ K + 1`. -/
lemma Ktop_succ_le_mult : S.Ktop + 1 ≤ S.mult := by
  have hℓm : S.maxL + S.mult ∈ S := S.add_mem S.maxL_mem_S S.mult_mem
  have hnotL : S.maxL + S.mult ∉ S.L := by
    intro h
    have h1 := S.le_maxL h
    have h2 := S.mult_pos
    omega
  have hge : S.conductor ≤ S.maxL + S.mult := by
    by_contra h
    exact hnotL ((S.mem_L).2 ⟨hℓm, Nat.lt_of_not_ge h⟩)
  have hcdef : S.conductor = S.frob + 1 := rfl
  have hle : S.maxL ≤ S.frob := S.maxL_le_frob
  unfold Ktop
  omega

/-- Proposition 9(1): the top run `[ℓ+1, F]` consists of pseudo-Frobenius numbers. -/
lemma topRun_subset_PF {x : ℕ} (hx1 : S.maxL < x) (hx2 : x ≤ S.frob) :
    x ∈ S.PF := by
  rw [S.mem_PF]
  have hxS : x ∉ S := by
    intro hmem
    have hxL : x ∈ S.L := by
      rw [S.mem_L]
      refine ⟨hmem, ?_⟩
      have hcdef : S.conductor = S.frob + 1 := rfl
      omega
    have := S.le_maxL hxL
    omega
  refine ⟨hxS, ?_⟩
  intro s hs hs0
  have hsge : S.mult ≤ s := S.mult_le hs hs0
  have hK := S.Ktop_succ_le_mult
  have hcdef : S.conductor = S.frob + 1 := rfl
  have hKdef : S.Ktop = S.frob - S.maxL := rfl
  apply S.mem_of_conductor_le
  omega

/-- Proposition 9(2): `PF = {f < ℓ} ∪ [ℓ+1, F]`. -/
lemma PF_eq_lower_union_Icc :
    S.PF = S.PF.filter (fun f => f < S.maxL) ∪ Finset.Icc (S.maxL + 1) S.frob := by
  ext f
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hf
    have hf' := (S.mem_PF).1 hf
    have hfc : f < S.conductor := isPF_lt_conductor hf'
    have hfnotS : f ∉ S := hf'.1
    have hfne : f ≠ S.maxL := by
      intro h
      exact hfnotS (h ▸ S.maxL_mem_S)
    have hcdef : S.conductor = S.frob + 1 := rfl
    by_cases hlt : f < S.maxL
    · exact Or.inl ⟨hf, hlt⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hf, _⟩ | ⟨h1, h2⟩)
    · exact hf
    · exact S.topRun_subset_PF h1 h2

lemma card_Icc_topRun : (Finset.Icc (S.maxL + 1) S.frob).card = S.Ktop := by
  rw [Nat.card_Icc]
  have hle : S.maxL ≤ S.frob := S.maxL_le_frob
  unfold Ktop
  omega

/-- `s = t - K`, the number of pseudo-Frobenius numbers below `ℓ`. -/
noncomputable def slow (S : NS) : ℕ := (S.PF.filter (fun f => f < S.maxL)).card

lemma type_eq_slow_add_Ktop : S.type = S.slow + S.Ktop := by
  have h := S.PF_eq_lower_union_Icc
  have hdisj : Disjoint (S.PF.filter (fun f => f < S.maxL)) (Finset.Icc (S.maxL + 1) S.frob) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_Icc] at h2
    omega
  have hc := congrArg Finset.card h
  rw [Finset.card_union_of_disjoint hdisj, card_Icc_topRun] at hc
  unfold type slow
  omega

/-- `λ_S(f) = |S ∩ [0,f]| = |L ∩ [0,f]|` for `f` a gap below `c`. -/
noncomputable def lam (S : NS) (f : ℕ) : ℕ := (S.L.filter (fun x => x ≤ f)).card

lemma lam_le_cardL (f : ℕ) : S.lam f ≤ S.L.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma lam_eq_cardL_of_maxL_lt {f : ℕ} (h : S.maxL < f) : S.lam f = S.L.card := by
  unfold lam
  have : S.L.filter (fun x => x ≤ f) = S.L := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro hx; exact hx.1
    · intro hx
      exact ⟨hx, le_trans (S.le_maxL hx) (le_of_lt h)⟩
  rw [this]

lemma lam_le_cardL_sub_one_of_lt {f : ℕ} (h : f < S.maxL) :
    S.lam f ≤ S.L.card - 1 := by
  unfold lam
  have hsub : S.L.filter (fun x => x ≤ f) ⊂ S.L := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : S.maxL ∈ S.L.filter (fun x => x ≤ f) := by
      rw [heq]
      exact S.maxL_mem_L
    rw [Finset.mem_filter] at hmem
    omega
  have hlt := Finset.card_lt_card hsub
  omega

/-- For `q ≥ 2`, `P_q ⊆ X_q`, hence `|X_q| = p_q + α_q`. -/
lemma Plevel_q_eq_Xlevel_q_filter (hq2 : 2 ≤ S.q) :
    S.Plevel S.q = (S.Xlevel S.q).filter (fun x => x ∈ S.primitives) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx
    have hx' := (S.mem_Plevel).1 hx
    obtain ⟨hxS, hxlev, hxprim⟩ := hx'
    have hxc : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxlev).1
    have hxne : x ≠ S.mult := by
      have h1 : S.conductor ≤ x := hxc
      have h2 : S.mult < S.conductor := by
        have hq := hq2
        -- c = q m - ρ ≥ 2m - (m-1) = m+1
        have hρ := S.rho_lt_mult
        have hch := S.conductor_eq_q_mul_sub_rho
        -- prove m < c directly
        have hcpos : S.conductor = S.q * S.mult - S.rho := hch
        have hmul : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
        omega
      omega
    have hxprim' : S.IsPrimitive x := (S.mem_primitives).1 hxprim
    have hxap : x ∈ S.apery := primitive_mem_apery hxprim' hxne
    exact ⟨(S.mem_Xlevel).2 ⟨hxap, hxlev⟩, hxprim⟩
  · rintro ⟨hxX, hxprim⟩
    have hxX' := (S.mem_Xlevel).1 hxX
    have hxS : x ∈ S := ((S.mem_apery).1 hxX'.1).1
    rw [S.mem_Plevel]
    exact ⟨hxS, hxX'.2, hxprim⟩

lemma card_Xlevel_q_eq_p_add_alpha (hq2 : 2 ≤ S.q) :
    (S.Xlevel S.q).card = S.p S.q + S.alpha S.q := by
  have hP := S.Plevel_q_eq_Xlevel_q_filter hq2
  have hX : S.XqMinusP = (S.Xlevel S.q).filter (fun x => x ∉ S.primitives) := rfl
  have hsum := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel S.q) (p := fun x => x ∈ S.primitives)
  rw [← hP, ← hX] at hsum
  unfold NS.p NS.alpha
  simp only [Nat.lt_irrefl, if_false, if_true]
  exact hsum.symm

/-- Theorem 12 (m7): the sharp offset inequality `K ≤ p_q + α_q` for `q ≥ 2`. -/
theorem Ktop_le_p_add_alpha (hq2 : 2 ≤ S.q) :
    S.Ktop ≤ S.p S.q + S.alpha S.q := by
  classical
  rw [← S.card_Xlevel_q_eq_p_add_alpha hq2]
  have himg : (Finset.Icc (S.maxL + 1) S.frob).image (fun f => f + S.mult) ⊆ S.Xlevel S.q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, hxg⟩
    rw [← hxg]
    rw [Finset.mem_Icc] at hf
    have hfPF : f ∈ S.PF := S.topRun_subset_PF hf.1 hf.2
    have hfmax := isAperyMax_add_mult ((S.mem_PF).1 hfPF)
    have hfap : f + S.mult ∈ S.apery := hfmax.1
    refine (S.mem_Xlevel).2 ⟨hfap, ?_⟩
    rw [S.inLevel_q_iff]
    have hcdef : S.conductor = S.frob + 1 := rfl
    have hle : S.maxL ≤ S.frob := S.maxL_le_frob
    have hKm : S.frob + 1 ≤ S.maxL + S.mult := by
      have := S.Ktop_succ_le_mult
      unfold Ktop at this
      omega
    constructor <;> omega
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), card_Icc_topRun] at hcard
  exact hcard

/-! ## The `σ` invariant and Conjecture 4.9 on `K ≤ e - 1` -/

/-- `σ(S) = t|L| - Λ` with `Λ = Σ_{f ∈ PF} λ_S(f)`. -/
noncomputable def sigma (S : NS) : ℤ :=
  (S.type : ℤ) * (S.L.card : ℤ) - ∑ f ∈ S.PF, (S.lam f : ℤ)

lemma sigma_eq_sum_lower :
    S.sigma = ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
      ((S.L.card : ℤ) - (S.lam f : ℤ)) := by
  have hdisj : Disjoint (S.PF.filter (fun f => f < S.maxL))
      (Finset.Icc (S.maxL + 1) S.frob) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_Icc] at h2
    omega
  have hPFsum : ∑ f ∈ S.PF, (S.lam f : ℤ)
      = ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ)
        + ∑ f ∈ Finset.Icc (S.maxL + 1) S.frob, (S.lam f : ℤ) := by
    calc ∑ f ∈ S.PF, (S.lam f : ℤ)
        = ∑ f ∈ (S.PF.filter (fun f => f < S.maxL) ∪
            Finset.Icc (S.maxL + 1) S.frob), (S.lam f : ℤ) := by
          conv_lhs => rw [S.PF_eq_lower_union_Icc]
      _ = _ := Finset.sum_union hdisj
  have htop : ∑ f ∈ Finset.Icc (S.maxL + 1) S.frob, (S.lam f : ℤ)
      = ((Finset.Icc (S.maxL + 1) S.frob).card : ℤ) * (S.L.card : ℤ) := by
    have hval : ∀ f ∈ Finset.Icc (S.maxL + 1) S.frob,
        (S.lam f : ℤ) = (S.L.card : ℤ) := by
      intro f hf
      rw [Finset.mem_Icc] at hf
      rw [S.lam_eq_cardL_of_maxL_lt hf.1]
    rw [Finset.sum_congr rfl hval, Finset.sum_const]
    simp
  have hsumsub : ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
        ((S.L.card : ℤ) - (S.lam f : ℤ))
      = (S.slow : ℤ) * (S.L.card : ℤ)
        - ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ) := by
    rw [Finset.sum_sub_distrib]
    have hcard : ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.L.card : ℤ)
        = (S.slow : ℤ) * (S.L.card : ℤ) := by
      rw [Finset.sum_const]
      simp [slow]
    rw [hcard]
  unfold sigma
  rw [hPFsum, htop, card_Icc_topRun, hsumsub]
  have htypeZ : (S.type : ℤ) = (S.slow : ℤ) + (S.Ktop : ℤ) := by
    exact_mod_cast S.type_eq_slow_add_Ktop
  rw [htypeZ]
  ring

/-- Corollary 11 (m7): exact identity for `e - 1 + σ - t`. -/
theorem conj49_identity :
    (S.embeddingDim : ℤ) - 1 + S.sigma - (S.type : ℤ)
      = ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ))
        + ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
            ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) := by
  rw [S.sigma_eq_sum_lower]
  have htypeZ : (S.type : ℤ) = (S.slow : ℤ) + (S.Ktop : ℤ) := by
    exact_mod_cast S.type_eq_slow_add_Ktop
  have hsum : ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
        ((S.L.card : ℤ) - 1 - (S.lam f : ℤ))
      = ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
          ((S.L.card : ℤ) - (S.lam f : ℤ)) - (S.slow : ℤ) := by
    have h1 : ∀ f ∈ S.PF.filter (fun f => f < S.maxL),
        ((S.L.card : ℤ) - 1 - (S.lam f : ℤ))
          = ((S.L.card : ℤ) - (S.lam f : ℤ)) - 1 := by
      intro f _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hcard : ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (1 : ℤ) = (S.slow : ℤ) := by
      rw [Finset.sum_const]
      simp [slow]
    rw [hcard]
  rw [htypeZ, hsum]
  ring

/-- Corollary 11 (m7): Conjecture 4.9, `t ≤ e - 1 + σ`, holds whenever `K ≤ e - 1`. -/
theorem conj49_of_Ktop_le (h : S.Ktop + 1 ≤ S.embeddingDim) :
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma := by
  have hid := S.conj49_identity
  have hnonneg : 0 ≤ ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
      ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) := by
    apply Finset.sum_nonneg
    intro f hf
    rw [Finset.mem_filter] at hf
    have hle : S.lam f ≤ S.L.card - 1 := S.lam_le_cardL_sub_one_of_lt hf.2
    have hLpos : 1 ≤ S.L.card := Finset.card_pos.mpr ⟨0, S.zero_mem_L⟩
    have hleZ : (S.lam f : ℤ) ≤ (S.L.card : ℤ) - 1 := by
      have h2 : S.lam f + 1 ≤ S.L.card := by omega
      have h3 : (S.lam f : ℤ) + 1 ≤ (S.L.card : ℤ) := by exact_mod_cast h2
      omega
    omega
  have hK : (0 : ℤ) ≤ (S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ) := by
    have h2 : (S.Ktop : ℤ) + 1 ≤ (S.embeddingDim : ℤ) := by exact_mod_cast h
    omega
  linarith


/-! ## Proposition 8(2)–(3): Apéry-poset level decomposition -/


/-- The level of an Apéry element, as an explicit quotient. -/
noncomputable def aperyLevel (S : NS) (y : ℕ) : ℕ := (y + S.rho) / S.mult

lemma inLevel_aperyLevel {y : ℕ} (hy : y ∈ S.apery) :
    S.inLevel (aperyLevel S y) y := by
  have hm := S.mult_pos
  have hdiv := Nat.div_add_mod (y + S.rho) S.mult
  have hmod := Nat.mod_lt (y + S.rho) hm
  have hdiv' : aperyLevel S y * S.mult + (y + S.rho) % S.mult = y + S.rho := by
    simpa [aperyLevel, Nat.mul_comm] using hdiv
  have hlt : y < S.conductor + S.mult :=
    S.apery_lt_conductor_add_mult ((S.mem_apery).1 hy)
  have hjlt : aperyLevel S y < S.q + 1 := by
    unfold aperyLevel
    rw [Nat.div_lt_iff_lt_mul hm]
    have hup : S.conductor + S.mult + S.rho = (S.q + 1) * S.mult := by
      have h := S.q_succ_mul_sub_rho
      omega
    omega
  unfold NS.inLevel
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    omega
  · apply Nat.lt_sub_iff_add_lt.mpr
    have hmul : (aperyLevel S y + 1) * S.mult = aperyLevel S y * S.mult + S.mult := by
      ring
    omega

lemma inLevel_iff_aperyLevel {y j : ℕ} (hy : y ∈ S.apery) :
    S.inLevel j y ↔ j = aperyLevel S y := by
  constructor
  · intro h
    exact inLevel_unique h (inLevel_aperyLevel hy)
  · rintro rfl
    exact inLevel_aperyLevel hy

/-- `μ_j = |Max Q(S) ∩ I_j|`. -/
noncomputable def mu (S : NS) (j : ℕ) : ℕ := by
  classical
  exact (S.MaxApery.filter (fun x => S.inLevel j x)).card

/-- Proposition 8(2): `Max Q(S) ∩ I_q = X_q`. -/
theorem mem_MaxApery_and_inLevel_q_iff {x : ℕ} :
    x ∈ S.MaxApery ∧ S.inLevel S.q x ↔ x ∈ S.Xlevel S.q := by
  constructor
  · rintro ⟨hx, hlev⟩
    exact (S.mem_Xlevel).2 ⟨((mem_MaxApery).1 hx).1, hlev⟩
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    exact ⟨S.Xlevel_q_subset_MaxApery hx, hx'.2⟩

/-- For `1 ≤ j < q`, `μ_j ≤ α_j`. -/
theorem mu_le_alpha {j : ℕ} (hj1 : 1 ≤ j) (hjq : j < S.q) : S.mu j ≤ S.alpha j := by
  classical
  unfold mu NS.alpha
  have hif : (if j < S.q then (S.Xlevel j).card else if j = S.q then S.XqMinusP.card else 0)
      = (S.Xlevel j).card := by
    simp [hjq]
  rw [hif]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx
  exact (S.mem_Xlevel).2 ⟨((mem_MaxApery).1 hx.1).1, hx.2⟩

/-- Proposition 8(3): for `q ≥ 2`, `t = p_q + α_q + Σ_{j=1}^{q-1} μ_j`. -/
theorem type_eq_p_add_alpha_add_sum_mu (hq2 : 2 ≤ S.q) :
    S.type = S.p S.q + S.alpha S.q + ∑ j ∈ Finset.Icc 1 (S.q - 1), S.mu j := by
  classical
  have hmap : ∀ x ∈ S.MaxApery, aperyLevel S x ∈ Finset.range (S.q + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have hxap : x ∈ S.apery := ((mem_MaxApery).1 hx).1
    unfold aperyLevel
    rw [Nat.div_lt_iff_lt_mul S.mult_pos]
    have hup : (S.q + 1) * S.mult - S.rho = S.conductor + S.mult := S.q_succ_mul_sub_rho
    have hlt := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hxap)
    omega
  have hpart := Finset.card_eq_sum_card_fiberwise (s := S.MaxApery)
    (t := Finset.range (S.q + 1)) (f := fun x => aperyLevel S x) hmap
  have hfiber : ∀ j, (S.MaxApery.filter (fun x => aperyLevel S x = j)).card = S.mu j := by
    intro j
    unfold mu
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlev⟩
      refine ⟨hx, ?_⟩
      have hxap : x ∈ S.apery := ((mem_MaxApery).1 hx).1
      exact (inLevel_iff_aperyLevel (S := S) hxap).2 hlev.symm
    · rintro ⟨hx, hlev⟩
      refine ⟨hx, ?_⟩
      have hxap : x ∈ S.apery := ((mem_MaxApery).1 hx).1
      exact ((inLevel_iff_aperyLevel (S := S) hxap).1 hlev).symm
  rw [Finset.sum_congr rfl (fun j _ => hfiber j)] at hpart
  rw [← card_maxApery, hpart]
  have hqpos := S.q_pos
  have hsplit : ∑ j ∈ Finset.range (S.q + 1), S.mu j
      = S.mu 0 + (∑ j ∈ Finset.Icc 1 (S.q - 1), S.mu j) + S.mu S.q := by
    have hr : Finset.range (S.q + 1) = insert 0 (insert S.q (Finset.Icc 1 (S.q - 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr]
    have h0not : (0 : ℕ) ∉ insert S.q (Finset.Icc 1 (S.q - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hqnot : S.q ∉ Finset.Icc 1 (S.q - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert h0not, Finset.sum_insert hqnot]
    ring
  rw [hsplit]
  have hmu0 : S.mu 0 = 0 := by
    unfold mu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hlev
    have hx' := (mem_MaxApery).1 hx
    have hxmem : x ∈ S := ((S.mem_apery).1 hx'.1).1
    have hxne : x ≠ 0 := hx'.2.1
    unfold NS.inLevel at hlev
    have hlt : x < S.mult := by
      have hup := hlev.2
      have hρ := S.rho_lt_mult
      omega
    exact hxne (S.eq_zero_of_mem_lt_mult hxmem hlt)
  have hmuq : S.mu S.q = (S.Xlevel S.q).card := by
    unfold mu
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlev⟩
      exact (S.mem_Xlevel).2 ⟨((mem_MaxApery).1 hx).1, hlev⟩
    · intro hx
      have hx' := (S.mem_Xlevel).1 hx
      exact ⟨S.Xlevel_q_subset_MaxApery hx, hx'.2⟩
  rw [hmu0, hmuq, S.card_Xlevel_q_eq_p_add_alpha hq2]
  ring


/-! ## Genus, Λ, Θ and Marashdeh's identity -/

lemma L_card_add_genus_eq_conductor : S.L.card + S.genus = S.conductor := by
  classical
  have hfilter : (Finset.range S.conductor).filter (fun n => n ∈ S) = S.L := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, NS.mem_L]
    tauto
  have hfilter2 : (Finset.range S.conductor).filter (fun n => n ∉ S) = S.gapsFinset := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, S.mem_gapsFinset]
    constructor
    · rintro ⟨_, hnot⟩; exact hnot
    · intro hnot
      have hle : n ≤ S.frob := S.le_frob hnot
      have hc : S.conductor = S.frob + 1 := rfl
      exact ⟨by omega, hnot⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.range S.conductor) (p := fun n => n ∈ S)
  rw [hfilter, hfilter2, Finset.card_range] at hcard
  exact hcard

lemma W_eq_mul_sub : S.W = ((S.embeddingDim : ℤ) - 1) * (S.L.card : ℤ) - (S.genus : ℤ) := by
  unfold NS.W
  have h := S.L_card_add_genus_eq_conductor
  have hZ : (S.conductor : ℤ) = (S.L.card : ℤ) + (S.genus : ℤ) := by exact_mod_cast h.symm
  rw [hZ]
  ring

/-- `Λ = Σ_{f ∈ PF} λ_S(f)`. -/
noncomputable def Lambda (S : NS) : ℤ := ∑ f ∈ S.PF, (S.lam f : ℤ)

/-- `Θ = Λ - g`. -/
noncomputable def Theta (S : NS) : ℤ := S.Lambda - (S.genus : ℤ)

lemma sigma_add_theta :
    S.sigma + S.Theta = (S.type : ℤ) * (S.L.card : ℤ) - (S.genus : ℤ) := by
  unfold sigma Theta Lambda
  ring

/-- Marashdeh's identity `W = (e - t - 1)|L| + σ + Θ`. -/
theorem marashdeh_identity :
    S.W = ((S.embeddingDim : ℤ) - (S.type : ℤ) - 1) * (S.L.card : ℤ) + S.sigma + S.Theta := by
  rw [add_assoc, sigma_add_theta, S.W_eq_mul_sub]
  ring

lemma sum_lam_PF_eq :
    ∑ f ∈ S.PF, (S.lam f : ℤ)
      = (∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ))
        + (S.Ktop : ℤ) * (S.L.card : ℤ) := by
  have hdisj : Disjoint (S.PF.filter (fun f => f < S.maxL))
      (Finset.Icc (S.maxL + 1) S.frob) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_Icc] at h2
    omega
  have hPFsum : ∑ f ∈ S.PF, (S.lam f : ℤ)
      = ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ)
        + ∑ f ∈ Finset.Icc (S.maxL + 1) S.frob, (S.lam f : ℤ) := by
    calc ∑ f ∈ S.PF, (S.lam f : ℤ)
        = ∑ f ∈ (S.PF.filter (fun f => f < S.maxL) ∪
            Finset.Icc (S.maxL + 1) S.frob), (S.lam f : ℤ) := by
          conv_lhs => rw [S.PF_eq_lower_union_Icc]
      _ = _ := Finset.sum_union hdisj
  have htop : ∑ f ∈ Finset.Icc (S.maxL + 1) S.frob, (S.lam f : ℤ)
      = ((Finset.Icc (S.maxL + 1) S.frob).card : ℤ) * (S.L.card : ℤ) := by
    have hval : ∀ f ∈ Finset.Icc (S.maxL + 1) S.frob,
        (S.lam f : ℤ) = (S.L.card : ℤ) := by
      intro f hf
      rw [Finset.mem_Icc] at hf
      rw [S.lam_eq_cardL_of_maxL_lt hf.1]
    rw [Finset.sum_congr rfl hval, Finset.sum_const]
    simp
  rw [hPFsum, htop, card_Icc_topRun]

/-- Proposition 9(3): `Θ = K|L| + Σ_{f < ℓ} λ_S(f) - g`. -/
theorem Theta_eq_top :
    S.Theta = (S.Ktop : ℤ) * (S.L.card : ℤ)
      + (∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ)) - (S.genus : ℤ) := by
  unfold Theta Lambda
  rw [S.sum_lam_PF_eq]
  ring

/-- Proposition 9(3): `σ ≥ s = t - K`. -/
theorem sigma_ge_slow : (S.slow : ℤ) ≤ S.sigma := by
  rw [S.sigma_eq_sum_lower]
  have hLpos : 1 ≤ S.L.card := Finset.card_pos.mpr ⟨0, S.zero_mem_L⟩
  have hterm : ∀ f ∈ S.PF.filter (fun f => f < S.maxL),
      1 ≤ (S.L.card : ℤ) - (S.lam f : ℤ) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hle := S.lam_le_cardL_sub_one_of_lt hf.2
    have h2 : S.lam f + 1 ≤ S.L.card := by omega
    have h3 : (S.lam f : ℤ) + 1 ≤ (S.L.card : ℤ) := by exact_mod_cast h2
    omega
  have hsum := Finset.sum_le_sum (s := S.PF.filter (fun f => f < S.maxL))
    (fun f hf => hterm f hf)
  have h1 : ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (1 : ℤ) = (S.slow : ℤ) := by
    rw [Finset.sum_const]
    simp [slow]
  rw [h1] at hsum
  exact hsum


/-! ## Equality case of the offset inequality and explicit bounds (Corollary 13) -/

theorem Ktop_eq_p_add_alpha_iff (hq2 : 2 ≤ S.q) :
    S.Ktop = S.p S.q + S.alpha S.q ↔
      ∀ x ∈ S.Xlevel S.q, ∃ f ∈ Finset.Icc (S.maxL + 1) S.frob, x = f + S.mult := by
  classical
  have himg_subset : (Finset.Icc (S.maxL + 1) S.frob).image (fun f => f + S.mult) ⊆
      S.Xlevel S.q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, hxg⟩
    rw [← hxg]
    rw [Finset.mem_Icc] at hf
    have hfPF : f ∈ S.PF := S.topRun_subset_PF hf.1 hf.2
    have hfmax := isAperyMax_add_mult ((S.mem_PF).1 hfPF)
    have hfap : f + S.mult ∈ S.apery := hfmax.1
    refine (S.mem_Xlevel).2 ⟨hfap, ?_⟩
    rw [S.inLevel_q_iff]
    have hcdef : S.conductor = S.frob + 1 := rfl
    have hle : S.maxL ≤ S.frob := S.maxL_le_frob
    have hKm : S.frob + 1 ≤ S.maxL + S.mult := by
      have := S.Ktop_succ_le_mult
      unfold Ktop at this
      omega
    constructor <;> omega
  have hcard_img : ((Finset.Icc (S.maxL + 1) S.frob).image (fun f => f + S.mult)).card =
      S.Ktop := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), card_Icc_topRun]
  constructor
  · intro h x hx
    have heq : (Finset.Icc (S.maxL + 1) S.frob).image (fun f => f + S.mult) =
        S.Xlevel S.q := by
      apply Finset.eq_of_subset_of_card_le himg_subset
      rw [hcard_img, h, S.card_Xlevel_q_eq_p_add_alpha hq2]
    have hx' : x ∈ (Finset.Icc (S.maxL + 1) S.frob).image (fun f => f + S.mult) := by
      rw [heq]; exact hx
    obtain ⟨f, hf, hfx⟩ := Finset.mem_image.mp hx'
    exact ⟨f, hf, hfx.symm⟩
  · intro h
    have heq : (Finset.Icc (S.maxL + 1) S.frob).image (fun f => f + S.mult) =
        S.Xlevel S.q := by
      ext x
      constructor
      · intro hx; exact himg_subset hx
      · intro hx
        obtain ⟨f, hf, rfl⟩ := h x hx
        exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
    rw [← hcard_img, heq, S.card_Xlevel_q_eq_p_add_alpha hq2]

theorem cor13_1 (hq2 : 2 ≤ S.q) :
    S.conductor ≤ S.maxL + 1 + S.p S.q + S.alpha S.q := by
  have hK := S.Ktop_le_p_add_alpha hq2
  have hle : S.maxL ≤ S.frob := S.maxL_le_frob
  have hcdef : S.conductor = S.frob + 1 := rfl
  have hKdef : S.Ktop = S.frob - S.maxL := rfl
  omega

theorem cor13_W_lower (hq2 : 2 ≤ S.q) :
    (S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.maxL : ℤ) - 1
      - (S.p S.q : ℤ) - (S.alpha S.q : ℤ) ≤ S.W := by
  have h1 := S.cor13_1 hq2
  have h1Z : (S.conductor : ℤ) ≤
      (S.maxL : ℤ) + 1 + (S.p S.q : ℤ) + (S.alpha S.q : ℤ) := by
    exact_mod_cast h1
  unfold NS.W
  linarith

theorem cor13_W0_lower (hq2 : 2 ≤ S.q) :
    (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.maxL : ℤ) - 1 - (S.alpha S.q : ℤ)
      + ((S.q : ℤ) - 1) * (S.p S.q : ℤ) ≤ S.W0 := by
  have h := S.cor13_W_lower hq2
  have hw := S.wilf_eq_pq_add_W0
  have he := S.embeddingDim_eq_Pleft_add_pq
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast he
  have hW : S.W = (S.p S.q : ℤ) * (S.L.card : ℤ) - (S.p S.q : ℤ) * (S.q : ℤ) + S.W0 := by
    rw [hw]; ring
  rw [heZ] at h
  ring_nf at h
  have hgoal : (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.maxL : ℤ) - 1
      - (S.alpha S.q : ℤ) + ((S.q : ℤ) - 1) * (S.p S.q : ℤ)
      = (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.maxL : ℤ) - 1
        - (S.alpha S.q : ℤ) + (S.q : ℤ) * (S.p S.q : ℤ) - (S.p S.q : ℤ) := by ring
  rw [hgoal]
  linarith


/-! ## Theorem 10(a): Conjecture 5.2 on the range `K ≥ e - 1` is equivalent to Wilf -/

/-- On the range `K ≥ e - 1`, the right-hand side of Conjecture 5.2 is
`Σ_{f < ℓ} λ_S(f) + (K + 1 - e)|L|` (all `d - s = K + 1 - e` extra terms have `λ = |L|`). -/
noncomputable def conj52RHS (S : NS) : ℤ :=
  (∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ))
    + ((S.Ktop : ℤ) + 1 - (S.embeddingDim : ℤ)) * (S.L.card : ℤ)

theorem Theta_sub_conj52RHS :
    S.Theta - S.conj52RHS = S.W := by
  rw [S.Theta_eq_top, S.W_eq_mul_sub]
  unfold conj52RHS
  ring

/-- Theorem 10(a) (m7): on the range `K ≥ e - 1` (here `e ≤ K + 1`),
Conjecture 5.2 (`Θ ≥ Σ_{i≤d} λ(f_i)`) is equivalent to `W ≥ 0`. -/
theorem conj52_iff_wilf_of_Ktop_ge (hKe : S.embeddingDim ≤ S.Ktop + 1) :
    S.conj52RHS ≤ S.Theta ↔ 0 ≤ S.W := by
  have h := S.Theta_sub_conj52RHS
  constructor <;> intro h' <;> linarith


/-! ## Axiom audit -/

#print axioms NumericalSemigroup.NS.card_graphVerts
#print axioms NumericalSemigroup.NS.isGraphVertex_iff_not_isAperyMax
#print axioms NumericalSemigroup.NS.type_eq_mult_sub_one_iff
#print axioms NumericalSemigroup.NS.graphVerts_eq_empty_iff
#print axioms NumericalSemigroup.NS.isAperyMin_iff_primitive
#print axioms NumericalSemigroup.NS.type_eq_p_add_alpha_add_sum_mu
#print axioms NumericalSemigroup.NS.Ktop_le_p_add_alpha
#print axioms NumericalSemigroup.NS.Ktop_eq_p_add_alpha_iff
#print axioms NumericalSemigroup.NS.conj49_of_Ktop_le
#print axioms NumericalSemigroup.NS.marashdeh_identity
#print axioms NumericalSemigroup.NS.Theta_eq_top
#print axioms NumericalSemigroup.NS.sigma_ge_slow
#print axioms NumericalSemigroup.NS.cor13_W0_lower
#print axioms NumericalSemigroup.NS.conj52_iff_wilf_of_Ktop_ge

end NS
end NumericalSemigroup
