import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper16Recalled
import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.Paper16M3EliahouGraph

/-!
# Paper 19, Section 3: Dynamics along the semigroup tree

Formalization of the tree-edge dynamics `P -> S = P \ {x}` with
`x ∈ P_q(P) = Plevel P q`, on top of the project `NS` API and the
Paper 16 / Paper 28 graph and Apéry modules.

The labels covered in this file are `thm:pfrec`, `thm:graphrec`,
`cor:graphrec`, `thm:newvertices`, `thm:w0transfer`, `cor:w0drop`,
`thm:dichotomy`, `thm:typedrop`, `thm:sharpdrop`, `thm:potential`,
`cor:w0potential` (exact correspondence recorded in the declaration
names below).
-/

open scoped BigOperators
open Classical
open NumericalSemigroup
open Finset

namespace Paper19Section3

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Local aliases for the Paper 16 recall layer -/

/-- Pseudo-Frobenius elements `PF(S)` (Paper 16 recall layer). -/
abbrev PF (S : NS) : Finset ℕ := Paper16.PF S

/-- Type `t(S) = |PF(S)|` (Paper 16 recall layer). -/
abbrev type (S : NS) : ℕ := Paper16.type S

/-- The top-level primitive set `P_q(S) = Plevel S q`. -/
abbrev Pq (S : NS) : Finset ℕ := S.Plevel S.q

/-- `P -> S = P \ {x}` is a child edge of the semigroup tree with
`x ∈ P_q(P)`. -/
def IsTreeEdgeAt (P S : NS) (x : ℕ) : Prop :=
  x ∈ Pq P ∧ S.carrier = {n : ℕ | n ∈ P ∧ n ≠ x}

section Basic

variable {P S : NS} {x : ℕ}

/-- Membership in the child semigroup `S = P \ {x}`. -/
lemma treeEdge_mem_S_iff (h : IsTreeEdgeAt P S x) (n : ℕ) :
    n ∈ S ↔ n ∈ P ∧ n ≠ x := by
  change n ∈ S.carrier ↔ n ∈ {n : ℕ | n ∈ P ∧ n ≠ x}
  rw [h.2]

lemma treeEdge_x_mem_P (h : IsTreeEdgeAt P S x) : x ∈ P :=
  ((P.mem_Plevel).1 h.1).1

lemma treeEdge_x_inLevel (h : IsTreeEdgeAt P S x) : P.inLevel P.q x :=
  ((P.mem_Plevel).1 h.1).2.1

lemma treeEdge_x_primitive (h : IsTreeEdgeAt P S x) : P.IsPrimitive x :=
  (P.mem_primitives).1 ((P.mem_Plevel).1 h.1).2.2

lemma treeEdge_x_pos (h : IsTreeEdgeAt P S x) : 0 < x :=
  (treeEdge_x_primitive h).2.1

lemma treeEdge_conductor_le_x (h : IsTreeEdgeAt P S x) : P.conductor ≤ x :=
  ((P.inLevel_q_iff).1 (treeEdge_x_inLevel h)).1

lemma treeEdge_x_lt_conductor_add_mult (h : IsTreeEdgeAt P S x) :
    x < P.conductor + P.mult :=
  ((P.inLevel_q_iff).1 (treeEdge_x_inLevel h)).2

lemma treeEdge_load_conductor_le (S : NS) : S.mult ≤ S.conductor :=
  S.mult_le S.conductor_mem S.conductor_pos

lemma treeEdge_mult_le_x (h : IsTreeEdgeAt P S x) : P.mult ≤ x :=
  le_trans (treeEdge_load_conductor_le P) (treeEdge_conductor_le_x h)

lemma treeEdge_x_gt_mult_of_ne (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    P.mult < x :=
  lt_of_le_of_ne (treeEdge_mult_le_x h) (Ne.symm hxm)

lemma treeEdge_x_not_mem_S (h : IsTreeEdgeAt P S x) : x ∉ S := by
  intro hxS
  exact ((treeEdge_mem_S_iff h x).1 hxS).2 rfl

/-- `F(S) = x` for a tree edge `P -> S = P \ {x}`. -/
lemma treeEdge_frob_S_eq_x (h : IsTreeEdgeAt P S x) : S.frob = x := by
  apply le_antisymm
  · unfold NS.frob
    apply Finset.max'_le
    intro n hn
    have hnS : n ∉ S := (S.mem_gapsFinset).1 hn
    by_cases hnx : n = x
    · omega
    · have hnP : n ∉ P := by
        intro hnP
        exact hnS ((treeEdge_mem_S_iff h n).2 ⟨hnP, hnx⟩)
      have hle := P.le_frob hnP
      have hcx := treeEdge_conductor_le_x h
      have hcf : P.conductor = P.frob + 1 := rfl
      omega
  · exact S.le_frob (treeEdge_x_not_mem_S h)

lemma treeEdge_conductor_S_eq (h : IsTreeEdgeAt P S x) : S.conductor = x + 1 := by
  unfold NS.conductor
  rw [treeEdge_frob_S_eq_x h]

lemma treeEdge_gaps_eq (h : IsTreeEdgeAt P S x) :
    S.gapsFinset = insert x P.gapsFinset := by
  ext n
  rw [S.mem_gapsFinset, Finset.mem_insert, P.mem_gapsFinset]
  constructor
  · intro hnS
    by_cases hnx : n = x
    · exact Or.inl hnx
    · refine Or.inr ?_
      intro hnP
      exact hnS ((treeEdge_mem_S_iff h n).2 ⟨hnP, hnx⟩)
  · rintro (rfl | hnP)
    · exact treeEdge_x_not_mem_S h
    · intro hnS
      exact hnP ((treeEdge_mem_S_iff h n).1 hnS).1

lemma treeEdge_genus_S_eq (h : IsTreeEdgeAt P S x) : S.genus = P.genus + 1 := by
  unfold NS.genus
  rw [treeEdge_gaps_eq h]
  have hxnot : x ∉ P.gapsFinset := by
    rw [P.mem_gapsFinset]
    exact fun hx => hx (treeEdge_x_mem_P h)
  rw [Finset.card_insert_of_notMem hxnot, Nat.add_comm]

/-- A fixed-multiplicity tree edge preserves the multiplicity. -/
lemma treeEdge_mult_eq_of_ne (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.mult = P.mult := by
  apply le_antisymm
  · have hmS : P.mult ∈ S :=
      (treeEdge_mem_S_iff h P.mult).2 ⟨P.mult_mem, Ne.symm hxm⟩
    exact S.mult_le hmS P.mult_pos
  · have hSmem : S.mult ∈ S := S.mult_mem
    have hSP : S.mult ∈ P := ((treeEdge_mem_S_iff h S.mult).1 hSmem).1
    exact P.mult_le hSP S.mult_pos

/-- The top-level primitive `x` is an Apéry element of `P` once `x ≠ m`. -/
lemma treeEdge_x_mem_P_apery (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    x ∈ P.apery := by
  refine (P.mem_apery).2 ⟨treeEdge_x_mem_P h, Or.inr ?_⟩
  intro hsub
  have hmx := treeEdge_x_gt_mult_of_ne h hxm
  have hpos : 0 < x - P.mult := Nat.sub_pos_of_lt hmx
  have hxeq : x = P.mult + (x - P.mult) :=
    (Nat.add_sub_cancel' (le_of_lt hmx)).symm
  exact (treeEdge_x_primitive h).2.2 P.mult (x - P.mult) P.mult_mem hsub
    P.mult_pos hpos hxeq

lemma treeEdge_y_mem_P (h : IsTreeEdgeAt P S x) :
    x + P.mult ∈ P :=
  P.add_mem (treeEdge_x_mem_P h) P.mult_mem

lemma treeEdge_y_ne_x (_h : IsTreeEdgeAt P S x) :
    x + P.mult ≠ x := by
  have := P.mult_pos
  omega

lemma treeEdge_y_mem_S (h : IsTreeEdgeAt P S x) :
    x + P.mult ∈ S :=
  (treeEdge_mem_S_iff h (x + P.mult)).2
    ⟨treeEdge_y_mem_P h, treeEdge_y_ne_x h⟩

lemma treeEdge_y_not_mem_P_apery (h : IsTreeEdgeAt P S x) :
    x + P.mult ∉ P.apery := by
  intro hy
  have hspec := (P.mem_apery).1 hy
  rcases hspec.2 with hlt | hnot
  · have := P.mult_pos
    omega
  · apply hnot
    have heq : x + P.mult - P.mult = x := Nat.add_sub_cancel x P.mult
    rw [heq]
    exact treeEdge_x_mem_P h

/-- The standard Apéry update along a fixed-multiplicity tree edge:
`Ap(S,m) = (Ap(P,m) \ {x}) ∪ {x + m}`. -/
lemma treeEdge_apery_S_eq (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.apery = insert (x + P.mult) (P.apery.erase x) := by
  have hmS := treeEdge_mult_eq_of_ne h hxm
  ext z
  rw [S.mem_apery, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hz
    have hzS : z ∈ S := hz.1
    have hzP : z ∈ P := ((treeEdge_mem_S_iff h z).1 hzS).1
    have hzx : z ≠ x := ((treeEdge_mem_S_iff h z).1 hzS).2
    have hcase : z < P.mult ∨ z - P.mult ∉ S := by
      simpa [NS.IsApery, hmS] using hz.2
    by_cases hzy : z = x + P.mult
    · exact Or.inl hzy
    · refine Or.inr ⟨hzx, (P.mem_apery).2 ⟨hzP, ?_⟩⟩
      rcases hcase with hlt | hnot
      · exact Or.inl hlt
      · refine Or.inr ?_
        intro hzPm
        have hzge : P.mult ≤ z := by
          by_contra hlt
          have h0 : z - P.mult = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hlt)
          exact hnot (by rw [h0]; exact S.zero_mem)
        have hne : z - P.mult ≠ x := by
          intro heq
          apply hzy
          omega
        exact hnot ((treeEdge_mem_S_iff h (z - P.mult)).2 ⟨hzPm, hne⟩)
  · rintro (hzy | hzap)
    · subst hzy
      refine ⟨treeEdge_y_mem_S h, Or.inr ?_⟩
      have heq : x + P.mult - S.mult = x := by
        rw [hmS, Nat.add_sub_cancel]
      rw [heq]
      exact treeEdge_x_not_mem_S h
    · obtain ⟨hzx, hzP_ap⟩ := hzap
      have hzP_def := (P.mem_apery).1 hzP_ap
      have hzS : z ∈ S := by
        by_cases hzx' : z = x
        · exact absurd hzx' hzx
        · exact (treeEdge_mem_S_iff h z).2 ⟨hzP_def.1, hzx'⟩
      refine ⟨hzS, ?_⟩
      rw [hmS]
      rcases hzP_def.2 with hlt | hnot
      · exact Or.inl hlt
      · refine Or.inr ?_
        intro hzPmS
        exact hnot (((treeEdge_mem_S_iff h (z - P.mult)).1 hzPmS).1)

end Basic
section TreeUpdates

variable {P S : NS} {x : ℕ}

/-! ## Primitive sets along a fixed-multiplicity tree edge -/

/-- Old primitives other than `x` remain primitive in the child. -/
lemma treeEdge_prim_of_mem_P (h : IsTreeEdgeAt P S x) {p : ℕ}
    (hp : p ∈ P.primitives) (hpx : p ≠ x) : p ∈ S.primitives := by
  have hpP := (P.mem_primitives).1 hp
  refine (S.mem_primitives).2 ⟨?_, hpP.2.1, ?_⟩
  · exact (treeEdge_mem_S_iff h p).2 ⟨hpP.1, hpx⟩
  · intro y z hy hz hyp hzp heq
    have hyP : y ∈ P := ((treeEdge_mem_S_iff h y).1 hy).1
    have hzP : z ∈ P := ((treeEdge_mem_S_iff h z).1 hz).1
    exact hpP.2.2 y z hyP hzP hyp hzp heq

/-- A primitive of the child other than `x + m` was a primitive of `P`
different from `x` (fixed-multiplicity edge). -/
lemma treeEdge_prim_mem_P_of_ne_y (h : IsTreeEdgeAt P S x)
    (hxm : x ≠ P.mult) {p : ℕ}
    (hp : p ∈ S.primitives) (hpy : p ≠ x + P.mult) :
    p ∈ P.primitives ∧ p ≠ x := by
  have hpS := (S.mem_primitives).1 hp
  have hpP : p ∈ P := ((treeEdge_mem_S_iff h p).1 hpS.1).1
  have hpx : p ≠ x := ((treeEdge_mem_S_iff h p).1 hpS.1).2
  refine ⟨(P.mem_primitives).2 ⟨hpP, hpS.2.1, ?_⟩, hpx⟩
  intro a b ha hb hapos hbpos heq
  by_cases hax : a = x
  · subst a
    have hbm : P.mult ≤ b := P.mult_le hb hbpos
    have hbeq : b = P.mult := by
      by_contra hbne
      have hbgt : P.mult < b := lt_of_le_of_ne hbm (Ne.symm hbne)
      have hmemP : x + (b - P.mult) ∈ P := by
        have hge : P.conductor ≤ x + (b - P.mult) := by
          have := treeEdge_conductor_le_x h
          omega
        exact P.mem_of_conductor_le hge
      have hne : x + (b - P.mult) ≠ x := by omega
      have hmemS : x + (b - P.mult) ∈ S :=
        (treeEdge_mem_S_iff h _).2 ⟨hmemP, hne⟩
      have heq2 : p = P.mult + (x + (b - P.mult)) := by omega
      have hmS : P.mult ∈ S :=
        (treeEdge_mem_S_iff h P.mult).2 ⟨P.mult_mem, Ne.symm hxm⟩
      have hpos2 : 0 < x + (b - P.mult) := by omega
      exact hpS.2.2 P.mult (x + (b - P.mult)) hmS hmemS P.mult_pos hpos2 heq2
    have hp_eq : p = x + P.mult := by omega
    exact hpy hp_eq
  · by_cases hbx : b = x
    · subst b
      have ham : P.mult ≤ a := P.mult_le ha hapos
      have haeq : a = P.mult := by
        by_contra hane
        have hagt : P.mult < a := lt_of_le_of_ne ham (Ne.symm hane)
        have hmemP : x + (a - P.mult) ∈ P := by
          have hge : P.conductor ≤ x + (a - P.mult) := by
            have := treeEdge_conductor_le_x h
            omega
          exact P.mem_of_conductor_le hge
        have hne : x + (a - P.mult) ≠ x := by omega
        have hmemS : x + (a - P.mult) ∈ S :=
          (treeEdge_mem_S_iff h _).2 ⟨hmemP, hne⟩
        have heq2 : p = P.mult + (x + (a - P.mult)) := by omega
        have hmS : P.mult ∈ S :=
          (treeEdge_mem_S_iff h P.mult).2 ⟨P.mult_mem, Ne.symm hxm⟩
        have hpos2 : 0 < x + (a - P.mult) := by omega
        exact hpS.2.2 P.mult (x + (a - P.mult)) hmS hmemS P.mult_pos hpos2 heq2
      have hp_eq : p = x + P.mult := by omega
      exact hpy hp_eq
    · have haS : a ∈ S := (treeEdge_mem_S_iff h a).2 ⟨ha, hax⟩
      have hbS : b ∈ S := (treeEdge_mem_S_iff h b).2 ⟨hb, hbx⟩
      exact hpS.2.2 a b haS hbS hapos hbpos heq

/-- `x + m` is never primitive in `P`. -/
lemma treeEdge_y_not_mem_P_primitives (h : IsTreeEdgeAt P S x) :
    x + P.mult ∉ P.primitives := by
  intro hy
  have hp := (P.mem_primitives).1 hy
  exact hp.2.2 x P.mult (treeEdge_x_mem_P h) P.mult_mem
    (treeEdge_x_pos h) P.mult_pos rfl

/-- Primitive-set update for a fixed-multiplicity tree edge. -/
lemma treeEdge_primitives_eq (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.primitives = (P.primitives.erase x) ∪
      (if x + P.mult ∈ S.primitives then {x + P.mult} else ∅) := by
  ext p
  rw [Finset.mem_union, Finset.mem_erase]
  constructor
  · intro hp
    by_cases hpy : p = x + P.mult
    · right
      have hpy_prim : x + P.mult ∈ S.primitives := by
        rw [← hpy]; exact hp
      rw [if_pos hpy_prim]
      exact Finset.mem_singleton.mpr hpy
    · left
      obtain ⟨hpP, hpx⟩ := treeEdge_prim_mem_P_of_ne_y h hxm hp hpy
      exact ⟨hpx, hpP⟩
  · rintro (⟨hpx, hpP⟩ | hif)
    · exact treeEdge_prim_of_mem_P h hpP hpx
    · by_cases hy : x + P.mult ∈ S.primitives
      · rw [if_pos hy] at hif
        rwa [Finset.mem_singleton.mp hif]
      · rw [if_neg hy] at hif
        exact absurd hif (Finset.notMem_empty p)

/-- Embedding-dimension cardinal update. -/
lemma treeEdge_embeddingDim_update (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.embeddingDim + 1 =
      P.embeddingDim + (if x + P.mult ∈ S.primitives then 1 else 0) := by
  have hprim := treeEdge_primitives_eq h hxm
  have hxP : x ∈ P.primitives := (P.mem_primitives).2 (treeEdge_x_primitive h)
  have hy_not : x + P.mult ∉ P.primitives := treeEdge_y_not_mem_P_primitives h
  have hdisj : Disjoint (P.primitives.erase x)
      (if x + P.mult ∈ S.primitives then {x + P.mult} else ∅) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    by_cases hy : x + P.mult ∈ S.primitives
    · rw [if_pos hy] at hp2
      have hp_eq : p = x + P.mult := Finset.mem_singleton.mp hp2
      rw [Finset.mem_erase] at hp1
      exact hy_not (hp_eq ▸ hp1.2)
    · rw [if_neg hy] at hp2
      exact Finset.notMem_empty p hp2
  have hSemb : S.embeddingDim =
      (P.primitives.erase x ∪
        (if x + P.mult ∈ S.primitives then {x + P.mult} else ∅)).card := by
    change S.primitives.card = _
    exact congrArg Finset.card hprim
  rw [hSemb, Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem hxP]
  unfold NS.embeddingDim
  have hpos : 0 < P.primitives.card := Finset.card_pos.mpr ⟨x, hxP⟩
  by_cases hy : x + P.mult ∈ S.primitives
  · rw [if_pos hy]
    simp only [if_pos hy, Finset.card_singleton]
    omega
  · rw [if_neg hy]
    simp only [if_neg hy, Finset.card_empty]
    omega

/-- The quantity `r = e(S) - e(P) + 1` of Theorem `thm:w0transfer`. -/
def rEdge (P S : NS) : ℕ := S.embeddingDim + 1 - P.embeddingDim

lemma treeEdge_rEdge_eq_indicator (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    rEdge P S = if x + P.mult ∈ S.primitives then 1 else 0 := by
  have hupd := treeEdge_embeddingDim_update h hxm
  unfold rEdge
  omega

lemma treeEdge_rEdge_eq_one_iff (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    rEdge P S = 1 ↔ x + P.mult ∈ S.primitives := by
  rw [treeEdge_rEdge_eq_indicator h hxm]
  by_cases hy : x + P.mult ∈ S.primitives <;> simp [hy]

lemma treeEdge_rEdge_eq_zero_iff (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    rEdge P S = 0 ↔ x + P.mult ∉ S.primitives := by
  rw [treeEdge_rEdge_eq_indicator h hxm]
  by_cases hy : x + P.mult ∈ S.primitives <;> simp [hy]

lemma treeEdge_rEdge_zero_or_one (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    rEdge P S = 0 ∨ rEdge P S = 1 := by
  rw [treeEdge_rEdge_eq_indicator h hxm]
  by_cases hy : x + P.mult ∈ S.primitives <;> simp [hy]

/-- `x + m` is decomposable in `S` iff it is not primitive in `S`. -/
lemma treeEdge_y_decomposable_iff_not_primitive (h : IsTreeEdgeAt P S x) :
    S.IsDecomposable (x + P.mult) ↔ x + P.mult ∉ S.primitives := by
  have hyS : x + P.mult ∈ S := treeEdge_y_mem_S h
  have hypos : 0 < x + P.mult := by
    have := treeEdge_x_pos h; have := P.mult_pos; omega
  constructor
  · intro hdec hprim
    have hp := (S.mem_primitives).1 hprim
    rcases hdec with ⟨a, ha, hapos, b, hb, hbpos, heq⟩
    exact hp.2.2 a b ha hb hapos hbpos heq
  · intro hnotprim
    by_contra hnotdec
    have hSprim : S.IsPrimitive (x + P.mult) := by
      refine ⟨hyS, hypos, ?_⟩
      intro a b ha hb hapos hbpos heq
      exact hnotdec ⟨a, ha, hapos, b, hb, hbpos, heq⟩
    exact hnotprim ((S.mem_primitives).2 hSprim)

/-! ## Pseudo-Frobenius recursion and the type (`thm:pfrec`) -/

/-- **Theorem `thm:pfrec` (set recursion).**
For every tree edge `P -> S = P \ {x}` with `x ∈ P_q(P)`:
`PF(S) = {x} ∪ {f ∈ PF(P) : x - f ∉ S}`. -/
theorem treeEdge_PF_eq (h : IsTreeEdgeAt P S x) :
    PF S = insert x ((PF P).filter (fun f => x - f ∉ S)) := by
  ext f
  rw [PF, PF, Finset.mem_insert, Finset.mem_filter]
  constructor
  · intro hf
    have hf' := (Paper16.mem_PF).1 hf
    by_cases hfx : f = x
    · exact Or.inl hfx
    · right
      have hfP : f ∉ P := by
        intro hfP
        exact hf'.1 ((treeEdge_mem_S_iff h f).2 ⟨hfP, hfx⟩)
      have hf_lt : f < x := by
        have hle := P.le_frob hfP
        have hcx := treeEdge_conductor_le_x h
        have hcf : P.conductor = P.frob + 1 := rfl
        omega
      refine ⟨(Paper16.mem_PF).2 ⟨hfP, ?_⟩, ?_⟩
      · intro s hs hspos
        by_cases hsx : s = x
        · rw [hsx]
          have hge : P.conductor ≤ f + x := by
            have hcx := treeEdge_conductor_le_x h
            omega
          exact P.mem_of_conductor_le hge
        · have hsS : s ∈ S := (treeEdge_mem_S_iff h s).2 ⟨hs, hsx⟩
          exact ((treeEdge_mem_S_iff h (f + s)).1 (hf'.2 s hsS hspos)).1
      · intro hxfS
        have hxfpos : 0 < x - f := Nat.sub_pos_of_lt hf_lt
        have hsum := hf'.2 (x - f) hxfS hxfpos
        have heq : f + (x - f) = x := Nat.add_sub_cancel' (le_of_lt hf_lt)
        rw [heq] at hsum
        exact treeEdge_x_not_mem_S h hsum
  · intro hf
    rcases hf with hfx | ⟨hfPF, hxfS⟩
    · rw [hfx]
      refine (Paper16.mem_PF).2 ⟨treeEdge_x_not_mem_S h, ?_⟩
      intro s hs hspos
      have hsP := ((treeEdge_mem_S_iff h s).1 hs).1
      have hge : P.conductor ≤ x + s := by
        have := treeEdge_conductor_le_x h; omega
      have hxsp : x + s ∈ P := P.mem_of_conductor_le hge
      have hne : x + s ≠ x := by omega
      exact (treeEdge_mem_S_iff h (x + s)).2 ⟨hxsp, hne⟩
    · have hfP' := (Paper16.mem_PF).1 hfPF
      have hf_not_S : f ∉ S := by
        intro hfS
        exact hfP'.1 ((treeEdge_mem_S_iff h f).1 hfS).1
      have hf_lt : f < x := by
        have hle := P.le_frob hfP'.1
        have hcx := treeEdge_conductor_le_x h
        have hcf : P.conductor = P.frob + 1 := rfl
        omega
      refine (Paper16.mem_PF).2 ⟨hf_not_S, ?_⟩
      intro s hs hspos
      have hsP := ((treeEdge_mem_S_iff h s).1 hs).1
      have hfsP : f + s ∈ P := hfP'.2 s hsP hspos
      have hne : f + s ≠ x := by
        intro heq
        apply hxfS
        have hsub : s = x - f := by omega
        exact hsub ▸ hs
      exact (treeEdge_mem_S_iff h (f + s)).2 ⟨hfsP, hne⟩

/-- Cardinal form of `thm:pfrec`. -/
lemma treeEdge_type_eq (h : IsTreeEdgeAt P S x) :
    type S = 1 + ((PF P).filter (fun f => x - f ∉ S)).card := by
  change (PF S).card = 1 + ((PF P).filter (fun f => x - f ∉ S)).card
  rw [treeEdge_PF_eq h, Finset.card_insert_of_notMem]
  · omega
  · rw [Finset.mem_filter]
    intro hmem
    exact (Paper16.mem_PF).1 hmem.1 |>.1 (treeEdge_x_mem_P h)

/-- For a fixed-multiplicity edge, `x - m ∈ PF(P)`. -/
lemma treeEdge_sub_mult_mem_PF (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    x - P.mult ∈ PF P := by
  have hxap := treeEdge_x_mem_P_apery h hxm
  have hxpos := treeEdge_x_pos h
  have hxQ : x ∈ P.Q := (NS.mem_Q).2 ⟨hxap, Nat.ne_of_gt hxpos⟩
  have hxmax : x ∈ P.maximalQ := by
    rw [NS.maximalQ]
    refine Finset.mem_filter.mpr ⟨hxQ, ?_⟩
    intro hnon
    rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
    have hzap := (NS.mem_Q).1 hzQ |>.1
    have hzle := P.apery_le_frob_add_mult hzap
    have hdiffpos : 0 < z - x := Nat.sub_pos_of_lt hxz
    have hdiffge : P.mult ≤ z - x := P.mult_le hdiff hdiffpos
    have hmx := treeEdge_mult_le_x h
    have hcf : P.conductor = P.frob + 1 := rfl
    have hcx := treeEdge_conductor_le_x h
    omega
  rcases (Paper16.maximalQ_iff_PF_add_mult P x).1 hxmax with ⟨p, hpPF, hp_eq⟩
  have hmx := treeEdge_mult_le_x h
  have hp_sub : p = x - P.mult := by omega
  rwa [hp_sub] at hpPF

lemma treeEdge_sub_mult_not_filter (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    x - P.mult ∉ (PF P).filter (fun f => x - f ∉ S) := by
  intro hmem
  rw [Finset.mem_filter] at hmem
  apply hmem.2
  have hsub : x - (x - P.mult) = P.mult := by
    have hmx := treeEdge_mult_le_x h
    omega
  rw [hsub]
  exact (treeEdge_mem_S_iff h P.mult).2 ⟨P.mult_mem, Ne.symm hxm⟩

/-- Type inequality `t(S) ≤ t(P)` for a fixed-multiplicity tree edge. -/
lemma treeEdge_type_le (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    type S ≤ type P := by
  have heq := treeEdge_type_eq h
  have hmem := treeEdge_sub_mult_mem_PF h hxm
  have hnot := treeEdge_sub_mult_not_filter h hxm
  have hsub : (PF P).filter (fun f => x - f ∉ S) ⊆ (PF P).erase (x - P.mult) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_erase]
    refine ⟨?_, hf.1⟩
    intro hfeq
    apply hf.2
    rw [hfeq]
    have hsubeq : x - (x - P.mult) = P.mult := by
      have hmx := treeEdge_mult_le_x h
      omega
    rw [hsubeq]
    exact (treeEdge_mem_S_iff h P.mult).2 ⟨P.mult_mem, Ne.symm hxm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  have hpos : 0 < (PF P).card := Finset.card_pos.mpr ⟨_, hmem⟩
  have htype : type P = (PF P).card := rfl
  rw [heq, htype]
  omega

/-- **Theorem `thm:pfrec`** (full statement). -/
theorem thm_pfrec (h : IsTreeEdgeAt P S x) :
    PF S = insert x ((PF P).filter (fun f => x - f ∉ S)) ∧
    (x ≠ P.mult →
      x - P.mult ∈ PF P ∧
      type S = 1 + ((PF P).filter (fun f => x - f ∉ S)).card ∧
      type S ≤ type P) := by
  refine ⟨treeEdge_PF_eq h, ?_⟩
  intro hxm
  exact ⟨treeEdge_sub_mult_mem_PF h hxm, treeEdge_type_eq h, treeEdge_type_le h hxm⟩

/-! ## `|L|`, `n`, `p_q`, `d_q`, `q` and `ρ` updates -/

/-- `δ = x - c(P)`. -/
def delta (P : NS) (x : ℕ) : ℕ := x - P.conductor

/-- `κ = |{p ∈ P_q(P) : p < x}|`. -/
def kappa (P : NS) (x : ℕ) : ℕ :=
  ((Pq P).filter (fun p => p < x)).card

/-- `ε = q(S) - q(P)`. -/
def epsEdge (P S : NS) : ℕ := S.q - P.q

lemma treeEdge_L_eq (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.L = P.L ∪ Finset.Ico P.conductor x := by
  ext n
  rw [Finset.mem_union, S.mem_L, P.mem_L, Finset.mem_Ico,
    treeEdge_conductor_S_eq h]
  constructor
  · rintro ⟨hnS, hnlt⟩
    have hnP := ((treeEdge_mem_S_iff h n).1 hnS).1
    have hnx := ((treeEdge_mem_S_iff h n).1 hnS).2
    by_cases hnc : n < P.conductor
    · exact Or.inl ⟨hnP, hnc⟩
    · right; omega
  · rintro (⟨hnP, hnc⟩ | ⟨hnc, hnxlt⟩)
    · have hcx := treeEdge_conductor_le_x h
      refine ⟨(treeEdge_mem_S_iff h n).2 ⟨hnP, ?_⟩, by omega⟩
      intro hnx
      omega
    · have hnP : n ∈ P := P.mem_of_conductor_le hnc
      have hnne : n ≠ x := by omega
      refine ⟨(treeEdge_mem_S_iff h n).2 ⟨hnP, hnne⟩, by omega⟩

lemma treeEdge_L_card (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.L.card = P.L.card + delta P x := by
  rw [treeEdge_L_eq h hxm]
  have hdisj : Disjoint P.L (Finset.Ico P.conductor x) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (P.mem_L).1 hn1 |>.2
    have h2 := (Finset.mem_Ico).1 hn2 |>.1
    omega
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
  rfl

lemma treeEdge_Pleft_eq (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.Pleft = P.Pleft ∪ ((Pq P).filter (fun p => p < x)) := by
  ext p
  rw [Finset.mem_union, Finset.mem_filter, S.mem_Pleft,
    treeEdge_conductor_S_eq h]
  constructor
  · intro hp
    have hpSprim : p ∈ S.primitives := hp.1
    have hplt : p < x + 1 := hp.2
    have hpR : p ∈ (P.primitives.erase x) ∪
        (if x + P.mult ∈ S.primitives then {x + P.mult} else ∅) := by
      rw [← treeEdge_primitives_eq h hxm]
      exact hpSprim
    rw [Finset.mem_union, Finset.mem_erase] at hpR
    rcases hpR with ⟨hpx, hpPprim⟩ | hpif
    · have hplt' : p < x := by omega
      have hpU := hpPprim
      rw [P.primitives_eq_Pleft_union_Plevel_q] at hpU
      rcases Finset.mem_union.mp hpU with hpL | hpLev
      · exact Or.inl hpL
      · exact Or.inr ⟨hpLev, hplt'⟩
    · by_cases hy : x + P.mult ∈ S.primitives
      · rw [if_pos hy] at hpif
        have hpy : p = x + P.mult := Finset.mem_singleton.mp hpif
        have hm2 : 2 ≤ P.mult := P.mult_ge_two
        omega
      · rw [if_neg hy] at hpif
        exact absurd hpif (Finset.notMem_empty p)
  · rintro (hpL | hpF)
    · have hpL' := (P.mem_Pleft).1 hpL
      have hcx := treeEdge_conductor_le_x h
      have hplt_x : p < x := by omega
      have hpx : p ≠ x := by omega
      exact ⟨treeEdge_prim_of_mem_P h hpL'.1 hpx, by omega⟩
    · obtain ⟨hpLev, hp_lt_x⟩ := hpF
      have hpPprim : p ∈ P.primitives := ((P.mem_Plevel).1 hpLev).2.2
      have hpx : p ≠ x := by omega
      exact ⟨treeEdge_prim_of_mem_P h hpPprim hpx, by omega⟩

lemma treeEdge_Pleft_card (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.Pleft.card = P.Pleft.card + kappa P x := by
  rw [treeEdge_Pleft_eq h hxm]
  have hdisj : Disjoint P.Pleft ((Pq P).filter (fun p => p < x)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (P.mem_Pleft).1 hp1 |>.2
    have h2 := (Finset.mem_filter).1 hp2 |>.1
    have hlevP : P.inLevel P.q p := ((P.mem_Plevel).1 h2).2.1
    have hc := ((P.inLevel_q_iff).1 hlevP).1
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  rfl

lemma treeEdge_q_mono (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    P.q ≤ S.q := by
  have hmS := treeEdge_mult_eq_of_ne h hxm
  unfold NS.q
  rw [hmS, treeEdge_conductor_S_eq h]
  have hcx := treeEdge_conductor_le_x h
  apply Nat.div_le_div_right
  omega

lemma treeEdge_p_q_add_update (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.p S.q + kappa P x + 1 = P.p P.q + rEdge P S := by
  have heS := S.embeddingDim_eq_Pleft_add_pq
  have heP := P.embeddingDim_eq_Pleft_add_pq
  have hn := treeEdge_Pleft_card h hxm
  have hupd := treeEdge_embeddingDim_update h hxm
  have hr := treeEdge_rEdge_eq_indicator h hxm
  omega

lemma treeEdge_p_q_update (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    (S.p S.q : ℤ) =
      (P.p P.q : ℤ) + (rEdge P S : ℤ) - 1 - (kappa P x : ℤ) := by
  have h := treeEdge_p_q_add_update h hxm
  have hz : (S.p S.q : ℤ) + (kappa P x : ℤ) + 1 =
      (P.p P.q : ℤ) + (rEdge P S : ℤ) := by
    exact_mod_cast h
  linarith

lemma treeEdge_dq_update (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    (S.dq : ℤ) =
      (P.dq : ℤ) + 1 - (rEdge P S : ℤ) + (kappa P x : ℤ) := by
  have hS := S.p_q_add_dq
  have hP := P.p_q_add_dq
  have hm := treeEdge_mult_eq_of_ne h hxm
  have hp := treeEdge_p_q_update h hxm
  have hSz : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by exact_mod_cast hS
  have hPz : (P.p P.q : ℤ) + (P.dq : ℤ) = (P.mult : ℤ) := by exact_mod_cast hP
  have hmz : (S.mult : ℤ) = (P.mult : ℤ) := by exact_mod_cast hm
  linarith

lemma treeEdge_rho_update (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    (S.rho : ℤ) = (P.rho : ℤ) +
      (epsEdge P S : ℤ) * (P.mult : ℤ) - (delta P x : ℤ) - 1 := by
  have hqmono := treeEdge_q_mono h hxm
  have hqeq : S.q = P.q + epsEdge P S := by
    unfold epsEdge
    omega
  have hceq : S.conductor = P.conductor + delta P x + 1 := by
    rw [treeEdge_conductor_S_eq h]
    unfold delta
    have hcx := treeEdge_conductor_le_x h
    omega
  have hSz : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by exact_mod_cast S.conductor_add_rho
  have hPz : (P.conductor : ℤ) + (P.rho : ℤ) =
      (P.q : ℤ) * (P.mult : ℤ) := by exact_mod_cast P.conductor_add_rho
  have hmz : (S.mult : ℤ) = (P.mult : ℤ) := by
    exact_mod_cast treeEdge_mult_eq_of_ne h hxm
  have hqz : (S.q : ℤ) = (P.q : ℤ) + (epsEdge P S : ℤ) := by
    exact_mod_cast hqeq
  have hcz : (S.conductor : ℤ) =
      (P.conductor : ℤ) + (delta P x : ℤ) + 1 := by exact_mod_cast hceq
  rw [hcz, hqz, hmz] at hSz
  ring_nf at hSz
  linarith

/-! ## Graph recursion (`thm:graphrec`) and consequences (`cor:graphrec`) -/

/-- Nonzero elements of an Apéry set are strictly larger than the multiplicity. -/
lemma apery_gt_mult_of_ne_zero {T : NS} {v : ℕ} (hv : v ∈ T.apery) (hv0 : v ≠ 0) :
    T.mult < v := by
  have hspec := (T.mem_apery).1 hv
  have hpos : 0 < v := Nat.pos_of_ne_zero hv0
  have hge : T.mult ≤ v := T.mult_le hspec.1 hpos
  refine lt_of_le_of_ne hge ?_
  intro h
  rw [← h] at hv
  exact NS.mult_not_mem_apery T hv

lemma treeEdge_mem_S_apery_iff (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult)
    {z : ℕ} :
    z ∈ S.apery ↔ z = x + P.mult ∨ (z ∈ P.apery ∧ z ≠ x) := by
  rw [treeEdge_apery_S_eq h hxm, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h2, h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h2, h1⟩

lemma treeEdge_apery_le_y (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult)
    {z : ℕ} (hz : z ∈ S.apery) : z ≤ x + P.mult := by
  have hle := S.apery_le_frob_add_mult hz
  rw [treeEdge_frob_S_eq_x h, treeEdge_mult_eq_of_ne h hxm] at hle
  exact hle

lemma treeEdge_y_add_not_mem_S_apery (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult)
    {v : ℕ} (hvpos : 0 < v) : x + P.mult + v ∉ S.apery := by
  intro hsum
  have hle := treeEdge_apery_le_y h hxm hsum
  omega

lemma treeEdge_x_add_not_mem_P_apery (h : IsTreeEdgeAt P S x)
    {v : ℕ} (hv : v ∈ P.apery) (hv0 : v ≠ 0) :
    x + v ∉ P.apery := by
  intro hsum
  have hvgt := apery_gt_mult_of_ne_zero hv hv0
  have hle := P.apery_le_frob_add_mult hsum
  have hcx := treeEdge_conductor_le_x h
  have hcf : P.conductor = P.frob + 1 := rfl
  omega

/-- The new edges `N` of `thm:graphrec`, in ordered-pair representation. -/
noncomputable def newEdges (P : NS) (x : ℕ) : Finset (ℕ × ℕ) :=
  ((P.apery.erase x) ×ˢ (P.apery.erase x)).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = x + P.mult)

lemma mem_newEdges {P : NS} {x : ℕ} {p : ℕ × ℕ} :
    p ∈ newEdges P x ↔
      p.1 ∈ P.apery ∧ p.1 ≠ x ∧ p.2 ∈ P.apery ∧ p.2 ≠ x ∧
        p.1 ≤ p.2 ∧ p.1 + p.2 = x + P.mult := by
  rw [newEdges, Finset.mem_filter, Finset.mem_product,
    Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨h1x, h1ap⟩, ⟨h2x, h2ap⟩⟩, hle, hsum⟩
    exact ⟨h1ap, h1x, h2ap, h2x, hle, hsum⟩
  · rintro ⟨h1ap, h1x, h2ap, h2x, hle, hsum⟩
    exact ⟨⟨⟨h1x, h1ap⟩, ⟨h2x, h2ap⟩⟩, hle, hsum⟩

/-- **Theorem `thm:graphrec`**: `E(G(S)) = E(G(P)) ⊔ N`, where `N` consists
of the pairs of elements of `X(P) \ {x}` whose sum is `x + m`. -/
theorem treeEdge_eliahouEdges_eq (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.eliahouEdges = P.eliahouEdges ∪ newEdges P x := by
  ext p
  rcases p with ⟨u, v⟩
  constructor
  · intro hp
    rw [NS.eliahouEdges, NS.mem_schurPairs] at hp
    rcases hp with ⟨huSap, hu0, hvSap, hv0, huvle, huvSap⟩
    have hupos : 0 < u := Nat.pos_of_ne_zero hu0
    have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hu_ne_y : u ≠ x + P.mult := by
      intro huy
      have hle := treeEdge_apery_le_y h hxm huvSap
      omega
    have hv_ne_y : v ≠ x + P.mult := by
      intro hvy
      have hle := treeEdge_apery_le_y h hxm huvSap
      omega
    have huP_ap : u ∈ P.apery := by
      rcases (treeEdge_mem_S_apery_iff h hxm).1 huSap with h | h
      · exact absurd h hu_ne_y
      · exact h.1
    have huPx : u ≠ x := by
      rcases (treeEdge_mem_S_apery_iff h hxm).1 huSap with h | h
      · exact absurd h hu_ne_y
      · exact h.2
    have hvP_ap : v ∈ P.apery := by
      rcases (treeEdge_mem_S_apery_iff h hxm).1 hvSap with h | h
      · exact absurd h hv_ne_y
      · exact h.1
    have hvPx : v ≠ x := by
      rcases (treeEdge_mem_S_apery_iff h hxm).1 hvSap with h | h
      · exact absurd h hv_ne_y
      · exact h.2
    rw [Finset.mem_union]
    rcases (treeEdge_mem_S_apery_iff h hxm).1 huvSap with huvy | ⟨huvP, huvx⟩
    · right
      exact mem_newEdges.mpr ⟨huP_ap, huPx, hvP_ap, hvPx, huvle, huvy⟩
    · left
      rw [NS.eliahouEdges]
      exact NS.mem_schurPairs.mpr ⟨huP_ap, hu0, hvP_ap, hv0, huvle, huvP⟩
  · intro hp
    rw [Finset.mem_union] at hp
    rcases hp with hpP | hpN
    · rw [NS.eliahouEdges, NS.mem_schurPairs] at hpP
      rcases hpP with ⟨huP, hu0, hvP, hv0, huvle, huvP⟩
      have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
      have hu_ne_x : u ≠ x := by
        intro hux
        exact treeEdge_x_add_not_mem_P_apery h hvP hv0 (by rwa [← hux])
      have hv_ne_x : v ≠ x := by
        intro hvx
        have hsum : x + u ∈ P.apery := by
          rw [Nat.add_comm]
          rwa [← hvx]
        exact treeEdge_x_add_not_mem_P_apery h huP hu0 hsum
      have huSap : u ∈ S.apery :=
        (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨huP, hu_ne_x⟩)
      have hvSap : v ∈ S.apery :=
        (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨hvP, hv_ne_x⟩)
      have huv_ne_x : u + v ≠ x := by
        intro heq
        have huPS := ((P.mem_apery).1 huP).1
        have hvPS := ((P.mem_apery).1 hvP).1
        exact (treeEdge_x_primitive h).2.2 u v huPS hvPS hupos hvpos heq.symm
      have huvSap : u + v ∈ S.apery :=
        (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨huvP, huv_ne_x⟩)
      rw [NS.eliahouEdges]
      exact NS.mem_schurPairs.mpr ⟨huSap, hu0, hvSap, hv0, huvle, huvSap⟩
    · rw [mem_newEdges] at hpN
      rcases hpN with ⟨huP, huPx, hvP, hvPx, huvle, huvy⟩
      have huSap : u ∈ S.apery :=
        (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨huP, huPx⟩)
      have hvSap : v ∈ S.apery :=
        (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨hvP, hvPx⟩)
      have huvSap : u + v ∈ S.apery := by
        rw [huvy]
        exact (treeEdge_mem_S_apery_iff h hxm).2 (Or.inl rfl)
      have hu0 : u ≠ 0 := by
        intro h0
        apply treeEdge_y_not_mem_P_apery h
        have hveq : v = x + P.mult := by omega
        rwa [← hveq]
      have hv0 : v ≠ 0 := by
        intro h0
        apply treeEdge_y_not_mem_P_apery h
        have hueq : u = x + P.mult := by omega
        rwa [← hueq]
      rw [NS.eliahouEdges]
      exact NS.mem_schurPairs.mpr ⟨huSap, hu0, hvSap, hv0, huvle, huvSap⟩

lemma treeEdge_eliahouEdges_subset (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    P.eliahouEdges ⊆ S.eliahouEdges := by
  rw [treeEdge_eliahouEdges_eq h hxm]
  exact Finset.subset_union_left

lemma treeEdge_eliahouLoops_subset (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    P.eliahouLoops ⊆ S.eliahouLoops := by
  intro p hp
  rw [NS.eliahouLoops, Finset.mem_filter] at hp ⊢
  exact ⟨treeEdge_eliahouEdges_subset h hxm hp.1, hp.2⟩

/-- Vertex monotonicity along a fixed-multiplicity tree edge. -/
lemma treeEdge_eliahouVertices_subset (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    P.eliahouVertices ⊆ S.eliahouVertices := by
  intro u hu
  rw [NS.eliahouVertices, Finset.mem_filter] at hu
  rcases hu with ⟨huap, hu0, y, hyap, hy0, hxyap⟩
  rw [NS.eliahouVertices, Finset.mem_filter]
  have hedge_of_le : ∀ {a b : ℕ}, a ≤ b → a ∈ P.apery → a ≠ 0 →
      b ∈ P.apery → b ≠ 0 → a + b ∈ P.apery →
      a ∈ S.apery ∧ a ≠ 0 ∧ b ∈ S.apery ∧ b ≠ 0 ∧
        a ≤ b ∧ a + b ∈ S.apery := by
    intro a b hle ha ha0 hb hb0 hsum
    have hpP : (a, b) ∈ P.eliahouEdges := by
      rw [NS.eliahouEdges]
      exact NS.mem_schurPairs.mpr ⟨ha, ha0, hb, hb0, hle, hsum⟩
    have hpS := treeEdge_eliahouEdges_subset h hxm hpP
    rw [NS.eliahouEdges, NS.mem_schurPairs] at hpS
    exact hpS
  rcases le_total u y with huy | hyu
  · have h := hedge_of_le huy huap hu0 hyap hy0 hxyap
    exact ⟨h.1, h.2.1, y, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · have h := hedge_of_le hyu hyap hy0 huap hu0 (by rwa [Nat.add_comm])
    refine ⟨h.2.2.1, h.2.2.2.1, y, h.1, h.2.1, ?_⟩
    rw [Nat.add_comm]
    exact h.2.2.2.2.2

/-- Pairs in `newEdges P x` give decompositions of `x + m` in `S`. -/
lemma treeEdge_newEdges_iff_decomposable_y (h : IsTreeEdgeAt P S x)
    (hxm : x ≠ P.mult) :
    (newEdges P x).Nonempty ↔ S.IsDecomposable (x + P.mult) := by
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_newEdges] at hp
    rcases p with ⟨u, v⟩
    rcases hp with ⟨huP, huPx, hvP, hvPx, huvle, huvy⟩
    have huSap : u ∈ S.apery :=
      (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨huP, huPx⟩)
    have hvSap : v ∈ S.apery :=
      (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨hvP, hvPx⟩)
    have hu0 : u ≠ 0 := by
      intro h0
      apply treeEdge_y_not_mem_P_apery h
      have hveq : v = x + P.mult := by omega
      rwa [← hveq]
    have hv0 : v ≠ 0 := by
      intro h0
      apply treeEdge_y_not_mem_P_apery h
      have hueq : u = x + P.mult := by omega
      rwa [← hueq]
    refine ⟨u, ((S.mem_apery).1 huSap).1, Nat.pos_of_ne_zero hu0,
      v, ((S.mem_apery).1 hvSap).1, Nat.pos_of_ne_zero hv0, ?_⟩
    exact huvy.symm
  · intro hdec
    rcases hdec with ⟨a, haS, hapos, b, hbS, hbpos, hab⟩
    have hySap : x + P.mult ∈ S.apery :=
      (treeEdge_mem_S_apery_iff h hxm).2 (Or.inl rfl)
    have haSap : a ∈ S.apery :=
      (S.mem_apery).2 (NS.isApery_left_of_add ((S.mem_apery).1 hySap)
        haS hbS hapos hbpos hab)
    have hbSap : b ∈ S.apery :=
      (S.mem_apery).2 (NS.isApery_right_of_add ((S.mem_apery).1 hySap)
        haS hbS hapos hbpos hab)
    have ha_y : a ≠ x + P.mult := by omega
    have hb_y : b ≠ x + P.mult := by omega
    have ha_info := (treeEdge_mem_S_apery_iff h hxm).1 haSap
    have hb_info := (treeEdge_mem_S_apery_iff h hxm).1 hbSap
    have haP : a ∈ P.apery ∧ a ≠ x := by
      rcases ha_info with h | h
      · exact absurd h ha_y
      · exact h
    have hbP : b ∈ P.apery ∧ b ≠ x := by
      rcases hb_info with h | h
      · exact absurd h hb_y
      · exact h
    rcases le_total a b with hle | hle
    · refine ⟨(a, b), ?_⟩
      exact mem_newEdges.mpr ⟨haP.1, haP.2, hbP.1, hbP.2, hle, hab.symm⟩
    · refine ⟨(b, a), ?_⟩
      refine mem_newEdges.mpr ⟨hbP.1, hbP.2, haP.1, haP.2, hle, ?_⟩
      rw [Nat.add_comm]
      exact hab.symm

/-- Decomposable Apéry sets along a fixed-multiplicity tree edge:
`X(S) ∩ D(S)` is `X(P) ∩ D(P)` plus `x + m` when the latter is decomposable. -/
lemma treeEdge_decomposableApery_eq (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.decomposableApery = P.decomposableApery ∪
      (if S.IsDecomposable (x + P.mult) then {x + P.mult} else ∅) := by
  ext z
  simp only [NS.decomposableApery, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hz
    rcases hz with ⟨hzSap, hzdec⟩
    by_cases hzy : z = x + P.mult
    · right
      have hydec : S.IsDecomposable (x + P.mult) := by rwa [← hzy]
      rw [if_pos hydec]
      exact Finset.mem_singleton.mpr hzy
    · left
      have hzinfo := (treeEdge_mem_S_apery_iff h hxm).1 hzSap
      have hzP : z ∈ P.apery ∧ z ≠ x := by
        rcases hzinfo with h | h
        · exact absurd h hzy
        · exact h
      refine ⟨hzP.1, ?_⟩
      rcases hzdec with ⟨a, haS, hapos, b, hbS, hbpos, hab⟩
      have haP : a ∈ P := ((treeEdge_mem_S_iff h a).1 haS).1
      have hbP : b ∈ P := ((treeEdge_mem_S_iff h b).1 hbS).1
      exact ⟨a, haP, hapos, b, hbP, hbpos, hab⟩
  · rintro (hzP | hzif)
    · rcases hzP with ⟨hzPap, hzPdec⟩
      have hzPmac := (P.mem_apery).1 hzPap
      have hzPpos : 0 < z := by
        by_contra h0
        have heq0 : z = 0 := Nat.eq_zero_of_not_pos h0
        rw [heq0] at hzPmac
        -- 0 ∈ P.apery but not decomposable
        rcases hzPdec with ⟨a, haP, hapos, b, hbP, hbpos, hab⟩
        omega
      have hzx : z ≠ x := by
        intro hzx
        rcases hzPdec with ⟨a, haP, hapos, b, hbP, hbpos, hab⟩
        exact (treeEdge_x_primitive h).2.2 a b haP hbP hapos hbpos (by omega)
      have hzSap : z ∈ S.apery :=
        (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨hzPap, hzx⟩)
      -- transfer the decomposition
      rcases hzPdec with ⟨a, haP, hapos, b, hbP, hbpos, hab⟩
      have haPap : a ∈ P.apery :=
        (P.mem_apery).2 (NS.isApery_left_of_add ((P.mem_apery).1 hzPap)
          haP hbP hapos hbpos hab)
      have hbPap : b ∈ P.apery :=
        (P.mem_apery).2 (NS.isApery_right_of_add ((P.mem_apery).1 hzPap)
          haP hbP hapos hbpos hab)
      have ha0 : a ≠ 0 := Nat.ne_of_gt hapos
      have hb0 : b ≠ 0 := Nat.ne_of_gt hbpos
      have hax : a ≠ x := by
        intro hax
        have hsum : x + b ∈ P.apery := by
          rw [← hax, ← hab]
          exact hzPap
        exact treeEdge_x_add_not_mem_P_apery h hbPap hb0 hsum
      have hbx : b ≠ x := by
        intro hbx
        have hsum : x + a ∈ P.apery := by
          rw [← hbx, Nat.add_comm, ← hab]
          exact hzPap
        exact treeEdge_x_add_not_mem_P_apery h haPap ha0 hsum
      have haS : a ∈ S := (treeEdge_mem_S_iff h a).2 ⟨haP, hax⟩
      have hbS : b ∈ S := (treeEdge_mem_S_iff h b).2 ⟨hbP, hbx⟩
      refine ⟨hzSap, ?_⟩
      exact ⟨a, haS, hapos, b, hbS, hbpos, hab⟩
    · by_cases hydec : S.IsDecomposable (x + P.mult)
      · rw [if_pos hydec] at hzif
        have hzy : z = x + P.mult := Finset.mem_singleton.mp hzif
        rw [hzy]
        exact ⟨(treeEdge_mem_S_apery_iff h hxm).2 (Or.inl rfl), hydec⟩
      · rw [if_neg hydec] at hzif
        exact absurd hzif (Finset.notMem_empty z)

lemma treeEdge_decomposableApery_card (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.decomposableApery.card = P.decomposableApery.card +
      (if S.IsDecomposable (x + P.mult) then 1 else 0) := by
  rw [treeEdge_decomposableApery_eq h hxm]
  have hdisj : Disjoint P.decomposableApery
      (if S.IsDecomposable (x + P.mult) then {x + P.mult} else ∅) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzP : z ∈ P.apery := (Finset.mem_filter.mp hz1).1
    by_cases hy : S.IsDecomposable (x + P.mult)
    · rw [if_pos hy] at hz2
      have hzy : z = x + P.mult := Finset.mem_singleton.mp hz2
      rw [hzy] at hzP
      exact treeEdge_y_not_mem_P_apery h hzP
    · rw [if_neg hy] at hz2
      exact Finset.notMem_empty z hz2
  rw [Finset.card_union_of_disjoint hdisj]
  by_cases hy : S.IsDecomposable (x + P.mult)
  · rw [if_pos hy, if_pos hy, Finset.card_singleton]
  · rw [if_neg hy, if_neg hy, Finset.card_empty]

lemma treeEdge_decomposableApery_diff_eq_one_iff (h : IsTreeEdgeAt P S x)
    (hxm : x ≠ P.mult) :
    S.decomposableApery.card - P.decomposableApery.card = 1 ↔
      (newEdges P x).Nonempty := by
  rw [treeEdge_newEdges_iff_decomposable_y h hxm]
  have hcard := treeEdge_decomposableApery_card h hxm
  by_cases hy : S.IsDecomposable (x + P.mult)
  · rw [if_pos hy] at hcard
    constructor
    · intro _; exact hy
    · intro _; omega
  · rw [if_neg hy] at hcard
    constructor
    · intro hdiff; omega
    · intro h; exact absurd h hy

/-- **Corollary `cor:graphrec`**: monotonicity of `|E|`, `|V|`, loop count,
and the exact criterion for the decomposable-Apéry count to increase by one. -/
theorem cor_graphrec (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    P.eliahouEdges.card ≤ S.eliahouEdges.card ∧
    P.eliahouVertices.card ≤ S.eliahouVertices.card ∧
    P.eliahouLoops.card ≤ S.eliahouLoops.card ∧
    (S.decomposableApery.card - P.decomposableApery.card = 1 ↔
      (newEdges P x).Nonempty) := by
  refine ⟨Finset.card_le_card (treeEdge_eliahouEdges_subset h hxm),
    Finset.card_le_card (treeEdge_eliahouVertices_subset h hxm),
    Finset.card_le_card (treeEdge_eliahouLoops_subset h hxm),
    treeEdge_decomposableApery_diff_eq_one_iff h hxm⟩

/-! ## New vertices (`thm:newvertices`) -/

lemma treeEdge_x_mem_maximalQ (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    x ∈ P.maximalQ := by
  have hxap := treeEdge_x_mem_P_apery h hxm
  have hxpos := treeEdge_x_pos h
  have hxQ : x ∈ P.Q := (NS.mem_Q).2 ⟨hxap, Nat.ne_of_gt hxpos⟩
  rw [NS.maximalQ]
  refine Finset.mem_filter.mpr ⟨hxQ, ?_⟩
  intro hnon
  rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
  have hzap := (NS.mem_Q).1 hzQ |>.1
  have hzle := P.apery_le_frob_add_mult hzap
  have hdiffpos : 0 < z - x := Nat.sub_pos_of_lt hxz
  have hdiffge : P.mult ≤ z - x := P.mult_le hdiff hdiffpos
  have hmx := treeEdge_mult_le_x h
  have hcf : P.conductor = P.frob + 1 := rfl
  have hcx := treeEdge_conductor_le_x h
  omega

lemma treeEdge_PF_lt_x (h : IsTreeEdgeAt P S x) {f : ℕ} (hf : f ∈ PF P) :
    f < x := by
  have hfP := (Paper16.mem_PF).1 hf
  have hle := P.le_frob hfP.1
  have hcx := treeEdge_conductor_le_x h
  have hcf : P.conductor = P.frob + 1 := rfl
  omega

/-- **Theorem `thm:newvertices`**:
`V(G(S)) \ V(G(P)) = {f + m : f ∈ PF(P) \ {x - m}, x - f ∈ S}`. -/
theorem treeEdge_newvertices (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.eliahouVertices \ P.eliahouVertices =
      (((PF P).erase (x - P.mult)).filter (fun f => x - f ∈ S)).image
        (fun f => f + P.mult) := by
  ext v
  rw [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · intro hv
    rcases hv with ⟨hvSV, hvnotPV⟩
    rw [NS.eliahouVertices, Finset.mem_filter] at hvSV
    rcases hvSV with ⟨hvSap, hv0, u, huSap, hu0, hvuSap⟩
    have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hupos : 0 < u := Nat.pos_of_ne_zero hu0
    have huvSap : u + v ∈ S.apery := by
      simpa [Nat.add_comm] using hvuSap
    have hv_ne_y : v ≠ x + P.mult := by
      intro hvy
      have hle := treeEdge_apery_le_y h hxm huvSap
      omega
    have hu_ne_y : u ≠ x + P.mult := by
      intro huy
      have hle := treeEdge_apery_le_y h hxm huvSap
      omega
    have hv_info := (treeEdge_mem_S_apery_iff h hxm).1 hvSap
    have hu_info := (treeEdge_mem_S_apery_iff h hxm).1 huSap
    have hvP : v ∈ P.apery := by
      rcases hv_info with h | h
      · exact absurd h hv_ne_y
      · exact h.1
    have hvPx : v ≠ x := by
      rcases hv_info with h | h
      · exact absurd h hv_ne_y
      · exact h.2
    have huP : u ∈ P.apery := by
      rcases hu_info with h | h
      · exact absurd h hu_ne_y
      · exact h.1
    have huPx : u ≠ x := by
      rcases hu_info with h | h
      · exact absurd h hu_ne_y
      · exact h.2
    have hvQ : v ∈ P.Q := (NS.mem_Q).2 ⟨hvP, hv0⟩
    have hvmax : v ∈ P.maximalQ := by
      rw [NS.maximalQ]
      refine Finset.mem_filter.mpr ⟨hvQ, ?_⟩
      intro hnon
      have hvPV : v ∈ P.eliahouVertices := by
        rw [NS.eliahouVertices_eq_nonMaximalQ, NS.nonMaximalQ]
        exact Finset.mem_filter.mpr ⟨hvQ, hnon⟩
      exact hvnotPV hvPV
    rcases (Paper16.maximalQ_iff_PF_add_mult P v).1 hvmax with ⟨f, hfPF, hfeq⟩
    have hmx := treeEdge_mult_le_x h
    have hf_ne_xm : f ≠ x - P.mult := by
      intro hfsub
      apply hvPx
      omega
    have huv_eq_y : u + v = x + P.mult := by
      by_contra huvne
      rcases (treeEdge_mem_S_apery_iff h hxm).1 huvSap with hy | ⟨huvP, huvx⟩
      · exact huvne hy
      · apply hvnotPV
        rw [NS.eliahouVertices, Finset.mem_filter]
        refine ⟨hvP, hv0, u, huP, hu0, ?_⟩
        simpa [Nat.add_comm] using huvP
    have hxsub : x - f = u := by
      have hf_lt := treeEdge_PF_lt_x h hfPF
      omega
    have hxfS : x - f ∈ S := by
      rw [hxsub]
      exact ((S.mem_apery).1 huSap).1
    refine ⟨f, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hf_ne_xm, hfPF⟩, hxfS⟩
    · exact hfeq.symm
  · rintro ⟨f, hfmem, rfl⟩
    rw [Finset.mem_filter, Finset.mem_erase] at hfmem
    rcases hfmem with ⟨⟨hf_ne, hfPF⟩, hxfS⟩
    have hf_lt := treeEdge_PF_lt_x h hfPF
    have hf_gap : f ∉ P := (Paper16.mem_PF).1 hfPF |>.1
    have hfpos : 0 < f := by
      by_contra h0
      have hf0 : f = 0 := Nat.eq_zero_of_not_pos h0
      exact hf_gap (by rw [hf0]; exact P.zero_mem)
    have hwPmax : f + P.mult ∈ P.maximalQ :=
      (Paper16.maximalQ_iff_PF_add_mult P (f + P.mult)).2 ⟨f, hfPF, rfl⟩
    have hw_ap : f + P.mult ∈ P.apery := by
      rw [NS.maximalQ] at hwPmax
      exact ((NS.mem_Q).1 (Finset.mem_filter.mp hwPmax).1).1
    have hwpos : 0 < f + P.mult := by omega
    have hw_ne_x : f + P.mult ≠ x := by
      intro heq
      apply hf_ne
      have hmx := treeEdge_mult_le_x h
      omega
    have hwSap : f + P.mult ∈ S.apery :=
      (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨hw_ap, hw_ne_x⟩)
    have haS : x - f ∈ S := hxfS
    have haP : x - f ∈ P := ((treeEdge_mem_S_iff h (x - f)).1 haS).1
    have hapos : 0 < x - f := Nat.sub_pos_of_lt hf_lt
    have ha_prim : P.IsPrimitive (x - f) := by
      refine ⟨haP, hapos, ?_⟩
      intro u w huP hwP hu_p hw_p huveq
      have hfuP : f + u ∈ P := (Paper16.mem_PF).1 hfPF |>.2 u huP hu_p
      have hxeq : x = (f + u) + w := by omega
      exact (treeEdge_x_primitive h).2.2 (f + u) w hfuP hwP
        (by omega) hw_p hxeq
    have ha_ne_m : x - f ≠ P.mult := by
      intro haeq
      apply hf_ne
      have hmx := treeEdge_mult_le_x h
      omega
    have haPap : x - f ∈ P.apery :=
      (P.mem_apery).2 (NS.isApery_of_primitive_ne_mult ha_prim ha_ne_m)
    have ha_ne_x : x - f ≠ x := by omega
    have haSap : x - f ∈ S.apery :=
      (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨haPap, ha_ne_x⟩)
    have hwSV : f + P.mult ∈ S.eliahouVertices := by
      rw [NS.eliahouVertices, Finset.mem_filter]
      refine ⟨hwSap, Nat.ne_of_gt hwpos, x - f, haSap, Nat.ne_of_gt hapos, ?_⟩
      have hsum : (f + P.mult) + (x - f) = x + P.mult := by omega
      rw [hsum]
      exact (treeEdge_mem_S_apery_iff h hxm).2 (Or.inl rfl)
    have hw_not_PV : f + P.mult ∉ P.eliahouVertices := by
      rw [NS.eliahouVertices_eq_nonMaximalQ]
      intro hmem
      have hnon := (Finset.mem_filter.mp hmem).2
      rw [NS.maximalQ] at hwPmax
      exact (Finset.mem_filter.mp hwPmax).2 hnon
    exact ⟨hwSV, hw_not_PV⟩

/-! ## Type drop (`thm:typedrop`) and the dichotomy (`thm:dichotomy`) -/

lemma newEdges_disjoint_eliahouEdges (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    Disjoint P.eliahouEdges (newEdges P x) := by
  rw [Finset.disjoint_left]
  intro p hpP hpN
  rw [NS.eliahouEdges, NS.mem_schurPairs] at hpP
  rw [mem_newEdges] at hpN
  have hsum : p.1 + p.2 ∈ P.apery := hpP.2.2.2.2.2
  have heq : p.1 + p.2 = x + P.mult := hpN.2.2.2.2.2
  rw [heq] at hsum
  exact treeEdge_y_not_mem_P_apery h hsum

lemma treeEdge_eliahouEdges_card (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.eliahouEdges.card = P.eliahouEdges.card + (newEdges P x).card := by
  rw [treeEdge_eliahouEdges_eq h hxm,
    Finset.card_union_of_disjoint (newEdges_disjoint_eliahouEdges h hxm)]

lemma treeEdge_eliahouEdges_card_diff (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    S.eliahouEdges.card - P.eliahouEdges.card = (newEdges P x).card := by
  have hc := treeEdge_eliahouEdges_card h hxm
  have hle : P.eliahouEdges.card ≤ S.eliahouEdges.card :=
    Finset.card_le_card (treeEdge_eliahouEdges_subset h hxm)
  omega

lemma treeEdge_rEdge_zero_iff_newEdges_nonempty (h : IsTreeEdgeAt P S x)
    (hxm : x ≠ P.mult) :
    rEdge P S = 0 ↔ (newEdges P x).Nonempty := by
  rw [treeEdge_rEdge_eq_zero_iff h hxm,
    ← treeEdge_y_decomposable_iff_not_primitive h,
    ← treeEdge_newEdges_iff_decomposable_y h hxm]

/-- Every new vertex is an endpoint of an edge in `N`. -/
lemma treeEdge_newvertex_endpoint_newEdges (h : IsTreeEdgeAt P S x)
    (hxm : x ≠ P.mult) {w : ℕ}
    (hw : w ∈ S.eliahouVertices \ P.eliahouVertices) :
    ∃ p ∈ newEdges P x, w = p.1 ∨ w = p.2 := by
  rw [treeEdge_newvertices h hxm] at hw
  rw [Finset.mem_image] at hw
  rcases hw with ⟨f, hfmem, rfl⟩
  rw [Finset.mem_filter, Finset.mem_erase] at hfmem
  rcases hfmem with ⟨⟨hf_ne, hfPF⟩, hxfS⟩
  have hf_lt := treeEdge_PF_lt_x h hfPF
  have hf_gap : f ∉ P := (Paper16.mem_PF).1 hfPF |>.1
  have hfpos : 0 < f := by
    by_contra h0
    have hf0 : f = 0 := Nat.eq_zero_of_not_pos h0
    exact hf_gap (by rw [hf0]; exact P.zero_mem)
  have hwPmax : f + P.mult ∈ P.maximalQ :=
    (Paper16.maximalQ_iff_PF_add_mult P (f + P.mult)).2 ⟨f, hfPF, rfl⟩
  have hw_ap : f + P.mult ∈ P.apery := by
    rw [NS.maximalQ] at hwPmax
    exact ((NS.mem_Q).1 (Finset.mem_filter.mp hwPmax).1).1
  have hwpos : 0 < f + P.mult := by omega
  have hw_ne_x : f + P.mult ≠ x := by
    intro heq
    apply hf_ne
    have hmx := treeEdge_mult_le_x h
    omega
  have haS : x - f ∈ S := hxfS
  have haP : x - f ∈ P := ((treeEdge_mem_S_iff h (x - f)).1 haS).1
  have hapos : 0 < x - f := Nat.sub_pos_of_lt hf_lt
  have ha_prim : P.IsPrimitive (x - f) := by
    refine ⟨haP, hapos, ?_⟩
    intro u w huP hwP hu_p hw_p huveq
    have hfuP : f + u ∈ P := (Paper16.mem_PF).1 hfPF |>.2 u huP hu_p
    have hxeq : x = (f + u) + w := by omega
    exact (treeEdge_x_primitive h).2.2 (f + u) w hfuP hwP
      (by omega) hw_p hxeq
  have ha_ne_m : x - f ≠ P.mult := by
    intro haeq
    apply hf_ne
    have hmx := treeEdge_mult_le_x h
    omega
  have haPap : x - f ∈ P.apery :=
    (P.mem_apery).2 (NS.isApery_of_primitive_ne_mult ha_prim ha_ne_m)
  have ha_ne_x : x - f ≠ x := by omega
  have haSap : x - f ∈ S.apery :=
    (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨haPap, ha_ne_x⟩)
  have hwSap : f + P.mult ∈ S.apery :=
    (treeEdge_mem_S_apery_iff h hxm).2 (Or.inr ⟨hw_ap, hw_ne_x⟩)
  have ha0 : x - f ≠ 0 := Nat.ne_of_gt hapos
  have hw0 : f + P.mult ≠ 0 := Nat.ne_of_gt hwpos
  have hsum : (x - f) + (f + P.mult) = x + P.mult := by omega
  rcases le_total (x - f) (f + P.mult) with hle | hle
  · refine ⟨(x - f, f + P.mult), ?_, Or.inr rfl⟩
    exact mem_newEdges.mpr ⟨haPap, ha_ne_x, hw_ap, hw_ne_x, hle, hsum⟩
  · refine ⟨(f + P.mult, x - f), ?_, Or.inl rfl⟩
    refine mem_newEdges.mpr ⟨hw_ap, hw_ne_x, haPap, ha_ne_x, hle, ?_⟩
    rw [Nat.add_comm]
    exact hsum


private lemma card_diff_eq_type_diff {mS mP tS tP cS cP : ℕ}
    (hcS : cS = mS - 1 - tS) (hcP : cP = mP - 1 - tP)
    (htS : tS ≤ mS - 1) (htP : tP ≤ mP - 1)
    (hm : mS = mP) (hle : tS ≤ tP) : cS - cP = tP - tS := by
  omega

/-- **Theorem `thm:typedrop`**: for a fixed-multiplicity edge with `r = 0`,
`0 ≤ |V(S)| - |V(P)| = t(P) - t(S) ≤ 2|N| = 2(|E(S)| - |E(P)|)`. -/
theorem thm_typedrop (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult)
    (hr : rEdge P S = 0) :
    S.eliahouVertices.card - P.eliahouVertices.card = type P - type S ∧
    S.eliahouVertices.card - P.eliahouVertices.card ≤ 2 * (newEdges P x).card ∧
    2 * (newEdges P x).card =
      2 * (S.eliahouEdges.card - P.eliahouEdges.card) := by
  have hsubV := treeEdge_eliahouVertices_subset h hxm
  have hdiffV : S.eliahouVertices.card - P.eliahouVertices.card =
      (S.eliahouVertices \ P.eliahouVertices).card := by
    have h := Finset.card_sdiff_add_card_eq_card hsubV
    omega
  have hbound : (S.eliahouVertices \ P.eliahouVertices).card ≤
      2 * (newEdges P x).card := by
    have hsub : S.eliahouVertices \ P.eliahouVertices ⊆
        (newEdges P x).biUnion (fun p => ({p.1, p.2} : Finset ℕ)) := by
      intro w hw
      obtain ⟨p, hp, hwp⟩ := treeEdge_newvertex_endpoint_newEdges h hxm hw
      rw [Finset.mem_biUnion]
      refine ⟨p, hp, ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact hwp
    calc (S.eliahouVertices \ P.eliahouVertices).card
        ≤ ((newEdges P x).biUnion (fun p => ({p.1, p.2} : Finset ℕ))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ newEdges P x, ({p.1, p.2} : Finset ℕ).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ newEdges P x, 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hle2 : ({p.1, p.2} : Finset ℕ).card ≤ 2 := by
            have h := Finset.card_insert_le p.1 ({p.2} : Finset ℕ)
            rw [Finset.card_singleton] at h
            exact h
          exact hle2
      _ = 2 * (newEdges P x).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have htype : S.eliahouVertices.card - P.eliahouVertices.card = type P - type S := by
    have hcS := NS.card_eliahouVertices S
    have hcP := NS.card_eliahouVertices P
    rw [Paper16.card_maximalQ_eq_type] at hcS hcP
    have htS : Paper16.type S ≤ S.mult - 1 := by
      rw [← Paper16.card_maximalQ_eq_type]
      exact le_trans (Finset.card_filter_le _ _) (by rw [NS.card_Q])
    have htP : Paper16.type P ≤ P.mult - 1 := by
      rw [← Paper16.card_maximalQ_eq_type]
      exact le_trans (Finset.card_filter_le _ _) (by rw [NS.card_Q])
    exact card_diff_eq_type_diff hcS hcP htS htP
      (treeEdge_mult_eq_of_ne h hxm) (treeEdge_type_le h hxm)
  have hE : 2 * (newEdges P x).card =
      2 * (S.eliahouEdges.card - P.eliahouEdges.card) := by
    rw [treeEdge_eliahouEdges_card_diff h hxm]
  exact ⟨htype, by rw [hdiffV]; exact hbound, hE⟩

/-- **Theorem `thm:dichotomy`**:
`r = 1 ↔ E(G(S)) = E(G(P)) ↔ |X(S) ∩ D(S)| = |X(P) ∩ D(P)|`. -/
theorem thm_dichotomy (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult) :
    (rEdge P S = 1 ↔ S.eliahouEdges = P.eliahouEdges) ∧
    (S.eliahouEdges = P.eliahouEdges ↔
      S.decomposableApery.card = P.decomposableApery.card) := by
  have hr01 := treeEdge_rEdge_zero_or_one h hxm
  have hr0 := treeEdge_rEdge_zero_iff_newEdges_nonempty h hxm
  have hNempty_of_r1 : rEdge P S = 1 → newEdges P x = ∅ := by
    intro h1
    by_contra hne
    have hnon : (newEdges P x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hzero := hr0.mpr hnon
    omega
  have hr1_of_Nempty : newEdges P x = ∅ → rEdge P S = 1 := by
    intro hemp
    rcases hr01 with h0 | h1
    · have hnon : (newEdges P x).Nonempty := hr0.mp h0
      rw [Finset.nonempty_iff_ne_empty] at hnon
      exact absurd hemp hnon
    · exact h1
  have hE_iff_N : S.eliahouEdges = P.eliahouEdges ↔ newEdges P x = ∅ := by
    constructor
    · intro heq
      have hcard := treeEdge_eliahouEdges_card h hxm
      rw [heq] at hcard
      have : (newEdges P x).card = 0 := by omega
      exact Finset.card_eq_zero.mp this
    · intro hemp
      rw [treeEdge_eliahouEdges_eq h hxm, hemp, Finset.union_empty]
  constructor
  · constructor
    · intro h1
      exact hE_iff_N.mpr (hNempty_of_r1 h1)
    · intro heq
      exact hr1_of_Nempty (hE_iff_N.mp heq)
  · constructor
    · intro heq
      have hemp := hE_iff_N.mp heq
      have hnotdec : ¬ S.IsDecomposable (x + P.mult) := by
        intro hdec
        have hnon := (treeEdge_newEdges_iff_decomposable_y h hxm).mpr hdec
        rw [Finset.nonempty_iff_ne_empty] at hnon
        exact hnon hemp
      have hcard := treeEdge_decomposableApery_card h hxm
      rw [if_neg hnotdec] at hcard
      omega
    · intro hcardeq
      apply hE_iff_N.mpr
      by_contra hneN
      have hnon : (newEdges P x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hneN
      have hdec := (treeEdge_newEdges_iff_decomposable_y h hxm).mp hnon
      have hcard := treeEdge_decomposableApery_card h hxm
      rw [if_pos hdec] at hcard
      omega

/-! ## Exact `W₀` transfer formula (`thm:w0transfer`) and bounds (`cor:w0drop`) -/

lemma q_ge_two_mult_lt_conductor (T : NS) (hq : 2 ≤ T.q) :
    T.mult < T.conductor := by
  have hcon := T.conductor_eq_q_mul_sub_rho
  have hrho := T.rho_lt_mult
  have hqm : 2 * T.mult ≤ T.q * T.mult := Nat.mul_le_mul_right T.mult hq
  omega

lemma Pleft_card_pos_of_q_ge_two (T : NS) (hq : 2 ≤ T.q) :
    0 < T.Pleft.card := by
  have hlt := q_ge_two_mult_lt_conductor T hq
  have hmprim : T.mult ∈ T.primitives :=
    (T.mem_primitives).2 (NS.isPrimitive_mult T)
  have hmem : T.mult ∈ T.Pleft := (T.mem_Pleft).2 ⟨hmprim, hlt⟩
  exact Finset.card_pos.mpr ⟨T.mult, hmem⟩

lemma kappa_pos_delta_pos (_h : IsTreeEdgeAt P S x) (hk : 0 < kappa P x) :
    1 ≤ delta P x := by
  unfold kappa at hk
  have hne : ((Pq P).filter (fun p => p < x)).Nonempty :=
    Finset.card_pos.mp hk
  rcases hne with ⟨p, hp⟩
  rw [Finset.mem_filter] at hp
  have hlev := ((P.mem_Plevel).1 hp.1).2.1
  have hc := ((P.inLevel_q_iff).1 hlev).1
  have hp_lt := hp.2
  unfold delta
  omega

/-- **Theorem `thm:w0transfer`**:
`W₀(S) - W₀(P) = δ(n-1) + κ(ℓ+δ-q) + q(r-1) - 1 + ε p_q(S)`. -/
theorem thm_w0transfer (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult)
    (_hq : 2 ≤ P.q) :
    S.W0 - P.W0 =
      (delta P x : ℤ) * ((P.Pleft.card : ℤ) - 1) +
      (kappa P x : ℤ) *
        ((P.L.card : ℤ) + (delta P x : ℤ) - (P.q : ℤ)) +
      (P.q : ℤ) * ((rEdge P S : ℤ) - 1) - 1 +
      (epsEdge P S : ℤ) * (S.p S.q : ℤ) := by
  have hn : (S.Pleft.card : ℤ) =
      (P.Pleft.card : ℤ) + (kappa P x : ℤ) := by
    exact_mod_cast treeEdge_Pleft_card h hxm
  have hl : (S.L.card : ℤ) = (P.L.card : ℤ) + (delta P x : ℤ) := by
    exact_mod_cast treeEdge_L_card h hxm
  have hqmono := treeEdge_q_mono h hxm
  have hqeq : S.q = P.q + epsEdge P S := by
    unfold epsEdge
    omega
  have hqz : (S.q : ℤ) = (P.q : ℤ) + (epsEdge P S : ℤ) := by
    exact_mod_cast hqeq
  have hd := treeEdge_dq_update h hxm
  have hrho := treeEdge_rho_update h hxm
  have hm := treeEdge_mult_eq_of_ne h hxm
  have hSpd := S.p_q_add_dq
  have hSz : (S.p S.q : ℤ) + (S.dq : ℤ) = (P.mult : ℤ) := by
    have h1 : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by exact_mod_cast hSpd
    rw [h1]
    exact_mod_cast hm
  have hSp : (S.p S.q : ℤ) =
      (P.mult : ℤ) - ((P.dq : ℤ) + 1 - (rEdge P S : ℤ) + (kappa P x : ℤ)) := by
    linarith
  unfold NS.W0
  rw [hn, hl, hqz, hd, hrho, hSp]
  ring

/-- **Corollary `cor:w0drop`**: the two sharp transfer bounds. -/
theorem cor_w0drop (h : IsTreeEdgeAt P S x) (hxm : x ≠ P.mult)
    (hq : 2 ≤ P.q) :
    (x + P.mult ∈ S.primitives → P.W0 - 1 ≤ S.W0) ∧
    (x + P.mult ∉ S.primitives → P.W0 - (P.q : ℤ) - 1 ≤ S.W0) := by
  have hnpos : 0 < P.Pleft.card := Pleft_card_pos_of_q_ge_two P hq
  have hn1 : (1 : ℤ) ≤ (P.Pleft.card : ℤ) := by exact_mod_cast hnpos
  have hdelta0 : (0 : ℤ) ≤ (delta P x : ℤ) := by positivity
  have hkappa0 : (0 : ℤ) ≤ (kappa P x : ℤ) := by positivity
  have hLq : (P.q : ℤ) ≤ (P.L.card : ℤ) := by
    exact_mod_cast Paper28Section2.q_le_L_card P
  have heps0 : (0 : ℤ) ≤ (epsEdge P S : ℤ) := by positivity
  have hpS0 : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
  have hterm1 : (0 : ℤ) ≤ (delta P x : ℤ) * ((P.Pleft.card : ℤ) - 1) :=
    mul_nonneg hdelta0 (by linarith)
  have hterm2 : (0 : ℤ) ≤ (kappa P x : ℤ) *
      ((P.L.card : ℤ) + (delta P x : ℤ) - (P.q : ℤ)) := by
    by_cases hk : kappa P x = 0
    · have hkz : (kappa P x : ℤ) = 0 := by exact_mod_cast hk
      rw [hkz, zero_mul]
    · have hkpos : 0 < kappa P x := Nat.pos_of_ne_zero hk
      have hdel1 := kappa_pos_delta_pos h hkpos
      have hdel1z : (1 : ℤ) ≤ (delta P x : ℤ) := by exact_mod_cast hdel1
      have hfac : (0 : ℤ) ≤ (P.L.card : ℤ) + (delta P x : ℤ) - (P.q : ℤ) := by
        linarith
      exact mul_nonneg hkappa0 hfac
  have htermE : (0 : ℤ) ≤ (epsEdge P S : ℤ) * (S.p S.q : ℤ) :=
    mul_nonneg heps0 hpS0
  have hD := thm_w0transfer h hxm hq
  constructor
  · intro hprim
    have hr1 : rEdge P S = 1 := (treeEdge_rEdge_eq_one_iff h hxm).2 hprim
    rw [hr1] at hD
    have htail : -(1 : ℤ) ≤
        (P.q : ℤ) * (((1 : ℕ) : ℤ) - 1) - 1 + (epsEdge P S : ℤ) * (S.p S.q : ℤ) := by
      norm_num
      linarith
    linarith
  · intro hnotprim
    have hr0 : rEdge P S = 0 := by
      have h01 := treeEdge_rEdge_zero_or_one h hxm
      rcases h01 with h0 | h1
      · exact h0
      · exfalso
        exact hnotprim ((treeEdge_rEdge_eq_one_iff h hxm).1 h1)
    rw [hr0] at hD
    have htail : -((P.q : ℤ)) - 1 ≤
        (P.q : ℤ) * (((0 : ℕ) : ℤ) - 1) - 1 + (epsEdge P S : ℤ) * (S.p S.q : ℤ) := by
      have : (P.q : ℤ) * (((0 : ℕ) : ℤ) - 1) = -(P.q : ℤ) := by ring
      linarith
    linarith

end TreeUpdates

end

end Paper19Section3
