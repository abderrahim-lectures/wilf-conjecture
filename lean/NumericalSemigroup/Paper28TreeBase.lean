import NumericalSemigroup.Basic

/-!
# Semigroup transforms A and B: basic definitions and general B-step theorems

This file formalizes the tree-transform part of Paper 28
(`papers/wilf-cross-domain-obstructions.tex`, Section "Tree transforms and leaves")
on top of `NumericalSemigroup.Basic`.

We define
* `IsSpecialGap S h`: special gaps `SG(S)`;
* `IsSubFrob S u`: the sub-Frobenius number `u(S) = max(H(S) \ {F(S)})`;
* `IsBStep S T`: `T = B(S) = (S U {u(S)}) \ {m(S)}` in the non-ordinary,
  non-almost-ordinary case (`m(S) < u(S)`);
* `IsAStep S T`: `T = A(S) = (S U {h}) \ {m(S)}` for
  `h = max(SG(S) \ {F(S)}) > m(S)`;
* `IsBLeaf S`: `S` has no B-child.

The main general results proved here are:
* `BStep_frob`, `BStep_conductor`, `BStep_L_card`, `BStep_genus`;
* `BStep_mult_lt`: a B-step strictly increases multiplicity;
* `BStep_embeddingDim_ge`: Cisto's Proposition 6.7, `e(B(S)) >= e(S)`;
* `BStep_W_eq` and `BStep_W_ge`: Lemma `lem:btransform`;
* `bleaf_reduction`: Lemma `lem:bleafreduction` by strong induction on multiplicity;
* `BChild_primitive_interval`: the necessary primitive-interval condition for a B-child;
* `AChild_special_gap_below_mult`: a necessary condition for an A-child.
-/

set_option linter.unusedVariables false

namespace NumericalSemigroup
namespace TreeTransforms

open scoped BigOperators
open Classical

/-- Membership from an explicit carrier equality. -/
lemma mem_of_carrier_eq {S : NS} {P : ℕ → Prop}
    (h : S.carrier = {x : ℕ | P x}) (x : ℕ) : x ∈ S ↔ P x := by
  change x ∈ S.carrier ↔ P x
  rw [h]
  rfl

/-! ## Special gaps and the sub-Frobenius number -/

/-- `h` is a special gap of `S`: `h ∉ S`, `2h ∈ S`, and `h+s ∈ S` for all
positive `s ∈ S`. -/
def IsSpecialGap (S : NS) (h : ℕ) : Prop :=
  h ∉ S ∧ 2 * h ∈ S ∧ ∀ s : ℕ, s ∈ S → 0 < s → h + s ∈ S

/-- `u` is the sub-Frobenius number of `S`: the largest gap different from
`F(S)`.  This predicate includes the statement that `u` is a gap and that
all other gaps below `F(S)` are at most `u`. -/
def IsSubFrob (S : NS) (u : ℕ) : Prop :=
  u ∉ S ∧ u ≠ S.frob ∧ ∀ v : ℕ, v ∉ S → v ≠ S.frob → v ≤ u

lemma IsSubFrob.lt_frob {S : NS} {u : ℕ} (hu : IsSubFrob S u) : u < S.frob := by
  have hle : u ≤ S.frob := S.le_frob hu.1
  exact lt_of_le_of_ne hle hu.2.1

lemma IsSubFrob.pos {S : NS} {u : ℕ} (hu : IsSubFrob S u) : 0 < u := by
  by_contra h
  have h0 : u = 0 := Nat.eq_zero_of_not_pos h
  apply hu.1
  rw [h0]
  exact S.zero_mem

/-! ## The transforms A and B as relations -/

/-- `IsBStep S T` means that `T` is the B-transform of `S`:
`T = (S ∪ {u}) \ {m(S)}` where `u` is the sub-Frobenius number of `S`
and `m(S) < u` (the non-ordinary, non-almost-ordinary case). -/
def IsBStep (S T : NS) : Prop :=
  ∃ u : ℕ, IsSubFrob S u ∧ S.mult < u ∧
    T.carrier = {x : ℕ | (x ∈ S ∧ x ≠ S.mult) ∨ x = u}

/-- `T` is a child of `S` in the B-tree iff `B(T) = S`. -/
def IsBChild (T S : NS) : Prop := IsBStep T S

/-- `S` is a leaf of the B-tree: it has no B-child. -/
def IsBLeaf (S : NS) : Prop := ¬ ∃ T : NS, IsBStep T S

/-- `IsAStep S T` means that `T` is the A-transform of `S`:
`T = (S ∪ {h}) \ {m(S)}` where `h = max(SG(S) \ {F(S)}) > m(S)`. -/
def IsAStep (S T : NS) : Prop :=
  ∃ h : ℕ, IsSpecialGap S h ∧ h ≠ S.frob ∧
    (∀ g : ℕ, IsSpecialGap S g → g ≠ S.frob → g ≤ h) ∧
    S.mult < h ∧
    T.carrier = {x : ℕ | (x ∈ S ∧ x ≠ S.mult) ∨ x = h}

/-! ## Invariants preserved by a B-step -/

lemma BStep_frob {S T : NS} (h : IsBStep S T) : T.frob = S.frob := by
  rcases h with ⟨u, hu, hmu, hcar⟩
  have huF : u < S.frob := hu.lt_frob
  have hFnot : S.frob ∉ T := by
    intro hmem
    rw [mem_of_carrier_eq hcar] at hmem
    rcases hmem with ⟨hS, _⟩ | heq
    · exact S.frob_not_mem hS
    · exact hu.2.1 heq.symm
  have hbound : ∀ n : ℕ, n ∉ T → n ≤ S.frob := by
    intro n hn
    by_contra hle
    have hgt : S.frob < n := Nat.lt_of_not_ge hle
    have hnS : n ∈ S := S.mem_of_conductor_le (by unfold NS.conductor; omega)
    have hnm : n ≠ S.mult := by omega
    apply hn
    rw [mem_of_carrier_eq hcar]
    exact Or.inl ⟨hnS, hnm⟩
  exact le_antisymm (hbound T.frob T.frob_not_mem) (T.le_frob hFnot)

lemma BStep_conductor {S T : NS} (h : IsBStep S T) : T.conductor = S.conductor := by
  unfold NS.conductor
  rw [BStep_frob h]

lemma BStep_L_card {S T : NS} (h : IsBStep S T) : T.L.card = S.L.card := by
  classical
  rcases h with ⟨u, hu, hmu, hcar⟩
  have huF : u < S.frob := hu.lt_frob
  have hc : T.conductor = S.conductor := BStep_conductor ⟨u, hu, hmu, hcar⟩
  have hmc : S.mult < S.conductor := by
    unfold NS.conductor; omega
  have huc : u < S.conductor := by
    unfold NS.conductor; omega
  have hL_eq : T.L = insert u (S.L.erase S.mult) := by
    ext x
    rw [NS.mem_L, hc, Finset.mem_insert, Finset.mem_erase, NS.mem_L]
    constructor
    · intro hx
      rcases hx with ⟨hxT, hxlt⟩
      rw [mem_of_carrier_eq hcar] at hxT
      rcases hxT with ⟨hxS, hxne⟩ | rfl
      · exact Or.inr ⟨hxne, hxS, hxlt⟩
      · exact Or.inl rfl
    · intro hx
      rcases hx with rfl | ⟨hxne, hxS, hxlt⟩
      · refine ⟨?_, huc⟩
        rw [mem_of_carrier_eq hcar]; exact Or.inr rfl
      · refine ⟨?_, hxlt⟩
        rw [mem_of_carrier_eq hcar]; exact Or.inl ⟨hxS, hxne⟩
  have hmL : S.mult ∈ S.L := by
    rw [S.mem_L]
    exact ⟨S.mult_mem, hmc⟩
  have hu_not_mem : u ∉ S.L.erase S.mult := by
    intro hmem
    rw [Finset.mem_erase] at hmem
    exact hu.1 ((S.mem_L).1 hmem.2).1
  rw [hL_eq, Finset.card_insert_of_notMem hu_not_mem]
  rw [← Finset.card_erase_add_one hmL]

lemma BStep_genus {S T : NS} (h : IsBStep S T) : T.genus = S.genus := by
  classical
  rcases h with ⟨u, hu, hmu, hcar⟩
  have hgaps : T.gapsFinset = insert S.mult (S.gapsFinset.erase u) := by
    ext x
    rw [NS.mem_gapsFinset, Finset.mem_insert, Finset.mem_erase, NS.mem_gapsFinset]
    constructor
    · intro hxT
      have hnotT : x ∉ T := hxT
      rw [mem_of_carrier_eq hcar] at hnotT
      by_cases hxm : x = S.mult
      · exact Or.inl hxm
      · refine Or.inr ⟨?_, ?_⟩
        · intro hxu
          exact hnotT (Or.inr hxu)
        · intro hxS
          exact hnotT (Or.inl ⟨hxS, hxm⟩)
    · intro hx
      rcases hx with rfl | ⟨hxu, hxS⟩
      · intro hmem
        rw [mem_of_carrier_eq hcar] at hmem
        rcases hmem with ⟨_, hne⟩ | heq
        · exact hne rfl
        · omega
      · intro hmem
        rw [mem_of_carrier_eq hcar] at hmem
        rcases hmem with ⟨hxS', _⟩ | heq
        · exact hxS hxS'
        · exact hxu heq
  have hu_gap : u ∈ S.gapsFinset := (S.mem_gapsFinset).2 hu.1
  have hm_notmem_erase : S.mult ∉ S.gapsFinset.erase u := by
    intro hmem
    rw [Finset.mem_erase] at hmem
    exact (S.mem_gapsFinset).1 hmem.2 S.mult_mem
  rw [NS.genus, NS.genus, hgaps, Finset.card_insert_of_notMem hm_notmem_erase]
  rw [← Finset.card_erase_add_one hu_gap]

lemma BStep_mult_lt {S T : NS} (h : IsBStep S T) : S.mult < T.mult := by
  rcases h with ⟨u, hu, hmu, hcar⟩
  have hmem : T.mult ∈ T := T.mult_mem
  rw [mem_of_carrier_eq hcar] at hmem
  rcases hmem with ⟨hmemS, hne⟩ | heq
  · have hle : S.mult ≤ T.mult := S.mult_le hmemS T.mult_pos
    exact lt_of_le_of_ne hle hne.symm
  · rw [heq]
    exact hmu

/-! ## Embedding dimension monotonicity for B (Cisto, Proposition 6.7) -/

lemma old_primitive_of_B {S T : NS} {u : ℕ}
    (hu : IsSubFrob S u) (hmu : S.mult < u)
    (hcar : T.carrier = {x : ℕ | (x ∈ S ∧ x ≠ S.mult) ∨ x = u})
    {p : ℕ} (hp : S.IsPrimitive p) (hpm : p ≠ S.mult)
    (hple : p ≤ S.mult + u) : T.IsPrimitive p := by
  rcases hp with ⟨hpS, hppos, hpno⟩
  have hpT : p ∈ T := by
    rw [mem_of_carrier_eq hcar]
    exact Or.inl ⟨hpS, hpm⟩
  refine ⟨hpT, hppos, ?_⟩
  intro y z hyT hzT hyp hzp heq
  rw [mem_of_carrier_eq hcar] at hyT hzT
  rcases hyT with ⟨hyS, hym⟩ | rfl
  · rcases hzT with ⟨hzS, hzm⟩ | rfl
    · exact hpno y z hyS hzS hyp hzp heq
    · have hle : S.mult ≤ y := S.mult_le hyS hyp
      have hlt : S.mult < y := lt_of_le_of_ne hle hym.symm
      omega
  · rcases hzT with ⟨hzS, hzm⟩ | rfl
    · have hle : S.mult ≤ z := S.mult_le hzS hzp
      have hlt : S.mult < z := lt_of_le_of_ne hle hzm.symm
      omega
    · omega

lemma primitive_gt_mul_add_subfrob {S : NS} {u p : ℕ}
    (hu : IsSubFrob S u) (hp : S.IsPrimitive p)
    (hgt : S.mult + u < p) : p = S.frob + S.mult := by
  rcases hp with ⟨hpS, hppos, hpno⟩
  have hpm_pos : 0 < p - S.mult := by omega
  have hsub_notS : p - S.mult ∉ S := by
    intro hsub
    have hdecomp : p = S.mult + (p - S.mult) := by omega
    exact hpno S.mult (p - S.mult) S.mult_mem hsub S.mult_pos hpm_pos hdecomp
  have hsub_gt_u : u < p - S.mult := by omega
  have hsub_le_F : p - S.mult ≤ S.frob := by
    by_contra hle
    have hbig : S.frob < p - S.mult := Nat.lt_of_not_ge hle
    have hmem : p - S.mult ∈ S :=
      S.mem_of_conductor_le (by unfold NS.conductor; omega)
    exact hsub_notS hmem
  have hsub_eq_F : p - S.mult = S.frob := by
    by_contra hne
    have hle := hu.2.2 (p - S.mult) hsub_notS hne
    omega
  omega

lemma new_primitive_subfrob {S T : NS} {u : ℕ}
    (hu : IsSubFrob S u) (hmu : S.mult < u)
    (hcar : T.carrier = {x : ℕ | (x ∈ S ∧ x ≠ S.mult) ∨ x = u}) :
    T.IsPrimitive u := by
  have huT : u ∈ T := by
    rw [mem_of_carrier_eq hcar]; exact Or.inr rfl
  have hupos : 0 < u := hu.pos
  refine ⟨huT, hupos, ?_⟩
  intro y z hyT hzT hyp hzp heq
  rw [mem_of_carrier_eq hcar] at hyT hzT
  rcases hyT with ⟨hyS, hym⟩ | rfl
  · rcases hzT with ⟨hzS, hzm⟩ | rfl
    · exact hu.1 (heq ▸ S.add_mem hyS hzS)
    · omega
  · rcases hzT with ⟨hzS, hzm⟩ | rfl
    · omega
    · omega

lemma new_primitive_two_mul {S T : NS} {u : ℕ}
    (hu : IsSubFrob S u) (hmu : S.mult < u)
    (hcar : T.carrier = {x : ℕ | (x ∈ S ∧ x ≠ S.mult) ∨ x = u}) :
    T.IsPrimitive (2 * S.mult) := by
  have hmpos : 0 < S.mult := S.mult_pos
  have h2mS : 2 * S.mult ∈ S := by
    rw [two_mul]
    exact S.add_mem S.mult_mem S.mult_mem
  have h2mT : 2 * S.mult ∈ T := by
    rw [mem_of_carrier_eq hcar]
    refine Or.inl ⟨h2mS, ?_⟩
    omega
  refine ⟨h2mT, by omega, ?_⟩
  intro y z hyT hzT hyp hzp heq
  rw [mem_of_carrier_eq hcar] at hyT hzT
  rcases hyT with ⟨hyS, hym⟩ | rfl
  · rcases hzT with ⟨hzS, hzm⟩ | rfl
    · have hyge : S.mult ≤ y := S.mult_le hyS hyp
      have hzge : S.mult ≤ z := S.mult_le hzS hzp
      have hyeq : y = S.mult := by omega
      exact hym hyeq
    · have hyge : S.mult ≤ y := S.mult_le hyS hyp
      have hygt : S.mult < y := lt_of_le_of_ne hyge hym.symm
      omega
  · rcases hzT with ⟨hzS, hzm⟩ | rfl
    · have hzge : S.mult ≤ z := S.mult_le hzS hzp
      have hzgt : S.mult < z := lt_of_le_of_ne hzge hzm.symm
      omega
    · omega

lemma two_mul_ne_subfrob {S : NS} {u : ℕ} (hu : IsSubFrob S u) :
    2 * S.mult ≠ u := by
  intro heq
  have hmem : u ∈ S := by
    rw [← heq, two_mul]
    exact S.add_mem S.mult_mem S.mult_mem
  exact hu.1 hmem

lemma BStep_embeddingDim_ge {S T : NS} (h : IsBStep S T) :
    S.embeddingDim ≤ T.embeddingDim := by
  classical
  rcases h with ⟨u, hu, hmu, hcar⟩
  let A : Finset ℕ :=
    S.primitives.filter (fun p => p ≠ S.mult ∧ p ≤ S.mult + u)
  have hA_sub_T : A ⊆ T.primitives := by
    intro p hpA
    rw [Finset.mem_filter] at hpA
    rcases hpA with ⟨hpP, hpm, hple⟩
    rw [NS.mem_primitives] at hpP ⊢
    exact old_primitive_of_B hu hmu hcar hpP hpm hple
  have hu_prim : u ∈ T.primitives := by
    rw [NS.mem_primitives]
    exact new_primitive_subfrob hu hmu hcar
  have h2m_prim : 2 * S.mult ∈ T.primitives := by
    rw [NS.mem_primitives]
    exact new_primitive_two_mul hu hmu hcar
  have h2m_notin_A : 2 * S.mult ∉ A := by
    rw [Finset.mem_filter]
    intro hcon
    rcases hcon with ⟨h2mP, _⟩
    rw [NS.mem_primitives] at h2mP
    rcases h2mP with ⟨hS, hpos, hno⟩
    have hmpos : 0 < S.mult := S.mult_pos
    have heq : 2 * S.mult = S.mult + S.mult := by omega
    exact hno S.mult S.mult S.mult_mem S.mult_mem hmpos hmpos heq
  have hu_notin_A : u ∉ A := by
    rw [Finset.mem_filter]
    intro hcon
    rcases hcon with ⟨huP, _⟩
    rw [NS.mem_primitives] at huP
    exact hu.1 huP.1
  have hu_ne_2m : u ≠ 2 * S.mult := by
    intro heq
    exact two_mul_ne_subfrob hu heq.symm
  let B : Finset ℕ := insert (2 * S.mult) (insert u A)
  have hB_sub_T : B ⊆ T.primitives := by
    intro p hpB
    rw [Finset.mem_insert, Finset.mem_insert] at hpB
    rcases hpB with rfl | rfl | hpA
    · exact h2m_prim
    · exact hu_prim
    · exact hA_sub_T hpA
  have hB_card : B.card = A.card + 2 := by
    have hnot1 : 2 * S.mult ∉ insert u A := by
      rw [Finset.mem_insert]
      rintro (heq | hmem)
      · exact hu_ne_2m heq.symm
      · exact h2m_notin_A hmem
    have hnot2 : u ∉ A := hu_notin_A
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]

  have hAle : A.card + 2 ≤ T.primitives.card := by
    rw [← hB_card]
    exact Finset.card_le_card hB_sub_T
  have hS_sub : S.primitives ⊆ insert S.mult (insert (S.frob + S.mult) A) := by
    intro p hpP
    rw [Finset.mem_insert, Finset.mem_insert]
    by_cases hpm : p = S.mult
    · exact Or.inl hpm
    · by_cases hple : p ≤ S.mult + u
      · right; right
        rw [Finset.mem_filter]
        exact ⟨hpP, hpm, hple⟩
      · right; left
        have hgt : S.mult + u < p := Nat.lt_of_not_ge hple
        have hp := (NS.mem_primitives).1 hpP
        exact primitive_gt_mul_add_subfrob hu hp hgt
  have hScard : S.primitives.card ≤ A.card + 2 := by
    have h1 : S.primitives.card ≤ (insert S.mult (insert (S.frob + S.mult) A)).card :=
      Finset.card_le_card hS_sub
    have h2 : (insert S.mult (insert (S.frob + S.mult) A)).card ≤ A.card + 2 := by
      have h3 := Finset.card_insert_le S.mult (insert (S.frob + S.mult) A)
      have h4 := Finset.card_insert_le (S.frob + S.mult) A
      omega
    omega
  calc
    S.embeddingDim = S.primitives.card := rfl
    _ ≤ A.card + 2 := hScard
    _ ≤ T.primitives.card := hAle
    _ = T.embeddingDim := rfl

/-! ## Wilf number under a B-step and the leaf reduction -/

lemma BStep_W_eq {S T : NS} (h : IsBStep S T) :
    T.W = S.W + ((T.embeddingDim : ℤ) - (S.embeddingDim : ℤ)) * (S.L.card : ℤ) := by
  unfold NS.W
  rw [BStep_conductor h, BStep_L_card h]
  ring

lemma BStep_W_ge {S T : NS} (h : IsBStep S T) : S.W ≤ T.W := by
  have hEq := BStep_W_eq h
  have hE : 0 ≤ (T.embeddingDim : ℤ) - (S.embeddingDim : ℤ) := by
    have hge : S.embeddingDim ≤ T.embeddingDim := BStep_embeddingDim_ge h
    have hgeZ : (S.embeddingDim : ℤ) ≤ (T.embeddingDim : ℤ) := by exact_mod_cast hge
    omega
  have hL : (0 : ℤ) ≤ (S.L.card : ℤ) := by exact_mod_cast Nat.zero_le S.L.card
  have hmul : 0 ≤ ((T.embeddingDim : ℤ) - (S.embeddingDim : ℤ)) * (S.L.card : ℤ) :=
    mul_nonneg hE hL
  rw [hEq]
  omega

theorem bleaf_reduction (g ell : ℕ) (_hg : 3 < g) (_hl1 : 2 ≤ ell) (_hl2 : ell ≤ g - 2)
    (hleaf : ∀ T : NS, T.genus = g → T.L.card = ell → IsBLeaf T → 0 ≤ T.W)
    (S : NS) (hgS : S.genus = g) (hlS : S.L.card = ell) : 0 ≤ S.W := by
  let P : ℕ → Prop := fun n =>
    ∀ S : NS, S.genus = g → S.L.card = ell → S.mult = n → 0 ≤ S.W
  have hmain : ∀ n, P n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih S hgS hlS hmult
    by_cases hch : ∃ T : NS, IsBStep T S
    · rcases hch with ⟨T, hT⟩
      have hgT : T.genus = g := by
        rw [← BStep_genus hT]; exact hgS
      have hlT : T.L.card = ell := by
        rw [← BStep_L_card hT]; exact hlS
      have hmT : T.mult < n := by
        rw [← hmult]
        exact BStep_mult_lt hT
      have hWT : 0 ≤ T.W := ih T.mult hmT T hgT hlT rfl
      exact le_trans hWT (BStep_W_ge hT)
    · exact hleaf S hgS hlS hch
  exact hmain S.mult S hgS hlS rfl

/-! ## Necessary conditions for having a child -/

lemma AChild_special_gap_below_mult {T S : NS} (h : IsAStep T S) :
    ∃ h : ℕ, IsSpecialGap S h ∧ h < S.mult := by
  rcases h with ⟨h, hhSG, hhF, hmax, hhm, hcar⟩
  have hhpos : 0 < h := by
    have hne0 : h ≠ 0 := by
      intro h0
      rw [h0] at hhSG
      exact hhSG.1 T.zero_mem
    omega
  have hmt_notS : T.mult ∉ S := by
    intro hmem
    rw [mem_of_carrier_eq hcar] at hmem
    rcases hmem with ⟨_, hne⟩ | heq
    · exact hne rfl
    · omega
  have h2mT_S : 2 * T.mult ∈ S := by
    have h2mem : 2 * T.mult ∈ T := by
      rw [two_mul]
      exact T.add_mem T.mult_mem T.mult_mem
    have h2ne : 2 * T.mult ≠ T.mult := by
      have := T.mult_pos
      omega
    rw [mem_of_carrier_eq hcar]
    exact Or.inl ⟨h2mem, h2ne⟩
  have hsum_S : ∀ s : ℕ, s ∈ S → 0 < s → T.mult + s ∈ S := by
    intro s hs hspos
    rw [mem_of_carrier_eq hcar] at hs
    rcases hs with ⟨hsT, hsm⟩ | hs_eq
    · have hsumT : T.mult + s ∈ T := T.add_mem T.mult_mem hsT
      have hsum_ne : T.mult + s ≠ T.mult := by omega
      rw [mem_of_carrier_eq hcar]
      exact Or.inl ⟨hsumT, hsum_ne⟩
    · have hsumT : T.mult + s ∈ T := by
        rw [hs_eq]
        simpa [Nat.add_comm] using hhSG.2.2 T.mult T.mult_mem T.mult_pos
      have hsum_ne : T.mult + s ≠ T.mult := by omega
      rw [mem_of_carrier_eq hcar]
      exact Or.inl ⟨hsumT, hsum_ne⟩
  have hSG : IsSpecialGap S T.mult :=
    ⟨hmt_notS, h2mT_S, hsum_S⟩
  have hlt : T.mult < S.mult := by
    have hall : ∀ x : ℕ, x ∈ S → 0 < x → T.mult < x := by
      intro x hx hxpos
      rw [mem_of_carrier_eq hcar] at hx
      rcases hx with ⟨hxT, hxm⟩ | rfl
      · have hle : T.mult ≤ x := T.mult_le hxT hxpos
        exact lt_of_le_of_ne hle hxm.symm
      · exact hhm
    exact hall S.mult S.mult_mem S.mult_pos
  exact ⟨T.mult, hSG, hlt⟩

lemma BChild_primitive_interval {T S : NS} (h : IsBStep T S) :
    ∃ p : ℕ, p ∈ S.primitives ∧ p < S.frob ∧
      ∀ v : ℕ, v ∉ S → v ≠ S.frob → v < p := by
  rcases h with ⟨u, hu, hmu, hcar⟩
  have hF : T.frob = S.frob := (BStep_frob ⟨u, hu, hmu, hcar⟩).symm
  have huF : u < S.frob := by
    have := hu.lt_frob
    omega
  have huS : u ∈ S := by
    rw [mem_of_carrier_eq hcar]
    exact Or.inr rfl
  have hu_prim : S.IsPrimitive u := by
    refine ⟨huS, hu.pos, ?_⟩
    intro y z hyS hzS hyp hzp heq
    rw [mem_of_carrier_eq hcar] at hyS hzS
    rcases hyS with ⟨hyT, hym⟩ | rfl
    · rcases hzS with ⟨hzT, hzm⟩ | rfl
      · exact hu.1 (heq ▸ T.add_mem hyT hzT)
      · omega
    · rcases hzS with ⟨hzT, hzm⟩ | rfl
      · omega
      · omega
  refine ⟨u, (NS.mem_primitives).2 hu_prim, huF, ?_⟩
  intro v hvS hvF
  have hv_ne_u : v ≠ u := by
    intro hvu
    exact hvS (hvu ▸ huS)
  have hnotT_or : (v ∉ T ∨ v = T.mult) := by
    by_contra hc
    push Not at hc
    rcases hc with ⟨hvT, hvne⟩
    apply hvS
    rw [mem_of_carrier_eq hcar]
    exact Or.inl ⟨hvT, hvne⟩
  rcases hnotT_or with hvT | rfl
  · have hvF' : v ≠ T.frob := by omega
    have hle := hu.2.2 v hvT hvF'
    exact lt_of_le_of_ne hle hv_ne_u
  · exact hmu

end TreeTransforms
end NumericalSemigroup
