import NumericalSemigroup.Paper11LP
import NumericalSemigroup.Paper11Core

open scoped BigOperators
open Finset
namespace NumericalSemigroup
namespace Paper11
namespace LP
open GeneralProfileBands
open Paper6Corrected

namespace Core

noncomputable section

/-! ## Count vectors and types -/

/-- A count vector over the seven left levels `1,...,7`, each count at most
`9` (stored in `Fin 13`). -/
abbrev Idx := Fin 10 → Fin 13

/-- Total multiplicity of a count vector. -/
def idxSum (i : Idx) : Nat := ∑ u : Fin 10, (i u : Nat)

/-- A valid type has total multiplicity between `2` and `9`. -/
def ValidIdx (S : NS) (i : Idx) : Prop := idxSum i ∈ (Finset.Icc 2 S.q : Finset Nat)

/-- The finite type of multiset types used in the `q = 9` relaxation. -/
abbrev TypeIdx (S : NS) := {i : Idx // ValidIdx S i}

instance typeIdxDecEq (S : NS) : DecidableEq (TypeIdx S) := by
  classical exact inferInstance

instance typeIdxFintype (S : NS) : Fintype (TypeIdx S) := by
  classical exact Subtype.fintype _

/-- Multiplicity of level `u` in type `τ`. -/
def cnt {S : NS} (τ : TypeIdx S) (u : Fin 10) : Nat := (τ.1 u : Nat)

/-- Exact length (total size) of a type. -/
def rOf {S : NS} (τ : TypeIdx S) : Nat := idxSum τ.1

/-- Sum of the seven level indices of a type. -/
def sumLev {S : NS} (τ : TypeIdx S) : Nat := ∑ u : Fin 10, (u.1 + 1) * cnt τ u

/-- Number of level-1 entries of a type. -/
def n1Of {S : NS} (τ : TypeIdx S) : Nat := cnt τ 0

/-- `2 <= rOf τ <= 9`. -/
lemma rOf_mem {S : NS} (τ : TypeIdx S) : rOf τ ∈ (Finset.Icc 2 S.q : Finset Nat) := τ.2

/-- Every type has length at least two. -/
lemma rOf_ge_two {S : NS} (τ : TypeIdx S) : 2 ≤ rOf τ := (Finset.mem_Icc.mp τ.2).1

/-- Every type has length at most nine. -/
lemma rOf_le_q {S : NS} (τ : TypeIdx S) : rOf τ ≤ S.q := (Finset.mem_Icc.mp τ.2).2

/-- The total count equals the sum of the multiplicities. -/
lemma idxSum_cnt {S : NS} (τ : TypeIdx S) : (∑ u : Fin 10, cnt τ u) = rOf τ := rfl

/-! ## Level capacity functions from the profile -/

/-- The cardinality `b_u` of `B = Pleft \ {m}` in level `u+1`:
`b_1 = p_1 - 1`, `b_u = p_u` for `u >= 2`. -/
def bOf (S : NS) (u : Fin 10) : Nat :=
  if u.1 = 0 then S.p 1 - 1 else S.p (u.1 + 1)

/-- The multiplicity capacity `capOf S τ = ∏_u C(b_u + cnt τ u - 1, cnt τ u)`. -/
def capOf (S : NS) (τ : TypeIdx S) : Nat :=
  ∏ u : Fin 10, Nat.choose (bOf S u + cnt τ u - 1) (cnt τ u)

/-- The set `B = Pleft \ {m}` of (n-1) nonzero left primitives. -/
def Bset (S : NS) : Finset Nat := S.Pleft.erase S.mult

/-! ## Basic membership facts for `B` and its level slices -/

/-- Membership characterization of `Bset`. -/
lemma mem_Bset {S : NS} {a : Nat} :
    a ∈ Bset S ↔ a ∈ S.Pleft ∧ a ≠ S.mult := by
  unfold Bset
  rw [Finset.mem_erase]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `m` is a left primitive at depth nine. -/
lemma mult_mem_Pleft {S : NS} (hq : S.q = 11 ∨ S.q = 12) : S.mult ∈ S.Pleft :=
  GeneralProfileBands.mult_mem_Pleft_gen (S := S) (by omega)

/-- Every element of `Pleft` belongs to `S`. -/
lemma Pleft_mem_S {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : a ∈ S :=
  ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

/-- Every element of `Pleft` is primitive. -/
lemma Pleft_primitive {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1

/-- Every element of `Pleft` lies below the conductor. -/
lemma Pleft_lt_conductor {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

/-- Decomposition of `Pleft` into all primitive levels below `q`. -/
lemma Pleft_eq_biUnion_Plevel (S : NS) (hq : S.q = 11 ∨ S.q = 12) :
    S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel :=
  GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S (by omega)

/-- Level slice of `Bset` at level `j`. -/
def BleJ (S : NS) (j : Nat) : Finset Nat := by
  classical
  exact (Bset S).filter (fun a => S.inLevel j a)

/-- Level slice of `Bset` at the level corresponding to `u : Fin 10`. -/
def Ble (S : NS) (u : Fin 10) : Finset Nat := BleJ S (u.1 + 1)

/-- Membership in `BleJ`. -/
lemma mem_BleJ {S : NS} {j : Nat} {a : Nat} :
    a ∈ BleJ S j ↔ a ∈ Bset S ∧ S.inLevel j a := by
  classical
  unfold BleJ
  rw [Finset.mem_filter]

/-- Membership in `Ble`. -/
lemma mem_Ble {S : NS} {u : Fin 10} {a : Nat} :
    a ∈ Ble S u ↔ a ∈ Bset S ∧ S.inLevel (u.1 + 1) a :=
  mem_BleJ

/-- Every element of `Bset` lies in one of the ten padded level slices. -/
lemma exists_Fin10_ble {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {a : Nat} (ha : a ∈ Bset S) :
    ∃ u : Fin 10, a ∈ Ble S u := by
  classical
  have hP : a ∈ S.Pleft := (mem_Bset.mp ha).1
  have hmem := (Pleft_eq_biUnion_Plevel S hq) ▸ hP
  rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, haj⟩
  have hj' := Finset.mem_Icc.mp hj
  have hjlast : j ≠ S.q - 1 := by
    intro h
    subst j
    have hpos : 0 < S.p (S.q - 1) := by
      simpa [NS.p] using (Finset.card_pos.mpr ⟨a, haj⟩)
    omega
  have hj10 : j ≤ 10 := by omega
  let u : Fin 10 := ⟨j - 1, by omega⟩
  refine ⟨u, ?_⟩
  have hu : u.1 + 1 = j := by dsimp [u]; omega
  unfold Ble BleJ
  rw [hu]
  apply Finset.mem_filter.mpr
  refine ⟨(mem_Bset.mpr ⟨hP, (mem_Bset.mp ha).2⟩), ?_⟩
  exact ((S.mem_Plevel).1 haj).2.1

/-- `BleJ` at level `1..7` is `Plevel j` with `m` removed. -/
lemma BleJ_eq_Plevel_erase {S : NS} (hq : S.q = 11 ∨ S.q = 12) {j : Nat}
    (hj1 : 1 ≤ j) (hjlt : j < S.q) :
    BleJ S j = (S.Plevel j).erase S.mult := by
  classical
  ext x
  constructor
  · intro hx
    unfold BleJ at hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hlev⟩
    rcases mem_Bset.mp hxB with ⟨hxP, hxne⟩
    have hprim := Pleft_primitive hxP
    have hxS := Pleft_mem_S hxP
    rw [Finset.mem_erase]
    refine ⟨hxne, ?_⟩
    exact (S.mem_Plevel).2 ⟨hxS, hlev, (S.mem_primitives).2 hprim⟩
  · intro hx
    unfold BleJ
    rw [Finset.mem_filter]
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxne, hxPle⟩
    rcases (S.mem_Plevel).1 hxPle with ⟨hxS, hlev, hprimMem⟩
    have hprim := (S.mem_primitives).1 hprimMem
    have hxltc : x < S.conductor :=
      GeneralProfileBands.Plevel_lt_conductor_gen (S := S) hj1 (by omega) hxPle
    refine ⟨?_, hlev⟩
    rw [mem_Bset]
    exact ⟨(S.mem_Pleft).2 ⟨hprimMem, hxltc⟩, hxne⟩

/-- The cardinality of each level slice `Ble S u` is `bOf S u`. -/
lemma Ble_card {S : NS} (hq : S.q = 11 ∨ S.q = 12) (u : Fin 10) :
    (Ble S u).card = bOf S u := by
  classical
  have hu1 : 1 ≤ u.1 + 1 := by omega
  have hult : u.1 + 1 < S.q := by omega
  change (BleJ S (u.1 + 1)).card = bOf S u
  rw [BleJ_eq_Plevel_erase hq hu1 hult]
  unfold bOf
  -- `m` lies in level 1, so erasing it reduces `p_1` by one.
  have hlevelm : S.inLevel 1 S.mult := by
    unfold NS.inLevel
    have := S.rho_lt_mult; have := S.mult_pos; omega
  have hmultP1 : S.mult ∈ S.Plevel 1 := by
    refine (S.mem_Plevel).2 ⟨S.mult_mem, hlevelm, (S.mem_primitives).2 ?_⟩
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  by_cases hu0 : u.1 = 0
  · -- Level 1: erase `m` from `Plevel 1`.
    have hu : u.1 + 1 = 1 := by omega
    rw [hu]
    simp only [hu0, ite_true]
    rw [Finset.card_erase_of_mem hmultP1]
    rfl
  · -- Levels 2..7: `m` is not in `Plevel j`.
    have hu : u.1 + 1 ≥ 2 := by omega
    have hne : S.mult ∉ S.Plevel (u.1 + 1) := by
      intro hm
      have hlev := ((S.mem_Plevel).1 hm).2.1
      exact (by omega : u.1 + 1 ≠ 1) (Section5.inLevel_unique hlev hlevelm)
    rw [Finset.erase_eq_of_notMem hne]
    have hnot0 : ¬ (u.1 = 0) := hu0
    simp only [hnot0, ite_false]
    rfl

/-- Restrict a multiset of `Bset` elements to one level slice. -/
def levelFilter (S : NS) (u : Fin 10) (M : Multiset Nat) : Multiset Nat := by
  classical
  exact Multiset.filter (fun a => S.inLevel (u.1 + 1) a) M

/-- Membership in `levelFilter`. -/
lemma mem_levelFilter {S : NS} {u : Fin 10} {M : Multiset Nat} {a : Nat} :
    a ∈ levelFilter S u M ↔ a ∈ M ∧ S.inLevel (u.1 + 1) a := by
  classical
  unfold levelFilter
  rw [Multiset.mem_filter]

/-- Number of elements of a symmetric power `m` lying in level `u+1`. -/
def symCount (S : NS) (u : Fin 10) {r : Nat} (m : Sym Nat r) : Nat := by
  classical
  exact Multiset.countP (fun a => S.inLevel (u.1 + 1) a) (m : Multiset Nat)

/-- `symCount` is at most the total size `r`. -/
lemma symCount_le_card (S : NS) (u : Fin 10) {r : Nat} (m : Sym Nat r) :
    symCount S u m ≤ r := by
  classical
  unfold symCount
  exact (Multiset.countP_le_card _ _).trans_eq m.property

/-- At depths eleven and twelve every level count is below thirteen. -/
lemma symCount_lt13 (S : NS) (hq : S.q = 11 ∨ S.q = 12) (u : Fin 10)
    {r : Nat} (m : Sym Nat r) (hr : r ≤ S.q) : symCount S u m < 13 := by
  have := symCount_le_card S u m
  omega

/-- The count vector of a symmetric power `m`. -/
def idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) : Idx :=
  fun u => if h : symCount S u m < 13 then ⟨symCount S u m, h⟩ else 0

/-- Evaluation of the count vector at depth eleven or twelve. -/
lemma idxOfSym_apply (S : NS) (hq : S.q = 11 ∨ S.q = 12) {r : Nat}
    (m : Sym Nat r) (hr : r ≤ S.q) (u : Fin 10) :
    (idxOfSym S m u : Nat) = symCount S u m := by
  unfold idxOfSym
  simp [symCount_lt13 S hq u m hr]

/-- `symCount` as a sum of multiplicities over the level slice. -/
lemma symCount_eq_sum_ble {S : NS} {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset S) (u : Fin 10) :
    symCount S u m = ∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat) := by
  classical
  unfold symCount
  rw [Multiset.countP_eq_card_filter]
  let p : Nat → Prop := fun a => S.inLevel (u.1 + 1) a
  have hmem : ∀ a ∈ Multiset.filter p (m : Multiset Nat), a ∈ Ble S u := by
    intro a ha
    rw [Multiset.mem_filter] at ha
    rw [mem_Ble]
    exact ⟨hm a ha.1, ha.2⟩
  have hsum := Multiset.sum_count_eq_card (s := Ble S u)
    (m := Multiset.filter p (m : Multiset Nat)) hmem
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro a ha
  have hpa : p a := (mem_Ble.mp ha).2
  rw [Multiset.count_filter]
  simp [hpa]

/-- The sum of all level counts equals `r`. -/
lemma sum_symCount_eq {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0) {r : Nat}
    (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset S) :
    (∑ u : Fin 10, symCount S u m) = r := by
  classical
  simp_rw [symCount_eq_sum_ble m hm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 10)) : Set (Fin 10))
      (fun u => Ble S u) := by
    intro u _ v _ huv
    change Disjoint (Ble S u) (Ble S v)
    rw [Finset.disjoint_left]
    intro a hau hav
    have h1 := (mem_Ble.mp hau).2
    have h2 := (mem_Ble.mp hav).2
    have hlevel := Section5.inLevel_unique h1 h2
    apply huv
    exact Fin.ext (by omega)
  have hunion : (Finset.univ : Finset (Fin 10)).biUnion (fun u => Ble S u) = Bset S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
      exact (mem_Ble.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_Fin10_ble hq hplast ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hsw : (∑ u : Fin 10, ∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat)) =
      ∑ a ∈ Bset S, Multiset.count a (m : Multiset Nat) := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  rw [hsw]
  have hcard := Multiset.sum_count_eq_card (s := Bset S) (m := (m : Multiset Nat)) hm
  rw [hcard]
  exact m.property

/-- Casting a symmetric power between equal sizes preserves its multiset. -/
lemma sym_cast_val {α : Type*} {n m : Nat} (h : n = m) (s : Sym α n) :
    ((h ▸ s : Sym α m) : Multiset α) = (s : Multiset α) := by
  subst h
  rfl

/-- Restrict a multiset of `Bset` elements to level `u`. -/
def splitMultiset (S : NS) (u : Fin 10) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset S) : Multiset ↥(Ble S u) := by
  classical
  let p : Nat → Prop := fun a => S.inLevel (u.1 + 1) a
  refine Multiset.pmap
    (fun a (ha : a ∈ Multiset.filter p (m : Multiset Nat)) => ?_)
    (Multiset.filter p (m : Multiset Nat)) (fun a ha => ha)
  rw [Multiset.mem_filter] at ha
  refine ⟨a, ?_⟩
  rw [mem_Ble]
  exact ⟨hm a ha.1, ha.2⟩

/-- The underlying multiset of `splitMultiset` is `levelFilter`. -/
lemma splitMultiset_map_val (S : NS) (u : Fin 10) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    Multiset.map Subtype.val (splitMultiset S u m hm) =
      levelFilter S u (m : Multiset Nat) := by
  classical
  unfold splitMultiset levelFilter
  rw [Multiset.map_pmap]
  change Multiset.pmap (fun a (_ : a ∈ Multiset.filter (fun a => S.inLevel (u.1 + 1) a) (m : Multiset Nat)) => a) _ _ = _
  rw [Multiset.pmap_eq_map]
  exact Multiset.map_id _

/-- The cardinality of `splitMultiset` is `symCount`. -/
lemma splitMultiset_card (S : NS) (u : Fin 10) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    (splitMultiset S u m hm).card = symCount S u m := by
  classical
  unfold splitMultiset symCount
  rw [Multiset.card_pmap, Multiset.countP_eq_card_filter]

/-- The symmetric power of fixed level counts inside `Ble S u`. -/
def splitSym (S : NS) (u : Fin 10) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset S) : Sym ↥(Ble S u) (symCount S u m) :=
  ⟨splitMultiset S u m hm, splitMultiset_card S u m hm⟩

/-- The type of a symmetric power of size `r ∈ [2,9]`. -/
def typeOfSym (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset S)
    (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat)) : TypeIdx S :=
  ⟨idxOfSym S m, by
    rw [ValidIdx, idxSum]
    have hsum1 : (∑ u : Fin 10, (idxOfSym S m u : Nat)) = ∑ u : Fin 10, symCount S u m := by
      apply Finset.sum_congr rfl
      intro u _
      exact idxOfSym_apply S hq m (Finset.mem_Icc.mp hr).2 u
    have hsum : (∑ u : Fin 10, (idxOfSym S m u : Nat)) = r := by
      rw [hsum1]
      exact sum_symCount_eq hq hplast m hm
    rw [hsum]
    exact hr⟩

/-- Split a symmetric power whose count vector is fixed by `τ` into one
symmetric power per level slice. -/
def splitSymFixed (S : NS) (hq : S.q = 11 ∨ S.q = 12) (τ : TypeIdx S) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset S) (htype : idxOfSym S m = τ.1)
    (u : Fin 10) : Sym ↥(Ble S u) (cnt τ u) := by
  refine ⟨splitMultiset S u m hm, ?_⟩
  rw [splitMultiset_card]
  have hval : (idxOfSym S m u : Nat) = (τ.1 u : Nat) :=
    congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S hq m (rOf_le_q τ) u] at hval
  exact hval

/-- Underlying multiset of `splitSymFixed` is the level filter. -/
lemma splitSymFixed_map_val (S : NS) (hq : S.q = 11 ∨ S.q = 12) (τ : TypeIdx S) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset S) (htype : idxOfSym S m = τ.1) (u : Fin 10) :
    Multiset.map Subtype.val (splitSymFixed S hq τ m hm htype u : Multiset ↥(Ble S u)) =
      levelFilter S u (m : Multiset Nat) := by
  unfold splitSymFixed
  exact splitMultiset_map_val S u m hm

/-- Injectivity of the level-splitting map on a fixed type. -/
lemma splitSymFixed_injective {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
    (τ : TypeIdx S) {m m' : Sym Nat (rOf τ)}
    (hm : ∀ a ∈ m, a ∈ Bset S) (hm' : ∀ a ∈ m', a ∈ Bset S)
    (htype : idxOfSym S m = τ.1) (htype' : idxOfSym S m' = τ.1)
    (h : ∀ u, splitSymFixed S hq τ m hm htype u = splitSymFixed S hq τ m' hm' htype' u) :
    m = m' := by
  classical
  -- First show that every level filter agrees.
  have hfilter : ∀ u : Fin 10,
      levelFilter S u (m : Multiset Nat) =
        levelFilter S u (m' : Multiset Nat) := by
    intro u
    have hsu := congrArg (fun s : Sym ↥(Ble S u) (cnt τ u) =>
      (s : Multiset ↥(Ble S u))) (h u)
    have hmv := congrArg (Multiset.map Subtype.val) hsu
    rw [splitSymFixed_map_val, splitSymFixed_map_val] at hmv
    exact hmv
  -- Then show `m <= m'` by comparing pointwise counts.
  have hle : (m : Multiset Nat) ≤ (m' : Multiset Nat) := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ (m : Multiset Nat)
    · obtain ⟨u, hu⟩ := exists_Fin10_ble hq hplast (hm a ha)
      have hpa : S.inLevel (u.1 + 1) a := (mem_Ble.mp hu).2
      have hc := congrArg (fun M : Multiset Nat => Multiset.count a M) (hfilter u)
      rw [show Multiset.count a (levelFilter S u (m : Multiset Nat)) = Multiset.count a (m : Multiset Nat) from by
        unfold levelFilter
        rw [Multiset.count_filter]
        simp [hpa],
        show Multiset.count a (levelFilter S u (m' : Multiset Nat)) = Multiset.count a (m' : Multiset Nat) from by
        unfold levelFilter
        rw [Multiset.count_filter]
        simp [hpa]] at hc
      exact le_of_eq hc
    · have hcount0 : Multiset.count a (m : Multiset Nat) = 0 := by
        rw [Multiset.count_eq_zero]
        exact ha
      rw [hcount0]
      exact Nat.zero_le _
  have hcardle : (m' : Multiset Nat).card ≤ (m : Multiset Nat).card := by
    rw [show (m' : Multiset Nat).card = rOf τ from m'.property,
      show (m : Multiset Nat).card = rOf τ from m.property]
  exact Subtype.ext (Multiset.eq_of_le_of_card_le hle hcardle)

/-- The product target type used to bound the number of multisets of a
fixed type: one symmetric power per level slice. -/
abbrev Target (S : NS) (τ : TypeIdx S) : Type :=
  ∀ u : Fin 10, Sym ↥(Ble S u) (cnt τ u)

/-- Tuple of level-split symmetric powers attached to a multiset. -/
def tupleOfSym (S : NS) (hq : S.q = 11 ∨ S.q = 12) (τ : TypeIdx S) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset S) (htype : idxOfSym S m = τ.1) : Target S τ :=
  fun u => splitSymFixed S hq τ m hm htype u

/-- **Type capacity bound.**  The number of admissible multisets of a
fixed type `τ` is at most `capOf S τ`. -/
lemma cap_card_le (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0) (τ : TypeIdx S)
    (U : Finset (Sym Nat (rOf τ)))
    (hm : ∀ m ∈ U, ∀ a ∈ m, a ∈ Bset S)
    (htype : ∀ m ∈ U, idxOfSym S m = τ.1) :
    U.card ≤ capOf S τ := by
  classical
  by_cases hUempty : U = ∅
  · simp [hUempty]
  · obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
    let fallback : Target S τ := tupleOfSym S hq τ m0 (hm m0 hm0) (htype m0 hm0)
    let f : Sym Nat (rOf τ) → Target S τ := fun m =>
      if hU : m ∈ U then tupleOfSym S hq τ m (hm m hU) (htype m hU) else fallback
    have hmaps : Set.MapsTo f ↑U ↑(Finset.univ : Finset (Target S τ)) := by
      intro m _; simp
    have hinj : Set.InjOn f ↑U := by
      intro m hmU m' hmU' hff
      have hmUm : m ∈ U := hmU
      have hmUm' : m' ∈ U := hmU'
      have hfm : f m = tupleOfSym S hq τ m (hm m hmUm) (htype m hmUm) := by
        simp [f, hmUm]
      have hfm' : f m' = tupleOfSym S hq τ m' (hm m' hmUm') (htype m' hmUm') := by
        simp [f, hmUm']
      rw [hfm, hfm'] at hff
      exact splitSymFixed_injective hq hplast τ (hm m hmUm) (hm m' hmUm')
        (htype m hmUm) (htype m' hmUm') (fun u => congrFun hff u)
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_univ] at hle
    refine hle.trans ?_
    change Fintype.card (Target S τ) ≤ capOf S τ
    unfold Target capOf
    rw [Fintype.card_pi]
    apply Finset.prod_le_prod
    intro u _
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, Ble_card hq u]

/-- Every exact-length sum is the sum of a symmetric power of `A`. -/
lemma exists_repSym (A : Finset Nat) (r : Nat) (x : Nat)
    (hx : x ∈ Section5.sumExact A r) :
    ∃ m : Sym Nat r, m ∈ A.sym r ∧ Depth5Bands.symSum m = x := by
  classical
  have h := hx
  rw [Depth5Bands.sumExact_eq_image_symSum] at h
  rcases Finset.mem_image.mp h with ⟨m, hm, hsum⟩
  exact ⟨m, hm, hsum⟩

/-- Canonical symmetric-power representative of an exact-length sum. -/
def repSym (A : Finset Nat) {r : Nat} (x : Nat) : Sym Nat r := by
  classical
  exact if hx : x ∈ Section5.sumExact A r then
    Classical.choose (exists_repSym A r x hx)
  else
    default

/-- Membership of the canonical representative in `A.sym r`. -/
lemma repSym_mem (A : Finset Nat) {r : Nat} {x : Nat}
    (hx : x ∈ Section5.sumExact A r) :
    repSym A (r := r) x ∈ A.sym r := by
  classical
  unfold repSym
  rw [dif_pos hx]
  exact (Classical.choose_spec (exists_repSym A r x hx)).1

/-- The canonical representative has sum equal to `x`. -/
lemma repSym_symSum (A : Finset Nat) {r : Nat} {x : Nat}
    (hx : x ∈ Section5.sumExact A r) :
    Depth5Bands.symSum (repSym A (r := r) x) = x := by
  classical
  unfold repSym
  rw [dif_pos hx]
  exact (Classical.choose_spec (exists_repSym A r x hx)).2

/-- A sum of elements of `S` belongs to `S`. -/
lemma multiset_sum_mem_S {S : NS} {t : Multiset Nat}
    (ht : ∀ a ∈ t, a ∈ S) : t.sum ∈ S := by
  classical
  induction t using Multiset.induction_on with
  | empty =>
      change (0 : Nat) ∈ S.carrier
      exact S.zero_mem
  | cons a s ih =>
      rw [Multiset.sum_cons]
      have ha : a ∈ S.carrier := ht a (by simp)
      have hs : s.sum ∈ S.carrier :=
        ih (fun b hb => (ht b (by simp [hb]) : b ∈ S.carrier))
      exact S.add_mem ha hs

/-- The canonical representative of an exact-length stratum element
never uses `m`; its entries all lie in `Bset`. -/
lemma repSym_mem_Bset {S : NS} (hq : S.q = 11 ∨ S.q = 12) {j r x : Nat}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset S := by
  classical
  have hxG' := (Depth5Gen.mem_gStratum).mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft r := hxG'.2.1
  have hxa : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxap : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
  have hamem := repSym_mem S.Pleft hxsum
  have hxsum_eq := repSym_symSum S.Pleft hxsum
  intro a ha
  have haP : a ∈ S.Pleft := (Finset.mem_sym_iff.mp hamem) a ha
  rw [mem_Bset]
  refine ⟨haP, ?_⟩
  intro haeq
  subst haeq
  -- If `m` appears, the remaining entries still sum into `S`, contradicting Apéry.
  have hmulmem : S.mult ∈ (repSym S.Pleft (r := r) x : Multiset Nat) := ha
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmulmem
  have htS : ∀ b ∈ t, b ∈ S := by
    intro b hb
    have hb' : b ∈ (repSym S.Pleft (r := r) x : Multiset Nat) := by
      rw [ht]
      exact Multiset.mem_cons_of_mem hb
    exact Pleft_mem_S ((Finset.mem_sym_iff.mp hamem) b hb')
  have hsumS : t.sum ∈ S := multiset_sum_mem_S htS
  have hxeq : x = S.mult + t.sum := by
    rw [← hxsum_eq]
    unfold Depth5Bands.symSum
    rw [ht]
    simp [Multiset.sum_cons, Nat.add_comm]
  have hxge : S.mult ≤ x := by omega
  have hsub : x - S.mult = t.sum := by omega
  have hnot : ¬ (x < S.mult ∨ x - S.mult ∉ S) := by
    intro hh
    rcases hh with hlt | hnotmem
    · omega
    · exact hnotmem (by rwa [hsub])
  exact hnot (S.mem_apery.mp hxap).2



/-- Levels on which decomposable Apéry strata can occur. -/
def Jset (q : Nat) : Finset Nat := Finset.Icc 2 q

/-- The exact-length type fibre: elements of the level-`j` exact-`rOf τ`
stratum whose canonical representative has count vector `τ`. -/
def stratumType (S : NS) (τ : TypeIdx S) (j : Nat) : Finset Nat := by
  classical
  exact (Depth5Gen.gStratum S S.Pleft j (rOf τ)).filter
    (fun x => idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1)

/-- The rational primal variable `x_{τ,j}`: the cardinality of the type
fibre at level `j`, and zero for `j ∉ (Jset S.q)`. -/
def xOf (S : NS) (τ : TypeIdx S) (j : Nat) : ℚ := by
  classical
  exact if j ∈ (Jset S.q) then ((stratumType S τ j).card : ℚ) else 0

/-- The index sum of the canonical type of an exact-length stratum
element equals its length `r`. -/
lemma idxSum_idxOfSym_of_mem_gStratum {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
    {j r x : Nat} (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat))
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    idxSum (idxOfSym S (repSym S.Pleft (r := r) x)) = r := by
  classical
  have hxsum : x ∈ Section5.sumExact S.Pleft r :=
    (Depth5Gen.mem_gStratum.mp hxG).2.1
  have hmB : ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset S :=
    repSym_mem_Bset hq hxG
  have hsumCount := sum_symCount_eq hq hplast (repSym S.Pleft (r := r) x) hmB
  change (∑ u : Fin 10, (idxOfSym S (repSym S.Pleft (r := r) x) u : Nat)) = r
  have hchange : (∑ u : Fin 10, (idxOfSym S (repSym S.Pleft (r := r) x) u : Nat)) =
      ∑ u : Fin 10, symCount S u (repSym S.Pleft (r := r) x) := by
    apply Finset.sum_congr rfl
    intro u _
    exact idxOfSym_apply S hq (repSym S.Pleft (r := r) x) (Finset.mem_Icc.mp hr).2 u
  rw [hchange]
  exact hsumCount

/-- Partition of each exact-length stratum into the type fibres. -/
lemma gStratum_eq_biUnion_stratumType (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
    {j r : Nat} (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat)) :
    Depth5Gen.gStratum S S.Pleft j r =
      (Finset.univ.filter (fun τ : TypeIdx S => rOf τ = r)).biUnion
        (fun τ => stratumType S τ j) := by
  classical
  ext x
  constructor
  · intro hxG
    have hsum_idx := idxSum_idxOfSym_of_mem_gStratum hq hplast hr hxG
    let i : Idx := idxOfSym S (repSym S.Pleft (r := r) x)
    have hi : ValidIdx S i := by
      rw [ValidIdx]
      rw [show idxSum i = r from hsum_idx]
      exact hr
    let τ0 : TypeIdx S := ⟨i, hi⟩
    have hτ0r : rOf τ0 = r := by
      change idxSum i = r
      exact hsum_idx
    have hxτ : x ∈ stratumType S τ0 j := by
      change x ∈ (Depth5Gen.gStratum S S.Pleft j (rOf τ0)).filter
        (fun y => idxOfSym S (repSym S.Pleft (r := rOf τ0) y) = τ0.1)
      rw [hτ0r]
      exact Finset.mem_filter.mpr ⟨hxG, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨τ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0r⟩, hxτ⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨τ, hτmem, hxτ⟩
    have hτr : rOf τ = r := (Finset.mem_filter.mp hτmem).2
    unfold stratumType at hxτ
    have hx' := (Finset.mem_filter.mp hxτ).1
    rw [← hτr]
    exact hx'

/-- Different types have disjoint fibres at the same level. -/
lemma stratumType_disjoint (S : NS) (j : Nat) {τ τ' : TypeIdx S} (hne : τ ≠ τ') :
    Disjoint (stratumType S τ j) (stratumType S τ' j) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hx').2
  have hxG := (Finset.mem_filter.mp hx).1
  have hxG' := (Finset.mem_filter.mp hx').1
  have hm1 := (Depth5Gen.mem_gStratum.mp hxG)
  have hm2 := (Depth5Gen.mem_gStratum.mp hxG')
  have hr : rOf τ = rOf τ' := by
    by_contra h
    have hrle : rOf τ < rOf τ' ∨ rOf τ' < rOf τ := by omega
    rcases hrle with hlt | hlt
    · have hshort : x ∈ Section5.sumLe S.Pleft (rOf τ' - 1) := by
        rw [Section5.mem_sumLe]
        exact ⟨rOf τ, by omega, hm1.2.1⟩
      rcases hm2.2.2 with h0 | hnot
      · omega
      · exact hnot hshort
    · have hshort : x ∈ Section5.sumLe S.Pleft (rOf τ - 1) := by
        rw [Section5.mem_sumLe]
        exact ⟨rOf τ', by omega, hm2.2.1⟩
      rcases hm1.2.2 with h0 | hnot
      · omega
      · exact hnot hshort
  have h2' := h2
  rw [← hr] at h2'
  have heqidx : τ.1 = τ'.1 := by
    rw [← h1, ← h2']
  exact hne (Subtype.ext heqidx)

/-- Summing the primal variables over types of a fixed length recovers
the exact-length stratum count `β_{j,r}`. -/
lemma sum_xOf_eq_gbeta {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
    {j r : Nat} (hj : j ∈ (Jset S.q)) (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat)) :
    (∑ τ : TypeIdx S, if rOf τ = r then xOf S τ j else 0) =
      (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hxeq : ∀ τ ∈ Finset.univ.filter (fun τ : TypeIdx S => rOf τ = r),
      xOf S τ j = ((stratumType S τ j).card : ℚ) := by
    intro τ hτ
    unfold xOf
    rw [if_pos hj]
  rw [Finset.sum_congr rfl hxeq]
  rw [← Nat.cast_sum]
  congr 1
  let s := Finset.univ.filter (fun τ : TypeIdx S => rOf τ = r)
  have hdisj : Set.PairwiseDisjoint (↑s : Set (TypeIdx S)) (fun τ => stratumType S τ j) := by
    intro τ _ τ' _ hne
    exact stratumType_disjoint S j hne
  rw [← Finset.card_biUnion hdisj]
  rw [← gStratum_eq_biUnion_stratumType S hq hplast hr]
  rfl

/-! ## The cell-dependent type level window `loAlpha`, `hiAlpha` -/






/-- Exact-length strata lie between their length and the depth. -/
lemma gStratum_level_bounds {S : NS} {j r x : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ Depth5Gen.gStratum S S.Pleft j r) : r ≤ j ∧ j ≤ S.q := by
  have hx' := Depth5Gen.mem_gStratum.mp hx
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j hx'.1
  have hlev : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  have hap : S.IsApery x := Section5.Xlevel_isApery hxX
  have hge : r * S.mult ≤ x :=
    Section5.sumExact_ge (Depth5Gen.Pleft_ge_mult S) hx'.2.1
  have hup : x < (j + 1) * S.mult - S.rho := Section5.Xlevel_lt_upper hxX
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  constructor
  · by_contra hlt
    have hstep : j + 1 ≤ r := by omega
    have hmul : (j + 1) * S.mult ≤ r * S.mult := Nat.mul_le_mul_right S.mult hstep
    omega
  · obtain ⟨j', hj'q, hj'⟩ := Depth5Bands.exists_level_of_apery ((S.mem_apery).2 hap)
    have heq : j' = j := Section5.inLevel_unique hj' hlev
    omega

/-- Exact-length strata below their length are empty. -/
lemma gbeta_eq_zero_of_lt_level_sem {S : NS} {r j : Nat} (hr : 1 ≤ r) (hlt : j < r) :
    Depth5Gen.gbeta S S.Pleft j r = 0 := by
  classical
  unfold Depth5Gen.gbeta
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hb := gStratum_level_bounds (S := S) hr hx
  omega

/-- Truncate a band sum over decomposable levels to `Icc r M`. -/
lemma gbeta_zero_terms_Jset {S : NS} {r M : Nat}
    (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat)) (hM : r ≤ M) (hM9 : M ≤ S.q) :
    (∑ j ∈ (Jset S.q), if j ≤ M then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0) =
      ∑ j ∈ Finset.Icc r M, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hfilt : (Jset S.q).filter (fun j => j ≤ M) = Finset.Icc 2 M := by
    ext j; simp only [Jset, Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt]
  symm
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  apply Finset.sum_subset
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj2 hjnot
    rw [Finset.mem_Icc] at hj2
    have hjr : j < r := by
      by_contra hge
      apply hjnot
      rw [Finset.mem_Icc]
      exact ⟨by omega, hj2.2⟩
    have hjJ : j ∈ (Jset S.q) := by
      rw [Jset, Finset.mem_Icc]
      exact ⟨by omega, hj2.2.trans hM9⟩
    rw [gbeta_eq_zero_of_lt_level_sem (S := S) (by omega) hjr]
    norm_num

/-- The binomial degree capacity `B_r`. -/
def Bchoose (n r : Nat) : Nat := Nat.choose (n + r - 2) r

/-- The degree-one band at depth nine, using `p_8 = 0`. -/
def H1Of (S : NS) (w : Nat) : Nat :=
  (∑ j ∈ (Finset.Icc 1 (min (S.q - 1) w) : Finset Nat), S.p j) - 1

/-- Band number evaluated on a type-indexed primal vector. -/
def hVal {τ : Type*} [Fintype τ] (q : Nat) (x : τ → Nat → ℚ) (rOf : τ → Nat)
    (w r : Nat) : ℚ :=
  ∑ τ, ∑ j ∈ Jset q,
    if rOf τ = r ∧ j ≤ min q (r + w - 1) then x τ j else 0


lemma hVal_xOf_eq_gBand {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
     {w r : Nat} (hw : w ∈ (Finset.Icc 1 S.q : Finset Nat))
    (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat)) :
    hVal S.q (xOf S) rOf w r = (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hVal
  -- Swap the sums to expose the level `j` first.
  rw [Finset.sum_comm]
  have hstep : ∀ j ∈ (Jset S.q),
      (∑ τ : TypeIdx S,
        if rOf τ = r ∧ j ≤ min S.q (r + w - 1) then xOf S τ j else 0) =
      if j ≤ min S.q (r + w - 1) then
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    intro j hj
    by_cases hcond : j ≤ min S.q (r + w - 1)
    · rw [if_pos hcond]
      have hcongr : (∑ τ : TypeIdx S,
          if rOf τ = r ∧ j ≤ min S.q (r + w - 1) then xOf S τ j else 0) =
          ∑ τ : TypeIdx S, if rOf τ = r then xOf S τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hτ : rOf τ = r <;> simp [hcond, hτ]
      rw [hcongr]
      exact sum_xOf_eq_gbeta hq hplast hj hr
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro τ _
      have hnot : ¬ (rOf τ = r ∧ j ≤ min S.q (r + w - 1)) := by
        intro hh; exact hcond hh.2
      rw [if_neg hnot]
  rw [Finset.sum_congr rfl hstep]
  -- Use the truncation lemma for the sum of `gbeta`.
  have hMge : r ≤ min S.q (r + w - 1) := by
    rw [le_min_iff]
    constructor
    · exact (Finset.mem_Icc.mp hr).2
    · have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
      omega
  have hM9 : min S.q (r + w - 1) ≤ S.q := min_le_left _ _
  have hsum := gbeta_zero_terms_Jset (S := S) hr hMge hM9
  rw [hsum]
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ r)
    (by omega : 1 ≤ w)]
  have hqmin : min S.q (r + w - 1) = min S.q (r + w - 1) := rfl
  rw [hqmin, Nat.cast_sum]

lemma xOf_rsum {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
     {r : Nat} (hr : r ∈ (Finset.Icc 2 S.q : Finset Nat)) :
    (∑ τ : TypeIdx S, ∑ j ∈ (Jset S.q),
        if rOf τ = r then xOf S τ j else 0) ≤
      (Bchoose S.Pleft.card r : ℚ) := by
  classical
  have hswap : (∑ τ : TypeIdx S, ∑ j ∈ (Jset S.q),
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ (Jset S.q), ∑ τ : TypeIdx S,
        if rOf τ = r then xOf S τ j else 0 := by
    exact Finset.sum_comm
  rw [hswap]
  have hgb : (∑ j ∈ (Jset S.q), ∑ τ : TypeIdx S,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ (Jset S.q), (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_eq_gbeta hq hplast hj hr
  rw [hgb]
  have hr9 : r ≤ S.q := (Finset.mem_Icc.mp hr).2
  have hzero := gbeta_zero_terms_Jset (S := S) (M := S.q) hr hr9 le_rfl
  have hleft : (∑ j ∈ (Jset S.q), (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ (Jset S.q), if j ≤ S.q then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_Icc.mp hj).2]
  rw [hleft, hzero]
  have hq2 : 2 ≤ S.q := by omega
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  have hle := GeneralProfileBands.sum_gbeta_le_choose_gen S hq2 (r := r) hr1
  have hgT : GeneralProfileBands.gT S r =
      ∑ j ∈ Finset.Icc r S.q, Depth5Gen.gbeta S S.Pleft j r := rfl
  rw [← Nat.cast_sum]
  unfold Bchoose
  exact_mod_cast le_trans (by
    rw [← hgT]; exact hle) le_rfl

lemma H1Of_prof_eq_gBand_one (S : NS) (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0)
    {w : Nat} (hw : 1 ≤ w) :
    H1Of S w = GeneralProfileBands.gBand S w 1 := by
  unfold H1Of
  exact (GeneralProfileBands.gBand_one_eq S (by omega) hw).symm


/-- **Disjoint level fibres.**  Distinct levels `j ≠ j'` give disjoint
strata `stratumType S τ j` and `stratumType S τ j'`. -/

lemma stratumType_disjoint_level (S : NS) (τ : TypeIdx S) {j j' : Nat} (hne : j ≠ j') :
    Disjoint (stratumType S τ j) (stratumType S τ j') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hxG := (Finset.mem_filter.mp hx).1
  have hxG' := (Finset.mem_filter.mp hx').1
  have hlev1 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.mem_gStratum.mp hxG).1)).2
  have hlev2 := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j'
    (Depth5Gen.mem_gStratum.mp hxG').1)).2
  exact hne (Section5.inLevel_unique hlev1 hlev2)

/-- All level fibres of a type, over `(Jset S.q)`. -/
def Xall (S : NS) (τ : TypeIdx S) : Finset Nat :=
  (Jset S.q).biUnion (fun j => stratumType S τ j)

/-- **Type capacity.**  The sum over levels of `xOf S τ j` is at most
the multiset capacity `capOf S τ`. -/
lemma xOf_cap {S : NS} (hq : S.q = 11 ∨ S.q = 12) (hplast : S.p (S.q - 1) = 0) (τ : TypeIdx S) :
    (∑ j ∈ (Jset S.q), xOf S τ j) ≤ (capOf S τ : ℚ) := by
  classical
  let X := Xall S τ
  have hX_card : X.card = ∑ j ∈ (Jset S.q), (stratumType S τ j).card := by
    unfold X Xall
    exact Finset.card_biUnion (by
      intro j _ j' _ hne
      exact stratumType_disjoint_level S τ hne)
  have hsum_x : (∑ j ∈ (Jset S.q), xOf S τ j) =
      ((∑ j ∈ (Jset S.q), (stratumType S τ j).card : Nat) : ℚ) := by
    have hcast : (∑ j ∈ (Jset S.q), xOf S τ j) =
        ∑ j ∈ (Jset S.q), ((stratumType S τ j).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold xOf
      rw [if_pos hj]
    rw [hcast, Nat.cast_sum]
  rw [hsum_x, ← hX_card]
  rw [Nat.cast_le]
  -- Inject `X` into the set of symmetric powers of type `τ`.
  let Dom : Finset (Sym Nat (rOf τ)) :=
    (S.Pleft.sym (rOf τ)).filter
      (fun m => (∀ a ∈ m, a ∈ Bset S) ∧ idxOfSym S m = τ.1)
  let φ : Nat → Sym Nat (rOf τ) :=
    fun x => repSym S.Pleft (r := rOf τ) x
  have hmaps : Set.MapsTo φ ↑X ↑Dom := by
    intro x hx
    have hx' : x ∈ X := hx
    unfold X Xall at hx'
    rcases Finset.mem_biUnion.mp hx' with ⟨j, hj, hxj⟩
    have hxG := (Finset.mem_filter.mp hxj).1
    have htype := (Finset.mem_filter.mp hxj).2
    have hmB : ∀ a ∈ φ x, a ∈ Bset S := repSym_mem_Bset hq hxG
    have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp hxG).2.1
    have hmem : φ x ∈ S.Pleft.sym (rOf τ) := repSym_mem S.Pleft hxsum
    exact Finset.mem_filter.mpr ⟨hmem, hmB, htype⟩
  have hinj : Set.InjOn φ ↑X := by
    intro x hx x' hx' heq
    have hxX : x ∈ X := hx
    have hxX' : x' ∈ X := hx'
    unfold X Xall at hxX hxX'
    rcases Finset.mem_biUnion.mp hxX with ⟨j, hj, hxj⟩
    rcases Finset.mem_biUnion.mp hxX' with ⟨j', hj', hxj'⟩
    have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp (Finset.mem_filter.mp hxj).1).2.1
    have hx'sum : x' ∈ Section5.sumExact S.Pleft (rOf τ) :=
      (Depth5Gen.mem_gStratum.mp (Finset.mem_filter.mp hxj').1).2.1
    change repSym S.Pleft (r := rOf τ) x = repSym S.Pleft (r := rOf τ) x' at heq
    calc x = Depth5Bands.symSum (repSym S.Pleft (r := rOf τ) x) :=
          (repSym_symSum S.Pleft hxsum).symm
      _ = Depth5Bands.symSum (repSym S.Pleft (r := rOf τ) x') := by rw [heq]
      _ = x' := repSym_symSum S.Pleft hx'sum
  have hle1 : X.card ≤ Dom.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hle2 : Dom.card ≤ capOf S τ := by
    apply cap_card_le S hq hplast τ Dom
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.1
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.2
  exact hle1.trans hle2



/-- A type is active when every level occurring in it has a primitive in `B`. -/
def ActiveType (S : NS) (τ : TypeIdx S) : Prop :=
  ∀ u, 0 < cnt τ u → 0 < bOf S u

/-- A nonempty type fibre can only occur at an active profile level. -/
lemma activeType_of_pos {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : TypeIdx S} {j : Nat}
    (hpos : 0 < (stratumType S τ j).card) : ActiveType S τ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  unfold stratumType at hx
  rcases Finset.mem_filter.mp hx with ⟨hxG, htype⟩
  have hmB : ∀ a ∈ repSym S.Pleft (r := rOf τ) x, a ∈ Bset S :=
    repSym_mem_Bset hq hxG
  intro u hu
  have hcount : symCount S u (repSym S.Pleft (r := rOf τ) x) = cnt τ u := by
    have h := congrArg Fin.val (congrFun htype u)
    rw [idxOfSym_apply S hq _ (rOf_le_q τ) u] at h
    exact h
  have hcountpos : 0 < symCount S u (repSym S.Pleft (r := rOf τ) x) := by omega
  have hsum := symCount_eq_sum_ble (S := S)
    (m := repSym S.Pleft (r := rOf τ) x) hmB u
  have hne : (∑ a ∈ Ble S u, Multiset.count a
      (repSym S.Pleft (r := rOf τ) x : Multiset Nat)) ≠ 0 := by
    rw [← hsum]
    omega
  obtain ⟨a, ha, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcard : 0 < (Ble S u).card := Finset.card_pos.mpr ⟨a, ha⟩
  have hb := Ble_card (S := S) hq u
  omega

/-- A fixed count vector agrees with every level `symCount`. -/
lemma cnt_eq_symCount_of_idxOfSym (S : NS) (hq : S.q = 11 ∨ S.q = 12)
    {r : Nat} (m : Sym Nat r) (hr : r ≤ S.q) {τ : TypeIdx S}
    (htype : idxOfSym S m = τ.1) (u : Fin 10) : cnt τ u = symCount S u m := by
  have h := congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S hq m hr u] at h
  exact h.symm

/-- The level-one entry of a fixed count vector is the zero `symCount`. -/
lemma n1Of_eq_symCount_zero_of_idxOfSym (S : NS) (hq : S.q = 11 ∨ S.q = 12)
    {r : Nat} (m : Sym Nat r) (hr : r ≤ S.q) {τ : TypeIdx S}
    (htype : idxOfSym S m = τ.1) : n1Of τ = symCount S 0 m :=
  cnt_eq_symCount_of_idxOfSym S hq m hr htype 0

/-- Casting a natural level sum agrees with mapping integer casts. -/
lemma cast_levelOf_sum (S : NS) (m : Multiset ℕ) :
    ((m.map (fun p => Paper28Section2.levelOf S p)).sum : ℤ) =
      (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum := by
  have h := Paper9.sum_map_natCast (m.map (fun p => Paper28Section2.levelOf S p))
  simpa only [Multiset.map_map, Function.comp_apply] using h.symm

/-- The level-one count of a representative is its zero-index `symCount`. -/
lemma levelOneCount_eq_symCount_zero (S : NS) {r : Nat} (m : Sym Nat r) :
    Paper11.levelOneCount S (m : Multiset Nat) = symCount S 0 m := by
  classical
  simp only [Paper11.levelOneCount, symCount]
  congr 1
  funext a
  simp only [Fin.val_zero, zero_add]
  rw [Paper28Section2.inLevel_iff_levelOf]

/-- The weighted sum of levels can be counted over any finset containing the
representative's entries. -/
lemma map_levelOf_sum_eq_count (S : NS) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    ((m : Multiset Nat).map (fun a => Paper28Section2.levelOf S a)).sum =
      ∑ a ∈ Bset S, Multiset.count a (m : Multiset Nat) *
        Paper28Section2.levelOf S a := by
  classical
  rw [Finset.sum_multiset_map_count]
  simp_rw [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro a ha
    exact hm a (Multiset.mem_toFinset.mp ha)
  · intro a haB haNot
    have ha : a ∉ (m : Multiset Nat) := by
      simpa only [Multiset.mem_toFinset] using haNot
    rw [Multiset.count_eq_zero.mpr ha]
    simp

/-- The integer level sum of a canonical representative agrees with `tauS`. -/
lemma levelSum_eq_tauS {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : TypeIdx S} {r : Nat}
    (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset S)
    (htype : idxOfSym S m = τ.1) (hr : r ≤ S.q) :
    Paper11.levelSum S (m : Multiset Nat) = (tauS (τ.1 : Tau) : ℤ) := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 10)) : Set (Fin 10))
      (fun u => Ble S u) := by
    intro u _ v _ huv
    change Disjoint (Ble S u) (Ble S v)
    rw [Finset.disjoint_left]
    intro a hau hav
    have h1 := (mem_Ble.mp hau).2
    have h2 := (mem_Ble.mp hav).2
    have hlevel := Section5.inLevel_unique h1 h2
    apply huv
    exact Fin.ext (by omega)
  have hunion : (Finset.univ : Finset (Fin 10)).biUnion (fun u => Ble S u) = Bset S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
      exact (mem_Ble.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_Fin10_ble hq hplast ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hnat : ((m : Multiset Nat).map (fun a => Paper28Section2.levelOf S a)).sum =
      ∑ u : Fin 10, (u.1 + 1) * symCount S u m := by
    rw [map_levelOf_sum_eq_count S m hm, ← hunion, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro u _
    have hterm : ∀ a ∈ Ble S u, Paper28Section2.levelOf S a = u.1 + 1 := by
      intro a ha
      exact Paper28Section2.levelOf_eq_of_inLevel S (mem_Ble.mp ha).2
    rw [Finset.sum_congr rfl (fun a ha => by rw [hterm a ha])]
    rw [symCount_eq_sum_ble m hm u, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [Nat.mul_comm]
  have hcnt : ∀ u : Fin 10, cnt τ u = symCount S u m := by
    intro u
    exact cnt_eq_symCount_of_idxOfSym S hq m hr htype u
  have hsumLev : tauS (τ.1 : Tau) = ∑ u : Fin 10, (u.1 + 1) * symCount S u m := by
    unfold tauS
    apply Finset.sum_congr rfl
    intro u _
    rw [← hcnt u]
    rfl
  unfold Paper11.levelSum
  rw [← cast_levelOf_sum]
  exact_mod_cast hnat.trans hsumLev.symm

/-- Every nonempty type fibre lies in its public cell-free level window. -/
lemma stratumType_levelOK {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : TypeIdx S} {j : Nat}
    (hj : j ∈ Jset S.q) {x : Nat} (hx : x ∈ stratumType S τ j) :
    levelOK S.q (τ.1 : Tau) j := by
  classical
  unfold stratumType at hx
  rcases Finset.mem_filter.mp hx with ⟨hxG, htype⟩
  have hxG' := Depth5Gen.mem_gStratum.mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) := hxG'.2.1
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j hxG'.1
  let m : Sym Nat (rOf τ) := repSym S.Pleft (r := rOf τ) x
  have hmB : ∀ a ∈ m, a ∈ Bset S := repSym_mem_Bset hq hxG
  have hm : ∀ a ∈ (m : Multiset Nat), a ∈ S.Pleft ∧ a ≠ S.mult := by
    intro a ha
    exact mem_Bset.mp (hmB a ha)
  have hmcard : 2 ≤ (m : Multiset Nat).card := by
    rw [show (m : Multiset Nat).card = rOf τ from m.property]
    exact rOf_ge_two τ
  have hmsum : (m : Multiset Nat).sum = x := by
    exact repSym_symSum S.Pleft hxsum
  have hW := Paper11.window_multiset_refined (S := S) (j := j)
    (Finset.mem_Icc.mp hj).2 hxX hm hmcard hmsum
  have hlev := levelSum_eq_tauS hq hplast m hmB htype (rOf_le_q τ)
  have hn1 : Paper11.levelOneCount S (m : Multiset Nat) = tauN1 (τ.1 : Tau) := by
    rw [levelOneCount_eq_symCount_zero]
    exact (n1Of_eq_symCount_zero_of_idxOfSym S hq m (rOf_le_q τ) htype).symm
  have hcard : (m : Multiset Nat).card = tauR (τ.1 : Tau) := m.property
  simpa only [levelOK, lo, hi, c1, hlev, hn1, hcard] using hW

/-- Unsupported types have zero semigroup count at every level. -/
lemma xOf_eq_zero_of_not_active {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : TypeIdx S}
    (hτ : ¬ ActiveType S τ) (j : Nat) : xOf S τ j = 0 := by
  classical
  have hz : (stratumType S τ j).card = 0 := by
    by_contra hne
    exact hτ (activeType_of_pos hq hplast (Nat.pos_of_ne_zero hne))
  unfold xOf
  by_cases hj : j ∈ Jset S.q <;> simp [hj, hz]

/-- A positive semantic variable is active, in `2,…,q`, and in its free window. -/
lemma active_and_window_of_xOf_pos {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : TypeIdx S} {j : Nat}
    (hpos : 0 < xOf S τ j) :
    ActiveType S τ ∧ j ∈ Jset S.q ∧ levelOK S.q (τ.1 : Tau) j := by
  have hj : j ∈ Jset S.q := by
    by_contra hnot
    unfold xOf at hpos
    simp [hnot] at hpos
  have hcard : 0 < (stratumType S τ j).card := by
    unfold xOf at hpos
    rw [if_pos hj] at hpos
    exact_mod_cast hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact ⟨activeType_of_pos hq hplast hcard, hj, stratumType_levelOK hq hplast hj hx⟩

end
end Core
end LP
end Paper11
end NumericalSemigroup
