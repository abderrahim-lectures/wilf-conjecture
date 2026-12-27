import NumericalSemigroup.Paper6Q8Feasible
import NumericalSemigroup.Paper8Q9LP

/-!
# Paper 8, depth-nine semantic reduction (structural core)

Semigroup-side construction for `lem:q9lp`.
The finite 44-cell list and certificate are deliberately not defined here;
cell-dependent statements use `alphaQ S` or explicit rounding hypotheses.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000


/-!
# Multiset types, exact-length strata and the semigroup primal vector at `q = 9`

This module implements the `q = 9`, `p_8 = 0` multiset-type layer for
Paper 8, Lemma `lem:q9lp`.  It defines:
* count vectors `Idx = Fin 7 -> Fin 10` of total size `2 <= r <= 9`
  (`TypeIdx`), their length `rOf`, level sum `sumLev`, level-1 count
  `n1Of`, and multiplicity capacity `capOf`;
* the set `B = Pleft \ {m}` (`Bset9`) and its level slices `Ble`;
* symmetric-power counts `symCount`, the canonical type map `idxOfSym`,
  the type capacity bound `cap_card_le`, and the canonical representative
  `repSym` of an exact-length sum;
* the exact-length level strata `stratumType S τ j` and counts
  `xOf S τ j` for `2 <= j <= 9`.

All arithmetic is exact (`Nat`/`ℚ`).
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q9LP

noncomputable section

/-! ## Count vectors and types -/

/-- A count vector over the seven left levels `1,...,7`, each count at most
`9` (stored in `Fin 10`). -/
abbrev Idx := Fin 7 → Fin 10

/-- Total multiplicity of a count vector. -/
def idxSum (i : Idx) : Nat := ∑ u : Fin 7, (i u : Nat)

/-- A valid type has total multiplicity between `2` and `9`. -/
def ValidIdx (i : Idx) : Prop := idxSum i ∈ (Finset.Icc 2 9 : Finset Nat)

/-- The finite type of multiset types used in the `q = 9` relaxation. -/
abbrev TypeIdx := {i : Idx // ValidIdx i}

instance typeIdxDecEq : DecidableEq TypeIdx := by
  classical exact inferInstance

instance typeIdxFintype : Fintype TypeIdx := by
  classical exact Subtype.fintype _

/-- Multiplicity of level `u` in type `τ`. -/
def cnt (τ : TypeIdx) (u : Fin 7) : Nat := (τ.1 u : Nat)

/-- Exact length (total size) of a type. -/
def rOf (τ : TypeIdx) : Nat := idxSum τ.1

/-- Sum of the seven level indices of a type. -/
def sumLev (τ : TypeIdx) : Nat := ∑ u : Fin 7, (u.1 + 1) * cnt τ u

/-- Number of level-1 entries of a type. -/
def n1Of (τ : TypeIdx) : Nat := cnt τ 0

/-- `2 <= rOf τ <= 9`. -/
lemma rOf_mem (τ : TypeIdx) : rOf τ ∈ (Finset.Icc 2 9 : Finset Nat) := τ.2

/-- Every type has length at least two. -/
lemma rOf_ge_two (τ : TypeIdx) : 2 ≤ rOf τ := (Finset.mem_Icc.mp τ.2).1

/-- Every type has length at most nine. -/
lemma rOf_le_nine (τ : TypeIdx) : rOf τ ≤ 9 := (Finset.mem_Icc.mp τ.2).2

/-- The total count equals the sum of the multiplicities. -/
lemma idxSum_cnt (τ : TypeIdx) : (∑ u : Fin 7, cnt τ u) = rOf τ := rfl

/-- Explicit seven-term expansion of `rOf`. -/
lemma rOf_eq (τ : TypeIdx) :
    rOf τ = cnt τ 0 + cnt τ 1 + cnt τ 2 + cnt τ 3 + cnt τ 4 + cnt τ 5 + cnt τ 6 := by
  unfold rOf idxSum
  rw [Fin.sum_univ_seven]
  simp [cnt]

/-- Explicit seven-term expansion of `sumLev`. -/
lemma sumLev_eq (τ : TypeIdx) :
    sumLev τ = cnt τ 0 + 2 * cnt τ 1 + 3 * cnt τ 2 +
      4 * cnt τ 3 + 5 * cnt τ 4 + 6 * cnt τ 5 + 7 * cnt τ 6 := by
  unfold sumLev
  rw [Fin.sum_univ_seven]
  norm_num

/-- The sum of levels is at least the total count. -/
lemma sumLev_ge_rOf (τ : TypeIdx) : rOf τ ≤ sumLev τ := by
  rw [rOf_eq, sumLev_eq]
  omega

/-- The excess `sumLev - rOf` is the sum of `u * cnt τ u`. -/
lemma sumLev_eq_rOf_add (τ : TypeIdx) :
    sumLev τ = rOf τ + ∑ u : Fin 7, (u.1 : Nat) * cnt τ u := by
  -- Expand the sum of level indices explicitly.
  have h : (∑ u : Fin 7, (u.1 : Nat) * cnt τ u) =
      0 * cnt τ 0 + 1 * cnt τ 1 + 2 * cnt τ 2 + 3 * cnt τ 3 +
        4 * cnt τ 4 + 5 * cnt τ 5 + 6 * cnt τ 6 := by
    rw [Fin.sum_univ_seven]
    norm_num
  rw [sumLev_eq, rOf_eq, h]
  omega

/-- The number of non-level-1 entries equals `rOf - n1Of`. -/
lemma rOf_sub_n1Of (τ : TypeIdx) :
    rOf τ - n1Of τ = cnt τ 1 + cnt τ 2 + cnt τ 3 + cnt τ 4 + cnt τ 5 + cnt τ 6 := by
  -- Expand both sides into explicit sums of the seven counts.
  rw [rOf_eq]
  unfold n1Of
  omega

/-- The excess `sumLev - rOf` dominates the number of non-level-1 entries. -/
lemma rOf_sub_n1Of_le_sumLev_sub_rOf (τ : TypeIdx) :
    rOf τ - n1Of τ ≤ sumLev τ - rOf τ := by
  -- Rewrite with explicit sums and compare termwise.
  rw [rOf_sub_n1Of, sumLev_eq_rOf_add]
  have hsum : (∑ u : Fin 7, (u.1 : Nat) * cnt τ u) =
      0 * cnt τ 0 + 1 * cnt τ 1 + 2 * cnt τ 2 + 3 * cnt τ 3 +
        4 * cnt τ 4 + 5 * cnt τ 5 + 6 * cnt τ 6 := by
    rw [Fin.sum_univ_seven]
    norm_num
  rw [hsum, rOf_eq]
  omega

/-! ## Level capacity functions from the profile -/

/-- The cardinality `b_u` of `B = Pleft \ {m}` in level `u+1`:
`b_1 = p_1 - 1`, `b_u = p_u` for `u >= 2`. -/
def bOf (S : NS) (u : Fin 7) : Nat :=
  if u.1 = 0 then S.p 1 - 1 else S.p (u.1 + 1)

/-- The multiplicity capacity `capOf S τ = ∏_u C(b_u + cnt τ u - 1, cnt τ u)`. -/
def capOf (S : NS) (τ : TypeIdx) : Nat :=
  ∏ u : Fin 7, Nat.choose (bOf S u + cnt τ u - 1) (cnt τ u)

/-- The set `B = Pleft \ {m}` of (n-1) nonzero left primitives. -/
def Bset9 (S : NS) : Finset Nat := S.Pleft.erase S.mult

/-! ## Basic membership facts for `B` and its level slices -/

/-- Membership characterization of `Bset9`. -/
lemma mem_Bset9 {S : NS} {a : Nat} :
    a ∈ Bset9 S ↔ a ∈ S.Pleft ∧ a ≠ S.mult := by
  unfold Bset9
  rw [Finset.mem_erase]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `m` is a left primitive at depth nine. -/
lemma mult_mem_Pleft9 {S : NS} (hq : S.q = 9) : S.mult ∈ S.Pleft :=
  GeneralProfileBands.mult_mem_Pleft_gen (S := S) (by omega)

/-- Every element of `Pleft` belongs to `S`. -/
lemma Pleft_mem_S9 {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : a ∈ S :=
  ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

/-- Every element of `Pleft` is primitive. -/
lemma Pleft_primitive9 {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1

/-- Every element of `Pleft` lies below the conductor. -/
lemma Pleft_lt_conductor9 {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

/-- Decomposition of `Pleft` into primitive levels `1,...,8`. -/
lemma Pleft_eq_biUnion_Plevel9 (S : NS) (hq : S.q = 9) :
    S.Pleft = (Finset.Icc 1 8).biUnion S.Plevel := by
  have h := GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S (by omega : 2 ≤ S.q)
  simpa [hq] using h

/-- Level slice of `Bset9` at level `j`. -/
def BleJ (S : NS) (j : Nat) : Finset Nat := by
  classical
  exact (Bset9 S).filter (fun a => S.inLevel j a)

/-- Level slice of `Bset9` at the level corresponding to `u : Fin 7`. -/
def Ble (S : NS) (u : Fin 7) : Finset Nat := BleJ S (u.1 + 1)

/-- Membership in `BleJ`. -/
lemma mem_BleJ {S : NS} {j : Nat} {a : Nat} :
    a ∈ BleJ S j ↔ a ∈ Bset9 S ∧ S.inLevel j a := by
  classical
  unfold BleJ
  rw [Finset.mem_filter]

/-- Membership in `Ble`. -/
lemma mem_Ble {S : NS} {u : Fin 7} {a : Nat} :
    a ∈ Ble S u ↔ a ∈ Bset9 S ∧ S.inLevel (u.1 + 1) a :=
  mem_BleJ

/-- Every element of `Bset9` lies in one of the seven level slices. -/
lemma exists_Fin7_ble {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {a : Nat} (ha : a ∈ Bset9 S) : ∃ u : Fin 7, a ∈ Ble S u := by
  classical
  have hP : a ∈ S.Pleft := (mem_Bset9.mp ha).1
  have hmem := (Pleft_eq_biUnion_Plevel9 S hq) ▸ hP
  rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, haj⟩
  have hj' := Finset.mem_Icc.mp hj
  have hj8 : j ≠ 8 := by
    intro h
    subst h
    have hpos : 0 < S.p 8 := by
      simpa [NS.p] using (Finset.card_pos.mpr ⟨a, haj⟩)
    omega
  have hj17 : j ∈ Finset.Icc 1 7 := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  let u : Fin 7 := ⟨j - 1, by omega⟩
  refine ⟨u, ?_⟩
  have hu : u.1 + 1 = j := by dsimp [u]; omega
  unfold Ble BleJ
  rw [hu]
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rw [mem_Bset9]
    refine ⟨hP, ?_⟩
    intro h
    exact (mem_Bset9.mp ha).2 h
  · exact ((S.mem_Plevel).1 haj).2.1

/-- `BleJ` at level `1..7` is `Plevel j` with `m` removed. -/
lemma BleJ_eq_Plevel_erase {S : NS} (hq : S.q = 9) {j : Nat}
    (hj1 : 1 ≤ j) (hj7 : j ≤ 7) :
    BleJ S j = (S.Plevel j).erase S.mult := by
  classical
  ext x
  constructor
  · intro hx
    unfold BleJ at hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hlev⟩
    rcases mem_Bset9.mp hxB with ⟨hxP, hxne⟩
    have hprim := Pleft_primitive9 hxP
    have hxS := Pleft_mem_S9 hxP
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
    rw [mem_Bset9]
    exact ⟨(S.mem_Pleft).2 ⟨hprimMem, hxltc⟩, hxne⟩

/-- The cardinality of each level slice `Ble S u` is `bOf S u`. -/
lemma Ble_card {S : NS} (hq : S.q = 9) (u : Fin 7) :
    (Ble S u).card = bOf S u := by
  classical
  have hu1 : 1 ≤ u.1 + 1 := by omega
  have hu7 : u.1 + 1 ≤ 7 := by omega
  change (BleJ S (u.1 + 1)).card = bOf S u
  rw [BleJ_eq_Plevel_erase hq hu1 hu7]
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

/-- Restrict a multiset of `Bset9` elements to one level slice. -/
def levelFilter (S : NS) (u : Fin 7) (M : Multiset Nat) : Multiset Nat := by
  classical
  exact Multiset.filter (fun a => S.inLevel (u.1 + 1) a) M

/-- Membership in `levelFilter`. -/
lemma mem_levelFilter {S : NS} {u : Fin 7} {M : Multiset Nat} {a : Nat} :
    a ∈ levelFilter S u M ↔ a ∈ M ∧ S.inLevel (u.1 + 1) a := by
  classical
  unfold levelFilter
  rw [Multiset.mem_filter]

/-- Number of elements of a symmetric power `m` lying in level `u+1`. -/
def symCount (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r) : Nat := by
  classical
  exact Multiset.countP (fun a => S.inLevel (u.1 + 1) a) (m : Multiset Nat)

/-- `symCount` is at most the total size `r`. -/
lemma symCount_le_card (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r) :
    symCount S u m ≤ r := by
  classical
  unfold symCount
  exact (Multiset.countP_le_card _ _).trans_eq m.property

/-- For `r <= 9`, each level count is strictly below `10`. -/
lemma symCount_lt10 (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r) (hr : r ≤ 9) :
    symCount S u m < 10 := by
  have := symCount_le_card S u m
  omega

/-- The count vector of a symmetric power `m`. -/
def idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) : Idx :=
  fun u => if h : symCount S u m < 10 then ⟨symCount S u m, h⟩ else 0

/-- Evaluation of `idxOfSym` when `r <= 9`. -/
lemma idxOfSym_apply (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 9) (u : Fin 7) :
    (idxOfSym S m u : Nat) = symCount S u m := by
  unfold idxOfSym
  simp [symCount_lt10 S u m hr]

/-- `symCount` as a sum of multiplicities over the level slice. -/
lemma symCount_eq_sum_ble {S : NS} {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset9 S) (u : Fin 7) :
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
lemma sum_symCount_eq {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) {r : Nat}
    (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) :
    (∑ u : Fin 7, symCount S u m) = r := by
  classical
  simp_rw [symCount_eq_sum_ble m hm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7))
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
  have hunion : (Finset.univ : Finset (Fin 7)).biUnion (fun u => Ble S u) = Bset9 S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
      exact (mem_Ble.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_Fin7_ble hq hp8 ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hsw : (∑ u : Fin 7, ∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat)) =
      ∑ a ∈ Bset9 S, Multiset.count a (m : Multiset Nat) := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  rw [hsw]
  have hcard := Multiset.sum_count_eq_card (s := Bset9 S) (m := (m : Multiset Nat)) hm
  rw [hcard]
  exact m.property

/-- Casting a symmetric power between equal sizes preserves its multiset. -/
lemma sym_cast_val {α : Type*} {n m : Nat} (h : n = m) (s : Sym α n) :
    ((h ▸ s : Sym α m) : Multiset α) = (s : Multiset α) := by
  subst h
  rfl

/-- Restrict a multiset of `Bset9` elements to level `u`. -/
def splitMultiset (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset9 S) : Multiset ↥(Ble S u) := by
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
lemma splitMultiset_map_val (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset9 S) :
    Multiset.map Subtype.val (splitMultiset S u m hm) =
      levelFilter S u (m : Multiset Nat) := by
  classical
  unfold splitMultiset levelFilter
  rw [Multiset.map_pmap]
  change Multiset.pmap (fun a (_ : a ∈ Multiset.filter (fun a => S.inLevel (u.1 + 1) a) (m : Multiset Nat)) => a) _ _ = _
  rw [Multiset.pmap_eq_map]
  exact Multiset.map_id _

/-- The cardinality of `splitMultiset` is `symCount`. -/
lemma splitMultiset_card (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset9 S) :
    (splitMultiset S u m hm).card = symCount S u m := by
  classical
  unfold splitMultiset symCount
  rw [Multiset.card_pmap, Multiset.countP_eq_card_filter]

/-- The symmetric power of fixed level counts inside `Ble S u`. -/
def splitSym (S : NS) (u : Fin 7) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset9 S) : Sym ↥(Ble S u) (symCount S u m) :=
  ⟨splitMultiset S u m hm, splitMultiset_card S u m hm⟩

/-- The type of a symmetric power of size `r ∈ [2,9]`. -/
def typeOfSym (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S)
    (hr : r ∈ (Finset.Icc 2 9 : Finset Nat)) : TypeIdx :=
  ⟨idxOfSym S m, by
    rw [ValidIdx, idxSum]
    have hsum1 : (∑ u : Fin 7, (idxOfSym S m u : Nat)) = ∑ u : Fin 7, symCount S u m := by
      apply Finset.sum_congr rfl
      intro u _
      exact idxOfSym_apply S m (Finset.mem_Icc.mp hr).2 u
    have hsum : (∑ u : Fin 7, (idxOfSym S m u : Nat)) = r := by
      rw [hsum1]
      exact sum_symCount_eq hq hp8 m hm
    rw [hsum]
    exact hr⟩

/-- Split a symmetric power whose count vector is fixed by `τ` into one
symmetric power per level slice. -/
def splitSymFixed (S : NS) (τ : TypeIdx) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset9 S) (htype : idxOfSym S m = τ.1)
    (u : Fin 7) : Sym ↥(Ble S u) (cnt τ u) := by
  refine ⟨splitMultiset S u m hm, ?_⟩
  rw [splitMultiset_card]
  have hval : (idxOfSym S m u : Nat) = (τ.1 u : Nat) :=
    congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S m (rOf_le_nine τ) u] at hval
  exact hval

/-- Underlying multiset of `splitSymFixed` is the level filter. -/
lemma splitSymFixed_map_val (S : NS) (τ : TypeIdx) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset9 S) (htype : idxOfSym S m = τ.1) (u : Fin 7) :
    Multiset.map Subtype.val (splitSymFixed S τ m hm htype u : Multiset ↥(Ble S u)) =
      levelFilter S u (m : Multiset Nat) := by
  unfold splitSymFixed
  exact splitMultiset_map_val S u m hm

/-- Injectivity of the level-splitting map on a fixed type. -/
lemma splitSymFixed_injective {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    (τ : TypeIdx) {m m' : Sym Nat (rOf τ)}
    (hm : ∀ a ∈ m, a ∈ Bset9 S) (hm' : ∀ a ∈ m', a ∈ Bset9 S)
    (htype : idxOfSym S m = τ.1) (htype' : idxOfSym S m' = τ.1)
    (h : ∀ u, splitSymFixed S τ m hm htype u = splitSymFixed S τ m' hm' htype' u) :
    m = m' := by
  classical
  -- First show that every level filter agrees.
  have hfilter : ∀ u : Fin 7,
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
    · obtain ⟨u, hu⟩ := exists_Fin7_ble hq hp8 (hm a ha)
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
abbrev Target (S : NS) (τ : TypeIdx) : Type :=
  ∀ u : Fin 7, Sym ↥(Ble S u) (cnt τ u)

/-- Tuple of level-split symmetric powers attached to a multiset. -/
def tupleOfSym (S : NS) (τ : TypeIdx) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset9 S) (htype : idxOfSym S m = τ.1) : Target S τ :=
  fun u => splitSymFixed S τ m hm htype u

/-- **Type capacity bound.**  The number of admissible multisets of a
fixed type `τ` is at most `capOf S τ`. -/
lemma cap_card_le (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0) (τ : TypeIdx)
    (U : Finset (Sym Nat (rOf τ)))
    (hm : ∀ m ∈ U, ∀ a ∈ m, a ∈ Bset9 S)
    (htype : ∀ m ∈ U, idxOfSym S m = τ.1) :
    U.card ≤ capOf S τ := by
  classical
  by_cases hUempty : U = ∅
  · simp [hUempty]
  · obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
    let fallback : Target S τ := tupleOfSym S τ m0 (hm m0 hm0) (htype m0 hm0)
    let f : Sym Nat (rOf τ) → Target S τ := fun m =>
      if hU : m ∈ U then tupleOfSym S τ m (hm m hU) (htype m hU) else fallback
    have hmaps : Set.MapsTo f ↑U ↑(Finset.univ : Finset (Target S τ)) := by
      intro m _; simp
    have hinj : Set.InjOn f ↑U := by
      intro m hmU m' hmU' hff
      have hmUm : m ∈ U := hmU
      have hmUm' : m' ∈ U := hmU'
      have hfm : f m = tupleOfSym S τ m (hm m hmUm) (htype m hmUm) := by
        simp [f, hmUm]
      have hfm' : f m' = tupleOfSym S τ m' (hm m' hmUm') (htype m' hmUm') := by
        simp [f, hmUm']
      rw [hfm, hfm'] at hff
      exact splitSymFixed_injective hq hp8 τ (hm m hmUm) (hm m' hmUm')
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
never uses `m`; its entries all lie in `Bset9`. -/
lemma repSym_mem_Bset {S : NS} (hq : S.q = 9) {j r x : Nat}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset9 S := by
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
  rw [mem_Bset9]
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
    exact Pleft_mem_S9 ((Finset.mem_sym_iff.mp hamem) b hb')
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

end
end Q9LP


/-!
# Exact-length strata, the primal vector and level bounds at `q = 9`

This module constructs the semigroup-side primal vector `xOf S τ j` for
a depth-nine numerical semigroup `S` with `p_8 = 0`, indexed by
multiset types `τ : TypeIdx` and levels `j ∈ {2,...,9}`, and proves the
level-window bounds `loAlpha α τ <= j <= hiAlpha α τ` for `α = ρ / m`
in a cell of `cells44`.

Key ingredients:
* the abstract level-sum lower/upper bounds for a representative
  multiset (`symSum_lower_bound`, `symSum_upper_bound`);
* the cell specifications `Q9Cells.cells44_open_spec` and
  `Q9Cells.cells44_point_spec`, with `cell_bounds_of_contains`;
* the canonical type map of an exact-length stratum element and the
  partition of `gStratum` into type fibres.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q9LP

noncomputable section

/-- The level index set `J = {2,3,...,9}` of decomposable Apéry levels. -/
def Jset : Finset Nat := Finset.Icc 2 9

/-- `α = ρ / m` as a rational number. -/
def alphaQ (S : NS) : ℚ := (S.rho : ℚ) / (S.mult : ℚ)

/-- `0 <= α < 1`. -/
lemma alphaQ_nonneg (S : NS) : 0 ≤ alphaQ S := by
  unfold alphaQ
  positivity

/-- `α < 1`. -/
lemma alphaQ_lt_one (S : NS) : alphaQ S < 1 := by
  unfold alphaQ
  have hm : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  rw [div_lt_one hm]
  exact_mod_cast S.rho_lt_mult

/-- `ρ <= k m` for every positive `k`. -/
lemma rho_le_mul_level (S : NS) {k : Nat} (hk : 1 ≤ k) :
    S.rho ≤ k * S.mult := by
  have hmul : S.mult ≤ k * S.mult := by
    calc S.mult = 1 * S.mult := (one_mul _).symm
      _ ≤ k * S.mult := Nat.mul_le_mul_right S.mult hk
  exact S.rho_lt_mult.le.trans hmul

/-- The level `j` of an Apéry element is the floor of `(x + ρ)/m`. -/
lemma floor_level_eq (S : NS) {j x : Nat} (hj : 1 ≤ j) (hlev : S.inLevel j x) :
    Int.floor (((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ)) = (j : ℤ) := by
  have hmpos : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  rw [Int.floor_eq_iff]
  constructor
  · -- Lower bound `j m <= x + ρ`.
    rw [le_div_iff₀ hmpos]
    have hlow := hlev.1
    have hge : S.rho ≤ j * S.mult := rho_le_mul_level S hj
    have hjle : j * S.mult ≤ x + S.rho := by omega
    have hcast : ((j : ℚ) * (S.mult : ℚ)) ≤ (x : ℚ) + (S.rho : ℚ) := by
      exact_mod_cast hjle
    push_cast
    exact hcast
  · -- Upper bound `x + ρ < (j + 1) m`.
    rw [div_lt_iff₀ hmpos]
    have hup := hlev.2
    have hge : S.rho ≤ (j + 1) * S.mult := rho_le_mul_level S (by omega)
    have hlt : x + S.rho < (j + 1) * S.mult := by omega
    have hcast : (x : ℚ) + (S.rho : ℚ) < ((j + 1 : Nat) : ℚ) * (S.mult : ℚ) := by
      exact_mod_cast hlt
    have hright : (((j : ℤ) : ℚ) + 1) * (S.mult : ℚ) =
        ((j + 1 : Nat) : ℚ) * (S.mult : ℚ) := by push_cast; ring
    rw [hright]
    exact hcast

/-! ## Sum of a symmetric power in terms of its level slice counts -/

/-- A sum of elements of `S` belongs to `S`. -/
lemma multiset_sum_mem_S' {S : NS} {t : Multiset Nat}
    (ht : ∀ a ∈ t, a ∈ S) : t.sum ∈ S :=
  multiset_sum_mem_S ht

/-- The sum of a symmetric power over `Bset9` equals a weighted sum over
the level slices. -/
lemma symSum_eq_sum_ble (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) :
    (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) := by
  classical
  -- Rewrite the multiset sum as a count-weighted sum over `Bset9`.
  have hsubset : (∑ a ∈ (m : Multiset Nat).toFinset,
        Multiset.count a (m : Multiset Nat) • a) =
      ∑ a ∈ Bset9 S, Multiset.count a (m : Multiset Nat) • a := by
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      exact hm a (Multiset.mem_toFinset.mp ha)
    · intro a haB ha_not
      have hcount0 : Multiset.count a (m : Multiset Nat) = 0 := by
        rw [Multiset.count_eq_zero]
        intro ha
        exact ha_not (Multiset.mem_toFinset.mpr ha)
      simp [hcount0]
  have hmain : (m : Multiset Nat).sum =
      ∑ a ∈ Bset9 S, Multiset.count a (m : Multiset Nat) • a := by
    rw [Finset.sum_multiset_count]
    exact hsubset
  have hnat : Depth5Bands.symSum m =
      ∑ a ∈ Bset9 S, Multiset.count a (m : Multiset Nat) * a := by
    unfold Depth5Bands.symSum
    simpa [nsmul_eq_mul] using hmain
  rw [hnat]
  push_cast
  -- Partition `Bset9` into the seven level slices.
  have hbij : (∑ a ∈ Bset9 S, (Multiset.count a (m : Multiset Nat) : ℚ) * (a : ℚ)) =
      ∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7))
        (fun u => Ble S u) := by
      intro u _ v _ huv
      change Disjoint (Ble S u) (Ble S v)
      rw [Finset.disjoint_left]
      intro a hau hav
      have hlevel := Section5.inLevel_unique (mem_Ble.mp hau).2 (mem_Ble.mp hav).2
      exact huv (Fin.ext (by omega))
    have hunion : (Finset.univ : Finset (Fin 7)).biUnion (fun u => Ble S u) = Bset9 S := by
      ext a
      constructor
      · intro ha
        rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
        exact (mem_Ble.mp hau).1
      · intro ha
        obtain ⟨u, hu⟩ := exists_Fin7_ble hq hp8 ha
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
    rw [← hunion, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hbij]

/-- The level weight `∑ (u+1) * symCount u` of a symmetric power. -/
def levelWeight (S : NS) {r : Nat} (m : Sym Nat r) : Nat :=
  ∑ u : Fin 7, (u.1 + 1) * symCount S u m

/-- Pointwise lower bound for a sum over one level slice. -/
lemma symSum_lower_aux (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) :
    (∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) ≥
      ∑ u : Fin 7,
        ((((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (symCount S u m : ℚ)) := by
  classical
  apply Finset.sum_le_sum
  intro u _
  -- Pointwise lower bound on elements of `Ble S u`.
  have hbnd : ∀ a ∈ Ble S u,
      (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
          (if u = 0 then 0 else (S.rho : ℚ))) ≤ (a : ℚ) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have haB := (mem_Ble.mp ha).1
    by_cases hu0 : u = 0
    · -- Level 1: `a` is a positive element of `S` strictly larger than `m`.
      subst hu0
      simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, ite_true, sub_zero]
      have haP := (mem_Bset9.mp haB).1
      have hne := (mem_Bset9.mp haB).2
      have haS := Pleft_mem_S9 haP
      have hpos := (Pleft_primitive9 haP).2.1
      have hmm := S.mult_le haS hpos
      have hgt : S.mult < a := lt_of_le_of_ne hmm (by omega)
      exact_mod_cast hgt.le
    · -- Levels >= 2: use the interval lower endpoint `(u+1)m - ρ`.
      simp only [hu0, ite_false]
      have hlow := hlev.1
      have hsub : S.rho ≤ (u.1 + 1) * S.mult := rho_le_mul_level S (by omega)
      have hcast : (((u.1 + 1) * S.mult - S.rho : Nat) : ℚ) =
          ((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
        rw [Nat.cast_sub hsub]
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hlow
  calc (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ))
      ≥ ∑ a ∈ Ble S u,
          ((((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
              (if u = 0 then 0 else (S.rho : ℚ))) *
            (Multiset.count a (m : Multiset Nat) : ℚ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
    _ = (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (∑ a ∈ Ble S u, (Multiset.count a (m : Multiset Nat) : ℚ)) := by
        rw [Finset.mul_sum]
    _ = (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
            (if u = 0 then 0 else (S.rho : ℚ))) *
          (symCount S u m : ℚ) := by
        rw [← Nat.cast_sum, ← symCount_eq_sum_ble m hm u]

/-- Lower bound on the sum of a symmetric power:
`x + (r - c_1) ρ >= levelWeight * m`. -/
lemma symSum_lower_bound (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) :
    (Depth5Bands.symSum m : ℚ) + ((r - symCount S 0 m : Nat) : ℚ) * (S.rho : ℚ) ≥
      (levelWeight S m : ℚ) * (S.mult : ℚ) := by
  classical
  let c : Fin 7 → Nat := fun u => symCount S u m
  let b : Fin 7 → ℚ := fun u =>
    (((u.1 + 1 : Nat) : ℚ) * (S.mult : ℚ) -
      (if u = 0 then 0 else (S.rho : ℚ)))
  have h1 : (Depth5Bands.symSum m : ℚ) =
      ∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) :=
    symSum_eq_sum_ble S hq hp8 m hm
  have h2 : (∑ u : Fin 7, b u * (c u : ℚ)) ≤
      ∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) :=
    symSum_lower_aux S hq hp8 m hm
  have hsum := sum_symCount_eq hq hp8 m hm
  -- Expand the seven level counts.
  have hsumQ : (c 0 : ℚ) + (c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) +
      (c 5 : ℚ) + (c 6 : ℚ) = (r : ℚ) := by
    have h := congrArg (fun n : Nat => (n : ℚ)) hsum
    simp only [c]
    rw [Fin.sum_univ_seven] at h
    push_cast at h
    linarith
  have hc0le : c 0 ≤ r := symCount_le_card S 0 m
  have hrsub : ((r - c 0 : Nat) : ℚ) = (r : ℚ) - (c 0 : ℚ) :=
    Nat.cast_sub hc0le
  have hdiff : (r : ℚ) - (c 0 : ℚ) = (c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) + (c 5 : ℚ) + (c 6 : ℚ) := by
    linarith
  have hLHS : (∑ u : Fin 7, b u * (c u : ℚ)) =
      (levelWeight S m : ℚ) * (S.mult : ℚ) -
        (S.rho : ℚ) * ((c 1 : ℚ) + (c 2 : ℚ) + (c 3 : ℚ) + (c 4 : ℚ) + (c 5 : ℚ) + (c 6 : ℚ)) := by
    rw [Fin.sum_univ_seven]
    simp only [b, c, levelWeight]
    rw [Fin.sum_univ_seven]
    norm_num
    ring
  rw [h1, hrsub, hdiff]
  rw [hLHS] at h2
  linarith

/-- Pointwise upper bound for a sum over one level slice. -/
lemma symSum_upper_per_level (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) (u : Fin 7) :
    (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) ≤
      ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ)) := by
  classical
  have hbnd : ∀ a ∈ Ble S u,
      (a : ℚ) ≤ (((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : Nat) : ℚ) =
        ((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup.le
  calc (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ))
      ≤ ∑ a ∈ Ble S u,
          ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
            (Multiset.count a (m : Multiset Nat) : ℚ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
    _ = ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (∑ a ∈ Ble S u, (Multiset.count a (m : Multiset Nat) : ℚ))) := by
        rw [Finset.mul_sum]
    _ = ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) := by
        rw [← Nat.cast_sum, ← symCount_eq_sum_ble m hm u]

/-- Strict upper bound when a level slice is nonempty. -/
lemma symSum_upper_strict_level (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) (u : Fin 7)
    (hpos : 0 < symCount S u m) :
    (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
      ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ)) := by
  classical
  have hbnd : ∀ a ∈ Ble S u,
      (a : ℚ) ≤ (((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    intro a ha
    have hlev := (mem_Ble.mp ha).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : Nat) : ℚ) =
        ((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup.le
  -- Find an element with positive multiplicity in the level slice.
  have hsum_pos : 0 < ∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat) := by
    rw [← symCount_eq_sum_ble m hm u]
    exact hpos
  have hne : (∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat)) ≠ 0 := by omega
  obtain ⟨a0, ha0mem, hcount_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcount_pos : 0 < Multiset.count a0 (m : Multiset Nat) := Nat.pos_of_ne_zero hcount_ne
  have hbnd_strict : (a0 : ℚ) <
      (((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) := by
    have hlev := (mem_Ble.mp ha0mem).2
    have hup := hlev.2
    have hsub : S.rho ≤ (u.1 + 2) * S.mult := rho_le_mul_level S (by omega)
    have hcast : (((u.1 + 2) * S.mult - S.rho : Nat) : ℚ) =
        ((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ) := by
      rw [Nat.cast_sub hsub]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hup
  have hle : ∀ a ∈ Ble S u,
      (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) ≤
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (Multiset.count a (m : Multiset Nat) : ℚ)) := by
    intro a ha
    exact mul_le_mul_of_nonneg_right (hbnd a ha) (Nat.cast_nonneg _)
  have hlt : ∃ a ∈ Ble S u,
      (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ) <
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (Multiset.count a (m : Multiset Nat) : ℚ)) := by
    refine ⟨a0, ha0mem, ?_⟩
    exact mul_lt_mul_of_pos_right hbnd_strict (Nat.cast_pos.mpr hcount_pos)
  have hstrict := Finset.sum_lt_sum hle hlt
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← symCount_eq_sum_ble m hm u] at hstrict
  exact hstrict

/-- Upper bound on the sum of a symmetric power:
`symSum m + ρ < (levelWeight + r) m - (r-1) ρ`. -/
lemma symSum_upper_bound (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset9 S) (hrpos : 0 < r) :
    (Depth5Bands.symSum m : ℚ) + (S.rho : ℚ) <
      (((levelWeight S m + r : Nat) : ℚ) * (S.mult : ℚ) -
        ((r - 1 : Nat) : ℚ) * (S.rho : ℚ)) := by
  classical
  have h1 := symSum_eq_sum_ble S hq hp8 m hm
  have hleU : ∀ u : Fin 7,
      (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) ≤
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    fun u => symSum_upper_per_level S hq hp8 m hm u
  have hsum := sum_symCount_eq hq hp8 m hm
  have hne : (∑ u : Fin 7, symCount S u m) ≠ 0 := by omega
  obtain ⟨u0, _, hu0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu0pos : 0 < symCount S u0 m := Nat.pos_of_ne_zero hu0ne
  have hltU : ∃ u : Fin 7,
      (∑ a ∈ Ble S u, (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    ⟨u0, symSum_upper_strict_level S hq hp8 m hm u0 hu0pos⟩
  have hstrict : (∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
      ∑ u : Fin 7,
        ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
          (symCount S u m : ℚ)) :=
    Finset.sum_lt_sum (fun u _ => hleU u)
      (by
        obtain ⟨u0, hu0⟩ := hltU
        exact ⟨u0, Finset.mem_univ u0, hu0⟩)
  -- Evaluate the right-hand side using `∑ symCount = r`.
  have hRHS : (∑ u : Fin 7,
      ((((u.1 + 2 : Nat) : ℚ) * (S.mult : ℚ) - (S.rho : ℚ)) *
        (symCount S u m : ℚ))) =
      (((levelWeight S m + r : Nat) : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ)) := by
    have hsumQ : (symCount S 0 m : ℚ) + (symCount S 1 m : ℚ) +
        (symCount S 2 m : ℚ) + (symCount S 3 m : ℚ) +
        (symCount S 4 m : ℚ) + (symCount S 5 m : ℚ) + (symCount S 6 m : ℚ) = (r : ℚ) := by
      have h := congrArg (fun n : Nat => (n : ℚ)) hsum
      rw [Fin.sum_univ_seven] at h
      push_cast at h
      linarith
    rw [Fin.sum_univ_seven]
    simp only [levelWeight]
    rw [Fin.sum_univ_seven]
    norm_num
    -- Substitute the total count identity.
    have hsumQ' : (r : ℚ) = (symCount S 0 m : ℚ) + (symCount S 1 m : ℚ) +
        (symCount S 2 m : ℚ) + (symCount S 3 m : ℚ) +
        (symCount S 4 m : ℚ) + (symCount S 5 m : ℚ) + (symCount S 6 m : ℚ) := hsumQ.symm
    rw [hsumQ']
    ring
  rw [h1]
  have hst : (∑ u : Fin 7, ∑ a ∈ Ble S u,
        (a : ℚ) * (Multiset.count a (m : Multiset Nat) : ℚ)) <
      (((levelWeight S m + r : Nat) : ℚ) * (S.mult : ℚ) -
        (r : ℚ) * (S.rho : ℚ)) := by
    exact lt_of_lt_of_eq hstrict hRHS
  have hr1 : ((r - 1 : Nat) : ℚ) = (r : ℚ) - 1 := by
    have : 1 ≤ r := by omega
    rw [Nat.cast_sub this]
    norm_num
  rw [hr1]
  linarith

/-! ## Type fibres of the exact-length strata -/

/-- The exact-length type fibre: elements of the level-`j` exact-`rOf τ`
stratum whose canonical representative has count vector `τ`. -/
def stratumType (S : NS) (τ : TypeIdx) (j : Nat) : Finset Nat := by
  classical
  exact (Depth5Gen.gStratum S S.Pleft j (rOf τ)).filter
    (fun x => idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1)

/-- The rational primal variable `x_{τ,j}`: the cardinality of the type
fibre at level `j`, and zero for `j ∉ Jset`. -/
def xOf (S : NS) (τ : TypeIdx) (j : Nat) : ℚ := by
  classical
  exact if j ∈ Jset then ((stratumType S τ j).card : ℚ) else 0

/-- The index sum of the canonical type of an exact-length stratum
element equals its length `r`. -/
lemma idxSum_idxOfSym_of_mem_gStratum {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {j r x : Nat} (hr : r ∈ (Finset.Icc 2 9 : Finset Nat))
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    idxSum (idxOfSym S (repSym S.Pleft (r := r) x)) = r := by
  classical
  have hxsum : x ∈ Section5.sumExact S.Pleft r :=
    (Depth5Gen.mem_gStratum.mp hxG).2.1
  have hmB : ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset9 S :=
    repSym_mem_Bset hq hxG
  have hsumCount := sum_symCount_eq hq hp8 (repSym S.Pleft (r := r) x) hmB
  change (∑ u : Fin 7, (idxOfSym S (repSym S.Pleft (r := r) x) u : Nat)) = r
  have hchange : (∑ u : Fin 7, (idxOfSym S (repSym S.Pleft (r := r) x) u : Nat)) =
      ∑ u : Fin 7, symCount S u (repSym S.Pleft (r := r) x) := by
    apply Finset.sum_congr rfl
    intro u _
    exact idxOfSym_apply S (repSym S.Pleft (r := r) x) (Finset.mem_Icc.mp hr).2 u
  rw [hchange]
  exact hsumCount

/-- Partition of each exact-length stratum into the type fibres. -/
lemma gStratum_eq_biUnion_stratumType (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {j r : Nat} (hr : r ∈ (Finset.Icc 2 9 : Finset Nat)) :
    Depth5Gen.gStratum S S.Pleft j r =
      (Finset.univ.filter (fun τ : TypeIdx => rOf τ = r)).biUnion
        (fun τ => stratumType S τ j) := by
  classical
  ext x
  constructor
  · intro hxG
    have hsum_idx := idxSum_idxOfSym_of_mem_gStratum hq hp8 hr hxG
    let i : Idx := idxOfSym S (repSym S.Pleft (r := r) x)
    have hi : ValidIdx i := by
      rw [ValidIdx]
      rw [show idxSum i = r from hsum_idx]
      exact hr
    let τ0 : TypeIdx := ⟨i, hi⟩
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
lemma stratumType_disjoint (S : NS) (j : Nat) {τ τ' : TypeIdx} (hne : τ ≠ τ') :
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
lemma sum_xOf_eq_gbeta {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {j r : Nat} (hj : j ∈ Jset) (hr : r ∈ (Finset.Icc 2 9 : Finset Nat)) :
    (∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0) =
      (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hxeq : ∀ τ ∈ Finset.univ.filter (fun τ : TypeIdx => rOf τ = r),
      xOf S τ j = ((stratumType S τ j).card : ℚ) := by
    intro τ hτ
    unfold xOf
    rw [if_pos hj]
  rw [Finset.sum_congr rfl hxeq]
  rw [← Nat.cast_sum]
  congr 1
  let s := Finset.univ.filter (fun τ : TypeIdx => rOf τ = r)
  have hdisj : Set.PairwiseDisjoint (↑s : Set TypeIdx) (fun τ => stratumType S τ j) := by
    intro τ _ τ' _ hne
    exact stratumType_disjoint S j hne
  rw [← Finset.card_biUnion hdisj]
  rw [← gStratum_eq_biUnion_stratumType S hq hp8 hr]
  rfl

/-! ## The cell-dependent type level window `loAlpha`, `hiAlpha` -/



/-- Exact-length strata lie between levels `r` and `q`. -/
lemma gStratum_level_bounds {S : NS} {j r x : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    r ≤ j ∧ j ≤ S.q := by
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
    have hmul : (j + 1) * S.mult ≤ r * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    omega
  · obtain ⟨j', hj'q, hj'⟩ :=
      Depth5Bands.exists_level_of_apery ((S.mem_apery).2 hap)
    have heq : j' = j := Section5.inLevel_unique hj' hlev
    omega


lemma rOf_le_tmin (τ : TypeIdx) {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (rOf τ : ℚ) ≤ (sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α := by
  -- Let `d = r - n1` be the number of non-level-1 entries.
  have hc0le : n1Of τ ≤ rOf τ := by
    unfold n1Of
    rw [rOf_eq]
    omega
  let d : Nat := rOf τ - n1Of τ
  have hd_cast : (d : ℚ) = (rOf τ : ℚ) - (n1Of τ : ℚ) := by
    rw [show d = rOf τ - n1Of τ from rfl, Nat.cast_sub hc0le]
  have hlev_ge : (rOf τ : ℚ) + (d : ℚ) ≤ (sumLev τ : ℚ) := by
    have hnat : rOf τ + d ≤ sumLev τ := by
      have h1 := rOf_sub_n1Of_le_sumLev_sub_rOf τ
      have h2 := sumLev_ge_rOf τ
      dsimp [d]
      omega
    exact_mod_cast hnat
  have hcoef : ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) = 1 - (d : ℚ) := by
    linarith [hd_cast]
  rw [hcoef]
  by_cases hd0 : d = 0
  · -- All entries are level 1: `sumLev >= r`.
    rw [hd0] at hlev_ge ⊢
    norm_num at hlev_ge ⊢
    have hlevQ : (rOf τ : ℚ) ≤ (sumLev τ : ℚ) := by
      simpa using hlev_ge
    linarith
  · -- Some nonzero level: use `sumLev >= r + d` and `α < 1`.
    have hdpos : (1 : ℚ) ≤ (d : ℚ) := by
      have : 1 ≤ d := by omega
      exact_mod_cast this
    have hneg : 1 - (d : ℚ) ≤ 0 := by linarith
    have hmul : (1 - (d : ℚ)) * α ≥ (1 - (d : ℚ)) := by
      have := mul_le_mul_of_nonpos_left hα1.le hneg
      -- `(1-d) * 1 >= (1-d) * α`, i.e. `1-d >= (1-d) α`.
      nlinarith
    nlinarith


lemma cnt_eq_symCount_of_idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 9)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) (u : Fin 7) :
    cnt τ u = symCount S u m := by
  have h := congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S m hr u] at h
  exact h.symm

/-- The level sum of the type equals the level weight of the multiset. -/
lemma sumLev_eq_levelWeight_of_idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 9)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) :
    sumLev τ = levelWeight S m := by
  unfold sumLev levelWeight
  apply Finset.sum_congr rfl
  intro u _
  rw [cnt_eq_symCount_of_idxOfSym S m hr htype u]

/-- The level-1 count of the type equals `symCount S 0 m`. -/
lemma n1Of_eq_symCount_zero_of_idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 9)
    {τ : TypeIdx} (htype : idxOfSym S m = τ.1) :
    n1Of τ = symCount S 0 m :=
  cnt_eq_symCount_of_idxOfSym S m hr htype 0

/-- **Disjoint level fibres.**  Distinct levels `j ≠ j'` give disjoint
strata `stratumType S τ j` and `stratumType S τ j'`. -/

lemma stratumType_disjoint_level (S : NS) (τ : TypeIdx) {j j' : Nat} (hne : j ≠ j') :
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

/-- All level fibres of a type, over `Jset`. -/
def Xall (S : NS) (τ : TypeIdx) : Finset Nat :=
  Jset.biUnion (fun j => stratumType S τ j)

/-- **Type capacity.**  The sum over levels of `xOf S τ j` is at most
the multiset capacity `capOf S τ`. -/
lemma xOf_cap {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) (τ : TypeIdx) :
    (∑ j ∈ Jset, xOf S τ j) ≤ (capOf S τ : ℚ) := by
  classical
  let X := Xall S τ
  have hX_card : X.card = ∑ j ∈ Jset, (stratumType S τ j).card := by
    unfold X Xall
    exact Finset.card_biUnion (by
      intro j _ j' _ hne
      exact stratumType_disjoint_level S τ hne)
  have hsum_x : (∑ j ∈ Jset, xOf S τ j) =
      ((∑ j ∈ Jset, (stratumType S τ j).card : Nat) : ℚ) := by
    have hcast : (∑ j ∈ Jset, xOf S τ j) =
        ∑ j ∈ Jset, ((stratumType S τ j).card : ℚ) := by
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
      (fun m => (∀ a ∈ m, a ∈ Bset9 S) ∧ idxOfSym S m = τ.1)
  let φ : Nat → Sym Nat (rOf τ) :=
    fun x => repSym S.Pleft (r := rOf τ) x
  have hmaps : Set.MapsTo φ ↑X ↑Dom := by
    intro x hx
    have hx' : x ∈ X := hx
    unfold X Xall at hx'
    rcases Finset.mem_biUnion.mp hx' with ⟨j, hj, hxj⟩
    have hxG := (Finset.mem_filter.mp hxj).1
    have htype := (Finset.mem_filter.mp hxj).2
    have hmB : ∀ a ∈ φ x, a ∈ Bset9 S := repSym_mem_Bset hq hxG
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
    apply cap_card_le S hq hp8 τ Dom
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.1
    · intro m hm
      exact (Finset.mem_filter.mp hm).2.2
  exact hle1.trans hle2


end
end Q9LP


namespace Q9LP
noncomputable section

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
    (hr : r ∈ (Finset.Icc 2 9 : Finset Nat)) (hM : r ≤ M) (hM9 : M ≤ 9) :
    (∑ j ∈ Jset, if j ≤ M then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0) =
      ∑ j ∈ Finset.Icc r M, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
  classical
  rw [← Finset.sum_filter]
  have hfilt : Jset.filter (fun j => j ≤ M) = Finset.Icc 2 M := by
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
    have hjJ : j ∈ Jset := by
      rw [Jset, Finset.mem_Icc]
      exact ⟨by omega, hj2.2.trans hM9⟩
    rw [gbeta_eq_zero_of_lt_level_sem (S := S) (by omega) hjr]
    norm_num

/-- The binomial degree capacity `B_r`. -/
def Bchoose (n r : Nat) : Nat := Nat.choose (n + r - 2) r

/-- The degree-one band at depth nine, using `p_8 = 0`. -/
def H1Of (p : Nat → Nat) (w : Nat) : Nat :=
  (∑ j ∈ (Finset.Icc 1 (min w 7) : Finset Nat), p j) - 1

/-- Band number evaluated on a type-indexed primal vector. -/
def hVal {τ : Type*} [Fintype τ] (x : τ → Nat → ℚ) (rOf : τ → Nat)
    (w r : Nat) : ℚ :=
  ∑ τ, ∑ j ∈ Jset,
    if rOf τ = r ∧ j ≤ min 9 (r + w - 1) then x τ j else 0

/-- The depth-nine profile indexed by its seven potentially nonzero levels. -/
def pOf (S : NS) : Fin 7 → Nat := fun u => S.p (u.1 + 1)

def profileSum (p : Fin 7 → Nat) : Nat := ∑ u, p u

def IsQ9Profile (p : Fin 7 → Nat) : Prop :=
  1 ≤ p 0 ∧ 3 ≤ profileSum p ∧ profileSum p ≤ 8

lemma profileSum_pOf {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) :
    profileSum (pOf S) = S.Pleft.card := by
  classical
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  rw [hq] at hcard
  have hI : (Finset.Icc 1 8 : Finset ℕ) = insert 8 (Finset.Icc 1 7) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h8 : (8 : ℕ) ∉ Finset.Icc 1 7 := by simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.sum_insert h8, hp8, zero_add] at hcard
  have hIcc : (∑ j ∈ (Finset.Icc 1 7 : Finset Nat), S.p j) = profileSum (pOf S) := by
    unfold profileSum pOf
    rw [Fin.sum_univ_seven]
    norm_num [Finset.sum_Icc_succ_top]
  rw [← hIcc]
  exact hcard.symm

lemma isQ9Profile_pOf {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn8 : S.Pleft.card ≤ 8) : IsQ9Profile (pOf S) := by
  refine ⟨?_, ?_, ?_⟩
  · exact GeneralProfileBands.p_one_pos (S := S)
  · rw [profileSum_pOf hq hp8]; exact hn3
  · rw [profileSum_pOf hq hp8]; exact hn8

end
end Q9LP


namespace Q9LP
noncomputable section

lemma hVal_xOf_eq_gBand {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
     {w r : Nat} (hw : w ∈ (Finset.Icc 1 9 : Finset Nat))
    (hr : r ∈ (Finset.Icc 2 9 : Finset Nat)) :
    hVal (xOf S) rOf w r = (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hVal
  -- Swap the sums to expose the level `j` first.
  rw [Finset.sum_comm]
  have hstep : ∀ j ∈ Jset,
      (∑ τ : TypeIdx,
        if rOf τ = r ∧ j ≤ min 9 (r + w - 1) then xOf S τ j else 0) =
      if j ≤ min 9 (r + w - 1) then
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    intro j hj
    by_cases hcond : j ≤ min 9 (r + w - 1)
    · rw [if_pos hcond]
      have hcongr : (∑ τ : TypeIdx,
          if rOf τ = r ∧ j ≤ min 9 (r + w - 1) then xOf S τ j else 0) =
          ∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hτ : rOf τ = r <;> simp [hcond, hτ]
      rw [hcongr]
      exact sum_xOf_eq_gbeta hq hp8 hj hr
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro τ _
      have hnot : ¬ (rOf τ = r ∧ j ≤ min 9 (r + w - 1)) := by
        intro hh; exact hcond hh.2
      rw [if_neg hnot]
  rw [Finset.sum_congr rfl hstep]
  -- Use the truncation lemma for the sum of `gbeta`.
  have hMge : r ≤ min 9 (r + w - 1) := by
    rw [le_min_iff]
    constructor
    · exact (Finset.mem_Icc.mp hr).2
    · have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
      omega
  have hM9 : min 9 (r + w - 1) ≤ 9 := min_le_left _ _
  have hsum := gbeta_zero_terms_Jset (S := S) hr hMge hM9
  rw [hsum]
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ r)
    (by omega : 1 ≤ w)]
  have hqmin : min S.q (r + w - 1) = min 9 (r + w - 1) := by rw [hq]
  rw [hqmin, Nat.cast_sum]

lemma xOf_rsum {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
     {r : Nat} (hr : r ∈ (Finset.Icc 2 9 : Finset Nat)) :
    (∑ τ : TypeIdx, ∑ j ∈ Jset,
        if rOf τ = r then xOf S τ j else 0) ≤
      (Bchoose S.Pleft.card r : ℚ) := by
  classical
  have hswap : (∑ τ : TypeIdx, ∑ j ∈ Jset,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ Jset, ∑ τ : TypeIdx,
        if rOf τ = r then xOf S τ j else 0 := by
    exact Finset.sum_comm
  rw [hswap]
  have hgb : (∑ j ∈ Jset, ∑ τ : TypeIdx,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ Jset, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_eq_gbeta hq hp8 hj hr
  rw [hgb]
  have hr9 : r ≤ 9 := (Finset.mem_Icc.mp hr).2
  have hzero := gbeta_zero_terms_Jset (S := S) (M := 9) hr hr9 le_rfl
  have hleft : (∑ j ∈ Jset, (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ Jset, if j ≤ 9 then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_Icc.mp hj).2]
  rw [hleft, hzero]
  have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  have hle := GeneralProfileBands.sum_gbeta_le_choose_gen S hq2 (r := r) hr1
  have hgT : GeneralProfileBands.gT S r =
      ∑ j ∈ Finset.Icc r S.q, Depth5Gen.gbeta S S.Pleft j r := rfl
  have hsumIcc : (∑ j ∈ Finset.Icc r 9,
      (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ Finset.Icc r S.q, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    have hset : Finset.Icc r S.q = Finset.Icc r 9 := by rw [hq]
    rw [hset]
  rw [hsumIcc, ← Nat.cast_sum]
  unfold Bchoose
  exact_mod_cast le_trans (by
    rw [← hgT]; exact hle) le_rfl

lemma H1Of_prof_eq_gBand_one (S : NS) (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {w : Nat} (hw : 1 ≤ w) :
    H1Of (fun j => S.p j) w = GeneralProfileBands.gBand S w 1 := by
  classical
  unfold H1Of
  have hg := GeneralProfileBands.gBand_one_eq S (by omega : 2 ≤ S.q) hw
  rw [hg, hq]
  congr 1
  -- Compare `Icc 1 (min w 7)` and `Icc 1 (min 8 w)`, using `p 8 = 0`.
  by_cases hw7 : w ≤ 7
  · have h1 : min w 7 = w := min_eq_left hw7
    have h2 : min 8 w = w := min_eq_right (by omega)
    rw [h1, h2]
  · have hw8 : 8 ≤ w := by omega
    have h1 : min w 7 = 7 := min_eq_right (by omega)
    have h2 : min 8 w = 8 := min_eq_left hw8
    rw [h1, h2]
    have hI : Finset.Icc 1 8 = insert 8 (Finset.Icc 1 7) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (8 : Nat) ∉ Finset.Icc 1 7 := by
      rw [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hnot, hp8, zero_add]


/-- Lower level window evaluated at the actual ratio `α`. -/
def loAlpha (α : ℚ) (τ : TypeIdx) : Nat :=
  max (rOf τ)
    (Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat

/-- Upper level window evaluated at the actual ratio `α`. -/
def hiAlpha (α : ℚ) (τ : TypeIdx) : Nat :=
  min 9 (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
    ((rOf τ : ℚ) - 1) * α) - 1).toNat

lemma xOf_stratumType_bounds_alpha {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {α : ℚ} (hα : α = alphaQ S) {τ : TypeIdx} {j : Nat} (hj : j ∈ Jset)
    {x : Nat} (hx : x ∈ stratumType S τ j) :
    loAlpha α τ ≤ j ∧ j ≤ hiAlpha α τ := by
  classical
  -- Unpack the type fibre membership.
  unfold stratumType at hx
  have hxpair := Finset.mem_filter.mp hx
  have hxG : x ∈ Depth5Gen.gStratum S S.Pleft j (rOf τ) := hxpair.1
  have htype : idxOfSym S (repSym S.Pleft (r := rOf τ) x) = τ.1 := hxpair.2
  have hxG' := (Depth5Gen.mem_gStratum.mp hxG)
  have hxsum : x ∈ Section5.sumExact S.Pleft (rOf τ) := hxG'.2.1
  have hxapLevel : x ∈ Depth5Bands.aperyLevel S j := hxG'.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxapLevel
  have hlev : S.inLevel j x := (S.mem_Xlevel.mp hxX).2
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj9 : j ≤ 9 := (Finset.mem_Icc.mp hj).2
  have hj1 : 1 ≤ j := by omega
  let m : Sym Nat (rOf τ) := repSym S.Pleft (r := rOf τ) x
  have hmB : ∀ a ∈ m, a ∈ Bset9 S := repSym_mem_Bset hq hxG
  have hsym : Depth5Bands.symSum m = x := repSym_symSum S.Pleft hxsum
  have hr9 : rOf τ ≤ 9 := rOf_le_nine τ
  have hr2 : 2 ≤ rOf τ := rOf_ge_two τ
  have hrpos : 0 < rOf τ := by omega
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hα0 : 0 ≤ α := by rw [hα]; exact alphaQ_nonneg S
  have hα1 : α < 1 := by rw [hα]; exact alphaQ_lt_one S
  have hαm : α * (S.mult : ℚ) = (S.rho : ℚ) := by
    rw [hα]
    unfold alphaQ
    field_simp [ne_of_gt hmQ]
  have hsumLev : (sumLev τ : ℚ) = (levelWeight S m : ℚ) := by
    exact_mod_cast sumLev_eq_levelWeight_of_idxOfSym S m hr9 htype
  have hn1 : (n1Of τ : ℚ) = (symCount S 0 m : ℚ) := by
    exact_mod_cast n1Of_eq_symCount_zero_of_idxOfSym S m hr9 htype
  have hfloor : Int.floor (((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ)) = (j : ℤ) :=
    floor_level_eq S hj1 hlev
  -- **Lower bound** on the level.
  have hlow := symSum_lower_bound S hq hp8 m hmB
  rw [hsym] at hlow
  have hc0le : symCount S 0 m ≤ rOf τ := by
    simpa using symCount_le_card S 0 m
  have hrc : ((rOf τ - symCount S 0 m : Nat) : ℚ) =
      (rOf τ : ℚ) - (symCount S 0 m : ℚ) := Nat.cast_sub hc0le
  rw [hrc] at hlow
  have hlower_m : (((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) *
      (S.mult : ℚ)) ≤ (x : ℚ) + (S.rho : ℚ) := by
    rw [hsumLev, hn1]
    -- Expand the product using `α m = ρ`.
    have hprod : ((levelWeight S m : ℚ) + ((symCount S 0 m : ℚ) -
          (rOf τ : ℚ) + 1) * α) * (S.mult : ℚ) =
        (levelWeight S m : ℚ) * (S.mult : ℚ) +
          ((symCount S 0 m : ℚ) - (rOf τ : ℚ) + 1) * (S.rho : ℚ) := by
      rw [add_mul]
      congr 1
      rw [mul_assoc, hαm]
    rw [hprod]
    linarith
  have hBdiv : ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) ≤
      ((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ) := by
    rw [le_div_iff₀ hmQ]
    exact hlower_m
  have hfloor_le : Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α) ≤ (j : ℤ) := by
    rw [← hfloor]
    exact Int.floor_le_floor hBdiv
  have hr_le_j : rOf τ ≤ j := by
    -- `r <= sumLev + (n1-r+1) α` and floor monotonicity.
    have hrt := rOf_le_tmin τ hα0 hα1
    have hcast : ((rOf τ : ℤ) ≤
        Int.floor ((sumLev τ : ℚ) + ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)) := by
      rw [Int.le_floor]
      exact hrt
    have : (rOf τ : ℤ) ≤ (j : ℤ) := le_trans hcast hfloor_le
    exact_mod_cast this
  have hfloor_toNat : (Int.floor ((sumLev τ : ℚ) +
      ((n1Of τ : ℚ) - (rOf τ : ℚ) + 1) * α)).toNat ≤ j := by
    rw [Int.toNat_le]
    exact hfloor_le
  -- **Upper bound** on the level.
  have hup := symSum_upper_bound S hq hp8 m hmB hrpos
  rw [hsym] at hup
  have hup_m : (x : ℚ) + (S.rho : ℚ) <
      ((sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) := by
    rw [hsumLev]
    have hprod : ((levelWeight S m : ℚ) + (rOf τ : ℚ) -
          ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) =
        ((levelWeight S m + rOf τ : Nat) : ℚ) * (S.mult : ℚ) -
          ((rOf τ - 1 : Nat) : ℚ) * (S.rho : ℚ) := by
      have hle1 : 1 ≤ rOf τ := by omega
      have hcast1 : ((rOf τ - 1 : Nat) : ℚ) = (rOf τ : ℚ) - 1 := by
        rw [Nat.cast_sub hle1]; norm_num
      rw [hcast1]
      have hcast2 : ((levelWeight S m + rOf τ : Nat) : ℚ) =
          (levelWeight S m : ℚ) + (rOf τ : ℚ) := by push_cast; ring
      rw [hcast2]
      have hmul : ((levelWeight S m : ℚ) + (rOf τ : ℚ) -
            ((rOf τ : ℚ) - 1) * α) * (S.mult : ℚ) =
          (levelWeight S m : ℚ) * (S.mult : ℚ) + (rOf τ : ℚ) * (S.mult : ℚ) -
            ((rOf τ : ℚ) - 1) * (α * (S.mult : ℚ)) := by ring
      rw [hmul, hαm]
      ring
    rw [hprod]
    exact hup
  have hupdiv : ((x : ℚ) + (S.rho : ℚ)) / (S.mult : ℚ) <
      (sumLev τ : ℚ) + (rOf τ : ℚ) - ((rOf τ : ℚ) - 1) * α := by
    rw [div_lt_iff₀ hmQ]
    exact hup_m
  have hltceil : (j : ℤ) < Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) := by
    rw [← hfloor]
    exact Int.lt_ceil.mpr (lt_of_le_of_lt (Int.floor_le _) hupdiv)
  have hceil_ge1 : (j : ℤ) ≤ Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1 := by omega
  have hceil_nonneg : (0 : ℤ) ≤ Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1 := by omega
  have hto : j ≤ (Int.ceil ((sumLev τ : ℚ) + (rOf τ : ℚ) -
      ((rOf τ : ℚ) - 1) * α) - 1).toNat := by
    rw [Int.le_toNat hceil_nonneg]
    exact_mod_cast hceil_ge1
  constructor
  · -- Assemble the lower bound `loAlpha α τ <= j`.
    unfold loAlpha
    exact max_le hr_le_j hfloor_toNat
  · -- Assemble the upper bound `j <= hiAlpha α τ`.
    unfold hiAlpha
    exact le_min hj9 hto


/-- Outside the cell-dependent level window the primal variable vanishes. -/
lemma xOf_eq_zero_of_outside_alpha {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {α : ℚ} (hα : α = alphaQ S) {τ : TypeIdx} {j : Nat} (hj : j ∈ Jset)
    (hout : j < loAlpha α τ ∨ hiAlpha α τ < j) :
    xOf S τ j = 0 := by
  classical
  unfold xOf
  rw [if_pos hj]
  rw [Nat.cast_eq_zero]
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hb := xOf_stratumType_bounds_alpha hq hp8 hα hj hx
  omega

end
end Q9LP


namespace Q9LP
noncomputable section

/-- A type is supported when every level occurring in it has a primitive in `B`. -/
def ActiveType (S : NS) (τ : TypeIdx) : Prop :=
  ∀ u, 0 < cnt τ u → 0 < bOf S u

/-- A nonempty type fibre can only occur at an active profile level. -/
lemma activeType_of_pos {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {τ : TypeIdx} {j : Nat} (hpos : 0 < (stratumType S τ j).card) : ActiveType S τ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  unfold stratumType at hx
  rcases Finset.mem_filter.mp hx with ⟨hxG, htype⟩
  have hmB : ∀ a ∈ repSym S.Pleft (r := rOf τ) x, a ∈ Bset9 S :=
    repSym_mem_Bset hq hxG
  intro u hu
  have hcount : symCount S u (repSym S.Pleft (r := rOf τ) x) = cnt τ u := by
    have h := congrArg Fin.val (congrFun htype u)
    rw [idxOfSym_apply S _ (rOf_le_nine τ) u] at h
    exact h
  have hcountpos : 0 < symCount S u (repSym S.Pleft (r := rOf τ) x) := by omega
  have hsum := symCount_eq_sum_ble (S := S)
    (m := repSym S.Pleft (r := rOf τ) x) hmB u
  have hne : (∑ a ∈ Ble S u, Multiset.count a
      (repSym S.Pleft (r := rOf τ) x : Multiset Nat)) ≠ 0 := by
    rw [← hsum]; omega
  obtain ⟨a, ha, hane⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcard : 0 < (Ble S u).card := Finset.card_pos.mpr ⟨a, ha⟩
  have hb := Ble_card (S := S) hq u
  omega

/-- Semigroup-side feasibility relative to the actual ratio `α`. -/
structure PrimalAlpha (S : NS) (α : ℚ) (x : TypeIdx → Nat → ℚ) : Prop where
  rOf_mem : ∀ τ, rOf τ ∈ (Finset.Icc 2 9 : Finset Nat)
  nonneg : ∀ τ j, 0 ≤ x τ j
  support : ∀ τ j, j ∈ Jset → (j < loAlpha α τ ∨ hiAlpha α τ < j) → x τ j = 0
  cap : ∀ τ, (∑ j ∈ Jset, x τ j) ≤ (capOf S τ : ℚ)
  rsum : ∀ r, r ∈ (Finset.Icc 2 9 : Finset Nat) →
    (∑ τ, ∑ j ∈ Jset, if rOf τ = r then x τ j else 0) ≤
      (Bchoose S.Pleft.card r : ℚ)
  band : ∀ w, w ∈ (Finset.Icc 1 9 : Finset Nat) →
    ∀ r, r ∈ (Finset.Icc 2 9 : Finset Nat) →
    (r : ℚ) * hVal x rOf w r ≤
      if r = 2 then ((H1Of (fun j => S.p j) w + 1 : Nat) : ℚ) *
        (H1Of (fun j => S.p j) w : ℚ)
      else ((H1Of (fun j => S.p j) w + r - 1 : Nat) : ℚ) * hVal x rOf w (r - 1)

/-- The canonical semigroup vector satisfies all depth-nine primal rows. -/
theorem xOf_primalAlpha {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {α : ℚ} (hα : α = alphaQ S) : PrimalAlpha S α (xOf S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ; exact rOf_mem τ
  · intro τ j
    unfold xOf
    by_cases h : j ∈ Jset <;> simp [h]
  · intro τ j hj hsupp
    exact xOf_eq_zero_of_outside_alpha hq hp8 hα hj hsupp
  · intro τ
    exact xOf_cap hq hp8 τ
  · intro r hr
    exact xOf_rsum hq hp8 hr
  · intro w hw r hr
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hr2le : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr9 : r ≤ 9 := (Finset.mem_Icc.mp hr).2
    have hr1 : 1 ≤ r := by omega
    have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
    have hval := hVal_xOf_eq_gBand hq hp8 hw hr
    have hmaca := GeneralProfileBands.gBandMacaulay S hq2 hr1 hw1
    have hH1 := H1Of_prof_eq_gBand_one S hq hp8 hw1
    by_cases hr_eq : r = 2
    · subst r
      rw [if_pos rfl, hval, hH1]
      have hmQ : (2 : ℚ) * (GeneralProfileBands.gBand S w 2 : ℚ) ≤
          ((GeneralProfileBands.gBand S w 1 + 2 - 1 : Nat) : ℚ) *
            (GeneralProfileBands.gBand S w 1 : ℚ) := by
        exact_mod_cast hmaca
      have hnum : ((GeneralProfileBands.gBand S w 1 + 2 - 1 : Nat) : ℚ) =
          ((GeneralProfileBands.gBand S w 1 + 1 : Nat) : ℚ) := by congr 1
      rwa [hnum] at hmQ
    · have hrprev : r - 1 ∈ (Finset.Icc 2 9 : Finset Nat) := by
        rw [Finset.mem_Icc]; omega
      have hvalprev := hVal_xOf_eq_gBand hq hp8 hw hrprev
      rw [if_neg hr_eq, hval, hvalprev, hH1]
      exact_mod_cast hmaca

end
end Q9LP



namespace Q9LP
noncomputable section

/-- Constant part of the objective, normalized by `-Phi_9(n)`. -/
def linConst (n : Nat) (Phi : ℤ) (p : Nat → Nat) (lam : ℚ) : ℚ :=
  (n : ℚ) * ((n : ℚ) - 1) * 8 - (Phi : ℚ) + lam * n -
    n * (∑ j ∈ (Finset.Icc 1 7 : Finset Nat), (((j : ℚ) - 1) * (p j : ℚ)))

/-- Variable part of the depth-nine linear objective. -/
def primalObj {τ : Type*} [Fintype τ] (n : Nat) (lam : ℚ)
    (x : τ → Nat → ℚ) : ℚ :=
  ∑ τ, ∑ j ∈ Jset,
    (((n : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) + lam) * x τ j

/-- The literal constant `K_9(n)` from Paper 8. -/
def K9 (n : Nat) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * 8 + (Nat.choose (n + 7) 8 : ℤ) - (n : ℤ) ^ 2

/-- The paper's linear objective, including its rounding correction. -/
def Lin {τ : Type*} [Fintype τ] (n : Nat) (p : Nat → Nat) (lam eps : ℚ)
    (x : τ → Nat → ℚ) : ℚ :=
  (K9 n : ℚ) - n * (∑ j ∈ (Finset.Icc 1 7 : Finset Nat),
      (((j : ℚ) - 1) * (p j : ℚ))) + lam * n + eps + primalObj n lam x

end
end Q9LP


namespace Q9LP
noncomputable section

lemma sum_xOf_level_eq_bLevel {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
     {j : Nat} (hj : j ∈ Jset) :
    (∑ τ : TypeIdx, xOf S τ j) = (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  have hrOf : ∀ τ : TypeIdx, rOf τ ∈ (Finset.Icc 2 9 : Finset Nat) := rOf_mem
  have h1 : (∑ τ : TypeIdx, xOf S τ j) =
      ∑ τ : TypeIdx, ∑ r ∈ (Finset.Icc 2 9 : Finset Nat),
        if rOf τ = r then xOf S τ j else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_eq_single (rOf τ)]
    · simp
    · intro r _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact False.elim (hnot (hrOf τ))
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ (Finset.Icc 2 9 : Finset Nat),
        ∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0) =
      ∑ r ∈ (Finset.Icc 2 9 : Finset Nat),
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact sum_xOf_eq_gbeta hq hp8 hj hr
  rw [h2]
  unfold GeneralProfileBands.bLevel
  rw [Nat.cast_sum]
  have hsub : Finset.Icc 2 j ⊆ Finset.Icc 2 9 := by
    intro r hr; rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (Finset.mem_Icc.mp hj).2⟩
  symm
  exact Finset.sum_subset hsub (by
    intro r hr9 hrnot
    rw [Finset.mem_Icc] at hr9
    have hnotj : ¬ r ≤ j := by
      intro hle
      apply hrnot
      exact Finset.mem_Icc.mpr ⟨hr9.1, hle⟩
    have hjr : j < r := by omega
    have hrI : r ∈ (Finset.Icc 2 9 : Finset Nat) := Finset.mem_Icc.mpr hr9
    rw [gbeta_eq_zero_of_lt_level_sem (S := S) (by omega) hjr]
    norm_num)


lemma sum_xOf_eq_Dtotal {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
     :
    (∑ τ : TypeIdx, ∑ j ∈ Jset, xOf S τ j) =
      (GeneralProfileBands.Dtotal S : ℚ) := by
  classical
  rw [Finset.sum_comm]
  have h1 : (∑ j ∈ Jset, ∑ τ : TypeIdx, xOf S τ j) =
      ∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_level_eq_bLevel hq hp8 hj
  rw [h1]
  unfold GeneralProfileBands.Dtotal
  rw [Nat.cast_sum]
  have hset : Finset.Icc 2 S.q = Jset := by
    unfold Jset; rw [hq]
  rw [hset]


lemma primalObj_xOf_eq {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) {lam : ℚ} :
    primalObj S.Pleft.card lam (xOf S) =
      (∑ j ∈ Jset,
        ((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) *
          (GeneralProfileBands.bLevel S j : ℚ)) +
      lam * (GeneralProfileBands.Dtotal S : ℚ) := by
  classical
  unfold primalObj
  rw [Finset.sum_comm]
  have hpoint : ∀ j ∈ Jset,
      (∑ τ : TypeIdx,
        (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) + lam) * xOf S τ j) =
      (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) + lam) *
        (GeneralProfileBands.bLevel S j : ℚ) := by
    intro j hj
    rw [← Finset.mul_sum, sum_xOf_level_eq_bLevel hq hp8 hj]
  rw [Finset.sum_congr rfl hpoint]
  have hsplit : (∑ j ∈ Jset,
      (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) + lam) *
        (GeneralProfileBands.bLevel S j : ℚ)) =
      (∑ j ∈ Jset,
        ((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) *
          (GeneralProfileBands.bLevel S j : ℚ)) +
      lam * (∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  have hD : (∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ)) =
      (GeneralProfileBands.Dtotal S : ℚ) := by
    unfold GeneralProfileBands.Dtotal
    rw [Nat.cast_sum]
    have hset : Finset.Icc 2 S.q = Jset := by unfold Jset; rw [hq]
    rw [hset]
  rw [hD]


lemma Lp_eq_Icc7 {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) :
    GeneralProfileBands.Lp S =
      ∑ j ∈ (Finset.Icc 1 7 : Finset Nat), (j - 1) * S.p j := by
  unfold GeneralProfileBands.Lp
  rw [hq]
  have hI : (Finset.Icc 1 8 : Finset Nat) = Finset.Icc 1 7 ∪ {8} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint (Finset.Icc 1 7 : Finset Nat) ({8} : Finset Nat) := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
    omega
  rw [hI, Finset.sum_union hdisj, Finset.sum_singleton]
  simp [hp8]

/-- The profile sum in `linConst` equals `Lp S`. -/
lemma linConst_p_sum {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) :
    (∑ j ∈ (Finset.Icc 1 7 : Finset Nat),
      (((j : ℚ) - 1) * (S.p j : ℚ))) =
      (GeneralProfileBands.Lp S : ℚ) := by
  classical
  have hcast := congrArg (fun n : Nat => (n : ℚ)) (Lp_eq_Icc7 hq hp8)
  rw [hcast, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_mul]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hcastj : ((j - 1 : Nat) : ℚ) = (j : ℚ) - 1 := by
    rw [Nat.cast_sub hj1]; norm_num
  rw [hcastj]


lemma sum_alpha_eq_n_add_Dtotal {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) :
    (∑ i ∈ Finset.range (S.q + 1), S.alpha i) =
      S.Pleft.card + GeneralProfileBands.Dtotal S := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  -- Split `range (q+1)` into `{0,1,q}` and `Icc 2 (q-1)`.
  have hrange : Finset.range (S.q + 1) =
      {0, 1, S.q} ∪ Finset.Icc 2 (S.q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, S.q} : Finset Nat) (Finset.Icc 2 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc] at hj
    rcases hi with rfl | rfl | rfl <;> omega
  rw [hrange, Finset.sum_union hdisj]
  have hnot0 : (0 : Nat) ∉ ({1, S.q} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hnot1 : (1 : Nat) ∉ ({S.q} : Finset Nat) := by
    simp only [Finset.mem_singleton]; omega
  have h3 : (∑ i ∈ ({0, 1, S.q} : Finset Nat), S.alpha i) =
      S.alpha 0 + S.alpha 1 + S.alpha S.q := by
    rw [show ({0, 1, S.q} : Finset Nat) = insert 0 (insert 1 {S.q}) by ext; simp]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert hnot1, Finset.sum_singleton]
    omega
  have halpha0 := N2Assembly.alpha_zero_NS S (by omega : 1 ≤ S.q)
  have halpha1 : S.alpha 1 = S.p 1 - 1 := by
    have := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq2
    omega
  have halphaq : S.alpha S.q = GeneralProfileBands.bLevel S S.q :=
    GeneralProfileBands.alpha_q_eq_bLevel (S := S) hq2
  have hmid : (∑ i ∈ Finset.Icc 2 (S.q - 1), S.alpha i) =
      ∑ i ∈ Finset.Icc 2 (S.q - 1), (S.p i + GeneralProfileBands.bLevel S i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact GeneralProfileBands.alpha_eq_p_add_bLevel (S := S) hq2 hi.1 (by omega)
  rw [h3, halpha0, halpha1, halphaq, hmid]
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S hq2
  have hI1 : Finset.Icc 1 (S.q - 1) =
      insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : Nat) ∉ Finset.Icc 2 (S.q - 1) := by
    rw [Finset.mem_Icc]; omega
  have hcard2 : S.Pleft.card = S.p 1 +
      ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i := by
    rw [hcard, hI1, Finset.sum_insert h1not]
  have hsumB : (∑ i ∈ Finset.Icc 2 (S.q - 1), GeneralProfileBands.bLevel S i) +
      GeneralProfileBands.bLevel S S.q =
      GeneralProfileBands.Dtotal S := by
    unfold GeneralProfileBands.Dtotal
    rw [hq]
    have hI : Finset.Icc 2 9 = insert 9 (Finset.Icc 2 (9 - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h9not : (9 : Nat) ∉ Finset.Icc 2 (9 - 1) := by
      rw [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert h9not, add_comm]
  rw [Finset.sum_add_distrib]
  have hp1pos : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  omega


lemma Pleft_card_add_Dtotal_le_mult {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) :
    S.Pleft.card + GeneralProfileBands.Dtotal S ≤ S.mult := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  have hdq : S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
    N2Assembly.dq_eq_sum_alpha S hq2
  have hsum := sum_alpha_eq_n_add_Dtotal hq hp8
  have hpqdq := S.p_q_add_dq
  rw [hdq, hsum] at hpqdq
  omega


end
end Q9LP


namespace Q9LP
noncomputable section

/-- The objective identity leaves exactly the rounding error `rho-lambda(n+D)`. -/
lemma linConst_add_primalObj_eq_gap {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {lam : ℚ} :
    linConst S.Pleft.card (FinalConditional.Phi 9 S.Pleft.card) (fun j => S.p j) lam +
      primalObj S.Pleft.card lam (xOf S) =
      (S.W0 : ℚ) - (FinalConditional.Phi 9 S.Pleft.card : ℚ) -
        ((S.rho : ℚ) - lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ))) := by
  have hprim := primalObj_xOf_eq hq hp8 (lam := lam)
  have hWZ := GeneralProfileBands.expansion_beta S (by omega : 4 ≤ S.q)
  rw [hq] at hWZ
  have hWQ : (S.W0 : ℚ) - (S.rho : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 8 -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) +
        ∑ j ∈ Jset,
          (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) *
            (GeneralProfileBands.bLevel S j : ℚ)) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) hWZ
    push_cast at h
    simpa [Jset] using h
  unfold linConst
  dsimp only
  rw [hprim]
  have hLp := linConst_p_sum hq hp8
  rw [hLp]
  have hW0 : (S.W0 : ℚ) = (S.rho : ℚ) +
      ((S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 8 -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) +
        ∑ j ∈ Jset,
          (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) *
            (GeneralProfileBands.bLevel S j : ℚ))) := by
    linarith [hWQ]
  rw [hW0]
  ring

/-- Rounding on a closed cell `lambda = alpha`, `epsilon = 0`. -/
lemma rounding_le_rho_point {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {lam eps : ℚ} (hlam : lam = alphaQ S) (heps : eps = 0) :
    eps + lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ) := by
  let N : Nat := S.Pleft.card + GeneralProfileBands.Dtotal S
  have hNle : N ≤ S.mult := Pleft_card_add_Dtotal_le_mult hq hp8
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hNleQ : (N : ℚ) ≤ (S.mult : ℚ) := by exact_mod_cast hNle
  have hNQ : ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) = (N : ℚ) := by
    dsimp [N]; push_cast; rfl
  rw [heps, hlam, hNQ]
  unfold alphaQ
  have hrho_nonneg : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
  have hrew : (S.rho : ℚ) / (S.mult : ℚ) * (N : ℚ) =
      (S.rho : ℚ) * (N : ℚ) / (S.mult : ℚ) := by field_simp
  rw [hrew, zero_add, div_le_iff₀ hmQ]
  have hmul := mul_le_mul_of_nonneg_left hNleQ hrho_nonneg
  rw [mul_comm (S.rho : ℚ) (S.mult : ℚ)]
  linarith [hmul]

/-- Rounding on an open cell with `lambda = ln/ld < alpha` and `epsilon = 1/ld`. -/
lemma rounding_le_rho_open {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {ln ld : Nat} {lam eps : ℚ} (hld : 0 < ld)
    (hlam : lam = (ln : ℚ) / (ld : ℚ)) (heps : eps = 1 / (ld : ℚ))
    (hlt : lam < alphaQ S) :
    eps + lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ) := by
  let N : Nat := S.Pleft.card + GeneralProfileBands.Dtotal S
  have hNle : N ≤ S.mult := Pleft_card_add_Dtotal_le_mult hq hp8
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hNleQ : (N : ℚ) ≤ (S.mult : ℚ) := by exact_mod_cast hNle
  have hldQ : (0 : ℚ) < (ld : ℚ) := by exact_mod_cast hld
  have hmulR : (alphaQ S) * (S.mult : ℚ) = (S.rho : ℚ) := by
    unfold alphaQ
    field_simp [ne_of_gt hmQ]
  have hlt_m : lam * (S.mult : ℚ) < (S.rho : ℚ) := by
    have h := mul_lt_mul_of_pos_right hlt hmQ
    rwa [hmulR] at h
  have hnatltQ : ((ln * S.mult : Nat) : ℚ) < ((ld * S.rho : Nat) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    have h := mul_lt_mul_of_pos_left hlt_m hldQ
    rw [hlam] at h
    field_simp [ne_of_gt hldQ] at h
    nlinarith
  have hnatlt : ln * S.mult < ld * S.rho := by exact_mod_cast hnatltQ
  have hnatle : ln * N < ld * S.rho :=
    lt_of_le_of_lt (Nat.mul_le_mul_left ln hNle) hnatlt
  have hplus : ln * N + 1 ≤ ld * S.rho := by omega
  have hqle : ((ln * N + 1 : Nat) : ℚ) ≤ ((ld * S.rho : Nat) : ℚ) := by
    exact_mod_cast hplus
  have hNQ : ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) = (N : ℚ) := by
    dsimp [N]; push_cast; rfl
  rw [heps, hNQ]
  have hlam_expr : lam * (N : ℚ) = (ln : ℚ) * (N : ℚ) / (ld : ℚ) := by
    rw [hlam]; field_simp [ne_of_gt hldQ]
  have hcombine : (1 : ℚ) / (ld : ℚ) + lam * (N : ℚ) =
      ((ln * N + 1 : Nat) : ℚ) / (ld : ℚ) := by
    rw [hlam_expr]
    have h1 : ((ln * N + 1 : Nat) : ℚ) = (ln : ℚ) * (N : ℚ) + 1 := by
      push_cast; ring
    rw [h1, add_div]
    ring
  rw [hcombine, div_le_iff₀ hldQ]
  have hqle' := hqle
  rw [Nat.cast_mul] at hqle'
  rw [mul_comm (S.rho : ℚ) (ld : ℚ)]
  exact hqle'

/-- The linear objective is bounded by `W_0-Phi_9` under the cell rounding bound. -/
theorem lp_objective_bound {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {lam eps : ℚ}
    (hround : eps + lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ)) :
    linConst S.Pleft.card (FinalConditional.Phi 9 S.Pleft.card) (fun j => S.p j) lam +
      primalObj S.Pleft.card lam (xOf S) + eps ≤
      ((S.W0 - FinalConditional.Phi 9 S.Pleft.card : ℤ) : ℚ) := by
  have hgap := linConst_add_primalObj_eq_gap hq hp8 (lam := lam)
  have hcastPhi : ((S.W0 - FinalConditional.Phi 9 S.Pleft.card : ℤ) : ℚ) =
      (S.W0 : ℚ) - (FinalConditional.Phi 9 S.Pleft.card : ℚ) := by push_cast; ring
  rw [hcastPhi, hgap]
  linarith

/-- The literal `K_9` objective agrees with the `-Phi_9` normalization. -/
lemma Lin_eq_normalized (n : Nat) (p : Nat → Nat) (lam eps : ℚ) (x : TypeIdx → Nat → ℚ) :
    Lin n p lam eps x =
      linConst n (FinalConditional.Phi 9 n) p lam + primalObj n lam x + eps := by
  have hphi := GeneralProfileBands.Phi_closed_form 9 n (by norm_num)
  unfold Lin linConst K9
  norm_num only [Nat.reduceAdd, Nat.reduceSub]
  rw [hphi]
  push_cast
  ring

/-- Final objective estimate in the paper's exact normalization. -/
theorem Lin_le_W0_sub_Phi {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {lam eps : ℚ}
    (hround : eps + lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ)) :
    Lin S.Pleft.card (fun j => S.p j) lam eps (xOf S) ≤
      ((S.W0 - FinalConditional.Phi 9 S.Pleft.card : ℤ) : ℚ) := by
  rw [Lin_eq_normalized]
  exact lp_objective_bound hq hp8 hround

end
end Q9LP

namespace Q9LP
noncomputable section

/-- Unsupported types have zero semigroup count at every level. -/
lemma xOf_eq_zero_of_not_active {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {τ : TypeIdx} (hτ : ¬ ActiveType S τ) (j : Nat) : xOf S τ j = 0 := by
  classical
  have hz : (stratumType S τ j).card = 0 := by
    by_contra hne
    exact hτ (activeType_of_pos hq hp8 (Nat.pos_of_ne_zero hne))
  unfold xOf
  by_cases hj : j ∈ Jset <;> simp [hj, hz]

/-- A nonzero variable is both supported and inside its actual-alpha level window. -/
lemma active_and_window_of_xOf_pos {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {α : ℚ} (hα : α = alphaQ S) {τ : TypeIdx} {j : Nat}
    (hpos : 0 < xOf S τ j) :
    ActiveType S τ ∧ j ∈ Jset ∧ loAlpha α τ ≤ j ∧ j ≤ hiAlpha α τ := by
  have hj : j ∈ Jset := by
    by_contra hnot
    unfold xOf at hpos
    simp [hnot] at hpos
  have hcard : 0 < (stratumType S τ j).card := by
    unfold xOf at hpos
    rw [if_pos hj] at hpos
    exact_mod_cast hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  have hb := xOf_stratumType_bounds_alpha hq hp8 hα hj hx
  exact ⟨activeType_of_pos hq hp8 hcard, hj, hb.1, hb.2⟩

/-- Any finite-LP lower bound transports to the semigroup objective gap. -/
theorem corrected_gap_lower_of_lp {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {lam eps margin : ℚ} {B : ℤ}
    (hround : eps + lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ))
    (hcert : ((B - FinalConditional.Phi 9 S.Pleft.card : ℤ) : ℚ) + margin ≤
      Lin S.Pleft.card (fun j => S.p j) lam eps (xOf S)) :
    (B : ℚ) + margin ≤ (S.W0 : ℚ) := by
  have hobj := Lin_le_W0_sub_Phi hq hp8 hround
  push_cast at hcert hobj ⊢
  linarith

/-- A strict `>-1` finite-LP certificate implies the integer corrected bound. -/
theorem corrected_bound_of_lp_gt_neg_one {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {lam eps : ℚ} {B : ℤ}
    (hround : eps + lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ))
    (hcert : ((B - FinalConditional.Phi 9 S.Pleft.card : ℤ) : ℚ) - 1 <
      Lin S.Pleft.card (fun j => S.p j) lam eps (xOf S)) : B ≤ S.W0 := by
  have hobj := Lin_le_W0_sub_Phi hq hp8 hround
  have hgt : (-1 : ℚ) < ((S.W0 - B : ℤ) : ℚ) := by
    push_cast at hcert hobj ⊢
    linarith
  have hn := RationalLP.int_nonneg_of_gt_neg_one hgt
  omega

end
end Q9LP



namespace Q9Cells
open Q8LP
open Paper8Q9

theorem cells44_sound_all : cells44.all cellSound = true := by
  decide
theorem cellSound_of_mem_cells44 {c : Q8LP.Cell} (hc : c ∈ cells44) :
    cellSound c = true :=
  (List.all_eq_true.mp cells44_sound_all) c hc

/-- The positive-denominator facts extracted for any cell in `cells44`. -/
theorem cells44_pos {c : Q8LP.Cell} (hc : c ∈ cells44) :
    0 < c.ld ∧ 0 < c.ud ∧ 0 < c.md ∧ 0 < c.ed := by
  have hs := cellSound_of_mem_cells44 hc
  unfold cellSound at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

theorem cells44_open_spec {c : Q8LP.Cell} (hc : c ∈ cells44)
    (hopen : c.isOpen = true) :
    c.lam < c.upper ∧ c.lam < c.mu ∧ c.mu < c.upper ∧
      c.en = 1 ∧ c.ed = c.ld ∧ c.extra = 1 / (c.ld : ℚ) := by
  have hs := cellSound_of_mem_cells44 hc
  unfold cellSound at hs
  have hpos := cells44_pos hc
  have hbranch : (decide (c.ln * c.ud < c.un * c.ld) &&
      decide (c.ln * c.md < c.mn * c.ld) &&
      decide (c.mn * c.ud < c.un * c.md) &&
      (c.en == 1) && (c.ed == c.ld)) = true := by
    simp only [hopen, Bool.and_eq_true, List.all_eq_true] at hs
    tauto
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbranch
  have hcross1 : c.ln * c.ud < c.un * c.ld := by tauto
  have hcross2 : c.ln * c.md < c.mn * c.ld := by tauto
  have hcross3 : c.mn * c.ud < c.un * c.md := by tauto
  have hen1 : c.en = 1 := by tauto
  have hed : c.ed = c.ld := by tauto
  -- Convert each cross-product inequality to a rational inequality.
  have hldpos : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast hpos.1
  have hudpos : (0 : ℚ) < (c.ud : ℚ) := by exact_mod_cast hpos.2.1
  have hmdpos : (0 : ℚ) < (c.md : ℚ) := by exact_mod_cast hpos.2.2.1
  have hlam_upper : c.lam < c.upper := by
    unfold Cell.lam Cell.upper
    rw [div_lt_div_iff₀ hldpos hudpos]
    exact_mod_cast hcross1
  have hlam_mu : c.lam < c.mu := by
    unfold Cell.lam Cell.mu
    rw [div_lt_div_iff₀ hldpos hmdpos]
    exact_mod_cast hcross2
  have hmu_upper : c.mu < c.upper := by
    unfold Cell.mu Cell.upper
    rw [div_lt_div_iff₀ hmdpos hudpos]
    exact_mod_cast hcross3
  have hex : c.extra = 1 / (c.ld : ℚ) := by
    unfold Cell.extra
    rw [hen1, hed]
    norm_num
  exact ⟨hlam_upper, hlam_mu, hmu_upper, hen1, hed, hex⟩

theorem cells44_point_spec {c : Q8LP.Cell} (hc : c ∈ cells44)
    (hclosed : c.isOpen = false) :
    c.un = c.ln ∧ c.ud = c.ld ∧ c.mn = c.ln ∧ c.md = c.ld ∧
      c.en = 0 ∧ c.ed = 1 ∧ c.lam = c.upper ∧ c.lam = c.mu ∧ c.extra = 0 := by
  have hs := cellSound_of_mem_cells44 hc
  unfold cellSound at hs
  have hbranch : ((c.un == c.ln) && (c.ud == c.ld) &&
      (c.mn == c.ln) && (c.md == c.ld) &&
      (c.en == 0) && (c.ed == 1)) = true := by
    simp only [hclosed, Bool.and_eq_true, List.all_eq_true] at hs
    tauto
  simp only [Bool.and_eq_true, beq_iff_eq] at hbranch
  have hun : c.un = c.ln := by tauto
  have hud : c.ud = c.ld := by tauto
  have hmn : c.mn = c.ln := by tauto
  have hmd : c.md = c.ld := by tauto
  have hen0 : c.en = 0 := by tauto
  have hed1 : c.ed = 1 := by tauto
  have hlamu : c.lam = c.upper := by
    unfold Cell.lam Cell.upper; rw [hun, hud]
  have hlamm : c.lam = c.mu := by
    unfold Cell.lam Cell.mu; rw [hmn, hmd]
  have hex : c.extra = 0 := by
    unfold Cell.extra; rw [hen0, hed1]; norm_num
  exact ⟨hun, hud, hmn, hmd, hen0, hed1, hlamu, hlamm, hex⟩

end Q9Cells



namespace Paper8Q9
noncomputable section

/-- Convert a size-bounded finite count vector to the semantic subtype. -/
def toQ9Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 9) : Q9LP.TypeIdx :=
  ⟨τ, by
    change Q9LP.idxSum τ ∈ (Finset.Icc 2 9 : Finset Nat)
    rw [Finset.mem_Icc]
    exact h⟩

lemma rOf_toQ9Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 9) :
    Q9LP.rOf (toQ9Type τ h) = tauR τ := rfl

lemma sumLev_toQ9Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 9) :
    Q9LP.sumLev (toQ9Type τ h) = tauS τ := rfl

lemma n1Of_toQ9Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 9) :
    Q9LP.n1Of (toQ9Type τ h) = tauN1 τ := rfl

lemma c1_cast (τ : Tau) :
    (c1 τ : ℚ) = (tauN1 τ : ℚ) - (tauR τ : ℚ) + 1 := by
  unfold c1
  push_cast
  ring

lemma bCount_pOf (S : NS) (u : Fin 7) :
    bCount (Q9LP.pOf S) u = Q9LP.bOf S u := by
  unfold bCount Q9LP.pOf Q9LP.bOf
  by_cases hu : u.1 = 0 <;> simp [hu]

lemma profileSum_pOf_eq (S : NS) : profileSum (Q9LP.pOf S) = Q9LP.profileSum (Q9LP.pOf S) := rfl

lemma isQ9Profile_pOf_semantic {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn8 : S.Pleft.card ≤ 8) :
    IsQ9Profile (Q9LP.pOf S) := by
  exact Q9LP.isQ9Profile_pOf hq hp8 hn3 hn8

lemma isQ9Type_of_pos {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {τ : Tau} (hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 9) {j : Nat}
    (hpos : 0 < (Q9LP.stratumType S (toQ9Type τ hvalid) j).card) :
    IsQ9Type (Q9LP.pOf S) τ := by
  refine ⟨hvalid.1, hvalid.2, ?_⟩
  intro u hu
  have ha := Q9LP.activeType_of_pos hq hp8 hpos u (Nat.pos_of_ne_zero hu)
  rw [bCount_pOf]
  exact ha

/-- Containment gives the two non-strict endpoint bounds. -/
lemma cell_bounds_of_contains {c : Cell} (hc : c ∈ cells44) {α : ℚ}
    (hcont : CellContains c α) : c.lam ≤ α ∧ α ≤ c.upper := by
  unfold CellContains Q8LP.CellContains at hcont
  cases hio : c.isOpen with
  | true =>
      simp [hio] at hcont
      exact ⟨le_of_lt hcont.1, le_of_lt hcont.2⟩
  | false =>
      simp [hio] at hcont
      obtain ⟨_, _, _, _, _, _, hlamu, _, _⟩ := Q9Cells.cells44_point_spec hc hio
      exact ⟨le_of_eq hcont.symm, by rw [hcont, hlamu]⟩

/-- Exact rounding bound for every concrete depth-nine cell. -/
lemma rounding_le_rho_cell {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {c : Cell} (hc : c ∈ cells44) (hcont : CellContains c (Q9LP.alphaQ S)) :
    c.extra + c.lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ) := by
  cases hio : c.isOpen with
  | false =>
      obtain ⟨_, _, _, _, _, _, _, _, hextra⟩ := Q9Cells.cells44_point_spec hc hio
      have heq : Q9LP.alphaQ S = c.lam := by
        simpa [CellContains, Q8LP.CellContains, hio] using hcont
      exact Q9LP.rounding_le_rho_point hq hp8 heq.symm hextra
  | true =>
      obtain ⟨_, _, _, _, _, hextra⟩ := Q9Cells.cells44_open_spec hc hio
      have hlt : c.lam < Q9LP.alphaQ S ∧ Q9LP.alphaQ S < c.upper := by
        simpa [CellContains, Q8LP.CellContains, hio] using hcont
      exact Q9LP.rounding_le_rho_open hq hp8 (Q9Cells.cells44_pos hc).1 rfl hextra hlt.1

end
end Paper8Q9



namespace Paper8Q9
noncomputable section

/-- Every nonempty semantic type fibre is an allowed type-level pair of the finite LP. -/
lemma levelOK_of_pos {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {c : Cell} (hc : c ∈ cells44) {α : ℚ}
    (hcont : CellContains c α) (hα : α = Q9LP.alphaQ S)
    {τ : Tau} (hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 9) {j : Nat}
    (hpos : 0 < (Q9LP.stratumType S (toQ9Type τ hvalid) j).card) :
    levelOK c τ j := by
  classical
  let τ' : Q9LP.TypeIdx := toQ9Type τ hvalid
  have hrτ : Q9LP.rOf τ' = tauR τ := rfl
  have hSτ : Q9LP.sumLev τ' = tauS τ := rfl
  have hn1τ : Q9LP.n1Of τ' = tauN1 τ := rfl
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  unfold Q9LP.stratumType at hx
  have hxG : x ∈ Depth5Gen.gStratum S S.Pleft j (Q9LP.rOf τ') :=
    (Finset.mem_filter.mp hx).1
  have hr1 : 1 ≤ Q9LP.rOf τ' := by
    have := Q9LP.rOf_ge_two τ'
    omega
  have hboundsStratum := Q9LP.gStratum_level_bounds (S := S) hr1 hxG
  have hj2 : 2 ≤ j := by
    have h2 : 2 ≤ Q9LP.rOf τ' := by rw [hrτ]; exact hvalid.1
    omega
  have hj9 : j ≤ 9 := by rw [← hq]; exact hboundsStratum.2
  have hjJ : j ∈ Q9LP.Jset := Finset.mem_Icc.mpr ⟨hj2, hj9⟩
  have hbounds := Q9LP.xOf_stratumType_bounds_alpha (S := S) hq hp8 hα hjJ hx
  have hα0 : 0 ≤ α := by rw [hα]; exact Q9LP.alphaQ_nonneg S
  have hα1 : α < 1 := by rw [hα]; exact Q9LP.alphaQ_lt_one S
  have hcell := cell_bounds_of_contains hc hcont
  refine ⟨hj2, hj9, ?_, ?_, ?_⟩
  · have hmaxle : max (Q9LP.rOf τ')
        (Int.floor ((Q9LP.sumLev τ' : ℚ) +
          ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α)).toNat ≤ j := by
      have hb := hbounds.1
      simpa only [Q9LP.loAlpha] using hb
    have hrle : Q9LP.rOf τ' ≤ j := le_trans (le_max_left _ _) hmaxle
    have hcast : (Q9LP.rOf τ' : ℤ) ≤ (j : ℤ) := by exact_mod_cast hrle
    simpa [hrτ] using hcast
  · have hmaxle : max (Q9LP.rOf τ')
        (Int.floor ((Q9LP.sumLev τ' : ℚ) +
          ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α)).toNat ≤ j := by
      have hb := hbounds.1
      simpa only [Q9LP.loAlpha] using hb
    have hfl_nat_le : (Int.floor ((Q9LP.sumLev τ' : ℚ) +
        ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α)).toNat ≤ j :=
      le_trans (le_max_right _ _) hmaxle
    have hrt := Q9LP.rOf_le_tmin (τ := τ') hα0 hα1
    have hfl_nonneg : 0 ≤ Int.floor ((Q9LP.sumLev τ' : ℚ) +
        ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α) := by
      have hle : (Q9LP.rOf τ' : ℤ) ≤ Int.floor ((Q9LP.sumLev τ' : ℚ) +
          ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α) :=
        Int.le_floor.mpr hrt
      have hr0 : (0 : ℤ) ≤ (Q9LP.rOf τ' : ℤ) := by exact_mod_cast Nat.zero_le _
      linarith
    have hfl_le_j : Int.floor ((Q9LP.sumLev τ' : ℚ) +
        ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α) ≤ (j : ℤ) := by
      have hcast : ((Int.floor ((Q9LP.sumLev τ' : ℚ) +
          ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α)).toNat : ℤ) ≤
          (j : ℤ) := by exact_mod_cast hfl_nat_le
      have heq : ((Int.floor ((Q9LP.sumLev τ' : ℚ) +
          ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α)).toNat : ℤ) =
          Int.floor ((Q9LP.sumLev τ' : ℚ) +
            ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α) :=
        Int.toNat_of_nonneg hfl_nonneg
      omega
    have hXeq : (Q9LP.sumLev τ' : ℚ) +
        ((Q9LP.n1Of τ' : ℚ) - (Q9LP.rOf τ' : ℚ) + 1) * α =
        (tauS τ : ℚ) + (c1 τ : ℚ) * α := by
      rw [hSτ, hn1τ, hrτ, c1_cast]
    rw [hXeq] at hfl_le_j
    have hsplit : Int.floor ((tauS τ : ℚ) + (c1 τ : ℚ) * α) =
        (tauS τ : ℤ) + Int.floor ((c1 τ : ℚ) * α) := by
      have hcast : (tauS τ : ℚ) = ((tauS τ : ℤ) : ℚ) := by push_cast; ring
      rw [hcast, add_comm, Int.floor_add_intCast]
      ring
    have hfloor_coeff_le : Int.floor ((c1 τ : ℚ) * leftEnd c τ) ≤
        Int.floor ((c1 τ : ℚ) * α) := by
      apply Int.floor_mono
      have hleft : leftEnd c τ = if 0 ≤ c1 τ then c.lam else c.upper := rfl
      rw [hleft]
      by_cases hc1 : 0 ≤ c1 τ
      · rw [if_pos hc1]
        exact mul_le_mul_of_nonneg_left hcell.1 (by exact_mod_cast hc1)
      · rw [if_neg hc1]
        have hneg : (c1 τ : ℚ) ≤ 0 := by
          have : c1 τ ≤ 0 := by omega
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonpos_left hcell.2 hneg
        nlinarith [hmul]
    have hfloor_sum_le : (tauS τ : ℤ) + Int.floor ((c1 τ : ℚ) * α) ≤ (j : ℤ) := by
      rw [← hsplit]
      exact hfl_le_j
    unfold tmin
    omega
  · have hj_hi : j ≤ Q9LP.hiAlpha α τ' := hbounds.2
    unfold Q9LP.hiAlpha at hj_hi
    have hj_toNat : j ≤ (Int.ceil ((Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
        ((Q9LP.rOf τ' : ℚ) - 1) * α) - 1).toNat :=
      le_trans hj_hi (min_le_right _ _)
    have hterm_nonneg : 0 ≤ Int.ceil ((Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
        ((Q9LP.rOf τ' : ℚ) - 1) * α) - 1 := by
      by_contra hneg
      have hle : Int.ceil ((Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
          ((Q9LP.rOf τ' : ℚ) - 1) * α) - 1 ≤ 0 := le_of_lt (lt_of_not_ge hneg)
      have hz : (Int.ceil ((Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
          ((Q9LP.rOf τ' : ℚ) - 1) * α) - 1).toNat = 0 :=
        Int.toNat_of_nonpos hle
      omega
    have hj_le_ceil : (j : ℤ) ≤ Int.ceil ((Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
        ((Q9LP.rOf τ' : ℚ) - 1) * α) - 1 :=
      (Int.le_toNat hterm_nonneg).mp hj_toNat
    have hα_ge_lam : c.lam ≤ α := hcell.1
    have hrpos : 0 ≤ (Q9LP.rOf τ' : ℚ) - 1 := by
      have h2 : 2 ≤ Q9LP.rOf τ' := by rw [hrτ]; exact hvalid.1
      have h1 : (1 : ℚ) ≤ (Q9LP.rOf τ' : ℚ) := by
        exact_mod_cast (by omega : 1 ≤ Q9LP.rOf τ')
      linarith
    have hX2le : (Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
          ((Q9LP.rOf τ' : ℚ) - 1) * α ≤
        (Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
          ((Q9LP.rOf τ' : ℚ) - 1) * c.lam := by
      have hmul := mul_le_mul_of_nonneg_left hα_ge_lam hrpos
      linarith
    have hceil_le := Int.ceil_mono hX2le
    have hceil_split : Int.ceil ((Q9LP.sumLev τ' : ℚ) + (Q9LP.rOf τ' : ℚ) -
          ((Q9LP.rOf τ' : ℚ) - 1) * c.lam) =
        (tauS τ : ℤ) + Int.ceil ((tauR τ : ℚ) -
          ((tauR τ : ℚ) - 1) * c.lam) := by
      rw [hSτ, hrτ]
      have hrearr : (tauS τ : ℚ) + (tauR τ : ℚ) -
          ((tauR τ : ℚ) - 1) * c.lam =
          ((tauR τ : ℚ) - ((tauR τ : ℚ) - 1) * c.lam) + ((tauS τ : ℤ) : ℚ) := by
        push_cast; ring
      rw [hrearr, Int.ceil_add_intCast]
      ring
    have htmax_eq : tmax c τ =
        (tauS τ : ℤ) + Int.ceil ((tauR τ : ℚ) -
          ((tauR τ : ℚ) - 1) * c.lam) - 1 := rfl
    rw [htmax_eq]
    omega

end
end Paper8Q9



namespace Paper8Q9
noncomputable section

/-- The semantic profile, as a finite-LP profile. -/
abbrev pOf (S : NS) : Fin 7 → Nat := Q9LP.pOf S

lemma profileSum_pOf {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0) :
    profileSum (pOf S) = S.Pleft.card := Q9LP.profileSum_pOf hq hp8

end
end Paper8Q9


namespace Paper8Q9
noncomputable section

lemma cap_pOf_eq_capOf (S : NS) (τ : Tau)
    (h : 2 ≤ tauR τ ∧ tauR τ ≤ 9) :
    cap (pOf S) τ = Q9LP.capOf S (toQ9Type τ h) := by
  unfold cap Q9LP.capOf
  apply Finset.prod_congr rfl
  intro u _
  have hcnt : Q9LP.cnt (toQ9Type τ h) u = (τ u : ℕ) := rfl
  rw [hcnt, ← bCount_pOf S u]
  by_cases hzero : (τ u : ℕ) = 0
  · simp [hzero]
  · simp [hzero]


lemma h1_eq_H1Of (S : NS) {w : ℕ} (hw1 : 1 ≤ w) (hw8 : w ≤ 9) :
    h1 (pOf S) w = Q9LP.H1Of (fun j => S.p j) w := by
  have hsum : (∑ j ∈ (Finset.Icc 1 (min w 7) : Finset ℕ), S.p j) =
      (if 1 ≤ w then S.p 1 else 0) + (if 2 ≤ w then S.p 2 else 0) +
        (if 3 ≤ w then S.p 3 else 0) + (if 4 ≤ w then S.p 4 else 0) +
        (if 5 ≤ w then S.p 5 else 0) + (if 6 ≤ w then S.p 6 else 0) + (if 7 ≤ w then S.p 7 else 0) := by
    interval_cases w <;> simp [Finset.sum_Icc_succ_top]
  unfold h1 Q9LP.H1Of
  rw [hsum, Fin.sum_univ_seven]
  simp [pOf, Q9LP.pOf, add_assoc]

/-! ## Exact-length strata and the primal vector `x` -/


def xNat (S : NS) (p : Fin 7 → ℕ) (c : Cell) (τ : Tau) (j : ℕ) : ℕ := by
  classical
  exact if h : IsQ9Type p τ ∧ levelOK c τ j then
    (Q9LP.stratumType S (toQ9Type τ ⟨h.1.1, h.1.2.1⟩) j).card else 0

/-- On a valid type, `xNat` equals (the natural-cardinality version of)
`Q9LP.xOf` at every level. -/
lemma xNat_cast_eq_xOf {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    (τ : Tau) (hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 9) (j : ℕ) :
    (xNat S (pOf S) (cQ) τ j : ℚ) =
      Q9LP.xOf S (toQ9Type τ hvalid) j := by
  classical
  let τ' : Q9LP.TypeIdx := toQ9Type τ hvalid
  unfold xNat Q9LP.xOf
  by_cases hjJ : j ∈ Q9LP.Jset
  · rw [if_pos hjJ]
    by_cases hzero : (Q9LP.stratumType S τ' j).card = 0
    · rw [hzero]
      split_ifs with hcond
      · have hteq : toQ9Type τ ⟨hcond.1.1, hcond.1.2.1⟩ = τ' := by
          apply Subtype.ext
          rfl
        have hst : Q9LP.stratumType S (toQ9Type τ ⟨hcond.1.1, hcond.1.2.1⟩) j = ∅ := by
          rw [hteq]
          exact Finset.card_eq_zero.mp hzero
        rw [hst]
        simp
      · simp
    · have hpos : 0 < (Q9LP.stratumType S τ' j).card := Nat.pos_of_ne_zero hzero
      have hisType : IsQ9Type (pOf S) τ :=
        isQ9Type_of_pos hq hp8 hvalid (by simpa [τ'] using hpos)
      have hOK : levelOK (cQ) τ j :=
        levelOK_of_pos hq hp8 hcQ hcontQ hα hvalid (by simpa [τ'] using hpos)
      split_ifs with hcond
      · norm_cast
      · exact absurd ⟨hisType, hOK⟩ hcond
  · rw [if_neg hjJ]
    split_ifs with hcond
    · exfalso
      have hj2 : 2 ≤ j := hcond.2.1
      have hj8 : j ≤ 9 := hcond.2.2.1
      exact hjJ (Finset.mem_Icc.mpr ⟨hj2, hj8⟩)
    · simp

/-- `xNat` vanishes when its defining condition fails. -/
lemma xNat_eq_zero_of_not {S : NS} {p : Fin 7 → ℕ} {c : Cell} {τ : Tau} {j : ℕ}
    (h : ¬ (IsQ9Type p τ ∧ levelOK c τ j)) :
    xNat S p c τ j = 0 := by
  unfold xNat
  exact dif_neg h

/-- `tauR` of a `Q9LP.TypeIdx` agrees with `rOf`. -/
lemma tauR_coe_typeIdx (τ' : Q9LP.TypeIdx) : tauR (τ' : Tau) = Q9LP.rOf τ' := rfl

/-- The fibre-count sum `β_{j,r}` of `xNat` agrees with the `Q9LP.xOf` sum. -/
lemma beta_cast_eq_sum_xOf {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    (j r : ℕ) :
    (beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r : ℚ) =
      ∑ τ' : Q9LP.TypeIdx,
        if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0 := by
  classical
  by_cases hr : r ∈ (Finset.Icc 2 9 : Finset ℕ)
  · -- Work over the finite set of valid types of length `r`.
    let s : Finset Tau :=
      Finset.univ.filter (fun τ : Tau => 2 ≤ tauR τ ∧ tauR τ ≤ 9 ∧ tauR τ = r)
    let t : Finset Q9LP.TypeIdx :=
      Finset.univ.filter (fun τ' : Q9LP.TypeIdx => Q9LP.rOf τ' = r)
    have hL1 : (beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r : ℚ) =
        ∑ τ : Tau, (if IsQ9Type (pOf S) τ ∧ tauR τ = r ∧
            levelOK (cQ) τ j
          then (xNat S (pOf S) (cQ) τ j : ℚ) else 0) := by
      unfold beta
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hc : IsQ9Type (pOf S) τ ∧ tauR τ = r ∧ levelOK (cQ) τ j
      · simp [hc]
      · simp [hc]
    have hL2 : (∑ τ : Tau, (if IsQ9Type (pOf S) τ ∧ tauR τ = r ∧
            levelOK (cQ) τ j
          then (xNat S (pOf S) (cQ) τ j : ℚ) else 0)) =
        ∑ τ ∈ s, (xNat S (pOf S) (cQ) τ j : ℚ) := by
      have hs : (∑ τ ∈ s, (xNat S (pOf S) (cQ) τ j : ℚ)) =
          ∑ τ : Tau, if (2 ≤ tauR τ ∧ tauR τ ≤ 9 ∧ tauR τ = r)
            then (xNat S (pOf S) (cQ) τ j : ℚ) else 0 := by
        dsimp only [s]
        rw [Finset.sum_filter]
      rw [hs]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hv : 2 ≤ tauR τ ∧ tauR τ ≤ 9 ∧ tauR τ = r
      · by_cases hpair : IsQ9Type (pOf S) τ ∧ levelOK (cQ) τ j
        · have hcond : IsQ9Type (pOf S) τ ∧ tauR τ = r ∧ levelOK (cQ) τ j :=
            ⟨hpair.1, hv.2.2, hpair.2⟩
          rw [if_pos hcond, if_pos hv]
        · have hcond : ¬ (IsQ9Type (pOf S) τ ∧ tauR τ = r ∧
              levelOK (cQ) τ j) := by
            intro h
            exact hpair ⟨h.1, h.2.2⟩
          have hz : xNat S (pOf S) (cQ) τ j = 0 :=
            xNat_eq_zero_of_not hpair
          rw [if_neg hcond, if_pos hv, hz]
          simp
      · have hcond_false : ¬ (IsQ9Type (pOf S) τ ∧ tauR τ = r ∧
            levelOK (cQ) τ j) := by
          intro hc
          exact hv ⟨hc.1.1, hc.1.2.1, hc.2.1⟩
        simp [hv, hcond_false]
    have hR : (∑ τ' : Q9LP.TypeIdx,
        if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) =
        ∑ τ' ∈ t, Q9LP.xOf S τ' j := by
      rw [← Finset.sum_filter]
    rw [hL1, hL2, hR]
    -- Reindex `s` by `t` via the subtype inclusion.
    symm
    refine Finset.sum_bij (fun (τ' : Q9LP.TypeIdx) (_ : τ' ∈ t) => (τ' : Tau))
      ?mem ?inj ?surj ?eq
    · intro τ' hτ'
      have hr' : Q9LP.rOf τ' = r := by
        simpa [t] using hτ'
      have hvalid : 2 ≤ tauR (τ' : Tau) ∧ tauR (τ' : Tau) ≤ 9 := by
        constructor
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q9LP.rOf_mem τ')).1
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q9LP.rOf_mem τ')).2
      have htreq : tauR (τ' : Tau) = r := by
        rw [tauR_coe_typeIdx, hr']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid.1, hvalid.2, htreq⟩
    · intro τ1 _ τ2 _ h
      exact Subtype.ext h
    · intro τ hτ
      have hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 9 ∧ tauR τ = r := by
        simpa [s] using hτ
      let τ' : Q9LP.TypeIdx := toQ9Type τ ⟨hvalid.1, hvalid.2.1⟩
      refine ⟨τ', ?_, rfl⟩
      have hr' : Q9LP.rOf τ' = r := by
        simpa [τ', rOf_toQ9Type] using hvalid.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
    · intro τ' _
      have hvalid : 2 ≤ tauR (τ' : Tau) ∧ tauR (τ' : Tau) ≤ 9 := by
        constructor
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q9LP.rOf_mem τ')).1
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q9LP.rOf_mem τ')).2
      have hcast := xNat_cast_eq_xOf (S := S) hq hp8 hcQ hcontQ hα
        (τ' : Tau) hvalid j
      have hτ'eq : toQ9Type (τ' : Tau) hvalid = τ' := by
        apply Subtype.ext; rfl
      have hcast' : (xNat S (pOf S) (cQ) (τ' : Tau) j : ℚ) =
          Q9LP.xOf S τ' j := by
        simpa [hτ'eq] using hcast
      exact hcast'.symm
  · -- Impossible length: both sides vanish.
    have hL : beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r = 0 := by
      unfold beta
      apply Finset.sum_eq_zero
      intro τ _
      by_cases hc : IsQ9Type (pOf S) τ ∧ tauR τ = r ∧ levelOK (cQ) τ j
      · exfalso
        have h2 := hc.1.1
        have h8 := hc.1.2.1
        have he := hc.2.1
        exact hr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · simp [hc]
    rw [hL, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro τ' _
    by_cases hro : Q9LP.rOf τ' = r
    · exfalso; exact hr (by rw [← hro]; exact Q9LP.rOf_mem τ')
    · simp [hro]

/-- Type capacity for `xNat`. -/
lemma xNat_cap {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    (τ : Tau) (htype : IsQ9Type (pOf S) τ) :
    (∑ j ∈ Finset.range 10,
        xNat S (pOf S) (cQ) τ j) ≤ cap (pOf S) τ := by
  classical
  let hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 9 := ⟨htype.1, htype.2.1⟩
  let τ' : Q9LP.TypeIdx := toQ9Type τ hvalid
  have hsumQ : ((∑ j ∈ Finset.range 10,
        xNat S (pOf S) (cQ) τ j : ℕ) : ℚ) =
      ∑ j ∈ Q9LP.Jset, Q9LP.xOf S τ' j := by
    rw [Nat.cast_sum]
    have hterms : (∑ j ∈ Finset.range 10,
        (xNat S (pOf S) (cQ) τ j : ℚ)) =
        ∑ j ∈ Finset.range 10, Q9LP.xOf S τ' j := by
      apply Finset.sum_congr rfl
      intro j _
      exact xNat_cast_eq_xOf hq hp8 hcQ hcontQ hα τ hvalid j
    rw [hterms]
    -- `xOf` vanishes outside `Jset`, and `Jset ⊆ range 10`.
    have hsubset : Q9LP.Jset ⊆ Finset.range 10 := by
      intro j hj
      have hjI : j ∈ Finset.Icc 2 9 := by simpa [Q9LP.Jset] using hj
      rw [Finset.mem_Icc] at hjI
      simp only [Finset.mem_range]; omega
    calc (∑ j ∈ Finset.range 10, Q9LP.xOf S τ' j)
        = ∑ j ∈ Finset.range 10,
            (if j ∈ Q9LP.Jset then Q9LP.xOf S τ' j else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hjJ : j ∈ Q9LP.Jset
          · simp [hjJ]
          · have hzero : Q9LP.xOf S τ' j = 0 := by
              unfold Q9LP.xOf
              simp [hjJ]
            simp [hjJ, hzero]
      _ = ∑ j ∈ (Finset.range 10).filter (fun j => j ∈ Q9LP.Jset),
            Q9LP.xOf S τ' j := by
          rw [Finset.sum_filter]
      _ = ∑ j ∈ Q9LP.Jset, Q9LP.xOf S τ' j := by
          rw [show (Finset.range 10).filter (fun j => j ∈ Q9LP.Jset) = Q9LP.Jset by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · intro h; exact h.2
            · intro hj; exact ⟨hsubset hj, hj⟩]
  have hcapQ := Q9LP.xOf_cap (S := S) hq hp8 τ'
  have hnat : (∑ j ∈ Finset.range 10,
      xNat S (pOf S) (cQ) τ j) ≤ Q9LP.capOf S τ' := by
    exact_mod_cast (hsumQ.trans_le hcapQ)
  have hcapEq : Q9LP.capOf S τ' = cap (pOf S) τ := by
    rw [cap_pOf_eq_capOf S τ hvalid]
  simpa [hcapEq] using hnat

/-- Exact-length degree capacity for `xNat`: `∑_j β_{j,r} ≤ B_r`. -/
lemma xNat_rsum {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    {r : ℕ} (hr : r ∈ (Finset.Icc 2 9 : Finset ℕ)) :
    (∑ j ∈ Finset.range 10,
      beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r) ≤
      Nat.choose (profileSum (pOf S) + r - 2) r := by
  classical
  have hQ : ((∑ j ∈ Finset.range 10,
      beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r : ℕ) : ℚ) =
      ∑ j ∈ Finset.range 10,
        (∑ τ' : Q9LP.TypeIdx,
          if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact beta_cast_eq_sum_xOf hq hp8 hcQ hcontQ hα j r
  -- Prove the inequality first over `ℚ`.
  have hQle : ((∑ j ∈ Finset.range 10,
      beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r : ℕ) : ℚ) ≤
      (Q9LP.Bchoose S.Pleft.card r : ℚ) := by
    rw [hQ]
    -- Restrict to `Jset` (the terms outside vanish since `rOf τ' ∈ [2,9]`).
    have hout : ∀ j ∉ Q9LP.Jset,
        (∑ τ' : Q9LP.TypeIdx,
            if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) = 0 := by
      intro j hj
      apply Finset.sum_eq_zero
      intro τ' _
      by_cases hro : Q9LP.rOf τ' = r
      · have hx0 : Q9LP.xOf S τ' j = 0 := by
          unfold Q9LP.xOf
          simp [hj]
        simp [hro, hx0]
      · simp [hro]
    have hsubset : Q9LP.Jset ⊆ Finset.range 10 := by
      intro j hj
      have hjI : j ∈ Finset.Icc 2 9 := by simpa [Q9LP.Jset] using hj
      rw [Finset.mem_Icc] at hjI
      simp only [Finset.mem_range]; omega
    have hrestrict : (∑ j ∈ Finset.range 10,
          (∑ τ' : Q9LP.TypeIdx,
            if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0)) =
        ∑ j ∈ Q9LP.Jset,
          (∑ τ' : Q9LP.TypeIdx,
            if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) := by
      calc
        (∑ j ∈ Finset.range 10,
            (∑ τ' : Q9LP.TypeIdx,
              if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0))
            = ∑ j ∈ Finset.range 10, (if j ∈ Q9LP.Jset then
                (∑ τ' : Q9LP.TypeIdx,
                  if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) else 0) := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hjJ : j ∈ Q9LP.Jset
              · simp [hjJ]
              · simp [hjJ, hout j hjJ]
        _ = ∑ j ∈ (Finset.range 10).filter (fun j => j ∈ Q9LP.Jset),
              (∑ τ' : Q9LP.TypeIdx,
                if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) := by
              rw [Finset.sum_filter]
        _ = ∑ j ∈ Q9LP.Jset,
              (∑ τ' : Q9LP.TypeIdx,
                if Q9LP.rOf τ' = r then Q9LP.xOf S τ' j else 0) := by
              rw [show (Finset.range 10).filter (fun j => j ∈ Q9LP.Jset) = Q9LP.Jset by
                ext j
                simp only [Finset.mem_filter]
                constructor
                · intro h; exact h.2
                · intro hj; exact ⟨hsubset hj, hj⟩]
    rw [hrestrict, Finset.sum_comm]
    exact Q9LP.xOf_rsum (S := S) hq hp8 hr
  have hBcast : (Q9LP.Bchoose S.Pleft.card r : ℚ) =
      (Nat.choose (profileSum (pOf S) + r - 2) r : ℚ) := by
    unfold Q9LP.Bchoose
    rw [profileSum_pOf hq hp8]
  rw [hBcast] at hQle
  exact_mod_cast hQle


/-- `β_{j,r}` of `xNat` equals the exact-length stratum count `gbeta`. -/
lemma beta_eq_gbeta {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    {j r : ℕ} (hr : r ∈ (Finset.Icc 2 9 : Finset ℕ))
    (hj : j ∈ Q9LP.Jset) :
    beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r =
      Depth5Gen.gbeta S S.Pleft j r := by
  apply Nat.cast_injective (R := ℚ)
  rw [beta_cast_eq_sum_xOf (S := S) hq hp8 hcQ hcontQ hα j r,
    ← Q9LP.sum_xOf_eq_gbeta (S := S) hq hp8 hj hr]


lemma h1_eq_gBand_one {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {w : ℕ} (hw1 : 1 ≤ w) (hw8 : w ≤ 9) :
    h1 (pOf S) w = GeneralProfileBands.gBand S w 1 := by
  rw [h1_eq_H1Of S hw1 hw8]
  exact Q9LP.H1Of_prof_eq_gBand_one S hq hp8 hw1


lemma hbar_cast_eq_gBand {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    {r w : ℕ} (hr : r ∈ (Finset.Icc 2 9 : Finset ℕ)) (hw : 1 ≤ w) :
    (hbar (pOf S) (cQ) (xNat S (pOf S) (cQ)) r w : ℚ) =
      (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hbar
  rw [if_neg (by have := (Finset.mem_Icc.mp hr).1; omega : r ≠ 1)]
  rw [Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.Icc r (min 9 (r + w - 1)),
      (beta (pOf S) (cQ) (xNat S (pOf S) (cQ)) j r : ℚ) =
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    intro j hj
    rw [beta_cast_eq_sum_xOf (S := S) hq hp8 hcQ hcontQ hα j r]
    have hjI := Finset.mem_Icc.mp hj
    have hrI := Finset.mem_Icc.mp hr
    have hjJ : j ∈ Q9LP.Jset := by
      unfold Q9LP.Jset
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    rw [← Q9LP.sum_xOf_eq_gbeta (S := S) hq hp8 hjJ hr]
  rw [Finset.sum_congr rfl hterm]
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S hr1 hw, Nat.cast_sum, hq]


lemma xNat_macaulay {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S)
    {r w : ℕ} (hr : r ∈ (Finset.Icc 2 9 : Finset ℕ))
    (hw : w ∈ (Finset.Icc 1 9 : Finset ℕ)) :
    r * hbar (pOf S) (cQ) (xNat S (pOf S) (cQ)) r w ≤
      (h1 (pOf S) w + r - 1) *
        hbar (pOf S) (cQ) (xNat S (pOf S) (cQ)) (r - 1) w := by
  classical
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hrI := Finset.mem_Icc.mp hr
  have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
  have hr1 : 1 ≤ r := by omega
  have hmac := GeneralProfileBands.gBandMacaulay S hq2 (w := w) (r := r) hr1 hw1
  -- Compare `h1` with `gBand S w 1`.
  have h1eq : h1 (pOf S) w = GeneralProfileBands.gBand S w 1 :=
    h1_eq_gBand_one hq hp8 hw1 (Finset.mem_Icc.mp hw).2
  -- Case `r = 2` uses `gBand w 1` as the previous band.
  by_cases hr2 : r = 2
  · subst r
    have hbar2 := hbar_cast_eq_gBand (S := S) hq hp8 hcQ hcontQ hα
      (r := 2) (w := w) (by norm_num) hw1
    have h1eqQ : (h1 (pOf S) w : ℚ) = (GeneralProfileBands.gBand S w 1 : ℚ) := by
      exact_mod_cast h1eq
    have hQ : (2 : ℚ) * (hbar (pOf S) (cQ)
          (xNat S (pOf S) (cQ)) 2 w : ℚ) ≤
        ((h1 (pOf S) w + 2 - 1 : ℕ) : ℚ) * (h1 (pOf S) w : ℚ) := by
      rw [hbar2, h1eq]
      have h := hmac
      -- `gBandMacaulay` at `r = 2` has the same shape.
      have hcast : (2 : ℚ) * (GeneralProfileBands.gBand S w 2 : ℚ) ≤
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) *
            (GeneralProfileBands.gBand S w 1 : ℚ) := by
        exact_mod_cast hmac
      have hnum : ((GeneralProfileBands.gBand S w 1 + 2 - 1 : ℕ) : ℚ) =
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) := by
        congr 1
      rw [hnum]
      exact hcast
    have hbar1 : hbar (pOf S) (cQ)
        (xNat S (pOf S) (cQ)) 1 w = h1 (pOf S) w := by
      unfold hbar
      rw [if_pos rfl]
    change (2 : ℕ) * hbar (pOf S) (cQ)
        (xNat S (pOf S) (cQ)) 2 w ≤
      (h1 (pOf S) w + 2 - 1) *
        hbar (pOf S) (cQ)
          (xNat S (pOf S) (cQ)) 1 w
    rw [hbar1]
    exact_mod_cast hQ
  · -- `r ≥ 3`: use `gBandMacaulay` directly.
    have hr3 : 3 ≤ r := by omega
    have hrprev : r - 1 ∈ (Finset.Icc 2 9 : Finset ℕ) := by
      rw [Finset.mem_Icc]; omega
    have hbar_r := hbar_cast_eq_gBand (S := S) hq hp8 hcQ hcontQ hα
      (r := r) (w := w) hr hw1
    have hbar_prev := hbar_cast_eq_gBand (S := S) hq hp8 hcQ hcontQ hα
      (r := r - 1) (w := w) hrprev hw1
    have h1eqQ : (h1 (pOf S) w : ℚ) = (GeneralProfileBands.gBand S w 1 : ℚ) := by
      exact_mod_cast h1eq
    have hcast : (r : ℚ) * (GeneralProfileBands.gBand S w r : ℚ) ≤
        ((GeneralProfileBands.gBand S w 1 + r - 1 : ℕ) : ℚ) *
          (GeneralProfileBands.gBand S w (r - 1) : ℚ) := by
      exact_mod_cast hmac
    have hQ : (r : ℚ) * (hbar (pOf S) (cQ)
          (xNat S (pOf S) (cQ)) r w : ℚ) ≤
        ((h1 (pOf S) w + r - 1 : ℕ) : ℚ) *
          (hbar (pOf S) (cQ)
            (xNat S (pOf S) (cQ)) (r - 1) w : ℚ) := by
      rw [hbar_r, hbar_prev, h1eq]
      exact hcast
    exact_mod_cast hQ

lemma sum_tau_xNat_eq_sum_typeIdx_xOf {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S) (j : ℕ) :
    (∑ τ : Tau, (xNat S (pOf S) (cQ) τ j : ℚ)) =
      ∑ τ' : Q9LP.TypeIdx, Q9LP.xOf S τ' j := by
  classical
  by_cases hjJ : j ∈ Q9LP.Jset
  · let s : Finset Tau :=
      Finset.univ.filter (fun τ : Tau => 2 ≤ tauR τ ∧ tauR τ ≤ 9)
    have hL : (∑ τ : Tau, (xNat S (pOf S) (cQ) τ j : ℚ)) =
        ∑ τ ∈ s, (xNat S (pOf S) (cQ) τ j : ℚ) := by
      symm
      apply Finset.sum_subset
      · intro τ hτ; simp [s]
      · intro τ _ hnot
        have hnotvalid : ¬ (2 ≤ tauR τ ∧ tauR τ ≤ 9) := by
          intro hv; exact hnot (by simp [s, hv])
        have hcond : ¬ (IsQ9Type (pOf S) τ ∧ levelOK (cQ) τ j) := by
          intro hc; exact hnotvalid ⟨hc.1.1, hc.1.2.1⟩
        rw [xNat_eq_zero_of_not hcond]
        simp
    rw [hL]
    refine Finset.sum_bij (fun (τ : Tau) (hτ : τ ∈ s) =>
        toQ9Type τ ⟨(Finset.mem_filter.mp hτ).2.1,
          (Finset.mem_filter.mp hτ).2.2⟩)
      ?mem ?inj ?surj ?eq
    · intro τ hτ
      exact Finset.mem_univ _
    · intro τ1 h1 τ2 h2 h
      exact congrArg Subtype.val h
    · intro τ' _
      let τ : Tau := (τ' : Tau)
      have hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 9 := by
        constructor
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q9LP.rOf_mem τ')).1
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q9LP.rOf_mem τ')).2
      have hτs : τ ∈ s := by simp [s, hvalid]
      refine ⟨τ, hτs, ?_⟩
      apply Subtype.ext
      rfl
    · intro τ hτ
      have hv : 2 ≤ tauR τ ∧ tauR τ ≤ 9 := (Finset.mem_filter.mp hτ).2
      exact xNat_cast_eq_xOf (S := S) hq hp8 hcQ hcontQ hα τ hv j
  · -- `j ∉ Jset`: both sides vanish.
    have hL : (∑ τ : Tau, (xNat S (pOf S) (cQ) τ j : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      have hcond : ¬ (IsQ9Type (pOf S) τ ∧ levelOK (cQ) τ j) := by
        intro hc
        have hj2 : 2 ≤ j := hc.2.1
        have hj8 : j ≤ 9 := hc.2.2.1
        exact hjJ (Finset.mem_Icc.mpr ⟨hj2, hj8⟩)
      rw [xNat_eq_zero_of_not hcond]
      simp
    have hR : (∑ τ' : Q9LP.TypeIdx, Q9LP.xOf S τ' j) = 0 := by
      apply Finset.sum_eq_zero
      intro τ' _
      unfold Q9LP.xOf
      simp [hjJ]
    rw [hL, hR]

lemma sum_xNat_weight_eq_primalObj {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S) :
    (∑ τ : Tau, ∑ j ∈ Finset.range 10,
        (((profileSum (pOf S) * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
          (xNat S (pOf S) (cQ) τ j : ℚ)) =
      Q9LP.primalObj S.Pleft.card cQ.lam (Q9LP.xOf S) := by
  classical
  have hn : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hp8
  unfold Q9LP.primalObj
  -- Swap the `Tau` and level sums.
  rw [Finset.sum_comm]
  have hstep : ∀ j : ℕ,
      (∑ τ : Tau,
          (((profileSum (pOf S) * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
            (xNat S (pOf S) (cQ) τ j : ℚ)) =
        (if j ∈ Q9LP.Jset then
          (((S.Pleft.card * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q9LP.TypeIdx, Q9LP.xOf S τ' j) else 0) := by
    intro j
    by_cases hjJ : j ∈ Q9LP.Jset
    · rw [if_pos hjJ]
      rw [← Finset.mul_sum]
      have hsum := sum_tau_xNat_eq_sum_typeIdx_xOf (S := S) hq hp8 hcQ hcontQ hα j
      rw [hsum, hn]
    · rw [if_neg hjJ]
      apply Finset.sum_eq_zero
      intro τ _
      have hcond : ¬ (IsQ9Type (pOf S) τ ∧ levelOK (cQ) τ j) := by
        intro hc
        have hj2 : 2 ≤ j := hc.2.1
        have hj8 : j ≤ 9 := hc.2.2.1
        exact hjJ (Finset.mem_Icc.mpr ⟨hj2, hj8⟩)
      rw [xNat_eq_zero_of_not hcond]
      simp
  rw [Finset.sum_congr rfl (fun j _ => hstep j)]
  -- Restrict the sum over `range 10` to `Jset` and rewrite the coefficient.
  have hsubset : Q9LP.Jset ⊆ Finset.range 10 := by
    intro j hj
    have hjI : j ∈ Finset.Icc 2 9 := by simpa [Q9LP.Jset] using hj
    rw [Finset.mem_Icc] at hjI
    simp only [Finset.mem_range]; omega
  calc (∑ j ∈ Finset.range 10,
        (if j ∈ Q9LP.Jset then
          (((S.Pleft.card * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q9LP.TypeIdx, Q9LP.xOf S τ' j) else 0))
      = ∑ j ∈ (Finset.range 10).filter (fun j => j ∈ Q9LP.Jset),
          (((S.Pleft.card * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q9LP.TypeIdx, Q9LP.xOf S τ' j) := by
        rw [Finset.sum_filter]
    _ = ∑ j ∈ Q9LP.Jset,
          (((S.Pleft.card * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q9LP.TypeIdx, Q9LP.xOf S τ' j) := by
        rw [show (Finset.range 10).filter (fun j => j ∈ Q9LP.Jset) = Q9LP.Jset by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact h.2
          · intro hj; exact ⟨hsubset hj, hj⟩]
    _ = ∑ j ∈ Q9LP.Jset, ∑ τ' : Q9LP.TypeIdx,
          (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) + cQ.lam) *
            Q9LP.xOf S τ' j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjI := Finset.mem_Icc.mp (by simpa [Q9LP.Jset] using hj)
        have hj8 : j ≤ 9 := hjI.2
        have hcoef : ((S.Pleft.card * (9 - j) - 9 : ℤ) : ℚ) =
            (S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9 := by
          push_cast
          ring
        rw [hcoef, Finset.mul_sum]
    _ = ∑ τ' : Q9LP.TypeIdx, ∑ j ∈ Q9LP.Jset,
          (((S.Pleft.card : ℚ) * ((9 : ℚ) - (j : ℚ)) - 9) + cQ.lam) *
            Q9LP.xOf S τ' j := Finset.sum_comm

end
end Paper8Q9


namespace Paper8Q9
noncomputable section

/-- Expand a seven-term interval sum. -/
lemma sum_Icc1_7 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ j ∈ (Finset.Icc 1 7 : Finset ℕ), f j) =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show (7 : ℕ) = 6 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num)]
  rw [show (6 : ℕ) = 5 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num)]
  rw [show (5 : ℕ) = 4 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num)]
  rw [show (4 : ℕ) = 3 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num)]
  rw [show (3 : ℕ) = 2 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num)]
  rw [show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num)]
  simp [add_assoc]

lemma Lp_pOf_cast (S : NS) :
    (Lp (pOf S) : ℚ) =
      ∑ j ∈ (Finset.Icc 1 7 : Finset ℕ), (((j : ℚ) - 1) * (S.p j : ℚ)) := by
  unfold Lp pOf Q9LP.pOf
  rw [Nat.cast_sum]
  have hsum := sum_Icc1_7 (fun j : ℕ => (((j : ℚ) - 1) * (S.p j : ℚ)))
  rw [hsum, Fin.sum_univ_seven]
  norm_num



lemma lin_eq_linConst_add_primalObj {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {cQ : Cell} (hcQ : cQ ∈ cells44) {α : ℚ}
    (hcontQ : CellContains cQ α) (hα : α = Q9LP.alphaQ S) :
    Lin (pOf S) (cQ) (xNat S (pOf S) (cQ)) =
      Q9LP.linConst S.Pleft.card (FinalConditional.Phi 9 S.Pleft.card)
          (fun j => S.p j) cQ.lam +
        Q9LP.primalObj S.Pleft.card cQ.lam (Q9LP.xOf S) + cQ.extra := by
  classical
  have hn : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hp8
  have hsum := sum_xNat_weight_eq_primalObj (S := S) hq hp8 hcQ hcontQ hα
  have hLp := Lp_pOf_cast S
  have hsumDirect :
      (∑ τ : Tau, ∑ j ∈ Finset.range 10,
        ((profileSum (pOf S) : ℚ) * (9 - (j : ℚ)) - 9 + cQ.lam) *
          (xNat S (pOf S) cQ τ j : ℚ)) =
        Q9LP.primalObj S.Pleft.card cQ.lam (Q9LP.xOf S) := by
    calc
      _ = ∑ τ : Tau, ∑ j ∈ Finset.range 10,
          (((profileSum (pOf S) * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) *
            (xNat S (pOf S) cQ τ j : ℚ) := by
        apply Finset.sum_congr rfl
        intro τ _
        apply Finset.sum_congr rfl
        intro j _
        have hc : ((profileSum (pOf S) : ℚ) * (9 - (j : ℚ)) - 9 + cQ.lam) =
            (((profileSum (pOf S) * (9 - j) - 9 : ℤ) : ℚ) + cQ.lam) := by
          push_cast
          ring
        rw [hc]
      _ = _ := hsum
  have hK : (K9 (profileSum (pOf S)) : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 8 -
        (FinalConditional.Phi 9 S.Pleft.card : ℚ) := by
    have hphi := GeneralProfileBands.Phi_closed_form 9 S.Pleft.card (by norm_num)
    unfold K9 NumericalSemigroup.Paper6Corrected.Kq
    rw [hn, hphi]
    push_cast
    ring
  unfold Lin Q9LP.linConst
  rw [hK, hLp, hsumDirect, hn]
  ring

end
end Paper8Q9


namespace Paper8Q9
noncomputable section

/-- The finite-LP vector is feasible at every cell containing `rho/m`. -/
theorem q9Feasible_xNat {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {c : Cell} (hc : c ∈ cells44) {α : ℚ}
    (hcont : CellContains c α) (hα : α = Q9LP.alphaQ S)
    (hn3 : 3 ≤ S.Pleft.card) (hn8 : S.Pleft.card ≤ 8) :
    Q9Feasible (pOf S) c (xNat S (pOf S) c) := by
  refine ⟨isQ9Profile_pOf_semantic hq hp8 hn3 hn8, ?_, ?_, ?_, ?_⟩
  · intro τ j hnot
    exact xNat_eq_zero_of_not hnot
  · intro τ htype
    exact xNat_cap hq hp8 hc hcont hα τ htype
  · intro r hr
    exact xNat_rsum hq hp8 hc hcont hα hr
  · intro r hr w hw
    exact xNat_macaulay hq hp8 hc hcont hα hr hw

end
end Paper8Q9


namespace Paper8Q9
noncomputable section

/-- The exact finite-LP objective is bounded by `W_0-Phi_9`. -/
theorem lin_le_W0_sub_Phi_xNat {S : NS} (hq : S.q = 9) (hp8 : S.p 8 = 0)
    {c : Cell} (hc : c ∈ cells44) (hcont : CellContains c (Q9LP.alphaQ S)) :
    Lin (pOf S) c (xNat S (pOf S) c) ≤
      ((S.W0 - Phi9 S.Pleft.card : ℤ) : ℚ) := by
  rw [lin_eq_linConst_add_primalObj hq hp8 hc hcont rfl]
  exact Q9LP.lp_objective_bound hq hp8 (rounding_le_rho_cell hq hp8 hc hcont)

/-- Unconditional semantic data supplied to the finite depth-nine certificate. -/
def Q9SemanticFeasibility : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    ∃ c ∈ cells44, ∃ x : Tau → ℕ → ℕ,
      Q9Feasible (pOf S) c x ∧
      Lin (pOf S) c x ≤ ((S.W0 - Phi9 S.Pleft.card : ℤ) : ℚ)

/-- Every small depth-nine semigroup has a concrete feasible cell point. -/
theorem q9SemanticFeasibility : Q9SemanticFeasibility := by
  intro S hq hp8 hn3 hn8
  obtain ⟨c, hc, hcont⟩ := exists_cell_cells44_div S.rho S.mult S.mult_pos S.rho_lt_mult
  have hcont' : CellContains c (Q9LP.alphaQ S) := by
    simpa [Q9LP.alphaQ] using hcont
  exact ⟨c, hc, xNat S (pOf S) c,
    q9Feasible_xNat hq hp8 hc hcont' rfl hn3 hn8,
    lin_le_W0_sub_Phi_xNat hq hp8 hc hcont'⟩

/-- Strict-certificate form of the semantic reduction. -/
def Q9SemanticReduction : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    B9 S.Pleft.card ≤ S.W0

/-- The finite strict certificate implies the corrected bound semantically. -/
theorem q9SemanticReduction (hcert : Q9LPCertificate) : Q9SemanticReduction := by
  intro S hq hp8 hn3 hn8
  obtain ⟨c, hc, x, hfeas, hlin⟩ := q9SemanticFeasibility S hq hp8 hn3 hn8
  have hp : IsQ9Profile (pOf S) := isQ9Profile_pOf_semantic hq hp8 hn3 hn8
  have hc' := hcert (pOf S) hp c hc x hfeas
  unfold LinB at hc'
  rw [profileSum_pOf hq hp8] at hc'
  have hgt : (-1 : ℚ) < ((S.W0 - B9 S.Pleft.card : ℤ) : ℚ) := by
    push_cast at hlin ⊢
    linarith
  have hn := RationalLP.int_nonneg_of_gt_neg_one hgt
  omega

/-- Margin-carrying form used by the top-layer propagation argument. -/
def Q9MarginSemanticReduction : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    (B9 S.Pleft.card : ℚ) + margin S.Pleft.card ≤ (S.W0 : ℚ)

/-- The exact finite margins bound `W_0-B_9` from below. -/
theorem q9MarginSemanticReduction (hcert : Q9MarginCertificate) :
    Q9MarginSemanticReduction := by
  intro S hq hp8 hn3 hn8
  obtain ⟨c, hc, x, hfeas, hlin⟩ := q9SemanticFeasibility S hq hp8 hn3 hn8
  have hp : IsQ9Profile (pOf S) := isQ9Profile_pOf_semantic hq hp8 hn3 hn8
  have hc' := hcert (pOf S) hp c hc x hfeas
  unfold LinB at hc'
  rw [profileSum_pOf hq hp8] at hc'
  push_cast at hlin
  linarith

end
end Paper8Q9
