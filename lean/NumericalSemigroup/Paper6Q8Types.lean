import NumericalSemigroup.Paper6Q8Cells

/-!
# Multiset types, exact-length strata and the semigroup primal vector at `q = 8`

This module implements the `q = 8`, `p_7 = 0` multiset-type layer for
Paper 6, Lemma `lem:q8lp`.  It defines:
* count vectors `Idx = Fin 6 -> Fin 9` of total size `2 <= r <= 8`
  (`TypeIdx`), their length `rOf`, level sum `sumLev`, level-1 count
  `n1Of`, and multiplicity capacity `capOf`;
* the set `B = Pleft \ {m}` (`Bset8`) and its level slices `Ble`;
* symmetric-power counts `symCount`, the canonical type map `idxOfSym`,
  the type capacity bound `cap_card_le`, and the canonical representative
  `repSym` of an exact-length sum;
* the exact-length level strata `stratumType S τ j` and counts
  `xOf S τ j` for `2 <= j <= 8`.

All arithmetic is exact (`Nat`/`ℚ`); no `native_decide` or extra axioms.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q8LP

noncomputable section

/-! ## Count vectors and types -/

/-- A count vector over the six left levels `1,...,6`, each count at most
`8` (stored in `Fin 9`). -/
abbrev Idx := Fin 6 → Fin 9

/-- Total multiplicity of a count vector. -/
def idxSum (i : Idx) : Nat := ∑ u : Fin 6, (i u : Nat)

/-- A valid type has total multiplicity between `2` and `8`. -/
def ValidIdx (i : Idx) : Prop := idxSum i ∈ (Finset.Icc 2 8 : Finset Nat)

/-- The finite type of multiset types used in the `q = 8` relaxation. -/
abbrev TypeIdx := {i : Idx // ValidIdx i}

instance typeIdxDecEq : DecidableEq TypeIdx := by
  classical exact inferInstance

instance typeIdxFintype : Fintype TypeIdx := by
  classical exact Subtype.fintype _

/-- Multiplicity of level `u` in type `τ`. -/
def cnt (τ : TypeIdx) (u : Fin 6) : Nat := (τ.1 u : Nat)

/-- Exact length (total size) of a type. -/
def rOf (τ : TypeIdx) : Nat := idxSum τ.1

/-- Sum of the six level indices of a type. -/
def sumLev (τ : TypeIdx) : Nat := ∑ u : Fin 6, (u.1 + 1) * cnt τ u

/-- Number of level-1 entries of a type. -/
def n1Of (τ : TypeIdx) : Nat := cnt τ 0

/-- `2 <= rOf τ <= 8`. -/
lemma rOf_mem (τ : TypeIdx) : rOf τ ∈ (Finset.Icc 2 8 : Finset Nat) := τ.2

/-- Every type has length at least two. -/
lemma rOf_ge_two (τ : TypeIdx) : 2 ≤ rOf τ := (Finset.mem_Icc.mp τ.2).1

/-- Every type has length at most eight. -/
lemma rOf_le_eight (τ : TypeIdx) : rOf τ ≤ 8 := (Finset.mem_Icc.mp τ.2).2

/-- The total count equals the sum of the multiplicities. -/
lemma idxSum_cnt (τ : TypeIdx) : (∑ u : Fin 6, cnt τ u) = rOf τ := rfl

/-- Explicit six-term expansion of `rOf`. -/
lemma rOf_eq (τ : TypeIdx) :
    rOf τ = cnt τ 0 + cnt τ 1 + cnt τ 2 + cnt τ 3 + cnt τ 4 + cnt τ 5 := by
  unfold rOf idxSum
  rw [Fin.sum_univ_six]
  simp [cnt]

/-- Explicit six-term expansion of `sumLev`. -/
lemma sumLev_eq (τ : TypeIdx) :
    sumLev τ = cnt τ 0 + 2 * cnt τ 1 + 3 * cnt τ 2 +
      4 * cnt τ 3 + 5 * cnt τ 4 + 6 * cnt τ 5 := by
  unfold sumLev
  rw [Fin.sum_univ_six]
  norm_num

/-- The sum of levels is at least the total count. -/
lemma sumLev_ge_rOf (τ : TypeIdx) : rOf τ ≤ sumLev τ := by
  rw [rOf_eq, sumLev_eq]
  omega

/-- The excess `sumLev - rOf` is the sum of `u * cnt τ u`. -/
lemma sumLev_eq_rOf_add (τ : TypeIdx) :
    sumLev τ = rOf τ + ∑ u : Fin 6, (u.1 : Nat) * cnt τ u := by
  -- Expand the sum of level indices explicitly.
  have h : (∑ u : Fin 6, (u.1 : Nat) * cnt τ u) =
      0 * cnt τ 0 + 1 * cnt τ 1 + 2 * cnt τ 2 + 3 * cnt τ 3 +
        4 * cnt τ 4 + 5 * cnt τ 5 := by
    rw [Fin.sum_univ_six]
    norm_num
  rw [sumLev_eq, rOf_eq, h]
  omega

/-- The number of non-level-1 entries equals `rOf - n1Of`. -/
lemma rOf_sub_n1Of (τ : TypeIdx) :
    rOf τ - n1Of τ = cnt τ 1 + cnt τ 2 + cnt τ 3 + cnt τ 4 + cnt τ 5 := by
  -- Expand both sides into explicit sums of the six counts.
  rw [rOf_eq]
  unfold n1Of
  omega

/-- The excess `sumLev - rOf` dominates the number of non-level-1 entries. -/
lemma rOf_sub_n1Of_le_sumLev_sub_rOf (τ : TypeIdx) :
    rOf τ - n1Of τ ≤ sumLev τ - rOf τ := by
  -- Rewrite with explicit sums and compare termwise.
  rw [rOf_sub_n1Of, sumLev_eq_rOf_add]
  have hsum : (∑ u : Fin 6, (u.1 : Nat) * cnt τ u) =
      0 * cnt τ 0 + 1 * cnt τ 1 + 2 * cnt τ 2 + 3 * cnt τ 3 +
        4 * cnt τ 4 + 5 * cnt τ 5 := by
    rw [Fin.sum_univ_six]
    norm_num
  rw [hsum, rOf_eq]
  omega

/-! ## Level capacity functions from the profile -/

/-- The cardinality `b_u` of `B = Pleft \ {m}` in level `u+1`:
`b_1 = p_1 - 1`, `b_u = p_u` for `u >= 2`. -/
def bOf (S : NS) (u : Fin 6) : Nat :=
  if u.1 = 0 then S.p 1 - 1 else S.p (u.1 + 1)

/-- The multiplicity capacity `capOf S τ = ∏_u C(b_u + cnt τ u - 1, cnt τ u)`. -/
def capOf (S : NS) (τ : TypeIdx) : Nat :=
  ∏ u : Fin 6, Nat.choose (bOf S u + cnt τ u - 1) (cnt τ u)

/-- The set `B = Pleft \ {m}` of (n-1) nonzero left primitives. -/
def Bset8 (S : NS) : Finset Nat := S.Pleft.erase S.mult

/-! ## Basic membership facts for `B` and its level slices -/

/-- Membership characterization of `Bset8`. -/
lemma mem_Bset8 {S : NS} {a : Nat} :
    a ∈ Bset8 S ↔ a ∈ S.Pleft ∧ a ≠ S.mult := by
  unfold Bset8
  rw [Finset.mem_erase]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `m` is a left primitive at depth eight. -/
lemma mult_mem_Pleft8 {S : NS} (hq : S.q = 8) : S.mult ∈ S.Pleft :=
  GeneralProfileBands.mult_mem_Pleft_gen (S := S) (by omega)

/-- Every element of `Pleft` belongs to `S`. -/
lemma Pleft_mem_S8 {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : a ∈ S :=
  ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

/-- Every element of `Pleft` is primitive. -/
lemma Pleft_primitive8 {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1

/-- Every element of `Pleft` lies below the conductor. -/
lemma Pleft_lt_conductor8 {S : NS} {a : Nat} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

/-- Decomposition of `Pleft` into primitive levels `1,...,7`. -/
lemma Pleft_eq_biUnion_Plevel8 (S : NS) (hq : S.q = 8) :
    S.Pleft = (Finset.Icc 1 7).biUnion S.Plevel := by
  have h := GeneralProfileBands.Pleft_eq_biUnion_Plevel_gen S (by omega : 2 ≤ S.q)
  simpa [hq] using h

/-- Level slice of `Bset8` at level `j`. -/
def BleJ (S : NS) (j : Nat) : Finset Nat := by
  classical
  exact (Bset8 S).filter (fun a => S.inLevel j a)

/-- Level slice of `Bset8` at the level corresponding to `u : Fin 6`. -/
def Ble (S : NS) (u : Fin 6) : Finset Nat := BleJ S (u.1 + 1)

/-- Membership in `BleJ`. -/
lemma mem_BleJ {S : NS} {j : Nat} {a : Nat} :
    a ∈ BleJ S j ↔ a ∈ Bset8 S ∧ S.inLevel j a := by
  classical
  unfold BleJ
  rw [Finset.mem_filter]

/-- Membership in `Ble`. -/
lemma mem_Ble {S : NS} {u : Fin 6} {a : Nat} :
    a ∈ Ble S u ↔ a ∈ Bset8 S ∧ S.inLevel (u.1 + 1) a :=
  mem_BleJ

/-- Every element of `Bset8` lies in one of the six level slices. -/
lemma exists_Fin6_ble {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {a : Nat} (ha : a ∈ Bset8 S) : ∃ u : Fin 6, a ∈ Ble S u := by
  classical
  have hP : a ∈ S.Pleft := (mem_Bset8.mp ha).1
  have hmem := (Pleft_eq_biUnion_Plevel8 S hq) ▸ hP
  rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, haj⟩
  have hj' := Finset.mem_Icc.mp hj
  have hj7 : j ≠ 7 := by
    intro h
    subst h
    have hpos : 0 < S.p 7 := by
      simpa [NS.p] using (Finset.card_pos.mpr ⟨a, haj⟩)
    omega
  have hj16 : j ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
  let u : Fin 6 := ⟨j - 1, by omega⟩
  refine ⟨u, ?_⟩
  have hu : u.1 + 1 = j := by dsimp [u]; omega
  unfold Ble BleJ
  rw [hu]
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rw [mem_Bset8]
    refine ⟨hP, ?_⟩
    intro h
    exact (mem_Bset8.mp ha).2 h
  · exact ((S.mem_Plevel).1 haj).2.1

/-- `BleJ` at level `1..6` is `Plevel j` with `m` removed. -/
lemma BleJ_eq_Plevel_erase {S : NS} (hq : S.q = 8) {j : Nat}
    (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    BleJ S j = (S.Plevel j).erase S.mult := by
  classical
  ext x
  constructor
  · intro hx
    unfold BleJ at hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hlev⟩
    rcases mem_Bset8.mp hxB with ⟨hxP, hxne⟩
    have hprim := Pleft_primitive8 hxP
    have hxS := Pleft_mem_S8 hxP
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
    rw [mem_Bset8]
    exact ⟨(S.mem_Pleft).2 ⟨hprimMem, hxltc⟩, hxne⟩

/-- The cardinality of each level slice `Ble S u` is `bOf S u`. -/
lemma Ble_card {S : NS} (hq : S.q = 8) (u : Fin 6) :
    (Ble S u).card = bOf S u := by
  classical
  have hu1 : 1 ≤ u.1 + 1 := by omega
  have hu6 : u.1 + 1 ≤ 6 := by omega
  change (BleJ S (u.1 + 1)).card = bOf S u
  rw [BleJ_eq_Plevel_erase hq hu1 hu6]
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
  · -- Levels 2..6: `m` is not in `Plevel j`.
    have hu : u.1 + 1 ≥ 2 := by omega
    have hne : S.mult ∉ S.Plevel (u.1 + 1) := by
      intro hm
      have hlev := ((S.mem_Plevel).1 hm).2.1
      exact (by omega : u.1 + 1 ≠ 1) (Section5.inLevel_unique hlev hlevelm)
    rw [Finset.erase_eq_of_notMem hne]
    have hnot0 : ¬ (u.1 = 0) := hu0
    simp only [hnot0, ite_false]
    rfl

/-- Restrict a multiset of `Bset8` elements to one level slice. -/
def levelFilter (S : NS) (u : Fin 6) (M : Multiset Nat) : Multiset Nat := by
  classical
  exact Multiset.filter (fun a => S.inLevel (u.1 + 1) a) M

/-- Membership in `levelFilter`. -/
lemma mem_levelFilter {S : NS} {u : Fin 6} {M : Multiset Nat} {a : Nat} :
    a ∈ levelFilter S u M ↔ a ∈ M ∧ S.inLevel (u.1 + 1) a := by
  classical
  unfold levelFilter
  rw [Multiset.mem_filter]

/-- Number of elements of a symmetric power `m` lying in level `u+1`. -/
def symCount (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r) : Nat := by
  classical
  exact Multiset.countP (fun a => S.inLevel (u.1 + 1) a) (m : Multiset Nat)

/-- `symCount` is at most the total size `r`. -/
lemma symCount_le_card (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r) :
    symCount S u m ≤ r := by
  classical
  unfold symCount
  exact (Multiset.countP_le_card _ _).trans_eq m.property

/-- For `r <= 8`, each level count is strictly below `9`. -/
lemma symCount_lt9 (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r) (hr : r ≤ 8) :
    symCount S u m < 9 := by
  have := symCount_le_card S u m
  omega

/-- The count vector of a symmetric power `m`. -/
def idxOfSym (S : NS) {r : Nat} (m : Sym Nat r) : Idx :=
  fun u => if h : symCount S u m < 9 then ⟨symCount S u m, h⟩ else 0

/-- Evaluation of `idxOfSym` when `r <= 8`. -/
lemma idxOfSym_apply (S : NS) {r : Nat} (m : Sym Nat r) (hr : r ≤ 8) (u : Fin 6) :
    (idxOfSym S m u : Nat) = symCount S u m := by
  unfold idxOfSym
  simp [symCount_lt9 S u m hr]

/-- `symCount` as a sum of multiplicities over the level slice. -/
lemma symCount_eq_sum_ble {S : NS} {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset8 S) (u : Fin 6) :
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
lemma sum_symCount_eq {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) {r : Nat}
    (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S) :
    (∑ u : Fin 6, symCount S u m) = r := by
  classical
  simp_rw [symCount_eq_sum_ble m hm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))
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
  have hunion : (Finset.univ : Finset (Fin 6)).biUnion (fun u => Ble S u) = Bset8 S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_biUnion.mp ha with ⟨u, _, hau⟩
      exact (mem_Ble.mp hau).1
    · intro ha
      obtain ⟨u, hu⟩ := exists_Fin6_ble hq hp7 ha
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
  have hsw : (∑ u : Fin 6, ∑ a ∈ Ble S u, Multiset.count a (m : Multiset Nat)) =
      ∑ a ∈ Bset8 S, Multiset.count a (m : Multiset Nat) := by
    rw [← hunion]
    exact (Finset.sum_biUnion hdisj).symm
  rw [hsw]
  have hcard := Multiset.sum_count_eq_card (s := Bset8 S) (m := (m : Multiset Nat)) hm
  rw [hcard]
  exact m.property

/-- Casting a symmetric power between equal sizes preserves its multiset. -/
lemma sym_cast_val {α : Type*} {n m : Nat} (h : n = m) (s : Sym α n) :
    ((h ▸ s : Sym α m) : Multiset α) = (s : Multiset α) := by
  subst h
  rfl

/-- Restrict a multiset of `Bset8` elements to level `u`. -/
def splitMultiset (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset8 S) : Multiset ↥(Ble S u) := by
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
lemma splitMultiset_map_val (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset8 S) :
    Multiset.map Subtype.val (splitMultiset S u m hm) =
      levelFilter S u (m : Multiset Nat) := by
  classical
  unfold splitMultiset levelFilter
  rw [Multiset.map_pmap]
  change Multiset.pmap (fun a (_ : a ∈ Multiset.filter (fun a => S.inLevel (u.1 + 1) a) (m : Multiset Nat)) => a) _ _ = _
  rw [Multiset.pmap_eq_map]
  exact Multiset.map_id _

/-- The cardinality of `splitMultiset` is `symCount`. -/
lemma splitMultiset_card (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset8 S) :
    (splitMultiset S u m hm).card = symCount S u m := by
  classical
  unfold splitMultiset symCount
  rw [Multiset.card_pmap, Multiset.countP_eq_card_filter]

/-- The symmetric power of fixed level counts inside `Ble S u`. -/
def splitSym (S : NS) (u : Fin 6) {r : Nat} (m : Sym Nat r)
    (hm : ∀ a ∈ m, a ∈ Bset8 S) : Sym ↥(Ble S u) (symCount S u m) :=
  ⟨splitMultiset S u m hm, splitMultiset_card S u m hm⟩

/-- The type of a symmetric power of size `r ∈ [2,8]`. -/
def typeOfSym (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {r : Nat} (m : Sym Nat r) (hm : ∀ a ∈ m, a ∈ Bset8 S)
    (hr : r ∈ (Finset.Icc 2 8 : Finset Nat)) : TypeIdx :=
  ⟨idxOfSym S m, by
    rw [ValidIdx, idxSum]
    have hsum1 : (∑ u : Fin 6, (idxOfSym S m u : Nat)) = ∑ u : Fin 6, symCount S u m := by
      apply Finset.sum_congr rfl
      intro u _
      exact idxOfSym_apply S m (Finset.mem_Icc.mp hr).2 u
    have hsum : (∑ u : Fin 6, (idxOfSym S m u : Nat)) = r := by
      rw [hsum1]
      exact sum_symCount_eq hq hp7 m hm
    rw [hsum]
    exact hr⟩

/-- Split a symmetric power whose count vector is fixed by `τ` into one
symmetric power per level slice. -/
def splitSymFixed (S : NS) (τ : TypeIdx) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset8 S) (htype : idxOfSym S m = τ.1)
    (u : Fin 6) : Sym ↥(Ble S u) (cnt τ u) := by
  refine ⟨splitMultiset S u m hm, ?_⟩
  rw [splitMultiset_card]
  have hval : (idxOfSym S m u : Nat) = (τ.1 u : Nat) :=
    congrArg Fin.val (congrFun htype u)
  rw [idxOfSym_apply S m (rOf_le_eight τ) u] at hval
  exact hval

/-- Underlying multiset of `splitSymFixed` is the level filter. -/
lemma splitSymFixed_map_val (S : NS) (τ : TypeIdx) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset8 S) (htype : idxOfSym S m = τ.1) (u : Fin 6) :
    Multiset.map Subtype.val (splitSymFixed S τ m hm htype u : Multiset ↥(Ble S u)) =
      levelFilter S u (m : Multiset Nat) := by
  unfold splitSymFixed
  exact splitMultiset_map_val S u m hm

/-- Injectivity of the level-splitting map on a fixed type. -/
lemma splitSymFixed_injective {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    (τ : TypeIdx) {m m' : Sym Nat (rOf τ)}
    (hm : ∀ a ∈ m, a ∈ Bset8 S) (hm' : ∀ a ∈ m', a ∈ Bset8 S)
    (htype : idxOfSym S m = τ.1) (htype' : idxOfSym S m' = τ.1)
    (h : ∀ u, splitSymFixed S τ m hm htype u = splitSymFixed S τ m' hm' htype' u) :
    m = m' := by
  classical
  -- First show that every level filter agrees.
  have hfilter : ∀ u : Fin 6,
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
    · obtain ⟨u, hu⟩ := exists_Fin6_ble hq hp7 (hm a ha)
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
  ∀ u : Fin 6, Sym ↥(Ble S u) (cnt τ u)

/-- Tuple of level-split symmetric powers attached to a multiset. -/
def tupleOfSym (S : NS) (τ : TypeIdx) (m : Sym Nat (rOf τ))
    (hm : ∀ a ∈ m, a ∈ Bset8 S) (htype : idxOfSym S m = τ.1) : Target S τ :=
  fun u => splitSymFixed S τ m hm htype u

/-- **Type capacity bound.**  The number of admissible multisets of a
fixed type `τ` is at most `capOf S τ`. -/
lemma cap_card_le (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0) (τ : TypeIdx)
    (U : Finset (Sym Nat (rOf τ)))
    (hm : ∀ m ∈ U, ∀ a ∈ m, a ∈ Bset8 S)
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
      exact splitSymFixed_injective hq hp7 τ (hm m hmUm) (hm m' hmUm')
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
never uses `m`; its entries all lie in `Bset8`. -/
lemma repSym_mem_Bset {S : NS} (hq : S.q = 8) {j r x : Nat}
    (hxG : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    ∀ a ∈ repSym S.Pleft (r := r) x, a ∈ Bset8 S := by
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
  rw [mem_Bset8]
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
    exact Pleft_mem_S8 ((Finset.mem_sym_iff.mp hamem) b hb')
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
end Q8LP
