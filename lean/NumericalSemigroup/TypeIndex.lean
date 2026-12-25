import NumericalSemigroup.TypeSurvival

/-!
# Canonical type index and type-fiber partition of the strata

For a depth-six semigroup `S` and a cell index `i`, this file defines the
canonical type index `typeIndexOf` (choosing one rich type with a given
`(r,c1,c2,c3,c4)` key) and the type fibers
`cellFiber S i t j ⊆ gStratum S Pleft j (info.r t)`.
It proves that for `2 ≤ j ≤ 6` and `2 ≤ r ≤ 6`, the fibers with
`info.r = r` partition `gStratum S Pleft j r`.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

attribute [local irreducible] richTypes rawRich

/-! ## Basic facts about `countVectors` and rich types -/

lemma mem_countVectors_bounds {r c1 c2 c3 c4 : Nat}
    (h : (r, c1, c2, c3, c4) ∈ countVectors) :
    2 ≤ r ∧ r ≤ 6 ∧ c1 + c2 + c3 + c4 = r := by
  have hall : countVectors.all (fun x =>
      match x with
      | (r', c1', c2', c3', c4') =>
          decide (2 ≤ r' ∧ r' ≤ 6 ∧ c1' + c2' + c3' + c4' = r')) = true := by
    decide
  rw [List.all_eq_true] at hall
  have := hall (r, c1, c2, c3, c4) h
  simpa using this

lemma mem_countVectors_sum {r c1 c2 c3 c4 : Nat}
    (h : (r, c1, c2, c3, c4) ∈ countVectors) :
    c1 + c2 + c3 + c4 = r := (mem_countVectors_bounds h).2.2

/-- Key of a rich type: its exact length and level count vector. -/
def keyOfRich (RT : RichType) : Nat × Nat × Nat × Nat × Nat :=
  (RT.raw.r, RT.raw.c1, RT.raw.c2, RT.raw.c3, RT.raw.c4)

/-- Key of a stratum element via its chosen multiset representation. -/
def keyOfX (S : NS) (r x : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let v := levelCounts S (repSym S r x)
  (r, v.1, v.2.1, v.2.2.1, v.2.2.2)

lemma keyOfX_components {S : NS} {r x : Nat} {RT : RichType}
    (h : keyOfRich RT = keyOfX S r x) :
    RT.raw.r = r ∧
    RT.raw.c1 = (levelCounts S (repSym S r x)).1 ∧
    RT.raw.c2 = (levelCounts S (repSym S r x)).2.1 ∧
    RT.raw.c3 = (levelCounts S (repSym S r x)).2.2.1 ∧
    RT.raw.c4 = (levelCounts S (repSym S r x)).2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [keyOfRich, keyOfX] using congrArg Prod.fst h
  · simpa [keyOfRich, keyOfX] using congrArg (fun p => p.2.1) h
  · simpa [keyOfRich, keyOfX] using congrArg (fun p => p.2.2.1) h
  · simpa [keyOfRich, keyOfX] using congrArg (fun p => p.2.2.2.1) h
  · simpa [keyOfRich, keyOfX] using congrArg (fun p => p.2.2.2.2) h

lemma mem_richTypes_iff {p : List Nat} {c : Cell} {RT : RichType} :
    RT ∈ richTypes p c ↔
      RT.raw ∈ rawRich p ∧
      finishType c RT.raw.r RT.raw.S RT.raw.n1 RT.raw.cap = some RT.info := by
  rcases RT with ⟨R0, info0⟩
  unfold richTypes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨R, hR, hopt⟩
    cases hft : finishType c R.r R.S R.n1 R.cap with
    | none => simp [hft] at hopt
    | some info =>
        simp only [hft, Option.some.injEq] at hopt
        cases hopt
        exact ⟨hR, hft⟩
  · rintro ⟨hR, hfin⟩
    refine ⟨R0, hR, ?_⟩
    simp only [hfin]

lemma richType_info_r_cap {p : List Nat} {c : Cell} {RT : RichType}
    (h : RT ∈ richTypes p c) :
    RT.info.r = RT.raw.r ∧ RT.info.cap = RT.raw.cap := by
  rw [mem_richTypes_iff] at h
  have hfin := h.2
  unfold finishType at hfin
  dsimp only at hfin
  split_ifs at hfin with h1 h2
  all_goals
    simp only [Option.some.injEq] at hfin
    rw [← hfin]
    exact ⟨rfl, rfl⟩

lemma richType_r_ge_two {p : List Nat} {c : Cell} {RT : RichType}
    (h : RT ∈ richTypes p c) : 2 ≤ RT.raw.r ∧ RT.raw.r ≤ 6 := by
  rw [mem_richTypes_iff] at h
  have hmem := h.1
  rw [mem_rawRich_iff] at hmem
  have hb := mem_countVectors_bounds hmem.1
  exact ⟨hb.1, hb.2.1⟩

/-! ## Canonical type index -/

/-- Canonical type index: a chosen surviving rich type with key `k`, if
one exists. -/
noncomputable def typeIndexOf (p : List Nat) (c : Cell)
    (k : Nat × Nat × Nat × Nat × Nat) : Option (Fin (Tnum p c)) :=
  if h : ∃ t : Fin (Tnum p c), keyOfRich ((richTypes p c).get t) = k
  then some (Classical.choose h) else none

lemma typeIndexOf_some_key {p : List Nat} {c : Cell}
    {k : Nat × Nat × Nat × Nat × Nat} {t : Fin (Tnum p c)}
    (h : typeIndexOf p c k = some t) :
    keyOfRich ((richTypes p c).get t) = k := by
  classical
  unfold typeIndexOf at h
  by_cases hx : ∃ t : Fin (Tnum p c), keyOfRich ((richTypes p c).get t) = k
  · rw [dite_eq_left hx] at h
    simp only [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hx
  · rw [dite_eq_right hx] at h
    simp at h

lemma typeIndexOf_isSome {p : List Nat} {c : Cell}
    {k : Nat × Nat × Nat × Nat × Nat}
    (h : ∃ t : Fin (Tnum p c), keyOfRich ((richTypes p c).get t) = k) :
    ∃ t : Fin (Tnum p c), typeIndexOf p c k = some t := by
  classical
  unfold typeIndexOf
  rw [dite_eq_left h]
  exact ⟨Classical.choose h, rfl⟩

/-! ## Existence of a matching rich type for a stratum element -/

lemma get_richTypes_mem {p : List Nat} {c : Cell} (t : Fin (Tnum p c)) :
    (richTypes p c).get t ∈ richTypes p c :=
  List.get_mem _ _

lemma get_richTypes_eq_getElem {p : List Nat} {c : Cell} (t : Fin (Tnum p c)) :
    (richTypes p c).get t = (richTypes p c)[t.val]'(by simpa [Tnum] using t.isLt) :=
  List.get_eq_getElem

lemma exists_richType_of_mem_gStratum {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j r x : Nat} (hi : i < 20) (hj2 : 2 ≤ j) (hj6 : j ≤ 6)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (hx : x ∈ gStratum S S.Pleft j r)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    ∃ t : Fin (Tnum (prof S) (cellAt i)),
      keyOfRich ((richTypes (prof S) (cellAt i)).get t) = keyOfX S r x ∧
      (RInfo (prof S) (cellAt i) t).lo ≤ j ∧
      j ≤ (RInfo (prof S) (cellAt i) t).hi := by
  have hsurv := finishType_survives hq hp5 hi hj2 hj6 hr2 hr6 hx hcell
  dsimp only at hsurv
  rcases hsurv with ⟨hmemR, info, hfin, hr', hlo, hhi, _⟩
  -- construct RT and show it belongs to richTypes
  let R : Rich := ⟨r, tauSum (levelCounts S (repSym S r x)),
    (levelCounts S (repSym S r x)).1,
    cvCap (prof S) (levelCounts S (repSym S r x)).1
      (levelCounts S (repSym S r x)).2.1
      (levelCounts S (repSym S r x)).2.2.1
      (levelCounts S (repSym S r x)).2.2.2,
    (levelCounts S (repSym S r x)).1,
    (levelCounts S (repSym S r x)).2.1,
    (levelCounts S (repSym S r x)).2.2.1,
    (levelCounts S (repSym S r x)).2.2.2⟩
  let RT : RichType := ⟨R, info⟩
  have hRT : RT ∈ richTypes (prof S) (cellAt i) := by
    rw [mem_richTypes_iff]
    exact ⟨hmemR, hfin⟩
  rw [List.mem_iff_getElem] at hRT
  rcases hRT with ⟨i0, hi0, hget⟩
  let t : Fin (Tnum (prof S) (cellAt i)) := ⟨i0, by simpa [Tnum] using hi0⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · simp only [keyOfRich]
    rw [get_richTypes_eq_getElem]
    simp only [t, hget, RT, R, keyOfX]
  · dsimp only [RInfo, RType]
    rw [get_richTypes_eq_getElem]
    simp only [t, hget, RT]
    exact hlo
  · dsimp only [RInfo, RType]
    rw [get_richTypes_eq_getElem]
    simp only [t, hget, RT]
    exact hhi

/-! ## Type fibers and their partition of the strata -/

/-- The fiber of type `t` at level `j`: stratum elements whose chosen
multiset key is `keyOfRich t`. -/
def cellFiber (S : NS) (i : Nat)
    (t : Fin (Tnum (prof S) (cellAt i))) (j : Nat) : Finset Nat :=
  (gStratum S S.Pleft j (RInfo (prof S) (cellAt i) t).r).filter
    (fun x => typeIndexOf (prof S) (cellAt i)
      (keyOfX S (RInfo (prof S) (cellAt i) t).r x) = some t)

lemma mem_cellFiber {S : NS} {i j : Nat}
    {t : Fin (Tnum (prof S) (cellAt i))} {x : Nat} :
    x ∈ cellFiber S i t j ↔
      x ∈ gStratum S S.Pleft j (RInfo (prof S) (cellAt i) t).r ∧
      typeIndexOf (prof S) (cellAt i)
        (keyOfX S (RInfo (prof S) (cellAt i) t).r x) = some t := by
  unfold cellFiber
  exact Finset.mem_filter

lemma cellFiber_key_eq {S : NS} {i j : Nat}
    {t : Fin (Tnum (prof S) (cellAt i))} {x : Nat}
    (hx : x ∈ cellFiber S i t j) :
    keyOfX S (RInfo (prof S) (cellAt i) t).r x =
      keyOfRich ((richTypes (prof S) (cellAt i)).get t) := by
  have h := (mem_cellFiber.mp hx).2
  exact (typeIndexOf_some_key h).symm

lemma cellFiber_empty_of_j_lt_two {S : NS} {i j r : Nat}
    (t : Fin (Tnum (prof S) (cellAt i))) (hlo : (RInfo (prof S) (cellAt i) t).r = r)
    (hj : j < 2) (hr2 : 2 ≤ r) :
    cellFiber S i t j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxs := (mem_cellFiber.mp hx).1
  have hlo' : r ≤ j := by
    rw [hlo] at hxs
    exact stratum_r_le_level hxs
  omega

lemma cellFiber_subset_valid {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j : Nat} {t : Fin (Tnum (prof S) (cellAt i))}
    (hi : i < 20) (hj2 : 2 ≤ j) (hj6 : j ≤ 6)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (x : Nat) (hx : x ∈ cellFiber S i t j) :
    valid (prof S) (cellAt i) (t, ⟨j, by omega⟩) := by
  have hx' := mem_cellFiber.mp hx
  have hxs := hx'.1
  have hidx := hx'.2
  have hkey := typeIndexOf_some_key hidx
  have hRTmem := get_richTypes_mem t
  have hfin := (mem_richTypes_iff.mp hRTmem).2
  have hrc := richType_info_r_cap hRTmem
  have hrg := richType_r_ge_two hRTmem
  have hxs' : x ∈ gStratum S S.Pleft j
      ((richTypes (prof S) (cellAt i)).get t).raw.r := hrc.1 ▸ hxs
  have hsurv := finishType_survives hq hp5 hi hj2 hj6 hrg.1 hrg.2 hxs' hcell
  dsimp only at hsurv
  rcases hsurv with ⟨_, info', hfin', _, hlo', hhi', _⟩
  -- compare the `finishType` arguments using the raw fields and the key
  have hkey_raw : keyOfRich ((richTypes (prof S) (cellAt i)).get t) =
      keyOfX S ((richTypes (prof S) (cellAt i)).get t).raw.r x := by
    have hrinfo : (RInfo (prof S) (cellAt i) t).r =
        ((richTypes (prof S) (cellAt i)).get t).raw.r := hrc.1
    rw [hrinfo] at hkey
    exact hkey
  have hcomp := keyOfX_components hkey_raw
  rcases hcomp with ⟨hr1, hc1, hc2, hc3, hc4⟩
  have hmemR := (mem_richTypes_iff.mp hRTmem).1
  rw [mem_rawRich_iff] at hmemR
  rcases hmemR with ⟨_, hcapR, hSR, hn1R, _⟩
  have hSR' : ((richTypes (prof S) (cellAt i)).get t).raw.S =
      tauSum (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)) := by
    rw [hSR, hc1, hc2, hc3, hc4]
    simp [tauSum]
  have hn1R' : ((richTypes (prof S) (cellAt i)).get t).raw.n1 =
      (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).1 := by
    rw [hn1R, hc1]
  have hcapR' : ((richTypes (prof S) (cellAt i)).get t).raw.cap =
      cvCap (prof S)
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).1
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).2.1
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).2.2.1
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).2.2.2 := by
    rw [hcapR, hc1, hc2, hc3, hc4]
  have hfin_same : finishType (cellAt i)
      ((richTypes (prof S) (cellAt i)).get t).raw.r
      (tauSum (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)))
      (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).1
      (cvCap (prof S)
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).1
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).2.1
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).2.2.1
        (levelCounts S (repSym S ((richTypes (prof S) (cellAt i)).get t).raw.r x)).2.2.2) =
      some ((richTypes (prof S) (cellAt i)).get t).info := by
    rw [← hcapR', ← hn1R', ← hSR']
    exact hfin
  have hinfo_eq : info' = ((richTypes (prof S) (cellAt i)).get t).info := by
    have hcomp' : some info' = some ((richTypes (prof S) (cellAt i)).get t).info := by
      rw [← hfin', hfin_same]
    exact Option.some.inj hcomp'
  constructor
  · show (RInfo (prof S) (cellAt i) t).lo ≤ j
    rw [show RInfo (prof S) (cellAt i) t =
      ((richTypes (prof S) (cellAt i)).get t).info from rfl, ← hinfo_eq]
    exact hlo'
  · show j ≤ (RInfo (prof S) (cellAt i) t).hi
    rw [show RInfo (prof S) (cellAt i) t =
      ((richTypes (prof S) (cellAt i)).get t).info from rfl, ← hinfo_eq]
    exact hhi'

lemma mem_cellFiber_of_mem_gStratum {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j r x : Nat} (hi : i < 20) (hj2 : 2 ≤ j) (hj6 : j ≤ 6)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (hx : x ∈ gStratum S S.Pleft j r)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    ∃ t : Fin (Tnum (prof S) (cellAt i)),
      (RInfo (prof S) (cellAt i) t).r = r ∧ x ∈ cellFiber S i t j := by
  obtain ⟨t0, hkey0, hlo, hhi⟩ :=
    exists_richType_of_mem_gStratum hq hp5 hi hj2 hj6 hr2 hr6 hx hcell
  obtain ⟨t', hidx'⟩ := typeIndexOf_isSome ⟨t0, hkey0⟩
  have hkey' := typeIndexOf_some_key hidx'
  have hrawr' : ((richTypes (prof S) (cellAt i)).get t').raw.r = r := by
    have h := congrArg Prod.fst hkey'
    simpa [keyOfRich, keyOfX] using h
  have hRT' := get_richTypes_mem t'
  have hrc' := richType_info_r_cap hRT'
  have hinfo_r' : (RInfo (prof S) (cellAt i) t').r = r :=
    hrc'.1.trans hrawr'
  refine ⟨t', hinfo_r', ?_⟩
  rw [mem_cellFiber]
  refine ⟨?_, ?_⟩
  · show x ∈ gStratum S S.Pleft j (RInfo (prof S) (cellAt i) t').r
    rw [hinfo_r']
    exact hx
  · show typeIndexOf (prof S) (cellAt i)
        (keyOfX S (RInfo (prof S) (cellAt i) t').r x) = some t'
    rw [hinfo_r']
    exact hidx'

lemma cellFiber_disjoint {S : NS} {i j : Nat}
    {t t' : Fin (Tnum (prof S) (cellAt i))} (h : t ≠ t') :
    Disjoint (cellFiber S i t j) (cellFiber S i t' j) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have hmemt := mem_cellFiber.mp hx
  have hmemt' := mem_cellFiber.mp hx'
  by_cases hr : (RInfo (prof S) (cellAt i) t).r =
      (RInfo (prof S) (cellAt i) t').r
  · have hk1 : typeIndexOf (prof S) (cellAt i)
        (keyOfX S (RInfo (prof S) (cellAt i) t).r x) = some t := hmemt.2
    have hk2 : typeIndexOf (prof S) (cellAt i)
        (keyOfX S (RInfo (prof S) (cellAt i) t).r x) = some t' := by
      rw [hr]
      exact hmemt'.2
    have heq := Option.some.inj (hk1.symm.trans hk2)
    exact h heq
  · rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact (Finset.disjoint_left.mp (gStratum_disjoint_r (S := S) (A := S.Pleft)
        (j := j) hlt)) hmemt.1 hmemt'.1
    · exact (Finset.disjoint_left.mp (gStratum_disjoint_r (S := S) (A := S.Pleft)
        (j := j) hgt)) hmemt'.1 hmemt.1

lemma sum_cellFiber_filter_eq_gbeta {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j r : Nat} (hi : i < 20) (hj2 : 2 ≤ j) (hj6 : j ≤ 6)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    (∑ t : Fin (Tnum (prof S) (cellAt i)),
        if (RInfo (prof S) (cellAt i) t).r = r
        then (cellFiber S i t j).card else 0)
      = (gStratum S S.Pleft j r).card := by
  let sfilt : Finset (Fin (Tnum (prof S) (cellAt i))) :=
    Finset.univ.filter (fun t => (RInfo (prof S) (cellAt i) t).r = r)
  have hsum : (∑ t : Fin (Tnum (prof S) (cellAt i)),
        if (RInfo (prof S) (cellAt i) t).r = r
        then (cellFiber S i t j).card else 0)
      = ∑ t ∈ sfilt, (cellFiber S i t j).card := by
    rw [Finset.sum_filter]
  have hdisj : (↑sfilt : Set (Fin (Tnum (prof S) (cellAt i)))).PairwiseDisjoint
      (fun t => cellFiber S i t j) := by
    intro a ha b hb hab
    exact cellFiber_disjoint hab
  have hbi : sfilt.biUnion (fun t => cellFiber S i t j) = gStratum S S.Pleft j r := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
      have htr : (RInfo (prof S) (cellAt i) t).r = r := (Finset.mem_filter.mp ht).2
      have hxs := (mem_cellFiber.mp hxt).1
      rwa [htr] at hxs
    · intro hx
      obtain ⟨t, htr, hxt⟩ :=
        mem_cellFiber_of_mem_gStratum hq hp5 hi hj2 hj6 hr2 hr6 hx hcell
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, hxt⟩
  rw [hsum, ← Finset.card_biUnion hdisj, hbi]

lemma sum_cellFiber_all_eq_Dlevel {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j : Nat} (hi : i < 20) (hj2 : 2 ≤ j) (hj6 : j ≤ 6)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    (∑ t : Fin (Tnum (prof S) (cellAt i)), (cellFiber S i t j).card)
      = Dlevel S j := by
  have hdisj_t : (↑(Finset.univ : Finset (Fin (Tnum (prof S) (cellAt i)))) :
      Set (Fin (Tnum (prof S) (cellAt i)))).PairwiseDisjoint
      (fun t => cellFiber S i t j) := by
    intro a ha b hb hab
    exact cellFiber_disjoint hab
  have hdisj_r : (↑(Finset.Icc 2 6 : Finset Nat) : Set Nat).PairwiseDisjoint
      (fun r => gStratum S S.Pleft j r) := by
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact gStratum_disjoint_r hlt
    · exact (gStratum_disjoint_r hgt).symm
  have hbi_t : (Finset.univ : Finset (Fin (Tnum (prof S) (cellAt i)))).biUnion
      (fun t => cellFiber S i t j) =
      (Finset.Icc 2 6 : Finset Nat).biUnion (fun r => gStratum S S.Pleft j r) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
      have hx' := mem_cellFiber.mp hxt
      have hrg := richType_r_ge_two (get_richTypes_mem t)
      have hrc := richType_info_r_cap (get_richTypes_mem t)
      have hrg_info : 2 ≤ (RInfo (prof S) (cellAt i) t).r ∧
          (RInfo (prof S) (cellAt i) t).r ≤ 6 := by
        dsimp only [RInfo, RType]
        rw [hrc.1]
        exact hrg
      exact Finset.mem_biUnion.mpr
        ⟨(RInfo (prof S) (cellAt i) t).r, Finset.mem_Icc.mpr hrg_info, hx'.1⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
      have hr' := Finset.mem_Icc.mp hr
      obtain ⟨t, htr, hxt⟩ :=
        mem_cellFiber_of_mem_gStratum hq hp5 hi hj2 hj6 hr'.1 hr'.2 hxr hcell
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hxt⟩
  have hsum_eq : (∑ t : Fin (Tnum (prof S) (cellAt i)), (cellFiber S i t j).card)
      = ∑ r ∈ Finset.Icc 2 6, (gStratum S S.Pleft j r).card := by
    rw [← Finset.card_biUnion hdisj_t, hbi_t, Finset.card_biUnion hdisj_r]
  rw [hsum_eq]
  unfold Dlevel gbeta
  -- compare sums over r ∈ Icc 2 6 and r ∈ Icc 2 j (terms r > j vanish)
  symm
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc le_rfl (by omega)
  · intro r hr6 hrnj
    have hrle : j < r := by
      simp only [Finset.mem_Icc] at hr6 hrnj
      omega
    have hempty : gStratum S S.Pleft j r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := stratum_r_le_level hx
      omega
    simp [gbeta, hempty]

end
end Q6LP
