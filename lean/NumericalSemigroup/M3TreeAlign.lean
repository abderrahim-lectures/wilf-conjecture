import NumericalSemigroup.M3MarginGeneric

/-!
# Alignment facts for the support-branch tree certificates
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-! ## Active pairs -/

lemma mem_pairsForR {types : List GeneralProfilesQ7Small.TypeInfo} {r : Nat}
    {x : Nat × Nat} (hx : x ∈ GeneralProfilesQ7Small.pairsForR types r) :
    x.1 = r ∧ ∃ k < 8 - r, x = (r, r + k) := by
  unfold GeneralProfilesQ7Small.pairsForR at hx
  rw [List.mem_filterMap] at hx
  rcases hx with ⟨k, hk, he⟩
  rw [List.mem_range] at hk
  by_cases ha : GeneralProfilesQ7Small.anyTypeAt r (r + k) types = true
  · rw [if_pos ha] at he
    have hxe : (r, r + k) = x := Option.some.inj he
    subst hxe
    exact ⟨rfl, k, hk, rfl⟩
  · rw [if_neg ha] at he
    cases he

lemma pairsForR_nodup (types : List GeneralProfilesQ7Small.TypeInfo) (r : Nat) :
    (GeneralProfilesQ7Small.pairsForR types r).Nodup := by
  unfold GeneralProfilesQ7Small.pairsForR
  apply (List.nodup_range (n := 8 - r)).filterMap
  intro a a' b hb hb'
  rw [Option.mem_def] at hb hb'
  by_cases ha : GeneralProfilesQ7Small.anyTypeAt r (r + a) types = true
  · rw [if_pos ha] at hb
    have hb'x : (r, r + a) = b := Option.some.inj hb
    by_cases ha' : GeneralProfilesQ7Small.anyTypeAt r (r + a') types = true
    · rw [if_pos ha'] at hb'
      have hxe : (r, r + a') = b := Option.some.inj hb'
      rw [← hb'x] at hxe
      injection hxe with _ h2
      omega
    · rw [if_neg ha'] at hb'
      cases hb'
  · rw [if_neg ha] at hb
    cases hb

lemma mem_pairsOf {types : List GeneralProfilesQ7Small.TypeInfo} {x : Nat × Nat}
    (hx : x ∈ GeneralProfilesQ7Small.pairsOf types) :
    ∃ i < 6, ∃ k < 8 - (i + 2), x = (i + 2, i + 2 + k) := by
  unfold GeneralProfilesQ7Small.pairsOf at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, hi, hxi⟩
  rw [List.mem_range] at hi
  rcases mem_pairsForR hxi with ⟨h1, k, hk, hxe⟩
  exact ⟨i, hi, k, hk, hxe⟩

lemma pairsOf_nodup (types : List GeneralProfilesQ7Small.TypeInfo) :
    (GeneralProfilesQ7Small.pairsOf types).Nodup := by
  unfold GeneralProfilesQ7Small.pairsOf
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i hi
    exact pairsForR_nodup types (i + 2)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Function.onFun, List.getElem_range]
    rw [List.disjoint_left]
    intro x hxi hxj
    have h1 := mem_pairsForR hxi
    have h2 := mem_pairsForR hxj
    omega

lemma pairsOf_length_eq (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) :
    (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))).length =
      numPairs [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  rw [pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
  rfl

lemma pairAt_eq_pairs_get (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (k : Fin (numPairs [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)))) :
    pairAt [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).get
        ⟨k.val, by rw [pairsOf_length_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]; exact k.isLt⟩ := by
  unfold pairAt
  set pairs := GeneralProfilesQ7Small.pairsOf
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
  have h := pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hlen := pairsOf_length_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hk : k.val < pairs.length := by
    have := k.isLt
    change k.val < (pairsOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length at this
    rw [← h] at this
    exact this
  have hsem1 : (pairsOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).get k =
      (pairsOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)))[k.val]'(by exact k.isLt) := by
    change (pairsOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).get ⟨k.val, k.isLt⟩ = _
    rw [List.get_eq_getElem]
    rfl
  have hchk1 : pairs.get ⟨k.val, by rw [hlen]; exact k.isLt⟩ =
      pairs[k.val]'(by rw [hlen]; exact k.isLt) := by
    rw [List.get_eq_getElem]
  have hopt1 : (pairsOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)))[k.val]? =
      some ((pairsOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).get k) := by
    rw [hsem1, List.getElem?_eq_getElem k.isLt]
  have hopt2 : pairs[k.val]? = some (pairs.get ⟨k.val, by rw [hlen]; exact k.isLt⟩) := by
    rw [hchk1, List.getElem?_eq_getElem (by rw [hlen]; exact k.isLt)]
  have hL : pairs[k.val]? = (pairsOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)))[k.val]? := h.symm ▸ rfl
  exact Option.some.inj (hopt1.symm.trans (hL.symm.trans hopt2))

/-! ## Stratum list structure -/

lemma varStrataAux_length : ∀ (ps : List (Nat × Nat)) (base : Nat),
    (GeneralProfilesQ7Small.varStrataAux ps base).length = ps.length
  | [], base => rfl
  | (r,j) :: rest, base => by
      unfold GeneralProfilesQ7Small.varStrataAux
      simp [varStrataAux_length rest (base + 1)]

lemma fixedStrata_length_eq (p1 p2 p3 p4 p5 : Nat) :
    (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length =
      (supp [p1,p2,p3,p4,p5]).length := by
  have h := fixedStrata_pairs p1 p2 p3 p4 p5
  have hlen := congrArg List.length h
  simpa [List.length_map] using hlen

lemma strata_length_checker (p1 p2 p3 p4 p5 : Nat)
    (pairs : List (Nat × Nat)) :
    (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).length =
      (supp [p1,p2,p3,p4,p5]).length + pairs.length := by
  unfold GeneralProfilesQ7Small.strataOf
  rw [List.length_append, fixedStrata_length_eq, varStrataAux_length]

lemma strata_length_eq_semantic (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) :
    (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))).length =
      (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
  have h := strataOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hlen := congrArg List.length h
  simpa [List.length_map] using hlen

lemma getStratumD_eq_get : ∀ (l : List GeneralProfilesQ7Small.Stratum) (k : Nat)
    (hk : k < l.length),
    GeneralProfilesQ7Small.getStratumD l k = l.get ⟨k, hk⟩
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => by rfl
  | s :: ss, k + 1, hk => by
      unfold GeneralProfilesQ7Small.getStratumD
      rw [getStratumD_eq_get ss k (by simpa using hk)]
      rfl

lemma strata_get_au_ar_eq (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length) :
    let hsem : i < (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
      rw [← strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]; exact hi
    ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).au =
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).1 ∧
    ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar =
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).2 := by
  intro hsem
  set strata := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
    (GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))) with hstrata
  set sem := strataOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) with hsemdef
  have hmap := strataOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hmap' : sem = strata.map (fun s => (s.au, s.ar)) := by
    rw [hsemdef, hstrata]; exact hmap.symm
  have hsem_lt : i < sem.length := hsem
  have hopt : sem[i]? = some ((strata[i]'(hi)).au, (strata[i]'(hi)).ar) := by
    rw [hmap', List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  have hsem_val : sem[i]'(hsem_lt) = ((strata[i]'(hi)).au, (strata[i]'(hi)).ar) := by
    have h2 := List.getElem?_eq_getElem (l := sem) hsem_lt
    exact Option.some.inj (h2.symm.trans hopt)
  have hstr_get : strata.get ⟨i, hi⟩ = strata[i]'(by exact hi) := by
    rw [List.get_eq_getElem]
  have hsem_get2 : sem.get ⟨i, hsem⟩ = sem[i]'(by exact hsem_lt) := by
    rw [List.get_eq_getElem]
  have hsem_unfold : strataAt [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩ =
      sem.get ⟨i, hsem⟩ := rfl
  rw [hstr_get, hsem_unfold, hsem_get2, hsem_val]
  exact ⟨rfl, rfl⟩

lemma pairsOf_ge_two {types : List GeneralProfilesQ7Small.TypeInfo} {x : Nat × Nat}
    (hx : x ∈ GeneralProfilesQ7Small.pairsOf types) : 2 ≤ x.1 := by
  rcases mem_pairsOf hx with ⟨i, hi, k, hk, rfl⟩
  omega

/-! ## Structural facts about fixed and variable strata -/

lemma fixedStrata_eq_map (p1 p2 p3 p4 p5 : Nat) :
    GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5 =
      (supp [p1,p2,p3,p4,p5]).map
        (fun u => GeneralProfilesQ7Small.Stratum.fixed u (bCount [p1,p2,p3,p4,p5] u)) := by
  unfold GeneralProfilesQ7Small.fixedStrata supp bCount
  by_cases h1 : 0 < p1 - 1 <;> by_cases h2 : 0 < p2 <;>
    by_cases h3 : 0 < p3 <;> by_cases h4 : 0 < p4 <;>
    by_cases h5 : 0 < p5 <;>
    simp [h1, h2, h3, h4, h5]

lemma fixedStrata_get_asize (p1 p2 p3 p4 p5 : Nat) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length) :
    let s := (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).get ⟨i, hi⟩
    s.asize = bCount [p1,p2,p3,p4,p5] s.au ∧ s.ar = 1 := by
  set fs := GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5 with hfs
  set sup := supp [p1,p2,p3,p4,p5] with hsup
  have hfsmap : fs = sup.map (fun u => GeneralProfilesQ7Small.Stratum.fixed u (bCount [p1,p2,p3,p4,p5] u)) := by
    rw [hfs, hsup]; exact fixedStrata_eq_map p1 p2 p3 p4 p5
  have hi' : i < sup.length := by
    have hlen := congrArg List.length hfsmap
    simp only [List.length_map] at hlen
    omega
  have hget : fs.get ⟨i, hi⟩ =
      GeneralProfilesQ7Small.Stratum.fixed (sup[i]'(hi'))
        (bCount [p1,p2,p3,p4,p5] (sup[i]'(hi'))) := by
    rw [List.get_eq_getElem]
    have h1 : fs[i]? = some (fs[i]'(hi)) := List.getElem?_eq_getElem hi
    have h2 : fs[i]? = some (GeneralProfilesQ7Small.Stratum.fixed (sup[i]'(hi'))
        (bCount [p1,p2,p3,p4,p5] (sup[i]'(hi')))) := by
      rw [hfsmap, List.getElem?_map, List.getElem?_eq_getElem hi']
      rfl
    exact Option.some.inj (h1.symm.trans h2)
  rw [hget]
  simp [GeneralProfilesQ7Small.Stratum.asize, GeneralProfilesQ7Small.Stratum.au,
    GeneralProfilesQ7Small.Stratum.ar]

lemma varStrataAux_getElem : ∀ (ps : List (Nat × Nat)) (base k : Nat)
    (hk : k < ps.length),
    (GeneralProfilesQ7Small.varStrataAux ps base)[k]'(by
        rw [varStrataAux_length]; exact hk) =
      GeneralProfilesQ7Small.Stratum.var (ps[k]'(hk)).2 (ps[k]'(hk)).1 (base + k)
  | [], base, k, hk => by simp at hk
  | (r, j) :: rest, base, 0, hk => by
      simp [GeneralProfilesQ7Small.varStrataAux]
  | (r, j) :: rest, base, k + 1, hk => by
      have hk' : k < rest.length := by simpa using hk
      have hget : (GeneralProfilesQ7Small.varStrataAux ((r, j) :: rest) base)[k + 1]'(by
          rw [varStrataAux_length]; exact hk) =
          (GeneralProfilesQ7Small.varStrataAux rest (base + 1))[k]'(by
            rw [varStrataAux_length]; exact hk') := by
        simp [GeneralProfilesQ7Small.varStrataAux, List.getElem_cons_succ]
      rw [hget]
      rw [varStrataAux_getElem rest (base + 1) k hk']
      simp only [List.getElem_cons_succ]
      congr 1
      omega

lemma strata_get_fixed_asize (p1 p2 p3 p4 p5 : Nat) (pairs : List (Nat × Nat))
    (i : Nat) (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).length)
    (hlt : i < (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length) :
    let s := (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩
    s.asize = bCount [p1,p2,p3,p4,p5] s.au ∧ s.ar = 1 := by
  set fs := GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5 with hfs
  set vs := GeneralProfilesQ7Small.varStrataAux pairs 0 with hvs
  have hget : (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩ =
      fs.get ⟨i, hlt⟩ := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    change ((fs ++ vs))[i]'_ = fs[i]'_ 
    exact List.getElem_append_left hlt
  rw [hget]
  exact fixedStrata_get_asize p1 p2 p3 p4 p5 i hlt

lemma strata_get_var_spec (p1 p2 p3 p4 p5 : Nat) (pairs : List (Nat × Nat))
    (i : Nat) (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).length)
    (hge : (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ≤ i) :
    ∃ (hk : i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length < pairs.length),
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩ =
        GeneralProfilesQ7Small.Stratum.var
          (pairs[i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length]'(hk)).2
          (pairs[i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length]'(hk)).1
          (i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length) := by
  set fs := GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5 with hfs
  set vs := GeneralProfilesQ7Small.varStrataAux pairs 0 with hvs
  have hlen : (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).length =
      fs.length + pairs.length := by
    have hfslen : fs.length = (supp [p1,p2,p3,p4,p5]).length := by
      rw [hfs]; exact fixedStrata_length_eq p1 p2 p3 p4 p5
    rw [strata_length_checker]
    omega
  have hk : i - fs.length < pairs.length := by omega
  refine ⟨hk, ?_⟩
  have hget : (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩ =
      vs.get ⟨i - fs.length, by rw [hvs, varStrataAux_length]; exact hk⟩ := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    change (fs ++ vs)[i]'_ = vs[i - fs.length]'_ 
    exact List.getElem_append_right hge
  rw [hget]
  rw [List.get_eq_getElem]
  have hvar := varStrataAux_getElem pairs 0 (i - fs.length) hk
  rw [hvar]
  simp

lemma strata_get_ar_one_asize (p1 p2 p3 p4 p5 : Nat) (pairs : List (Nat × Nat))
    (hp2 : ∀ x ∈ pairs, 2 ≤ x.1)
    (i : Nat) (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).length)
    (har : ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩).ar = 1) :
    ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩).asize =
      bCount [p1,p2,p3,p4,p5]
        ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩).au := by
  by_cases hlt : i < (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length
  · exact (strata_get_fixed_asize p1 p2 p3 p4 p5 pairs i hi hlt).1
  · have hge : (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ≤ i := by omega
    rcases strata_get_var_spec p1 p2 p3 p4 p5 pairs i hi hge with ⟨hk, hget⟩
    rw [hget] at har ⊢
    simp only [GeneralProfilesQ7Small.Stratum.ar] at har
    have hge2 := hp2 _ (List.getElem_mem hk)
    omega

lemma strata_get_var_ge_two (p1 p2 p3 p4 p5 : Nat) (pairs : List (Nat × Nat))
    (hp2 : ∀ x ∈ pairs, 2 ≤ x.1)
    (i : Nat) (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).length)
    (hge : (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ≤ i) :
    2 ≤ ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩).ar ∧
    ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs).get ⟨i, hi⟩).apid =
      i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length := by
  rcases strata_get_var_spec p1 p2 p3 p4 p5 pairs i hi hge with ⟨hk, hget⟩
  rw [hget]
  constructor
  · simp only [GeneralProfilesQ7Small.Stratum.ar]
    exact hp2 _ (List.getElem_mem hk)
  · rfl

/-! ## Lookup of `beta` weights at an active pair -/

lemma betaAt_eq_getD_of_nodup :
    ∀ (ps : List (Nat × Nat)) (bs : List Nat), ps.Nodup → ps.length = bs.length →
      ∀ (i : Nat) (hi : i < ps.length),
        GeneralProfilesQ7Small.betaAt (ps[i]'(hi)).1 (ps[i]'(hi)).2 ps bs =
          bs.getD i 0 := by
  intro ps
  induction ps with
  | nil => intro bs _ _ i hi; simp at hi
  | cons p ps' ih =>
      intro bs hnod hlen i hi
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rcases List.nodup_cons.mp hnod with ⟨hnotmem, hnod'⟩
          cases i with
          | zero =>
              simp [GeneralProfilesQ7Small.betaAt]
          | succ k =>
              have hk : k < ps'.length := by simpa using hi
              have hkey : (p :: ps')[k + 1]'(hi) = ps'[k]'(hk) := by
                simp [List.getElem_cons_succ]
              have hne : p ≠ ps'[k]'(hk) := by
                intro he
                apply hnotmem
                rw [he]
                exact List.getElem_mem hk
              have hcf : (p.1 == (ps'[k]'(hk)).1 &&
                  p.2 == (ps'[k]'(hk)).2) = false := by
                by_cases hc : (p.1 == (ps'[k]'(hk)).1 &&
                    p.2 == (ps'[k]'(hk)).2) = true
                · rw [Bool.and_eq_true] at hc
                  have h1 := Nat.beq_eq.mp hc.1
                  have h2 := Nat.beq_eq.mp hc.2
                  exact absurd (Prod.ext h1 h2) hne
                · exact Bool.eq_false_iff.mpr hc
              rw [hkey]
              simp only [GeneralProfilesQ7Small.betaAt, hcf, Bool.false_eq_true, if_false]
              rw [ih bs' hnod' hlen k hk]
              simp

/-! ## Aggregated capacity-row weights -/

/-- Total weight of all `pairW` entries at index `(a,b)`. -/
def pairWAt : List (Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (ia, ib, N) :: rest, a, b =>
      (if ia == a && ib == b then N else 0) + pairWAt rest a b

lemma sum_pairWAt_mul (pairW : List (Nat × Nat × Nat)) (S : Nat)
    (hvalid : ∀ e ∈ pairW, e.1 < S ∧ e.2.1 < S)
    (g : Nat → Nat → ℚ) :
    (∑ a : Fin S, ∑ b : Fin S,
        (pairWAt pairW a.val b.val : ℚ) * g a.val b.val) =
      (pairW.map (fun e => (e.2.2 : ℚ) * g e.1 e.2.1)).sum := by
  induction pairW with
  | nil =>
      simp [pairWAt]
  | cons e rest ih =>
      rcases e with ⟨a0, b0, N⟩
      have hrest : ∀ x ∈ rest, x.1 < S ∧ x.2.1 < S := by
        intro x hx; exact hvalid x (by simp [hx])
      have ha0 : a0 < S := (hvalid (a0, b0, N) (by simp)).1
      have hb0 : b0 < S := (hvalid (a0, b0, N) (by simp)).2
      have hsplit : ∀ a : Fin S, ∀ b : Fin S,
          (pairWAt ((a0, b0, N) :: rest) a.val b.val : ℚ) =
            (if a.val = a0 ∧ b.val = b0 then (N : ℚ) else 0) +
              (pairWAt rest a.val b.val : ℚ) := by
        intro a b
        have hrec : pairWAt ((a0, b0, N) :: rest) a.val b.val =
            (if a0 == a.val && b0 == b.val then N else 0) + pairWAt rest a.val b.val := rfl
        rw [hrec]
        push_cast
        by_cases h : a.val = a0 ∧ b.val = b0
        · rcases h with ⟨ha, hb⟩
          simp [ha, hb]
        · have hbcond : (a0 == a.val && b0 == b.val) = false := by
            by_cases hc : (a0 == a.val && b0 == b.val) = true
            · rw [Bool.and_eq_true] at hc
              have h1 := Nat.beq_eq.mp hc.1
              have h2 := Nat.beq_eq.mp hc.2
              exact absurd ⟨h1.symm, h2.symm⟩ h
            · exact Bool.eq_false_iff.mpr hc
          simp [hbcond, h]
      have hterm : (∑ a : Fin S, ∑ b : Fin S,
          ((if a.val = a0 ∧ b.val = b0 then (N : ℚ) else 0) * g a.val b.val))
          = (N : ℚ) * g a0 b0 := by
        rw [Finset.sum_eq_single ⟨a0, ha0⟩]
        · rw [Finset.sum_eq_single ⟨b0, hb0⟩]
          · simp
          · intro b _ hbne
            have hb : b.val ≠ b0 := fun h => hbne (Fin.ext h)
            simp [hb]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro a _ hane
          have ha : a.val ≠ a0 := fun h => hane (Fin.ext h)
          have hzero : ∀ b : Fin S,
              ((if a.val = a0 ∧ b.val = b0 then (N : ℚ) else 0) * g a.val b.val) = 0 := by
            intro b; simp [ha]
          rw [Finset.sum_congr rfl (fun b _ => hzero b)]
          simp
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      calc
        (∑ a : Fin S, ∑ b : Fin S,
            (pairWAt ((a0, b0, N) :: rest) a.val b.val : ℚ) * g a.val b.val)
            = ∑ a : Fin S, ∑ b : Fin S,
                (((if a.val = a0 ∧ b.val = b0 then (N : ℚ) else 0) * g a.val b.val) +
                  (pairWAt rest a.val b.val : ℚ) * g a.val b.val) := by
                apply Finset.sum_congr rfl
                intro a _
                apply Finset.sum_congr rfl
                intro b _
                rw [hsplit a b]
                ring
        _ = (∑ a : Fin S, ∑ b : Fin S,
                ((if a.val = a0 ∧ b.val = b0 then (N : ℚ) else 0) * g a.val b.val)) +
              (∑ a : Fin S, ∑ b : Fin S,
                (pairWAt rest a.val b.val : ℚ) * g a.val b.val) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro a _
                rw [Finset.sum_add_distrib]
        _ = (N : ℚ) * g a0 b0 +
              (∑ a : Fin S, ∑ b : Fin S,
                (pairWAt rest a.val b.val : ℚ) * g a.val b.val) := by
                rw [hterm]
        _ = (N : ℚ) * g a0 b0 +
              (rest.map (fun e => (e.2.2 : ℚ) * g e.1 e.2.1)).sum := by
                rw [ih hrest]
        _ = (((a0, b0, N) :: rest).map
              (fun e => (e.2.2 : ℚ) * g e.1 e.2.1)).sum := by
                simp [List.map_cons, List.sum_cons]

/-! ## Coefficient alignment for capacity rows -/

/-- The capacity-row coefficient on an `x`-variable, as a function of the
type length and level. -/
def capXCoeffNat (u r v s r' j : Nat) : ℚ :=
  (if r' = r + s ∧ r + s ≤ j ∧ j ≤ min 7 (u + v - 2) then 1 else 0) +
  (if 2 ≤ r ∧ r' = r ∧ j = u then 1 else 0) +
  (if 2 ≤ s ∧ r' = s ∧ j = v then 1 else 0)

lemma capXCoeff_eq_nat (p : List Nat) (c : Cell) (u r v s : Nat) (x : XVar p c) :
    capXCoeff p c u r v s x =
      capXCoeffNat u r v s (xType p c x).r (xLevel p c x) := rfl

lemma pairCoeffX_eq_capXCoeffNat (strata : List GeneralProfilesQ7Small.Stratum)
    (ia ib r j : Nat) (hia : ia < strata.length) (hib : ib < strata.length)
    (hj7 : j ≤ 7) :
    let sa := GeneralProfilesQ7Small.getStratumD strata ia
    let sb := GeneralProfilesQ7Small.getStratumD strata ib
    ((GeneralProfilesQ7Small.pairCoeffX strata ia ib r j : Nat) : ℚ) =
      capXCoeffNat sa.au sa.ar sb.au sb.ar r j := by
  dsimp only
  unfold GeneralProfilesQ7Small.pairCoeffX capXCoeffNat
  dsimp only
  have hmin : (j ≤ min 7 (GeneralProfilesQ7Small.Stratum.au
      (GeneralProfilesQ7Small.getStratumD strata ia) +
      GeneralProfilesQ7Small.Stratum.au (GeneralProfilesQ7Small.getStratumD strata ib) - 2)) ↔
      (j ≤ GeneralProfilesQ7Small.Stratum.au (GeneralProfilesQ7Small.getStratumD strata ia) +
      GeneralProfilesQ7Small.Stratum.au (GeneralProfilesQ7Small.getStratumD strata ib) - 2) := by
    constructor
    · intro h; exact le_trans h (min_le_right _ _)
    · intro h; exact le_min hj7 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc, hmin,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma bvNonempty_of_x {p : List Nat} {c : Cell} (x : XVar p c) :
    bvNonempty (typesOf p c) (xType p c x).r (xLevel p c x) = true := by
  unfold bvNonempty
  rw [List.any_eq_true]
  refine ⟨typeAt p c x.val.1, ?_, ?_⟩
  · unfold typeAt
    exact List.get_mem (typesOf p c) x.val.1
  · simp [xType, xLevel, x.property.1, x.property.2]

lemma capRowNonempty_not_two {p : List Nat} {c : Cell}
    {ia ib : Fin (strataOf p c).length}
    (hle : ia.val ≤ ib.val)
    (hact : capRowNonempty p c ia ib = false) :
    ¬ (2 ≤ (strataAt p c ia).2 ∨ 2 ≤ (strataAt p c ib).2) := by
  intro h2
  unfold capRowNonempty at hact
  dsimp only at hact
  have hgt : ¬ ia.val > ib.val := by omega
  rw [if_neg hgt] at hact
  change (if 2 ≤ (strataAt p c ia).2 ∨ 2 ≤ (strataAt p c ib).2 then true else _) = false at hact
  rw [if_pos h2] at hact
  cases hact

lemma capXCoeff_eq_zero_of_not_nonempty {p : List Nat} {c : Cell}
    {ia ib : Fin (strataOf p c).length}
    (hle : ia.val ≤ ib.val)
    (hact : capRowNonempty p c ia ib = false) (x : XVar p c) :
    capXCoeff p c (strataAt p c ia).1 (strataAt p c ia).2
      (strataAt p c ib).1 (strataAt p c ib).2 x = 0 := by
  rw [capXCoeff_eq_nat]
  unfold capXCoeffNat
  unfold capRowNonempty at hact
  dsimp only at hact
  have hgt : ¬ ia.val > ib.val := by omega
  rw [if_neg hgt] at hact
  change (if 2 ≤ (strataAt p c ia).2 ∨ 2 ≤ (strataAt p c ib).2 then true else
    (List.range 8).any (fun l =>
      decide ((strataAt p c ia).2 + (strataAt p c ib).2 ≤ l ∧
        l ≤ min 7 ((strataAt p c ia).1 + (strataAt p c ib).1 - 2)) &&
      bvNonempty (typesOf p c) ((strataAt p c ia).2 + (strataAt p c ib).2) l)) = false at hact
  by_cases h2 : 2 ≤ (strataAt p c ia).2 ∨ 2 ≤ (strataAt p c ib).2
  · rw [if_pos h2] at hact
    cases hact
  · rw [if_neg h2] at hact
    have hterm2 : ¬ (2 ≤ (strataAt p c ia).2 ∧
        (xType p c x).r = (strataAt p c ia).2 ∧ xLevel p c x = (strataAt p c ia).1) := by
      intro h; exact h2 (Or.inl h.1)
    have hterm3 : ¬ (2 ≤ (strataAt p c ib).2 ∧
        (xType p c x).r = (strataAt p c ib).2 ∧ xLevel p c x = (strataAt p c ib).1) := by
      intro h; exact h2 (Or.inr h.1)
    have hterm1 : ¬ ((xType p c x).r = (strataAt p c ia).2 + (strataAt p c ib).2 ∧
        (strataAt p c ia).2 + (strataAt p c ib).2 ≤ xLevel p c x ∧
        xLevel p c x ≤ min 7 ((strataAt p c ia).1 + (strataAt p c ib).1 - 2)) := by
      intro h
      rcases h with ⟨hr, hle1, hle2⟩
      have hxj7 : xLevel p c x ≤ 7 := by
        have hxhi : xLevel p c x ≤ (typeAt p c x.val.1).hi := x.property.2
        have := typeAt_hi_le_seven p c x.val.1
        omega
      have hbv : bvNonempty (typesOf p c) ((strataAt p c ia).2 + (strataAt p c ib).2)
          (xLevel p c x) = true := by
        rw [← hr]
        exact bvNonempty_of_x x
      have hmem : xLevel p c x ∈ List.range 8 := by
        rw [List.mem_range]; omega
      have hcond : (decide ((strataAt p c ia).2 + (strataAt p c ib).2 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 ((strataAt p c ia).1 + (strataAt p c ib).1 - 2)) &&
          bvNonempty (typesOf p c) ((strataAt p c ia).2 + (strataAt p c ib).2)
            (xLevel p c x)) = true := by
        simp [hle1, hle2, hbv]
      have hany : (List.range 8).any (fun l =>
          decide ((strataAt p c ia).2 + (strataAt p c ib).2 ≤ l ∧
            l ≤ min 7 ((strataAt p c ia).1 + (strataAt p c ib).1 - 2)) &&
          bvNonempty (typesOf p c) ((strataAt p c ia).2 + (strataAt p c ib).2) l) = true :=
        List.any_eq_true.mpr ⟨xLevel p c x, hmem, hcond⟩
      rw [hany] at hact
      cases hact
    rw [if_neg hterm1, if_neg hterm2, if_neg hterm3]
    simp

lemma capZCoeff_eq_zero_of_not_nonempty {p : List Nat} {c : Cell}
    {ia ib : Fin (strataOf p c).length}
    (hle : ia.val ≤ ib.val)
    (hact : capRowNonempty p c ia ib = false)
    (k : Fin (numPairs p c)) :
    capZCoeff p c (strataAt p c ia).1 (strataAt p c ia).2
      (strataAt p c ib).1 (strataAt p c ib).2 k = 0 := by
  have h2 := capRowNonempty_not_two hle hact
  unfold capZCoeff
  have hr : ¬ 2 ≤ (strataAt p c ia).2 := fun h => h2 (Or.inl h)
  have hs : ¬ 2 ≤ (strataAt p c ib).2 := fun h => h2 (Or.inr h)
  simp [hr, hs]

end

end Q7Small
end GeneralProfilesD7
