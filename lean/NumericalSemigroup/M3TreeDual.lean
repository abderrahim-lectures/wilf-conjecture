import NumericalSemigroup.M3LeafSpec

/-!
# From a checker leaf to a semantic dual vector
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-! ## Decomposition of `RowExtra` sums -/

lemma sum_rowextra_decomp (p : List Nat) (c : Cell) (f : RowExtra p c → ℚ) :
    (∑ i : RowExtra p c, f i) =
      (∑ k : Fin (numPairs p c), f ⟨Sum.inl k, by simp [extraActive]⟩) +
      (∑ k : Fin (numPairs p c), f ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) +
      (∑ ia : Fin (strataOf p c).length, ∑ ib : Fin (strataOf p c).length,
        if h : capRowNonempty p c ia ib = true then
          f ⟨Sum.inr (Sum.inr (ia, ib)), h⟩ else 0) := by
  rw [sum_subtype_univ (fun tag : ExtraTag p c => extraActive p c tag = true) f]
  change (∑ tag : Fin (numPairs p c) ⊕
      (Fin (numPairs p c) ⊕ (Fin (strataOf p c).length × Fin (strataOf p c).length)),
      if h : extraActive p c tag = true then f ⟨tag, h⟩ else 0) = _
  rw [Fintype.sum_sum_type]
  have hleft : (∑ k : Fin (numPairs p c),
      (if h : extraActive p c (Sum.inl k) = true then f ⟨Sum.inl k, h⟩ else 0)) =
      ∑ k : Fin (numPairs p c), f ⟨Sum.inl k, by simp [extraActive]⟩ := by
    apply Finset.sum_congr rfl
    intro k _
    simp [extraActive]
  have hright : (∑ tag : Fin (numPairs p c) ⊕
        (Fin (strataOf p c).length × Fin (strataOf p c).length),
      (if h : extraActive p c (Sum.inr tag) = true then f ⟨Sum.inr tag, h⟩ else 0)) =
      (∑ k : Fin (numPairs p c), f ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) +
      (∑ ia : Fin (strataOf p c).length, ∑ ib : Fin (strataOf p c).length,
        if h : capRowNonempty p c ia ib = true then
          f ⟨Sum.inr (Sum.inr (ia, ib)), h⟩ else 0) := by
    rw [Fintype.sum_sum_type]
    have hA : (∑ k : Fin (numPairs p c),
        (if h : extraActive p c (Sum.inr (Sum.inl k)) = true then
          f ⟨Sum.inr (Sum.inl k), h⟩ else 0)) =
        ∑ k : Fin (numPairs p c), f ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩ := by
      apply Finset.sum_congr rfl
      intro k _
      simp [extraActive]
    have hB : (∑ tag : Fin (strataOf p c).length × Fin (strataOf p c).length,
        (if h : extraActive p c (Sum.inr (Sum.inr tag)) = true then
          f ⟨Sum.inr (Sum.inr tag), h⟩ else 0)) =
        ∑ ia : Fin (strataOf p c).length, ∑ ib : Fin (strataOf p c).length,
          if h : capRowNonempty p c ia ib = true then
            f ⟨Sum.inr (Sum.inr (ia, ib)), h⟩ else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ia _
      apply Finset.sum_congr rfl
      intro ib _
      by_cases h : capRowNonempty p c ia ib = true <;> simp [extraActive, h]
    rw [hA, hB]
  rw [hleft, hright, add_assoc]

/-! ## Checker sum predicates as list sums -/

lemma pairXSum_eq_sum_map (strata : List GeneralProfilesQ7Small.Stratum)
    (pairW : List (Nat × Nat × Nat)) (r j : Nat) :
    GeneralProfilesQ7Small.pairXSum strata pairW r j =
      (pairW.map (fun e =>
        GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1 r j * e.2.2)).sum := by
  induction pairW with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨ia, ib, N⟩
      simp only [GeneralProfilesQ7Small.pairXSum, List.map_cons, List.sum_cons]
      rw [ih]

lemma pairOccSum_eq_sum_map (strata : List GeneralProfilesQ7Small.Stratum)
    (pairW : List (Nat × Nat × Nat)) (k : Nat) :
    GeneralProfilesQ7Small.pairOccSum strata pairW k =
      (pairW.map (fun e =>
        ((if 2 ≤ (GeneralProfilesQ7Small.getStratumD strata e.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strata e.1).apid == k then 1 else 0) +
         (if 2 ≤ (GeneralProfilesQ7Small.getStratumD strata e.2.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strata e.2.1).apid == k then 1 else 0)) *
          e.2.2)).sum := by
  induction pairW with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨ia, ib, N⟩
      simp only [GeneralProfilesQ7Small.pairOccSum, List.map_cons, List.sum_cons]
      rw [ih]

/-! ## The semantic dual vector attached to a leaf -/

variable (p1 p2 p3 p4 p5 : Nat) (ic : Nat)

/-- Semantic dual vector of a checker leaf. -/
noncomputable def leafY
    (pairs : List (Nat × Nat)) (lf : GeneralProfilesQ7Small.Leaf) :
    RowC [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)) → ℚ :=
  fun row =>
    match row with
    | Sum.inl r0 =>
        lpRowY [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic))
          lf.typeW lf.rsumW lf.hW lf.L r0
    | Sum.inr re =>
        match re.val with
        | Sum.inl k =>
            - ((GeneralProfilesQ7Small.betaAt
                 (pairAt [p1,p2,p3,p4,p5]
                   (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).1
                 (pairAt [p1,p2,p3,p4,p5]
                   (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).2
                 pairs lf.betaW : Nat) : ℚ) / (lf.L : ℚ)
        | Sum.inr (Sum.inl k) =>
            - ((lf.zW.getD k.val 0 : Nat) : ℚ) / (lf.L : ℚ)
        | Sum.inr (Sum.inr (ia, ib)) =>
            - ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) / (lf.L : ℚ)

lemma leafY_nonpos
    (pairs : List (Nat × Nat)) (lf : GeneralProfilesQ7Small.Leaf)
    (hL : 0 < lf.L) :
    ∀ row : RowC [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
      leafY p1 p2 p3 p4 p5 ic pairs lf row ≤ 0 := by
  intro row
  have hLq : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
  cases row with
  | inl r0 =>
      exact lpRowY_nonpos [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))
        lf.typeW lf.rsumW lf.hW lf.L hL r0
  | inr re =>
      rcases re with ⟨etag, hetag⟩
      cases etag with
      | inl k =>
          dsimp only [leafY]
          rw [neg_div]
          apply neg_nonpos.mpr
          apply div_nonneg _ (le_of_lt hLq)
          positivity
      | inr rest =>
          cases rest with
          | inl k =>
              dsimp only [leafY]
              rw [neg_div]
              apply neg_nonpos.mpr
              apply div_nonneg _ (le_of_lt hLq)
              positivity
          | inr idx =>
              dsimp only [leafY]
              rw [neg_div]
              apply neg_nonpos.mpr
              apply div_nonneg _ (le_of_lt hLq)
              positivity

lemma pairAt_eq_get_of_eq (p : List Nat) (c : Cell) (pairs : List (Nat × Nat))
    (hpair : pairs = pairsOf p c) (k : Fin (numPairs p c)) :
    pairAt p c k = pairs.get ⟨k.val, by rw [hpair]; exact k.isLt⟩ := by
  unfold pairAt
  set po := pairsOf p c with hpo
  have h1 : po.get k = po[k.val]'(by exact k.isLt) := by
    change po.get ⟨k.val, k.isLt⟩ = _
    rw [List.get_eq_getElem]
    rfl
  have h2 : pairs.get ⟨k.val, by rw [hpair]; exact k.isLt⟩ =
      pairs[k.val]'(by rw [hpair]; exact k.isLt) := by
    rw [List.get_eq_getElem]
  rw [h1, h2]
  apply Option.some.inj
  have hpa : po[k.val]? = some (po[k.val]'(by exact k.isLt)) :=
    List.getElem?_eq_getElem (by exact k.isLt)
  have hpb : pairs[k.val]? = some (pairs[k.val]'(by rw [hpair]; exact k.isLt)) :=
    List.getElem?_eq_getElem (by rw [hpair]; exact k.isLt)
  have hq : po[k.val]? = pairs[k.val]? := by rw [← hpair]
  exact hpa.symm.trans (hq.trans hpb)

lemma mem_pairsOf_of_x {p : List Nat} {c : Cell} (x : XVar p c) :
    ((xType p c x).r, (xLevel p c x)) ∈ pairsOf p c := by
  set r := (xType p c x).r with hrdef
  set j := (xLevel p c x) with hjdef
  have hr2 : 2 ≤ r := (typeAt_r_bounds_d p c x.val.1).1
  have hr7 : r ≤ 7 := (typeAt_r_bounds_d p c x.val.1).2
  have hlogr : r ≤ j := by
    have h1 := typeAt_lo_ge_r p c x.val.1
    have h2 := x.property.1
    exact le_trans h1 h2
  have hj7 : j ≤ 7 := by
    have h1 := typeAt_hi_le_seven p c x.val.1
    have h2 := x.property.2
    exact le_trans h2 h1
  have hbv : bvNonempty (typesOf p c) r j = true := bvNonempty_of_x x
  unfold pairsOf
  rw [List.mem_flatMap]
  refine ⟨r - 2, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have hrsub : r - 2 + 2 = r := by omega
    simp only [hrsub]
    rw [List.mem_filterMap]
    refine ⟨j - r, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · have hjeq : r + (j - r) = j := by omega
      rw [hjeq, hbv]
      simp

lemma sum_beta_indicator (p : List Nat) (c : Cell) (pairs : List (Nat × Nat))
    (β : List Nat) (r j : Nat)
    (hnod : pairs.Nodup) (hpair : pairs = pairsOf p c)
    (hlenβ : β.length = pairs.length) (hmem : (r, j) ∈ pairs) :
    (∑ k : Fin (numPairs p c),
      (GeneralProfilesQ7Small.betaAt (pairAt p c k).1 (pairAt p c k).2 pairs β : ℚ) *
        (if r = (pairAt p c k).1 ∧ j = (pairAt p c k).2 then 1 else 0))
      = (GeneralProfilesQ7Small.betaAt r j pairs β : ℚ) := by
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
  have hlen : pairs.length = numPairs p c := by rw [hpair]; rfl
  let k0 : Fin (numPairs p c) := ⟨i, by rw [← hlen]; exact hi⟩
  have hpair0 : pairAt p c k0 = (r, j) := by
    rw [pairAt_eq_get_of_eq p c pairs hpair k0, List.get_eq_getElem]
    exact hget
  rw [Finset.sum_eq_single k0]
  · simp [hpair0]
  · intro k _ hne
    have hne' : pairAt p c k ≠ (r, j) := by
      intro heq
      apply hne
      have hp1 : pairs.get ⟨k.val, by rw [hpair]; exact k.isLt⟩ = (r, j) := by
        rw [← pairAt_eq_get_of_eq p c pairs hpair k]; exact heq
      have hp2 : pairs.get ⟨k0.val, by rw [hpair]; exact k0.isLt⟩ = (r, j) := by
        rw [← pairAt_eq_get_of_eq p c pairs hpair k0]; exact hpair0
      have hklt : k.val < pairs.length := by rw [hpair]; exact k.isLt
      have hielt : k0.val < pairs.length := by rw [hpair]; exact k0.isLt
      have helem : pairs[k.val]'hklt = pairs[k0.val]'hielt := by
        rw [List.get_eq_getElem] at hp1 hp2
        exact hp1.trans hp2.symm
      have hival : k.val = k0.val := (List.Nodup.getElem_inj hnod).mp helem
      exact Fin.ext hival
    have hcond : ¬ (r = (pairAt p c k).1 ∧ j = (pairAt p c k).2) := by
      intro hc
      apply hne'
      exact Prod.ext hc.1.symm hc.2.symm
    rw [if_neg hcond]
    simp
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma validPairW_spec : ∀ (S : Nat) (l : List (Nat × Nat × Nat)),
    GeneralProfilesQ7Small.validPairW S l = true →
      ∀ e ∈ l, e.1 ≤ e.2.1 ∧ e.2.1 < S
  | S, [], _ => by intro e he; simp at he
  | S, (ia, ib, N) :: rest, h => by
      simp only [GeneralProfilesQ7Small.validPairW, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with ⟨⟨hle, hlt⟩, hrest⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hle, hlt⟩
      · exact validPairW_spec S rest hrest e he'

lemma getStratumD_fields_eq_sem (strata : List GeneralProfilesQ7Small.Stratum)
    (sem : List (Nat × Nat))
    (hmap : strata.map (fun s => (s.au, s.ar)) = sem)
    (i : Nat) (hi : i < strata.length) :
    let hsem : i < sem.length := by
      have hlen := congrArg List.length hmap
      simp only [List.length_map] at hlen
      omega
    ((GeneralProfilesQ7Small.getStratumD strata i).au = (sem.get ⟨i, hsem⟩).1 ∧
     (GeneralProfilesQ7Small.getStratumD strata i).ar = (sem.get ⟨i, hsem⟩).2) := by
  intro hsem
  have hsem_lt : i < sem.length := hsem
  have hmap' : sem = strata.map (fun s => (s.au, s.ar)) := hmap.symm
  have hopt : sem[i]? = some ((strata[i]'(hi)).au, (strata[i]'(hi)).ar) := by
    rw [hmap', List.getElem?_map, List.getElem?_eq_getElem hi]
    simp
  have hval : sem[i]'hsem_lt = ((strata[i]'(hi)).au, (strata[i]'(hi)).ar) := by
    have h2 := List.getElem?_eq_getElem (l := sem) hsem_lt
    exact Option.some.inj (h2.symm.trans hopt)
  have hstr_get : strata.get ⟨i, hi⟩ = strata[i]'(hi) := by
    rw [List.get_eq_getElem]
  have hsem_get : sem.get ⟨i, hsem⟩ = sem[i]'hsem_lt := by
    rw [List.get_eq_getElem]
  rw [getStratumD_eq_get strata i hi, hstr_get, hsem_get, hval]
  exact ⟨rfl, rfl⟩

lemma g_eq_pairCoeffX (P : List Nat) (c : Cell)
    (strata : List GeneralProfilesQ7Small.Stratum)
    (hstrata : strata.map (fun s => (s.au, s.ar)) = strataOf P c)
    (lf : GeneralProfilesQ7Small.Leaf) (x : XVar P c)
    (e : Nat × Nat × Nat)
    (he1 : e.1 < (strataOf P c).length) (he2 : e.2.1 < (strataOf P c).length)
    (hle : e.1 ≤ e.2.1) :
    let a : Fin (strataOf P c).length := ⟨e.1, he1⟩
    let b : Fin (strataOf P c).length := ⟨e.2.1, he2⟩
    (if h : capRowNonempty P c a b = true then
        capXCoeff P c (strataAt P c a).1 (strataAt P c a).2
          (strataAt P c b).1 (strataAt P c b).2 x else 0) =
      ((GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1
        (xType P c x).r (xLevel P c x) : Nat) : ℚ) := by
  intro a b
  have hStrLen : strata.length = (strataOf P c).length := by
    have hlen := congrArg List.length hstrata
    simp only [List.length_map] at hlen
    exact hlen
  have hia : e.1 < strata.length := by rw [hStrLen]; exact he1
  have hib : e.2.1 < strata.length := by rw [hStrLen]; exact he2
  have hj7 : xLevel P c x ≤ 7 := by
    have h1 := typeAt_hi_le_seven P c x.val.1
    have h2 := x.property.2
    exact le_trans h2 h1
  have hcoef := pairCoeffX_eq_capXCoeffNat strata e.1 e.2.1
    (xType P c x).r (xLevel P c x) hia hib hj7
  dsimp only at hcoef
  have hfa := getStratumD_fields_eq_sem strata (strataOf P c) hstrata e.1 hia
  have hfb := getStratumD_fields_eq_sem strata (strataOf P c) hstrata e.2.1 hib
  -- convert hfa/hfb to our Fins a b
  have hfa_au : (GeneralProfilesQ7Small.getStratumD strata e.1).au =
      (strataAt P c a).1 := by
    have := hfa.1
    -- hfa uses sem.get with proof hsem; a uses fin proof he1; proof irrelevance
    simpa [a, strataAt] using this
  have hfa_ar : (GeneralProfilesQ7Small.getStratumD strata e.1).ar =
      (strataAt P c a).2 := by
    have := hfa.2
    simpa [a, strataAt] using this
  have hfb_au : (GeneralProfilesQ7Small.getStratumD strata e.2.1).au =
      (strataAt P c b).1 := by
    have := hfb.1
    simpa [b, strataAt] using this
  have hfb_ar : (GeneralProfilesQ7Small.getStratumD strata e.2.1).ar =
      (strataAt P c b).2 := by
    have := hfb.2
    simpa [b, strataAt] using this
  have hcoef2 : ((GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1
        (xType P c x).r (xLevel P c x) : Nat) : ℚ) =
      capXCoeff P c (strataAt P c a).1 (strataAt P c a).2
        (strataAt P c b).1 (strataAt P c b).2 x := by
    rw [hcoef]
    rw [hfa_au, hfa_ar, hfb_au, hfb_ar]
    rw [← capXCoeff_eq_nat]
  by_cases hact : capRowNonempty P c a b = true
  · rw [dif_pos hact]
    exact hcoef2.symm
  · have hactf : capRowNonempty P c a b = false := Bool.eq_false_iff.mpr hact
    rw [dif_neg hact]
    have hzero := capXCoeff_eq_zero_of_not_nonempty (p := P) (c := c)
      (ia := a) (ib := b) hle hactf x
    rw [hcoef2]
    exact hzero.symm

lemma natCast_list_sum (l : List Nat) :
    ((l.sum : Nat) : ℚ) = (l.map (fun n => (n : ℚ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.cast_add]

set_option maxHeartbeats 2000000 in
lemma sum_pairRows_x
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (x : XVar [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
    (hL : 0 < lf.L)
    (hvalidPairW : GeneralProfilesQ7Small.validPairW
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length lf.pairW = true) :
    (∑ ia : Fin (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
      ∑ ib : Fin (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
        if h : capRowNonempty [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia ib = true then
          (- ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) / (lf.L : ℚ)) *
            capXCoeff [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).2
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).2 x
        else 0) =
      - ((GeneralProfilesQ7Small.pairXSum
          (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))))
          lf.pairW (xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
          (xLevel [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x) : Nat) : ℚ) /
        (lf.L : ℚ) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)
  let pairs : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strata : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs
  let sem : List (Nat × Nat) := strataOf P c
  let S : Nat := sem.length
  have hmap : strata.map (fun s => (s.au, s.ar)) = sem :=
    strataOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hStrLen : strata.length = S := by
    have hlen := congrArg List.length hmap
    simp only [List.length_map] at hlen
    exact hlen
  have hvalid := validPairW_spec strata.length lf.pairW hvalidPairW
  have hvalidS : ∀ e ∈ lf.pairW, e.1 < S ∧ e.2.1 < S := by
    intro e he
    have h := hvalid e he
    have h2 : e.2.1 < strata.length := h.2
    rw [hStrLen] at h2
    exact ⟨lt_of_le_of_lt h.1 h2, h2⟩
  have hLne : (lf.L : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt this
  let g : Nat → Nat → ℚ := fun a b =>
    if ha : a < S then
      if hb : b < S then
        if h : capRowNonempty P c ⟨a, ha⟩ ⟨b, hb⟩ = true then
          capXCoeff P c (strataAt P c ⟨a, ha⟩).1 (strataAt P c ⟨a, ha⟩).2
            (strataAt P c ⟨b, hb⟩).1 (strataAt P c ⟨b, hb⟩).2 x
        else 0
      else 0
    else 0
  have hterm : ∀ (a b : Fin S),
      (if h : capRowNonempty P c a b = true then
          (- ((pairWAt lf.pairW a.val b.val : Nat) : ℚ) / (lf.L : ℚ)) *
            capXCoeff P c (strataAt P c a).1 (strataAt P c a).2
              (strataAt P c b).1 (strataAt P c b).2 x
        else 0) =
      - (1 / (lf.L : ℚ)) * (((pairWAt lf.pairW a.val b.val : Nat) : ℚ) * g a.val b.val) := by
    intro a b
    have ha : a.val < S := a.isLt
    have hb : b.val < S := b.isLt
    have haeq : (⟨a.val, ha⟩ : Fin S) = a := Fin.ext rfl
    have hbeq : (⟨b.val, hb⟩ : Fin S) = b := Fin.ext rfl
    dsimp only [g]
    rw [dif_pos ha, dif_pos hb]
    by_cases h : capRowNonempty P c a b = true
    · have h' : capRowNonempty P c ⟨a.val, ha⟩ ⟨b.val, hb⟩ = true := by
        simpa [haeq, hbeq] using h
      rw [dif_pos h, dif_pos h']
      field_simp [hLne]
      ring
    · have hf : capRowNonempty P c a b = false := Bool.eq_false_iff.mpr h
      have h' : capRowNonempty P c ⟨a.val, ha⟩ ⟨b.val, hb⟩ = false := by
        simpa [haeq, hbeq] using hf
      have hnot : ¬ capRowNonempty P c ⟨a.val, ha⟩ ⟨b.val, hb⟩ = true := by
        rw [h']; simp
      rw [dif_neg h, dif_neg hnot]
      ring
  have hstep1 :
      (∑ ia : Fin S, ∑ ib : Fin S,
        if h : capRowNonempty P c ia ib = true then
          (- ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) / (lf.L : ℚ)) *
            capXCoeff P c (strataAt P c ia).1 (strataAt P c ia).2
              (strataAt P c ib).1 (strataAt P c ib).2 x
        else 0) =
      - (1 / (lf.L : ℚ)) * (∑ ia : Fin S, ∑ ib : Fin S,
        ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) * g ia.val ib.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ia _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ib _
    exact hterm ia ib
  have hgval : ∀ e ∈ lf.pairW,
      (e.2.2 : ℚ) * g e.1 e.2.1 =
        ((GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1
          (xType P c x).r (xLevel P c x) : Nat) : ℚ) * (e.2.2 : ℚ) := by
    intro e he
    have heS := hvalidS e he
    have hle := (validPairW_spec strata.length lf.pairW hvalidPairW e he).1
    have hg : g e.1 e.2.1 =
        (if h : capRowNonempty P c ⟨e.1, heS.1⟩ ⟨e.2.1, heS.2⟩ = true then
          capXCoeff P c (strataAt P c ⟨e.1, heS.1⟩).1
              (strataAt P c ⟨e.1, heS.1⟩).2
            (strataAt P c ⟨e.2.1, heS.2⟩).1
              (strataAt P c ⟨e.2.1, heS.2⟩).2 x
        else 0) := by
      dsimp only [g]
      rw [dif_pos heS.1, dif_pos heS.2]
    rw [hg, g_eq_pairCoeffX P c strata hmap lf x e heS.1 heS.2 hle]
    ring
  have hstep2 :
      (∑ ia : Fin S, ∑ ib : Fin S,
        ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) * g ia.val ib.val) =
      ((GeneralProfilesQ7Small.pairXSum strata lf.pairW
        (xType P c x).r (xLevel P c x) : Nat) : ℚ) := by
    rw [sum_pairWAt_mul lf.pairW S hvalidS g]
    have hmapeq : lf.pairW.map (fun e => (e.2.2 : ℚ) * g e.1 e.2.1) =
        lf.pairW.map (fun e =>
          ((GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1
            (xType P c x).r (xLevel P c x) : Nat) : ℚ) * (e.2.2 : ℚ)) := by
      apply List.map_congr_left
      intro e he
      exact hgval e he
    have hcastmap : ∀ (l : List (Nat × Nat × Nat)),
        (((l.map (fun e => GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1
            (xType P c x).r (xLevel P c x) * e.2.2)).sum : Nat) : ℚ) =
          (l.map (fun e =>
            ((GeneralProfilesQ7Small.pairCoeffX strata e.1 e.2.1
              (xType P c x).r (xLevel P c x) : Nat) : ℚ) * (e.2.2 : ℚ))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]
    rw [hmapeq]
    rw [pairXSum_eq_sum_map]
    rw [hcastmap]
  calc
    (∑ ia : Fin (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
      ∑ ib : Fin (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
        if h : capRowNonempty [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia ib = true then
          (- ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) / (lf.L : ℚ)) *
            capXCoeff [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).2
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).2 x
        else 0)
      = - (1 / (lf.L : ℚ)) * (∑ ia : Fin S, ∑ ib : Fin S,
          ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) * g ia.val ib.val) := hstep1
    _ = - (1 / (lf.L : ℚ)) * ((GeneralProfilesQ7Small.pairXSum strata lf.pairW
          (xType P c x).r (xLevel P c x) : Nat) : ℚ) := by rw [hstep2]
    _ = - ((GeneralProfilesQ7Small.pairXSum
          (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))))
          lf.pairW (xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
          (xLevel [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x) : Nat) : ℚ) /
        (lf.L : ℚ) := by
        field_simp [hLne]
        ring

lemma checkLeafLevels_model_point
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (hTypes : GeneralProfilesQ7Small.checkLeafTypes p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
      (GeneralProfilesQ7Small.cellAt ic) lf.L
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      lf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      lf.typeW = true)
    (ti : Fin (numTypes [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic)))) :
    GeneralProfilesQ7Small.checkLeafLevels p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
      (GeneralProfilesQ7Small.cellAt ic) lf.L
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
      lf (toCoreType (typeAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)).r
      (lf.typeW.getD ti.val 0)
      (lf.rsumW.getD ((toCoreType (typeAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)).r - 2) 0)
      (toCoreType (typeAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)).lo
      ((toCoreType (typeAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)).hi + 1 -
        (toCoreType (typeAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)).lo) = true := by
  have hEq := typesFromRaw_eq_typesOf p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hspec := checkLeafTypes_spec p1 p2 p3 p4 p5
    (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5)
    (GeneralProfilesQ7Small.cellAt ic) lf.L
    (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))))
    (GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))
    lf
    (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
    lf.typeW hTypes
  have hlen : (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
        (rawStates p1 p2 p3 p4 p5)).length =
      (typesOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
    rw [hEq]; simp only [List.length_map]
  have hk : ti.val < (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).length := by rw [hlen]; exact ti.isLt
  have hpoint := hspec.2 ti.val hk
  have hsome : some ((typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5))[ti.val]'hk) =
      some (toCoreType (typeAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti)) := by
    rw [← List.getElem?_eq_getElem hk, hEq, List.getElem?_map,
      List.getElem?_eq_getElem ti.isLt]
    simp only [Option.map_some, Option.some.injEq]
    unfold typeAt
    have hl : ti.val < (typesOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := ti.isLt
    change toCoreType ((typesOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)))[ti.val]'(hl)) =
      toCoreType (((typesOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).get ⟨ti.val, hl⟩))
    rw [List.get_eq_getElem]
  have hget := Option.some.inj hsome
  rw [hget] at hpoint
  exact hpoint

set_option maxHeartbeats 2000000 in
lemma sum_rowC_leafY_coef_x
    (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (x : XVar [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
    (hL : 0 < lf.L)
    (hlenH : lf.hW.length = 6)
    (hvH : GeneralProfilesQ7Small.validHList lf.hW = true)
    (hlenBeta : lf.betaW.length =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).length)
    (hvalidPairW : GeneralProfilesQ7Small.validPairW
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length lf.pairW = true) :
    (∑ row : RowC [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        leafY p1 p2 p3 p4 p5 ic
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf row *
          coefC [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row (Sum.inl x)) =
      (((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
          (xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
          (xLevel [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)
          (lf.hW.getD ((xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r - 1) []) : Nat) : ℚ) -
        (((GeneralProfilesQ7Small.hPosSum
            (xType [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
            (xLevel [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)
            (lf.hW.getD ((xType [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r - 2) []) +
          lf.typeW.getD x.val.1.val 0 +
          lf.rsumW.getD ((xType [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r - 2) 0 +
          GeneralProfilesQ7Small.betaAt
            (xType [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
            (xLevel [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x)
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))) lf.betaW +
          GeneralProfilesQ7Small.pairXSum
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))))
            lf.pairW
            (xType [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x).r
            (xLevel [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) x) : Nat) : ℚ))) /
        (lf.L : ℚ) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let cc : GeneralProfilesQ7Small.Cell := GeneralProfilesQ7Small.cellAt ic
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strataCheck : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  let xr : Nat := (xType P c x).r
  let xj : Nat := xLevel P c x
  have hsplit :
      (∑ row : RowC [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
          leafY p1 p2 p3 p4 p5 ic pairsCheck lf row *
            coefC [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row (Sum.inl x)) =
        (∑ r0 : Row0 [p1,p2,p3,p4,p5] c,
            lpRowY [p1,p2,p3,p4,p5] c lf.typeW lf.rsumW lf.hW lf.L r0 *
              coef0 [p1,p2,p3,p4,p5] c r0 x) +
          (∑ re : RowExtra [p1,p2,p3,p4,p5] c,
            leafY p1 p2 p3 p4 p5 ic pairsCheck lf (Sum.inr re) *
              coefC [p1,p2,p3,p4,p5] c (Sum.inr re) (Sum.inl x)) := by
    rw [Fintype.sum_sum_type]
    rfl
  have hbase := sum_row0_lpY_coef0 p1 p2 p3 p4 p5 hp1 c x lf.hW lf.L
    lf.typeW lf.rsumW hL hlenH hvH
  have hExtraDecomp := sum_rowextra_decomp [p1,p2,p3,p4,p5] c
    (fun re => leafY p1 p2 p3 p4 p5 ic pairsCheck lf (Sum.inr re) *
      coefC [p1,p2,p3,p4,p5] c (Sum.inr re) (Sum.inl x))
  -- beta rows
  have hnod : pairsCheck.Nodup := by
    dsimp only [pairsCheck, types, cc]
    exact pairsOf_nodup _
  have hpairEq : pairsCheck = pairsOf [p1,p2,p3,p4,p5] c := by
    dsimp only [pairsCheck, types, cc, c, P]
    exact pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hmem : (xr, xj) ∈ pairsCheck := by
    rw [hpairEq]
    dsimp only [xr, xj, P, c]
    exact mem_pairsOf_of_x x
  have hBetaSum :
      (∑ k : Fin (numPairs [p1,p2,p3,p4,p5] c),
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf
            (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) *
          coefC [p1,p2,p3,p4,p5] c
            (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) (Sum.inl x)) =
        - ((GeneralProfilesQ7Small.betaAt xr xj pairsCheck lf.betaW : Nat) : ℚ) /
          (lf.L : ℚ) := by
    have hLne : (lf.L : ℚ) ≠ 0 := by
      have h1' : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
      exact ne_of_gt h1'
    have hterm : ∀ k : Fin (numPairs [p1,p2,p3,p4,p5] c),
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf
            (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) *
          coefC [p1,p2,p3,p4,p5] c
            (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) (Sum.inl x) =
        - (1 / (lf.L : ℚ)) *
          ((GeneralProfilesQ7Small.betaAt (pairAt [p1,p2,p3,p4,p5] c k).1
              (pairAt [p1,p2,p3,p4,p5] c k).2 pairsCheck lf.betaW : ℚ) *
            (if xr = (pairAt [p1,p2,p3,p4,p5] c k).1 ∧
                xj = (pairAt [p1,p2,p3,p4,p5] c k).2 then 1 else 0)) := by
      intro k
      dsimp only [leafY, coefC, coefExtra, xr, xj]
      by_cases hcond : (xType P c x).r = (pairAt P c k).1 ∧
          xLevel P c x = (pairAt P c k).2
      · rw [if_pos hcond]
        ring
      · rw [if_neg hcond]
        ring
    calc
      (∑ k : Fin (numPairs [p1,p2,p3,p4,p5] c),
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf
            (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) *
          coefC [p1,p2,p3,p4,p5] c
            (Sum.inr ⟨Sum.inl k, by simp [extraActive]⟩) (Sum.inl x))
          = ∑ k : Fin (numPairs [p1,p2,p3,p4,p5] c),
              - (1 / (lf.L : ℚ)) *
                ((GeneralProfilesQ7Small.betaAt (pairAt [p1,p2,p3,p4,p5] c k).1
                    (pairAt [p1,p2,p3,p4,p5] c k).2 pairsCheck lf.betaW : ℚ) *
                  (if xr = (pairAt [p1,p2,p3,p4,p5] c k).1 ∧
                      xj = (pairAt [p1,p2,p3,p4,p5] c k).2 then 1 else 0)) := by
              exact Finset.sum_congr rfl (fun k _ => hterm k)
      _ = - (1 / (lf.L : ℚ)) *
            (∑ k : Fin (numPairs [p1,p2,p3,p4,p5] c),
              ((GeneralProfilesQ7Small.betaAt (pairAt [p1,p2,p3,p4,p5] c k).1
                  (pairAt [p1,p2,p3,p4,p5] c k).2 pairsCheck lf.betaW : ℚ) *
                (if xr = (pairAt [p1,p2,p3,p4,p5] c k).1 ∧
                    xj = (pairAt [p1,p2,p3,p4,p5] c k).2 then 1 else 0))) := by
              rw [Finset.mul_sum]
      _ = - (1 / (lf.L : ℚ)) *
            ((GeneralProfilesQ7Small.betaAt xr xj pairsCheck lf.betaW : Nat) : ℚ) := by
              rw [sum_beta_indicator [p1,p2,p3,p4,p5] c pairsCheck lf.betaW xr xj
                hnod hpairEq hlenBeta hmem]
      _ = - ((GeneralProfilesQ7Small.betaAt xr xj pairsCheck lf.betaW : Nat) : ℚ) /
            (lf.L : ℚ) := by
              field_simp [hLne]
  have hLne2 : (lf.L : ℚ) ≠ 0 := by
    have h1' : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt h1'
  have hZSum :
      (∑ k : Fin (numPairs [p1,p2,p3,p4,p5] c),
        leafY p1 p2 p3 p4 p5 ic pairsCheck lf
            (Sum.inr ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) *
          coefC [p1,p2,p3,p4,p5] c
            (Sum.inr ⟨Sum.inr (Sum.inl k), by simp [extraActive]⟩) (Sum.inl x)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [leafY, coefC, coefExtra]
    simp
  have hPairSum :
      (∑ ia : Fin (strataOf [p1,p2,p3,p4,p5] c).length,
        ∑ ib : Fin (strataOf [p1,p2,p3,p4,p5] c).length,
          if h : capRowNonempty [p1,p2,p3,p4,p5] c ia ib = true then
            leafY p1 p2 p3 p4 p5 ic pairsCheck lf
                (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
                  simpa [extraActive] using h⟩) *
              coefC [p1,p2,p3,p4,p5] c
                (Sum.inr ⟨Sum.inr (Sum.inr (ia, ib)), by
                  simpa [extraActive] using h⟩) (Sum.inl x)
          else 0) =
        - ((GeneralProfilesQ7Small.pairXSum strataCheck lf.pairW xr xj : Nat) : ℚ) /
          (lf.L : ℚ) := by
    rw [← sum_pairRows_x p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 lf x hL hvalidPairW]
    apply Finset.sum_congr rfl
    intro ia _
    apply Finset.sum_congr rfl
    intro ib _
    by_cases h : capRowNonempty [p1,p2,p3,p4,p5] c ia ib = true
    · rw [dif_pos h, dif_pos h]
      simp only [leafY, coefC, coefExtra]
      rfl
    · rw [dif_neg h, dif_neg h]
  rw [hsplit, hbase, hExtraDecomp, hBetaSum, hZSum, hPairSum]
  push_cast
  field_simp [hLne2]
  ring

end

end Q7Small
end GeneralProfilesD7
