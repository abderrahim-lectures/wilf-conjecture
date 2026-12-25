import NumericalSemigroup.M3LeafX

/-!
# `z`-column dual feasibility for a checker leaf
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

set_option maxHeartbeats 2000000 in
lemma stratum_occ_eq
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (k : Fin (numPairs [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))))
    (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))).length) :
    let hsem : i < (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
      rw [← strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
      exact hi
    (if 2 ≤ (GeneralProfilesQ7Small.getStratumD
          (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5)))) i).ar &&
        (GeneralProfilesQ7Small.getStratumD
          (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5)))) i).apid == k.val then (1 : Nat) else 0) =
      (if 2 ≤ (strataAt [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).2 ∧
          pairAt [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k =
            ((strataAt [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).2,
             (strataAt [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).1)
        then (1 : Nat) else 0) := by
  intro hsem
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)
  let pairs : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strata : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairs
  let j : Nat := i - (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length
  have hpairEq : pairs = pairsOf P c := by
    dsimp only [pairs, types, P, c]
    exact pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hnod : pairs.Nodup := by
    dsimp only [pairs, types]
    exact pairsOf_nodup _
  have hfields := strata_get_au_ar_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 i hi
  have hfields' : ((GeneralProfilesQ7Small.getStratumD strata i).au =
        (strataAt P c ⟨i, hsem⟩).1 ∧
      (GeneralProfilesQ7Small.getStratumD strata i).ar =
        (strataAt P c ⟨i, hsem⟩).2) := by
    have hget := getStratumD_eq_get strata i hi
    -- hfields is about strata.get; rewrite
    constructor
    · rw [hget]; exact hfields.1
    · rw [hget]; exact hfields.2
  by_cases hlt : i < (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length
  · have har1 := (strata_get_fixed_asize p1 p2 p3 p4 p5 pairs i hi hlt).2
    have hsem2 : (strataAt P c ⟨i, hsem⟩).2 = 1 := by
      rw [← hfields'.2]
      -- hfields'.2 states getStratumD.ar = sem.2; get = get via getStratumD_eq_get then strata_get_fixed...
      have hg := getStratumD_eq_get strata i hi
      rw [hg]
      exact har1
    rw [hfields'.2, hsem2]
    simp
  · have hge : (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).length ≤ i := by omega
    rcases strata_get_var_spec p1 p2 p3 p4 p5 pairs i hi hge with ⟨hk, hget⟩
    have hget' : GeneralProfilesQ7Small.getStratumD strata i =
        GeneralProfilesQ7Small.Stratum.var (pairs[j]'(hk)).2 (pairs[j]'(hk)).1 j := by
      rw [getStratumD_eq_get strata i hi, hget]
    have hmp : pairs[j]'(hk) ∈ GeneralProfilesQ7Small.pairsOf types := by
      have : pairs[j]'(hk) ∈ pairs := List.getElem_mem hk
      simpa [pairs] using this
    have hpairj_ge : 2 ≤ (pairs[j]'(hk)).1 := pairsOf_ge_two hmp
    have hsem_eq : strataAt P c ⟨i, hsem⟩ =
        ((pairs[j]'(hk)).2, (pairs[j]'(hk)).1) := by
      apply Prod.ext
      · rw [← hfields'.1, hget']
        simp [GeneralProfilesQ7Small.Stratum.au]
      · rw [← hfields'.2, hget']
        simp [GeneralProfilesQ7Small.Stratum.ar]
    have hk' : j < pairs.length := hk
    have hkProof : k.val < pairs.length := by
      have hlenPairs : pairs.length = numPairs P c := by rw [hpairEq]; rfl
      rw [hlenPairs]; exact k.isLt
    have hpairAt : pairAt P c k = pairs.get ⟨k.val, hkProof⟩ :=
      pairAt_eq_get_of_eq P c pairs hpairEq k
    have hiff : (j == k.val) ↔
        pairAt P c k = ((pairs[j]'(hk)).1, (pairs[j]'(hk)).2) := by
      constructor
      · intro hbeq
        have hjkeq : j = k.val := Nat.beq_eq.mp hbeq
        rw [hpairAt]
        have hkget : pairs.get ⟨k.val, hkProof⟩ = pairs.get ⟨j, hk'⟩ := by
          apply congrArg (fun idx => pairs.get idx)
          exact Fin.ext hjkeq.symm
        rw [hkget, List.get_eq_getElem]
      · intro heq
        have hkget : pairs.get ⟨k.val, hkProof⟩ = pairs.get ⟨j, hk'⟩ := by
          rw [← hpairAt]
          rw [heq]
          rw [List.get_eq_getElem]
        have hival : k.val = j := by
          have hkgetE : pairs[k.val]'hkProof = pairs[j]'hk' := by
            simpa only [List.get_eq_getElem] using hkget
          exact (List.Nodup.getElem_inj hnod).mp hkgetE
        exact beq_iff_eq.mpr hival.symm
    have hiff2 : (2 ≤ (pairs[j]'(hk)).1 ∧ j = k.val) ↔
        (2 ≤ (pairs[j]'(hk)).1 ∧
          pairAt P c k = ((pairs[j]'(hk)).1, (pairs[j]'(hk)).2)) := by
      constructor
      · rintro ⟨h2', hjeq⟩
        refine ⟨h2', ?_⟩
        have hb : (j == k.val) = true := beq_iff_eq.mpr hjeq
        exact hiff.mp hb
      · rintro ⟨h2', heq⟩
        exact ⟨h2', beq_iff_eq.mp (hiff.mpr heq)⟩
    have hcondiff :
        (decide (2 ≤ (GeneralProfilesQ7Small.getStratumD strata i).ar) &&
          (GeneralProfilesQ7Small.getStratumD strata i).apid == k.val) = true ↔
        (2 ≤ (strataAt P c ⟨i, hsem⟩).2 ∧
          pairAt P c k = ((strataAt P c ⟨i, hsem⟩).2,
            (strataAt P c ⟨i, hsem⟩).1)) := by
      rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      have hapid : (GeneralProfilesQ7Small.getStratumD strata i).apid = j := by
        rw [hget']; rfl
      have har : (GeneralProfilesQ7Small.getStratumD strata i).ar = (pairs[j]'(hk)).1 := by
        rw [hget']; rfl
      have hsem2 : (strataAt P c ⟨i, hsem⟩).2 = (pairs[j]'(hk)).1 := by
        rw [hsem_eq]
      have hsem1 : (strataAt P c ⟨i, hsem⟩).1 = (pairs[j]'(hk)).2 := by
        rw [hsem_eq]
      rw [har, hapid, hsem2, hsem1]
      exact hiff2
    by_cases h2cond : 2 ≤ (strataAt P c ⟨i, hsem⟩).2 ∧
        pairAt P c k = ((strataAt P c ⟨i, hsem⟩).2, (strataAt P c ⟨i, hsem⟩).1)
    · have h1cond : (decide (2 ≤ (GeneralProfilesQ7Small.getStratumD strata i).ar) &&
          (GeneralProfilesQ7Small.getStratumD strata i).apid == k.val) = true :=
        hcondiff.mpr h2cond
      rw [if_pos h1cond, if_pos h2cond]
    · have h1cond : ¬ ((decide (2 ≤ (GeneralProfilesQ7Small.getStratumD strata i).ar) &&
          (GeneralProfilesQ7Small.getStratumD strata i).apid == k.val) = true) :=
        fun h => h2cond (hcondiff.mp h)
      rw [if_neg h1cond, if_neg h2cond]

lemma cast_list_sum_two (l : List (Nat × Nat × Nat))
    (c1 c2 : Nat × Nat × Nat → Bool) :
    ((List.map (fun e =>
      ((if c1 e then (1 : Nat) else 0) + (if c2 e then (1 : Nat) else 0)) *
        e.2.2) l).sum : ℚ) =
      (List.map (fun e =>
        ((if c1 e then (1 : ℚ) else 0) + (if c2 e then (1 : ℚ) else 0)) *
          (e.2.2 : ℚ)) l).sum := by
  induction l with
  | nil => simp
  | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      by_cases h1 : c1 e = true
      · by_cases h2 : c2 e = true
        · simp only [if_pos h1, if_pos h2]
          push_cast
          ring
        · simp only [if_pos h1, if_neg h2]
          push_cast
          ring
      · by_cases h2 : c2 e = true
        · simp only [if_neg h1, if_pos h2]
          push_cast
          ring
        · simp only [if_neg h1, if_neg h2]
          push_cast
          ring

set_option maxHeartbeats 2000000 in
lemma sum_pairRows_z
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (lf : GeneralProfilesQ7Small.Leaf)
    (k : Fin (numPairs [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))))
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
            capZCoeff [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).2
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).2 k
        else 0) =
      - ((Mbig (nOf [p1,p2,p3,p4,p5]) : Nat) : ℚ) *
          ((GeneralProfilesQ7Small.pairOccSum
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))))
            lf.pairW k.val : Nat) : ℚ) /
        (lf.L : ℚ) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let cc : GeneralProfilesQ7Small.Cell := GeneralProfilesQ7Small.cellAt ic
  let types : List GeneralProfilesQ7Small.TypeInfo :=
    typesFromRaw cc (rawStates p1 p2 p3 p4 p5)
  let pairsCheck : List (Nat × Nat) := GeneralProfilesQ7Small.pairsOf types
  let strataCheck : List GeneralProfilesQ7Small.Stratum :=
    GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 pairsCheck
  let sem : List (Nat × Nat) := strataOf P c
  let S : Nat := sem.length
  have hmap : strataCheck.map (fun s => (s.au, s.ar)) = sem :=
    strataOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hStrLen : strataCheck.length = S := by
    have hlen := congrArg List.length hmap
    simp only [List.length_map] at hlen
    exact hlen
  have hvalid := validPairW_spec strataCheck.length lf.pairW hvalidPairW
  have hvalidS : ∀ e ∈ lf.pairW, e.1 < S ∧ e.2.1 < S := by
    intro e he
    have h := hvalid e he
    have h2 : e.2.1 < strataCheck.length := h.2
    rw [hStrLen] at h2
    exact ⟨lt_of_le_of_lt h.1 h2, h2⟩
  have hLne : (lf.L : ℚ) ≠ 0 := by
    have h1' : (0 : ℚ) < (lf.L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt h1'
  let g : Nat → Nat → ℚ := fun a b =>
    if ha : a < S then
      if hb : b < S then
        if h : capRowNonempty P c ⟨a, ha⟩ ⟨b, hb⟩ = true then
          capZCoeff P c (strataAt P c ⟨a, ha⟩).1 (strataAt P c ⟨a, ha⟩).2
            (strataAt P c ⟨b, hb⟩).1 (strataAt P c ⟨b, hb⟩).2 k
        else 0
      else 0
    else 0
  have hterm : ∀ (a b : Fin S),
      (if h : capRowNonempty P c a b = true then
          (- ((pairWAt lf.pairW a.val b.val : Nat) : ℚ) / (lf.L : ℚ)) *
            capZCoeff P c (strataAt P c a).1 (strataAt P c a).2
              (strataAt P c b).1 (strataAt P c b).2 k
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
            capZCoeff P c (strataAt P c ia).1 (strataAt P c ia).2
              (strataAt P c ib).1 (strataAt P c ib).2 k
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
        (Mbig (nOf P) : ℚ) *
          (((if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar &&
              (GeneralProfilesQ7Small.getStratumD strataCheck e.1).apid == k.val
            then (1 : ℚ) else 0) +
           (if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar &&
              (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).apid == k.val
            then (1 : ℚ) else 0)) * (e.2.2 : ℚ)) := by
    intro e he
    have heS := hvalidS e he
    have hle := (validPairW_spec strataCheck.length lf.pairW hvalidPairW e he).1
    have hia : e.1 < strataCheck.length := by rw [hStrLen]; exact heS.1
    have hib : e.2.1 < strataCheck.length := by rw [hStrLen]; exact heS.2
    let a : Fin S := ⟨e.1, heS.1⟩
    let b : Fin S := ⟨e.2.1, heS.2⟩
    have hg : g e.1 e.2.1 =
        (if h : capRowNonempty P c a b = true then
          capZCoeff P c (strataAt P c a).1 (strataAt P c a).2
            (strataAt P c b).1 (strataAt P c b).2 k
        else 0) := by
      dsimp only [g, a, b]
      rw [dif_pos heS.1, dif_pos heS.2]
    rw [hg]
    by_cases hact : capRowNonempty P c a b = true
    · rw [dif_pos hact]
      have hoccA := stratum_occ_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 k e.1 hia
      have hoccB := stratum_occ_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 k e.2.1 hib
      dsimp only at hoccA hoccB
      have hcapZ : capZCoeff P c (strataAt P c a).1 (strataAt P c a).2
            (strataAt P c b).1 (strataAt P c b).2 k =
          (Mbig (nOf P) : ℚ) *
            ((if 2 ≤ (strataAt P c a).2 ∧
                pairAt P c k = ((strataAt P c a).2, (strataAt P c a).1)
              then (1 : ℚ) else 0) +
             (if 2 ≤ (strataAt P c b).2 ∧
                pairAt P c k = ((strataAt P c b).2, (strataAt P c b).1)
              then (1 : ℚ) else 0)) := by
        unfold capZCoeff
        by_cases ha1 : (2 ≤ (strataAt P c a).2 ∧
            pairAt P c k = ((strataAt P c a).2, (strataAt P c a).1))
        · by_cases hb1 : (2 ≤ (strataAt P c b).2 ∧
              pairAt P c k = ((strataAt P c b).2, (strataAt P c b).1))
          · simp only [if_pos ha1, if_pos hb1]
            ring
          · simp only [if_pos ha1, if_neg hb1]
            ring
        · by_cases hb1 : (2 ≤ (strataAt P c b).2 ∧
              pairAt P c k = ((strataAt P c b).2, (strataAt P c b).1))
          · simp only [if_neg ha1, if_pos hb1]
            ring
          · simp only [if_neg ha1, if_neg hb1]
            ring
      have hAq : ((if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strataCheck e.1).apid == k.val
          then (1 : Nat) else 0) : ℚ) =
          (if 2 ≤ (strataAt P c a).2 ∧
              pairAt P c k = ((strataAt P c a).2, (strataAt P c a).1)
            then (1 : ℚ) else 0) := by
        have hcast := congrArg (fun n : Nat => (n : ℚ)) hoccA
        simpa [strataCheck, pairsCheck, types, cc, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hcast
      have hBq : ((if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).apid == k.val
          then (1 : Nat) else 0) : ℚ) =
          (if 2 ≤ (strataAt P c b).2 ∧
              pairAt P c k = ((strataAt P c b).2, (strataAt P c b).1)
            then (1 : ℚ) else 0) := by
        have hcast := congrArg (fun n : Nat => (n : ℚ)) hoccB
        simpa [strataCheck, pairsCheck, types, cc, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero] using hcast
      rw [hcapZ, ← hAq, ← hBq]
      push_cast
      ring
    · have hactf : capRowNonempty P c a b = false := Bool.eq_false_iff.mpr hact
      rw [dif_neg hact]
      have hzero := capZCoeff_eq_zero_of_not_nonempty (p := P) (c := c)
        (ia := a) (ib := b) hle hactf k
      have h2 := capRowNonempty_not_two (p := P) (c := c) (ia := a) (ib := b) hle hactf
      have hsa_ar : (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar =
          (strataAt P c a).2 := by
        have hf := getStratumD_fields_eq_sem strataCheck sem hmap e.1 hia
        have := hf.2
        simpa [a, strataAt, sem] using this
      have hsb_ar : (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar =
          (strataAt P c b).2 := by
        have hf := getStratumD_fields_eq_sem strataCheck sem hmap e.2.1 hib
        have := hf.2
        simpa [b, strataAt, sem] using this
      have hna : ¬ 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar := by
        rw [hsa_ar]; exact fun hh => h2 (Or.inl hh)
      have hnb : ¬ 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar := by
        rw [hsb_ar]; exact fun hh => h2 (Or.inr hh)
      have hfa : (if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strataCheck e.1).apid == k.val
          then (1 : ℚ) else 0) = 0 := by
        simp [hna]
      have hfb : (if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).apid == k.val
          then (1 : ℚ) else 0) = 0 := by
        simp [hnb]
      rw [hfa, hfb]
      simp [hzero]
  have hstep2 :
      (∑ ia : Fin S, ∑ ib : Fin S,
        ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) * g ia.val ib.val) =
      (Mbig (nOf P) : ℚ) *
        ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ) := by
    rw [sum_pairWAt_mul lf.pairW S hvalidS g]
    have hmapeq : lf.pairW.map (fun e => (e.2.2 : ℚ) * g e.1 e.2.1) =
        lf.pairW.map (fun e =>
          (Mbig (nOf P) : ℚ) *
            (((if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar &&
                (GeneralProfilesQ7Small.getStratumD strataCheck e.1).apid == k.val
              then (1 : ℚ) else 0) +
             (if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar &&
                (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).apid == k.val
              then (1 : ℚ) else 0)) * (e.2.2 : ℚ))) := by
      apply List.map_congr_left
      intro e he
      exact hgval e he
    rw [hmapeq]
    rw [pairOccSum_eq_sum_map]
    rw [cast_list_sum_two lf.pairW
      (fun e => (2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar &&
        (GeneralProfilesQ7Small.getStratumD strataCheck e.1).apid == k.val))
      (fun e => (2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar &&
        (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).apid == k.val))]
    have hlistmul : ∀ {α : Type} (l : List α) (f : α → ℚ),
        (l.map (fun x => (Mbig (nOf P) : ℚ) * f x)).sum =
          (Mbig (nOf P) : ℚ) * (l.map f).sum := by
      intro α l f
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    exact hlistmul (α := Nat × Nat × Nat) (l := lf.pairW)
      (f := fun e =>
        ((if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strataCheck e.1).apid == k.val
           then (1 : ℚ) else 0) +
         (if 2 ≤ (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).ar &&
            (GeneralProfilesQ7Small.getStratumD strataCheck e.2.1).apid == k.val
           then (1 : ℚ) else 0)) * (e.2.2 : ℚ))
  calc
    (∑ ia : Fin (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
      ∑ ib : Fin (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
        if h : capRowNonempty [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia ib = true then
          (- ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) / (lf.L : ℚ)) *
            capZCoeff [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic))
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).2
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).1
              (strataAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).2 k
        else 0)
      = - (1 / (lf.L : ℚ)) * (∑ ia : Fin S, ∑ ib : Fin S,
          ((pairWAt lf.pairW ia.val ib.val : Nat) : ℚ) * g ia.val ib.val) := hstep1
    _ = - (1 / (lf.L : ℚ)) *
        ((Mbig (nOf P) : ℚ) *
          ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ)) := by
          rw [hstep2]
    _ = - ((Mbig (nOf [p1,p2,p3,p4,p5]) : Nat) : ℚ) *
          ((GeneralProfilesQ7Small.pairOccSum
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5))))
            lf.pairW k.val : Nat) : ℚ) /
        (lf.L : ℚ) := by
          field_simp [hLne]
          ring

end

end Q7Small
end GeneralProfilesD7
