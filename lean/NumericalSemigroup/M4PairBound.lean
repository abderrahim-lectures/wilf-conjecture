import NumericalSemigroup.M4PairAlg

/-!
# Per-entry bound for the capacity-row objective
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-- Per-entry nonnegative contribution to `pairObjAux`. -/
def pairEntryAdj (n Mbig : Nat) (strata : List Stratum) (fixed : List (Nat × Nat))
    (e : Nat × Nat × Nat) : Nat :=
  let sa := getStratumD strata e.1
  let sb := getStratumD strata e.2.1
  let u := sa.au
  let ra := sa.ar
  let v := sb.au
  let s := sb.ar
  let t := ra + s
  let Bt := binom (n + t - 2) t
  let cb := (if ra == 1 then sa.asize else 0) + (if s == 1 then sb.asize else 0)
  let nz := (if 2 ≤ ra then 1 else 0) + (if 2 ≤ s then 1 else 0)
  let fva := if 2 ≤ ra then GeneralProfilesQ7Small.fixedVal fixed sa.apid else 0
  let fvb := if 2 ≤ s then GeneralProfilesQ7Small.fixedVal fixed sb.apid else 0
  Bt + 1 - cb + nz * Mbig - Mbig * (fva + fvb)

lemma pairObjAux_eq_sum_map (n Mbig : Nat) (strata : List Stratum)
    (fixed : List (Nat × Nat)) :
    ∀ (pw : List (Nat × Nat × Nat)),
      (GeneralProfilesQ7Small.pairObjAux n Mbig strata fixed pw : ℚ) =
        (pw.map (fun e => (e.2.2 : ℚ) * (pairEntryAdj n Mbig strata fixed e : ℚ))).sum := by
  intro pw
  induction pw with
  | nil => simp [GeneralProfilesQ7Small.pairObjAux]
  | cons e rest ih =>
      rcases e with ⟨ia, ib, N⟩
      simp only [GeneralProfilesQ7Small.pairObjAux, List.map_cons, List.sum_cons]
      rw [← ih]
      unfold pairEntryAdj
      push_cast
      rfl

/-! ## Component alignment for arbitrary strata indices -/

lemma strataCheck_components (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length) :
    let hsem : i < (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
      rw [← strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
      exact hi
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).au =
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).1 ∧
      (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).ar =
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).2 := by
  intro hsem
  have hmap := strataOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have h := getStratumD_fields_eq_sem
    (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))))
    (strataOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)))
    hmap i hi
  simpa [strataAt, hsem] using h

lemma strataCheck_ar_bounds_d (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length) :
    1 ≤ (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).ar ∧
      (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).ar ≤ 7 := by
  have h := strataCheck_ar_bounds p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 i hi
  rw [getStratumD_eq_get _ i hi]
  exact h

lemma strataCheck_asize_align (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length)
    (har1 : (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).ar = 1) :
    let hsem : i < (strataOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length := by
      rw [← strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
      exact hi
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).asize =
      bCount [p1,p2,p3,p4,p5]
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).1 := by
  intro hsem
  have h1' : ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar = 1 := by
    rw [← getStratumD_eq_get _ i hi]
    exact har1
  have hasize := strataCheck_asize_of_ar_one p1 p2 p3 p4 p5 ic i hi h1'
  have hau := (strataCheck_components p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 i hi).1
  have hau' : ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).au =
      (strataAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ⟨i, hsem⟩).1 := by
    rw [← getStratumD_eq_get _ i hi]
    exact hau
  rw [getStratumD_eq_get _ i hi]
  rw [hasize, hau']

lemma strataCheck_apid_lt_d (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (i : Nat)
    (hi : i < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length)
    (har2 : 2 ≤ (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).ar) :
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) i).apid <
      numPairs [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  have h2' : 2 ≤ ((GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).get ⟨i, hi⟩).ar := by
    rw [← getStratumD_eq_get _ i hi]
    exact har2
  rw [getStratumD_eq_get _ i hi]
  exact (strataCheck_var_apid_lt p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 i hi h2').2


lemma strataCheck_components_fin (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (a : Fin (strataOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length) :
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).au =
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a).1 ∧
      (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).ar =
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a).2 := by
  have hi : a.val < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))).length := by
    rw [strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
    exact a.isLt
  have h := strataCheck_components p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a.val hi
  constructor
  · convert h.1 using 2
  · convert h.2 using 2

lemma strataCheck_asize_fin (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (a : Fin (strataOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length)
    (har1 : (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).ar = 1) :
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).asize =
      bCount [p1,p2,p3,p4,p5]
        (strataAt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a).1 := by
  have hi : a.val < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))).length := by
    rw [strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
    exact a.isLt
  have h := strataCheck_asize_align p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a.val hi har1
  convert h using 2

lemma strataCheck_ar_fin (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (a : Fin (strataOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length) :
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).ar =
      (strataAt [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a).2 :=
  (strataCheck_components_fin p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a).2

lemma strataCheck_apid_lt_fin (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (a : Fin (strataOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length)
    (har2 : 2 ≤ (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).ar) :
    (getStratumD (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))) a.val).apid <
      numPairs [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  have hi : a.val < (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))).length := by
    rw [strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
    exact a.isLt
  exact strataCheck_apid_lt_d p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a.val hi har2

lemma capRhs_cast (p : List Nat) (c : Cell) (u r v s : Nat) :
    capRhs p c u r v s =
      (Br p (r + s) : ℚ) + 1 -
        (((if r = 1 then bCount p u else 0) +
          (if s = 1 then bCount p v else 0) : Nat) : ℚ) +
        ((((if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0)) : Nat) : ℚ) *
          (Mbig (nOf p) : ℚ) := by
  unfold capRhs
  dsimp only
  push_cast
  ring

lemma bool_beq_one_if (r x y : Nat) :
    (if r == 1 then x else y) = (if r = 1 then x else y) := by
  by_cases h : r = 1 <;> simp [h, Nat.beq_eq]

set_option maxHeartbeats 2000000 in
lemma pair_entry_sem_le_adj
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (fixed : List (Nat × Nat)) (hvals : FixedSpec fixed)
    (a b : Fin (strataOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length)
    (N : Nat) (hle : a.val ≤ b.val) :
    ((if h : capRowNonempty [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a b = true then
        capRhs [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic))
          (strataAt [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a).1
          (strataAt [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) a).2
          (strataAt [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) b).1
          (strataAt [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) b).2
      else (0 : ℚ)) -
      (Mbig (nOf [p1,p2,p3,p4,p5]) : ℚ) *
        ((stratumFixedVal fixed
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5)))) a.val +
          stratumFixedVal fixed
            (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
              (GeneralProfilesQ7Small.pairsOf
                (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                  (rawStates p1 p2 p3 p4 p5)))) b.val : Nat) : ℚ))
    ≤ ((pairEntryAdj (nOf5 p1 p2 p3 p4 p5) (Mbig (nOf [p1,p2,p3,p4,p5]))
          (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
            (GeneralProfilesQ7Small.pairsOf
              (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                (rawStates p1 p2 p3 p4 p5))))
          fixed (a.val, b.val, N) : Nat) : ℚ) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let strataCheck := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))
  let n : Nat := nOf5 p1 p2 p3 p4 p5
  have hn_eq : n = nOf P := by
    dsimp only [n, P]; rw [nOf_cons5]; rfl
  have hcomp_a := strataCheck_components_fin p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a
  have hcomp_b := strataCheck_components_fin p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 b
  let sa := getStratumD strataCheck a.val
  let sb := getStratumD strataCheck b.val
  have hau_a : sa.au = (strataAt P c a).1 := by
    dsimp only [sa, strataCheck, P, c]; exact hcomp_a.1
  have har_a : sa.ar = (strataAt P c a).2 := by
    dsimp only [sa, strataCheck, P, c]; exact hcomp_a.2
  have hau_b : sb.au = (strataAt P c b).1 := by
    dsimp only [sb, strataCheck, P, c]; exact hcomp_b.1
  have har_b : sb.ar = (strataAt P c b).2 := by
    dsimp only [sb, strataCheck, P, c]; exact hcomp_b.2
  have hi_a : a.val < strataCheck.length := by
    dsimp only [strataCheck]
    rw [strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
    exact a.isLt
  have hi_b : b.val < strataCheck.length := by
    dsimp only [strataCheck]
    rw [strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
    exact b.isLt
  have hb_a := strataCheck_ar_bounds_d p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a.val hi_a
  have hb_b := strataCheck_ar_bounds_d p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 b.val hi_b
  have har_lo_a : 1 ≤ sa.ar := by dsimp only [sa, strataCheck]; exact hb_a.1
  have har_hi_a : sa.ar ≤ 7 := by dsimp only [sa, strataCheck]; exact hb_a.2
  have har_lo_b : 1 ≤ sb.ar := by dsimp only [sb, strataCheck]; exact hb_b.1
  have har_hi_b : sb.ar ≤ 7 := by dsimp only [sb, strataCheck]; exact hb_b.2
  -- binomial alignment
  have hBt : binom (n + (sa.ar + sb.ar) - 2) (sa.ar + sb.ar) =
      Br P ((strataAt P c a).2 + (strataAt P c b).2) := by
    have h := binom_Br_align p1 p2 p3 p4 p5 hn3 hn5 (sa.ar + sb.ar)
      (by omega) (by omega)
    rw [har_a, har_b] at h
    have hn' : nOf5 p1 p2 p3 p4 p5 = nOf P := by rw [nOf_cons5]; rfl
    rw [hn'] at h
    rw [har_a, har_b, hn_eq]
    exact h
  -- cb alignment
  have hcb_a : (if sa.ar == 1 then sa.asize else 0) =
      (if (strataAt P c a).2 = 1 then bCount P (strataAt P c a).1 else 0) := by
    rw [bool_beq_one_if, har_a]
    by_cases hh : (strataAt P c a).2 = 1
    · simp only [hh, if_true]
      have har1 : sa.ar = 1 := by rw [har_a]; exact hh
      exact strataCheck_asize_fin p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 a har1
    · simp [hh]
  have hcb_b : (if sb.ar == 1 then sb.asize else 0) =
      (if (strataAt P c b).2 = 1 then bCount P (strataAt P c b).1 else 0) := by
    rw [bool_beq_one_if, har_b]
    by_cases hh : (strataAt P c b).2 = 1
    · simp only [hh, if_true]
      have har1 : sb.ar = 1 := by rw [har_b]; exact hh
      exact strataCheck_asize_fin p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 b har1
    · simp [hh]
  have hcb : (if sa.ar == 1 then sa.asize else 0) + (if sb.ar == 1 then sb.asize else 0)
      = (if (strataAt P c a).2 = 1 then bCount P (strataAt P c a).1 else 0) +
        (if (strataAt P c b).2 = 1 then bCount P (strataAt P c b).1 else 0) := by
    rw [hcb_a, hcb_b]
  have hnz : (if 2 ≤ sa.ar then 1 else 0) + (if 2 ≤ sb.ar then 1 else 0)
      = (if 2 ≤ (strataAt P c a).2 then 1 else 0) +
        (if 2 ≤ (strataAt P c b).2 then 1 else 0) := by
    rw [har_a, har_b]
  have hsfva : stratumFixedVal fixed strataCheck a.val =
      (if 2 ≤ sa.ar then GeneralProfilesQ7Small.fixedVal fixed sa.apid else 0) := rfl
  have hsfvb : stratumFixedVal fixed strataCheck b.val =
      (if 2 ≤ sb.ar then GeneralProfilesQ7Small.fixedVal fixed sb.apid else 0) := rfl
  by_cases hact : capRowNonempty P c a b = true
  · rw [dif_pos hact]
    rw [capRhs_cast]
    unfold pairEntryAdj
    dsimp only
    rw [← hBt, hcb, hnz, hsfva, hsfvb, har_a, har_b]
    have hNat := nat_sub_sub_cast_ge
      (binom (n + ((strataAt P c a).2 + (strataAt P c b).2) - 2)
        ((strataAt P c a).2 + (strataAt P c b).2) + 1)
      ((if (strataAt P c a).2 = 1 then bCount P (strataAt P c a).1 else 0) +
        (if (strataAt P c b).2 = 1 then bCount P (strataAt P c b).1 else 0))
      (((if 2 ≤ (strataAt P c a).2 then 1 else 0) +
        (if 2 ≤ (strataAt P c b).2 then 1 else 0)) * Mbig (nOf P))
      (Mbig (nOf P) * ((if 2 ≤ (strataAt P c a).2 then
          GeneralProfilesQ7Small.fixedVal fixed sa.apid else 0) +
        (if 2 ≤ (strataAt P c b).2 then
          GeneralProfilesQ7Small.fixedVal fixed sb.apid else 0)))
    convert hNat using 3 <;> push_cast <;> ring
  · have hactf : capRowNonempty P c a b = false := Bool.eq_false_iff.mpr hact
    have hnot2 := capRowNonempty_not_two hle hactf
    rw [dif_neg hact]
    have hza : stratumFixedVal fixed strataCheck a.val = 0 := by
      rw [hsfva, har_a]
      have hna : ¬ 2 ≤ (strataAt P c a).2 := fun hh => hnot2 (Or.inl hh)
      simp [hna]
    have hzb : stratumFixedVal fixed strataCheck b.val = 0 := by
      rw [hsfvb, har_b]
      have hnb : ¬ 2 ≤ (strataAt P c b).2 := fun hh => hnot2 (Or.inr hh)
      simp [hnb]
    rw [hza, hzb]
    push_cast
    have hnn : (0 : ℚ) ≤ ((pairEntryAdj (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf [p1,p2,p3,p4,p5])) strataCheck fixed (a.val, b.val, N) : Nat) : ℚ) := by
      positivity
    linarith

end

end Q7Small
end GeneralProfilesD7
