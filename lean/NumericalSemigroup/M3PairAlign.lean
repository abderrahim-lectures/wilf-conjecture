import NumericalSemigroup.M3TypeAlign

/-!
# Alignment of active pairs and strata between the checker and the model
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma anyTypeAt_eq_bvNonempty (types : List GeneralProfilesD7.Q7Small.TypeInfo)
    (r j : Nat) :
    GeneralProfilesQ7Small.anyTypeAt r j (types.map toCoreType) =
      bvNonempty types r j := by
  induction types with
  | nil => rfl
  | cons t ts ih =>
      simp [List.map_cons, GeneralProfilesQ7Small.anyTypeAt, bvNonempty, toCoreType, ih]

lemma pairsOf_typesFromRaw_eq (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) :
    GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)) =
      pairsOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  rw [typesFromRaw_eq_typesOf p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
  unfold GeneralProfilesQ7Small.pairsOf GeneralProfilesQ7Small.pairsForR pairsOf
  apply flatMap_congr'
  intro i hi
  simp only [GeneralProfilesQ7Small.pairsForR]
  apply filterMap_congr_list
  intro k hk
  by_cases hb : bvNonempty (typesOf [p1,p2,p3,p4,p5]
      (toModelCell (GeneralProfilesQ7Small.cellAt ic))) (i + 2) (i + 2 + k) = true
  · have ha : GeneralProfilesQ7Small.anyTypeAt (i + 2) (i + 2 + k)
        ((typesOf [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))).map toCoreType) = true := by
      rw [anyTypeAt_eq_bvNonempty]
      exact hb
    simp [hb, ha]
  · have hb' : bvNonempty (typesOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))) (i + 2) (i + 2 + k) = false :=
      Bool.eq_false_iff.mpr hb
    have ha : GeneralProfilesQ7Small.anyTypeAt (i + 2) (i + 2 + k)
        ((typesOf [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))).map toCoreType) = false := by
      rw [anyTypeAt_eq_bvNonempty]
      exact hb'
    simp [hb', ha]

lemma fixedStrata_pairs (p1 p2 p3 p4 p5 : Nat) :
    (GeneralProfilesQ7Small.fixedStrata p1 p2 p3 p4 p5).map
        (fun s => (s.au, s.ar)) =
      (supp [p1,p2,p3,p4,p5]).map (fun u => (u, 1)) := by
  unfold GeneralProfilesQ7Small.fixedStrata supp bCount
  simp only [List.map_append, List.map_cons, List.map_nil, List.filter_cons]
  by_cases h1 : 0 < p1 - 1 <;> by_cases h2 : 0 < p2 <;>
    by_cases h3 : 0 < p3 <;> by_cases h4 : 0 < p4 <;>
    by_cases h5 : 0 < p5 <;>
    simp [h1, h2, h3, h4, h5, GeneralProfilesQ7Small.Stratum.au,
      GeneralProfilesQ7Small.Stratum.ar]

lemma varStrataAux_pairs : ∀ (ps : List (Nat × Nat)) (k : Nat),
    (GeneralProfilesQ7Small.varStrataAux ps k).map (fun s => (s.au, s.ar)) =
      ps.map (fun q => (q.2, q.1))
  | [], k => rfl
  | (r,j) :: rest, k => by
      unfold GeneralProfilesQ7Small.varStrataAux
      simp only [List.map_cons]
      rw [varStrataAux_pairs rest (k+1)]
      rfl

lemma strataOf_core_pairs (p1 p2 p3 p4 p5 : Nat) (ps : List (Nat × Nat)) :
    (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5 ps).map
        (fun s => (s.au, s.ar)) =
      (supp [p1,p2,p3,p4,p5]).map (fun u => (u, 1)) ++
        ps.map (fun q => (q.2, q.1)) := by
  unfold GeneralProfilesQ7Small.strataOf
  rw [List.map_append, fixedStrata_pairs, varStrataAux_pairs]

lemma strataOf_typesFromRaw_eq (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) :
    (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5)))).map
        (fun s => (s.au, s.ar)) =
      strataOf [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt ic)) := by
  rw [strataOf_core_pairs, pairsOf_typesFromRaw_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24]
  rfl

end

end Q7Small
end GeneralProfilesD7
