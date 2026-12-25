import NumericalSemigroup.M3DirectBridge

/-!
# Objective/margin alignment for direct LP certificates
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma typeCapSum_map_toCoreType (tys : List TypeInfo) (typeW : List Nat)
    (hlen : typeW.length = tys.length) :
    ((GeneralProfilesQ7Small.typeCapSum (tys.map toCoreType) typeW : Nat) : ℚ) =
      ∑ i : Fin tys.length,
        (typeW.getD i.val 0 : ℚ) * ((((tys.get i).cap : Nat)) : ℚ) := by
  induction tys generalizing typeW with
  | nil =>
      cases typeW with
      | nil => simp [GeneralProfilesQ7Small.typeCapSum]
      | cons w ws => simp at hlen
  | cons t ts ih =>
      cases typeW with
      | nil => simp at hlen
      | cons w ws =>
          have hlen' : ws.length = ts.length := by simpa using hlen
          simp only [List.map_cons, List.length_cons, GeneralProfilesQ7Small.typeCapSum]
          rw [Nat.cast_add, ih ws hlen', Fin.sum_univ_succ]
          congr 1
          · simp [toCoreType]

lemma typeCapSum_aligned (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) (typeW : List Nat)
    (hlenT : typeW.length = (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).length) :
    ((GeneralProfilesQ7Small.typeCapSum
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
        typeW : Nat) : ℚ) =
      ∑ ti : Fin (numTypes [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
        (typeW.getD ti.val 0 : ℚ) *
          (((typeAt [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ti).cap : Nat) : ℚ) := by
  set c := toModelCell (GeneralProfilesQ7Small.cellAt ic) with hcdef
  have hEq := typesFromRaw_eq_typesOf p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hlenmap : typeW.length =
      (typesOf [p1,p2,p3,p4,p5] c).length := by
    rw [hcdef]; simpa [hEq] using hlenT
  have h1' := typeCapSum_map_toCoreType (typesOf [p1,p2,p3,p4,p5] c) typeW hlenmap
  rw [hEq]
  rw [h1']
  have hsum : (∑ i : Fin (typesOf [p1,p2,p3,p4,p5] c).length,
      (typeW.getD i.val 0 : ℚ) *
        ((((typesOf [p1,p2,p3,p4,p5] c).get i).cap : Nat) : ℚ)) =
      ∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
        (typeW.getD ti.val 0 : ℚ) *
          (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ) := by
    rfl
  exact hsum

lemma rsumCap_eq_sum_fin (n : Nat) (rsumW : List Nat) :
    ((GeneralProfilesQ7Small.rsumCap n rsumW : Nat) : ℚ) =
      ∑ ri : Fin 6, (rsumW.getD ri.val 0 : ℚ) *
        ((GeneralProfilesQ7Small.binom (n + ri.val) (ri.val + 2) : Nat) : ℚ) := by
  unfold GeneralProfilesQ7Small.rsumCap
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (rsumW.getD i 0 : ℚ) *
      ((GeneralProfilesQ7Small.binom (n + i) (i + 2) : Nat) : ℚ)) 6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma h2CapAux_cast (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1) :
    ∀ (l : List (Nat × Nat)), validHGroup l = true →
      ((GeneralProfilesQ7Small.h2CapAux p1 p2 p3 p4 p5 l : Nat) : ℚ) =
        (l.map (fun q =>
          (q.2 : ℚ) *
            (((((H1 [p1,p2,p3,p4,p5] q.1 + 1 : Nat)) : ℚ) *
              ((H1 [p1,p2,p3,p4,p5] q.1 : Nat) : ℚ))))).sum := by
  intro l
  induction l with
  | nil => intro h; simp [GeneralProfilesQ7Small.h2CapAux]
  | cons q rest ih =>
      intro hv
      rcases q with ⟨w,N⟩
      simp only [validHGroup, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hw1, hw6⟩, hrest⟩
      have hH1 := H1_cons5_eq p1 p2 p3 p4 p5 w hp1 hw1 hw6
      unfold GeneralProfilesQ7Small.h2CapAux
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.cast_add, ih hrest]
      simp only [hH1]
      push_cast
      ring

lemma h2Cap_eq_sum_hWeight (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (hW : List (List (Nat × Nat))) (hlenH : hW.length = 6)
    (hvH : validHList hW = true) :
    ((GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat) : ℚ) =
      ∑ wi : Fin 6,
        ((hWeight hW 0 (wi.val + 1) : Nat) : ℚ) *
          ((((H1 [p1,p2,p3,p4,p5] (wi.val + 1) + 1 : Nat) : ℚ) *
            ((H1 [p1,p2,p3,p4,p5] (wi.val + 1) : Nat) : ℚ))) := by
  unfold GeneralProfilesQ7Small.h2Cap
  have hvalid0 : validHGroup (hW.getD 0 []) = true :=
    validHGroup_of_lt hlenH hvH (by norm_num)
  have hcast := h2CapAux_cast p1 p2 p3 p4 p5 hp1 (hW.getD 0 []) hvalid0
  rw [hcast]
  let f : Nat → ℚ := fun w =>
    ((((H1 [p1,p2,p3,p4,p5] w + 1 : Nat) : ℚ) *
      ((H1 [p1,p2,p3,p4,p5] w : Nat) : ℚ)))
  have hsum := sum_fin6_hWeightList (hW.getD 0 []) hvalid0 f
  -- hsum gives ∑ wi hWeightList * f = list sum
  symm
  trans (∑ wi : Fin 6, ((hWeightList (hW.getD 0 []) (wi.val + 1) : Nat) : ℚ) *
      f (wi.val + 1))
  · apply Finset.sum_congr rfl
    intro wi _
    rw [hWeight]
  · exact hsum

end

end Q7Small
end GeneralProfilesD7
