import NumericalSemigroup.M3Bounds

/-!
# Alignment of the checker type list `typesFromRaw` with the semantic `typesOf`
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma choose_eq_zero_of_b_zero {b c : Nat} (hb : b = 0) (hc : 0 < c) :
    Nat.choose (b + c - 1) c = 0 := by
  rw [hb]
  apply Nat.choose_eq_zero_of_lt
  omega

lemma bCount_cons5_one (p1 p2 p3 p4 p5 : Nat) :
    bCount [p1,p2,p3,p4,p5] 1 = p1 - 1 := by
  have := bCount_cons5 p1 p2 p3 p4 p5 1 (by omega)
  simpa using this

lemma bCount_cons5_two (p1 p2 p3 p4 p5 : Nat) :
    bCount [p1,p2,p3,p4,p5] 2 = p2 := by
  have := bCount_cons5 p1 p2 p3 p4 p5 2 (by omega)
  simpa using this

lemma bCount_cons5_three (p1 p2 p3 p4 p5 : Nat) :
    bCount [p1,p2,p3,p4,p5] 3 = p3 := by
  have := bCount_cons5 p1 p2 p3 p4 p5 3 (by omega)
  simpa using this

lemma bCount_cons5_four (p1 p2 p3 p4 p5 : Nat) :
    bCount [p1,p2,p3,p4,p5] 4 = p4 := by
  have := bCount_cons5 p1 p2 p3 p4 p5 4 (by omega)
  simpa using this

lemma bCount_cons5_five (p1 p2 p3 p4 p5 : Nat) :
    bCount [p1,p2,p3,p4,p5] 5 = p5 := by
  have := bCount_cons5 p1 p2 p3 p4 p5 5 (by omega)
  simpa using this

lemma capOf_zero_of_not_all (p1 p2 p3 p4 p5 : Nat) (cu : List Nat)
    (hall : ∀ x ∈ cu, x ∈ ([1,2,3,4,5] : List Nat))
    (hnot : List.all cu (fun u => decide (0 < bCount [p1,p2,p3,p4,p5] u)) = false) :
    capOf [p1,p2,p3,p4,p5] cu = 0 := by
  rw [capOf_cons5_counts]
  have hwit := List.all_eq_false.mp hnot
  rcases hwit with ⟨x, hx, hxP⟩
  have hxPfalse : decide (0 < bCount [p1,p2,p3,p4,p5] x) = false := by
    cases h : decide (0 < bCount [p1,p2,p3,p4,p5] x) <;> simp_all
  have hbx : bCount [p1,p2,p3,p4,p5] x = 0 := by
    have h : ¬ 0 < bCount [p1,p2,p3,p4,p5] x := of_decide_eq_false hxPfalse
    omega
  have hxcount : 0 < cu.count x := List.count_pos_iff.mpr hx
  have hx5 : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
    have := hall x hx
    simp at this
    omega
  unfold capChooseProd
  rcases hx5 with rfl | rfl | rfl | rfl | rfl
  · have hb : p1 - 1 = 0 := by
      rw [bCount_cons5_one] at hbx; exact hbx
    have hf : Nat.choose (p1 - 1 + cu.count 1 - 1) (cu.count 1) = 0 :=
      choose_eq_zero_of_b_zero hb hxcount
    simp [hf]
  · have hb : p2 = 0 := by
      rw [bCount_cons5_two] at hbx; exact hbx
    have hf : Nat.choose (p2 + cu.count 2 - 1) (cu.count 2) = 0 :=
      choose_eq_zero_of_b_zero hb hxcount
    simp [hf]
  · have hb : p3 = 0 := by
      rw [bCount_cons5_three] at hbx; exact hbx
    have hf : Nat.choose (p3 + cu.count 3 - 1) (cu.count 3) = 0 :=
      choose_eq_zero_of_b_zero hb hxcount
    simp [hf]
  · have hb : p4 = 0 := by
      rw [bCount_cons5_four] at hbx; exact hbx
    have hf : Nat.choose (p4 + cu.count 4 - 1) (cu.count 4) = 0 :=
      choose_eq_zero_of_b_zero hb hxcount
    simp [hf]
  · have hb : p5 = 0 := by
      rw [bCount_cons5_five] at hbx; exact hbx
    have hf : Nat.choose (p5 + cu.count 5 - 1) (cu.count 5) = 0 :=
      choose_eq_zero_of_b_zero hb hxcount
    simp [hf]

lemma filterMap_filter_eq_of_none {α β : Type} (p : α → Bool)
    (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, p a = false → f a = none) →
      (l.filter p).filterMap f = l.filterMap f := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons a t ih =>
      intro h
      have htail : ∀ x ∈ t, p x = false → f x = none :=
        fun x hx => h x (by simp [hx])
      by_cases hp : p a = true
      · have hfilt : (a :: t).filter p = a :: t.filter p := by simp [hp]
        rw [hfilt, List.filterMap_cons, List.filterMap_cons]
        cases hfa : f a with
        | none => simp [hfa, ih htail]
        | some b => simp [hfa, ih htail]
      · have hpf : p a = false := by cases h : p a <;> simp_all
        have hfa : f a = none := h a (by simp) hpf
        have hfilt : (a :: t).filter p = t.filter p := by simp [hpf]
        rw [hfilt, List.filterMap_cons, hfa]
        simp [ih htail]

lemma rawStatesCu_eq_supp (p1 p2 p3 p4 p5 : Nat) :
    rawStatesCu p1 p2 p3 p4 p5 allCu =
      (List.range 6).flatMap (fun i =>
        (enumCWR (supp [p1,p2,p3,p4,p5]) (i + 2)).filterMap
          (stepCu p1 p2 p3 p4 p5)) := by
  unfold rawStatesCu allCu
  rw [List.filterMap_flatMap]
  apply flatMap_congr'
  intro i hi
  let P : Nat → Bool := fun u => decide (0 < bCount [p1,p2,p3,p4,p5] u)
  let Q : List Nat → Bool := fun cu => List.all cu P
  have hsupp : supp [p1,p2,p3,p4,p5] = [1,2,3,4,5].filter P := rfl
  rw [hsupp, enumCWR_filter P [1,2,3,4,5] (i + 2)]
  have hcond : ∀ cu ∈ enumCWR [1,2,3,4,5] (i + 2),
      Q cu = false → stepCu p1 p2 p3 p4 p5 cu = none := by
    intro cu hcu hnot
    have hall : ∀ x ∈ cu, x ∈ ([1,2,3,4,5] : List Nat) :=
      enumCWR_subset_mem hcu
    have hcap : capOf [p1,p2,p3,p4,p5] cu = 0 :=
      capOf_zero_of_not_all p1 p2 p3 p4 p5 cu hall hnot
    unfold stepCu
    simp [hcap]
  exact (filterMap_filter_eq_of_none Q (stepCu p1 p2 p3 p4 p5)
    (enumCWR [1,2,3,4,5] (i + 2)) hcond).symm

/-- Forget the multiset data of a semantic `TypeInfo`. -/
def toCoreType (t : GeneralProfilesD7.Q7Small.TypeInfo) :
    GeneralProfilesQ7Small.TypeInfo :=
  { r := t.r, lo := t.lo, hi := t.hi, cap := t.cap }

lemma length_le_sum_of_one_le : ∀ (l : List Nat),
    (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
      have ha : 1 ≤ a := h a (by simp)
      have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => h x (by simp [hx])
      have ih := length_le_sum_of_one_le t ht
      simp only [List.length_cons, List.sum_cons]
      omega

lemma cwr_sum_ge_length (p : List Nat) {r : Nat} {cu : List Nat}
    (hcu : cu ∈ enumCWR (supp p) r) : r ≤ cu.sum := by
  have hlen : cu.length = r := enumCWR_length hcu
  have hmem : ∀ x ∈ cu, x ∈ supp p := enumCWR_subset_mem hcu
  have hone : ∀ x ∈ cu, 1 ≤ x := by
    intro x hx
    have hx' := hmem x hx
    rw [mem_supp_iff] at hx'
    omega
  have hle := length_le_sum_of_one_le cu hone
  omega

lemma coreTypeStep_stepCu (p1 p2 p3 p4 p5 : Nat) (i : Nat) (hi24 : i < 24)
    (r : Nat) (hr2 : 2 ≤ r) (hr7 : r ≤ 7) (cu : List Nat)
    (hlen : cu.length = r) (hge : r ≤ cu.sum) :
    (match stepCu p1 p2 p3 p4 p5 cu with
      | none => none
      | some e => coreTypeStep (GeneralProfilesQ7Small.cellAt i) e) =
    (mkType [p1,p2,p3,p4,p5] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).map
      toCoreType := by
  unfold stepCu mkType coreTypeStep toCoreType
  dsimp only
  by_cases hcap : capOf [p1,p2,p3,p4,p5] cu = 0
  · simp [hcap]
  · simp only [hcap, if_false]
    have hlo := core_lo_eq_typeLoInt i hi24 r hr2 hr7 cu hlen hge
    have hhi := core_hi_eq_typeHiInt i hi24 r hr2 hr7 cu hlen
    rw [hlen]
    rw [hlo, hhi]
    have hloNonneg : (0 : Int) ≤
        typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu := by
      unfold typeLoInt
      exact le_trans (by norm_num : (0 : Int) ≤ 2) (le_max_right _ _)
    have hhiPos : (0 : Int) <
        typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu := by
      rw [Int.pos_iff_toNat_pos, ← hhi]
      have : 2 ≤ min 7 (cu.sum + tmaxOff (GeneralProfilesQ7Small.cellAt i) r) := by
        have htmax : 2 ≤ cu.sum + tmaxOff (GeneralProfilesQ7Small.cellAt i) r := by omega
        omega
      omega
    have hplo : typeLoInt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu =
        typeLoInt [0,0,0,0,0]
          (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu := rfl
    have hphi : typeHiInt [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu =
        typeHiInt [0,0,0,0,0]
          (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu := rfl
    rw [hplo, hphi]
    have hiff : typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu ≤
          typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu ↔
        (typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat ≤
          (typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat := by
      constructor
      · intro h; exact Int.toNat_le_toNat h
      · intro h
        by_contra hnot
        have hlt : typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu <
            typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu := by omega
        have hltnat := (Int.toNat_lt_toNat (n := typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu)
          (m := typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu)
          (by omega)).mpr hlt
        omega
    by_cases hle : typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu ≤
        typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu
    · have hleNat : (typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat ≤
          (typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat :=
        hiff.mp hle
      simp [hle, hleNat]
    · have hleNat : ¬ ((typeLoInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat ≤
          (typeHiInt [0,0,0,0,0] (toModelCell (GeneralProfilesQ7Small.cellAt i)) r cu).toNat) :=
        fun h => hle (hiff.mpr h)
      simp [hle, hleNat]

theorem typesFromRaw_eq_typesOf (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24) :
    typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5) =
      (typesOf [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic))).map toCoreType := by
  rw [rawStates_eq_rawStatesCu p1 p2 p3 p4 p5 h1 h2 h3 h4 h5,
    rawStatesCu_eq_supp p1 p2 p3 p4 p5]
  rw [typesFromRaw_eq_filterMap, List.filterMap_flatMap]
  unfold typesOf
  rw [List.map_flatMap]
  apply flatMap_congr'
  intro i hi
  have hir : i + 2 ≤ 7 := by
    have := List.mem_range.mp hi
    omega
  have hir2 : 2 ≤ i + 2 := by omega
  rw [List.filterMap_filterMap, List.map_filterMap]
  apply filterMap_congr_list
  intro cu hcu
  have hlen : cu.length = i + 2 := enumCWR_length hcu
  have hge : i + 2 ≤ cu.sum := cwr_sum_ge_length [p1,p2,p3,p4,p5] hcu
  have hpoint := coreTypeStep_stepCu p1 p2 p3 p4 p5 ic hic24 (i + 2) hir2 hir cu hlen hge
  cases hs : stepCu p1 p2 p3 p4 p5 cu with
  | none =>
      rw [hs] at hpoint
      simpa using hpoint
  | some e =>
      rw [hs] at hpoint
      simpa using hpoint

end

end Q7Small
end GeneralProfilesD7
