import NumericalSemigroup.M3Direct

/-!
# Evaluation of the band-row contribution to dual feasibility
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

def bandTerm (p : List Nat) (c : Cell) (x : XVar p c)
    (hW : List (List (Nat × Nat))) (L : Nat) (wi ri : Fin 6) : ℚ :=
  if h : bandActive p c (wi.val + 1) (ri.val + 2) = true then
    lpRowY p c [] [] hW L ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ *
      coef0 p c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ x
  else 0

lemma bandTerm_eq_components (p : List Nat) (c : Cell) (x : XVar p c)
    (hW : List (List (Nat × Nat))) (L : Nat) (hL : 0 < L) (wi ri : Fin 6) :
    bandTerm p c x hW L wi ri =
      (if ri.val = (xType p c x).r - 2 ∧
          xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1) then
        - ((xType p c x).r : ℚ) * ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) /
          (L : ℚ)
       else 0) +
      (if ri.val = (xType p c x).r - 1 ∧
          xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1) then
        (((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
          ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) / (L : ℚ)
       else 0) := by
  have hr2 : 2 ≤ (xType p c x).r := (typeAt_r_bounds_d p c x.val.1).1
  have hr7 : (xType p c x).r ≤ 7 := (typeAt_r_bounds_d p c x.val.1).2
  have hrle : (xType p c x).r ≤ xLevel p c x := by
    have hlo := typeAt_lo_ge_r p c x.val.1
    have hxlo := x.property.1
    change (typeAt p c x.val.1).r ≤ x.val.2.val
    change (typeAt p c x.val.1).lo ≤ x.val.2.val at hxlo
    omega
  have hj7 : xLevel p c x ≤ 7 := by
    have hxhi : xLevel p c x ≤ (typeAt p c x.val.1).hi := x.property.2
    exact le_trans hxhi (typeAt_hi_le_seven p c x.val.1)
  have hLne : (L : ℚ) ≠ 0 := by
    have hq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt hq
  have hcb : (xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1)) ↔
      (xLevel p c x ≤ (xType p c x).r + (wi.val + 1) - 1) := by
    constructor
    · intro h; exact le_trans h (min_le_right _ _)
    · intro h; exact le_min hj7 h
  by_cases hcond : xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1)
  · -- band conditions are active for rows r and r+1
    have hcond2 : xLevel p c x ≤ 7 ∧
        xLevel p c x ≤ (xType p c x).r + (wi.val + 1) - 1 :=
      ⟨hj7, hcb.mp hcond⟩
    have htmpr : xLevel p c x ≤ (xType p c x).r + wi.val := by
      have := hcond2.2
      omega
    have hXr : xLevel p c x ≤ wi.val + (xType p c x).r := by omega
    have hbpos := bandActive_of_x_pos p c x (wi.val + 1) hcond
    have hbneg := bandActive_of_x_neg p c x (wi.val + 1) hcond
    unfold bandTerm lpRowY coef0
    dsimp only
    by_cases hpos : ri.val = (xType p c x).r - 2
    · have hrow : ri.val + 2 = (xType p c x).r := by omega
      have hnotneg : ri.val ≠ (xType p c x).r - 1 := by omega
      have hbpos' : bandActive p c (wi.val + 1) (ri.val + 2) = true := by
        rw [hrow]; exact hbpos
      by_cases h2 : (xType p c x).r = 2
      · have hrival : ri.val = 0 := by omega
        have hX2 : xLevel p c x ≤ 2 + wi.val := by omega
        have hrow2 : ri.val + 2 = 2 := by omega
        have hc2 : (xType p c x).r = 2 ∧ 2 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (2 + (wi.val + 1) - 1) := by
          refine ⟨h2, by omega, ?_⟩
          simpa [h2] using hcond
        rw [dif_pos hbpos', if_pos hrow2, if_pos hc2]
        have hneq : (xType p c x).r - 2 ≠ (xType p c x).r - 1 := by omega
        simp [hpos, hcond, hcond2, hX2, hXr, hneq, h2]
        push_cast
        field_simp [hLne] <;> ring_nf
      · have hrowne : ri.val + 2 ≠ 2 := by omega
        have hposcond : (xType p c x).r = ri.val + 2 ∧
            ri.val + 2 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (ri.val + 2 + (wi.val + 1) - 1) := by
          refine ⟨hrow.symm, by omega, ?_⟩
          simpa [hrow] using hcond
        have hnegcond : ¬ ((xType p c x).r = ri.val + 2 - 1 ∧
            ri.val + 2 - 1 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (ri.val + 2 - 1 + (wi.val + 1) - 1)) := by
          intro hc; omega
        rw [dif_pos hbpos', if_neg hrowne, if_pos hposcond, if_neg hnegcond]
        have hneq : (xType p c x).r - 2 ≠ (xType p c x).r - 1 := by omega
        have hsubr : (xType p c x).r - 2 + 2 = (xType p c x).r := by omega
        simp [hpos, hcond, hcond2, htmpr, hXr, hneq, hsubr]
        push_cast
        field_simp [hLne] <;> ring_nf
    · by_cases hneg : ri.val = (xType p c x).r - 1
      · have hrow : ri.val + 2 = (xType p c x).r + 1 := by omega
        have hrowne : ri.val + 2 ≠ 2 := by omega
        have hbneg' : bandActive p c (wi.val + 1) (ri.val + 2) = true := by
          rw [hrow]; exact hbneg
        have hposcond : ¬ ((xType p c x).r = ri.val + 2 ∧
            ri.val + 2 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (ri.val + 2 + (wi.val + 1) - 1)) := by
          intro hc; omega
        have hnegcond : (xType p c x).r = ri.val + 2 - 1 ∧
            ri.val + 2 - 1 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (ri.val + 2 - 1 + (wi.val + 1) - 1) := by
          refine ⟨by omega, by omega, ?_⟩
          have hsub : ri.val + 2 - 1 = (xType p c x).r := by omega
          rw [hsub]
          simpa using hcond
        rw [dif_pos hbneg', if_neg hrowne, if_neg hposcond, if_pos hnegcond]
        have hneq2 : (xType p c x).r - 1 ≠ (xType p c x).r - 2 := by omega
        have hH2 : H1 p (wi.val + 1) + ((xType p c x).r - 1 + 2) - 1 =
            H1 p (wi.val + 1) + (xType p c x).r := by omega
        simp [hpos, hneg, hcond, hcond2, htmpr, hXr, hneq2, hH2]
        push_cast
        field_simp [hLne] <;> ring_nf
      · -- neither relevant row: coefficient vanishes
        by_cases hact : bandActive p c (wi.val + 1) (ri.val + 2) = true
        · by_cases hrow2 : ri.val + 2 = 2
          · rw [dif_pos hact, if_pos hrow2]
            have hx2 : ¬ ((xType p c x).r = 2 ∧ 2 ≤ xLevel p c x ∧
                xLevel p c x ≤ min 7 (2 + (wi.val + 1) - 1)) := by
              intro hc
              apply hpos
              omega
            rw [if_neg hx2]
            simp [hpos, hneg]
          · have hposcond : ¬ ((xType p c x).r = ri.val + 2 ∧
                ri.val + 2 ≤ xLevel p c x ∧
                xLevel p c x ≤ min 7 (ri.val + 2 + (wi.val + 1) - 1)) := by
              intro hc; exact hpos (by omega)
            have hnegcond : ¬ ((xType p c x).r = ri.val + 2 - 1 ∧
                ri.val + 2 - 1 ≤ xLevel p c x ∧
                xLevel p c x ≤ min 7 (ri.val + 2 - 1 + (wi.val + 1) - 1)) := by
              intro hc; exact hneg (by omega)
            rw [dif_pos hact, if_neg hrow2, if_neg hposcond, if_neg hnegcond]
            simp [hpos, hneg]
        · rw [dif_neg hact]
          simp [hpos, hneg]
  · -- inactive condition: all terms zero
    have hnot2 : ¬ (xLevel p c x ≤ (xType p c x).r + wi.val) := by
      intro hh
      apply hcond
      have hEq : (xType p c x).r + (wi.val + 1) - 1 = (xType p c x).r + wi.val := by omega
      rw [hEq]
      exact le_min hj7 hh
    have hpos0 : ¬ ((xType p c x).r = ri.val + 2 ∧
        ri.val + 2 ≤ xLevel p c x ∧
        xLevel p c x ≤ min 7 (ri.val + 2 + (wi.val + 1) - 1)) := by
      intro hc; exact hcond (by simpa [hc.1] using hc.2.2)
    have hneg0 : ¬ ((xType p c x).r = ri.val + 2 - 1 ∧
        ri.val + 2 - 1 ≤ xLevel p c x ∧
        xLevel p c x ≤ min 7 (ri.val + 2 - 1 + (wi.val + 1) - 1)) := by
      intro hc; exact hcond (by
        have h1 : ri.val + 2 - 1 = (xType p c x).r := hc.1.symm
        rw [h1] at hc
        simpa using hc.2.2)
    by_cases hact : bandActive p c (wi.val + 1) (ri.val + 2) = true
    · unfold bandTerm
      rw [dif_pos hact]
      unfold coef0 lpRowY
      dsimp only
      by_cases hrow2 : ri.val + 2 = 2
      · rw [if_pos hrow2]
        have hx2 : ¬ ((xType p c x).r = 2 ∧ 2 ≤ xLevel p c x ∧
            xLevel p c x ≤ min 7 (2 + (wi.val + 1) - 1)) := by
          intro hc
          apply hcond
          rw [hc.1]
          simpa using hc.2.2
        rw [if_neg hx2]
        simp [hnot2]
      · rw [if_neg hrow2, if_neg hpos0, if_neg hneg0]
        simp [hnot2]
    · unfold bandTerm
      rw [dif_neg hact]
      simp [hnot2]

lemma sum_fin6_ite_val_eq (k : Nat) (hk : k < 6) (P : Prop) [Decidable P]
    (A : Fin 6 → ℚ) :
    (∑ ri : Fin 6, if ri.val = k ∧ P then A ri else 0) =
      if P then A ⟨k, hk⟩ else 0 := by
  by_cases hP : P
  · have hsum : (∑ ri : Fin 6, (if ri.val = k ∧ P then A ri else 0)) =
        (if (⟨k, hk⟩ : Fin 6).val = k ∧ P then A ⟨k, hk⟩ else 0) := by
      refine Finset.sum_eq_single (s := Finset.univ) (a := (⟨k, hk⟩ : Fin 6))
        (f := fun ri => if ri.val = k ∧ P then A ri else 0) ?_ ?_
      · intro b hb hne
        have hbne : b.val ≠ k := by
          intro he
          apply hne
          apply Fin.ext
          exact he
        simp [hbne, hP]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    simp [hP]
  · simp [hP]

lemma sum_ri_bandTerm_eq (p : List Nat) (c : Cell) (x : XVar p c)
    (hW : List (List (Nat × Nat))) (L : Nat) (hL : 0 < L)
    (hlenH : hW.length = 6) (wi : Fin 6) :
    (∑ ri : Fin 6, bandTerm p c x hW L wi ri) =
      if xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1) then
        - (((xType p c x).r : ℚ) *
            ((hWeight hW ((xType p c x).r - 2) (wi.val + 1) : Nat) : ℚ) / (L : ℚ)) +
          ((((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
            ((hWeight hW ((xType p c x).r - 1) (wi.val + 1) : Nat) : ℚ) / (L : ℚ))
      else 0 := by
  have hr2 : 2 ≤ (xType p c x).r := (typeAt_r_bounds_d p c x.val.1).1
  have hr7 : (xType p c x).r ≤ 7 := (typeAt_r_bounds_d p c x.val.1).2
  have hcongr : ∀ ri : Fin 6,
      bandTerm p c x hW L wi ri =
        (if ri.val = (xType p c x).r - 2 ∧
            xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1) then
          - ((xType p c x).r : ℚ) * ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) /
            (L : ℚ) else 0) +
        (if ri.val = (xType p c x).r - 1 ∧
            xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1) then
          (((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
            ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) / (L : ℚ) else 0) := by
    intro ri
    exact bandTerm_eq_components p c x hW L hL wi ri
  rw [Finset.sum_congr rfl (fun ri _ => hcongr ri)]
  rw [Finset.sum_add_distrib]
  let P := xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1)
  have hkpos : (xType p c x).r - 2 < 6 := by omega
  have hposSum :
      (∑ ri : Fin 6,
        (if ri.val = (xType p c x).r - 2 ∧ P then
          - ((xType p c x).r : ℚ) * ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) /
            (L : ℚ) else 0)) =
        if P then
          - ((xType p c x).r : ℚ) *
            ((hWeight hW ((xType p c x).r - 2) (wi.val + 1) : Nat) : ℚ) / (L : ℚ)
        else 0 := by
    exact sum_fin6_ite_val_eq ((xType p c x).r - 2) hkpos P (fun ri =>
      - ((xType p c x).r : ℚ) * ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) /
        (L : ℚ))
  have hnegSum :
      (∑ ri : Fin 6,
        (if ri.val = (xType p c x).r - 1 ∧ P then
          (((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
            ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) / (L : ℚ) else 0)) =
        if P then
          (((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
            ((hWeight hW ((xType p c x).r - 1) (wi.val + 1) : Nat) : ℚ) / (L : ℚ)
        else 0 := by
    by_cases h7 : (xType p c x).r = 7
    · have hw6 : hWeight hW ((xType p c x).r - 1) (wi.val + 1) = 0 := by
        rw [h7]
        simpa using hWeight_out hW hlenH (wi.val + 1)
      have hneq : ∀ ri : Fin 6, ri.val ≠ (xType p c x).r - 1 := by
        intro ri; rw [h7]; omega
      have hsum0 : (∑ ri : Fin 6,
          (if ri.val = (xType p c x).r - 1 ∧ P then
            (((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
              ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) / (L : ℚ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro ri _
        simp [hneq ri]
      rw [hsum0, hw6]
      by_cases hP : P <;> simp [hP]
    · have hk : (xType p c x).r - 1 < 6 := by omega
      exact sum_fin6_ite_val_eq ((xType p c x).r - 1) hk P (fun ri =>
        (((H1 p (wi.val + 1) : Nat) : ℚ) + ((xType p c x).r : ℚ)) *
          ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) / (L : ℚ))
  rw [hposSum, hnegSum]
  have hEq : (xType p c x).r + (wi.val + 1) - 1 = (xType p c x).r + wi.val := by omega
  by_cases hP : P
  · have hP' : xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1) := hP
    have hP2 : xLevel p c x ≤ 7 ∧ xLevel p c x ≤ (xType p c x).r + wi.val := by
      refine ⟨le_trans hP' (min_le_left _ _), ?_⟩
      have h2 := le_trans hP' (min_le_right _ _)
      omega
    simp [hP, hP2] <;> ring_nf
  · have hnotP2 : ¬ (xLevel p c x ≤ 7 ∧ xLevel p c x ≤ (xType p c x).r + wi.val) := by
      intro h
      apply hP
      change xLevel p c x ≤ min 7 ((xType p c x).r + (wi.val + 1) - 1)
      rw [hEq]
      exact le_min h.1 h.2
    simp [hP, hnotP2] <;> ring_nf

lemma sum_bandTerm_eq (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (c : Cell) (x : XVar [p1,p2,p3,p4,p5] c)
    (hW : List (List (Nat × Nat))) (L : Nat) (hL : 0 < L)
    (hlenH : hW.length = 6) (hvH : validHList hW = true) :
    (∑ wi : Fin 6, ∑ ri : Fin 6,
        bandTerm [p1,p2,p3,p4,p5] c x hW L wi ri) =
      ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 1) []) : Nat) : ℚ) / (L : ℚ) -
      ((GeneralProfilesQ7Small.hPosSum
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) []) : Nat) : ℚ) / (L : ℚ) := by
  set r := (xType [p1,p2,p3,p4,p5] c x).r with hrdef
  set j := xLevel [p1,p2,p3,p4,p5] c x with hjdef
  have hr2 : 2 ≤ r := (typeAt_r_bounds_d [p1,p2,p3,p4,p5] c x.val.1).1
  have hr7 : r ≤ 7 := (typeAt_r_bounds_d [p1,p2,p3,p4,p5] c x.val.1).2
  have hj7 : j ≤ 7 := by
    have hxhi : j ≤ (typeAt [p1,p2,p3,p4,p5] c x.val.1).hi := x.property.2
    exact le_trans hxhi (typeAt_hi_le_seven [p1,p2,p3,p4,p5] c x.val.1)
  have hlen_ok := hlenH
  have hLne : (L : ℚ) ≠ 0 := by
    have hq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt hq
  rw [Finset.sum_congr rfl (fun wi _ =>
    sum_ri_bandTerm_eq [p1,p2,p3,p4,p5] c x hW L hL hlenH wi)]
  have hterm : ∀ wi : Fin 6,
      (if j ≤ min 7 (r + (wi.val + 1) - 1) then
        - ((r : ℚ) * ((hWeight hW (r - 2) (wi.val + 1) : Nat) : ℚ) / (L : ℚ)) +
          ((((H1 [p1,p2,p3,p4,p5] (wi.val + 1) : Nat) : ℚ) + (r : ℚ)) *
            ((hWeight hW (r - 1) (wi.val + 1) : Nat) : ℚ) / (L : ℚ))
       else 0) =
      (-(((hWeight hW (r - 2) (wi.val + 1) : Nat) : ℚ) *
          (if j ≤ r + (wi.val + 1) - 1 then (r : ℚ) else 0)) / (L : ℚ)) +
      ((((hWeight hW (r - 1) (wi.val + 1) : Nat) : ℚ) *
          (if j ≤ r + (wi.val + 1) - 1 then
            ((H1 [p1,p2,p3,p4,p5] (wi.val + 1) : Nat) : ℚ) + (r : ℚ) else 0)) / (L : ℚ)) := by
    intro wi
    have hiff : j ≤ min 7 (r + (wi.val + 1) - 1) ↔ j ≤ r + (wi.val + 1) - 1 := by
      constructor
      · intro h; exact le_trans h (min_le_right _ _)
      · intro h; exact le_min hj7 h
    by_cases h : j ≤ r + (wi.val + 1) - 1
    · have hmin := hiff.mpr h
      simp only [hmin, h, if_true]
      ring
    · have hmin : ¬ j ≤ min 7 (r + (wi.val + 1) - 1) := fun hh => h (hiff.mp hh)
      simp only [hmin, h, if_false]
      ring
  rw [Finset.sum_congr rfl (fun wi _ => hterm wi)]
  rw [Finset.sum_add_distrib]
  let grpPos := hW.getD (r - 2) []
  let grpNeg := hW.getD (r - 1) []
  have hvalidPos : validHGroup grpPos = true :=
    validHGroup_of_lt hlenH hvH (by omega)
  have hvalidNeg : validHGroup grpNeg = true :=
    validHGroup_neg hW hlenH hvH hr2 hr7
  let fpos : Nat → ℚ := fun w => if j ≤ r + w - 1 then (r : ℚ) else 0
  let fneg : Nat → ℚ := fun w =>
    if j ≤ r + w - 1 then ((H1 [p1,p2,p3,p4,p5] w : Nat) : ℚ) + (r : ℚ) else 0
  have hposEval :
      (∑ wi : Fin 6,
        (-(((hWeight hW (r - 2) (wi.val + 1) : Nat) : ℚ) *
            (if j ≤ r + (wi.val + 1) - 1 then (r : ℚ) else 0)) / (L : ℚ))) =
        - ((GeneralProfilesQ7Small.hPosSum r j grpPos : Nat) : ℚ) / (L : ℚ) := by
    calc
      (∑ wi : Fin 6,
        (-(((hWeight hW (r - 2) (wi.val + 1) : Nat) : ℚ) * fpos (wi.val + 1)) / (L : ℚ)))
          = -((1 : ℚ) / (L : ℚ)) *
              ∑ wi : Fin 6,
                ((hWeightList grpPos (wi.val + 1) : Nat) : ℚ) * fpos (wi.val + 1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro wi _
              simp only [grpPos, hWeight]
              ring
      _ = -((1 : ℚ) / (L : ℚ)) *
              (grpPos.map (fun q => (q.2 : ℚ) * fpos q.1)).sum := by
              rw [sum_fin6_hWeightList grpPos hvalidPos fpos]
      _ = -((1 : ℚ) / (L : ℚ)) *
              ((GeneralProfilesQ7Small.hPosSum r j grpPos : Nat) : ℚ) := by
              rw [← hPosSum_cast r j grpPos]
      _ = - ((GeneralProfilesQ7Small.hPosSum r j grpPos : Nat) : ℚ) / (L : ℚ) := by ring
  have hnegEval :
      (∑ wi : Fin 6,
        ((((hWeight hW (r - 1) (wi.val + 1) : Nat) : ℚ) *
            (if j ≤ r + (wi.val + 1) - 1 then
              ((H1 [p1,p2,p3,p4,p5] (wi.val + 1) : Nat) : ℚ) + (r : ℚ) else 0)) / (L : ℚ))) =
        ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r j grpNeg : Nat) : ℚ) /
          (L : ℚ) := by
    have hfnegEq : ∀ wi : Fin 6, fneg (wi.val + 1) =
        (if j ≤ r + (wi.val + 1) - 1 then
          ((GeneralProfilesQ7Small.H1 p1 p2 p3 p4 p5 (wi.val + 1) : Nat) : ℚ) +
            (r : ℚ) else 0) := by
      intro wi
      have hw1 : 1 ≤ wi.val + 1 := by omega
      have hw6 : wi.val + 1 ≤ 6 := by omega
      have hH1 := H1_cons5_eq p1 p2 p3 p4 p5 (wi.val + 1) hp1 hw1 hw6
      simp only [fneg, hH1]
    calc
      (∑ wi : Fin 6,
        ((((hWeight hW (r - 1) (wi.val + 1) : Nat) : ℚ) * fneg (wi.val + 1)) / (L : ℚ)))
          = ((1 : ℚ) / (L : ℚ)) *
              ∑ wi : Fin 6,
                ((hWeightList grpNeg (wi.val + 1) : Nat) : ℚ) * fneg (wi.val + 1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro wi _
              simp only [grpNeg, hWeight]
              ring
      _ = ((1 : ℚ) / (L : ℚ)) *
              (grpNeg.map (fun q => (q.2 : ℚ) * fneg q.1)).sum := by
              rw [sum_fin6_hWeightList grpNeg hvalidNeg fneg]
      _ = ((1 : ℚ) / (L : ℚ)) *
              (grpNeg.map (fun q => (q.2 : ℚ) *
                (if j ≤ r + q.1 - 1 then
                  ((GeneralProfilesQ7Small.H1 p1 p2 p3 p4 p5 q.1 : Nat) : ℚ) +
                    (r : ℚ) else 0))).sum := by
              congr 2
              apply List.map_congr_left
              intro q hq
              -- q is arbitrary; need show fneg q.1 = checker form; use H1 equality
              by_cases hmem : q.1 = 0
              · -- q.1 from valid group is ≥1, impossible
                have hmem' := validHGroup_mem hvalidNeg q hq
                omega
              · have hmem' := validHGroup_mem hvalidNeg q hq
                have hw1 : 1 ≤ q.1 := hmem'.1
                have hw6 : q.1 ≤ 6 := hmem'.2
                have hH1 := H1_cons5_eq p1 p2 p3 p4 p5 q.1 hp1 hw1 hw6
                simp only [fneg, hH1]
      _ = ((1 : ℚ) / (L : ℚ)) *
              ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r j grpNeg : Nat) : ℚ) := by
              rw [← hNegSum_cast p1 p2 p3 p4 p5 r j grpNeg]
      _ = ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5 r j grpNeg : Nat) : ℚ) /
            (L : ℚ) := by ring
  have hnegTermEq : (∑ wi : Fin 6,
      ((((hWeight hW (r - 1) (wi.val + 1) : Nat) : ℚ) *
        (if j ≤ r + (wi.val + 1) - 1 then
          ((H1 [p1,p2,p3,p4,p5] (wi.val + 1) : Nat) : ℚ) + (r : ℚ) else 0)) / (L : ℚ))) =
      ∑ wi : Fin 6,
        ((((hWeight hW (r - 1) (wi.val + 1) : Nat) : ℚ) * fneg (wi.val + 1)) / (L : ℚ)) := by
    apply Finset.sum_congr rfl
    intro wi _
    have hw1 : 1 ≤ wi.val + 1 := by omega
    have hw6 : wi.val + 1 ≤ 6 := by omega
    have hH1 := H1_cons5_eq p1 p2 p3 p4 p5 (wi.val + 1) hp1 hw1 hw6
    simp only [fneg, hH1]
  rw [hposEval, hnegTermEq, hnegEval]
  simp only [grpPos, grpNeg]
  ring

end

end Q7Small
end GeneralProfilesD7
