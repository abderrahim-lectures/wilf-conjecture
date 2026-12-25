import NumericalSemigroup.M4PairBound

/-!
# Summing the per-entry bound: capacity-row objective ≥ `-pairObjAux`
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma list_sum_map_sub {α : Type} (l : List α) (A B : α → ℚ) :
    (l.map A).sum - (l.map B).sum = (l.map (fun x => A x - B x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show A x + (List.map A xs).sum - (B x + (List.map B xs).sum)
        = (A x - B x) + ((List.map A xs).sum - (List.map B xs).sum) by ring]
      rw [ih]

lemma list_sum_le_sum {α : Type} {l : List α} {A B : α → ℚ}
    (h : ∀ x ∈ l, A x ≤ B x) : (l.map A).sum ≤ (l.map B).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x (by simp)
      have hxs : ∀ y ∈ xs, A y ≤ B y := fun y hy => h y (by simp [hy])
      linarith [ih hxs]

lemma list_mul_sum (M : ℚ) : ∀ (l : List ℚ),
    M * l.sum = (l.map (fun x => M * x)).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons]
      rw [mul_add, list_mul_sum M xs]

set_option maxHeartbeats 2000000 in
lemma pair_sum_bound
    (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (fixed : List (Nat × Nat)) (hvals : FixedSpec fixed)
    (lf : GeneralProfilesQ7Small.Leaf)
    (hvalidPairW : GeneralProfilesQ7Small.validPairW
      (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))).length lf.pairW = true) :
    ((∑ ia : Fin (strataOf [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
        ∑ ib : Fin (strataOf [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))).length,
          if h : capRowNonempty [p1,p2,p3,p4,p5]
              (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia ib = true then
            (pairWAt lf.pairW ia.val ib.val : ℚ) *
              capRhs [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic))
                (strataAt [p1,p2,p3,p4,p5]
                  (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).1
                (strataAt [p1,p2,p3,p4,p5]
                  (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ia).2
                (strataAt [p1,p2,p3,p4,p5]
                  (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).1
                (strataAt [p1,p2,p3,p4,p5]
                  (toModelCell (GeneralProfilesQ7Small.cellAt ic)) ib).2
          else (0 : ℚ)) : ℚ) -
      (Mbig (nOf [p1,p2,p3,p4,p5]) : ℚ) *
        (∑ k : Fin (numPairs [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
          fixedVal (fixedOf (p:=[p1,p2,p3,p4,p5])
              (c:=toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) k *
            ((GeneralProfilesQ7Small.pairOccSum
              (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
                (GeneralProfilesQ7Small.pairsOf
                  (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
                    (rawStates p1 p2 p3 p4 p5))))
              lf.pairW k.val : Nat) : ℚ))
    ≤ (GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf [p1,p2,p3,p4,p5]))
        (GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
          (GeneralProfilesQ7Small.pairsOf
            (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
              (rawStates p1 p2 p3 p4 p5))))
        fixed lf.pairW : ℚ) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let strataCheck := GeneralProfilesQ7Small.strataOf p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5)))
  let n : Nat := nOf5 p1 p2 p3 p4 p5
  have hS : strataCheck.length = (strataOf P c).length := by
    dsimp only [strataCheck, P, c]
    exact strata_length_eq_semantic p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hvalidC : ∀ e ∈ lf.pairW, e.1 ≤ e.2.1 ∧ e.2.1 < strataCheck.length := by
    intro e he
    exact validPairW_spec strataCheck.length lf.pairW hvalidPairW e he
  have hvalidS : ∀ e ∈ lf.pairW, e.1 < (strataOf P c).length ∧
      e.2.1 < (strataOf P c).length := by
    intro e he
    have h := hvalidC e he
    exact ⟨lt_of_le_of_lt h.1 (by rw [← hS]; exact h.2), by rw [← hS]; exact h.2⟩
  have hvalidCr : ∀ e ∈ lf.pairW, e.1 < strataCheck.length ∧
      e.2.1 < strataCheck.length := by
    intro e he
    have h := hvalidC e he
    exact ⟨lt_of_le_of_lt h.1 h.2, h.2⟩
  let g : Nat → Nat → ℚ := fun a b =>
    if ha : a < (strataOf P c).length then
      if hb : b < (strataOf P c).length then
        if h : capRowNonempty P c ⟨a, ha⟩ ⟨b, hb⟩ = true then
          capRhs P c (strataAt P c ⟨a, ha⟩).1 (strataAt P c ⟨a, ha⟩).2
            (strataAt P c ⟨b, hb⟩).1 (strataAt P c ⟨b, hb⟩).2
        else 0
      else 0
    else 0
  have hterm : ∀ (a b : Fin (strataOf P c).length),
      (if h : capRowNonempty P c a b = true then
          (pairWAt lf.pairW a.val b.val : ℚ) *
            capRhs P c (strataAt P c a).1 (strataAt P c a).2
              (strataAt P c b).1 (strataAt P c b).2
        else 0) =
        (pairWAt lf.pairW a.val b.val : ℚ) * g a.val b.val := by
    intro a b
    have ha : a = ⟨a.val, a.isLt⟩ := Fin.ext rfl
    have hb : b = ⟨b.val, b.isLt⟩ := Fin.ext rfl
    dsimp only [g]
    rw [dif_pos a.isLt, dif_pos b.isLt]
    by_cases h : capRowNonempty P c a b = true
    · rw [dif_pos h]
      have h' : capRowNonempty P c ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ = true := by
        rw [← ha, ← hb]; exact h
      rw [dif_pos h']
    · rw [dif_neg h]
      have hf : capRowNonempty P c a b = false := Bool.eq_false_iff.mpr h
      have h' : capRowNonempty P c ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ = false := by
        rw [← ha, ← hb]; exact hf
      have hnot : ¬ capRowNonempty P c ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ = true := by
        rw [h']; simp
      rw [dif_neg hnot]
      ring
  have hSum1 :
      (∑ ia : Fin (strataOf P c).length, ∑ ib : Fin (strataOf P c).length,
        if h : capRowNonempty P c ia ib = true then
          (pairWAt lf.pairW ia.val ib.val : ℚ) *
            capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
              (strataAt P c ib).1 (strataAt P c ib).2
        else 0) =
      (lf.pairW.map (fun e => (e.2.2 : ℚ) * g e.1 e.2.1)).sum := by
    have hcongr : (∑ ia : Fin (strataOf P c).length,
        ∑ ib : Fin (strataOf P c).length,
        if h : capRowNonempty P c ia ib = true then
          (pairWAt lf.pairW ia.val ib.val : ℚ) *
            capRhs P c (strataAt P c ia).1 (strataAt P c ia).2
              (strataAt P c ib).1 (strataAt P c ib).2
        else 0) =
        ∑ ia : Fin (strataOf P c).length, ∑ ib : Fin (strataOf P c).length,
          (pairWAt lf.pairW ia.val ib.val : ℚ) * g ia.val ib.val := by
      apply Finset.sum_congr rfl
      intro ia _
      apply Finset.sum_congr rfl
      intro ib _
      exact hterm ia ib
    rw [hcongr]
    exact sum_pairWAt_mul lf.pairW (strataOf P c).length hvalidS g
  have hSV := sum_fixedVal_pairOcc (p:=P) (c:=c) hvals strataCheck lf.pairW
    (by
      intro e he
      have h := hvalidCr e he
      exact h)
    (by
      intro i hi
      exact strataCheck_apid_lt_d p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 i hi)
  have hM :
      (Mbig (nOf P) : ℚ) *
        (∑ k : Fin (numPairs P c),
          fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
            ((GeneralProfilesQ7Small.pairOccSum strataCheck lf.pairW k.val : Nat) : ℚ))
      = (lf.pairW.map (fun e => (e.2.2 : ℚ) *
          ((Mbig (nOf P) : ℚ) *
            ((stratumFixedVal fixed strataCheck e.1 : ℚ) +
              (stratumFixedVal fixed strataCheck e.2.1 : ℚ))))).sum := by
    rw [hSV]
    rw [list_mul_sum (Mbig (nOf P) : ℚ)
      (lf.pairW.map (fun e => (e.2.2 : ℚ) *
        ((stratumFixedVal fixed strataCheck e.1 : ℚ) +
          (stratumFixedVal fixed strataCheck e.2.1 : ℚ))))]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp]
    ring
  rw [hSum1, hM]
  rw [list_sum_map_sub]
  rw [show (GeneralProfilesQ7Small.pairObjAux (nOf5 p1 p2 p3 p4 p5)
        (Mbig (nOf [p1,p2,p3,p4,p5])) strataCheck fixed lf.pairW : ℚ) =
      (lf.pairW.map (fun e => (e.2.2 : ℚ) *
        (pairEntryAdj (nOf5 p1 p2 p3 p4 p5) (Mbig (nOf [p1,p2,p3,p4,p5]))
          strataCheck fixed e : ℚ))).sum from
    pairObjAux_eq_sum_map (nOf5 p1 p2 p3 p4 p5)
      (Mbig (nOf [p1,p2,p3,p4,p5])) strataCheck fixed lf.pairW]
  apply list_sum_le_sum
  intro e he
  have hb := hvalidS e he
  have hle := (hvalidC e he).1
  let a : Fin (strataOf P c).length := ⟨e.1, hb.1⟩
  let b : Fin (strataOf P c).length := ⟨e.2.1, hb.2⟩
  have hper := pair_entry_sem_le_adj p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 hn3 hn5
    ic hic24 fixed hvals a b e.2.2 hle
  have hg : g e.1 e.2.1 =
      (if h : capRowNonempty P c a b = true then
        capRhs P c (strataAt P c a).1 (strataAt P c a).2
          (strataAt P c b).1 (strataAt P c b).2 else 0) := by
    dsimp only [g]
    rw [dif_pos hb.1, dif_pos hb.2]
  have hNnonneg : (0 : ℚ) ≤ (e.2.2 : ℚ) := by positivity
  have hstep : (e.2.2 : ℚ) * g e.1 e.2.1 -
      (e.2.2 : ℚ) * ((Mbig (nOf P) : ℚ) *
        ((stratumFixedVal fixed strataCheck e.1 : ℚ) +
          (stratumFixedVal fixed strataCheck e.2.1 : ℚ))) =
      (e.2.2 : ℚ) *
        (g e.1 e.2.1 - (Mbig (nOf P) : ℚ) *
          ((stratumFixedVal fixed strataCheck e.1 : ℚ) +
            (stratumFixedVal fixed strataCheck e.2.1 : ℚ))) := by ring
  rw [hstep]
  have hper' : (g e.1 e.2.1 - (Mbig (nOf P) : ℚ) *
        ((stratumFixedVal fixed strataCheck a.val : ℚ) +
         (stratumFixedVal fixed strataCheck b.val : ℚ))) ≤
      ((pairEntryAdj (nOf5 p1 p2 p3 p4 p5) (Mbig (nOf P)) strataCheck fixed
        (a.val, b.val, e.2.2) : Nat) : ℚ) := by
    rw [hg]
    dsimp only [P, c, strataCheck]
    rw [← Nat.cast_add]
    exact hper
  exact mul_le_mul_of_nonneg_left hper' hNnonneg

end

end Q7Small
end GeneralProfilesD7
