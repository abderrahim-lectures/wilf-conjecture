import NumericalSemigroup.M3Band

/-!
# Row sums for the direct LP dual vector
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma sum_row0_lpY_coef0 (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (c : Cell) (x : XVar [p1,p2,p3,p4,p5] c)
    (hW : List (List (Nat × Nat))) (L : Nat)
    (typeW rsumW : List Nat) (hL : 0 < L)
    (hlenH : hW.length = 6) (hvH : validHList hW = true) :
    (∑ row : Row0 [p1,p2,p3,p4,p5] c,
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L row *
          coef0 [p1,p2,p3,p4,p5] c row x) =
      ((GeneralProfilesQ7Small.hNegSum p1 p2 p3 p4 p5
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 1) []) : Nat) : ℚ) / (L : ℚ) -
      ((GeneralProfilesQ7Small.hPosSum
          (xType [p1,p2,p3,p4,p5] c x).r (xLevel [p1,p2,p3,p4,p5] c x)
          (hW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) []) : Nat) : ℚ) / (L : ℚ) -
      (((typeW.getD x.val.1.val 0 + rsumW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) 0 :
          Nat)) : ℚ) / (L : ℚ) := by
  rw [sum_row0_decomp [p1,p2,p3,p4,p5] c
    (fun row => lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L row *
      coef0 [p1,p2,p3,p4,p5] c row x)]
  have hr2 : 2 ≤ (xType [p1,p2,p3,p4,p5] c x).r :=
    (typeAt_r_bounds_d [p1,p2,p3,p4,p5] c x.val.1).1
  have hr7 : (xType [p1,p2,p3,p4,p5] c x).r ≤ 7 :=
    (typeAt_r_bounds_d [p1,p2,p3,p4,p5] c x.val.1).2
  -- Type-row sum
  have hTypeSum :
      (∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
            ⟨Sum.inl ti, by simp [row0Active]⟩ *
          coef0 [p1,p2,p3,p4,p5] c ⟨Sum.inl ti, by simp [row0Active]⟩ x) =
        - (((typeW.getD x.val.1.val 0 : Nat) : ℚ) / (L : ℚ)) := by
    have hfun : ∀ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
            ⟨Sum.inl ti, by simp [row0Active]⟩ *
          coef0 [p1,p2,p3,p4,p5] c ⟨Sum.inl ti, by simp [row0Active]⟩ x =
        if x.val.1 = ti then
          - (((typeW.getD ti.val 0 : Nat) : ℚ) / (L : ℚ)) else 0 := by
      intro ti
      unfold lpRowY coef0
      dsimp only
      by_cases h : x.val.1 = ti
      · simp [h]
      · have h' : ¬ (ti = x.val.1) := fun hh => h hh.symm
        simp [h, h']
    rw [Finset.sum_congr rfl (fun ti _ => hfun ti)]
    rw [Finset.sum_eq_single x.val.1]
    · simp
    · intro b hb hne
      have hne' : x.val.1 ≠ b := fun h => hne h.symm
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  -- Exact-length row sum
  have hRsum :
      (∑ ri : Fin 6,
        if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
          lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
              ⟨Sum.inr (Sum.inl ri), h⟩ *
            coef0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inl ri), h⟩ x
        else 0) =
        - (((rsumW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) 0 : Nat) : ℚ) /
          (L : ℚ)) := by
    let ri0 : Fin 6 := ⟨(xType [p1,p2,p3,p4,p5] c x).r - 2, by omega⟩
    have hri0 : ri0.val + 2 = (xType [p1,p2,p3,p4,p5] c x).r := by
      simp [ri0]; omega
    have hmem : hasTypeR [p1,p2,p3,p4,p5] c (ri0.val + 2) = true := by
      rw [hri0]
      exact hasTypeR_typeAt [p1,p2,p3,p4,p5] c x.val.1
    have hterm0 :
        (if h : hasTypeR [p1,p2,p3,p4,p5] c (ri0.val + 2) = true then
          lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
              ⟨Sum.inr (Sum.inl ri0), h⟩ *
            coef0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inl ri0), h⟩ x
        else 0) =
        - (((rsumW.getD ((xType [p1,p2,p3,p4,p5] c x).r - 2) 0 : Nat) : ℚ) /
          (L : ℚ)) := by
      have hcoe : coef0 [p1,p2,p3,p4,p5] c
          ⟨Sum.inr (Sum.inl ri0), hmem⟩ x = 1 := by
        unfold coef0
        dsimp only
        have : (xType [p1,p2,p3,p4,p5] c x).r = ri0.val + 2 := hri0.symm
        simp [this]
      rw [dif_pos hmem, hcoe, mul_one]
      unfold lpRowY
      dsimp only
    rw [Finset.sum_eq_single ri0]
    · exact hterm0
    · intro b hb hne
      have hbne : b.val ≠ (xType [p1,p2,p3,p4,p5] c x).r - 2 := by
        intro he
        apply hne
        apply Fin.ext
        exact he
      by_cases hbact : hasTypeR [p1,p2,p3,p4,p5] c (b.val + 2) = true
      · rw [dif_pos hbact]
        have hcoe : coef0 [p1,p2,p3,p4,p5] c
            ⟨Sum.inr (Sum.inl b), hbact⟩ x = 0 := by
          unfold coef0
          dsimp only
          have hne2 : (xType [p1,p2,p3,p4,p5] c x).r ≠ b.val + 2 := by omega
          simp [hne2]
        rw [hcoe, mul_zero]
      · rw [dif_neg hbact]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  -- Band-row sum
  have hBand :
      (∑ wi : Fin 6, ∑ ri : Fin 6,
        if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
          lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
              ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ *
            coef0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ x
        else 0) =
        (∑ wi : Fin 6, ∑ ri : Fin 6,
          bandTerm [p1,p2,p3,p4,p5] c x hW L wi ri) := by
    apply Finset.sum_congr rfl
    intro wi _
    apply Finset.sum_congr rfl
    intro ri _
    unfold bandTerm lpRowY coef0
    dsimp only
  rw [hBand, sum_bandTerm_eq p1 p2 p3 p4 p5 hp1 c x hW L hL hlenH hvH]
  rw [hTypeSum, hRsum]
  push_cast
  ring

end

end Q7Small
end GeneralProfilesD7
