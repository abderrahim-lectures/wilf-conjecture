import NumericalSemigroup.M4Fixed

/-!
# Base-row lower bound for a checker leaf

Same arithmetic as `M3MarginProof.checkLP_margin_lower_bound`, but exposed
for arbitrary weight lists satisfying the length/positivity conditions of
`checkLeaf`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma sum_row0_lpY_rhs0_ge (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (L : Nat) (typeW rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (hL : 0 < L)
    (hlenT : typeW.length = (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
      (rawStates p1 p2 p3 p4 p5)).length)
    (hlenR : rsumW.length = 6)
    (hlenH : hW.length = 6)
    (hvH : validHList hW = true) :
    - (((GeneralProfilesQ7Small.typeCapSum
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)) typeW +
        GeneralProfilesQ7Small.rsumCap (GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5) rsumW +
        GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat)) : ℚ) / (L : ℚ) ≤
      ∑ row : Row0 [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)),
        lpRowY [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))
          typeW rsumW hW L row *
        rhs0 [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic)) row := by
  set cc := GeneralProfilesQ7Small.cellAt ic with hccdef
  set c := toModelCell cc with hcdef
  set types := typesFromRaw cc (rawStates p1 p2 p3 p4 p5) with htypesdef
  set n := GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 with hndef
  have hnEq : n = nOf [p1,p2,p3,p4,p5] := by
    rw [hndef, nOf_cons5]; rfl
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hLne : (L : ℚ) ≠ 0 := ne_of_gt hLq
  have hld : 0 < cc.ld := cell_ld_pos_model ic hic24
  have hldq : (0 : ℚ) < (cc.ld : ℚ) := by exact_mod_cast hld
  have hldne : (cc.ld : ℚ) ≠ 0 := ne_of_gt hldq
  have hed : 0 < cc.ed := by
    unfold cc
    interval_cases ic <;> decide
  have hedq : (0 : ℚ) < (cc.ed : ℚ) := by exact_mod_cast hed
  have hedne : (cc.ed : ℚ) ≠ 0 := ne_of_gt hedq
  have hcln : c.ln = cc.ln := by simp [c, toModelCell]
  have hcld : c.ld = cc.ld := by simp [c, toModelCell]
  have hcen : c.en = cc.en := by simp [c, toModelCell]
  have hced : c.ed = cc.ed := by simp [c, toModelCell]
  -- semantic margin parts
  have hparts := sum_row0_lpY_rhs0_parts p1 p2 p3 p4 p5 c hW L typeW rsumW hL
  have hTSem := typeCapSum_aligned p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 typeW hlenT
  have hTSem' : ((GeneralProfilesQ7Small.typeCapSum types typeW : Nat) : ℚ) =
      ∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
        (typeW.getD ti.val 0 : ℚ) *
          (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ) := hTSem
  -- exact-length comparison
  have hRle : (∑ ri : Fin 6,
      if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
        (rsumW.getD ri.val 0 : ℚ) *
          ((Br [p1,p2,p3,p4,p5] (ri.val + 2) : Nat) : ℚ)
      else 0) ≤ ((GeneralProfilesQ7Small.rsumCap n rsumW : Nat) : ℚ) := by
    rw [rsumCap_eq_sum_fin n rsumW]
    apply Finset.sum_le_sum
    intro ri _
    by_cases h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true
    · rw [dif_pos h]
      have hnn : (0 : ℚ) ≤ (rsumW.getD ri.val 0 : ℚ) := by positivity
      apply mul_le_mul_of_nonneg_left _ hnn
      have hBr : Br [p1,p2,p3,p4,p5] (ri.val + 2) =
          Nat.choose (n + ri.val) (ri.val + 2) := by
        unfold Br
        rw [hnEq]
        congr 1
      have hbin : GeneralProfilesQ7Small.binom (n + ri.val) (ri.val + 2) =
          Nat.choose (n + ri.val) (ri.val + 2) := by
        apply binom_eq_choose
        · have hnsum : n = p1 + p2 + p3 + p4 + p5 := by rw [hndef]; rfl
          have hri := ri.isLt
          omega
        · have hnsum : n = p1 + p2 + p3 + p4 + p5 := by rw [hndef]; rfl
          have hri := ri.isLt
          omega
      rw [hBr, hbin]
    · rw [dif_neg h]
      positivity
  -- band comparison
  have hBle : (∑ wi : Fin 6, ∑ ri : Fin 6,
      if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
        ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
          (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
      else 0) ≤ ((GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat) : ℚ) := by
    have hBS : (∑ wi : Fin 6, ∑ ri : Fin 6,
        if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
          ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
            (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
        else 0) =
        ∑ wi : Fin 6,
          if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) 2 = true then
            ((hWeight hW 0 (wi.val + 1) : Nat) : ℚ) *
              ((((H1 [p1,p2,p3,p4,p5] (wi.val + 1) + 1 : Nat) : ℚ) *
                ((H1 [p1,p2,p3,p4,p5] (wi.val + 1) : Nat) : ℚ)))
          else 0 := by
      apply Finset.sum_congr rfl
      intro wi _
      rw [Finset.sum_eq_single (0 : Fin 6)]
      · simp only [Fin.val_zero, zero_add]
        by_cases h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) 2 = true
        · rw [dif_pos h, dif_pos h]
          unfold rhs0
          dsimp only
          norm_num
        · rw [dif_neg h, dif_neg h]
      · intro ri _ hne
        have hripos : ri.val ≠ 0 := by
          intro h0
          apply hne
          apply Fin.ext
          exact h0
        have hneq2 : ri.val + 2 ≠ 2 := by omega
        by_cases h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true
        · rw [dif_pos h]
          have hz : (rhs0 [p1,p2,p3,p4,p5] c
              ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ) = 0 := by
            unfold rhs0
            dsimp only
            rw [if_neg hneq2]
          rw [hz, mul_zero]
        · rw [dif_neg h]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hBS, h2Cap_eq_sum_hWeight p1 p2 p3 p4 p5 hp1 hW hlenH hvH]
    apply Finset.sum_le_sum
    intro wi _
    by_cases h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) 2 = true
    · rw [dif_pos h]
    · rw [dif_neg h]
      positivity
  -- lower bound on the semantic objective sum
  have hsumLower :
      - ((((GeneralProfilesQ7Small.typeCapSum types typeW +
          GeneralProfilesQ7Small.rsumCap n rsumW +
          GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat)) : ℚ)) / (L : ℚ) ≤
        ∑ row : Row0 [p1,p2,p3,p4,p5] c,
          lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L row *
            rhs0 [p1,p2,p3,p4,p5] c row := by
    rw [hparts]
    have htotal : (∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
          (typeW.getD ti.val 0 : ℚ) *
            (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ)) +
        (∑ ri : Fin 6,
          if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
            (rsumW.getD ri.val 0 : ℚ) *
              ((Br [p1,p2,p3,p4,p5] (ri.val + 2) : Nat) : ℚ)
          else 0) +
        (∑ wi : Fin 6, ∑ ri : Fin 6,
          if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
            ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
              (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
          else 0) ≤
          ((GeneralProfilesQ7Small.typeCapSum types typeW : Nat) : ℚ) +
            ((GeneralProfilesQ7Small.rsumCap n rsumW : Nat) : ℚ) +
            ((GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat) : ℚ) := by
      rw [← hTSem']
      linarith [hRle, hBle]
    have hdiv := div_le_div_of_nonneg_right htotal (le_of_lt hLq)
    have hpartsEq :
        - ((∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
              (typeW.getD ti.val 0 : ℚ) *
                (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ)) / (L : ℚ)) -
          ((∑ ri : Fin 6,
              if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
                (rsumW.getD ri.val 0 : ℚ) *
                  ((Br [p1,p2,p3,p4,p5] (ri.val + 2) : Nat) : ℚ)
              else 0) / (L : ℚ)) -
          ((∑ wi : Fin 6, ∑ ri : Fin 6,
              if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
                ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
                  (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
              else 0) / (L : ℚ)) =
        - (((∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
              (typeW.getD ti.val 0 : ℚ) *
                (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ)) +
          (∑ ri : Fin 6,
              if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
                (rsumW.getD ri.val 0 : ℚ) *
                  ((Br [p1,p2,p3,p4,p5] (ri.val + 2) : Nat) : ℚ)
              else 0) +
          (∑ wi : Fin 6, ∑ ri : Fin 6,
              if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
                ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
                  (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
              else 0)) / (L : ℚ)) := by ring
    rw [hpartsEq]
    have hrhs : ((GeneralProfilesQ7Small.typeCapSum types typeW : Nat) : ℚ) +
        ((GeneralProfilesQ7Small.rsumCap n rsumW : Nat) : ℚ) +
        ((GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat) : ℚ) =
        ((GeneralProfilesQ7Small.typeCapSum types typeW +
          GeneralProfilesQ7Small.rsumCap n rsumW +
          GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW : Nat) : ℚ) := by
      push_cast; ring
    rw [hrhs] at hdiv
    simpa only [neg_div] using neg_le_neg hdiv
  exact hsumLower

end

end Q7Small
end GeneralProfilesD7
