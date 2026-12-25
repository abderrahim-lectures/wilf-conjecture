import NumericalSemigroup.M3Margin

/-!
# Semantic margin inequalities for LP certificates
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma sum_row0_lpY_rhs0_parts (p1 p2 p3 p4 p5 : Nat)
    (c : Cell)
    (hW : List (List (Nat × Nat))) (L : Nat)
    (typeW rsumW : List Nat) (hL : 0 < L) :
    (∑ row : Row0 [p1,p2,p3,p4,p5] c,
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L row *
          rhs0 [p1,p2,p3,p4,p5] c row) =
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
          else 0) / (L : ℚ)) := by
  rw [sum_row0_decomp [p1,p2,p3,p4,p5] c
    (fun row => lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L row *
      rhs0 [p1,p2,p3,p4,p5] c row)]
  have hLne : (L : ℚ) ≠ 0 := by
    have hq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
    exact ne_of_gt hq
  have hTypeSum :
      (∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
            ⟨Sum.inl ti, by simp [row0Active]⟩ *
          rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inl ti, by simp [row0Active]⟩) =
        - ((∑ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
            (typeW.getD ti.val 0 : ℚ) *
              (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ)) / (L : ℚ)) := by
    have hfun : ∀ ti : Fin (numTypes [p1,p2,p3,p4,p5] c),
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
            ⟨Sum.inl ti, by simp [row0Active]⟩ *
          rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inl ti, by simp [row0Active]⟩ =
        - ((typeW.getD ti.val 0 : ℚ) *
            (((typeAt [p1,p2,p3,p4,p5] c ti).cap : Nat) : ℚ) / (L : ℚ)) := by
      intro ti
      unfold lpRowY rhs0
      dsimp only
      ring
    rw [Finset.sum_congr rfl (fun ti _ => hfun ti)]
    simp_rw [Finset.sum_neg_distrib]
    rw [Finset.sum_div]
  have hRsum :
      (∑ ri : Fin 6,
        if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
          lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
              ⟨Sum.inr (Sum.inl ri), h⟩ *
            rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inl ri), h⟩
        else 0) =
        - ((∑ ri : Fin 6,
            if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
              (rsumW.getD ri.val 0 : ℚ) *
                ((Br [p1,p2,p3,p4,p5] (ri.val + 2) : Nat) : ℚ)
            else 0) / (L : ℚ)) := by
    have hfun : ∀ ri : Fin 6,
        (if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
            lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
                ⟨Sum.inr (Sum.inl ri), h⟩ *
              rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inl ri), h⟩
          else 0) =
        - ((if h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true then
              (rsumW.getD ri.val 0 : ℚ) *
                ((Br [p1,p2,p3,p4,p5] (ri.val + 2) : Nat) : ℚ)
            else 0) / (L : ℚ)) := by
      intro ri
      by_cases h : hasTypeR [p1,p2,p3,p4,p5] c (ri.val + 2) = true
      · rw [dif_pos h, dif_pos h]
        unfold lpRowY rhs0
        dsimp only
        ring
      · rw [dif_neg h, dif_neg h]
        simp
    rw [Finset.sum_congr rfl (fun ri _ => hfun ri)]
    simp_rw [Finset.sum_neg_distrib]
    rw [Finset.sum_div]
  have hBand :
      (∑ wi : Fin 6, ∑ ri : Fin 6,
        if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
          lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
              ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ *
            rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩
        else 0) =
        - ((∑ wi : Fin 6, ∑ ri : Fin 6,
            if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
              ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
                (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
            else 0) / (L : ℚ)) := by
    have hfun : ∀ (wi ri : Fin 6),
        (if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
            lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L
                ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ *
              rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩
          else 0) =
        - ((if h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true then
              ((hWeight hW ri.val (wi.val + 1) : Nat) : ℚ) *
                (rhs0 [p1,p2,p3,p4,p5] c ⟨Sum.inr (Sum.inr (wi, ri)), h⟩ : ℚ)
            else 0) / (L : ℚ)) := by
      intro wi ri
      by_cases h : bandActive [p1,p2,p3,p4,p5] c (wi.val + 1) (ri.val + 2) = true
      · rw [dif_pos h, dif_pos h]
        unfold lpRowY
        dsimp only
        ring
      · rw [dif_neg h, dif_neg h]
        simp
    rw [Finset.sum_congr rfl (fun wi _ => Finset.sum_congr rfl (fun ri _ => hfun wi ri))]
    simp_rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.sum_div]
  rw [hTypeSum, hRsum, hBand]
  ring

lemma marginOK_prop (p1 p2 p3 p4 p5 n L dualAbs : Nat) (c : GeneralProfilesQ7Small.Cell)
    (h : GeneralProfilesQ7Small.marginOK p1 p2 p3 p4 p5 n c L dualAbs = true) :
    dualAbs * c.ld * c.ed +
        n * GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 * c.ld * L * c.ed <
      (GeneralProfilesQ7Small.Kfun n + 1) * c.ld * L * c.ed +
        c.en * c.ld * L + c.ln * n * L * c.ed := by
  unfold GeneralProfilesQ7Small.marginOK at h
  simpa [Nat.ble_eq] using h

theorem checkLP_margin_lower_bound (p1 p2 p3 p4 p5 : Nat) (hp1 : 1 ≤ p1)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (L : Nat) (typeW rsumW : List Nat) (hW : List (List (Nat × Nat)))
    (hchk : GeneralProfilesQ7Small.checkLP p1 p2 p3 p4 p5
      (GeneralProfilesQ7Small.cellAt ic)
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic) (rawStates p1 p2 p3 p4 p5))
      L typeW rsumW hW = true) :
    (-1 : ℚ) < constQ [p1,p2,p3,p4,p5]
        (toModelCell (GeneralProfilesQ7Small.cellAt ic)) +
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
  have hprops := checkLP_props p1 p2 p3 p4 p5 cc types L typeW rsumW hW hchk
  rcases hprops with ⟨hL, hlenT, hlenR, hlenH, hvH, hcheck, hmargin⟩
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
  -- checker margin as a rational inequality
  let hdualAbs : Nat := GeneralProfilesQ7Small.typeCapSum types typeW +
    GeneralProfilesQ7Small.rsumCap n rsumW +
    GeneralProfilesQ7Small.h2Cap p1 p2 p3 p4 p5 hW
  have hmargin' : GeneralProfilesQ7Small.marginOK p1 p2 p3 p4 p5 n cc L hdualAbs = true := by
    simpa [hdualAbs, ← hndef] using hmargin
  have hmProp := marginOK_prop p1 p2 p3 p4 p5 n L hdualAbs cc hmargin'
  have hmQ : ((hdualAbs : Nat) : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
      (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
        (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) <
      ((GeneralProfilesQ7Small.Kfun n : ℚ) + 1) * (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) +
        (cc.en : ℚ) * (cc.ld : ℚ) * (L : ℚ) +
        (cc.ln : ℚ) * (n : ℚ) * (L : ℚ) * (cc.ed : ℚ) := by
    exact_mod_cast hmProp
  -- core algebraic margin
  have hK0 := Kfun_cons5_eq p1 p2 p3 p4 p5 hn3 hn5
  have hK : Kfun (nOf [p1,p2,p3,p4,p5]) =
      (GeneralProfilesQ7Small.Kfun n : Int) := by
    simpa [← hndef] using hK0
  have hLp := LpFun_cons5 p1 p2 p3 p4 p5
  have hconstQ : constQ [p1,p2,p3,p4,p5] c =
      (GeneralProfilesQ7Small.Kfun n : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
        ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
        ((cc.en : ℚ) / (cc.ed : ℚ)) := by
    unfold constQ Cell.lam Cell.extra
    rw [hK, hLp, hnEq, hcln, hcld, hcen, hced]
    norm_num
  have hcore : (-1 : ℚ) <
      (GeneralProfilesQ7Small.Kfun n : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
        ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
        ((cc.en : ℚ) / (cc.ed : ℚ)) -
        ((hdualAbs : Nat) : ℚ) / (L : ℚ) := by
    have hprod : (0 : ℚ) < (L : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) := by positivity
    have hdiff : 0 <
        ((GeneralProfilesQ7Small.Kfun n : ℚ) + 1) * (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) +
          (cc.en : ℚ) * (cc.ld : ℚ) * (L : ℚ) +
          (cc.ln : ℚ) * (n : ℚ) * (L : ℚ) * (cc.ed : ℚ) -
        (((hdualAbs : Nat) : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
            (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ)) := by linarith [hmQ]
    have hEq : ((GeneralProfilesQ7Small.Kfun n : ℚ) + 1) * (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ) +
          (cc.en : ℚ) * (cc.ld : ℚ) * (L : ℚ) +
          (cc.ln : ℚ) * (n : ℚ) * (L : ℚ) * (cc.ed : ℚ) -
        (((hdualAbs : Nat) : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ) +
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) *
            (cc.ld : ℚ) * (L : ℚ) * (cc.ed : ℚ)) =
        (1 + ((GeneralProfilesQ7Small.Kfun n : ℚ) -
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
          ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
          ((cc.en : ℚ) / (cc.ed : ℚ)) -
          ((hdualAbs : Nat) : ℚ) / (L : ℚ))) *
          ((L : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ)) := by
      field_simp [hLne, hldne, hedne]
      ring_nf
    have hposA : 0 < 1 + ((GeneralProfilesQ7Small.Kfun n : ℚ) -
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
          ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
          ((cc.en : ℚ) / (cc.ed : ℚ)) -
          ((hdualAbs : Nat) : ℚ) / (L : ℚ)) := by
      have hdiff' : 0 < (1 + ((GeneralProfilesQ7Small.Kfun n : ℚ) -
          (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
          ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
          ((cc.en : ℚ) / (cc.ed : ℚ)) -
          ((hdualAbs : Nat) : ℚ) / (L : ℚ))) *
          ((L : ℚ) * (cc.ld : ℚ) * (cc.ed : ℚ)) := by
        rw [← hEq]
        exact hdiff
      rw [mul_comm] at hdiff'
      exact pos_of_mul_pos_right hdiff' (le_of_lt hprod)
    linarith
  have hconstQc : constQ [p1,p2,p3,p4,p5] c =
      (GeneralProfilesQ7Small.Kfun n : ℚ) -
        (n : ℚ) * (GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 : ℚ) +
        ((cc.ln : ℚ) / (cc.ld : ℚ)) * (n : ℚ) +
        ((cc.en : ℚ) / (cc.ed : ℚ)) := hconstQ
  -- conclude
  have hdualle : - ((hdualAbs : Nat) : ℚ) / (L : ℚ) ≤
      ∑ row : Row0 [p1,p2,p3,p4,p5] c,
        lpRowY [p1,p2,p3,p4,p5] c typeW rsumW hW L row *
          rhs0 [p1,p2,p3,p4,p5] c row := by
    simpa [hdualAbs, Nat.cast_add] using hsumLower
  rw [neg_div] at hdualle
  linarith [hcore, hdualle, hconstQc]

end

end Q7Small
end GeneralProfilesD7
