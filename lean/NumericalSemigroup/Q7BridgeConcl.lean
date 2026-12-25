import NumericalSemigroup.Q7BridgeMain

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound

noncomputable section

/-! ## `dualAbsScaled` in additive list form -/

def foldTypesD : List TypeInfo → List Nat → Nat
  | [], [] => 0
  | t :: ts, w :: ws => w * t.cap + foldTypesD ts ws
  | _, _ => 0

lemma foldTypesD_eq_sum (types : List TypeInfo) (w : List Nat)
    (hlen : w.length = types.length) :
    foldTypesD types w =
      ∑ i : Fin types.length, w.getD i.1 0 * (types.get i).cap := by
  induction types generalizing w with
  | nil =>
      cases w <;> simp_all [foldTypesD]
  | cons t ts ih =>
      cases w with
      | nil => simp at hlen
      | cons w0 ws =>
          have hwl : ws.length = ts.length := by simpa using hlen
          simp only [foldTypesD]
          rw [ih ws hwl]
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
            List.getD_cons_zero, List.getD_cons_succ,
            List.getElem_cons_zero, List.getElem_cons_succ]

lemma foldl_add_eq_sum_nat {α : Type} (l : List α) (g : α → ℕ) (a : ℕ) :
    l.foldl (fun acc x => acc + g x) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (a + g x)]
      omega

lemma rsumPart_eq (n : Nat) (rsumW : List Nat) :
    ((List.range 6).foldl (fun acc i =>
      let r := i + 2
      acc + rsumW.getD i 0 * binom (n + r - 2) r) 0) =
      ∑ i : Fin 6, rsumW.getD i.1 0 * binom (n + (i.1 + 2) - 2) (i.1 + 2) := by
  have hrange : List.range 6 = [0,1,2,3,4,5] := rfl
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, zero_add]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ]
  norm_num
  ring

end
end Q7Bridge

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound

noncomputable section

lemma dualAbsScaled_decomp (p : List Nat) (n : Nat) (types : List TypeInfo) (typeW rsumW : List Nat)
    (hW : List (List (Nat × Nat))) :
    dualAbsScaled p n types typeW rsumW hW =
      foldTypesD types typeW +
      (∑ i : Fin 6, rsumW.getD i.1 0 * binom (n + (i.1 + 2) - 2) (i.1 + 2)) +
      (hW.getD 0 []).foldl (fun acc (w, h) =>
        let h1 := H1 p w
        acc + h * ((h1 + 1) * h1)) 0 := by
  unfold dualAbsScaled
  rw [rsumPart_eq]
  have hfold : dualAbsScaled.foldTypes types typeW = foldTypesD types typeW := by
    induction types generalizing typeW with
    | nil => cases typeW <;> rfl
    | cons t ts ih =>
        cases typeW with
        | nil => rfl
        | cons w ws =>
            simp only [dualAbsScaled.foldTypes, foldTypesD, ih ws]
  rw [hfold]

end
end Q7Bridge

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound

noncomputable section

lemma hpart_eq_nat (p : List Nat) (l : List (Nat × Nat))
    (hb : ∀ q ∈ l, 1 ≤ q.1 ∧ q.1 ≤ 7) :
    l.foldl (fun acc (w, h) =>
      let h1 := H1 p w
      acc + h * ((h1 + 1) * h1)) 0 =
    ∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
      rowWeight l w * ((H1 p w + 1) * H1 p w) := by
  rw [foldl_add_eq_sum_nat l
    (fun x : Nat × Nat => x.2 * ((H1 p x.1 + 1) * H1 p x.1)) 0, zero_add]
  rw [sum_Icc_rowWeight_mul (row := l) (g := fun w => (H1 p w + 1) * H1 p w)]
  congr 1
  apply List.map_congr_left
  intro q hq
  rw [if_pos (hb q hq)]

lemma hpart_rat (p : List Nat) (l : List (Nat × Nat))
    (hb : ∀ q ∈ l, 1 ≤ q.1 ∧ q.1 ≤ 7) :
    ((l.foldl (fun acc (w, h) =>
      let h1 := H1 p w
      acc + h * ((h1 + 1) * h1)) 0 : Nat) : ℚ) =
    ∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
      (rowWeight l w : ℚ) * (((H1 p w + 1 : Nat) : ℚ) * (H1 p w : ℚ)) := by
  rw [hpart_eq_nat p l hb]
  push_cast
  apply Finset.sum_congr rfl
  intro w hw
  push_cast
  ring

lemma sum_yType_cap_eq {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {i : Nat} (hi : i < 24) (r : Rec) (hL : 0 < r.L)
    (hncard : S.Pleft.card = 6 ∨ S.Pleft.card = 7) :
    (∑ τ : Paper5Q7Sound2.TypeIdx,
        yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)) τ *
          (Paper5Q7Sound2.capOf S τ : ℚ)) =
      - ((∑ k : Fin (typesOrigin (profileP S) (cellAt i)).length,
            (r.typeW.getD k.1 0 : ℚ) *
              ((typesOrigin (profileP S) (cellAt i)).get k).2.cap) / (r.L : ℚ)) := by
  classical
  let TO := typesOrigin (profileP S) (cellAt i)
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card :=
    profileP_sum_eq_Pleft S hq hp6
  have hnle7 : S.Pleft.card ≤ 7 := by rcases hncard with h | h <;> omega
  have hnd : (TO.map Prod.fst).Nodup := typesOrigin_fst_nodup _ _
  have hzero : ∀ τ : Paper5Q7Sound2.TypeIdx, τ ∉ TO.map Prod.fst →
      yTypeFrom r.typeW r.L TO τ * (Paper5Q7Sound2.capOf S τ : ℚ) = 0 := by
    intro τ hnot
    rw [yTypeFrom_eq_zero_of_not_mem r.typeW r.L TO hnot, zero_mul]
  have hmain := sum_typeIdx_eq_list_sum (f := fun τ : Paper5Q7Sound2.TypeIdx =>
      yTypeFrom r.typeW r.L TO τ * (Paper5Q7Sound2.capOf S τ : ℚ)) hnd hzero
  rw [hmain]
  have hmap : ((TO.map Prod.fst).map (fun τ : Paper5Q7Sound2.TypeIdx =>
      yTypeFrom r.typeW r.L TO τ * (Paper5Q7Sound2.capOf S τ : ℚ))) =
      TO.map (fun q : Paper5Q7Sound2.TypeIdx × TypeInfo =>
        yTypeFrom r.typeW r.L TO q.1 * (Paper5Q7Sound2.capOf S q.1 : ℚ)) := by
    rw [List.map_map]; rfl
  rw [hmap]
  rw [list_map_sum_eq_fin_sum TO (fun q : Paper5Q7Sound2.TypeIdx × TypeInfo =>
    yTypeFrom r.typeW r.L TO q.1 * (Paper5Q7Sound2.capOf S q.1 : ℚ))]
  have hterm : ∀ k : Fin TO.length,
      yTypeFrom r.typeW r.L TO (TO.get k).1 *
        (Paper5Q7Sound2.capOf S (TO.get k).1 : ℚ) =
      -(((r.typeW.getD k.1 0 : ℚ) * ((TO.get k).2.cap : ℚ)) / (r.L : ℚ)) := by
    intro k
    have hmem : TO.get k ∈ TO := by
      rw [List.get_eq_getElem]; exact List.getElem_mem _
    have hfields := typesOrigin_mem_fields S S.Pleft.card hsum hnle7 hi hmem
    rw [yTypeFrom_at r.typeW r.L TO hnd k]
    have hcap : (Paper5Q7Sound2.capOf S (TO.get k).1 : ℚ) = ((TO.get k).2.cap : ℚ) := by
      rw [hfields.2.2.2]
    rw [hcap]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

end
end Q7Bridge

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound

noncomputable section

lemma foldTypesD_map_snd_eq (TO : List (Paper5Q7Sound2.TypeIdx × TypeInfo)) (w : List Nat)
    (hlen : w.length = TO.length) :
    foldTypesD (TO.map Prod.snd) w =
      ∑ k : Fin TO.length, w.getD k.1 0 * (TO.get k).2.cap := by
  induction TO generalizing w with
  | nil => cases w <;> simp_all [foldTypesD]
  | cons q rest ih =>
      cases w with
      | nil => simp at hlen
      | cons w0 ws =>
          have hwl : ws.length = rest.length := by simpa using hlen
          simp only [List.map_cons, foldTypesD]
          rw [ih ws hwl]
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]
          simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
            List.getD_cons_zero, List.getD_cons_succ,
            List.getElem_cons_zero, List.getElem_cons_succ]

lemma sum_yR_B_eq {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hncard : S.Pleft.card = 6 ∨ S.Pleft.card = 7) (r : Rec) :
    (∑ rr ∈ (Finset.Icc 2 7 : Finset Nat),
        yRFrom r rr * (Paper5Q7Sound.Bchoose S.Pleft.card rr : ℚ)) =
      - ((∑ i : Fin 6, (r.rsumW.getD i.1 0 : ℚ) *
            (binom (S.Pleft.card + (i.1 + 2) - 2) (i.1 + 2) : ℚ)) / (r.L : ℚ)) := by
  have hnle7 : S.Pleft.card ≤ 7 := by rcases hncard with h | h <;> omega
  have hterm : ∀ rr, 2 ≤ rr → rr ≤ 7 →
      yRFrom r rr * (Paper5Q7Sound.Bchoose S.Pleft.card rr : ℚ) =
        -(((r.rsumW.getD (rr - 2) 0 : ℚ) * (binom (S.Pleft.card + rr - 2) rr : ℚ)) /
          (r.L : ℚ)) := by
    intro rr h2 h7
    unfold yRFrom Paper5Q7Sound.Bchoose
    rw [if_pos ⟨h2, h7⟩]
    have hchoose : (Nat.choose (S.Pleft.card + rr - 2) rr : ℚ) =
        (binom (S.Pleft.card + rr - 2) rr : ℚ) := by
      rw [binom_eq_natChoose (by omega) (by omega)]
    rw [hchoose]
    ring
  rw [sum_Icc2_7_q]
  rw [hterm 2 (by norm_num) (by norm_num), hterm 3 (by norm_num) (by norm_num),
    hterm 4 (by norm_num) (by norm_num), hterm 5 (by norm_num) (by norm_num),
    hterm 6 (by norm_num) (by norm_num), hterm 7 (by norm_num) (by norm_num)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.add_assoc]
  ring

lemma sum_yH_h2_eq {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) (r : Rec)
    (hwr : ∀ q ∈ r.hW.getD 0 [], 1 ≤ q.1 ∧ q.1 ≤ 7) :
    (∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
        yHFrom r w 2 *
          ((((fun w => GeneralProfileBands.gBand S w 1) w + 1 : Nat) : ℚ) *
            ((fun w => GeneralProfileBands.gBand S w 1) w : ℚ))) =
      - (((r.hW.getD 0 []).foldl (fun acc (w, h) =>
          let h1 := H1 (profileP S) w
          acc + h * ((h1 + 1) * h1)) 0 : Nat) : ℚ) / (r.L : ℚ) := by
  let l := r.hW.getD 0 []
  have h1 : ∀ w, w ∈ (Finset.Icc 1 7 : Finset Nat) →
      yHFrom r w 2 = -((rowWeight l w : ℚ) / (r.L : ℚ)) := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hw7 : w ≤ 7 := (Finset.mem_Icc.mp hw).2
    unfold yHFrom
    rw [if_pos ⟨by norm_num, by norm_num, hw1, hw7⟩]
  have hpart := hpart_rat (profileP S) l hwr
  calc
    (∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
        yHFrom r w 2 *
          ((((fun w => GeneralProfileBands.gBand S w 1) w + 1 : Nat) : ℚ) *
            ((fun w => GeneralProfileBands.gBand S w 1) w : ℚ)))
        = ∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
            -((rowWeight l w : ℚ) / (r.L : ℚ) *
              (((H1 (profileP S) w + 1 : Nat) : ℚ) * (H1 (profileP S) w : ℚ))) := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [h1 w hw]
          dsimp only
          rw [gBand_eq_H1 S hq hp6 hw]
          ring
    _ = -(∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
            (rowWeight l w : ℚ) / (r.L : ℚ) *
              (((H1 (profileP S) w + 1 : Nat) : ℚ) * (H1 (profileP S) w : ℚ))) := by
          rw [Finset.sum_neg_distrib]
    _ = -((∑ w ∈ (Finset.Icc 1 7 : Finset Nat),
            (rowWeight l w : ℚ) *
              (((H1 (profileP S) w + 1 : Nat) : ℚ) * (H1 (profileP S) w : ℚ))) /
          (r.L : ℚ)) := by
          rw [Finset.sum_div]
          congr 1
          apply Finset.sum_congr rfl
          intro w hw
          ring
    _ = - (((r.hW.getD 0 []).foldl (fun acc (w, h) =>
          let h1 := H1 (profileP S) w
          acc + h * ((h1 + 1) * h1)) 0 : Nat) : ℚ) / (r.L : ℚ) := by
          rw [← hpart]
          simp only [l]
          ring

end
end Q7Bridge

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound

noncomputable section

lemma dualObj_yFrom_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hncard : S.Pleft.card = 6 ∨ S.Pleft.card = 7)
    {i : Nat} (hi : i < 24) (r : Rec) (hL : 0 < r.L)
    (htypesLen : (typesFromRaw (cellAt i) (rawStates (profileP S))).length = r.typeW.length)
    (hwr : ∀ q ∈ r.hW.getD 0 [], 1 ≤ q.1 ∧ q.1 ≤ 7) :
    Paper5Q7Sound.dualObj S.Pleft.card Paper5Q7Sound2.rOf
        (Paper5Q7Sound2.capOf S) (fun w => GeneralProfileBands.gBand S w 1)
        (yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)))
        (yRFrom r) (yHFrom r) =
      - ((dualAbsScaled (profileP S) S.Pleft.card
            (typesFromRaw (cellAt i) (rawStates (profileP S)))
            r.typeW r.rsumW r.hW : ℕ) : ℚ) / (r.L : ℚ) := by
  classical
  let TO := typesOrigin (profileP S) (cellAt i)
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card :=
    profileP_sum_eq_Pleft S hq hp6
  have hTy : TO.map Prod.snd = typesFromRaw (cellAt i) (rawStates (profileP S)) :=
    typesOrigin_map_snd (profileP S) (cellAt i)
  have hlenVar : r.typeW.length = TO.length := by
    rw [← htypesLen, ← hTy]
    simp
  have hfold := foldTypesD_map_snd_eq TO r.typeW hlenVar
  have htypeSum := sum_yType_cap_eq (S := S) hq hp6 hi r hL hncard
  have hRSum := sum_yR_B_eq (S := S) hq hp6 hncard r
  have hHSum := sum_yH_h2_eq (S := S) hq hp6 r hwr
  unfold Paper5Q7Sound.dualObj
  rw [htypeSum, hRSum, hHSum]
  rw [dualAbsScaled_decomp]
  rw [← hTy, hfold]
  push_cast
  ring

end
end Q7Bridge

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound

noncomputable section

lemma record_gt_margin (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hncard : S.Pleft.card = 6 ∨ S.Pleft.card = 7)
    {i : Nat} (hi : i < 24) (r : Rec) (hrcell : r.cell = i)
    (hcheck : checkRecWithRaw (profileP S) (rawStates (profileP S)) r = true)
    (hwr : ∀ q ∈ r.hW.getD 0 [], 1 ≤ q.1 ∧ q.1 ≤ 7)
    (hcg : Paper5Q7Sound2.CellGood (semCellAt i) (Paper5Q7Sound2.alphaQ S)) :
    (-1 : ℚ) <
      Paper5Q7Sound.linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
          (fun j => S.p j) (semCellAt i).lam +
        Paper5Q7Sound.dualObj S.Pleft.card Paper5Q7Sound2.rOf
          (Paper5Q7Sound2.capOf S) (fun w => GeneralProfileBands.gBand S w 1)
          (yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)))
          (yRFrom r) (yHFrom r) + (semCellAt i).extra := by
  classical
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card :=
    profileP_sum_eq_Pleft S hq hp6
  have hnEq : nOf (profileP S) = S.Pleft.card := by
    rw [nOf_profileP, hsum]
  have hfacts := checkRec_facts (profileP S) (rawStates (profileP S)) r hcheck
  rcases hfacts with
    ⟨hcell_lt, hp_len, hLpos, hDpos, htypesLen, hrsumLen, hWlen, hcheckTypes, hmargin⟩
  rw [hrcell] at htypesLen hcheckTypes hmargin
  rw [hnEq] at hcheckTypes hmargin
  have hmarginQ : ((dualAbsScaled (profileP S) S.Pleft.card
        (typesFromRaw (cellAt i) (rawStates (profileP S))) r.typeW r.rsumW r.hW : ℕ) : ℚ) *
      (((cellAt i).ld : ℚ) * ((cellAt i).ed : ℚ)) <
      (((Kfun S.Pleft.card - S.Pleft.card * LpFun (profileP S) + 1 : Nat)) : ℚ) *
        (((cellAt i).ld : ℚ) * (r.L : ℚ) * ((cellAt i).ed : ℚ)) +
        ((cellAt i).en : ℚ) * ((cellAt i).ld : ℚ) * (r.L : ℚ) +
        (S.Pleft.card : ℚ) * ((cellAt i).ln : ℚ) * (r.L : ℚ) * ((cellAt i).ed : ℚ) := by
    exact_mod_cast hmargin
  rcases semCellAt_compat hi with ⟨hopen, hln, hldEq, hmn, hmd, hen, hedEq⟩
  have hldpos : (0 : ℚ) < ((cellAt i).ld : ℚ) := by
    rw [← hldEq]
    exact_mod_cast hcg.ld_pos
  have hedpos : (0 : ℚ) < ((cellAt i).ed : ℚ) := by
    rw [← hedEq]
    exact_mod_cast hcg.ed_pos
  have hLQ : (0 : ℚ) < (r.L : ℚ) := by exact_mod_cast hLpos
  have hld_ne : ((cellAt i).ld : ℚ) ≠ 0 := ne_of_gt hldpos
  have hed_ne : ((cellAt i).ed : ℚ) ≠ 0 := ne_of_gt hedpos
  have hL_ne : (r.L : ℚ) ≠ 0 := ne_of_gt hLQ
  have hlamEq : (semCellAt i).lam = ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) := by
    unfold Paper5Q7Sound.Cell.lam
    rw [hln, hldEq]
  have hlamEq' : (semCellAt i).lam = ((semCellAt i).ln : ℚ) / ((semCellAt i).ld : ℚ) := rfl
  have hextraEq : (semCellAt i).extra = ((cellAt i).en : ℚ) / ((cellAt i).ed : ℚ) := by
    unfold Paper5Q7Sound.Cell.extra
    rw [hen, hedEq]
  have hlinConst : Paper5Q7Sound.linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
      (fun j => S.p j) (semCellAt i).lam =
      ((Kfun S.Pleft.card - S.Pleft.card * LpFun (profileP S) : Nat) : ℚ) +
        ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) * (S.Pleft.card : ℚ) := by
    unfold Paper5Q7Sound.linConst
    have hK := K0_eq S S.Pleft.card hsum hncard
    rw [hlamEq]
    dsimp only
    rw [hK]
    ring
  have hdual := dualObj_yFrom_eq (S := S) hq hp6 hncard hi r hLpos htypesLen hwr
  set D : ℚ := ((cellAt i).ld : ℚ) * (r.L : ℚ) * ((cellAt i).ed : ℚ)
  have hDpos : 0 < D := by
    dsimp [D]; positivity
  set X : ℚ := Paper5Q7Sound.linConst S.Pleft.card (FinalConditional.Phi 7 S.Pleft.card)
      (fun j => S.p j) (semCellAt i).lam +
    Paper5Q7Sound.dualObj S.Pleft.card Paper5Q7Sound2.rOf
      (Paper5Q7Sound2.capOf S) (fun w => GeneralProfileBands.gBand S w 1)
      (yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)))
      (yRFrom r) (yHFrom r) + (semCellAt i).extra
  have hpos : 0 < (X + 1) * D := by
    have hXeq : X + 1 =
        ((Kfun S.Pleft.card - S.Pleft.card * LpFun (profileP S) : Nat) : ℚ) +
          ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) * (S.Pleft.card : ℚ) +
          (-((dualAbsScaled (profileP S) S.Pleft.card
              (typesFromRaw (cellAt i) (rawStates (profileP S))) r.typeW r.rsumW r.hW : ℕ) : ℚ) /
            (r.L : ℚ)) +
          ((cellAt i).en : ℚ) / ((cellAt i).ed : ℚ) + 1 := by
      dsimp [X]
      rw [hlinConst, hdual, hextraEq]
    have hEq : (X + 1) * D =
        ((((Kfun S.Pleft.card - S.Pleft.card * LpFun (profileP S) + 1 : Nat)) : ℚ) *
          (((cellAt i).ld : ℚ) * (r.L : ℚ) * ((cellAt i).ed : ℚ)) +
          ((cellAt i).en : ℚ) * ((cellAt i).ld : ℚ) * (r.L : ℚ) +
          (S.Pleft.card : ℚ) * ((cellAt i).ln : ℚ) * (r.L : ℚ) * ((cellAt i).ed : ℚ)) -
        ((dualAbsScaled (profileP S) S.Pleft.card
            (typesFromRaw (cellAt i) (rawStates (profileP S))) r.typeW r.rsumW r.hW : ℕ) : ℚ) *
          ((cellAt i).ld : ℚ) * ((cellAt i).ed : ℚ) := by
      rw [hXeq]
      dsimp [D]
      push_cast
      field_simp [hld_ne, hed_ne, hL_ne]
      ring
    rw [hEq]
    linarith [hmarginQ]
  have hpos2 : 0 < X + 1 := by
    have h := pos_of_mul_pos_left hpos (le_of_lt hDpos)
    linarith
  linarith

end
end Q7Bridge

namespace Q7Bridge

open GeneralProfilesD7
open Paper5Q7Sound
open Paper5Q7Sound2

noncomputable section

def hWOkRec (r : Rec) : Bool :=
  r.hW.all (fun g => g.all (fun p => decide (1 ≤ p.1) && decide (p.1 ≤ 7)))

set_option maxRecDepth 1000000
set_option maxHeartbeats 0 in
theorem allBlocks_hWOk :
    allBlocks.all (fun b => b.recs.all hWOkRec) = true := by
  rfl

lemma hWOkRec_spec {r : Rec} (h : hWOkRec r = true) :
    ∀ row ∈ r.hW, ∀ q ∈ row, 1 ≤ q.1 ∧ q.1 ≤ 7 := by
  unfold hWOkRec at h
  rw [List.all_eq_true] at h
  intro row hrow q hq
  have h1 := List.all_eq_true.mp (h row hrow) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

lemma hWrange_of_mem_allBlocks {b : ProfileBlock} (hb : b ∈ allBlocks)
    {r : Rec} (hr : r ∈ b.recs) :
    ∀ row ∈ r.hW, ∀ q ∈ row, 1 ≤ q.1 ∧ q.1 ≤ 7 := by
  have hb' := List.all_eq_true.mp allBlocks_hWOk b hb
  have hr' := List.all_eq_true.mp hb' r hr
  exact hWOkRec_spec hr'

lemma find?_mem_some {α : Type} {f : α → Bool} {l : List α} {a : α}
    (h : l.find? f = some a) : a ∈ l := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
      by_cases hx : f x = true
      · rw [List.find?_cons_of_pos hx] at h
        simp only [Option.some.injEq] at h
        subst h
        exact List.mem_cons_self ..
      · rw [List.find?_cons_of_neg hx] at h
        exact List.mem_cons_of_mem x (ih h)

lemma exists_cell_index (S : NS) :
    ∃ i < 24, Paper5Q7Sound2.CellContains (semCellAt i) (Paper5Q7Sound2.alphaQ S) := by
  rcases Paper5Q7Sound2.exists_cell_of_mem (Paper5Q7Sound2.alphaQ_nonneg S) (Paper5Q7Sound2.alphaQ_lt_one S) with ⟨c, hmem, hcont⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨k, hk, hget⟩
  have hk24 : k < 24 := by
    have hlen : Paper5Q7Sound2.cells24.length = 24 := cells24_length
    omega
  refine ⟨k, hk24, ?_⟩
  have hsem : semCellAt k = c := by
    rw [semCellAt_eq_getElem k hk24]
    exact hget
  simpa [hsem] using hcont

lemma dual_coverage_n67 : Paper5Q7Sound2.N67DualCoverage := by
  intro S hq hp6 hncard
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card :=
    profileP_sum_eq_Pleft S hq hp6
  have hnle7 : S.Pleft.card ≤ 7 := by rcases hncard with h | h <;> omega
  rcases exists_cell_index S with ⟨i, hi, hcont⟩
  have hcg : Paper5Q7Sound2.CellGood (semCellAt i) (Paper5Q7Sound2.alphaQ S) :=
    Paper5Q7Sound2.cellGood_of_mem_cells24 (semCellAt_mem i hi) hcont
  have hp_len : (profileP S).length = 5 := profileP_length S
  have hp1 : 1 ≤ (profileP S).getD 0 0 := by
    unfold profileP
    simpa using GeneralProfileBands.p_one_pos (S := S)
  have hsum_n : nOf (profileP S) = S.Pleft.card := by
    rw [nOf_profileP, hsum]
  obtain ⟨b, r, hlook, hlookrec, hbp, hbn, hcheckBlock, hrcell, hcheckRec, hcheckRecord⟩ :=
    coverage S.Pleft.card (profileP S) i hncard hp_len hp1 hsum_n hi
  have hcheck : checkRecWithRaw (profileP S) (rawStates (profileP S)) r = true :=
    hcheckRecord
  have hr_mem : r ∈ b.recs := by
    unfold lookupRecord at hlookrec
    rw [hlook] at hlookrec
    exact find?_mem_some hlookrec
  have hb_mem : b ∈ allBlocks := by
    unfold lookupBlock at hlook
    exact find?_mem_some hlook
  have hwr := hWrange_of_mem_allBlocks hb_mem hr_mem
  have hwr0 : ∀ q ∈ r.hW.getD 0 [], 1 ≤ q.1 ∧ q.1 ≤ 7 := by
    intro q hq
    cases hw : r.hW with
    | nil => simp [List.getD, hw] at hq
    | cons row rest =>
        have hrowmem : row ∈ r.hW := by rw [hw]; exact List.mem_cons_self ..
        have hget : r.hW.getD 0 [] = row := by simp [List.getD, hw]
        rw [hget] at hq
        exact hwr row hrowmem q hq
  refine ⟨semCellAt i, Paper5Q7Sound2.alphaQ S,
    yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)),
    yRFrom r, yHFrom r, hcg, rfl, ?_, ?_⟩
  · exact record_dual_feasible S hq hp6 hncard hi r hrcell hcheck hwr hcg
  · exact record_gt_margin S hq hp6 hncard hi r hrcell hcheck hwr0 hcg

theorem lem_d7n267_n67 :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  Paper5Q7Sound2.lem_d7n267_n67_of_coverage dual_coverage_n67

end
end Q7Bridge
