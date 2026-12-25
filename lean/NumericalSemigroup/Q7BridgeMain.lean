import NumericalSemigroup.Q7BridgeArith

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

/-! ## Extraction of the `checkRecWithRaw` conjuncts -/

lemma checkRec_facts (p : List Nat) (raw : List (Nat × Nat × Nat × Nat)) (r : Rec)
    (h : checkRecWithRaw p raw r = true) :
    r.cell < 24 ∧ p.length = 5 ∧ 0 < r.L ∧ 0 < r.lowD ∧
    (typesFromRaw (cellAt r.cell) raw).length = r.typeW.length ∧
    r.rsumW.length = 6 ∧ r.hW.length = 6 ∧
    checkTypes p (nOf p) (cellAt r.cell) r.L r.rsumW r.hW
      (typesFromRaw (cellAt r.cell) raw) r.typeW = true ∧
    dualAbsScaled p (nOf p) (typesFromRaw (cellAt r.cell) raw)
        r.typeW r.rsumW r.hW * ((cellAt r.cell).ld * (cellAt r.cell).ed) <
      (Kfun (nOf p) - nOf p * LpFun p + 1) *
          ((cellAt r.cell).ld * r.L * (cellAt r.cell).ed) +
        (cellAt r.cell).en * (cellAt r.cell).ld * r.L +
        nOf p * (cellAt r.cell).ln * r.L * (cellAt r.cell).ed := by
  have h' := h
  simp only [checkRecWithRaw, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  tauto

/-! ## `xOf ≠ 0` implies a positive type capacity -/

lemma capOf_pos_of_mem_stratumType {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {τ : Paper5Q7Sound2.TypeIdx} {j : Nat} {x : Nat}
    (hxmem : x ∈ Paper5Q7Sound2.stratumType S τ j) :
    0 < Paper5Q7Sound2.capOf S τ := by
  classical
  have hxG : x ∈ Depth5Gen.gStratum S S.Pleft j (Paper5Q7Sound2.rOf τ) := by
    have h := hxmem
    unfold Paper5Q7Sound2.stratumType at h
    exact (Finset.mem_filter.mp h).1
  have hidx : Paper5Q7Sound2.idxOfSym S (Paper5Q7Sound2.repSym S.Pleft (r := Paper5Q7Sound2.rOf τ) x) = τ.1 := by
    have h := hxmem
    unfold Paper5Q7Sound2.stratumType at h
    exact (Finset.mem_filter.mp h).2
  have hr7 : Paper5Q7Sound2.rOf τ ≤ 7 := Paper5Q7Sound2.rOf_le_seven τ
  have hmB : ∀ a ∈ Paper5Q7Sound2.repSym S.Pleft (r := Paper5Q7Sound2.rOf τ) x,
      a ∈ Paper5Q7Sound2.Bset7 S :=
    Paper5Q7Sound2.repSym_mem_Bset hq hxG
  unfold Paper5Q7Sound2.capOf
  apply Finset.prod_pos
  intro u hu
  by_cases hc : Paper5Q7Sound2.cnt τ u = 0
  · simp [hc]
  · have hcpos : 0 < Paper5Q7Sound2.cnt τ u := Nat.pos_of_ne_zero hc
    have hsym : Paper5Q7Sound2.symCount S u
        (Paper5Q7Sound2.repSym S.Pleft (r := Paper5Q7Sound2.rOf τ) x) =
        Paper5Q7Sound2.cnt τ u :=
      (Paper5Q7Sound2.cnt_eq_symCount_of_idxOfSym S
        (Paper5Q7Sound2.repSym S.Pleft (r := Paper5Q7Sound2.rOf τ) x)
        hr7 hidx u).symm
    have hpos : 0 < Paper5Q7Sound2.symCount S u
        (Paper5Q7Sound2.repSym S.Pleft (r := Paper5Q7Sound2.rOf τ) x) := by
      rw [hsym]; exact hcpos
    have hex : ∃ a ∈ (Paper5Q7Sound2.repSym S.Pleft
        (r := Paper5Q7Sound2.rOf τ) x : Multiset Nat),
        S.inLevel (u.1 + 1) a := by
      have h := hpos
      unfold Paper5Q7Sound2.symCount at h
      rw [Multiset.countP_pos] at h
      exact h
    rcases hex with ⟨a, ha, hlevel⟩
    have hamem : a ∈ Paper5Q7Sound2.Ble S u := by
      rw [Paper5Q7Sound2.mem_Ble]
      exact ⟨hmB a ha, hlevel⟩
    have hcardpos : 0 < (Paper5Q7Sound2.Ble S u).card :=
      Finset.card_pos.mpr ⟨a, hamem⟩
    have hbpos : 0 < Paper5Q7Sound2.bOf S u := by
      rw [← Paper5Q7Sound2.Ble_card hq u]
      exact hcardpos
    have hle : Paper5Q7Sound2.cnt τ u ≤
        Paper5Q7Sound2.bOf S u + Paper5Q7Sound2.cnt τ u - 1 := by omega
    exact Nat.choose_pos hle

lemma xOf_ne_zero_cap_ne_zero {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {τ : Paper5Q7Sound2.TypeIdx} {j : Nat}
    (hx : Paper5Q7Sound2.xOf S τ j ≠ 0) :
    Paper5Q7Sound2.capOf S τ ≠ 0 := by
  classical
  intro hcap0
  apply hx
  unfold Paper5Q7Sound2.xOf
  by_cases hj : j ∈ Paper5Q7Sound.Jset
  · rw [if_pos hj]
    rw [Nat.cast_eq_zero]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hxmem
    have hpos := capOf_pos_of_mem_stratumType hq hp6 hxmem
    omega
  · rw [if_neg hj]


/-! ## Extracting a semantic type entry for a nonzero primal variable -/

lemma typesOrigin_get_fields (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    {i : Nat} (hi : i < 24)
    (idx : Fin (typesOrigin (profileP S) (cellAt i)).length) :
    ((typesOrigin (profileP S) (cellAt i)).get idx).2.r =
        Paper5Q7Sound2.rOf ((typesOrigin (profileP S) (cellAt i)).get idx).1 ∧
    ((typesOrigin (profileP S) (cellAt i)).get idx).2.lo =
        Paper5Q7Sound2.loOf (semCellAt i) ((typesOrigin (profileP S) (cellAt i)).get idx).1 ∧
    ((typesOrigin (profileP S) (cellAt i)).get idx).2.hi =
        Paper5Q7Sound2.hiOf (semCellAt i) ((typesOrigin (profileP S) (cellAt i)).get idx).1 ∧
    ((typesOrigin (profileP S) (cellAt i)).get idx).2.cap =
        Paper5Q7Sound2.capOf S ((typesOrigin (profileP S) (cellAt i)).get idx).1 := by
  have hmem : (typesOrigin (profileP S) (cellAt i)).get idx ∈
      typesOrigin (profileP S) (cellAt i) := by
    rw [List.get_eq_getElem]
    exact List.getElem_mem _
  have hfields := typesOrigin_mem_fields S n hsum hn hi hmem
  exact ⟨hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2⟩

lemma exists_index_of_mem_typesOrigin (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    {i : Nat} (hi : i < 24) {τ : Paper5Q7Sound2.TypeIdx}
    (hcap0 : Paper5Q7Sound2.capOf S τ ≠ 0)
    (hsurv : Paper5Q7Sound2.loOf (semCellAt i) τ ≤ Paper5Q7Sound2.hiOf (semCellAt i) τ) :
    ∃ idx : Fin (typesOrigin (profileP S) (cellAt i)).length,
      (typesOrigin (profileP S) (cellAt i)).get idx =
        (τ, rawTypeInfo (cellAt i)
          (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
            Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ)) := by
  have hrawLo : rawLo (cellAt i)
      (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) =
      Paper5Q7Sound2.loOf (semCellAt i) τ :=
    rawLo_eq_loOf hi rfl rfl rfl
  have hrawHi : rawHi (cellAt i)
      (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) =
      Paper5Q7Sound2.hiOf (semCellAt i) τ :=
    rawHi_eq_hiOf hi rfl rfl
  have hsurv' : rawLo (cellAt i)
      (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) ≤
      rawHi (cellAt i)
      (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) := by
    rw [hrawLo, hrawHi]; exact hsurv
  have hmem := typesOrigin_mem_of_tau S n hsum hn hi hcap0 hsurv'
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨k, hk, hget⟩
  exact ⟨⟨k, hk⟩, by simpa [List.get_eq_getElem] using hget⟩

theorem record_dual_feasible (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hncard : S.Pleft.card = 6 ∨ S.Pleft.card = 7)
    {i : Nat} (hi : i < 24) (r : Rec) (hrcell : r.cell = i)
    (hcheck : checkRecWithRaw (profileP S) (rawStates (profileP S)) r = true)
    (hWrange : ∀ row ∈ r.hW, ∀ p ∈ row, 1 ≤ p.1 ∧ p.1 ≤ 7)
    (hcg : Paper5Q7Sound2.CellGood (semCellAt i) (Paper5Q7Sound2.alphaQ S)) :
    Paper5Q7Sound.DualFeasible S.Pleft.card (semCellAt i)
      Paper5Q7Sound2.rOf (Paper5Q7Sound2.loOf (semCellAt i))
      (Paper5Q7Sound2.hiOf (semCellAt i))
      (fun w => GeneralProfileBands.gBand S w 1) (Paper5Q7Sound2.xOf S)
      (yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)))
      (yRFrom r) (yHFrom r) := by
  classical
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card :=
    profileP_sum_eq_Pleft S hq hp6
  have hn_le7 : S.Pleft.card ≤ 7 := by rcases hncard with h | h <;> omega
  have hnEq : nOf (profileP S) = S.Pleft.card := by
    rw [nOf_profileP, hsum]
  have hfacts := checkRec_facts (profileP S) (rawStates (profileP S)) r hcheck
  rcases hfacts with
    ⟨hcell_lt, hp_len, hLpos, hDpos, htypesLen, hrsumLen, hWlen, hcheckTypes, hmargin⟩
  have hcell_lt_i : r.cell < 24 := hcell_lt
  rw [hrcell] at htypesLen hcheckTypes hmargin
  rw [hnEq] at hcheckTypes hmargin
  have hTy : typesFromRaw (cellAt i) (rawStates (profileP S)) =
      (typesOrigin (profileP S) (cellAt i)).map Prod.snd :=
    (typesOrigin_map_snd (profileP S) (cellAt i)).symm
  rw [hTy] at hcheckTypes
  have hcheckSpec := checkTypes_spec hcheckTypes
  have hTyLen : (typesOrigin (profileP S) (cellAt i)).length =
      r.typeW.length := by
    have h := hcheckSpec.1
    simp at h
    exact h.symm
  have hndTO := typesOrigin_fst_nodup (profileP S) (cellAt i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    exact yTypeFrom_nonpos _ _ _ _
  · intro k
    exact yRFrom_nonpos r k
  · intro w rr
    exact yHFrom_nonpos r w rr
  · intro w rr hrr
    exact yHFrom_zero_ge_eight r w rr hrr
  · intro τ j hj hlo hhi hxne
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
    have hcap0 : Paper5Q7Sound2.capOf S τ ≠ 0 :=
      xOf_ne_zero_cap_ne_zero hq hp6 hxne
    have hsurv : Paper5Q7Sound2.loOf (semCellAt i) τ ≤
        Paper5Q7Sound2.hiOf (semCellAt i) τ := le_trans hlo hhi
    rcases exists_index_of_mem_typesOrigin S S.Pleft.card hsum hn_le7 hi hcap0 hsurv with
      ⟨idx, hidxeq⟩
    let q := (typesOrigin (profileP S) (cellAt i)).get idx
    have hqmem : q ∈ typesOrigin (profileP S) (cellAt i) := by
      dsimp only [q]
      rw [List.get_eq_getElem]
      exact List.getElem_mem _
    have hqfields := typesOrigin_mem_fields S S.Pleft.card hsum hn_le7 hi hqmem
    have hq1 : q.1 = τ := by
      have := congrArg Prod.fst hidxeq
      simpa [q] using this
    have hq2 : q.2 = rawTypeInfo (cellAt i)
        (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
          Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) := by
      have := congrArg Prod.snd hidxeq
      simpa [q, hq1] using this
    have hridx : (typesOrigin (profileP S) (cellAt i)).get idx =
        (typesOrigin (profileP S) (cellAt i))[idx.1] := List.get_eq_getElem
    have hidx_lt_map : idx.1 <
        ((typesOrigin (profileP S) (cellAt i)).map Prod.snd).length := by
      simp only [List.length_map]
      exact idx.2
    have hblock := hcheckSpec.2 idx.1 hidx_lt_map
    have hentry : ((typesOrigin (profileP S) (cellAt i)).map Prod.snd)[idx.1] = q.2 := by
      rw [List.getElem_map]
      dsimp only [q, List.get_eq_getElem]
    rw [hentry] at hblock
    have htr : q.2.r = Paper5Q7Sound2.rOf τ := by rw [hqfields.1, hq1]
    have htlo : q.2.lo = Paper5Q7Sound2.loOf (semCellAt i) τ := by rw [hqfields.2.1, hq1]
    have hthi : q.2.hi = Paper5Q7Sound2.hiOf (semCellAt i) τ := by rw [hqfields.2.2.1, hq1]
    have hblock' := checkTypeBlock_spec hblock j (by rw [htlo]; exact hlo) (by rw [hthi]; exact hhi)
    have htr' : q.2.r = Paper5Q7Sound2.rOf τ := htr
    rw [htr'] at hblock'
    have htres := Finset.mem_Icc.mp (Paper5Q7Sound2.rOf_mem τ)
    have hr2 : 2 ≤ Paper5Q7Sound2.rOf τ := htres.1
    have hr7 : Paper5Q7Sound2.rOf τ ≤ 7 := htres.2
    -- the matrix/dual values
    let tw := r.typeW.getD idx.1 0
    let rwv := r.rsumW.getD (Paper5Q7Sound2.rOf τ - 2) 0
    have hposdec := hPosSum_decomp (Paper5Q7Sound2.rOf τ) j (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
    have hnegdec := hNegSum_decomp (profileP S) (Paper5Q7Sound2.rOf τ) j (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
    have hgetD_range : ∀ (k : Nat) (p : Nat × Nat),
        p ∈ r.hW.getD k [] → 1 ≤ p.1 ∧ p.1 ≤ 7 := by
      intro k p hp
      by_cases hk : k < r.hW.length
      · rw [List.getD_eq_getElem _ _ hk] at hp
        exact hWrange _ (List.getElem_mem _) p hp
      · rw [List.getD_eq_default _ _ (by omega)] at hp
        simp at hp
    have hpos_inner : hPosSum (Paper5Q7Sound2.rOf τ) j
        (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) []) =
        innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) []) (Paper5Q7Sound2.rOf τ) j := by
      rw [hposdec]
      have hzero : ((r.hW.getD (Paper5Q7Sound2.rOf τ - 2) []).map
          (fun p => if ¬(1 ≤ p.1 ∧ p.1 ≤ 7) ∧ j ≤ Paper5Q7Sound2.rOf τ + p.1 - 1
            then Paper5Q7Sound2.rOf τ * p.2 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hqr := hgetD_range _ q hq
        simp [hqr.1, hqr.2]
      rw [hzero, Nat.add_zero]
    have hneg_inner : hNegSum (profileP S) (Paper5Q7Sound2.rOf τ) j
        (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) []) =
        innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
          (Paper5Q7Sound2.rOf τ) j := by
      rw [hnegdec]
      have hzero : ((r.hW.getD (Paper5Q7Sound2.rOf τ - 1) []).map
          (fun q => if ¬(1 ≤ q.1 ∧ q.1 ≤ 7) ∧ j ≤ Paper5Q7Sound2.rOf τ + q.1 - 1
            then (H1 (profileP S) q.1 + Paper5Q7Sound2.rOf τ) * q.2 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hqr := hgetD_range _ q hq
        simp [hqr.1, hqr.2]
      rw [hzero, Nat.add_zero]
    -- establish the rational checker inequality
    have hldpos : (0 : ℚ) < ((cellAt i).ld : ℚ) := by
      exact_mod_cast (by
        have h := hcg.ld_pos
        rw [(semCellAt_compat hi).2.2.1] at h
        exact h)
    have hLposQ : (0 : ℚ) < (r.L : ℚ) := by exact_mod_cast hLpos
    have hblockQ : ((cellAt i).ld : ℚ) *
        ((hNegSum (profileP S) (Paper5Q7Sound2.rOf τ) j
            (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) []) : ℚ) + 7 * (r.L : ℚ)) ≤
        ((cellAt i).ld : ℚ) *
          ((hPosSum (Paper5Q7Sound2.rOf τ) j
              (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) []) : ℚ) +
            ((tw + rwv : Nat) : ℚ) +
            (r.L : ℚ) * (S.Pleft.card : ℚ) * (7 - (j : ℚ))) +
          (r.L : ℚ) * ((cellAt i).ln : ℚ) := by
      exact_mod_cast hblock'
    rw [hpos_inner, hneg_inner] at hblockQ
    have hinnerQ :
        ((cellAt i).ld : ℚ) *
          (((innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ) -
            (innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ)) -
            ((tw + rwv : Nat) : ℚ)) ≤
        ((cellAt i).ld : ℚ) * ((r.L : ℚ) * (S.Pleft.card : ℚ) * (7 - (j : ℚ))) -
          7 * ((cellAt i).ld : ℚ) * (r.L : ℚ) +
          (r.L : ℚ) * ((cellAt i).ln : ℚ) := by
      ring_nf at hblockQ ⊢
      linarith [hblockQ]
    have hyTy : yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)) τ =
        -((tw : ℚ) / (r.L : ℚ)) := by
      have h1 := yTypeFrom_at r.typeW r.L (typesOrigin (profileP S) (cellAt i)) hndTO idx
      have hqidx : ((typesOrigin (profileP S) (cellAt i)).get idx).1 = τ := by
        rw [hidxeq]
      rw [hqidx] at h1
      simpa [tw] using h1
    have hyR : yRFrom r (Paper5Q7Sound2.rOf τ) = -((rwv : ℚ) / (r.L : ℚ)) := by
      unfold yRFrom
      rw [if_pos ⟨hr2, hr7⟩]
    have hcoeff := hCoeff_yHFrom S hq hp6 r hLpos hWlen hr2 hr7 hj2 hj7
    have hcoeffQ : (r.L : ℚ) *
        Paper5Q7Sound.hCoeff (fun w => GeneralProfileBands.gBand S w 1)
          (yHFrom r) (Paper5Q7Sound2.rOf τ) j =
        (innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
            (Paper5Q7Sound2.rOf τ) j : ℚ) -
          (innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
            (Paper5Q7Sound2.rOf τ) j : ℚ) := hcoeff
    have hcoeffDiv : Paper5Q7Sound.hCoeff (fun w => GeneralProfileBands.gBand S w 1)
          (yHFrom r) (Paper5Q7Sound2.rOf τ) j =
        ((innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
              (Paper5Q7Sound2.rOf τ) j : ℚ) -
            (innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
              (Paper5Q7Sound2.rOf τ) j : ℚ)) / (r.L : ℚ) := by
      rw [← hcoeffQ]
      field_simp [ne_of_gt hLposQ]
    have hLHS :
        yTypeFrom r.typeW r.L (typesOrigin (profileP S) (cellAt i)) τ +
            yRFrom r (Paper5Q7Sound2.rOf τ) +
            Paper5Q7Sound.hCoeff (fun w => GeneralProfileBands.gBand S w 1)
              (yHFrom r) (Paper5Q7Sound2.rOf τ) j =
        (((innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ) -
              (innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ)) -
            ((tw + rwv : Nat) : ℚ)) / (r.L : ℚ) := by
      rw [hyTy, hyR, hcoeffDiv]
      field_simp [ne_of_gt hLposQ]
      push_cast
      ring
    have hsemBound :
        (((innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ) -
              (innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ)) -
            ((tw + rwv : Nat) : ℚ)) / (r.L : ℚ) ≤
          (S.Pleft.card : ℚ) * (7 - (j : ℚ)) - 7 +
            ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) := by
      rw [div_le_iff₀ hLposQ]
      have hrhs : ((cellAt i).ld : ℚ) *
          (((S.Pleft.card : ℚ) * (7 - (j : ℚ)) - 7 +
            ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ)) * (r.L : ℚ)) =
          ((cellAt i).ld : ℚ) * ((r.L : ℚ) * (S.Pleft.card : ℚ) * (7 - (j : ℚ))) -
            7 * ((cellAt i).ld : ℚ) * (r.L : ℚ) +
            (r.L : ℚ) * ((cellAt i).ln : ℚ) := by
        field_simp [ne_of_gt hldpos]
        try ring
      have hinnerQ' : ((cellAt i).ld : ℚ) *
          (((innerNeg (profileP S) (r.hW.getD (Paper5Q7Sound2.rOf τ - 1) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ) -
            (innerPos (r.hW.getD (Paper5Q7Sound2.rOf τ - 2) [])
                (Paper5Q7Sound2.rOf τ) j : ℚ)) -
            ((tw + rwv : Nat) : ℚ)) ≤
          ((cellAt i).ld : ℚ) *
            (((S.Pleft.card : ℚ) * (7 - (j : ℚ)) - 7 +
              ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ)) * (r.L : ℚ)) := by
        rw [hrhs]
        exact hinnerQ
      exact le_of_mul_le_mul_left hinnerQ' hldpos
    have hlamEq : (semCellAt i).lam = ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) := by
      unfold Paper5Q7Sound.Cell.lam
      rw [(semCellAt_compat hi).2.1, (semCellAt_compat hi).2.2.1]
    rw [hLHS, hlamEq]
    exact hsemBound

end Q7Bridge
