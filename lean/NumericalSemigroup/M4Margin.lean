import NumericalSemigroup.M4PairSum

/-!
# Semantic leaf margin from the checker's `marginOK`
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

lemma sum_mul_fixedRhsC (p : List Nat) (c : Cell) (f : Fixed p c)
    (y : RowC p c → ℚ) :
    (∑ i : RowC p c, y i * fixedRhsC p c f i) =
      (∑ i : RowC p c, y i * rhsC p c i) -
        ∑ k : Fin (numPairs p c), fixedVal f k *
          (∑ i : RowC p c, y i * coefC p c i (Sum.inr k)) := by
  unfold fixedRhsC
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  have hstep : ∀ i : RowC p c,
      y i * (∑ k : Fin (numPairs p c),
        if (f k).isSome then coefC p c i (Sum.inr k) * fixedVal f k else 0) =
      ∑ k : Fin (numPairs p c),
        if (f k).isSome then (coefC p c i (Sum.inr k) * fixedVal f k) * y i else 0 := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (f k).isSome
  · rcases Option.isSome_iff_exists.mp hk with ⟨b, hb⟩
    cases b with
    | false =>
        have h0 : fixedVal f k = 0 := by simp [fixedVal, hb]
        simp [hk, h0]
    | true =>
        have h1 : fixedVal f k = 1 := by simp [fixedVal, hb]
        simp only [hk, if_true, h1, mul_one, one_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
  · have hnone : f k = none := Option.not_isSome_iff_eq_none.mp hk
    have hv0 : fixedVal f k = 0 := by simp [fixedVal, hnone]
    simp [hk, hv0]

lemma sum_fin_cast {n m : Nat} (h : n = m) (F : Fin m → ℚ) :
    (∑ i : Fin n, F ⟨i.val, by have := i.isLt; omega⟩) = ∑ i : Fin m, F i := by
  subst h
  apply Finset.sum_congr rfl
  intro i _
  congr 1

set_option maxHeartbeats 2000000 in
lemma betaZObj_cast_eq (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5)
    (ic : Nat) (hic24 : ic < 24)
    (fixed : List (Nat × Nat)) (hvals : FixedSpec fixed)
    (lf : GeneralProfilesQ7Small.Leaf)
    (hlenBeta : lf.betaW.length =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).length)
    (hlenZ : lf.zW.length =
      (GeneralProfilesQ7Small.pairsOf
        (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
          (rawStates p1 p2 p3 p4 p5))).length) :
    (GeneralProfilesQ7Small.betaZObj (nOf5 p1 p2 p3 p4 p5) fixed 0
        (GeneralProfilesQ7Small.pairsOf
          (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
            (rawStates p1 p2 p3 p4 p5)))
        lf.betaW lf.zW : ℚ) =
      (∑ k : Fin (numPairs [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
        fixedVal (fixedOf (p:=[p1,p2,p3,p4,p5])
            (c:=toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) k *
          ((lf.betaW.getD k.val 0 : ℚ) *
            (Br [p1,p2,p3,p4,p5]
              (pairAt [p1,p2,p3,p4,p5]
                (toModelCell (GeneralProfilesQ7Small.cellAt ic)) k).1 : ℚ))) +
      ((∑ k : Fin (numPairs [p1,p2,p3,p4,p5]
          (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
          (lf.zW.getD k.val 0 : ℚ)) -
        (∑ k : Fin (numPairs [p1,p2,p3,p4,p5]
            (toModelCell (GeneralProfilesQ7Small.cellAt ic))),
          fixedVal (fixedOf (p:=[p1,p2,p3,p4,p5])
              (c:=toModelCell (GeneralProfilesQ7Small.cellAt ic)) fixed) k *
            (lf.zW.getD k.val 0 : ℚ))) := by
  let P : List Nat := [p1,p2,p3,p4,p5]
  let c : Cell := toModelCell (GeneralProfilesQ7Small.cellAt ic)
  let pairsCheck := GeneralProfilesQ7Small.pairsOf
      (typesFromRaw (GeneralProfilesQ7Small.cellAt ic)
        (rawStates p1 p2 p3 p4 p5))
  let n : Nat := nOf5 p1 p2 p3 p4 p5
  have hlenPairs : pairsCheck.length = numPairs P c := by
    dsimp only [pairsCheck, P, c]
    exact pairsOf_length_eq p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24
  have hnod : pairsCheck.Nodup := by
    dsimp only [pairsCheck]
    exact pairsOf_nodup _
  have hBZ := betaZObj_eq_sum_fin n fixed hvals pairsCheck lf.betaW lf.zW 0 hlenBeta hlenZ
  have hn_eq : n = nOf P := by
    dsimp only [n, P]; rw [nOf_cons5]; rfl
  -- index map
  let idx : Fin pairsCheck.length → Fin (numPairs P c) :=
    fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hidx_val : ∀ i, (idx i).val = i.val := fun i => rfl
  -- termwise rewrite of hBZ sum
  have hterm : ∀ i : Fin pairsCheck.length,
      ((((GeneralProfilesQ7Small.binom (n + (pairsCheck[i.val]'i.isLt).1 - 2)
            (pairsCheck[i.val]'i.isLt).1 : Nat)) : ℚ) *
          (lf.betaW.getD i.val 0 : ℚ) *
          ((GeneralProfilesQ7Small.fixedVal fixed (0 + i.val) : Nat) : ℚ) +
        (lf.zW.getD i.val 0 : ℚ) *
          (1 - ((GeneralProfilesQ7Small.fixedVal fixed (0 + i.val) : Nat) : ℚ))) =
      fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) *
          ((lf.betaW.getD (idx i).val 0 : ℚ) *
            (Br P (pairAt P c (idx i)).1 : ℚ)) +
        (lf.zW.getD (idx i).val 0 : ℚ) *
          (1 - fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i)) := by
    intro i
    have hpair := pairAt_eq_pairs_get p1 p2 p3 p4 p5 h1 h2 h3 h4 h5 ic hic24 (idx i)
    have hget : pairsCheck.get ⟨(idx i).val, by
        have := (idx i).isLt; omega⟩ = pairsCheck[i.val]'i.isLt := by
      rw [List.get_eq_getElem]
    have hpairs_eq : pairAt P c (idx i) = pairsCheck[i.val]'i.isLt := by
      rw [hpair]
      exact hget
    have hv : fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) =
        ((GeneralProfilesQ7Small.fixedVal fixed (idx i).val : Nat) : ℚ) := by
      rw [fixedVal_fixedOf hvals (idx i)]
    have h0 : (0 + i.val) = (idx i).val := by simp [idx]
    have hv' : ((GeneralProfilesQ7Small.fixedVal fixed (0 + i.val) : Nat) : ℚ) =
        fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) := by
      rw [hv, h0]
    rw [hv', hpairs_eq]
    rw [show (pairsCheck[i.val]'i.isLt).1 = (pairAt P c (idx i)).1 by rw [hpairs_eq]]
    have hbr : ((GeneralProfilesQ7Small.binom (n + (pairAt P c (idx i)).1 - 2)
          (pairAt P c (idx i)).1 : Nat) : ℚ) =
        (Br P (pairAt P c (idx i)).1 : ℚ) := by
      have hmem : pairsCheck[i.val]'i.isLt ∈ pairsCheck := List.getElem_mem _
      rcases mem_pairsOf hmem with ⟨i0, hi0, k0, hk0, heq⟩
      have hb := binom_Br_align p1 p2 p3 p4 p5 hn3 hn5 (i0 + 2)
        (by omega) (by omega)
      have hn' : nOf5 p1 p2 p3 p4 p5 = nOf P := by rw [nOf_cons5]; rfl
      rw [hn'] at hb
      have hpair_eq : pairAt P c (idx i) = pairsCheck[i.val]'i.isLt := hpairs_eq
      -- rewrite the target pair to the list entry
      rw [hpair_eq, heq]
      simpa [Br, hn_eq] using hb
    rw [hbr]
    have hval_idx : (idx i).val = i.val := rfl
    rw [hval_idx]
    ring
  rw [hBZ]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  -- rewrite to sums over Fin (numPairs P c)
  have h1 := sum_fin_cast hlenPairs
    (fun k : Fin (numPairs P c) =>
      fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
        ((lf.betaW.getD k.val 0 : ℚ) * (Br P (pairAt P c k).1 : ℚ)))
  have h2 := sum_fin_cast hlenPairs
    (fun k : Fin (numPairs P c) =>
      fixedVal (fixedOf (p:=P) (c:=c) fixed) k * (lf.zW.getD k.val 0 : ℚ))
  have h3 := sum_fin_cast hlenPairs
    (fun k : Fin (numPairs P c) => (lf.zW.getD k.val 0 : ℚ))
  -- rearrange the sum of (A + z*(1-v)) = sum A + sum z - sum(v*z)
  have hsplit : (∑ i : Fin pairsCheck.length,
      (fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) *
          ((lf.betaW.getD (idx i).val 0 : ℚ) *
            (Br P (pairAt P c (idx i)).1 : ℚ)) +
        (lf.zW.getD (idx i).val 0 : ℚ) *
          (1 - fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i)))) =
      (∑ i : Fin pairsCheck.length,
        fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) *
          ((lf.betaW.getD (idx i).val 0 : ℚ) *
            (Br P (pairAt P c (idx i)).1 : ℚ))) +
      (∑ i : Fin pairsCheck.length, (lf.zW.getD (idx i).val 0 : ℚ)) -
      (∑ i : Fin pairsCheck.length,
        fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) *
          (lf.zW.getD (idx i).val 0 : ℚ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit]
  have e1 : (∑ i : Fin pairsCheck.length,
        fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) *
          ((lf.betaW.getD (idx i).val 0 : ℚ) *
            (Br P (pairAt P c (idx i)).1 : ℚ))) =
      ∑ k : Fin (numPairs P c),
        fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
          ((lf.betaW.getD k.val 0 : ℚ) * (Br P (pairAt P c k).1 : ℚ)) := by
    simpa only [idx] using sum_fin_cast hlenPairs
      (fun k : Fin (numPairs P c) =>
        fixedVal (fixedOf (p:=P) (c:=c) fixed) k *
          ((lf.betaW.getD k.val 0 : ℚ) * (Br P (pairAt P c k).1 : ℚ)))
  have e2 : (∑ i : Fin pairsCheck.length, (lf.zW.getD (idx i).val 0 : ℚ)) =
      ∑ k : Fin (numPairs P c), (lf.zW.getD k.val 0 : ℚ) := by
    simpa only [idx] using sum_fin_cast hlenPairs
      (fun k : Fin (numPairs P c) => (lf.zW.getD k.val 0 : ℚ))
  have e3 : (∑ i : Fin pairsCheck.length,
        fixedVal (fixedOf (p:=P) (c:=c) fixed) (idx i) *
          (lf.zW.getD (idx i).val 0 : ℚ)) =
      ∑ k : Fin (numPairs P c),
        fixedVal (fixedOf (p:=P) (c:=c) fixed) k * (lf.zW.getD k.val 0 : ℚ) := by
    simpa only [idx] using sum_fin_cast hlenPairs
      (fun k : Fin (numPairs P c) =>
        fixedVal (fixedOf (p:=P) (c:=c) fixed) k * (lf.zW.getD k.val 0 : ℚ))
  rw [e1, e2, e3]
  ring

end

end Q7Small
end GeneralProfilesD7
