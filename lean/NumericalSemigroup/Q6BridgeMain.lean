import NumericalSemigroup.Q6BridgeAux
import NumericalSemigroup.Q6CheckBridge

/-!
# Checker-to-semantics bridge for the `q = 6` LP dual certificate

`Q6LP.Certifies p c` is the semantic dual-certificate predicate of
`Q6LPModel`.  This file proves that any well-formed record accepted by
`GeneralProfilesQ6.checkRecWithRaw p (rawStates p) r` gives
`Q6LP.Certifies p (cellAt r.cell)`.
-/

open GeneralProfilesQ6 Q6LP
open scoped BigOperators

namespace Q6Bridge

noncomputable section

/-! ## The semantic dual vector associated with a record -/

/-- Integer-scaled dual vector (nonpositive coordinates) extracted from a
checker record.  Type rows use `typeW`, sumset rows use `rsumW`, band rows
use the grouped `hW` table with group index `r - 2` and `w - 1`. -/
def ynOf (p : List Nat) (c : Cell) (r : Rec) (row : Row p c) : ℤ :=
  match row with
  | Sum.inl (Sum.inl t) => - (r.typeW.getD t.val 0 : ℤ)
  | Sum.inl (Sum.inr r0) => - (r.rsumW.getD r0.val 0 : ℤ)
  | Sum.inr (w0, r0) => - (hWeight r.hW r0.val (w0.val + 1) : ℤ)

lemma ynOf_nonpos (p : List Nat) (c : Cell) (r : Rec) (row : Row p c) :
    ynOf p c r row ≤ 0 := by
  rcases row with (t | r0) | ⟨w0, r0⟩
  · simp [ynOf]
  · simp [ynOf]
  · simp [ynOf]

/-! ## Type-list alignment between the checker and `richTypes` -/

lemma typesOf_length (p : List Nat) (c : Cell) :
    (typesOf p c).length = Tnum p c := by
  rw [typesOf_eq_richTypes]
  simp [Tnum]

lemma getD_map {α β : Type*} (f : α → β) (l : List α) (i : Nat) (d : β) :
    (l.map f).getD i d =
      match l[i]? with
      | some a => f a
      | none => d := by
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons a t ih =>
      cases i with
      | zero => simp [List.getD]
      | succ i' =>
          simp only [List.map_cons, List.getD_cons_succ, List.getElem?_cons_succ]
          exact ih i'

/-- Default `TypeInfo` used only as a `getD` fallback. -/
def defaultTypeInfo : TypeInfo := ⟨0, 0, 0, 0⟩

lemma typesOf_getD (p : List Nat) (c : Cell) (t : Fin (Tnum p c)) :
    (typesOf p c).getD t.val defaultTypeInfo = RInfo p c t := by
  rw [typesOf_eq_richTypes, getD_map]
  have hsome : (richTypes p c)[t.val]? = some ((richTypes p c).get t) := by
    rw [List.getElem?_eq_getElem t.isLt, List.get_eq_getElem]
  rw [hsome]
  rfl

lemma list_get_eq_getD {α : Type*} {l : List α} {i : Nat} (hi : i < l.length) (d : α) :
    l.get ⟨i, hi⟩ = l.getD i d := by
  rw [List.get_eq_getElem, List.getD_eq_getElem l d hi]

lemma typesOf_get (p : List Nat) (c : Cell) (t : Fin (Tnum p c)) :
    (typesOf p c).get ⟨t.val, by rw [typesOf_length]; exact t.isLt⟩ = RInfo p c t := by
  rw [list_get_eq_getD _ defaultTypeInfo]
  exact typesOf_getD p c t

lemma list_getD_eq_get {α : Type*} {l : List α} {i : Nat} (hi : i < l.length) (d : α) :
    l.getD i d = l.get ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem l d hi, List.get_eq_getElem]

/-! ## Fold over the type capacities -/

lemma foldTypes_eq_sum (types : List TypeInfo) (ws : List Nat)
    (hlen : ws.length = types.length) :
    dualAbsScaled.foldTypes types ws =
      ∑ i : Fin types.length, ws.getD i.val 0 * (types.get i).cap := by
  induction types generalizing ws with
  | nil =>
      cases ws with
      | nil => simp [dualAbsScaled.foldTypes]
      | cons w ws => simp at hlen
  | cons t ts ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          have hlen' : ws.length = ts.length := by simpa using hlen
          simp only [dualAbsScaled.foldTypes]
          rw [ih ws hlen']
          change w * t.cap + (∑ i : Fin ts.length, ws.getD i.val 0 * (ts.get i).cap) =
            ∑ i : Fin (ts.length + 1),
              (w :: ws).getD i.val 0 * ((t :: ts).get i).cap
          rw [Fin.sum_univ_succ]
          have hget0 : (t :: ts).get (0 : Fin (ts.length + 1)) = t := by simp
          have hget' : ∀ i : Fin ts.length,
              (t :: ts).get i.succ = ts.get i := by
            intro i
            simp
          simp only [Fin.val_zero, List.getD_cons_zero, hget0, hget',
            List.getD_cons_succ, Fin.val_succ]

/-! ## Row-sum decompositions of the dual matrix product -/

lemma sum_type_rows (p : List Nat) (c : Cell) (r : Rec) {t : Fin (Tnum p c)}
    {j : Fin 7} (hv : valid p c (t, j)) :
    (∑ t0 : Fin (Tnum p c),
        (ynOf p c r (Sum.inl (Sum.inl t0)) : ℚ) *
          Amat p c (Sum.inl (Sum.inl t0)) (t, j)) =
      - (r.typeW.getD t.val 0 : ℚ) := by
  rw [Finset.sum_eq_single t]
  · simp only [ynOf, Amat, valid] at hv ⊢
    rw [if_pos hv]
    simp
  · intro t0 _ hne
    have hne' : t ≠ t0 := Ne.symm hne
    simp only [ynOf, Amat, valid] at hv ⊢
    rw [if_pos hv]
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ t) hnot

lemma sum_sumset_rows (p : List Nat) (c : Cell) (r : Rec)
    {t : Fin (Tnum p c)} {j : Fin 7}
    (hv : valid p c (t, j)) :
    (∑ r0 : Fin 5,
        (ynOf p c r (Sum.inl (Sum.inr r0)) : ℚ) *
          Amat p c (Sum.inl (Sum.inr r0)) (t, j)) =
      - (r.rsumW.getD ((RInfo p c t).r - 2) 0 : ℚ) := by
  have hrr := RInfo_r_range t
  have hidx : (RInfo p c t).r - 2 < 5 := by omega
  rw [Finset.sum_eq_single (⟨(RInfo p c t).r - 2, hidx⟩ : Fin 5)]
  · have hval : (⟨(RInfo p c t).r - 2, hidx⟩ : Fin 5).val + 2 = (RInfo p c t).r := by
      simp only
      omega
    simp only [ynOf, Amat, valid] at hv ⊢
    rw [if_pos hv]
    simp [hval]
  · intro r0 _ hne
    have hne' : (RInfo p c t).r ≠ r0.val + 2 := by
      intro heq
      apply hne
      ext
      simp only
      omega
    simp only [ynOf, Amat, valid] at hv ⊢
    rw [if_pos hv]
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-! ## Casts of the band-weight fold definitions -/

lemma cast_foldl {α : Type*} (l : List α) (f : α → Nat) (c : Nat) :
    ((l.foldl (fun acc x => acc + f x) c : Nat) : ℚ) =
      (c : ℚ) + l.foldl (fun acc x => acc + (f x : ℚ)) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (c + f x),
          foldl_add (l := xs) (f := fun y => (f y : ℚ)) (c := (f x : ℚ))]
      push_cast
      ring

lemma foldl_ite_add_nat (l : List (Nat × Nat)) (cond : Nat × Nat → Prop)
    [DecidablePred cond] (g : Nat × Nat → Nat) :
    l.foldl (fun acc x => if cond x then acc + g x else acc) 0 =
      l.foldl (fun acc x => acc + (if cond x then g x else 0)) 0 := by
  have hfun : (fun (acc : Nat) (x : Nat × Nat) =>
        if cond x then acc + g x else acc) =
      (fun (acc : Nat) (x : Nat × Nat) => acc + (if cond x then g x else 0)) := by
    funext acc x
    by_cases h : cond x <;> simp [h]
  rw [hfun]

lemma hPosNeg_pos_cast (p : List Nat) (hW : List (List (Nat × Nat))) (r j : Nat) :
    ((hPosNeg p hW r j).1 : ℚ) =
      (hW.getD (r - 2) []).foldl (fun acc x =>
        acc + (x.2 : ℚ) *
          (if j ≤ min 6 (r + x.1 - 1) then (r : ℚ) else 0)) 0 := by
  unfold hPosNeg
  dsimp only
  set l := hW.getD (r - 2) [] with hl
  have hnat :
      l.foldl (fun acc x => if j ≤ min 6 (r + x.1 - 1) then acc + r * x.2 else acc) 0 =
      l.foldl (fun acc x => acc +
        (if j ≤ min 6 (r + x.1 - 1) then r * x.2 else 0)) 0 :=
    foldl_ite_add_nat l (fun x => j ≤ min 6 (r + x.1 - 1))
      (fun x => r * x.2)
  rw [hnat]
  rw [cast_foldl (l := l)
    (f := fun x => if j ≤ min 6 (r + x.1 - 1) then r * x.2 else 0) (c := 0)]
  simp only [Nat.cast_zero, zero_add]
  congr 1
  have hfun : (fun (acc : ℚ) (x : Nat × Nat) =>
        acc + ((if j ≤ min 6 (r + x.1 - 1) then r * x.2 else 0 : Nat) : ℚ)) =
      (fun (acc : ℚ) (x : Nat × Nat) =>
        acc + (x.2 : ℚ) *
          (if j ≤ min 6 (r + x.1 - 1) then (r : ℚ) else 0)) := by
    funext acc x
    by_cases h : j ≤ min 6 (r + x.1 - 1)
    · simp [h, Nat.cast_mul, mul_comm]
    · simp [h]
  rw [hfun]

lemma hPosNeg_neg_cast (p : List Nat) (hW : List (List (Nat × Nat))) (r j : Nat) :
    ((hPosNeg p hW r j).2 : ℚ) =
      (hW.getD (r - 1) []).foldl (fun acc x =>
        acc + (x.2 : ℚ) *
          (if j ≤ min 6 (r + x.1 - 1) then
            ((H1 p x.1 : Nat) : ℚ) + (r : ℚ) else 0)) 0 := by
  unfold hPosNeg
  dsimp only
  set l := hW.getD (r - 1) [] with hl
  have hnat :
      l.foldl (fun acc x =>
          if j ≤ min 6 (r + x.1 - 1) then acc + (H1 p x.1 + r) * x.2 else acc) 0 =
      l.foldl (fun acc x => acc +
        (if j ≤ min 6 (r + x.1 - 1) then (H1 p x.1 + r) * x.2 else 0)) 0 :=
    foldl_ite_add_nat l (fun x => j ≤ min 6 (r + x.1 - 1))
      (fun x => (H1 p x.1 + r) * x.2)
  rw [hnat]
  rw [cast_foldl (l := l)
    (f := fun x => if j ≤ min 6 (r + x.1 - 1) then (H1 p x.1 + r) * x.2 else 0) (c := 0)]
  simp only [Nat.cast_zero, zero_add]
  congr 1
  have hfun : (fun (acc : ℚ) (x : Nat × Nat) =>
        acc + ((if j ≤ min 6 (r + x.1 - 1) then (H1 p x.1 + r) * x.2 else 0 : Nat) : ℚ)) =
      (fun (acc : ℚ) (x : Nat × Nat) =>
        acc + (x.2 : ℚ) *
          (if j ≤ min 6 (r + x.1 - 1) then
            ((H1 p x.1 : Nat) : ℚ) + (r : ℚ) else 0)) := by
    funext acc x
    by_cases h : j ≤ min 6 (r + x.1 - 1)
    · simp [h, Nat.cast_mul, Nat.cast_add, mul_comm, mul_left_comm, mul_assoc]
    · simp [h]
  rw [hfun]


lemma sum_fin5_eq (F : Fin 5 → ℚ) :
    (∑ i : Fin 5, F i) = F 0 + F 1 + F 2 + F 3 + F 4 := by
  simp [Fin.sum_univ_succ]
  ring

lemma hW_getD_good {hW : List (List (Nat × Nat))} {hlen : hW.length = 5}
    (hgood : ∀ g ∈ hW, ∀ x ∈ g, 1 ≤ x.1 ∧ x.1 ≤ 6) (rr : Nat) :
    ∀ x ∈ hW.getD rr [], 1 ≤ x.1 ∧ x.1 ≤ 6 := by
  by_cases hlt : rr < hW.length
  · rw [List.getD_eq_getElem hW [] hlt]
    exact hgood _ (List.getElem_mem hlt)
  · have hge : hW.length ≤ rr := by omega
    rw [List.getD_eq_default hW [] hge]
    intro x hx
    simp at hx

lemma hW_getD_five_eq_nil {hW : List (List (Nat × Nat))} (hlen : hW.length = 5) :
    hW.getD 5 [] = [] := by
  rw [List.getD_eq_default hW [] (by omega)]

lemma inner_band_fin5 (p : List Nat) (hW : List (List (Nat × Nat))) (rr : Nat)
    (hrr2 : 2 ≤ rr) (hrr6 : rr ≤ 6) (w jv : Nat) :
    (∑ r0 : Fin 5,
      (-(hWeight hW r0.val w : ℤ) : ℚ) *
        (if rr = r0.val + 2 then
           (if jv ≤ min 6 (r0.val + 2 + w - 1) then ((r0.val + 2 : Nat) : ℚ) else 0)
         else if 3 ≤ r0.val + 2 ∧ rr = r0.val + 2 - 1 then
           (if jv ≤ min 6 ((r0.val + 2 - 1) + w - 1) then
              -(((H1 p w : Nat) : ℚ) + ((r0.val + 2 : Nat) : ℚ) - 1) else 0)
         else 0))
    = (-(hWeight hW (rr - 2) w : ℚ) *
         (if jv ≤ min 6 (rr + w - 1) then (rr : ℚ) else 0) +
       if rr ≤ 5 then
         (hWeight hW (rr - 1) w : ℚ) *
           (if jv ≤ min 6 (rr + w - 1) then
             ((H1 p w : Nat) : ℚ) + (rr : ℚ) else 0)
       else 0) := by
  interval_cases rr
  · rw [sum_fin5_eq]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceEqDiff, if_true, if_false]
    by_cases hc : jv ≤ 6 ∧ jv ≤ 1 + w
    · simp [Nat.le_min, hc, mul_neg, neg_mul]; ring
    · simp [Nat.le_min, hc]
  · rw [sum_fin5_eq]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceEqDiff, if_true, if_false]
    by_cases hc : jv ≤ 6 ∧ jv ≤ 2 + w
    · simp [Nat.le_min, hc, mul_neg, neg_mul]; ring
    · simp [Nat.le_min, hc]
  · rw [sum_fin5_eq]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceEqDiff, if_true, if_false]
    by_cases hc : jv ≤ 6 ∧ jv ≤ 3 + w
    · simp [Nat.le_min, hc, mul_neg, neg_mul]; ring
    · simp [Nat.le_min, hc]
  · rw [sum_fin5_eq]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceEqDiff, if_true, if_false]
    by_cases hc : jv ≤ 6 ∧ jv ≤ 4 + w
    · simp [Nat.le_min, hc, mul_neg, neg_mul]; ring
    · simp [Nat.le_min, hc]
  · rw [sum_fin5_eq]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceEqDiff, if_true, if_false]
    by_cases hc : jv ≤ 6 ∧ jv ≤ 5 + w
    · simp [Nat.le_min, hc, mul_neg, neg_mul]; try ring
    · simp [Nat.le_min, hc]


lemma sum_band_rows (p : List Nat) (c : Cell) (r : Rec)
    (hWgood : hWGood r.hW) {t : Fin (Tnum p c)} {j : Fin 7}
    (hv : valid p c (t, j)) :
    (∑ w0 : Fin 6, ∑ r0 : Fin 5,
        (ynOf p c r (Sum.inr (w0, r0)) : ℚ) *
          Amat p c (Sum.inr (w0, r0)) (t, j)) =
      ((hPosNeg p r.hW (RInfo p c t).r j.val).2 : ℚ) -
        ((hPosNeg p r.hW (RInfo p c t).r j.val).1 : ℚ) := by
  obtain ⟨hWlen, hWrange⟩ := hWGood_spec hWgood
  have hrr := RInfo_r_range (p := p) (c := c) t
  have hv' : (RInfo p c t).lo ≤ j.val ∧ j.val ≤ (RInfo p c t).hi := hv
  -- Simplify `ynOf` and `Amat` and split on the value of `info.r`.
  simp only [ynOf, Amat, if_pos hv']
  set rr := (RInfo p c t).r with hrrdef
  have hrr2 : 2 ≤ rr := by simpa [hrrdef] using hrr.1
  have hrr6 : rr ≤ 6 := by simpa [hrrdef] using hrr.2
  rw [Finset.sum_congr rfl (fun w0 _ =>
    inner_band_fin5 p r.hW rr hrr2 hrr6 (w0.val + 1) j.val)]
  rw [Finset.sum_add_distrib]
  -- positive part
  have hposgood : ∀ x ∈ r.hW.getD (rr - 2) [],
      1 ≤ x.1 ∧ x.1 ≤ 6 := hW_getD_good (hlen := hWlen) hWrange (rr - 2)
  have hpos := sum_fin6_fold (r.hW.getD (rr - 2) []) hposgood
    (fun w => if j.val ≤ min 6 (rr + w - 1) then (rr : ℚ) else 0)
  -- rewrite the negative of the positive sum
  have hpos' : (∑ w0 : Fin 6,
      (-(hWeight r.hW (rr - 2) (w0.val + 1)) : ℚ) *
        (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then (rr : ℚ) else 0)) =
      - ((hPosNeg p r.hW rr j.val).1 : ℚ) := by
    have hneg : (∑ w0 : Fin 6,
        (-(hWeight r.hW (rr - 2) (w0.val + 1)) : ℚ) *
          (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then (rr : ℚ) else 0)) =
        - (∑ w0 : Fin 6,
          (hWeight r.hW (rr - 2) (w0.val + 1) : ℚ) *
            (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then (rr : ℚ) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w0 _
      split_ifs <;> ring
    rw [hneg]
    congr 1
    -- identify hWeight with the foldl in sum_fin6_fold
    have hw : (∑ w0 : Fin 6,
          (hWeight r.hW (rr - 2) (w0.val + 1) : ℚ) *
            (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then (rr : ℚ) else 0)) =
        (∑ w0 : Fin 6,
          (((r.hW.getD (rr - 2) []).foldl
            (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
            (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then (rr : ℚ) else 0)) := by
      rfl
    rw [hw, hpos]
    rw [← hPosNeg_pos_cast p r.hW rr j.val]
  by_cases hle5 : rr ≤ 5
  · -- negative part present
    have hneggood : ∀ x ∈ r.hW.getD (rr - 1) [],
        1 ≤ x.1 ∧ x.1 ≤ 6 := hW_getD_good (hlen := hWlen) hWrange (rr - 1)
    have hneg := sum_fin6_fold (r.hW.getD (rr - 1) []) hneggood
      (fun w => if j.val ≤ min 6 (rr + w - 1) then
        ((H1 p w : Nat) : ℚ) + (rr : ℚ) else 0)
    have hneg' : (∑ w0 : Fin 6,
        (if rr ≤ 5 then
          (hWeight r.hW (rr - 1) (w0.val + 1) : ℚ) *
            (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then
              ((H1 p (w0.val + 1) : Nat) : ℚ) + (rr : ℚ) else 0)
        else 0)) = ((hPosNeg p r.hW rr j.val).2 : ℚ) := by
      simp only [hle5, if_true]
      have hw : (∑ w0 : Fin 6,
            (hWeight r.hW (rr - 1) (w0.val + 1) : ℚ) *
              (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then
                ((H1 p (w0.val + 1) : Nat) : ℚ) + (rr : ℚ) else 0)) =
          (∑ w0 : Fin 6,
            (((r.hW.getD (rr - 1) []).foldl
              (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
              (if j.val ≤ min 6 (rr + (w0.val + 1) - 1) then
                ((H1 p (w0.val + 1) : Nat) : ℚ) + (rr : ℚ) else 0)) := by
        rfl
      rw [hw, hneg]
      rw [← hPosNeg_neg_cast p r.hW rr j.val]
    rw [hpos', hneg']
    ring
  · -- rr = 6: the negative group is empty
    have hrr6eq : rr = 6 := by omega
    rw [hrr6eq] at hpos' ⊢
    have hneg' : (∑ w0 : Fin 6,
        (if 6 ≤ 5 then
          (hWeight r.hW (6 - 1) (w0.val + 1) : ℚ) *
            (if j.val ≤ min 6 (6 + (w0.val + 1) - 1) then
              ((H1 p (w0.val + 1) : Nat) : ℚ) + ((6 : Nat) : ℚ) else 0)
        else 0)) = 0 := by
      simp
    rw [hpos', hneg', hPosNeg_neg_cast]
    have hnone : r.hW[5]? = none := List.getElem?_eq_none (by omega)
    simp [hnone]


lemma sum_yn_Amat_valid (p : List Nat) (c : Cell) (r : Rec)
    (hWgood : hWGood r.hW) {t : Fin (Tnum p c)} {j : Fin 7}
    (hv : valid p c (t, j)) :
    (∑ i : Row p c, (ynOf p c r i : ℚ) * Amat p c i (t, j)) =
      ((hPosNeg p r.hW (RInfo p c t).r j.val).2 : ℚ) -
        ((hPosNeg p r.hW (RInfo p c t).r j.val).1 : ℚ) -
        ((r.typeW.getD t.val 0 : ℚ) +
          (r.rsumW.getD ((RInfo p c t).r - 2) 0 : ℚ)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have htype := sum_type_rows p c r (t := t) (j := j) hv
  have hsum := sum_sumset_rows p c r (t := t) (j := j) hv
  rw [htype, hsum, sum_band_rows p c r hWgood hv]
  ring


/-! ## Checker level inequality for each semantic type row -/

lemma checkTypeBlock_get (p : List Nat) (c : Cell) (r : Rec)
    (htypes : checkTypes p (nOf p) c r.L r.rsumW r.hW (typesOf p c) r.typeW = true)
    (htypeWlen : r.typeW.length = Tnum p c)
    (t : Fin (Tnum p c)) :
    checkTypeBlock p (nOf p) c r.L r.rsumW r.hW (RInfo p c t)
      (r.typeW.getD t.val 0) = true := by
  have hlenTypes : r.typeW.length = (typesOf p c).length := by
    rw [htypeWlen, typesOf_length]
  have hi : t.val < (typesOf p c).length := by
    rw [typesOf_length]; exact t.isLt
  have hget := checkTypes_get (p := p) (n := nOf p) (c := c) (L := r.L)
    (rsumW := r.rsumW) (hW := r.hW) (typesOf p c) r.typeW hlenTypes htypes t.val hi
  have hgetD : r.typeW.getD t.val 0 =
      r.typeW.get ⟨t.val, by rw [htypeWlen]; exact t.isLt⟩ :=
    list_getD_eq_get (l := r.typeW) (i := t.val)
      (by rw [htypeWlen]; exact t.isLt) 0
  simpa only [typesOf_get, hgetD] using hget

lemma coeffInt_cast (n j : Nat) :
    ((coeffInt n j : ℤ) : ℚ) = (n : ℚ) * ((6 : ℚ) - (j : ℚ)) - 6 := by
  unfold coeffInt
  push_cast
  ring

lemma sem_ineq_of_check {ld L n j pos neg base ln : Nat} (hld : 0 < ld) (hj6 : j ≤ 6)
    (h : ld * (neg + 6 * L) ≤
      ld * (pos + base + L * n * (6 - j)) + L * ln) :
    (neg : ℚ) - (pos : ℚ) - (base : ℚ) ≤
      (L : ℚ) * ((n : ℚ) * ((6 : ℚ) - (j : ℚ)) - 6) +
        (L : ℚ) * ((ln : ℚ) / (ld : ℚ)) := by
  have hcast : ((ld * (neg + 6 * L) : Nat) : ℚ) ≤
      ((ld * (pos + base + L * n * (6 - j)) + L * ln : Nat) : ℚ) := by
    exact_mod_cast h
  have hq : (ld : ℚ) * ((neg : ℚ) + 6 * (L : ℚ)) ≤
      (ld : ℚ) * ((pos : ℚ) + (base : ℚ) + (L : ℚ) * (n : ℚ) * (6 - (j : ℚ))) +
        (L : ℚ) * (ln : ℚ) := by
    have hq' := hcast
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq'
    rw [Nat.cast_sub hj6] at hq'
    simpa using hq'
  have hldq : (0 : ℚ) < (ld : ℚ) := by exact_mod_cast hld
  have hln : (ld : ℚ) * ((ln : ℚ) / (ld : ℚ)) = (ln : ℚ) := by
    field_simp
  have hmul : (ld : ℚ) * ((neg : ℚ) - (pos : ℚ) - (base : ℚ)) ≤
      (ld : ℚ) * ((L : ℚ) * ((n : ℚ) * ((6 : ℚ) - (j : ℚ)) - 6) +
        (L : ℚ) * ((ln : ℚ) / (ld : ℚ))) := by
    nlinarith [hq, hln]
  exact le_of_mul_le_mul_left hmul hldq

/-! ## Type-capacity fold over `richTypes` -/

lemma foldRich_eq_sum (l : List RichType) (ws : List Nat)
    (hlen : ws.length = l.length) :
    dualAbsScaled.foldTypes (l.map (fun RT => RT.info)) ws =
      ∑ i : Fin l.length, ws.getD i.val 0 * ((l.get i).info.cap) := by
  induction l generalizing ws with
  | nil =>
      cases ws with
      | nil => simp [dualAbsScaled.foldTypes]
      | cons w ws => simp at hlen
  | cons R Rs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          have hlen' : ws.length = Rs.length := by simpa using hlen
          simp only [List.map_cons, dualAbsScaled.foldTypes]
          rw [ih ws hlen']
          change w * R.info.cap +
              (∑ i : Fin Rs.length, ws.getD i.val 0 * (Rs.get i).info.cap) =
            ∑ i : Fin (Rs.length + 1),
              (w :: ws).getD i.val 0 * ((R :: Rs).get i).info.cap
          rw [Fin.sum_univ_succ]
          have hget0 : (R :: Rs).get (0 : Fin (Rs.length + 1)) = R := by simp
          have hget' : ∀ i : Fin Rs.length, (R :: Rs).get i.succ = Rs.get i := by
            intro i; simp
          simp only [Fin.val_zero, List.getD_cons_zero, hget0, hget',
            List.getD_cons_succ, Fin.val_succ]

lemma range5_foldl_eq_sum_fin5 (g : Nat → ℚ) :
    (List.range 5).foldl (fun acc i => acc + g i) 0 =
      ∑ r0 : Fin 5, g r0.val := by
  rw [Fin.sum_univ_eq_sum_range g 5]
  have hrange : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [hrange]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

lemma hPart_cast (p : List Nat) (hW : List (List (Nat × Nat))) :
    (((hW.getD 0 []).foldl (fun acc (x : Nat × Nat) =>
        acc + x.2 * ((H1 p x.1 + 1) * H1 p x.1)) 0 : Nat) : ℚ) =
      (hW.getD 0 []).foldl (fun acc x =>
        acc + (x.2 : ℚ) * (((H1 p x.1 + 1) * H1 p x.1 : Nat) : ℚ)) 0 := by
  rw [cast_foldl]
  simp only [Nat.cast_zero, zero_add]
  congr 1
  have hfun : (fun (acc : ℚ) (x : Nat × Nat) =>
        acc + ((x.2 * ((H1 p x.1 + 1) * H1 p x.1) : Nat) : ℚ)) =
      (fun (acc : ℚ) (x : Nat × Nat) =>
        acc + (x.2 : ℚ) * (((H1 p x.1 + 1) * H1 p x.1 : Nat) : ℚ)) := by
    funext acc x
    simp [Nat.cast_mul]
  rw [hfun]

lemma sum_band_bvec (p : List Nat) (c : Cell) (r : Rec)
    (hWgood : hWGood r.hW) :
    (∑ w0 : Fin 6, ∑ r0 : Fin 5,
        (ynOf p c r (Sum.inr (w0, r0)) : ℚ) *
          bvec p c (Sum.inr (w0, r0))) =
      - (((r.hW.getD 0 []).foldl (fun acc (x : Nat × Nat) =>
          let h1 := H1 p x.1
          acc + x.2 * ((h1 + 1) * h1)) 0 : Nat) : ℚ) := by
  obtain ⟨hWlen, hWrange⟩ := hWGood_spec hWgood
  have hinner : ∀ w0 : Fin 6,
      (∑ r0 : Fin 5,
        (ynOf p c r (Sum.inr (w0, r0)) : ℚ) *
          bvec p c (Sum.inr (w0, r0))) =
      - ((hWeight r.hW 0 (w0.val + 1) : ℚ) *
          (((H1 p (w0.val + 1) + 1) * H1 p (w0.val + 1) : Nat) : ℚ)) := by
    intro w0
    rw [sum_fin5_eq]
    have e2 : (2 : Fin 5).val = 2 := rfl
    have e3 : (3 : Fin 5).val = 3 := rfl
    have e4 : (4 : Fin 5).val = 4 := rfl
    simp only [ynOf, bvec, Fin.val_zero, Fin.val_one, e2, e3, e4,
      Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceSub, if_true, if_false,
      zero_mul, add_zero, mul_zero, Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]
    ring
  simp_rw [hinner]
  have hgood0 : ∀ x ∈ r.hW.getD 0 [], 1 ≤ x.1 ∧ x.1 ≤ 6 :=
    hW_getD_good (hlen := hWlen) hWrange 0
  have hsum := sum_fin6_fold (r.hW.getD 0 []) hgood0
    (fun w => (((H1 p w + 1) * H1 p w : Nat) : ℚ))
  have hrewrite : (∑ w0 : Fin 6,
      - ((hWeight r.hW 0 (w0.val + 1) : ℚ) *
          (((H1 p (w0.val + 1) + 1) * H1 p (w0.val + 1) : Nat) : ℚ))) =
      - (∑ w0 : Fin 6,
          (hWeight r.hW 0 (w0.val + 1) : ℚ) *
            (((H1 p (w0.val + 1) + 1) * H1 p (w0.val + 1) : Nat) : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
  rw [hrewrite]
  congr 1
  have hw : (∑ w0 : Fin 6,
        (hWeight r.hW 0 (w0.val + 1) : ℚ) *
          (((H1 p (w0.val + 1) + 1) * H1 p (w0.val + 1) : Nat) : ℚ)) =
      (∑ w0 : Fin 6,
        (((r.hW.getD 0 []).foldl
          (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
          (((H1 p (w0.val + 1) + 1) * H1 p (w0.val + 1) : Nat) : ℚ)) := by
    rfl
  rw [hw, hsum]
  rw [hPart_cast p r.hW]


/-! ## The dual-objective identity -/

lemma sum_type_bvec (p : List Nat) (c : Cell) (r : Rec)
    (htypeWlen : r.typeW.length = Tnum p c) :
    (∑ t0 : Fin (Tnum p c),
        (ynOf p c r (Sum.inl (Sum.inl t0)) : ℚ) *
          bvec p c (Sum.inl (Sum.inl t0))) =
      - ((dualAbsScaled.foldTypes (typesOf p c) r.typeW : Nat) : ℚ) := by
  have hfold := foldRich_eq_sum (richTypes p c) r.typeW (by simpa [Tnum] using htypeWlen)
  rw [typesOf_eq_richTypes, hfold]
  rw [Nat.cast_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t0 _
  simp only [ynOf, bvec, RInfo, RType, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  ring

lemma sum_sumset_bvec (p : List Nat) (c : Cell) (r : Rec) :
    (∑ r0 : Fin 5,
        (ynOf p c r (Sum.inl (Sum.inr r0)) : ℚ) *
          bvec p c (Sum.inl (Sum.inr r0))) =
      - (((List.range 5).foldl (fun acc i =>
          let rr := i + 2
          acc + r.rsumW.getD i 0 * nchoose (nOf p + rr - 2) rr) 0 : Nat) : ℚ) := by
  have hcastfold : (((List.range 5).foldl (fun acc i =>
      let rr := i + 2
      acc + r.rsumW.getD i 0 * nchoose (nOf p + rr - 2) rr) 0 : Nat) : ℚ) =
      (List.range 5).foldl (fun acc i =>
        acc + (r.rsumW.getD i 0 : ℚ) *
          (Nat.choose (nOf p + (i + 2) - 2) (i + 2) : ℚ)) 0 := by
    rw [cast_foldl]
    simp only [Nat.cast_zero, zero_add]
    congr 1
    have hfun : (fun (acc : ℚ) (i : Nat) =>
        acc + (((let rr := i + 2
          r.rsumW.getD i 0 * nchoose (nOf p + rr - 2) rr) : Nat) : ℚ)) =
      (fun (acc : ℚ) (i : Nat) =>
        acc + (r.rsumW.getD i 0 : ℚ) *
          (Nat.choose (nOf p + (i + 2) - 2) (i + 2) : ℚ)) := by
      funext acc i
      dsimp only
      rw [nchoose_eq_natChoose]
      simp [Nat.cast_mul]
    rw [hfun]
  have hsum : (∑ r0 : Fin 5,
        (ynOf p c r (Sum.inl (Sum.inr r0)) : ℚ) *
          bvec p c (Sum.inl (Sum.inr r0))) =
      - (∑ r0 : Fin 5,
          (r.rsumW.getD r0.val 0 : ℚ) *
            (Nat.choose (nOf p + (r0.val + 2) - 2) (r0.val + 2) : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r0 _
    simp only [ynOf, bvec, Int.cast_neg, Int.cast_natCast]
    ring
  rw [hsum, hcastfold]
  rw [range5_foldl_eq_sum_fin5 (fun i =>
    (r.rsumW.getD i 0 : ℚ) *
      (Nat.choose (nOf p + (i + 2) - 2) (i + 2) : ℚ))]

lemma sum_yn_bvec (p : List Nat) (c : Cell) (r : Rec)
    (htypeWlen : r.typeW.length = Tnum p c) (hWgood : hWGood r.hW) :
    (∑ i : Row p c, (ynOf p c r i : ℚ) * bvec p c i) =
      - (dualAbsScaled p (nOf p) (typesOf p c) r.typeW r.rsumW r.hW : ℚ) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have htype := sum_type_bvec p c r htypeWlen
  have hsum := sum_sumset_bvec p c r
  have hband := sum_band_bvec p c r hWgood
  have hdual : dualAbsScaled p (nOf p) (typesOf p c) r.typeW r.rsumW r.hW =
      dualAbsScaled.foldTypes (typesOf p c) r.typeW +
        ((List.range 5).foldl (fun acc i =>
          let rr := i + 2
          acc + r.rsumW.getD i 0 * nchoose (nOf p + rr - 2) rr) 0) +
        ((r.hW.getD 0 []).foldl (fun acc (x : Nat × Nat) =>
          let h1 := H1 p x.1
          acc + x.2 * ((h1 + 1) * h1)) 0) := rfl
  rw [htype, hsum, hband, hdual]
  push_cast
  ring

/-! ## Objective and lower-bound algebra -/

lemma Kfun_cast (n : Nat) : ((Kfun n : ℤ) : ℚ) = KfunQ n := by
  unfold Kfun KfunQ
  rw [nchoose_eq_natChoose]
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  push_cast
  ring

/-- The checker's scaled numerator, in semantic form. -/
def leftNumOf (p : List Nat) (c : Cell) (r : Rec) : ℤ :=
  (Kfun (nOf p) - Int.ofNat (nOf p * LpFun p)) * Int.ofNat (c.ld * r.L) +
    Int.ofNat (c.ln * nOf p * r.L) -
    Int.ofNat (dualAbsScaled p (nOf p) (typesOf p c) r.typeW r.rsumW r.hW * c.ld)

lemma leftNumOf_cast (p : List Nat) (c : Cell) (r : Rec)
    (hld : 0 < c.ld) (hL : 0 < r.L) :
    ((leftNumOf p c r : ℤ) : ℚ) =
      (constQ p c -
          (dualAbsScaled p (nOf p) (typesOf p c) r.typeW r.rsumW r.hW : ℚ) /
            (r.L : ℚ)) * ((c.ld : ℚ) * (r.L : ℚ)) := by
  have hK := Kfun_cast (nOf p)
  have hldq : (c.ld : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hld
  have hLq : (r.L : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  unfold leftNumOf constQ
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  push_cast
  rw [hK]
  field_simp [hldq, hLq]


/-! ## Main bridge theorem -/

theorem certifies_of_checkRecWithRaw
    {p : List Nat} {raw : List (Nat × Nat × Nat × Nat)} {r : Rec}
    (hraw : raw = rawStates p) (hWgood : hWGood r.hW = true)
    (h : checkRecWithRaw p raw r = true) :
    Certifies p (cellAt r.cell) := by
  unfold checkRecWithRaw at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hcell, hp4⟩, hL⟩, hlowD⟩, hlen⟩, hrs⟩, htypes⟩, hloweq, hpos⟩
  have hrawTypes : typesFromRaw (cellAt r.cell) raw = typesOf p (cellAt r.cell) := by
    rw [hraw]; rfl
  have hlen' : (typesOf p (cellAt r.cell)).length = r.typeW.length := by
    simpa [hrawTypes] using hlen
  have htypes' : checkTypes p (nOf p) (cellAt r.cell) r.L r.rsumW r.hW
      (typesOf p (cellAt r.cell)) r.typeW = true := by
    simpa [hrawTypes] using htypes
  have htypeWlen : r.typeW.length = Tnum p (cellAt r.cell) := by
    rw [← hlen']; exact typesOf_length p (cellAt r.cell)
  have hld : 0 < (cellAt r.cell).ld := cell_ld_pos hcell
  have hed : 0 < (cellAt r.cell).ed := cell_ed_pos hcell
  refine ⟨r.L, ynOf p (cellAt r.cell) r, hL, ?_, ?_, ?_⟩
  · intro i
    exact ynOf_nonpos p (cellAt r.cell) r i
  · intro k
    rcases k with ⟨t, j⟩
    by_cases hv : valid p (cellAt r.cell) (t, j)
    · have hsumA := sum_yn_Amat_valid p (cellAt r.cell) r hWgood (t := t) (j := j) hv
      have hblock := checkTypeBlock_get p (cellAt r.cell) r htypes' htypeWlen t
      unfold checkTypeBlock at hblock
      dsimp only at hblock
      have hv' : (RInfo p (cellAt r.cell) t).lo ≤ j.val ∧
          j.val ≤ (RInfo p (cellAt r.cell) t).hi := hv
      have hklt : j.val < (RInfo p (cellAt r.cell) t).lo +
          ((RInfo p (cellAt r.cell) t).hi + 1 - (RInfo p (cellAt r.cell) t).lo) := by
        omega
      have hlev := checkLevels_sound hblock hv'.1 hklt
      dsimp only at hlev
      have hsem := sem_ineq_of_check (ld := (cellAt r.cell).ld) (L := r.L)
        (n := nOf p) (j := j.val)
        (pos := (hPosNeg p r.hW (RInfo p (cellAt r.cell) t).r j.val).1)
        (neg := (hPosNeg p r.hW (RInfo p (cellAt r.cell) t).r j.val).2)
        (base := r.typeW.getD t.val 0 +
          r.rsumW.getD ((RInfo p (cellAt r.cell) t).r - 2) 0)
        (ln := (cellAt r.cell).ln) hld (by omega) hlev
      rw [hsumA]
      have hcvec : (r.L : ℚ) * cvec p (cellAt r.cell) (t, j) =
          (r.L : ℚ) * ((nOf p : ℚ) * ((6 : ℚ) - (j.val : ℚ)) - 6) +
            (r.L : ℚ) * (((cellAt r.cell).ln : ℚ) / ((cellAt r.cell).ld : ℚ)) := by
        have hv'' : (RInfo p (cellAt r.cell) t).lo ≤ j.val ∧
            j.val ≤ (RInfo p (cellAt r.cell) t).hi := hv
        unfold cvec
        rw [if_pos hv'']
        rw [coeffInt_cast]
        ring
      rw [hcvec]
      simpa only [Nat.cast_add] using hsem
    · have hzeroA : ∀ i, Amat p (cellAt r.cell) i (t, j) = 0 := by
        intro i
        simp only [Amat, valid] at hv ⊢
        rw [if_neg hv]
      have hzeroC : cvec p (cellAt r.cell) (t, j) = 0 := by
        simp only [cvec, valid] at hv ⊢
        rw [if_neg hv]
      simp [hzeroA, hzeroC]
  · have hposL : 0 < leftNumOf p (cellAt r.cell) r * Int.ofNat (cellAt r.cell).ed +
        Int.ofNat ((cellAt r.cell).en * (cellAt r.cell).ld * r.L) +
        Int.ofNat ((cellAt r.cell).ed * (cellAt r.cell).ld * r.L) := by
      have hp := hpos
      rw [hrawTypes] at hp
      simpa [leftNumOf] using hp
    have hposQ : (0 : ℚ) <
        (leftNumOf p (cellAt r.cell) r : ℚ) * ((cellAt r.cell).ed : ℚ) +
        (((cellAt r.cell).en * (cellAt r.cell).ld * r.L : Nat) : ℚ) +
        (((cellAt r.cell).ed * (cellAt r.cell).ld * r.L : Nat) : ℚ) := by
      exact_mod_cast hposL
    have hsumB := sum_yn_bvec p (cellAt r.cell) r htypeWlen hWgood
    rw [hsumB]
    have hldq : (0 : ℚ) < ((cellAt r.cell).ld : ℚ) := by exact_mod_cast hld
    have hLq : (0 : ℚ) < (r.L : ℚ) := by exact_mod_cast hL
    have hedq : (0 : ℚ) < ((cellAt r.cell).ed : ℚ) := by exact_mod_cast hed
    have hEq :
        (leftNumOf p (cellAt r.cell) r : ℚ) * ((cellAt r.cell).ed : ℚ) +
        (((cellAt r.cell).en * (cellAt r.cell).ld * r.L : Nat) : ℚ) +
        (((cellAt r.cell).ed * (cellAt r.cell).ld * r.L : Nat) : ℚ)
        = (constQ p (cellAt r.cell) -
            (dualAbsScaled p (nOf p) (typesOf p (cellAt r.cell)) r.typeW
              r.rsumW r.hW : ℚ) / (r.L : ℚ) +
            extra (cellAt r.cell) + 1) *
          (((cellAt r.cell).ld : ℚ) * (r.L : ℚ) * ((cellAt r.cell).ed : ℚ)) := by
      rw [leftNumOf_cast p (cellAt r.cell) r hld hL]
      unfold extra
      push_cast
      field_simp [ne_of_gt hldq, ne_of_gt hLq, ne_of_gt hedq]
      try ring
    rw [hEq] at hposQ
    have hPpos : (0 : ℚ) <
        ((cellAt r.cell).ld : ℚ) * (r.L : ℚ) * ((cellAt r.cell).ed : ℚ) :=
      mul_pos (mul_pos hldq hLq) hedq
    have hz1 : (0 : ℚ) < constQ p (cellAt r.cell) -
        (dualAbsScaled p (nOf p) (typesOf p (cellAt r.cell)) r.typeW
          r.rsumW r.hW : ℚ) / (r.L : ℚ) + extra (cellAt r.cell) + 1 :=
      pos_of_mul_pos_left hposQ (le_of_lt hPpos)
    have hnegdiv :
        (-(dualAbsScaled p (nOf p) (typesOf p (cellAt r.cell)) r.typeW
            r.rsumW r.hW : ℚ)) / (r.L : ℚ) =
        -((dualAbsScaled p (nOf p) (typesOf p (cellAt r.cell)) r.typeW
            r.rsumW r.hW : ℚ) / (r.L : ℚ)) := by
      ring
    rw [hnegdiv]
    linarith


/-! ## Corollaries for the verified certificate lookup -/

lemma find?_mem_of_eq_some' {α : Type*} {f : α → Bool} {l : List α} {a : α}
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

theorem mem_certRecords_of_certFor {p : List Nat} {cell : Nat} {r : Rec}
    (h : certFor p cell = some r) : r ∈ certRecords := by
  unfold certFor at h
  cases hb : blockFor p with
  | none => rw [hb] at h; simp at h
  | some b =>
      rw [hb] at h
      dsimp only at h
      have hb_mem : b ∈ allBlocks := (blockFor_spec hb).1
      have hr_mem : r ∈ b.recs := find?_mem_of_eq_some' h
      rw [certRecords, List.mem_flatMap]
      exact ⟨b, hb_mem, hr_mem⟩

/-- Any record returned by the verified lookup certifies the semantic LP
condition for its profile and cell. -/
theorem certifies_of_certFor {p : List Nat} {cell : Nat} {r : Rec}
    (h : certFor p cell = some r) :
    Certifies p (cellAt cell) := by
  have hs := certFor_spec h
  have hgood := hWGood_of_mem_certRecords (mem_certRecords_of_certFor h)
  have hcert := certifies_of_checkRecWithRaw (p := p) (raw := rawStates p) (r := r)
    rfl hgood hs.2.2
  simpa [hs.2.1] using hcert

end
end Q6Bridge
