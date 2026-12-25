import NumericalSemigroup.Q7BridgeDual

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

def rowWeight (row : List (Nat × Nat)) (w : Nat) : Nat :=
  (row.map (fun p => if p.1 = w then p.2 else 0)).sum

lemma rowWeight_cons (p : Nat × Nat) (rest : List (Nat × Nat)) (w : Nat) :
    rowWeight (p :: rest) w =
      (if p.1 = w then p.2 else 0) + rowWeight rest w := by
  simp [rowWeight, Nat.add_comm]

lemma sum_Icc_rowWeight_mul (row : List (Nat × Nat)) (g : Nat → Nat) :
    (∑ w ∈ Finset.Icc 1 7, rowWeight row w * g w) =
      (row.map (fun p => if 1 ≤ p.1 ∧ p.1 ≤ 7 then p.2 * g p.1 else 0)).sum := by
  induction row with
  | nil => simp [rowWeight]
  | cons p rest ih =>
      simp_rw [rowWeight_cons]
      simp only [Finset.sum_add_distrib, add_mul, List.map_cons, List.sum_cons, ih]
      congr 1
      by_cases hmem : p.1 ∈ Finset.Icc 1 7
      · have hcond : 1 ≤ p.1 ∧ p.1 ≤ 7 := Finset.mem_Icc.mp hmem
        rw [if_pos hcond]
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro b hb hne
          simp [Ne.symm hne]
        · intro hnot
          exact False.elim (hnot hmem)
      · have hcond : ¬(1 ≤ p.1 ∧ p.1 ≤ 7) := by
          intro h; exact hmem (Finset.mem_Icc.mpr h)
        rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro w hw
        have hne : p.1 ≠ w := by
          intro h
          apply hmem
          rw [h]
          exact hw
        simp [hne]

lemma hPosSum_eq (r j : Nat) (row : List (Nat × Nat)) :
    hPosSum r j row =
      (row.map (fun p => if j ≤ r + p.1 - 1 then r * p.2 else 0)).sum := by
  induction row with
  | nil => simp [hPosSum]
  | cons p rest ih =>
      simp [hPosSum, ih, Nat.add_comm]

lemma hNegSum_eq (p : List Nat) (r j : Nat) (row : List (Nat × Nat)) :
    hNegSum p r j row =
      (row.map (fun q => if j ≤ r + q.1 - 1 then (H1 p q.1 + r) * q.2 else 0)).sum := by
  induction row with
  | nil => simp [hNegSum]
  | cons q rest ih =>
      simp [hNegSum, ih, Nat.add_comm]

lemma list_sum_split {α : Type} (l : List α) (f : α → Nat) (P : α → Prop)
    [DecidablePred P] :
    (l.map f).sum =
      (l.map (fun a => if P a then f a else 0)).sum +
      (l.map (fun a => if P a then 0 else f a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases h : P a <;> simp [h] <;> omega

def innerPos (row : List (Nat × Nat)) (r j : Nat) : Nat :=
  ∑ w ∈ Finset.Icc 1 7, if j ≤ r + w - 1 then r * rowWeight row w else 0

def innerNeg (p : List Nat) (row : List (Nat × Nat)) (r j : Nat) : Nat :=
  ∑ w ∈ Finset.Icc 1 7,
    if j ≤ r + w - 1 then (H1 p w + r) * rowWeight row w else 0

lemma hPosSum_decomp (r j : Nat) (row : List (Nat × Nat)) :
    hPosSum r j row = innerPos row r j +
      (row.map (fun p => if ¬(1 ≤ p.1 ∧ p.1 ≤ 7) ∧ j ≤ r + p.1 - 1
        then r * p.2 else 0)).sum := by
  rw [hPosSum_eq]
  rw [list_sum_split _ _ (fun p : Nat × Nat => 1 ≤ p.1 ∧ p.1 ≤ 7)]
  have hinner_eq : innerPos row r j =
      (row.map (fun p => if 1 ≤ p.1 ∧ p.1 ≤ 7 then
        (if j ≤ r + p.1 - 1 then r * p.2 else 0) else 0)).sum := by
    unfold innerPos
    calc (∑ w ∈ Finset.Icc 1 7,
          if j ≤ r + w - 1 then r * rowWeight row w else 0)
        = (∑ w ∈ Finset.Icc 1 7,
            rowWeight row w * (if j ≤ r + w - 1 then r else 0)) := by
          apply Finset.sum_congr rfl
          intro w hw
          by_cases h : j ≤ r + w - 1 <;> simp [h, Nat.mul_comm]
      _ = (row.map (fun p => if 1 ≤ p.1 ∧ p.1 ≤ 7 then
            p.2 * (if j ≤ r + p.1 - 1 then r else 0) else 0)).sum := by
          rw [sum_Icc_rowWeight_mul]
      _ = (row.map (fun p => if 1 ≤ p.1 ∧ p.1 ≤ 7 then
            (if j ≤ r + p.1 - 1 then r * p.2 else 0) else 0)).sum := by
          congr 1
          apply List.map_congr_left
          intro p hp
          by_cases hi : 1 ≤ p.1 ∧ p.1 ≤ 7 <;>
            by_cases ha : j ≤ r + p.1 - 1 <;> simp [hi, ha, Nat.mul_comm]
  rw [hinner_eq]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  by_cases hrange : 1 ≤ p.1 ∧ p.1 ≤ 7 <;>
    by_cases hact : j ≤ r + p.1 - 1 <;> simp [hrange, hact]

lemma hNegSum_decomp (p : List Nat) (r j : Nat) (row : List (Nat × Nat)) :
    hNegSum p r j row = innerNeg p row r j +
      (row.map (fun q => if ¬(1 ≤ q.1 ∧ q.1 ≤ 7) ∧ j ≤ r + q.1 - 1
        then (H1 p q.1 + r) * q.2 else 0)).sum := by
  rw [hNegSum_eq]
  rw [list_sum_split _ _ (fun q : Nat × Nat => 1 ≤ q.1 ∧ q.1 ≤ 7)]
  have hinner_eq : innerNeg p row r j =
      (row.map (fun q => if 1 ≤ q.1 ∧ q.1 ≤ 7 then
        (if j ≤ r + q.1 - 1 then (H1 p q.1 + r) * q.2 else 0) else 0)).sum := by
    unfold innerNeg
    calc (∑ w ∈ Finset.Icc 1 7,
          if j ≤ r + w - 1 then (H1 p w + r) * rowWeight row w else 0)
        = (∑ w ∈ Finset.Icc 1 7,
            rowWeight row w * (if j ≤ r + w - 1 then H1 p w + r else 0)) := by
          apply Finset.sum_congr rfl
          intro w hw
          by_cases h : j ≤ r + w - 1 <;> simp [h, Nat.mul_comm]
      _ = (row.map (fun q => if 1 ≤ q.1 ∧ q.1 ≤ 7 then
            q.2 * (if j ≤ r + q.1 - 1 then H1 p q.1 + r else 0) else 0)).sum := by
          rw [sum_Icc_rowWeight_mul]
      _ = (row.map (fun q => if 1 ≤ q.1 ∧ q.1 ≤ 7 then
            (if j ≤ r + q.1 - 1 then (H1 p q.1 + r) * q.2 else 0) else 0)).sum := by
          congr 1
          apply List.map_congr_left
          intro q hq
          by_cases hi : 1 ≤ q.1 ∧ q.1 ≤ 7 <;>
            by_cases ha : j ≤ r + q.1 - 1 <;> simp [hi, ha, Nat.mul_comm]
  rw [hinner_eq]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  by_cases hrange : 1 ≤ q.1 ∧ q.1 ≤ 7 <;>
    by_cases hact : j ≤ r + q.1 - 1 <;> simp [hrange, hact]

lemma H1_profileP_nonneg (S : NS) (w : Nat) : 0 ≤ H1 (profileP S) w :=
  Nat.zero_le _

lemma extraNeg_ge_extraPos (S : NS) (r j : Nat) (row : List (Nat × Nat)) :
    (row.map (fun q => if ¬(1 ≤ q.1 ∧ q.1 ≤ 7) ∧ j ≤ r + q.1 - 1
        then (H1 (profileP S) q.1 + r) * q.2 else 0)).sum ≥
    (row.map (fun p => if ¬(1 ≤ p.1 ∧ p.1 ≤ 7) ∧ j ≤ r + p.1 - 1
        then r * p.2 else 0)).sum := by
  apply List.sum_le_sum
  intro p hp
  by_cases h : ¬(1 ≤ p.1 ∧ p.1 ≤ 7) ∧ j ≤ r + p.1 - 1
  · simp only [if_pos h]
    exact Nat.mul_le_mul_right p.2 (Nat.le_add_left r (H1 (profileP S) p.1))
  · simp only [if_neg h]
    exact Nat.zero_le _

lemma gBand_eq_H1 (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {w : Nat} (hw : w ∈ Finset.Icc 1 7) :
    GeneralProfileBands.gBand S w 1 = H1 (profileP S) w := by
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hw7 : w ≤ 7 := (Finset.mem_Icc.mp hw).2
  have hq2 : 2 ≤ S.q := by omega
  rw [GeneralProfileBands.gBand_one_eq S hq2 hw1]
  have hmin : min (S.q - 1) w = min 6 w := by rw [hq]
  rw [hmin]
  interval_cases w
  · simp [H1, profileP]
  · simp [H1, profileP, Finset.sum_Icc_succ_top]
  · simp [H1, profileP, Finset.sum_Icc_succ_top]
  · simp [H1, profileP, Finset.sum_Icc_succ_top]
  · simp [H1, profileP, Finset.sum_Icc_succ_top]
  · simp [H1, profileP, Finset.sum_Icc_succ_top, hp6]
  · simp [H1, profileP, Finset.sum_Icc_succ_top, hp6]

end Q7Bridge
