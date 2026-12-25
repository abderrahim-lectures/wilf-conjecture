import NumericalSemigroup.Q7BridgeObj

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

lemma sum_Icc1_5 {α : Type} [AddCommMonoid α] (f : Nat → α) :
    (∑ j ∈ Finset.Icc 1 5, f j) = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (5 : Nat) = 4 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4 + 1)]
  rw [show (4 : Nat) = 3 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3 + 1)]
  rw [show (3 : Nat) = 2 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1)]
  rw [show (2 : Nat) = 1 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
  simp [add_assoc]

lemma sum_Icc1_6 {α : Type} [AddCommMonoid α] (f : Nat → α) :
    (∑ j ∈ Finset.Icc 1 6, f j) = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (6 : Nat) = 5 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 5 + 1)]
  rw [sum_Icc1_5]

lemma sum_Icc2_7_q (f : Nat → ℚ) :
    (∑ r ∈ Finset.Icc 2 7, f r) = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show (7 : Nat) = 6 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 6 + 1)]
  rw [show (6 : Nat) = 5 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 5 + 1)]
  rw [show (5 : Nat) = 4 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 4 + 1)]
  rw [show (4 : Nat) = 3 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 3 + 1)]
  rw [show (3 : Nat) = 2 + 1 by norm_num, Finset.sum_Icc_succ_top (by norm_num : 2 ≤ 2 + 1)]
  norm_num

lemma profileP_sum_eq_Pleft (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card := by
  have h := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  rw [hq] at h
  rw [show (7 : Nat) - 1 = 6 by norm_num] at h
  rw [h]
  rw [sum_Icc1_6]
  rw [hp6]
  omega

lemma LpFun_profileP (S : NS) :
    LpFun (profileP S) = ∑ j ∈ Finset.Icc 1 5, (j - 1) * S.p j := by
  unfold LpFun
  have hrange : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [hrange]
  rw [sum_Icc1_5]
  simp [profileP, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, add_assoc]

lemma LpFun_profileP_le (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) :
    LpFun (profileP S) ≤ 4 * n := by
  rw [LpFun_profileP, sum_Icc1_5]
  simp [profileP]
  omega

lemma Kfun_eq_six_sub_Phi7 (n : Nat) (hn : n = 6 ∨ n = 7) :
    (Kfun n : ℤ) = 6 * (n : ℤ) * ((n : ℤ) - 1) - FinalConditional.Phi 7 n := by
  have hphi := GeneralProfileBands.Phi_closed_form 7 n (by norm_num)
  have hchoose : binom (n + 5) 6 = Nat.choose (n + 5) 6 := by
    apply binom_eq_natChoose <;> omega
  rcases hn with rfl | rfl
  · unfold Kfun
    rw [hchoose, hphi, show Nat.choose (6 + 5) 6 = 462 by decide]
    norm_num
  · unfold Kfun
    rw [hchoose, hphi, show Nat.choose (7 + 5) 6 = 924 by decide]
    norm_num

lemma K0_eq (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n)
    (hn : n = 6 ∨ n = 7) :
    ((Kfun n - n * LpFun (profileP S) : Nat) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * 6 - (FinalConditional.Phi 7 n : ℚ) -
        (n : ℚ) * (∑ j ∈ (Finset.Icc 1 5 : Finset Nat), ((j : ℚ) - 1) * ((S.p j : Nat) : ℚ)) := by
  have hLple : LpFun (profileP S) ≤ 4 * n := LpFun_profileP_le S n hsum
  have hKbig : 4 * n * n ≤ Kfun n := by
    rcases hn with rfl | rfl
    · rw [show Kfun 6 = 606 by decide]; norm_num
    · rw [show Kfun 7 = 1127 by decide]; norm_num
  have hle : n * LpFun (profileP S) ≤ Kfun n := by
    have h1 : n * LpFun (profileP S) ≤ n * (4 * n) :=
      Nat.mul_le_mul_left n hLple
    have h2 : n * (4 * n) = 4 * n * n := by ring
    omega
  have hKq : (Kfun n : ℚ) =
      6 * (n : ℚ) * ((n : ℚ) - 1) - (FinalConditional.Phi 7 n : ℚ) := by
    have hK := Kfun_eq_six_sub_Phi7 n hn
    have := congrArg (fun z : ℤ => (z : ℚ)) hK
    push_cast at this
    linarith
  rw [Nat.cast_sub hle, Nat.cast_mul, hKq, LpFun_profileP]
  have hcastsum : ((∑ j ∈ Finset.Icc 1 5, (j - 1) * S.p j : Nat) : ℚ) =
      ∑ j ∈ (Finset.Icc 1 5 : Finset Nat), ((j : ℚ) - 1) * ((S.p j : Nat) : ℚ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_mul]
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Nat.cast_sub hj1]
    norm_num
  rw [hcastsum]
  ring

end Q7Bridge
