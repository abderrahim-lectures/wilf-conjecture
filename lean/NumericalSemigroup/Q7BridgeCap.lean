import NumericalSemigroup.Q7BridgeRaw

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

/-! ## Binomial and capacity facts -/

lemma binom_eq_natChoose {n k : Nat} (hn : n ≤ 14) (hk : k ≤ 14) :
    binom n k = Nat.choose n k := by
  have hcheck : ((List.range 15).all (fun n =>
      (List.range 15).all (fun k => binom n k == Nat.choose n k))) = true := by
    decide
  have hn15 : n < 15 := by omega
  have hk15 : k < 15 := by omega
  have h1 := List.all_eq_true.mp hcheck n (List.mem_range.mpr hn15)
  exact beq_iff_eq.mp (List.all_eq_true.mp h1 k (List.mem_range.mpr hk15))

lemma capFactor_eq_natChoose (b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    capFactor b c = Nat.choose (b + c - 1) c := by
  unfold capFactor
  by_cases hc0 : c = 0
  · simp [hc0]
  · simp only [hc0, ite_false]
    apply binom_eq_natChoose
    · omega
    · omega

noncomputable def profileP (S : NS) : List Nat :=
  [S.p 1, S.p 2, S.p 3, S.p 4, S.p 5]

lemma profileP_length (S : NS) : (profileP S).length = 5 := rfl

lemma nOf_profileP (S : NS) :
    nOf (profileP S) = S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 := by
  simp [nOf, profileP, Nat.add_assoc]

lemma bCount_profileP (S : NS) (u : Fin 5) :
    bCount (profileP S) (u.1 + 1) = Paper5Q7Sound2.bOf S u := by
  fin_cases u <;> rfl

lemma bCount_profileP_le (S : NS) (n : Nat)
    (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (u : Nat) :
    bCount (profileP S) u ≤ n := by
  unfold bCount
  by_cases hu1 : u = 1
  · simp [hu1, profileP]; omega
  · by_cases hu5 : u ≤ 5
    · have hu : u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        simp [profileP, hu1] <;> omega
    · simp [hu1, hu5]

lemma capProd_tupleOfTau (S : NS) (τ : Paper5Q7Sound2.TypeIdx)
    (n : Nat) (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7) :
    capFactor (bCount (profileP S) 1) (Paper5Q7Sound2.cnt τ 0) *
      capFactor (bCount (profileP S) 2) (Paper5Q7Sound2.cnt τ 1) *
      capFactor (bCount (profileP S) 3) (Paper5Q7Sound2.cnt τ 2) *
      capFactor (bCount (profileP S) 4) (Paper5Q7Sound2.cnt τ 3) *
      capFactor (bCount (profileP S) 5) (Paper5Q7Sound2.cnt τ 4) =
      Paper5Q7Sound2.capOf S τ := by
  classical
  have hcntSum : Paper5Q7Sound2.cnt τ 0 + Paper5Q7Sound2.cnt τ 1 +
      Paper5Q7Sound2.cnt τ 2 + Paper5Q7Sound2.cnt τ 3 +
      Paper5Q7Sound2.cnt τ 4 = Paper5Q7Sound2.rOf τ :=
    cntSumTuple_tupleOfTau τ
  have hr := Finset.mem_Icc.mp (Paper5Q7Sound2.rOf_mem τ)
  have hr7 : Paper5Q7Sound2.rOf τ ≤ 7 := hr.2
  have hle7 : ∀ u : Fin 5, Paper5Q7Sound2.cnt τ u ≤ 7 := by
    intro u
    have hsumEq : (∑ v : Fin 5, Paper5Q7Sound2.cnt τ v) =
        Paper5Q7Sound2.rOf τ := by
      rw [Fin.sum_univ_five]
      omega
    have hle : Paper5Q7Sound2.cnt τ u ≤ Paper5Q7Sound2.rOf τ := by
      rw [← hsumEq]
      exact Finset.single_le_sum (f := fun v : Fin 5 => Paper5Q7Sound2.cnt τ v)
        (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hb_le : ∀ u : Fin 5, bCount (profileP S) (u.1 + 1) ≤ 7 := by
    intro u
    have h := bCount_profileP_le S n hsum (u.1 + 1)
    omega
  unfold Paper5Q7Sound2.capOf
  rw [Fin.prod_univ_five]
  have e0 : bCount (profileP S) 1 = Paper5Q7Sound2.bOf S 0 := by
    simpa using bCount_profileP S 0
  have e1 : bCount (profileP S) 2 = Paper5Q7Sound2.bOf S 1 := by
    simpa using bCount_profileP S 1
  have e2 : bCount (profileP S) 3 = Paper5Q7Sound2.bOf S 2 := by
    simpa using bCount_profileP S 2
  have e3 : bCount (profileP S) 4 = Paper5Q7Sound2.bOf S 3 := by
    simpa using bCount_profileP S 3
  have e4 : bCount (profileP S) 5 = Paper5Q7Sound2.bOf S 4 := by
    simpa using bCount_profileP S 4
  rw [e0, e1, e2, e3, e4]
  rw [capFactor_eq_natChoose _ _ (by rw [← e0]; exact hb_le 0) (hle7 0),
      capFactor_eq_natChoose _ _ (by rw [← e1]; exact hb_le 1) (hle7 1),
      capFactor_eq_natChoose _ _ (by rw [← e2]; exact hb_le 2) (hle7 2),
      capFactor_eq_natChoose _ _ (by rw [← e3]; exact hb_le 3) (hle7 3),
      capFactor_eq_natChoose _ _ (by rw [← e4]; exact hb_le 4) (hle7 4)]

lemma rawOfTuple_tupleOfTau (S : NS) (τ : Paper5Q7Sound2.TypeIdx)
    (n : Nat) (hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = n) (hn : n ≤ 7)
    (hcap0 : Paper5Q7Sound2.capOf S τ ≠ 0) :
    rawOfTuple (profileP S) (tupleOfTau τ) =
      some (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.sumLev τ,
        Paper5Q7Sound2.n1Of τ, Paper5Q7Sound2.capOf S τ) := by
  classical
  have hcntSum : Paper5Q7Sound2.cnt τ 0 + Paper5Q7Sound2.cnt τ 1 +
      Paper5Q7Sound2.cnt τ 2 + Paper5Q7Sound2.cnt τ 3 +
      Paper5Q7Sound2.cnt τ 4 = Paper5Q7Sound2.rOf τ :=
    cntSumTuple_tupleOfTau τ
  have hr := Finset.mem_Icc.mp (Paper5Q7Sound2.rOf_mem τ)
  have hr7 : Paper5Q7Sound2.rOf τ ≤ 7 := hr.2
  have hle7 : ∀ u : Fin 5, Paper5Q7Sound2.cnt τ u ≤ 7 := by
    intro u
    have hsumEq : (∑ v : Fin 5, Paper5Q7Sound2.cnt τ v) =
        Paper5Q7Sound2.rOf τ := by
      rw [Fin.sum_univ_five]
      omega
    have hle : Paper5Q7Sound2.cnt τ u ≤ Paper5Q7Sound2.rOf τ := by
      rw [← hsumEq]
      exact Finset.single_le_sum (f := fun v : Fin 5 => Paper5Q7Sound2.cnt τ v)
        (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hb_le : ∀ u : Fin 5, bCount (profileP S) (u.1 + 1) ≤ 7 := by
    intro u
    have h := bCount_profileP_le S n hsum (u.1 + 1)
    omega
  have hcap := capProd_tupleOfTau S τ n hsum hn
  have hsumLev : Paper5Q7Sound2.cnt τ 0 + 2 * Paper5Q7Sound2.cnt τ 1 +
      3 * Paper5Q7Sound2.cnt τ 2 + 4 * Paper5Q7Sound2.cnt τ 3 +
      5 * Paper5Q7Sound2.cnt τ 4 = Paper5Q7Sound2.sumLev τ := by
    apply Nat.cast_injective (R := ℤ)
    unfold Paper5Q7Sound2.sumLev
    rw [Fin.sum_univ_five]
    simp only [Paper5Q7Sound2.cnt]
    norm_num
  unfold rawOfTuple tupleOfTau
  simp only [hcap, hcap0, ite_false]
  congr 1
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact hsumLev
    · apply Prod.ext
      · rfl
      · rfl

end Q7Bridge
