import NumericalSemigroup.Paper12BoolBridge

namespace NumericalSemigroup.Paper12.SmallN

open Finset
open NumericalSemigroup

/-- Twice the quadratic `h(k)=c_k-9` at `n=3`. -/
lemma two_boolC_three_sub_nine (k : ℕ) :
    2 * (boolC 3 k - 9) = (k : ℤ) ^ 2 + 3 * (k : ℤ) - 16 := by
  have harg : 3 + k - 1 = k + 2 := by omega
  have hs := Nat.choose_symm (n := k + 2) (k := k) (by omega)
  have hsub : k + 2 - k = 2 := by omega
  rw [hsub] at hs
  have hc : Nat.choose (3 + k - 1) k = Nat.choose (k + 2) 2 := by
    rw [harg]
    exact hs.symm
  have ht := Nat.two_mul_choose_two (k + 2)
  have htSub : k + 2 - 1 = k + 1 := by omega
  rw [htSub] at ht
  unfold boolC
  rw [hc]
  have htZ : (2 : ℤ) * (Nat.choose (k + 2) 2 : ℤ) =
      ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast ht
  push_cast at htZ ⊢
  nlinarith

/-- The linear `d_k` at `n=3`. -/
lemma boolD_three (k : ℕ) : boolD 3 k = (k : ℤ) + 1 := by
  unfold boolD
  have harg : 3 + k - 2 = k + 1 := by omega
  rw [harg]
  have hs := Nat.choose_symm (n := k + 1) (k := k) (by omega)
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub] at hs
  rw [← hs, Nat.choose_one_right]
  push_cast
  rfl

lemma boolMTerm_three (q k : ℕ) :
    boolMTerm q 3 k = ((q : ℤ) - (k : ℤ)) * ((k : ℤ) + 1) := by
  rw [boolMTerm, boolD_three]

lemma two_boolWTerm_three (q k : ℕ) :
    2 * boolWTerm q 3 k = ((q : ℤ) - (k : ℤ)) *
      ((k : ℤ) ^ 2 + 3 * (k : ℤ) - 16) := by
  unfold boolWTerm
  norm_num
  linear_combination ((q : ℤ) - (k : ℤ)) * two_boolC_three_sub_nine k

lemma boolWTerm_three_self (q : ℕ) : boolWTerm q 3 q = 0 := by
  unfold boolWTerm
  simp

/-- A maximizer of `W(q)` at `n=3` lies in `3 ≤ k ≤ q-1`. -/
lemma exists_boolWTerm_three_maximizer {q : ℕ} (hq : 4 ≤ q) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ q - 1 ∧ boolWTerm q 3 k = boolW q 3 := by
  obtain ⟨k, hk, hval⟩ := exists_boolWTerm_eq (q := q) (n := 3) (by omega)
  have hk' := Finset.mem_Icc.mp hk
  have hthree : boolWTerm q 3 3 ≤ boolW q 3 :=
    le_boolW (q := q) (n := 3) (k := 3) (by omega) (by omega) (by omega)
  have hthreeId := two_boolWTerm_three q 3
  have hqZ : (4 : ℤ) ≤ q := by exact_mod_cast hq
  norm_num at hthreeId
  have hthreePos : 0 < boolWTerm q 3 3 := by nlinarith
  have hk3 : 3 ≤ k := by
    by_contra hnot
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hid := two_boolWTerm_three q 1
      rw [hval] at hid
      norm_num at hid
      nlinarith
    · have hid := two_boolWTerm_three q 2
      rw [hval] at hid
      norm_num at hid
      nlinarith
  have hkq : k ≤ q - 1 := by
    by_contra hnot
    have hk_eq : k = q := by omega
    subst k
    rw [boolWTerm_three_self] at hval
    nlinarith
  exact ⟨k, hk3, hkq, hval⟩

/-- The `W(q)-W(q-1)` estimate at a maximizer of `W(q)`. -/
lemma boolW_three_diff_le {q k : ℕ} (hq : 4 ≤ q)
    (hk1 : 1 ≤ k) (hkq1 : k ≤ q - 1)
    (hval : boolWTerm q 3 k = boolW q 3) :
    boolW q 3 - boolW (q - 1) 3 ≤ boolC 3 k - 9 := by
  have hprev := le_boolW (q := q - 1) (n := 3) (k := k)
    (by omega) hk1 (by omega)
  have hcurr : boolWTerm q 3 k = ((q : ℤ) - (k : ℤ)) * (boolC 3 k - 9) := rfl
  have hprevId : boolWTerm (q - 1) 3 k =
      (((q - 1 : ℕ) : ℤ) - (k : ℤ)) * (boolC 3 k - 9) := rfl
  rw [hprevId] at hprev
  rw [← hval, hcurr]
  have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hqcast] at hprev
  nlinarith

/-- Every maximizer from `exists_boolWTerm_three_maximizer` is at most
`ceil(2q/3)`, encoded by `(2q+2)/3`. -/
lemma boolWTerm_three_maximizer_le {q k : ℕ} (hq : 36 ≤ q)
    (hkq1 : k ≤ q - 1) (hval : boolWTerm q 3 k = boolW q 3) :
    k ≤ (2 * q + 2) / 3 := by
  by_contra hnot
  have hkgt : (2 * q + 2) / 3 < k := by omega
  have hprev := le_boolW (q := q) (n := 3) (k := k - 1)
    (by omega) (by omega) (by omega)
  rw [← hval] at hprev
  have hid : 2 * (boolWTerm q 3 k - boolWTerm q 3 (k - 1)) =
      -3 * (((k - 1 : ℕ) : ℤ)) ^ 2 +
        (2 * (q : ℤ) - 9) * ((k - 1 : ℕ) : ℤ) +
        4 * (q : ℤ) + 12 := by
    have h1 := two_boolWTerm_three q k
    have h2 := two_boolWTerm_three q (k - 1)
    have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hkcast] at h2 ⊢
    linear_combination h1 - h2
  have hdiv := Nat.div_add_mod (2 * q + 2) 3
  have hk3q : 2 * q ≤ 3 * (k - 1) := by omega
  have hk3qZ : (2 : ℤ) * q ≤ 3 * ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hk3q
  have hqZ : (36 : ℤ) ≤ q := by exact_mod_cast hq
  have hk0 : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by positivity
  have hprod : 0 ≤ ((k - 1 : ℕ) : ℤ) *
      (3 * ((k - 1 : ℕ) : ℤ) - 2 * (q : ℤ)) :=
    mul_nonneg hk0 (by linarith)
  have hD : -3 * (((k - 1 : ℕ) : ℤ)) ^ 2 +
      (2 * (q : ℤ) - 9) * ((k - 1 : ℕ) : ℤ) +
      4 * (q : ℤ) + 12 < 0 := by
    nlinarith
  nlinarith

/-- The explicit lower bound for `M(q)` at `n=3`. -/
lemma boolM_three_lower {q : ℕ} (hq : 36 ≤ q) :
    (q : ℤ) ^ 2 + 2 * (q : ℤ) ≤ 4 * boolM q 3 := by
  let r := q / 2
  have hform := Nat.mod_add_div q 2
  change q % 2 + 2 * r = q at hform
  by_cases heven : q % 2 = 0
  · have hq : q = 2 * r := by omega
    have hr : 2 ≤ r := by dsimp [r]; omega
    have hterm := le_boolM (q := q) (n := 3) (k := r - 1)
      (by omega) (by omega) (by omega)
    rw [boolMTerm_three] at hterm
    have hqZ : (q : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hq
    have hrsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrsub] at hterm
    nlinarith
  · have hq : q = 2 * r + 1 := by omega
    have hr : 2 ≤ r := by dsimp [r]; omega
    have hterm := le_boolM (q := q) (n := 3) (k := r)
      (by omega) (by omega) (by omega)
    rw [boolMTerm_three] at hterm
    have hqZ : (q : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hq
    nlinarith [sq_nonneg ((r : ℤ) + 1)]

/-- The quadratic upper bound at a maximizer below `ceil(2q/3)`. -/
lemma boolC_three_maximizer_upper {q k : ℕ}
    (hkceil : k ≤ (2 * q + 2) / 3) :
    9 * (boolC 3 k - 9) ≤
      2 * (q : ℤ) ^ 2 + 13 * (q : ℤ) + 11 := by
  let K := (2 * q + 2) / 3
  have hkK : k ≤ K := hkceil
  have hdiv := Nat.div_add_mod (2 * q + 2) 3
  change 3 * K + (2 * q + 2) % 3 = 2 * q + 2 at hdiv
  have hKlinNat : 3 * K ≤ 2 * q + 2 := by omega
  have hKlin : 3 * (K : ℤ) ≤ 2 * (q : ℤ) + 2 := by exact_mod_cast hKlinNat
  have hkKZ : (k : ℤ) ≤ (K : ℤ) := by exact_mod_cast hkK
  have hmono : 2 * (boolC 3 k - 9) ≤ 2 * (boolC 3 K - 9) := by
    rw [two_boolC_three_sub_nine, two_boolC_three_sub_nine]
    have hfactor : 0 ≤ ((K : ℤ) - (k : ℤ)) * ((K : ℤ) + (k : ℤ) + 3) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hsq : (3 * (K : ℤ)) ^ 2 ≤ (2 * (q : ℤ) + 2) ^ 2 := by
    have hfactor : 0 ≤ ((2 * (q : ℤ) + 2) - 3 * (K : ℤ)) *
        ((2 * (q : ℤ) + 2) + 3 * (K : ℤ)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hkId := two_boolC_three_sub_nine k
  have hKId := two_boolC_three_sub_nine K
  nlinarith

/-- Full analytic `n=3` tail, in the archive `BoolCondition` representation. -/
theorem boolSmallNTail3 : Paper12Boolean.BoolSmallNTail3 := by
  intro q hq hBT
  have hq4 : 4 ≤ q := by omega
  have hproject : Paper12.BoolCondition q 3 :=
    (Paper12Boolean.project_BoolCondition_iff (q := q) (n := 3) hq4).mpr hBT
  have hred := (Paper12.lem_boolreduce (q := q) (n := 3) hq4 (by omega)).2.2.mp hproject
  obtain ⟨k, hk3, hkq1, hval⟩ := exists_boolWTerm_three_maximizer hq4
  have hWle := boolW_three_diff_le hq4 (by omega) hkq1 hval
  have hkceil := boolWTerm_three_maximizer_le hq hkq1 hval
  have hMlower := boolM_three_lower hq
  have hHupper := boolC_three_maximizer_upper hkceil
  have hqZ : (36 : ℤ) ≤ q := by exact_mod_cast hq
  have hprod : 0 ≤ (q : ℤ) * ((q : ℤ) - 36) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- `thm:boolsmalln` at `n=3`: only the explicitly checked finite cells
`4 ≤ q ≤ 35` remain as a premise. -/
theorem thm_boolsmalln3 (h3 : Paper12Boolean.BoolSmallNFailure3) :
    ∀ q : ℕ, 4 ≤ q → ¬ Paper12Boolean.BoolCondition q 3 := by
  intro q hq
  by_cases hq35 : q ≤ 35
  · exact h3 q (Finset.mem_Icc.mpr ⟨hq, hq35⟩)
  · exact boolSmallNTail3 q (by omega)

#print axioms NumericalSemigroup.Paper12.SmallN.boolSmallNTail3
#print axioms NumericalSemigroup.Paper12.SmallN.thm_boolsmalln3

end NumericalSemigroup.Paper12.SmallN
