import NumericalSemigroup.Paper12BoolSmallN

namespace NumericalSemigroup.Paper12.SmallN

open Finset
open NumericalSemigroup

/-- Six times the cubic `h₄(k)=c_k-16`. -/
lemma six_boolC_four_sub_sixteen (k : ℕ) :
    6 * (boolC 4 k - 16) =
      (k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 + 11 * (k : ℤ) - 90 := by
  have harg : 4 + k - 1 = k + 3 := by omega
  have hs := Nat.choose_symm (n := k + 3) (k := k) (by omega)
  have hsub : k + 3 - k = 3 := by omega
  rw [hsub] at hs
  have hc : Nat.choose (4 + k - 1) k = Nat.choose (k + 3) 3 := by
    rw [harg]
    exact hs.symm
  have ht := Paper12Boolean.six_mul_choose3 (k + 1)
  have heq : k + 1 + 2 = k + 3 := by omega
  rw [heq] at ht
  unfold boolC
  rw [hc]
  have htZ : (6 : ℤ) * (Nat.choose (k + 3) 3 : ℤ) =
      ((k + 3 : ℕ) : ℤ) * ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast ht
  push_cast at htZ ⊢
  nlinarith

/-- Twice the quadratic `d_k` at `n=4`. -/
lemma two_boolD_four (k : ℕ) :
    2 * boolD 4 k = (k : ℤ) ^ 2 + 3 * (k : ℤ) + 2 := by
  have harg : 4 + k - 2 = k + 2 := by omega
  have hs := Nat.choose_symm (n := k + 2) (k := k) (by omega)
  have hsub : k + 2 - k = 2 := by omega
  rw [hsub] at hs
  have hc : Nat.choose (4 + k - 2) k = Nat.choose (k + 2) 2 := by
    rw [harg]
    exact hs.symm
  have ht := Nat.two_mul_choose_two (k + 2)
  have htSub : k + 2 - 1 = k + 1 := by omega
  rw [htSub] at ht
  unfold boolD
  rw [hc]
  have htZ : (2 : ℤ) * (Nat.choose (k + 2) 2 : ℤ) =
      ((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast ht
  push_cast at htZ ⊢
  nlinarith

lemma six_boolWTerm_four (q k : ℕ) :
    6 * boolWTerm q 4 k = ((q : ℤ) - (k : ℤ)) *
      ((k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 + 11 * (k : ℤ) - 90) := by
  unfold boolWTerm
  norm_num
  linear_combination ((q : ℤ) - (k : ℤ)) * six_boolC_four_sub_sixteen k

lemma two_boolMTerm_four (q k : ℕ) :
    2 * boolMTerm q 4 k = ((q : ℤ) - (k : ℤ)) *
      ((k : ℤ) ^ 2 + 3 * (k : ℤ) + 2) := by
  unfold boolMTerm
  linear_combination ((q : ℤ) - (k : ℤ)) * two_boolD_four k

lemma boolWTerm_four_self (q : ℕ) : boolWTerm q 4 q = 0 := by
  unfold boolWTerm
  simp

/-- A maximizer of `W(q)` at `n=4` lies in `3 ≤ k ≤ q-1`. -/
lemma exists_boolWTerm_four_maximizer {q : ℕ} (hq : 4 ≤ q) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ q - 1 ∧ boolWTerm q 4 k = boolW q 4 := by
  obtain ⟨k, hk, hval⟩ := exists_boolWTerm_eq (q := q) (n := 4) (by omega)
  have hk' := Finset.mem_Icc.mp hk
  have hthree : boolWTerm q 4 3 ≤ boolW q 4 :=
    le_boolW (q := q) (n := 4) (k := 3) (by omega) (by omega) (by omega)
  have hthreeId := six_boolWTerm_four q 3
  have hqZ : (4 : ℤ) ≤ q := by exact_mod_cast hq
  norm_num at hthreeId
  have hthreePos : 0 < boolWTerm q 4 3 := by nlinarith
  have hk3 : 3 ≤ k := by
    by_contra hnot
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hid := six_boolWTerm_four q 1
      rw [hval] at hid
      norm_num at hid
      nlinarith
    · have hid := six_boolWTerm_four q 2
      rw [hval] at hid
      norm_num at hid
      nlinarith
  have hkq : k ≤ q - 1 := by
    by_contra hnot
    have hk_eq : k = q := by omega
    subst k
    rw [boolWTerm_four_self] at hval
    nlinarith
  exact ⟨k, hk3, hkq, hval⟩

lemma boolW_four_diff_le {q k : ℕ} (hq : 4 ≤ q)
    (hk1 : 1 ≤ k) (hkq1 : k ≤ q - 1)
    (hval : boolWTerm q 4 k = boolW q 4) :
    boolW q 4 - boolW (q - 1) 4 ≤ boolC 4 k - 16 := by
  have hprev := le_boolW (q := q - 1) (n := 4) (k := k)
    (by omega) hk1 (by omega)
  have hcurr : boolWTerm q 4 k = ((q : ℤ) - (k : ℤ)) * (boolC 4 k - 16) := rfl
  have hprevId : boolWTerm (q - 1) 4 k =
      (((q - 1 : ℕ) : ℤ) - (k : ℤ)) * (boolC 4 k - 16) := rfl
  rw [hprevId] at hprev
  rw [← hval, hcurr]
  have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hqcast] at hprev
  nlinarith

/-- A maximizer is at most `ceil(3q/4)`, encoded by `(3q+3)/4`. -/
lemma boolWTerm_four_maximizer_le {q k : ℕ} (hq : 181 ≤ q)
    (hkq1 : k ≤ q - 1) (hval : boolWTerm q 4 k = boolW q 4) :
    k ≤ (3 * q + 3) / 4 := by
  by_contra hnot
  have hkgt : (3 * q + 3) / 4 < k := by omega
  have hprev := le_boolW (q := q) (n := 4) (k := k - 1)
    (by omega) (by omega) (by omega)
  rw [← hval] at hprev
  let j := (k - 1 : ℕ)
  have hid : 6 * (boolWTerm q 4 k - boolWTerm q 4 j) =
      -4 * (j : ℤ) ^ 3 + (3 * (q : ℤ) - 24) * (j : ℤ) ^ 2 +
        (15 * (q : ℤ) - 44) * (j : ℤ) + 18 * (q : ℤ) + 72 := by
    have h1 := six_boolWTerm_four q k
    have h2 := six_boolWTerm_four q j
    have hkcast : (j : ℤ) = (k : ℤ) - 1 := by
      dsimp [j]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hkcast] at h2 ⊢
    linear_combination h1 - h2
  have hdiv := Nat.div_add_mod (3 * q + 3) 4
  have hqj : 3 * q ≤ 4 * j := by dsimp [j]; omega
  have hqjZ : (3 : ℤ) * q ≤ 4 * (j : ℤ) := by exact_mod_cast hqj
  have hqZ : (181 : ℤ) ≤ q := by exact_mod_cast hq
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := by positivity
  have hp1 : 0 ≤ (j : ℤ) ^ 2 * (4 * (j : ℤ) - 3 * (q : ℤ)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hp2 : 0 ≤ (j : ℤ) * (20 * (j : ℤ) - 15 * (q : ℤ)) :=
    mul_nonneg hj0 (by linarith)
  have hp3 : 0 ≤ 24 * (j : ℤ) - 18 * (q : ℤ) := by linarith
  have hD : -4 * (j : ℤ) ^ 3 + (3 * (q : ℤ) - 24) * (j : ℤ) ^ 2 +
      (15 * (q : ℤ) - 44) * (j : ℤ) + 18 * (q : ℤ) + 72 < 0 := by
    nlinarith
  nlinarith

/-- Evaluating at `floor(2q/3)` gives the cubic lower bound for `M(q)`. -/
lemma boolM_four_lower {q : ℕ} (hq : 181 ≤ q) :
    2 * (q : ℤ) ^ 3 + 3 * (q : ℤ) ^ 2 ≤ 27 * boolM q 4 := by
  let r := q / 3
  have hform := Nat.mod_add_div q 3
  change q % 3 + 3 * r = q at hform
  have hr : 2 ≤ r := by dsimp [r]; omega
  by_cases h0 : q % 3 = 0
  · have hq0 : q = 3 * r := by omega
    have hterm := le_boolM (q := q) (n := 4) (k := 2 * r)
      (by omega) (by omega) (by omega)
    have hid := two_boolMTerm_four q (2 * r)
    push_cast at hid
    have hqZ : (q : ℤ) = 3 * (r : ℤ) := by exact_mod_cast hq0
    rw [hqZ] at hid ⊢
    nlinarith [sq_nonneg (r : ℤ)]
  by_cases h1 : q % 3 = 1
  · have hq1 : q = 3 * r + 1 := by omega
    have hterm := le_boolM (q := q) (n := 4) (k := 2 * r)
      (by omega) (by omega) (by omega)
    have hid := two_boolMTerm_four q (2 * r)
    push_cast at hid
    have hqZ : (q : ℤ) = 3 * (r : ℤ) + 1 := by exact_mod_cast hq1
    rw [hqZ] at hid ⊢
    nlinarith [sq_nonneg (r : ℤ)]
  · have hq2 : q = 3 * r + 2 := by omega
    have hterm := le_boolM (q := q) (n := 4) (k := 2 * r + 1)
      (by omega) (by omega) (by omega)
    have hid := two_boolMTerm_four q (2 * r + 1)
    push_cast at hid
    have hqZ : (q : ℤ) = 3 * (r : ℤ) + 2 := by exact_mod_cast hq2
    rw [hqZ] at hid ⊢
    nlinarith [sq_nonneg (r : ℤ)]

/-- Cleared-denominator upper bound at a maximizer below `ceil(3q/4)`. -/
lemma boolC_four_maximizer_upper {q k : ℕ}
    (hkceil : k ≤ (3 * q + 3) / 4) :
    384 * (boolC 4 k - 16) ≤
      (4 * (((3 * q + 3) / 4 : ℕ) : ℤ)) ^ 3 +
        24 * (4 * (((3 * q + 3) / 4 : ℕ) : ℤ)) ^ 2 +
        176 * (4 * (((3 * q + 3) / 4 : ℕ) : ℤ)) := by
  let K := (3 * q + 3) / 4
  let A : ℤ := 4 * (K : ℤ)
  have hkK : k ≤ K := hkceil
  have hkKZ : (k : ℤ) ≤ (K : ℤ) := by exact_mod_cast hkK
  have hmono : 6 * (boolC 4 k - 16) ≤ 6 * (boolC 4 K - 16) := by
    rw [six_boolC_four_sub_sixteen, six_boolC_four_sub_sixteen]
    have hfactor : 0 ≤ ((K : ℤ) - (k : ℤ)) *
        ((K : ℤ) ^ 2 + (K : ℤ) * (k : ℤ) + (k : ℤ) ^ 2 +
          6 * (K : ℤ) + 6 * (k : ℤ) + 11) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hKid := six_boolC_four_sub_sixteen K
  have hA : A = 4 * (K : ℤ) := rfl
  have hpoly : 64 * ((K : ℤ) ^ 3 + 6 * (K : ℤ) ^ 2 + 11 * (K : ℤ)) =
      A ^ 3 + 24 * A ^ 2 + 176 * A := by
    rw [hA]
    ring
  change 384 * (boolC 4 k - 16) ≤ A ^ 3 + 24 * A ^ 2 + 176 * A
  nlinarith

/-- Full analytic `n=4` tail. -/
theorem boolSmallNTail4 : Paper12Boolean.BoolSmallNTail4 := by
  intro q hq hBT
  have hq4 : 4 ≤ q := by omega
  have hproject : Paper12.BoolCondition q 4 :=
    (Paper12Boolean.project_BoolCondition_iff (q := q) (n := 4) hq4).mpr hBT
  have hred := (Paper12.lem_boolreduce (q := q) (n := 4) hq4 (by omega)).2.2.mp hproject
  obtain ⟨k, hk3, hkq1, hval⟩ := exists_boolWTerm_four_maximizer hq4
  have hWle := boolW_four_diff_le hq4 (by omega) hkq1 hval
  have hkceil := boolWTerm_four_maximizer_le hq hkq1 hval
  have hMlower := boolM_four_lower hq
  have hHupper := boolC_four_maximizer_upper hkceil
  let K := (3 * q + 3) / 4
  let A : ℤ := 4 * (K : ℤ)
  let B : ℤ := 3 * (q : ℤ) + 3
  have hdiv := Nat.div_add_mod (3 * q + 3) 4
  have hABNat : 4 * K ≤ 3 * q + 3 := by dsimp [K]; omega
  have hAB : A ≤ B := by
    dsimp [A, B]
    exact_mod_cast hABNat
  have hpolyAB : A ^ 3 + 24 * A ^ 2 + 176 * A ≤
      B ^ 3 + 24 * B ^ 2 + 176 * B := by
    have hfactor : 0 ≤ (B - A) *
        (A ^ 2 + A * B + B ^ 2 + 24 * (A + B) + 176) := by
      apply mul_nonneg (by linarith)
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      positivity
    nlinarith
  have hB : B = 3 * (q : ℤ) + 3 := rfl
  rw [hB] at hpolyAB
  have hqZ : (181 : ℤ) ≤ q := by exact_mod_cast hq
  have hp1 : 0 ≤ (q : ℤ) ^ 2 * (13 * (q : ℤ) - 2289) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hp2 : 0 ≤ (q : ℤ) * (64 * (q : ℤ) - 9369) :=
    mul_nonneg (by positivity) (by linarith)
  change 384 * (boolC 4 k - 16) ≤ A ^ 3 + 24 * A ^ 2 + 176 * A at hHupper
  nlinarith

/-- `thm:boolsmalln` at `n=4`, with only its explicit finite scan as input. -/
theorem thm_boolsmalln4 (h4 : Paper12Boolean.BoolSmallNFailure4) :
    ∀ q : ℕ, 4 ≤ q → ¬ Paper12Boolean.BoolCondition q 4 := by
  intro q hq
  by_cases hq180 : q ≤ 180
  · exact h4 q (Finset.mem_Icc.mpr ⟨hq, hq180⟩)
  · exact boolSmallNTail4 q (by omega)

/-- Complete conditional form of `thm:boolsmalln`: the two assumptions are
exactly the finite predicates checked by `verify_boolean_paper12.py`. -/
theorem thm_boolsmalln
    (h3 : Paper12Boolean.BoolSmallNFailure3)
    (h4 : Paper12Boolean.BoolSmallNFailure4) :
    Paper12Boolean.BoolSmallNStatement :=
  ⟨thm_boolsmalln3 h3, thm_boolsmalln4 h4⟩

#print axioms NumericalSemigroup.Paper12.SmallN.boolSmallNTail4
#print axioms NumericalSemigroup.Paper12.SmallN.thm_boolsmalln4
#print axioms NumericalSemigroup.Paper12.SmallN.thm_boolsmalln

end NumericalSemigroup.Paper12.SmallN
