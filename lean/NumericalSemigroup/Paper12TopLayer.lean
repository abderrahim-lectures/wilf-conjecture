import NumericalSemigroup.Paper12Core
import NumericalSemigroup.Paper11TopLayer

/-!
# Paper 12: top-layer theorem at depths 10, 11 and 12

This module delivers `lem:deletion`, `lem:transferbounds` and
`thm:toplayer` of `papers/wilf-depth10-threshold.tex`.  The deletion and
transfer statements are the exact Paper-12 forms of
`Paper11.lem_deletionrecall` and `Paper11.lem_transferrecall` (both proved
directly from `TopLayerGeneral`).  The simplex reduction is
`Paper11.topLayer_margin_general`, and the new arithmetic content is the
scalar inequality `B_q(k+s) ≤ min(LB_2(k,s), LB_{q-2}(k,s))` for
`q ∈ {10,11,12}`.

No new axioms, no `sorry`, no `native_decide`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.TopLayerGeneral

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-! ## Deletion and transfer bounds (`lem:deletion`, `lem:transferbounds`) -/

/-- **Lemma `lem:deletion`**: deleting the top primitive layer
`U = <P_1 ∪ ... ∪ P_{q-2}> ∪ [c,∞)` preserves `m,c,q,rho`, sets the last
profile entry to zero, and satisfies the exact length and `W_0` identities
`L(S) = L(U) ⊔ P_{q-1}`, `ell = ell_U + s`,
`W_0(S)-W_0(U) = s(ell_U+n)-q*delta`. -/
theorem lem_deletion (S : NS) (hq : 4 ≤ S.q) :
    let U := topNS S hq
    let s := S.p (S.q - 1)
    let n := S.Pleft.card
    let ellU := U.L.card
    let delta : ℤ := (S.dq : ℤ) - (U.dq : ℤ)
    U.mult = S.mult ∧ U.conductor = S.conductor ∧ U.q = S.q ∧ U.rho = S.rho ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → U.p j = S.p j) ∧
    U.p (S.q - 1) = 0 ∧
    S.L = U.L ∪ topPrims S ∧ Disjoint U.L (topPrims S) ∧
    S.L.card = U.L.card + s ∧
    S.W0 - U.W0 = (s : ℤ) * ((ellU : ℤ) + (n : ℤ)) - (S.q : ℤ) * delta := by
  intro U s n ellU delta
  -- Use the project's reusable deletion package and rewrite `ell_U+n`.
  have h := Paper11.lem_deletionrecall S hq
  dsimp only at h
  rcases h with ⟨hm, hc, hqU, hrho, hp, hplast, _hnS, _hnU,
    hUL, hLdisj, hLcard, hW⟩
  exact ⟨hm, hc, hqU, hrho, hp, hplast, hUL, hLdisj, hLcard, hW⟩

/-- **Lemma `lem:transferbounds`**: the two bounds on the top-layer
decomposable-count defect `delta` and on `ell_U`. -/
theorem lem_transferbounds (S : NS) (hq : 4 ≤ S.q) :
    let U := topNS S hq
    let s := S.p (S.q - 1)
    let delta : ℤ := (S.dq : ℤ) - (U.dq : ℤ)
    (0 : ℤ) ≤ delta ∧
    delta ≤ (s : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) ∧
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j ≤ U.L.card := by
  intro U s delta
  have h := Paper11.lem_transferrecall S hq
  dsimp only at h
  rcases h with ⟨h0, hle, hchain⟩
  refine ⟨h0, hle, ?_⟩
  -- The transfer statement uses `U.L.card` and the same profile chain.
  exact hchain

/-! ## Exact `B_q` values at depths 10, 11, 12 -/

/-- The depth-ten table `B_10(n)` for `1 ≤ n ≤ 12` (from `rem:values`). -/
def Bq10Table (n : ℕ) : ℤ :=
  match n with
  | 1 => 0
  | 2 => -12
  | 3 => -81
  | 4 => -312
  | 5 => -940
  | 6 => -2502
  | 7 => -5908
  | 8 => -12742
  | 9 => -25578
  | 10 => -48520
  | 11 => -92257
  | 12 => -167816
  | _ => 0

/-- Helper: evaluate `B_q(n)` from one minimizer and all lower bounds. -/
lemma Bq_eq_of_min' (q n k : ℕ) (v : ℤ)
    (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q)
    (hterm : Paper6Corrected.bTerm q n k = v)
    (hmin : ∀ j ∈ Finset.Icc 1 q, v ≤ Paper6Corrected.bTerm q n j) :
    Bq q n = v :=
  Paper11.LP.Bq_eq_of_min (q := q) (n := n) (k := k) v hq hk1 hkq hterm hmin

/-- The rounded table `B_10(n) = Bq10Table n` on `1 ≤ n ≤ 12`. -/
theorem Bq10_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    Bq 10 n = Bq10Table n := by
  have hrange : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- n = 1
    change Paper6Corrected.Bq 10 1 = Bq10Table 1
    rw [Paper6Corrected.Bq_one 10 (by norm_num)]
    rfl
  · -- n = 2, minimizer k = 6
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 2 6 (-12) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 3, minimizer k = 7
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 3 7 (-81) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 4, minimizer k = 7
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 4 7 (-312) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 5, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 5 8 (-940) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 6, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 6 8 (-2502) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 7, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 7 8 (-5908) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 8, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 8 8 (-12742) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 9, minimizer k = 8
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 9 8 (-25578) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 10, minimizer k = 9
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 10 9 (-48520) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 11, minimizer k = 9
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 11 9 (-92257) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]
  · -- n = 12, minimizer k = 9
    rw [Bq10Table]
    apply Bq_eq_of_min' 10 12 9 (-167816) (by norm_num) (by norm_num) (by norm_num)
    · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-- The remaining depth-eleven value `B_11(12) = -352572` (from
`rem:q1112values`); the existing table covers `n ≤ 11`. -/
theorem Bq11_12 : Bq 11 12 = -352572 := by
  apply Bq_eq_of_min' 11 12 10 (-352572) (by norm_num) (by norm_num) (by norm_num)
  · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
  · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-- The remaining depth-twelve value `B_12(12) = -705288`. -/
theorem Bq12_12 : Bq 12 12 = -705288 := by
  apply Bq_eq_of_min' 12 12 11 (-705288) (by norm_num) (by norm_num) (by norm_num)
  · unfold Paper6Corrected.bTerm; norm_num [Nat.choose]
  · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-! ## Closed-form recurrence of `Phi_q` in `n` -/

/-- The `n`-succ recurrence of `Phi_q(n) = n^2 - C(n+q-2,q-1)`:
`Phi_q(n+1) - Phi_q(n) = 2n+1 - C(n+q-2,q-2)` for `q ≥ 4`. -/
lemma Phi_succ_n (q n : ℕ) (hq : 4 ≤ q) :
    Phi q (n + 1) = Phi q n + 2 * (n : ℤ) + 1 -
      (Nat.choose (n + q - 2) (q - 2) : ℤ) := by
  -- Unfold the local abbreviation and rewrite both values with the closed form.
  change FinalConditional.Phi q (n + 1) = FinalConditional.Phi q n +
    2 * (n : ℤ) + 1 - (Nat.choose (n + q - 2) (q - 2) : ℤ)
  rw [GeneralProfileBands.Phi_closed_form q (n + 1) hq,
    GeneralProfileBands.Phi_closed_form q n hq]
  -- Pascal's identity at the top binomial coefficient.
  have hpascal : Nat.choose (n + q - 1) (q - 1) =
      Nat.choose (n + q - 2) (q - 2) + Nat.choose (n + q - 2) (q - 1) := by
    have h := Nat.choose_succ_succ (n + q - 2) (q - 2)
    have harg : n + q - 2 + 1 = n + q - 1 := by omega
    have hk : q - 2 + 1 = q - 1 := by omega
    simpa [Nat.succ_eq_add_one, harg, hk] using h
  have hpZ : (Nat.choose (n + 1 + q - 2) (q - 1) : ℤ) =
      (Nat.choose (n + q - 2) (q - 2) : ℤ) +
        (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
    have harg : n + 1 + q - 2 = n + q - 1 := by omega
    rw [harg]
    exact_mod_cast hpascal
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [hpZ, hcast]
  ring

/-- For `q ≥ 4` and `n ≥ q`, `B_q(n) = Phi_q(n)` by `lem:criterion`. -/
lemma Bq_eq_Phi_of_ge (q n : ℕ) (hq : 4 ≤ q) (hn : q ≤ n) :
    Bq q n = Phi q n := by
  apply (Paper12.lem_criterion q n hq (by omega)).2
  exact Or.inr (Or.inr (Or.inr (Or.inr hn)))

/-- The same identity with the explicitly unfolded `Paper6Corrected.Bq`,
for rewriting inside the unfolded vertex expressions. -/
lemma Bq_raw_eq_Phi_of_ge (q n : ℕ) (hq : 4 ≤ q) (hn : q ≤ n) :
    Paper6Corrected.Bq q n = Phi q n :=
  Bq_eq_Phi_of_ge q n hq hn


/-! ## Binomial lower bounds for the top-layer scalar inequalities -/

/-- Elementary induction bound: `C(k+8,8) ≥ 3k-2` for every `k ≥ 1`. -/
lemma choose_k8_8_ge_linear (k : ℕ) (hk : 1 ≤ k) :
    (3 * (k : ℤ) - 2) ≤ (Nat.choose (k + 8) 8 : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      -- `C(9,8)=9 ≥ 1`.
      norm_num [Nat.choose]
  | succ k hk ih =>
      -- Pascal gives `C(k+9,8)=C(k+8,8)+C(k+8,7)`.
      have hpascal : Nat.choose (k + 1 + 8) 8 =
          Nat.choose (k + 8) 8 + Nat.choose (k + 8) 7 := by
        have h := Nat.choose_succ_succ (k + 8) 7
        have h' : Nat.choose (k + 1 + 8) 8 =
            Nat.choose (k + 8) 7 + Nat.choose (k + 8) 8 := by
          simpa [Nat.succ_eq_add_one, show k + 8 + 1 = k + 1 + 8 by omega] using h
        rw [h', add_comm]
      -- The increment `C(k+8,7)` is at least `3`.
      have h7 : (3 : ℤ) ≤ (Nat.choose (k + 8) 7 : ℤ) := by
        have hle : Nat.choose 9 7 ≤ Nat.choose (k + 8) 7 :=
          Nat.choose_le_choose 7 (by omega : 9 ≤ k + 8)
        have h9 : (3 : ℕ) ≤ Nat.choose 9 7 := by norm_num [Nat.choose]
        exact_mod_cast le_trans h9 hle
      rw [hpascal]
      push_cast at ih ⊢
      linarith

/-- Linear bound on `C(k+8,7)` for `k ≥ 10`. -/
lemma choose_k8_7_ge_linear (k : ℕ) (hk : 10 ≤ k) :
    (18 * (k : ℤ)) ≤ (Nat.choose (k + 8) 7 : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      -- `C(18,7)=31824 ≥ 180`.
      norm_num [Nat.choose]
  | succ k hk ih =>
      have hpascal : Nat.choose (k + 1 + 8) 7 =
          Nat.choose (k + 8) 7 + Nat.choose (k + 8) 6 := by
        have h := Nat.choose_succ_succ (k + 8) 6
        have h' : Nat.choose (k + 1 + 8) 7 =
            Nat.choose (k + 8) 6 + Nat.choose (k + 8) 7 := by
          simpa [Nat.succ_eq_add_one, show k + 8 + 1 = k + 1 + 8 by omega] using h
        rw [h', add_comm]
      have h6 : (18 : ℤ) ≤ (Nat.choose (k + 8) 6 : ℤ) := by
        have hle : Nat.choose 18 6 ≤ Nat.choose (k + 8) 6 :=
          Nat.choose_le_choose 6 (by omega : 18 ≤ k + 8)
        have h18 : (18 : ℕ) ≤ Nat.choose 18 6 := by norm_num [Nat.choose]
        exact_mod_cast le_trans h18 hle
      rw [hpascal]
      push_cast at ih ⊢
      linarith

/-- The quadratic binomial bounds at `k ≥ 10`:
`C(k+8,8) ≥ k^2 + 2k - 2` and `C(k+8,8) ≥ 9k^2 - 10k + 2`. -/
lemma choose_k8_8_ge_quadratic (k : ℕ) (hk : 10 ≤ k) :
    (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2 ≤ (Nat.choose (k + 8) 8 : ℤ) ∧
    9 * (k : ℤ) ^ 2 - 10 * (k : ℤ) + 2 ≤ (Nat.choose (k + 8) 8 : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      -- `C(18,8)=43758 ≥ 118` and `≥ 802`.
      constructor <;> norm_num [Nat.choose]
  | succ k hk ih =>
      have hpascal : Nat.choose (k + 1 + 8) 8 =
          Nat.choose (k + 8) 8 + Nat.choose (k + 8) 7 := by
        have h := Nat.choose_succ_succ (k + 8) 7
        have h' : Nat.choose (k + 1 + 8) 8 =
            Nat.choose (k + 8) 7 + Nat.choose (k + 8) 8 := by
          simpa [Nat.succ_eq_add_one, show k + 8 + 1 = k + 1 + 8 by omega] using h
        rw [h', add_comm]
      have hlin := choose_k8_7_ge_linear k hk
      rw [hpascal]
      push_cast at ih ⊢
      constructor <;> nlinarith [ih.1, ih.2, hlin]

/-- Monotonicity comparison: for `q ≥ 10` and `k ≤ n`,
`C(k+8,8) ≤ C(n+q-2,q-2)`. -/
lemma choose_ge_k8_8 (n q k : ℕ) (hq : 10 ≤ q) (hnk : k ≤ n) :
    Nat.choose (k + 8) 8 ≤ Nat.choose (n + q - 2) (q - 2) := by
  have h1 : Nat.choose (k + 8) 8 = Nat.choose (k + 8) k := by
    have h := Nat.choose_symm (n := k + 8) (k := k) (by omega : k ≤ k + 8)
    have hsub : k + 8 - k = 8 := by omega
    rw [hsub] at h
    exact h
  rw [h1]
  calc
    Nat.choose (k + 8) k ≤ Nat.choose (k + q - 2) k :=
      Nat.choose_le_choose k (by omega : k + 8 ≤ k + q - 2)
    _ = Nat.choose (k + q - 2) (q - 2) := by
      have h := Nat.choose_symm (n := k + q - 2) (k := q - 2) (by omega : q - 2 ≤ k + q - 2)
      have hsub : k + q - 2 - (q - 2) = k := by omega
      rw [hsub] at h
      exact h
    _ ≤ Nat.choose (n + q - 2) (q - 2) :=
      Nat.choose_le_choose (q - 2) (by omega : k + q - 2 ≤ n + q - 2)

/-! ## Difference formulas for the two vertex functions -/

/-- The first vertex deficit `G_2(q,k,s) = LB_2(k,s) - B_q(k+s)`. -/
def G2 (q k s : ℕ) : ℤ := Paper11.topLayerLB2 q k s - Bq q (k + s)

/-- The last-level vertex deficit `G_last(q,k,s) = LB_{q-2}(k,s) - B_q(k+s)`. -/
def GLast (q k s : ℕ) : ℤ := Paper11.topLayerLBlast q k s - Bq q (k + s)

/-- Exact increment of `G_2` in `s` once `k+s ≥ q`. -/
lemma G2_succ (q k s : ℕ) (hq : 4 ≤ q) (hn : q ≤ k + s) :
    G2 q k (s + 1) - G2 q k s =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + 2 - 3 * (k : ℤ) := by
  unfold G2 Paper11.topLayerLB2
  have harg : k + (s + 1) = k + s + 1 := by omega
  rw [harg]
  rw [Bq_eq_Phi_of_ge q (k + s) hq hn,
    Bq_eq_Phi_of_ge q (k + s + 1) hq (by omega)]
  rw [Phi_succ_n q (k + s) hq]
  push_cast
  ring

/-- Exact increment of `G_last` in `s` once `k+s ≥ q`. -/
lemma GLast_succ (q k s : ℕ) (hq : 4 ≤ q) (hn : q ≤ k + s) :
    GLast q k (s + 1) - GLast q k s =
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) + (k : ℤ) - 2 := by
  unfold GLast Paper11.topLayerLBlast
  have harg : k + (s + 1) = k + s + 1 := by omega
  rw [harg]
  rw [Bq_eq_Phi_of_ge q (k + s) hq hn,
    Bq_eq_Phi_of_ge q (k + s + 1) hq (by omega)]
  rw [Phi_succ_n q (k + s) hq]
  push_cast
  ring

/-- Nonnegativity of the `s`-increment of `G_2` for `q ≥ 10`, `k ≥ 1`,
`k+s ≥ q`. -/
lemma G2_succ_nonneg (q k s : ℕ) (hq : 10 ≤ q) (hk : 1 ≤ k) (hn : q ≤ k + s) :
    0 ≤ G2 q k (s + 1) - G2 q k s := by
  rw [G2_succ q k s (by omega) hn]
  have hC : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 (k + s) q k hq (by omega)
  have hlin := choose_k8_8_ge_linear k hk
  nlinarith

/-- Nonnegativity of the `s`-increment of `G_last` for `q ≥ 10`, `k ≥ 1`,
`k+s ≥ q`. -/
lemma GLast_succ_nonneg (q k s : ℕ) (hq : 10 ≤ q) (hk : 1 ≤ k) (hn : q ≤ k + s) :
    0 ≤ GLast q k (s + 1) - GLast q k s := by
  rw [GLast_succ q k s (by omega) hn]
  have hC : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + s + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 (k + s) q k hq (by omega)
  have hlin := choose_k8_8_ge_linear k hk
  nlinarith


/-! ## Finite base cases and the scalar top-layer inequality -/

/-- Combined `B_q(n)` table for `q ∈ {10,11,12}` and `n ≤ 12`. -/
def BqTable3 (q n : ℕ) : ℤ :=
  match q with
  | 10 => Bq10Table n
  | 11 => if n = 12 then -352572 else Paper11.LP.Bq11Table n
  | 12 => if n = 12 then -705288 else Paper11.LP.Bq12Table n
  | _ => 0

/-- `B_q(n) = BqTable3 q n` for `q ∈ {10,11,12}` and `1 ≤ n ≤ 12`. -/
lemma Bq_eq_table3 (q n : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    Bq q n = BqTable3 q n := by
  rcases hq with rfl | rfl | rfl
  · -- q = 10
    simp only [BqTable3]
    exact Bq10_eq_table hn1 hn12
  · -- q = 11
    by_cases hn : n = 12
    · subst n
      simp only [BqTable3, if_pos rfl]
      exact Bq11_12
    · have hn11 : n ≤ 11 := by omega
      simp only [BqTable3, if_neg hn]
      exact Paper11.LP.Bq11_eq_table hn1 hn11
  · -- q = 12
    by_cases hn : n = 12
    · subst n
      simp only [BqTable3, if_pos rfl]
      exact Bq12_12
    · have hn11 : n ≤ 11 := by omega
      simp only [BqTable3, if_neg hn]
      exact Paper11.LP.Bq12_eq_table hn1 hn11

/-- The combined table identity with `Paper6Corrected.Bq` unfolded. -/
lemma Bq_raw_eq_table3 (q n : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    Paper6Corrected.Bq q n = BqTable3 q n :=
  Bq_eq_table3 q n hq hn1 hn12

/-- The finite base case of `thm:toplayer`: for `q ∈ {10,11,12}`,
`k,s ≥ 1` and `k+s ≤ q`, the corrected bound is at most both vertex
values. -/
lemma finite_topLayer_le (q k s : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hsum : k + s ≤ q) :
    Bq q (k + s) ≤
      min (Paper11.topLayerLB2 q k s) (Paper11.topLayerLBlast q k s) := by
  have hn1 : 1 ≤ k + s := by omega
  have hn12 : k + s ≤ 12 := by omega
  have hk12 : k ≤ 12 := by omega
  rw [Bq_eq_table3 q (k + s) hq hn1 hn12]
  unfold Paper11.topLayerLB2 Paper11.topLayerLBlast
  rw [Bq_raw_eq_table3 q k hq hk hk12]
  have hs_bound : s ≤ q - 1 := by omega
  rcases hq with rfl | rfl | rfl
  · -- q = 10
    have hk10 : k ≤ 10 := by omega
    interval_cases k <;> interval_cases s <;>
      (norm_num [min_def, Paper11.topLayerLB2, Paper11.topLayerLBlast,
        BqTable3, Bq10Table] <;> try omega)
  · -- q = 11
    have hk11 : k ≤ 11 := by omega
    interval_cases k <;> interval_cases s <;>
      (norm_num [min_def, Paper11.topLayerLB2, Paper11.topLayerLBlast,
        BqTable3, Paper11.LP.Bq11Table] <;> try omega)
  · -- q = 12
    have hk12 : k ≤ 12 := by omega
    interval_cases k <;> interval_cases s <;>
      (norm_num [min_def, Paper11.topLayerLB2, Paper11.topLayerLBlast,
        BqTable3, Paper11.LP.Bq12Table] <;> try omega)

/-- Base case `s = 1` of `G_2` when `k ≥ q` and `q ∈ {10,11,12}`. -/
lemma G2_one_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hkq : q ≤ k) : 0 ≤ G2 q k 1 := by
  have hq4 : 4 ≤ q := by omega
  have hq10 : 10 ≤ q := by omega
  have hk10 : 10 ≤ k := by omega
  unfold G2 Paper11.topLayerLB2
  rw [Bq_raw_eq_Phi_of_ge q k hq4 (by omega)]
  rw [Bq_eq_Phi_of_ge q (k + 1) hq4 (by omega)]
  rw [Phi_succ_n q k hq4]
  have hC1 := (choose_k8_8_ge_quadratic k hk10).1
  have hC2 : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 k q k hq10 le_rfl
  have hC := le_trans hC1 hC2
  push_cast
  ring_nf
  linarith

/-- Base case `s = 1` of `G_last` when `k ≥ q` and `q ∈ {10,11,12}`. -/
lemma GLast_one_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hkq : q ≤ k) : 0 ≤ GLast q k 1 := by
  have hq4 : 4 ≤ q := by omega
  have hq10 : 10 ≤ q := by omega
  have hq12 : q ≤ 12 := by rcases hq with rfl | rfl | rfl <;> omega
  have hk10 : 10 ≤ k := by omega
  unfold GLast Paper11.topLayerLBlast
  rw [Bq_raw_eq_Phi_of_ge q k hq4 (by omega)]
  rw [Bq_eq_Phi_of_ge q (k + 1) hq4 (by omega)]
  rw [Phi_succ_n q k hq4]
  have hCquad := (choose_k8_8_ge_quadratic k hk10).2
  have hCmono : (Nat.choose (k + 8) 8 : ℤ) ≤
      (Nat.choose (k + q - 2) (q - 2) : ℤ) := by
    exact_mod_cast choose_ge_k8_8 k q k hq10 le_rfl
  have hC := le_trans hCquad hCmono
  -- Bound the `q`-dependent factor by its maximum `q=12`.
  have hqZ : (q : ℤ) ≤ 12 := by exact_mod_cast hq12
  have hkZ : (10 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk10
  have hfac : (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) ≤
      9 * (k : ℤ) ^ 2 - 9 * (k : ℤ) := by
    have hk0 : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
    have hq3 : (q : ℤ) - 3 ≤ 9 := by linarith
    have hmul : (k : ℤ) * ((q : ℤ) - 3) ≤ (k : ℤ) * 9 :=
      mul_le_mul_of_nonneg_left hq3 (by linarith)
    have hmul2 : ((k : ℤ) * ((q : ℤ) - 3)) * ((k : ℤ) - 1) ≤
        ((k : ℤ) * 9) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hmul hk0
    nlinarith
  push_cast
  ring_nf
  nlinarith

/-- Base case at `s = q - k` (so `k+s = q`) for `G_2`, from the finite
check. -/
lemma G2_at_q_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hkq : k < q) : 0 ≤ G2 q k (q - k) := by
  have hs : 1 ≤ q - k := by omega
  have hsum : k + (q - k) = q := by omega
  have hfin := finite_topLayer_le q k (q - k) hq hk hs (by omega)
  have hle : Bq q (k + (q - k)) ≤ Paper11.topLayerLB2 q k (q - k) :=
    le_trans hfin (min_le_left _ _)
  unfold G2
  linarith

/-- Base case at `s = q - k` for `G_last`, from the finite check. -/
lemma GLast_at_q_nonneg (q k : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hkq : k < q) : 0 ≤ GLast q k (q - k) := by
  have hs : 1 ≤ q - k := by omega
  have hfin := finite_topLayer_le q k (q - k) hq hk hs (by omega)
  have hle : Bq q (k + (q - k)) ≤ Paper11.topLayerLBlast q k (q - k) :=
    le_trans hfin (min_le_right _ _)
  unfold GLast
  linarith

/-- The scalar inequality proved by the finite check plus monotonicity:
for `q ∈ {10,11,12}` and `k,s ≥ 1`,
`B_q(k+s) ≤ min(LB_2(k,s), LB_{q-2}(k,s))`. -/
theorem topLayer_LB_ge_Bq (q k s : ℕ) (hq : q = 10 ∨ q = 11 ∨ q = 12)
    (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Bq q (k + s) ≤
      min (Paper11.topLayerLB2 q k s) (Paper11.topLayerLBlast q k s) := by
  have hq4 : 4 ≤ q := by omega
  have hq10 : 10 ≤ q := by omega
  by_cases hle : k + s ≤ q
  · exact finite_topLayer_le q k s hq hk hs hle
  · have hge : q ≤ k + s := by omega
    -- Prove `0 ≤ G2 q k s`; this is `LB_2(k,s) - B_q(k+s) ≥ 0`.
    have hG2 : 0 ≤ G2 q k s := by
      by_cases hkq : k < q
      · -- Start at `s0 = q - k`, where the finite base check applies.
        have hbase := G2_at_q_nonneg q k hq hk hkq
        have hs0 : q - k ≤ s := by omega
        have hmono : ∀ t, q - k ≤ t → 0 ≤ G2 q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := G2_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs0
      · -- Start at `s = 1`, using the quadratic binomial bound.
        have hkq' : q ≤ k := by omega
        have hbase := G2_one_nonneg q k hq hkq'
        have hmono : ∀ t, 1 ≤ t → 0 ≤ G2 q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := G2_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs
    -- Prove `0 ≤ GLast q k s`; this is `LB_{q-2}(k,s) - B_q(k+s) ≥ 0`.
    have hGl : 0 ≤ GLast q k s := by
      by_cases hkq : k < q
      · have hbase := GLast_at_q_nonneg q k hq hk hkq
        have hs0 : q - k ≤ s := by omega
        have hmono : ∀ t, q - k ≤ t → 0 ≤ GLast q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := GLast_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs0
      · have hkq' : q ≤ k := by omega
        have hbase := GLast_one_nonneg q k hq hkq'
        have hmono : ∀ t, 1 ≤ t → 0 ≤ GLast q k t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hbase
          | succ t ht ih =>
              have hstep := GLast_succ_nonneg q k t hq10 hk (by omega : q ≤ k + t)
              linarith
        exact hmono s hs
    have h1 : Bq q (k + s) ≤ Paper11.topLayerLB2 q k s := by
      unfold G2 at hG2; linarith
    have h2 : Bq q (k + s) ≤ Paper11.topLayerLBlast q k s := by
      unfold GLast at hGl; linarith
    exact le_min h1 h2


/-- **Theorem `thm:toplayer`**: for `q ∈ {10,11,12}`, if `S` has depth `q`
and `p_{q-1} > 0`, then `W_0(S) ≥ B_q(n)` where `n = |P ∩ L|`. -/
theorem thm_toplayer (S : NS) (hq : S.q = 10 ∨ S.q = 11 ∨ S.q = 12)
    (hs : 0 < S.p (S.q - 1)) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  -- The depth requirement for the top-layer packages.
  have hq4 : 4 ≤ S.q := by omega
  -- `k` is the low-primitive count and `s = p_{q-1}`.
  let k := (lowPrims S).card
  let s := S.p (S.q - 1)
  -- `k ≥ 1`: the multiplicity is always a low primitive.
  have hk : 1 ≤ k := by
    apply Finset.card_pos.mpr
    exact ⟨S.mult, mult_mem_lowPrims hq4⟩
  have hs1 : 1 ≤ s := Nat.succ_le_of_lt hs
  -- The profile sum is `k+s`.
  have hn : S.Pleft.card = k + s :=
    Pleft_card_eq_lowPrims_add_topPrims S hq4
  -- The scalar vertex inequality at `q ∈ {10,11,12}`.
  have hscalar : Bq S.q (k + s) ≤
      min (Paper11.topLayerLB2 S.q k s) (Paper11.topLayerLBlast S.q k s) :=
    topLayer_LB_ge_Bq S.q k s hq hk hs1
  -- The deletion/transfer reduction of Paper 11.
  have hmargin := Paper11.topLayer_margin_general S hq4 hs
  -- Combine them to get the stronger bound `W_0 - rho ≥ B_q(n)`.
  have hsub : Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
    rw [hn]
    exact le_trans hscalar hmargin
  -- `rho ≥ 0`, hence `W_0 ≥ B_q(n)`.
  have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  linarith

end

end Paper12
end NumericalSemigroup
