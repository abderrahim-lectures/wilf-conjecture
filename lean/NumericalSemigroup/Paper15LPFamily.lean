import NumericalSemigroup.Paper15Wneg

/-!
# Paper 15, Section `sec:formal`: the LP family

This module defines the concentrated level-one signature of
`def:lpfamily`.  Arithmetic is kept in the naturals, as in `Paper15.Sig`;
Wilf numbers are integers.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The level counts before imposing the support condition.  For `j ≥ 3`
this is `C_{j-1} = choose (A+j-2) (j-1)` from `def:lpfamily`. -/
def lpAlpha (A j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then A else if j = 2 then 0
  else Nat.choose (A + j - 2) (j - 1)

/-- The supported level-count array of the LP family. -/
def lpLevel (q A j : ℕ) : ℕ :=
  if 1 ≤ j ∧ j ≤ q - 1 then lpAlpha A j else 0

/-- `H = ∑_{j=0}^{q-1} α_j`, written using the supported part and the two
initial counts. -/
def lpH (q A : ℕ) : ℕ :=
  A + 1 + ∑ j ∈ Finset.Icc 2 (q - 1), lpAlpha A j

/-- **Definition `def:lpfamily`.**  The remainder is zero and is therefore
not a field of `Sig`.  The primitive array stores `p₂,…,p_{q-1}`, all zero;
`p₁=A+1` is instead encoded by `Sig.n = α₁+1`. -/
def def_lpfamily (q A : ℕ) : Sig where
  q := q
  a := lpLevel q A
  p := fun _ => 0
  aq := lpAlpha A q
  pq := 0
  m := lpH q A + lpAlpha A q
  e := A + 1

/-- The paper's remainder for `def_lpfamily`. -/
def lpFamilyRho : ℕ := 0

lemma lpAlpha_zero (A : ℕ) : lpAlpha A 0 = 1 := by simp [lpAlpha]
lemma lpAlpha_one (A : ℕ) : lpAlpha A 1 = A := by simp [lpAlpha]
lemma lpAlpha_two (A : ℕ) : lpAlpha A 2 = 0 := by simp [lpAlpha]
lemma lpAlpha_three (A : ℕ) : lpAlpha A 3 = Nat.choose (A + 1) 2 := by
  norm_num [lpAlpha]
lemma lpAlpha_succ_succ_succ (A r : ℕ) :
    lpAlpha A (r + 3) = Nat.choose (A + r + 1) (r + 2) := by
  unfold lpAlpha
  simp only [show r + 3 ≠ 0 by omega, if_false, show r + 3 ≠ 1 by omega,
    show r + 3 ≠ 2 by omega]
  congr 2 <;> omega

lemma def_lpfamily_q (q A : ℕ) : (def_lpfamily q A).q = q := rfl
lemma def_lpfamily_pq (q A : ℕ) : (def_lpfamily q A).pq = 0 := rfl
lemma def_lpfamily_aq (q A : ℕ) :
    (def_lpfamily q A).aq = lpAlpha A q := rfl

lemma def_lpfamily_n {q A : ℕ} (hq : 2 ≤ q) :
    (def_lpfamily q A).n = A + 1 := by
  change lpLevel q A 1 + 1 + ∑ i ∈ Finset.Icc 2 (q - 1), 0 = A + 1
  have hq1 : q - 1 ≠ 0 := by omega
  simp [lpLevel, lpAlpha, hq, hq1]

lemma def_lpfamily_D0 {q A : ℕ} :
    (def_lpfamily q A).D0 = ∑ j ∈ Finset.Icc 2 (q - 1), lpAlpha A j := by
  unfold Sig.D0 def_lpfamily
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  have hj0 : j ≠ 0 := by omega
  simp [lpLevel, hj'.1, hj'.2, hj0]

lemma def_lpfamily_H {q A : ℕ} (hq : 2 ≤ q) :
    (def_lpfamily q A).H = lpH q A := by
  unfold Sig.H lpH
  rw [def_lpfamily_n hq, def_lpfamily_D0]

lemma def_lpfamily_m {q A : ℕ} (hq : 2 ≤ q) :
    (def_lpfamily q A).m = (def_lpfamily q A).H + (def_lpfamily q A).aq := by
  change lpH q A + lpAlpha A q = (def_lpfamily q A).H + lpAlpha A q
  rw [def_lpfamily_H hq]

lemma def_lpfamily_e {q A : ℕ} (hq : 2 ≤ q) :
    (def_lpfamily q A).e = (def_lpfamily q A).n := by
  change A + 1 = (def_lpfamily q A).n
  rw [def_lpfamily_n hq]

lemma def_lpfamily_pPredT (q A : ℕ) :
    (def_lpfamily q A).pPredT = lpAlpha A q := by
  simp [Sig.pPredT, def_lpfamily]

lemma def_lpfamily_nT {q A : ℕ} (hq : 2 ≤ q) :
    (def_lpfamily q A).nT = A + 1 := by
  unfold Sig.nT
  rw [def_lpfamily_n hq]
  rfl


lemma lp4_D0 (A : ℕ) : (def_lpfamily 4 A).D0 = Nat.choose (A + 1) 2 := by
  norm_num [Sig.D0, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp4_delta (A : ℕ) : (def_lpfamily 4 A).delta = 2 * A := by
  norm_num [Sig.delta, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp4_Lsum (A : ℕ) :
    (def_lpfamily 4 A).Lsum = 4 + 3 * A + Nat.choose (A + 1) 2 := by
  norm_num [Sig.Lsum, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp4_H (A : ℕ) :
    (def_lpfamily 4 A).H = 1 + A + Nat.choose (A + 1) 2 := by
  rw [def_lpfamily_H (by omega : 2 ≤ 4)]
  norm_num [lpH, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp5_D0 (A : ℕ) : (def_lpfamily 5 A).D0 =
    Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  norm_num [Sig.D0, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp5_delta (A : ℕ) :
    (def_lpfamily 5 A).delta = 3 * A + Nat.choose (A + 1) 2 := by
  norm_num [Sig.delta, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp5_Lsum (A : ℕ) : (def_lpfamily 5 A).Lsum =
    5 + 4 * A + 2 * Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  norm_num [Sig.Lsum, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp5_H (A : ℕ) : (def_lpfamily 5 A).H =
    1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  rw [def_lpfamily_H (by omega : 2 ≤ 5)]
  norm_num [lpH, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp6_D0 (A : ℕ) : (def_lpfamily 6 A).D0 =
    Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 + Nat.choose (A + 3) 4 := by
  norm_num [Sig.D0, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp6_delta (A : ℕ) : (def_lpfamily 6 A).delta =
    4 * A + 2 * Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  norm_num [Sig.delta, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp6_Lsum (A : ℕ) : (def_lpfamily 6 A).Lsum =
    6 + 5 * A + 3 * Nat.choose (A + 1) 2 + 2 * Nat.choose (A + 2) 3 +
      Nat.choose (A + 3) 4 := by
  norm_num [Sig.Lsum, def_lpfamily, lpLevel, lpAlpha, Finset.sum_Icc_succ_top] <;> ring

lemma lp6_H (A : ℕ) : (def_lpfamily 6 A).H =
    1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 + Nat.choose (A + 3) 4 := by
  rw [def_lpfamily_H (by omega : 2 ≤ 6)]
  norm_num [lpH, lpAlpha, Finset.sum_Icc_succ_top] <;> ring


lemma lp4_aq (A : ℕ) : (def_lpfamily 4 A).aq = Nat.choose (A + 2) 3 := by
  norm_num [def_lpfamily, lpAlpha]
lemma lp5_aq (A : ℕ) : (def_lpfamily 5 A).aq = Nat.choose (A + 3) 4 := by
  norm_num [def_lpfamily, lpAlpha]
lemma lp6_aq (A : ℕ) : (def_lpfamily 6 A).aq = Nat.choose (A + 4) 5 := by
  norm_num [def_lpfamily, lpAlpha]

lemma choose_A_add_three_three (A : ℕ) :
    Nat.choose (A + 3) 3 = A + 1 + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  rw [show A + 3 = (A + 2).succ by omega, show 3 = (2).succ by omega,
    Nat.choose_succ_succ]
  rw [show A + 2 = (A + 1).succ by omega, show 2 = (1).succ by omega,
    Nat.choose_succ_succ, Nat.choose_one_right]

lemma choose_A_add_four_four (A : ℕ) :
    Nat.choose (A + 4) 4 = A + 1 + Nat.choose (A + 1) 2 +
      Nat.choose (A + 2) 3 + Nat.choose (A + 3) 4 := by
  rw [show A + 4 = (A + 3).succ by omega, show 4 = (3).succ by omega,
    Nat.choose_succ_succ, choose_A_add_three_three]

lemma choose_A_add_five_five (A : ℕ) :
    Nat.choose (A + 5) 5 = A + 1 + Nat.choose (A + 1) 2 +
      Nat.choose (A + 2) 3 + Nat.choose (A + 3) 4 + Nat.choose (A + 4) 5 := by
  rw [show A + 5 = (A + 4).succ by omega, show 5 = (4).succ by omega,
    Nat.choose_succ_succ, choose_A_add_four_four]

lemma choose_A_add_two_two (A : ℕ) :
    Nat.choose (A + 2) 2 = A + 1 + Nat.choose (A + 1) 2 := by
  rw [show A + 2 = (A + 1).succ by omega, show 2 = (1).succ by omega,
    Nat.choose_succ_succ, Nat.choose_one_right]

lemma choose_two_rec (A : ℕ) :
    Nat.choose (A + 1) 2 * 2 = (A + 1) * A := by
  simpa [Nat.choose_one_right] using Nat.choose_succ_right_eq (A + 1) 1

lemma choose_three_rec (A : ℕ) :
    Nat.choose (A + 2) 3 * 3 = (A + 1 + Nat.choose (A + 1) 2) * A := by
  have h := Nat.choose_succ_right_eq (A + 2) 2
  norm_num at h
  rw [choose_A_add_two_two] at h
  simpa using h

lemma choose_four_rec (A : ℕ) :
    Nat.choose (A + 3) 4 * 4 =
      (A + 1 + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3) * A := by
  have h := Nat.choose_succ_right_eq (A + 3) 3
  norm_num at h
  rw [choose_A_add_three_three] at h
  simpa using h

lemma choose_five_rec (A : ℕ) :
    Nat.choose (A + 4) 5 * 5 =
      (A + 1 + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 +
        Nat.choose (A + 3) 4) * A := by
  have h := Nat.choose_succ_right_eq (A + 4) 4
  norm_num at h
  rw [choose_A_add_four_four] at h
  simpa using h

lemma lp4_W0 (A : ℕ) :
    (def_lpfamily 4 A).W0 0 = Phi 4 (A + 1) := by
  unfold Sig.W0 Sig.A0 Paper9.A0 Phi Paper12.phi
  rw [def_lpfamily_n (by omega : 2 ≤ 4), lp4_D0, lp4_delta, lp4_aq]
  norm_num
  have hZ : (Nat.choose (A + 3) 3 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) := by
    exact_mod_cast choose_A_add_three_three A
  rw [hZ]
  simp only [def_lpfamily_q, Nat.add_comm A 1, Nat.add_comm A 2,
    Nat.add_comm A 3, Nat.add_comm A 4]
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have h3Z : (Nat.choose (A + 2) 3 : ℤ) * 3 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ)) * A := by
    exact_mod_cast choose_three_rec A
  push_cast at h2Z h3Z ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3,
    Nat.add_comm A 4] at h2Z h3Z ⊢
  nlinarith [h2Z, h3Z]

lemma lp5_W0 (A : ℕ) :
    (def_lpfamily 5 A).W0 0 = Phi 5 (A + 1) := by
  unfold Sig.W0 Sig.A0 Paper9.A0 Phi Paper12.phi
  rw [def_lpfamily_n (by omega : 2 ≤ 5), lp5_D0, lp5_delta, lp5_aq]
  norm_num
  have hZ : (Nat.choose (A + 4) 4 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) +
      (Nat.choose (A + 3) 4 : ℤ) := by
    exact_mod_cast choose_A_add_four_four A
  rw [hZ]
  simp only [def_lpfamily_q, Nat.add_comm A 1, Nat.add_comm A 2,
    Nat.add_comm A 3, Nat.add_comm A 4]
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have h3Z : (Nat.choose (A + 2) 3 : ℤ) * 3 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ)) * A := by
    exact_mod_cast choose_three_rec A
  have h4Z : (Nat.choose (A + 3) 4 : ℤ) * 4 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ) +
        (Nat.choose (A + 2) 3 : ℤ)) * A := by
    exact_mod_cast choose_four_rec A
  push_cast at h2Z h3Z h4Z ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3,
    Nat.add_comm A 4] at h2Z h3Z h4Z ⊢
  nlinarith [h2Z, h3Z, h4Z]

lemma lp6_W0 (A : ℕ) :
    (def_lpfamily 6 A).W0 0 = Phi 6 (A + 1) := by
  unfold Sig.W0 Sig.A0 Paper9.A0 Phi Paper12.phi
  rw [def_lpfamily_n (by omega : 2 ≤ 6), lp6_D0, lp6_delta, lp6_aq]
  norm_num
  have hZ : (Nat.choose (A + 5) 5 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) +
      (Nat.choose (A + 3) 4 : ℤ) + (Nat.choose (A + 4) 5 : ℤ) := by
    exact_mod_cast choose_A_add_five_five A
  rw [hZ]
  simp only [def_lpfamily_q, Nat.add_comm A 1, Nat.add_comm A 2,
    Nat.add_comm A 3, Nat.add_comm A 4]
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have h3Z : (Nat.choose (A + 2) 3 : ℤ) * 3 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ)) * A := by
    exact_mod_cast choose_three_rec A
  have h4Z : (Nat.choose (A + 3) 4 : ℤ) * 4 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ) +
        (Nat.choose (A + 2) 3 : ℤ)) * A := by
    exact_mod_cast choose_four_rec A
  have h5Z : (Nat.choose (A + 4) 5 : ℤ) * 5 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ) +
        (Nat.choose (A + 2) 3 : ℤ) + (Nat.choose (A + 3) 4 : ℤ)) * A := by
    exact_mod_cast choose_five_rec A
  push_cast at h2Z h3Z h4Z h5Z ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3,
    Nat.add_comm A 4] at h2Z h3Z h4Z h5Z ⊢
  nlinarith [h2Z, h3Z, h4Z, h5Z]


lemma lp4_W0T (A : ℕ) :
    (def_lpfamily 4 A).W0T 0 = Phi 3 (A + 1) := by
  unfold Sig.W0T Sig.B Sig.B0 Paper9.B0 Phi Paper12.phi
  rw [def_lpfamily_n (by omega : 2 ≤ 4), lp4_D0, lp4_delta, lp4_aq,
    def_lpfamily_pPredT]
  norm_num [def_lpfamily, lpAlpha]
  have hZ := choose_A_add_two_two A
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have hZZ : (Nat.choose (A + 2) 2 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) := by exact_mod_cast hZ
  rw [hZZ]
  push_cast at h2Z ⊢
  simp only [def_lpfamily_q, Nat.add_comm A 1, Nat.add_comm A 2] at h2Z ⊢
  nlinarith [h2Z]

lemma lp5_W0T (A : ℕ) :
    (def_lpfamily 5 A).W0T 0 = Phi 4 (A + 1) := by
  unfold Sig.W0T Sig.B Sig.B0 Paper9.B0 Phi Paper12.phi
  rw [def_lpfamily_n (by omega : 2 ≤ 5), lp5_D0, lp5_delta, lp5_aq,
    def_lpfamily_pPredT]
  norm_num [def_lpfamily, lpAlpha]
  have hZZ : (Nat.choose (A + 3) 3 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) := by
    exact_mod_cast choose_A_add_three_three A
  rw [hZZ]
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have h3Z : (Nat.choose (A + 2) 3 : ℤ) * 3 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ)) * A := by
    exact_mod_cast choose_three_rec A
  push_cast at h2Z h3Z ⊢
  simp only [def_lpfamily_q, Nat.add_comm A 1, Nat.add_comm A 2,
    Nat.add_comm A 3] at h2Z h3Z ⊢
  nlinarith [h2Z, h3Z]

lemma lp6_W0T (A : ℕ) :
    (def_lpfamily 6 A).W0T 0 = Phi 5 (A + 1) := by
  unfold Sig.W0T Sig.B Sig.B0 Paper9.B0 Phi Paper12.phi
  rw [def_lpfamily_n (by omega : 2 ≤ 6), lp6_D0, lp6_delta, lp6_aq,
    def_lpfamily_pPredT]
  norm_num [def_lpfamily, lpAlpha]
  have hZZ : (Nat.choose (A + 4) 4 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) +
      (Nat.choose (A + 3) 4 : ℤ) := by
    exact_mod_cast choose_A_add_four_four A
  rw [hZZ]
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have h3Z : (Nat.choose (A + 2) 3 : ℤ) * 3 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ)) * A := by
    exact_mod_cast choose_three_rec A
  have h4Z : (Nat.choose (A + 3) 4 : ℤ) * 4 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ) +
        (Nat.choose (A + 2) 3 : ℤ)) * A := by
    exact_mod_cast choose_four_rec A
  push_cast at h2Z h3Z h4Z ⊢
  simp only [def_lpfamily_q, Nat.add_comm A 1, Nat.add_comm A 2,
    Nat.add_comm A 3, Nat.add_comm A 4] at h2Z h3Z h4Z ⊢
  nlinarith [h2Z, h3Z, h4Z]

/-- The common negative part of `Φ₄`, `Φ₅` and `Φ₆` on the family. -/
lemma lp_phi_common_neg {A : ℕ} (hA : 4 ≤ A) :
    ((A : ℤ) + 1) ^ 2 < (A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ) +
      (Nat.choose (A + 2) 3 : ℤ) := by
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have h3Z : (Nat.choose (A + 2) 3 : ℤ) * 3 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ)) * A := by
    exact_mod_cast choose_three_rec A
  have hAZ : (4 : ℤ) ≤ A := by exact_mod_cast hA
  push_cast at h2Z h3Z ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2] at h2Z h3Z ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hAZ) (sq_nonneg (A : ℤ))]

lemma lp4_phi_neg {A : ℕ} (hA : 4 ≤ A) : Phi 4 (A + 1) < 0 := by
  unfold Phi Paper12.phi
  have hZZ : (Nat.choose (A + 3) 3 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) := by
    exact_mod_cast choose_A_add_three_three A
  norm_num
  rw [hZZ]
  push_cast
  have h := lp_phi_common_neg hA
  simp only [Nat.add_comm A 1, Nat.add_comm A 2] at h ⊢
  linarith

lemma lp5_phi_neg {A : ℕ} (hA : 4 ≤ A) : Phi 5 (A + 1) < 0 := by
  unfold Phi Paper12.phi
  have hZZ : (Nat.choose (A + 4) 4 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) +
      (Nat.choose (A + 3) 4 : ℤ) := by
    exact_mod_cast choose_A_add_four_four A
  norm_num
  rw [hZZ]
  push_cast
  have h := lp_phi_common_neg hA
  have h4 : (0 : ℤ) ≤ Nat.choose (A + 3) 4 := by positivity
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3] at h h4 ⊢
  linarith

lemma lp6_phi_neg {A : ℕ} (hA : 4 ≤ A) : Phi 6 (A + 1) < 0 := by
  unfold Phi Paper12.phi
  have hZZ : (Nat.choose (A + 5) 5 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) +
      (Nat.choose (A + 3) 4 : ℤ) + (Nat.choose (A + 4) 5 : ℤ) := by
    exact_mod_cast choose_A_add_five_five A
  norm_num
  rw [hZZ]
  push_cast
  have h := lp_phi_common_neg hA
  have h4 : (0 : ℤ) ≤ Nat.choose (A + 3) 4 := by positivity
  have h5 : (0 : ℤ) ≤ Nat.choose (A + 4) 5 := by positivity
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3,
    Nat.add_comm A 4] at h h4 h5 ⊢
  linarith

end
end Paper15
end NumericalSemigroup
