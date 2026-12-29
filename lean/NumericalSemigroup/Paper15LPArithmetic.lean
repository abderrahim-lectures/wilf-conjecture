import NumericalSemigroup.Paper15LPFamily
/-!
# Paper 15: arithmetic of the LP family

This file proves the truncation sign and the exact-criterion interval for
`def:lpfamily` directly from binomial recurrences.
-/

open scoped BigOperators
open Finset
namespace NumericalSemigroup
namespace Paper15
noncomputable section

/-- The truncation Wilf number in the zero-remainder, zero-`p_q` case. -/
def lpWT (s : Sig) : ℤ := s.W0T 0 + (s.aq : ℤ) * (s.delta : ℤ)

lemma lpWT_eq_neg_B0_lpfamily (q A : ℕ) :
    lpWT (def_lpfamily q A) = -((def_lpfamily q A).B0) := by
  unfold lpWT Sig.W0T Sig.B
  rw [def_lpfamily_pPredT]
  simp [def_lpfamily, Sig.B0, Paper9.B0]

lemma lp4_phi3_pos {A : ℕ} (hA : 4 ≤ A) : 0 < Phi 3 (A + 1) := by
  unfold Phi Paper12.phi
  have hZZ : (Nat.choose (A + 2) 2 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) := by exact_mod_cast choose_A_add_two_two A
  norm_num
  rw [hZZ]
  have h2Z : (Nat.choose (A + 1) 2 : ℤ) * 2 = ((A : ℤ) + 1) * A := by
    exact_mod_cast choose_two_rec A
  have hAZ : (4 : ℤ) ≤ A := by exact_mod_cast hA
  push_cast at h2Z ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2] at h2Z ⊢
  nlinarith

lemma lp4_WT_pos {A : ℕ} (hA : 4 ≤ A) : 0 < lpWT (def_lpfamily 4 A) := by
  unfold lpWT
  rw [lp4_W0T, lp4_aq, lp4_delta]
  have hp := lp4_phi3_pos hA
  positivity

lemma lp5_WT_pos {A : ℕ} (hA : 4 ≤ A) : 0 < lpWT (def_lpfamily 5 A) := by
  unfold lpWT
  rw [lp5_W0T, lp5_aq, lp5_delta]
  unfold Phi Paper12.phi
  have hZZ : (Nat.choose (A + 3) 3 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) := by
    exact_mod_cast choose_A_add_three_three A
  norm_num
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
  have h4AZ := congrArg (fun z : ℤ => (A : ℤ) * z) h4Z
  have hAZ : (4 : ℤ) ≤ A := by exact_mod_cast hA
  have h24 : (0 : ℤ) ≤ (Nat.choose (A + 1) 2 : ℤ) * (Nat.choose (A + 3) 4 : ℤ) := by
    positivity
  push_cast at h2Z h3Z h4AZ h24 ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3] at h2Z h3Z h4AZ h24 ⊢
  nlinarith [sq_nonneg (A : ℤ)]

lemma lp6_WT_pos {A : ℕ} (hA : 4 ≤ A) : 0 < lpWT (def_lpfamily 6 A) := by
  unfold lpWT
  rw [lp6_W0T, lp6_aq, lp6_delta]
  unfold Phi Paper12.phi
  have hZZ : (Nat.choose (A + 4) 4 : ℤ) = (A : ℤ) + 1 +
      (Nat.choose (A + 1) 2 : ℤ) + (Nat.choose (A + 2) 3 : ℤ) +
      (Nat.choose (A + 3) 4 : ℤ) := by
    exact_mod_cast choose_A_add_four_four A
  norm_num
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
  have h5Z : (Nat.choose (A + 4) 5 : ℤ) * 5 =
      ((A : ℤ) + 1 + (Nat.choose (A + 1) 2 : ℤ) +
        (Nat.choose (A + 2) 3 : ℤ) + (Nat.choose (A + 3) 4 : ℤ)) * A := by
    exact_mod_cast choose_five_rec A
  have h4AZ := congrArg (fun z : ℤ => (A : ℤ) * z) h4Z
  have h5AZ := congrArg (fun z : ℤ => (A : ℤ) * z) h5Z
  have hAZ : (4 : ℤ) ≤ A := by exact_mod_cast hA
  have h35 : (0 : ℤ) ≤ (Nat.choose (A + 1) 2 : ℤ) * (Nat.choose (A + 4) 5 : ℤ) := by
    positivity
  have h45 : (0 : ℤ) ≤ (Nat.choose (A + 2) 3 : ℤ) * (Nat.choose (A + 4) 5 : ℤ) := by
    positivity
  push_cast at h2Z h3Z h4AZ h5AZ h35 h45 ⊢
  simp only [Nat.add_comm A 1, Nat.add_comm A 2, Nat.add_comm A 3,
    Nat.add_comm A 4] at h2Z h3Z h4AZ h5AZ h35 h45 ⊢
  nlinarith [sq_nonneg (A : ℤ)]


lemma lp4_m (A : ℕ) : (def_lpfamily 4 A).m =
    1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 := by
  rw [def_lpfamily_m (by omega : 2 ≤ 4), lp4_H, lp4_aq]
lemma lp5_m (A : ℕ) : (def_lpfamily 5 A).m =
    1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 + Nat.choose (A + 3) 4 := by
  rw [def_lpfamily_m (by omega : 2 ≤ 5), lp5_H, lp5_aq]
lemma lp6_m (A : ℕ) : (def_lpfamily 6 A).m =
    1 + A + Nat.choose (A + 1) 2 + Nat.choose (A + 2) 3 +
      Nat.choose (A + 3) 4 + Nat.choose (A + 4) 5 := by
  rw [def_lpfamily_m (by omega : 2 ≤ 6), lp6_H, lp6_aq]

lemma lp4_m_bounds {A : ℕ} (hA : 4 ≤ A) :
    20 ≤ (def_lpfamily 4 A).m ∧ 3 * (A + 1) < (def_lpfamily 4 A).m := by
  rw [lp4_m]
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  constructor <;> nlinarith

lemma lp5_m_bounds {A : ℕ} (hA : 4 ≤ A) :
    20 ≤ (def_lpfamily 5 A).m ∧ 3 * (A + 1) < (def_lpfamily 5 A).m := by
  rw [lp5_m]
  have h := lp4_m_bounds hA
  rw [lp4_m] at h
  constructor <;> omega

lemma lp6_m_bounds {A : ℕ} (hA : 4 ≤ A) :
    20 ≤ (def_lpfamily 6 A).m ∧ 3 * (A + 1) < (def_lpfamily 6 A).m := by
  rw [lp6_m]
  have h := lp4_m_bounds hA
  rw [lp4_m] at h
  constructor <;> omega

lemma lp4_exact_signs {A : ℕ} (hA : 4 ≤ A) :
    2 ≤ (def_lpfamily 4 A).H ∧ 1 ≤ (def_lpfamily 4 A).A0 ∧
      (def_lpfamily 4 A).B0 ≤ 0 := by
  have hH : 2 ≤ (def_lpfamily 4 A).H := by
    rw [lp4_H]
    omega
  have hW : (def_lpfamily 4 A).W0 0 < 0 := by
    rw [lp4_W0]
    exact lp4_phi_neg hA
  have hA0 : 1 ≤ (def_lpfamily 4 A).A0 := by
    unfold Sig.W0 at hW
    norm_num at hW
    omega
  have hB : (def_lpfamily 4 A).B0 ≤ 0 := by
    have h := lp4_WT_pos hA
    rw [lpWT_eq_neg_B0_lpfamily] at h
    linarith
  exact ⟨hH, hA0, hB⟩

lemma lp5_exact_signs {A : ℕ} (hA : 4 ≤ A) :
    2 ≤ (def_lpfamily 5 A).H ∧ 1 ≤ (def_lpfamily 5 A).A0 ∧
      (def_lpfamily 5 A).B0 ≤ 0 := by
  have hH : 2 ≤ (def_lpfamily 5 A).H := by
    rw [lp5_H]
    omega
  have hW : (def_lpfamily 5 A).W0 0 < 0 := by
    rw [lp5_W0]
    exact lp5_phi_neg hA
  have hA0 : 1 ≤ (def_lpfamily 5 A).A0 := by
    unfold Sig.W0 at hW
    norm_num at hW
    omega
  have hB : (def_lpfamily 5 A).B0 ≤ 0 := by
    have h := lp5_WT_pos hA
    rw [lpWT_eq_neg_B0_lpfamily] at h
    linarith
  exact ⟨hH, hA0, hB⟩

lemma lp6_exact_signs {A : ℕ} (hA : 4 ≤ A) :
    2 ≤ (def_lpfamily 6 A).H ∧ 1 ≤ (def_lpfamily 6 A).A0 ∧
      (def_lpfamily 6 A).B0 ≤ 0 := by
  have hH : 2 ≤ (def_lpfamily 6 A).H := by
    rw [lp6_H]
    omega
  have hW : (def_lpfamily 6 A).W0 0 < 0 := by
    rw [lp6_W0]
    exact lp6_phi_neg hA
  have hA0 : 1 ≤ (def_lpfamily 6 A).A0 := by
    unfold Sig.W0 at hW
    norm_num at hW
    omega
  have hB : (def_lpfamily 6 A).B0 ≤ 0 := by
    have h := lp6_WT_pos hA
    rw [lpWT_eq_neg_B0_lpfamily] at h
    linarith
  exact ⟨hH, hA0, hB⟩

lemma lp_pmin_eq_zero {q A : ℕ}
    (hH : 2 ≤ (def_lpfamily q A).H) (hB : (def_lpfamily q A).B0 ≤ 0) :
    (def_lpfamily q A).pmin = 0 := by
  unfold Sig.pmin Paper9.pMinGen
  have hd : (0 : ℤ) < (def_lpfamily q A).delta + 1 := by positivity
  have hm0 : (1 : ℤ) ≤ Paper9.m0 (def_lpfamily q A).H (def_lpfamily q A).aq := by
    unfold Paper9.m0
    have hH' : (2 : ℤ) ≤ (def_lpfamily q A).H := by exact_mod_cast hH
    have haq : (0 : ℤ) ≤ (def_lpfamily q A).aq := by positivity
    linarith
  have hc : Paper9.ceilDiv
      ((def_lpfamily q A).B0 - Paper9.m0 (def_lpfamily q A).H (def_lpfamily q A).aq + 1)
      ((def_lpfamily q A).delta + 1) ≤ 0 := by
    apply (Paper9.ceilDiv_le_iff hd).2
    simp only [mul_zero]
    linarith
  exact max_eq_left hc

lemma lp_pmax_nonneg {q A : ℕ}
    (hH : 2 ≤ (def_lpfamily q A).H) (hA0 : 1 ≤ (def_lpfamily q A).A0)
    (hB : (def_lpfamily q A).B0 ≤ 0) : 0 ≤ (def_lpfamily q A).pmax := by
  unfold Sig.A0 at hA0
  unfold Sig.B0 at hB
  unfold Sig.pmax Paper9.pMaxGen
  have hH' : (2 : ℤ) ≤ (def_lpfamily q A).H := by exact_mod_cast hH
  have hd1 : (0 : ℤ) < (def_lpfamily q A).H + (def_lpfamily q A).delta - 1 := by
    have hd : (0 : ℤ) ≤ (def_lpfamily q A).delta := by positivity
    linarith
  have hd2 : (0 : ℤ) < (def_lpfamily q A).H - 1 := by linarith
  apply le_min
  · apply (Paper9.le_floorDiv_iff hd1).2
    simp only [mul_zero]
    linarith
  · apply (Paper9.le_floorDiv_iff hd2).2
    simp only [mul_zero]
    linarith


/-- All non-capacity fields of `RowArith` for the LP family, with the two
capacity inequalities supplied separately. -/
theorem lp_rowArith_of_cap {q A : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6)
    (hA : 4 ≤ A)
    (hcap : ∀ t, 2 ≤ t → t ≤ q - 1 →
      (def_lpfamily q A).a t - (def_lpfamily q A).p t ≤ (def_lpfamily q A).cap 0 t)
    (hcapq : (def_lpfamily q A).aq ≤ (def_lpfamily q A).cap 0 q) :
    RowArith (def_lpfamily q A).Lsum (def_lpfamily q A) 0 := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  have hs : 2 ≤ (def_lpfamily q A).H ∧ 1 ≤ (def_lpfamily q A).A0 ∧
      (def_lpfamily q A).B0 ≤ 0 := by
    rcases hq with rfl | rfl | rfl
    · exact lp4_exact_signs hA
    · exact lp5_exact_signs hA
    · exact lp6_exact_signs hA
  have hm : 20 ≤ (def_lpfamily q A).m ∧ 3 * (A + 1) < (def_lpfamily q A).m := by
    rcases hq with rfl | rfl | rfl
    · exact lp4_m_bounds hA
    · exact lp5_m_bounds hA
    · exact lp6_m_bounds hA
  have hW : (def_lpfamily q A).W0 0 = Phi q (A + 1) := by
    rcases hq with rfl | rfl | rfl
    · exact lp4_W0 A
    · exact lp5_W0 A
    · exact lp6_W0 A
  have hWT : (def_lpfamily q A).W0T 0 = Phi (q - 1) (A + 1) := by
    rcases hq with rfl | rfl | rfl
    · exact lp4_W0T A
    · exact lp5_W0T A
    · exact lp6_W0T A
  have haq : 1 ≤ (def_lpfamily q A).aq := by
    rcases hq with rfl | rfl | rfl
    · rw [lp4_aq]
      exact Nat.choose_pos (by omega)
    · rw [lp5_aq]
      exact Nat.choose_pos (by omega)
    · rw [lp6_aq]
      exact Nat.choose_pos (by omega)
  have hpmin := lp_pmin_eq_zero hs.1 hs.2.2
  have hpmax := lp_pmax_nonneg hs.1 hs.2.1 hs.2.2
  unfold RowArith
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, haq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, hcapq⟩
  · rcases hq with rfl | rfl | rfl <;> simp [def_lpfamily]
  · intro i hi
    change lpLevel q A i = 0
    unfold lpLevel
    exact if_neg (fun hcond => hi (by simpa only [def_lpfamily_q] using hcond))
  · intro i hi
    rfl
  · intro i hi hiq
    simp [def_lpfamily]
  · exact def_lpfamily_m hq2
  · rw [def_lpfamily_e hq2, def_lpfamily_n hq2]
    rfl
  · rw [def_lpfamily_n hq2]
    omega
  · exact hm.1
  · rw [def_lpfamily_e hq2, def_lpfamily_n hq2]
    exact hm.2
  · exact Nat.zero_le _
  · rw [def_lpfamily_nT hq2]
    omega
  · rw [def_lpfamily_n hq2, hW, def_lpfamily_q]
  · rw [def_lpfamily_nT hq2, hWT, def_lpfamily_q]
    split_ifs with hq4
    · subst q
      exact (lp4_phi3_pos hA).le
    · exact le_rfl
  · rw [hpmin]
    rfl
  · exact hpmax
  · norm_num
  · have hB := hs.2.2
    simpa [Sig.B, def_lpfamily] using hB
  · have hA0 := hs.2.1
    simpa [Sig.A, def_lpfamily] using hA0
  · have hm20 : (20 : ℤ) ≤ (def_lpfamily q A).m := by exact_mod_cast hm.1
    norm_num
    linarith


lemma choose_three_le_mul {A : ℕ} (hA : 4 ≤ A) :
    Nat.choose (A + 2) 3 ≤ A * Nat.choose (A + 1) 2 := by
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  nlinarith

lemma choose_four_le_mul {A : ℕ} (hA : 4 ≤ A) :
    Nat.choose (A + 3) 4 ≤ A * Nat.choose (A + 2) 3 := by
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  have h4 := choose_four_rec A
  nlinarith

lemma choose_five_le_mul {A : ℕ} (hA : 4 ≤ A) :
    Nat.choose (A + 4) 5 ≤ A * Nat.choose (A + 3) 4 := by
  have h2 := choose_two_rec A
  have h3 := choose_three_rec A
  have h4 := choose_four_rec A
  have h5 := choose_five_rec A
  nlinarith

lemma lp_pairCap_two_lower (q A : ℕ) (hq : 2 ≤ q) :
    Nat.choose (A + 1) 2 ≤ (def_lpfamily q A).pairCap 2 := by
  unfold Sig.pairCap
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 (q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hout := Finset.single_le_sum
    (fun j hj => Nat.zero_le (∑ k ∈ Finset.Icc j (q - 1),
      if j + k = 2 then (def_lpfamily q A).pairPi j k else 0)) hmem
  refine le_trans ?_ hout
  have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (q - 1) := hmem
  have hin := Finset.single_le_sum
    (fun k hk => Nat.zero_le (if 1 + k = 2 then (def_lpfamily q A).pairPi 1 k else 0)) hmem1
  have hq1 : 1 ≤ q - 1 := by omega
  simpa [Sig.pairPi, def_lpfamily, lpLevel, lpAlpha, hq, hq1] using hin

lemma lp_pairCap_pred_lower {q A s : ℕ} (hq : 4 ≤ q) (hs : 4 ≤ s) (hsq : s ≤ q) :
    A * lpAlpha A (s - 1) ≤ (def_lpfamily q A).pairCap s := by
  unfold Sig.pairCap
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 (q - 1) := by simp; omega
  have hout := Finset.single_le_sum
    (fun j hj => Nat.zero_le (∑ k ∈ Finset.Icc j (q - 1),
      if j + k = s then (def_lpfamily q A).pairPi j k else 0)) hmem
  refine le_trans ?_ hout
  have hkm : s - 1 ∈ Finset.Icc 1 (q - 1) := by simp; omega
  have hin := Finset.single_le_sum
    (fun k hk => Nat.zero_le (if 1 + k = s then (def_lpfamily q A).pairPi 1 k else 0)) hkm
  have hs1 : 1 + (s - 1) = s := by omega
  rw [hs1] at hin
  have hq1 : 1 ≤ q - 1 := by omega
  simpa [Sig.pairPi, def_lpfamily, lpLevel, lpAlpha, hs, show s ≠ 3 by omega,
    show 1 ≠ s - 1 by omega, show s - 1 ≠ 1 by omega,
    show 1 ≤ s - 1 by omega, show s - 1 ≤ q - 1 by omega,
    hq1] using hin

lemma lp_alpha_le_m {q A s : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6)
    (hs : 3 ≤ s) (hsq : s ≤ q) : lpAlpha A s ≤ (def_lpfamily q A).m := by
  by_cases hsqq : s = q
  · subst s
    rw [def_lpfamily_m (by rcases hq with rfl | rfl | rfl <;> omega), def_lpfamily_aq]
    omega
  · have hsle : s ≤ q - 1 := by omega
    have hmem : s ∈ Finset.Icc 2 (q - 1) := by simp; omega
    have hsum : lpAlpha A s ≤ ∑ j ∈ Finset.Icc 2 (q - 1), lpAlpha A j :=
      Finset.single_le_sum (fun j hj => Nat.zero_le _) hmem
    rw [def_lpfamily_m (by rcases hq with rfl | rfl | rfl <;> omega),
      def_lpfamily_H (by rcases hq with rfl | rfl | rfl <;> omega)]
    unfold lpH
    omega

lemma lp_cap_three {q A : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6) :
    lpAlpha A 3 ≤ (def_lpfamily q A).cap 0 3 := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl | rfl <;> omega
  have hp := lp_pairCap_two_lower q A hq2
  have hm : lpAlpha A 3 ≤ (def_lpfamily q A).m - 0 - 1 := by
    have hmem : (3 : ℕ) ∈ Finset.Icc 2 (q - 1) := by
      simp only [Finset.mem_Icc]
      rcases hq with rfl | rfl | rfl <;> omega
    have hsum : lpAlpha A 3 ≤ ∑ j ∈ Finset.Icc 2 (q - 1), lpAlpha A j :=
      Finset.single_le_sum (fun j hj => Nat.zero_le _) hmem
    rw [def_lpfamily_m (by omega : 2 ≤ q), def_lpfamily_H hq2, def_lpfamily_aq]
    unfold lpH
    omega
  rw [lpAlpha_three] at hm
  have hmin : lpAlpha A 3 ≤ min ((def_lpfamily q A).m - 0 - 1)
      ((def_lpfamily q A).pairCap (3 - 1)) := by
    rw [show 3 - 1 = 2 by omega, lpAlpha_three]
    exact le_min hm hp
  unfold Sig.cap
  dsimp only
  omega

lemma lp_cap_succ {q A s : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6)
    (hA : 4 ≤ A) (hs : 4 ≤ s) (hsq : s ≤ q) :
    lpAlpha A s ≤ (def_lpfamily q A).cap 0 s := by
  have hratio : lpAlpha A s ≤ A * lpAlpha A (s - 1) := by
    have hs6 : s ≤ 6 := by rcases hq with rfl | rfl | rfl <;> omega
    have hsforms : s = 4 ∨ s = 5 ∨ s = 6 := by omega
    rcases hsforms with rfl | rfl | rfl
    · exact choose_three_le_mul hA
    · exact choose_four_le_mul hA
    · exact choose_five_le_mul hA
  have hp := lp_pairCap_pred_lower (q := q) (A := A) (s := s)
    (by rcases hq with rfl | rfl | rfl <;> omega) hs hsq
  have hm := lp_alpha_le_m (q := q) (A := A) (s := s) hq (by omega : 3 ≤ s) hsq
  have hmin : lpAlpha A s ≤ min (def_lpfamily q A).m ((def_lpfamily q A).pairCap s) :=
    le_min hm (hratio.trans hp)
  unfold Sig.cap
  dsimp only
  omega


lemma lp_cap_conditions {q A : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6)
    (hA : 4 ≤ A) :
    (∀ t, 2 ≤ t → t ≤ q - 1 →
      (def_lpfamily q A).a t - (def_lpfamily q A).p t ≤ (def_lpfamily q A).cap 0 t) ∧
      (def_lpfamily q A).aq ≤ (def_lpfamily q A).cap 0 q := by
  constructor
  · intro t ht2 htq
    by_cases ht : t = 2
    · subst t
      simp [def_lpfamily, lpLevel, lpAlpha]
    · have ht3 : 3 ≤ t := by omega
      have ha : (def_lpfamily q A).a t = lpAlpha A t := by
        simp [def_lpfamily, lpLevel, show 1 ≤ t by omega, htq]
      rw [ha]
      simp only [def_lpfamily, Nat.sub_zero]
      by_cases ht3eq : t = 3
      · subst t
        exact lp_cap_three hq
      · exact lp_cap_succ hq hA (by omega) (by omega)
  · change lpAlpha A q ≤ (def_lpfamily q A).cap 0 q
    exact lp_cap_succ hq hA (by rcases hq with rfl | rfl | rfl <;> omega) le_rfl

/-- The full `(N1)--(N5)`/criterion arithmetic for `def:lpfamily`. -/
theorem lp_rowArith {q A : ℕ} (hq : q = 4 ∨ q = 5 ∨ q = 6)
    (hA : 4 ≤ A) :
    RowArith (def_lpfamily q A).Lsum (def_lpfamily q A) 0 := by
  have hc := lp_cap_conditions hq hA
  exact lp_rowArith_of_cap hq hA hc.1 hc.2

end
end Paper15
end NumericalSemigroup
