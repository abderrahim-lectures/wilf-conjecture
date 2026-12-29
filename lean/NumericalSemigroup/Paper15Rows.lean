import NumericalSemigroup.Paper15Formal
open scoped BigOperators
open Finset
namespace NumericalSemigroup
namespace Paper15
noncomputable section

/-- Rational polynomial form of a fifth binomial coefficient. -/
theorem cast_choose_five (n : ℕ) :
    (n.choose 5 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 3) * ((n : ℚ) - 4) / 120 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih, ConcentratedAudit.cast_choose_four]
      ring

lemma Phi_rat (q n : ℕ) :
    (Phi q n : ℚ) = (n : ℚ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℚ) := by
  unfold Phi Paper12.phi
  push_cast
  ring

lemma sigma5_phi_main (t : ℕ) (ht : 1 ≤ t) :
    Phi 5 (sigma5 t).n ≤ (sigma5 t).W0 0 := by
  have hQ : (Phi 5 (sigma5 t).n : ℚ) ≤ ((sigma5 t).W0 0 : ℚ) := by
    rw [Phi_rat, sigma5_n, sigma5_W0 t ht]
    norm_num [ConcentratedAudit.cast_choose_four]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma5_phi_trunc (t : ℕ) (ht : 1 ≤ t) :
    Phi 4 (sigma5 t).nT ≤ (sigma5 t).W0T 0 := by
  have hQ : (Phi 4 (sigma5 t).nT : ℚ) ≤ ((sigma5 t).W0T 0 : ℚ) := by
    rw [Phi_rat, sigma5_nT, sigma5_W0T t ht]
    norm_num [ConcentratedAudit.cast_choose_three]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_phi_main (t : ℕ) (ht : 1 ≤ t) :
    Phi 6 (sigma6 t).n ≤ (sigma6 t).W0 0 := by
  have hQ : (Phi 6 (sigma6 t).n : ℚ) ≤ ((sigma6 t).W0 0 : ℚ) := by
    rw [Phi_rat, sigma6_n, sigma6_W0 t ht]
    norm_num [cast_choose_five]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_phi_trunc (t : ℕ) (ht : 1 ≤ t) :
    Phi 5 (sigma6 t).nT ≤ (sigma6 t).W0T 0 := by
  have hQ : (Phi 5 (sigma6 t).nT : ℚ) ≤ ((sigma6 t).W0T 0 : ℚ) := by
    rw [Phi_rat, sigma6_nT, sigma6_W0T t ht]
    norm_num [ConcentratedAudit.cast_choose_four]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ


/-- Sign criteria for the exact top-layer interval at `p_q=ρ=0`. -/
lemma criterion_signs_of_W0T_pos (s : Sig) (hpq : s.pq = 0)
    (hp : s.p (s.q - 1) = 0) (hA0 : 1 ≤ s.A0) (hW0T : 0 < s.W0T 0)
    (hδ : 1 ≤ s.delta) (haq : 1 ≤ s.aq) (hH : 2 ≤ s.H) :
    s.pmin ≤ 0 ∧ 0 ≤ s.pmax ∧ s.B ≤ 0 ∧ 0 ≤ s.A - 1 := by
  have hB : s.B = s.B0 := by simp [Sig.B, hpq]
  have hpred : s.pPredT = s.aq := by simp [Sig.pPredT, hp, hpq]
  have hT : 0 < -s.B0 - (s.aq : ℤ) * (s.delta : ℤ) := by
    rw [Sig.W0T, hB, hpred] at hW0T
    simpa using hW0T
  have hprod0 : 0 ≤ (s.aq : ℤ) * (s.delta : ℤ) := by positivity
  have hB0 : s.B0 < 0 := by nlinarith
  have haq0 : (0 : ℤ) ≤ (s.aq : ℤ) := by positivity
  have hδZ : (1 : ℤ) ≤ (s.delta : ℤ) := by exact_mod_cast hδ
  have hprod_ge : (s.aq : ℤ) ≤ (s.aq : ℤ) * (s.delta : ℤ) := by
    simpa using mul_le_mul_of_nonneg_left hδZ haq0
  have hnum : s.B0 - ((s.H : ℤ) + (s.aq : ℤ)) + 1 ≤ 0 := by
    have hHZ : (2 : ℤ) ≤ (s.H : ℤ) := by exact_mod_cast hH
    have haqZ : (1 : ℤ) ≤ (s.aq : ℤ) := by exact_mod_cast haq
    nlinarith
  have hδ1 : (0 : ℤ) < (s.delta : ℤ) + 1 := by omega
  have hpmin : s.pmin ≤ 0 := by
    unfold Sig.pmin Paper9.pMinGen
    apply max_le (le_refl 0)
    apply (Paper9.ceilDiv_le_iff hδ1).2
    simpa [Paper9.m0, Sig.B0] using hnum
  have hHZ : (2 : ℤ) ≤ (s.H : ℤ) := by exact_mod_cast hH
  have hden1 : (0 : ℤ) < (s.H : ℤ) + (s.delta : ℤ) - 1 := by omega
  have hden2 : (0 : ℤ) < (s.H : ℤ) - 1 := by omega
  have hpmax : 0 ≤ s.pmax := by
    unfold Sig.pmax Paper9.pMaxGen
    change 0 ≤ min (Paper9.floorDiv (s.A0 - 1) ((s.H : ℤ) + (s.delta : ℤ) - 1))
      (Paper9.floorDiv (s.A0 - s.B0 - 1) ((s.H : ℤ) - 1))
    apply le_min
    · apply (Paper9.le_floorDiv_iff hden1).2
      simp only [mul_zero]
      omega
    · apply (Paper9.le_floorDiv_iff hden2).2
      simp only [mul_zero]
      omega
  refine ⟨hpmin, hpmax, ?_, ?_⟩
  · rw [hB]
    exact hB0.le
  · simp [Sig.A, hpq]
    omega

lemma sigma5_A0_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (sigma5 t).A0 := by
  have h := sigma5_W0 t ht
  rw [Sig.W0] at h
  have htZ : 1 ≤ (t : ℤ) := by exact_mod_cast ht
  simp only [Nat.cast_zero, zero_sub] at h
  nlinarith [show 0 < (t : ℤ) ^ 4 by positivity]

lemma sigma6_A0_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (sigma6 t).A0 := by
  have h := sigma6_W0 t ht
  rw [Sig.W0] at h
  have htZ : 1 ≤ (t : ℤ) := by exact_mod_cast ht
  simp only [Nat.cast_zero, zero_sub] at h
  nlinarith [show 0 < (t : ℤ) ^ 4 by positivity]

lemma sigma5_H_two (t : ℕ) (ht : 1 ≤ t) : 2 ≤ (sigma5 t).H := by
  rw [Sig.H, sigma5_n, sigma5_D0]
  unfold A5
  omega

lemma sigma6_H_two (t : ℕ) (ht : 1 ≤ t) : 2 ≤ (sigma6 t).H := by
  rw [Sig.H, sigma6_n, sigma6_D0]
  unfold A6
  omega

lemma sigma5_delta_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (sigma5 t).delta := by
  rw [sigma5_delta]
  unfold A5
  omega

lemma sigma6_delta_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (sigma6 t).delta := by
  rw [sigma6_delta]
  unfold A6
  omega

lemma sigma5_aq_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (sigma5 t).aq := by
  dsimp [sigma5, E5]
  omega

lemma sigma6_aq_pos (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (sigma6 t).aq := by
  dsimp [sigma6, E6]
  omega

lemma sigma5_criterion (t : ℕ) (ht : 1 ≤ t) :
    (sigma5 t).pmin ≤ 0 ∧ 0 ≤ (sigma5 t).pmax ∧
      (sigma5 t).B ≤ 0 ∧ 0 ≤ (sigma5 t).A - 1 :=
  criterion_signs_of_W0T_pos (sigma5 t) (by rfl) (by rfl)
    (sigma5_A0_pos t ht) (prop_formalq5T t ht).2.1
    (sigma5_delta_pos t ht) (sigma5_aq_pos t ht) (sigma5_H_two t ht)

lemma sigma6_criterion (t : ℕ) (ht : 1 ≤ t) :
    (sigma6 t).pmin ≤ 0 ∧ 0 ≤ (sigma6 t).pmax ∧
      (sigma6 t).B ≤ 0 ∧ 0 ≤ (sigma6 t).A - 1 :=
  criterion_signs_of_W0T_pos (sigma6 t) (by rfl) (by rfl)
    (sigma6_A0_pos t ht) (prop_formalq6T t ht)
    (sigma6_delta_pos t ht) (sigma6_aq_pos t ht) (sigma6_H_two t ht)


lemma sigma5_pairCap_two (t : ℕ) :
    (sigma5 t).pairCap 2 = Nat.choose (A5 t + 1) 2 := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma5, Finset.sum_Icc_succ_top]

lemma sigma5_pairCap_three (t : ℕ) :
    (sigma5 t).pairCap 3 = A5 t * B5 t := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma5, Finset.sum_Icc_succ_top]

lemma sigma5_pairCap_four (t : ℕ) :
    (sigma5 t).pairCap 4 = A5 t * C5 t + Nat.choose (B5 t + 1) 2 := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma5, Finset.sum_Icc_succ_top]

lemma sigma5_pairCap_five (t : ℕ) :
    (sigma5 t).pairCap 5 = A5 t * D5 t + B5 t * C5 t := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma5, Finset.sum_Icc_succ_top]

lemma sigma6_pairCap_two (t : ℕ) :
    (sigma6 t).pairCap 2 = Nat.choose (A6 t + 1) 2 := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_pairCap_three (t : ℕ) :
    (sigma6 t).pairCap 3 = A6 t * B6 t := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_pairCap_four (t : ℕ) :
    (sigma6 t).pairCap 4 = A6 t * C6 t + Nat.choose (B6 t + 1) 2 := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_pairCap_five (t : ℕ) :
    (sigma6 t).pairCap 5 = A6 t * D6 t + B6 t * C6 t := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_pairCap_six (t : ℕ) :
    (sigma6 t).pairCap 6 = A6 t * F6 t + B6 t * D6 t + Nat.choose (C6 t + 1) 2 := by
  norm_num [Sig.pairCap, Sig.pairPi, sigma6, Finset.sum_Icc_succ_top]


lemma sigma5_cap_two (t : ℕ) :
    (sigma5 t).cap 0 2 = min (sigma5 t).m (Nat.choose (A5 t + 1) 2) := by
  norm_num [Sig.cap, sigma5, sigma5_pairCap_two, Sig.pairCap, Sig.pairPi,
    Finset.sum_Icc_succ_top]

lemma sigma5_cap_three (t : ℕ) :
    (sigma5 t).cap 0 3 = min (sigma5 t).m (A5 t * B5 t) +
      min ((sigma5 t).m - 1) (Nat.choose (A5 t + 1) 2) := by
  norm_num [Sig.cap, sigma5_pairCap_two, sigma5_pairCap_three]

lemma sigma5_cap_four (t : ℕ) :
    (sigma5 t).cap 0 4 = min (sigma5 t).m (A5 t * C5 t + Nat.choose (B5 t + 1) 2) +
      min ((sigma5 t).m - 1) (A5 t * B5 t) := by
  norm_num [Sig.cap, sigma5_pairCap_three, sigma5_pairCap_four]

lemma sigma5_cap_five (t : ℕ) :
    (sigma5 t).cap 0 5 = min (sigma5 t).m (A5 t * D5 t + B5 t * C5 t) +
      min ((sigma5 t).m - 1) (A5 t * C5 t + Nat.choose (B5 t + 1) 2) := by
  norm_num [Sig.cap, sigma5_pairCap_four, sigma5_pairCap_five]

lemma sigma6_cap_two (t : ℕ) :
    (sigma6 t).cap 0 2 = min (sigma6 t).m (Nat.choose (A6 t + 1) 2) := by
  norm_num [Sig.cap, sigma6, sigma6_pairCap_two, Sig.pairCap, Sig.pairPi,
    Finset.sum_Icc_succ_top]

lemma sigma6_cap_three (t : ℕ) :
    (sigma6 t).cap 0 3 = min (sigma6 t).m (A6 t * B6 t) +
      min ((sigma6 t).m - 1) (Nat.choose (A6 t + 1) 2) := by
  norm_num [Sig.cap, sigma6_pairCap_two, sigma6_pairCap_three]

lemma sigma6_cap_four (t : ℕ) :
    (sigma6 t).cap 0 4 = min (sigma6 t).m (A6 t * C6 t + Nat.choose (B6 t + 1) 2) +
      min ((sigma6 t).m - 1) (A6 t * B6 t) := by
  norm_num [Sig.cap, sigma6_pairCap_three, sigma6_pairCap_four]

lemma sigma6_cap_five (t : ℕ) :
    (sigma6 t).cap 0 5 = min (sigma6 t).m (A6 t * D6 t + B6 t * C6 t) +
      min ((sigma6 t).m - 1) (A6 t * C6 t + Nat.choose (B6 t + 1) 2) := by
  norm_num [Sig.cap, sigma6_pairCap_four, sigma6_pairCap_five]

lemma sigma6_cap_six (t : ℕ) :
    (sigma6 t).cap 0 6 =
      min (sigma6 t).m (A6 t * F6 t + B6 t * D6 t + Nat.choose (C6 t + 1) 2) +
      min ((sigma6 t).m - 1) (A6 t * D6 t + B6 t * C6 t) := by
  norm_num [Sig.cap, sigma6_pairCap_five, sigma6_pairCap_six]


lemma sigma5_B_le_choose (t : ℕ) (ht : 1 ≤ t) :
    B5 t ≤ Nat.choose (A5 t + 1) 2 := by
  have hQ : (B5 t : ℚ) ≤ (Nat.choose (A5 t + 1) 2 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_two]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A5 B5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma5_C_le_AB (t : ℕ) (ht : 1 ≤ t) : C5 t ≤ A5 t * B5 t := by
  have hQ : (C5 t : ℚ) ≤ ((A5 t * B5 t : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A5 B5 C5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma5_D_le_AC (t : ℕ) (ht : 1 ≤ t) : D5 t ≤ A5 t * C5 t := by
  have hD : (D5 t : ℚ) = 2160000 * (t : ℚ) ^ 3 * (2500 * (t : ℚ) - 1) := by
    exact_mod_cast D5_cast t ht
  have hQ : (D5 t : ℚ) ≤ ((A5 t * C5 t : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [hD]
    unfold A5 C5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma5_E_le_m (t : ℕ) : E5 t ≤ (sigma5 t).m := by
  dsimp [sigma5]
  omega

lemma sigma5_pair_five_ge_m (t : ℕ) (ht : 1 ≤ t) :
    (sigma5 t).m ≤ A5 t * D5 t + B5 t * C5 t := by
  have hD : (D5 t : ℚ) = 2160000 * (t : ℚ) ^ 3 * (2500 * (t : ℚ) - 1) := by
    exact_mod_cast D5_cast t ht
  have hQ : (((sigma5 t).m : ℕ) : ℚ) ≤ ((A5 t * D5 t + B5 t * C5 t : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hD]
    dsimp [sigma5]
    unfold A5 B5 C5 H5 E5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_B_le_choose (t : ℕ) (ht : 1 ≤ t) :
    B6 t ≤ Nat.choose (A6 t + 1) 2 := by
  have hQ : (B6 t : ℚ) ≤ (Nat.choose (A6 t + 1) 2 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_two]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A6 B6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_C_le_AB (t : ℕ) (ht : 1 ≤ t) : C6 t ≤ A6 t * B6 t := by
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hQ : (C6 t : ℚ) ≤ ((A6 t * B6 t : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [hC]
    unfold A6 B6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_D_le_AC (t : ℕ) (ht : 1 ≤ t) : D6 t ≤ A6 t * C6 t := by
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hD : (D6 t : ℚ) = 466560000 * (t : ℚ) ^ 3 * (13500 * (t : ℚ) - 1) := by
    exact_mod_cast D6_cast t ht
  have hQ : (D6 t : ℚ) ≤ ((A6 t * C6 t : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hC, hD]
    unfold A6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_F_le_pair_five (t : ℕ) (ht : 1 ≤ t) :
    F6 t ≤ A6 t * D6 t + B6 t * C6 t := by
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hD : (D6 t : ℚ) = 466560000 * (t : ℚ) ^ 3 * (13500 * (t : ℚ) - 1) := by
    exact_mod_cast D6_cast t ht
  have hF : (F6 t : ℚ) = 1679616000000 * (t : ℚ) ^ 4 * (2400 * (t : ℚ) - 1) := by
    exact_mod_cast F6_cast t ht
  have hQ : (F6 t : ℚ) ≤ ((A6 t * D6 t + B6 t * C6 t : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hC, hD, hF]
    unfold A6 B6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_E_le_m (t : ℕ) : E6 t ≤ (sigma6 t).m := by
  dsimp [sigma6]
  omega

lemma sigma6_pair_six_ge_m (t : ℕ) (ht : 1 ≤ t) :
    (sigma6 t).m ≤ A6 t * F6 t + B6 t * D6 t + Nat.choose (C6 t + 1) 2 := by
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hD : (D6 t : ℚ) = 466560000 * (t : ℚ) ^ 3 * (13500 * (t : ℚ) - 1) := by
    exact_mod_cast D6_cast t ht
  have hF : (F6 t : ℚ) = 1679616000000 * (t : ℚ) ^ 4 * (2400 * (t : ℚ) - 1) := by
    exact_mod_cast F6_cast t ht
  have hQ : (((sigma6 t).m : ℕ) : ℚ) ≤
      ((A6 t * F6 t + B6 t * D6 t + Nat.choose (C6 t + 1) 2 : ℕ) : ℚ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [ConcentratedAudit.cast_choose_two]
    push_cast
    rw [hC, hD, hF]
    dsimp [sigma6]
    unfold A6 B6 H6 E6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ


lemma sigma5_B_le_m (t : ℕ) (ht : 1 ≤ t) : B5 t ≤ (sigma5 t).m := by
  have hH := H5_eq t ht
  dsimp [sigma5]
  omega

lemma sigma5_C_le_m (t : ℕ) (ht : 1 ≤ t) : C5 t ≤ (sigma5 t).m := by
  have hH := H5_eq t ht
  dsimp [sigma5]
  omega

lemma sigma5_D_le_m (t : ℕ) (ht : 1 ≤ t) : D5 t ≤ (sigma5 t).m := by
  have hH := H5_eq t ht
  dsimp [sigma5]
  omega

lemma sigma6_B_le_m (t : ℕ) (ht : 1 ≤ t) : B6 t ≤ (sigma6 t).m := by
  have hH := H6_eq t ht
  dsimp [sigma6]
  omega

lemma sigma6_C_le_m (t : ℕ) (ht : 1 ≤ t) : C6 t ≤ (sigma6 t).m := by
  have hH := H6_eq t ht
  dsimp [sigma6]
  omega

lemma sigma6_D_le_m (t : ℕ) (ht : 1 ≤ t) : D6 t ≤ (sigma6 t).m := by
  have hH := H6_eq t ht
  dsimp [sigma6]
  omega

lemma sigma6_F_le_m (t : ℕ) (ht : 1 ≤ t) : F6 t ≤ (sigma6 t).m := by
  have hH := H6_eq t ht
  dsimp [sigma6]
  omega

lemma sigma5_N5 (t : ℕ) (ht : 1 ≤ t) :
    (∀ j, 2 ≤ j → j ≤ (sigma5 t).q - 1 →
      (sigma5 t).a j - (sigma5 t).p j ≤ (sigma5 t).cap 0 j) ∧
    (sigma5 t).aq ≤ (sigma5 t).cap 0 (sigma5 t).q := by
  constructor
  · intro j hj2 hj
    have hj4 : j ≤ 4 := hj
    interval_cases j
    · change B5 t - 0 ≤ (sigma5 t).cap 0 2
      rw [Nat.sub_zero, sigma5_cap_two]
      exact le_min (sigma5_B_le_m t ht) (sigma5_B_le_choose t ht)
    · change C5 t - 0 ≤ (sigma5 t).cap 0 3
      rw [Nat.sub_zero, sigma5_cap_three]
      have h : C5 t ≤ min (sigma5 t).m (A5 t * B5 t) :=
        le_min (sigma5_C_le_m t ht) (sigma5_C_le_AB t ht)
      omega
    · change D5 t - 0 ≤ (sigma5 t).cap 0 4
      rw [Nat.sub_zero, sigma5_cap_four]
      have h : D5 t ≤ min (sigma5 t).m
          (A5 t * C5 t + Nat.choose (B5 t + 1) 2) :=
        le_min (sigma5_D_le_m t ht) ((sigma5_D_le_AC t ht).trans (by omega))
      omega
  · change E5 t ≤ (sigma5 t).cap 0 5
    rw [sigma5_cap_five]
    have hpair := sigma5_pair_five_ge_m t ht
    have hmin : min (sigma5 t).m (A5 t * D5 t + B5 t * C5 t) = (sigma5 t).m :=
      min_eq_left hpair
    rw [hmin]
    have hE := sigma5_E_le_m t
    omega

lemma sigma6_N5 (t : ℕ) (ht : 1 ≤ t) :
    (∀ j, 2 ≤ j → j ≤ (sigma6 t).q - 1 →
      (sigma6 t).a j - (sigma6 t).p j ≤ (sigma6 t).cap 0 j) ∧
    (sigma6 t).aq ≤ (sigma6 t).cap 0 (sigma6 t).q := by
  constructor
  · intro j hj2 hj
    have hj5 : j ≤ 5 := hj
    interval_cases j
    · change B6 t - 0 ≤ (sigma6 t).cap 0 2
      rw [Nat.sub_zero, sigma6_cap_two]
      exact le_min (sigma6_B_le_m t ht) (sigma6_B_le_choose t ht)
    · change C6 t - 0 ≤ (sigma6 t).cap 0 3
      rw [Nat.sub_zero, sigma6_cap_three]
      have h : C6 t ≤ min (sigma6 t).m (A6 t * B6 t) :=
        le_min (sigma6_C_le_m t ht) (sigma6_C_le_AB t ht)
      omega
    · change D6 t - 0 ≤ (sigma6 t).cap 0 4
      rw [Nat.sub_zero, sigma6_cap_four]
      have h : D6 t ≤ min (sigma6 t).m
          (A6 t * C6 t + Nat.choose (B6 t + 1) 2) :=
        le_min (sigma6_D_le_m t ht) ((sigma6_D_le_AC t ht).trans (by omega))
      omega
    · change F6 t - 0 ≤ (sigma6 t).cap 0 5
      rw [Nat.sub_zero, sigma6_cap_five]
      have h : F6 t ≤ min (sigma6 t).m (A6 t * D6 t + B6 t * C6 t) :=
        le_min (sigma6_F_le_m t ht) (sigma6_F_le_pair_five t ht)
      omega
  · change E6 t ≤ (sigma6 t).cap 0 6
    rw [sigma6_cap_six]
    have hpair := sigma6_pair_six_ge_m t ht
    have hmin : min (sigma6 t).m
        (A6 t * F6 t + B6 t * D6 t + Nat.choose (C6 t + 1) 2) = (sigma6 t).m :=
      min_eq_left hpair
    rw [hmin]
    have hE := sigma6_E_le_m t
    omega


/-- Rational polynomial form of a sixth binomial coefficient. -/
theorem cast_choose_six (n : ℕ) :
    (n.choose 6 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) / 720 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih, cast_choose_five]
      ring

lemma concWindowCard_diag (q A m j : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) (hjm : j ≤ m) :
    concWindowCard q m 0 A j j = m - j := by
  unfold concWindowCard
  dsimp
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]
  have hlo : max (((j : ℤ) - (j : ℤ)) * (m : ℤ)) (j : ℤ) = (j : ℤ) := by
    simp
  have hbound : (m : ℤ) ≤ (j : ℤ) * ((m - 1 : ℕ) : ℤ) + 1 := by
    have hjZ : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    rw [Nat.cast_sub hm]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (j : ℤ) - 1 by omega)
      (show (0 : ℤ) ≤ (m : ℤ) - 1 by omega)]
  have hhi : min (((j : ℤ) + 1 - (j : ℤ)) * (m : ℤ))
      ((j : ℤ) * ((m - 1 : ℕ) : ℤ) + 1) = (m : ℤ) := by
    have heq : ((j : ℤ) + 1 - (j : ℤ)) * (m : ℤ) = (m : ℤ) := by ring
    rw [heq]
    exact min_eq_left hbound
  rw [hlo, hhi, Int.card_Ico]
  exact Int.toNat_sub m j

lemma concSharpCap_ge_diag {q m A j : ℕ} (hj : 2 ≤ j) (hjq : j ≤ q)
    (hm : 1 ≤ m) (hjm : j ≤ m) :
    min (Nat.choose (A + j - 1) j) (m - j) ≤ concSharpCap q m 0 A j := by
  unfold concSharpCap
  have hmem : j ∈ Finset.Icc 2 q := Finset.mem_Icc.mpr ⟨hj, hjq⟩
  have h := Finset.single_le_sum
    (fun r (_hr : r ∈ Finset.Icc 2 q) =>
      Nat.zero_le (min (Nat.choose (A + r - 1) r) (concWindowCard q m 0 A j r))) hmem
  rw [concWindowCard_diag q A m j (by omega) hm hjm] at h
  exact h

lemma sigma5_C_le_choose_three (t : ℕ) (ht : 1 ≤ t) :
    C5 t ≤ Nat.choose (A5 t + 2) 3 := by
  have hQ : (C5 t : ℚ) ≤ (Nat.choose (A5 t + 2) 3 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_three]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A5 C5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma5_D_le_choose_four (t : ℕ) (ht : 1 ≤ t) :
    D5 t ≤ Nat.choose (A5 t + 3) 4 := by
  have hD : (D5 t : ℚ) = 2160000 * (t : ℚ) ^ 3 * (2500 * (t : ℚ) - 1) := by
    exact_mod_cast D5_cast t ht
  have hQ : (D5 t : ℚ) ≤ (Nat.choose (A5 t + 3) 4 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_four]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hD]
    unfold A5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma5_E_le_choose_five (t : ℕ) (ht : 1 ≤ t) :
    E5 t ≤ Nat.choose (A5 t + 4) 5 := by
  have hQ : (E5 t : ℚ) ≤ (Nat.choose (A5 t + 4) 5 : ℚ) := by
    rw [cast_choose_five]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A5 E5
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_C_le_choose_three (t : ℕ) (ht : 1 ≤ t) :
    C6 t ≤ Nat.choose (A6 t + 2) 3 := by
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hQ : (C6 t : ℚ) ≤ (Nat.choose (A6 t + 2) 3 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_three]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hC]
    unfold A6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_D_le_choose_four (t : ℕ) (ht : 1 ≤ t) :
    D6 t ≤ Nat.choose (A6 t + 3) 4 := by
  have hD : (D6 t : ℚ) = 466560000 * (t : ℚ) ^ 3 * (13500 * (t : ℚ) - 1) := by
    exact_mod_cast D6_cast t ht
  have hQ : (D6 t : ℚ) ≤ (Nat.choose (A6 t + 3) 4 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_four]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hD]
    unfold A6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_F_le_choose_five (t : ℕ) (ht : 1 ≤ t) :
    F6 t ≤ Nat.choose (A6 t + 4) 5 := by
  have hF : (F6 t : ℚ) = 1679616000000 * (t : ℚ) ^ 4 * (2400 * (t : ℚ) - 1) := by
    exact_mod_cast F6_cast t ht
  have hQ : (F6 t : ℚ) ≤ (Nat.choose (A6 t + 4) 5 : ℚ) := by
    rw [cast_choose_five]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    push_cast
    rw [hF]
    unfold A6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ

lemma sigma6_E_le_choose_six (t : ℕ) (ht : 1 ≤ t) :
    E6 t ≤ Nat.choose (A6 t + 5) 6 := by
  have hQ : (E6 t : ℚ) ≤ (Nat.choose (A6 t + 5) 6 : ℚ) := by
    rw [cast_choose_six]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold A6 E6
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  exact_mod_cast hQ


lemma sigma5_B_le_m_sub_two (t : ℕ) (ht : 1 ≤ t) : B5 t ≤ (sigma5 t).m - 2 := by
  have hH := H5_eq t ht
  have hA : 2 ≤ A5 t := by unfold A5; omega
  dsimp [sigma5]
  omega

lemma sigma5_C_le_m_sub_three (t : ℕ) (ht : 1 ≤ t) : C5 t ≤ (sigma5 t).m - 3 := by
  have hH := H5_eq t ht
  have hA : 3 ≤ A5 t := by unfold A5; omega
  dsimp [sigma5]
  omega

lemma sigma5_D_le_m_sub_four (t : ℕ) (ht : 1 ≤ t) : D5 t ≤ (sigma5 t).m - 4 := by
  have hH := H5_eq t ht
  have hA : 4 ≤ A5 t := by unfold A5; omega
  dsimp [sigma5]
  omega

lemma sigma5_E_le_m_sub_five (t : ℕ) (ht : 1 ≤ t) : E5 t ≤ (sigma5 t).m - 5 := by
  have hH := H5_eq t ht
  have hA : 5 ≤ A5 t := by unfold A5; omega
  dsimp [sigma5]
  omega

lemma sigma6_B_le_m_sub_two (t : ℕ) (ht : 1 ≤ t) : B6 t ≤ (sigma6 t).m - 2 := by
  have hH := H6_eq t ht
  have hA : 2 ≤ A6 t := by unfold A6; omega
  dsimp [sigma6]
  omega

lemma sigma6_C_le_m_sub_three (t : ℕ) (ht : 1 ≤ t) : C6 t ≤ (sigma6 t).m - 3 := by
  have hH := H6_eq t ht
  have hA : 3 ≤ A6 t := by unfold A6; omega
  dsimp [sigma6]
  omega

lemma sigma6_D_le_m_sub_four (t : ℕ) (ht : 1 ≤ t) : D6 t ≤ (sigma6 t).m - 4 := by
  have hH := H6_eq t ht
  have hA : 4 ≤ A6 t := by unfold A6; omega
  dsimp [sigma6]
  omega

lemma sigma6_F_le_m_sub_five (t : ℕ) (ht : 1 ≤ t) : F6 t ≤ (sigma6 t).m - 5 := by
  have hH := H6_eq t ht
  have hA : 5 ≤ A6 t := by unfold A6; omega
  dsimp [sigma6]
  omega

lemma sigma6_E_le_m_sub_six (t : ℕ) (ht : 1 ≤ t) : E6 t ≤ (sigma6 t).m - 6 := by
  have hH := H6_eq t ht
  have hA : 6 ≤ A6 t := by unfold A6; omega
  dsimp [sigma6]
  omega

lemma sigma5_sharp (t : ℕ) (ht : 1 ≤ t) : ConcSharpCapacityCheck (sigma5 t) 0 := by
  have hm20 := sigma5_m_ge t ht
  have hm1 : 1 ≤ (sigma5 t).m := by omega
  constructor
  · intro j hj2 hj
    have hj4 : j ≤ 4 := hj
    interval_cases j
    · change B5 t - 0 ≤ concSharpCap 5 (sigma5 t).m 0 (A5 t) 2
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma5_B_le_choose t ht)
        (sigma5_B_le_m_sub_two t ht))
      exact concSharpCap_ge_diag (q := 5) (m := (sigma5 t).m) (A := A5 t)
        (j := 2) (by omega) (by omega) hm1 (by omega)
    · change C5 t - 0 ≤ concSharpCap 5 (sigma5 t).m 0 (A5 t) 3
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma5_C_le_choose_three t ht)
        (sigma5_C_le_m_sub_three t ht))
      exact concSharpCap_ge_diag (q := 5) (m := (sigma5 t).m) (A := A5 t)
        (j := 3) (by omega) (by omega) hm1 (by omega)
    · change D5 t - 0 ≤ concSharpCap 5 (sigma5 t).m 0 (A5 t) 4
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma5_D_le_choose_four t ht)
        (sigma5_D_le_m_sub_four t ht))
      exact concSharpCap_ge_diag (q := 5) (m := (sigma5 t).m) (A := A5 t)
        (j := 4) (by omega) (by omega) hm1 (by omega)
  · change E5 t ≤ concSharpCap 5 (sigma5 t).m 0 (A5 t) 5
    apply le_trans (le_min (by simpa using sigma5_E_le_choose_five t ht)
      (sigma5_E_le_m_sub_five t ht))
    exact concSharpCap_ge_diag (q := 5) (m := (sigma5 t).m) (A := A5 t)
      (j := 5) (by omega) (by omega) hm1 (by omega)

lemma sigma6_sharp (t : ℕ) (ht : 1 ≤ t) : ConcSharpCapacityCheck (sigma6 t) 0 := by
  have hm20 := sigma6_m_ge t ht
  have hm1 : 1 ≤ (sigma6 t).m := by omega
  constructor
  · intro j hj2 hj
    have hj5 : j ≤ 5 := hj
    interval_cases j
    · change B6 t - 0 ≤ concSharpCap 6 (sigma6 t).m 0 (A6 t) 2
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma6_B_le_choose t ht)
        (sigma6_B_le_m_sub_two t ht))
      exact concSharpCap_ge_diag (q := 6) (m := (sigma6 t).m) (A := A6 t)
        (j := 2) (by omega) (by omega) hm1 (by omega)
    · change C6 t - 0 ≤ concSharpCap 6 (sigma6 t).m 0 (A6 t) 3
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma6_C_le_choose_three t ht)
        (sigma6_C_le_m_sub_three t ht))
      exact concSharpCap_ge_diag (q := 6) (m := (sigma6 t).m) (A := A6 t)
        (j := 3) (by omega) (by omega) hm1 (by omega)
    · change D6 t - 0 ≤ concSharpCap 6 (sigma6 t).m 0 (A6 t) 4
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma6_D_le_choose_four t ht)
        (sigma6_D_le_m_sub_four t ht))
      exact concSharpCap_ge_diag (q := 6) (m := (sigma6 t).m) (A := A6 t)
        (j := 4) (by omega) (by omega) hm1 (by omega)
    · change F6 t - 0 ≤ concSharpCap 6 (sigma6 t).m 0 (A6 t) 5
      rw [Nat.sub_zero]
      apply le_trans (le_min (by simpa using sigma6_F_le_choose_five t ht)
        (sigma6_F_le_m_sub_five t ht))
      exact concSharpCap_ge_diag (q := 6) (m := (sigma6 t).m) (A := A6 t)
        (j := 5) (by omega) (by omega) hm1 (by omega)
  · change E6 t ≤ concSharpCap 6 (sigma6 t).m 0 (A6 t) 6
    apply le_trans (le_min (by simpa using sigma6_E_le_choose_six t ht)
      (sigma6_E_le_m_sub_six t ht))
    exact concSharpCap_ge_diag (q := 6) (m := (sigma6 t).m) (A := A6 t)
      (j := 6) (by omega) (by omega) hm1 (by omega)


lemma sigma5_RowArith (t : ℕ) (ht : 1 ≤ t) : RowArith (L5 t) (sigma5 t) 0 := by
  unfold RowArith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 4 ≤ 5
    norm_num
  · intro i hi
    change ¬ (1 ≤ i ∧ i ≤ 4) at hi
    change (if i = 1 then A5 t else if i = 2 then B5 t else
      if i = 3 then C5 t else if i = 4 then D5 t else 0) = 0
    split_ifs with h1 h2 h3 h4 <;> simp_all
  · intro i hi
    rfl
  · intro i hi2 hi4
    exact Nat.zero_le _
  · exact sigma5_Lsum t ht
  · rw [sigma5_H t ht]
    rfl
  · rw [sigma5_n]
    rfl
  · rw [sigma5_n]
    unfold A5
    omega
  · exact sigma5_m_ge t ht
  · exact sigma5_embedding_bound t ht
  · have hm := sigma5_m_ge t ht
    omega
  · exact sigma5_aq_pos t ht
  · rw [sigma5_nT]
    unfold A5
    omega
  · exact sigma5_phi_main t ht
  · simpa [sigma5] using sigma5_phi_trunc t ht
  · exact (sigma5_criterion t ht).1
  · exact (sigma5_criterion t ht).2.1
  · norm_num
  · exact (sigma5_criterion t ht).2.2.1
  · exact (sigma5_criterion t ht).2.2.2
  · have hm := sigma5_m_ge t ht
    have hmZ : (20 : ℤ) ≤ ((sigma5 t).m : ℤ) := by exact_mod_cast hm
    omega
  · exact (sigma5_N5 t ht).1
  · exact (sigma5_N5 t ht).2

lemma sigma6_RowArith (t : ℕ) (ht : 1 ≤ t) : RowArith (L6 t) (sigma6 t) 0 := by
  unfold RowArith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 4 ≤ 6
    norm_num
  · intro i hi
    change ¬ (1 ≤ i ∧ i ≤ 5) at hi
    change (if i = 1 then A6 t else if i = 2 then B6 t else
      if i = 3 then C6 t else if i = 4 then D6 t else if i = 5 then F6 t else 0) = 0
    split_ifs with h1 h2 h3 h4 h5 <;> simp_all
  · intro i hi
    rfl
  · intro i hi2 hi5
    exact Nat.zero_le _
  · exact sigma6_Lsum t ht
  · rw [sigma6_H t ht]
    rfl
  · rw [sigma6_n]
    rfl
  · rw [sigma6_n]
    unfold A6
    omega
  · exact sigma6_m_ge t ht
  · exact sigma6_embedding_bound t ht
  · have hm := sigma6_m_ge t ht
    omega
  · exact sigma6_aq_pos t ht
  · rw [sigma6_nT]
    unfold A6
    omega
  · exact sigma6_phi_main t ht
  · simpa [sigma6] using sigma6_phi_trunc t ht
  · exact (sigma6_criterion t ht).1
  · exact (sigma6_criterion t ht).2.1
  · norm_num
  · exact (sigma6_criterion t ht).2.2.1
  · exact (sigma6_criterion t ht).2.2.2
  · have hm := sigma6_m_ge t ht
    have hmZ : (20 : ℤ) ≤ ((sigma6 t).m : ℤ) := by exact_mod_cast hm
    omega
  · exact (sigma6_N5 t ht).1
  · exact (sigma6_N5 t ht).2

/-- Unconditional `prop:formalq5`. -/
theorem prop_formalq5 (t : ℕ) (ht : 1 ≤ t) :
    20 ≤ (sigma5 t).m ∧ 3 * (sigma5 t).e < (sigma5 t).m ∧
      RowArith (L5 t) (sigma5 t) 0 ∧ ConcSharpCapacityCheck (sigma5 t) 0 :=
  ⟨sigma5_m_ge t ht, sigma5_embedding_bound t ht,
    sigma5_RowArith t ht, sigma5_sharp t ht⟩

/-- Unconditional `prop:formalq6`. -/
theorem prop_formalq6 (t : ℕ) (ht : 1 ≤ t) :
    20 ≤ (sigma6 t).m ∧ 3 * (sigma6 t).e < (sigma6 t).m ∧
      RowArith (L6 t) (sigma6 t) 0 ∧ ConcSharpCapacityCheck (sigma6 t) 0 :=
  ⟨sigma6_m_ge t ht, sigma6_embedding_bound t ht,
    sigma6_RowArith t ht, sigma6_sharp t ht⟩

end
end Paper15
end NumericalSemigroup
