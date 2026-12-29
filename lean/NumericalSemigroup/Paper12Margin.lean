import NumericalSemigroup.Paper12Cap
import NumericalSemigroup.Paper12Profile
import NumericalSemigroup.Paper12AllQ
import NumericalSemigroup.Paper12Recalled

/-!
# Paper 12: closed-slack cap bridge and margin propagation
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12

noncomputable section

/-- The paper's closed-form slack, also meaningful at depth four. -/
noncomputable def profileSlackClosed (q n : ℕ) : ℤ :=
  (Paper12Recalled.PhiClosed q n - Bq q n) -
    (Paper12Recalled.PhiClosed (q - 1) n - Bq (q - 1) n)

/-- Full-range `lem:capdefect`, using the checked closed-form recurrence. -/
theorem lem_capdefect_closed (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) (hn : 2 ≤ S.Pleft.card)
    (J : ℕ) (hJ : 2 ≤ J)
    (hprefix : ∀ w, 1 ≤ w → w < J → Paper11.P_w S w ≤ S.Pleft.card - 1)
    (hprev : Bq (S.q - 1) S.Pleft.card ≤
      (GeneralTruncation.truncNS S hq).W0)
    (hcap : Paper11.LP.defectF S.q S.Pleft.card (gLam S) ≤
      (profileSlackClosed S.q S.Pleft.card : ℚ)) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  let T := GeneralTruncation.truncNS S hq
  have hsound := lem_capsound S hq hn J hJ hprefix
  have hR : -profileSlackClosed S.q S.Pleft.card ≤ GeneralTruncation.truncDefect S :=
    Paper11.LP.truncDefect_ge_neg_of_defectF_le S (profileSlackClosed S.q S.Pleft.card)
      hq hn hcap
  have hrec := (Paper12Recalled.lem_gaprec_closed S hq hplast).2
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTP : T.Pleft = S.Pleft := GeneralTruncation.truncNS_Pleft S hq hplast
  unfold Paper12Recalled.gapClosed at hrec
  change S.W0 - Paper12Recalled.PhiClosed S.q S.Pleft.card =
    T.W0 - Paper12Recalled.PhiClosed T.q T.Pleft.card +
      GeneralTruncation.truncDefect S at hrec
  rw [hTq, hTP] at hrec
  have hprev' : Bq (S.q - 1) S.Pleft.card ≤ T.W0 := hprev
  unfold profileSlackClosed at hR
  linarith

/-- Largest level with a positive profile entry, bounded by `q-1`. -/
noncomputable def maxSupport (S : NS) : ℕ :=
  Nat.findGreatest (fun j => 0 < S.p j) (S.q - 1)

lemma maxSupport_le (S : NS) : maxSupport S ≤ S.q - 1 := Nat.findGreatest_le _

lemma maxSupport_pos (S : NS) (hq : 2 ≤ S.q) : 0 < S.p (maxSupport S) := by
  unfold maxSupport
  exact Nat.findGreatest_spec (P := fun j => 0 < S.p j) (m := 1) (n := S.q - 1)
    (by omega) GeneralProfileBands.p_one_pos

lemma two_profile_le_card (S : NS) (hq : 2 ≤ S.q)
    {J : ℕ} (hJ2 : 2 ≤ J) (hJq : J ≤ S.q - 1) :
    S.p 1 + S.p J ≤ S.Pleft.card := by
  have hsub : insert J {1} ⊆ Finset.Icc 1 (S.q - 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨by omega, hJq⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := S.p) hsub
    (fun j _ _ => Nat.zero_le _)
  have hne : J ≠ 1 := by omega
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hs
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S hq]
  simpa [Nat.add_comm] using hs

lemma maxSupport_card_ge_two (S : NS) (hq : 2 ≤ S.q)
    {J : ℕ} (hJ2 : 2 ≤ J) (hJq : J ≤ S.q - 1) (hpJ : 0 < S.p J) :
    2 ≤ S.Pleft.card := by
  have htwo := two_profile_le_card S hq hJ2 hJq
  have hp1 := GeneralProfileBands.p_one_pos (S := S)
  omega

lemma maxSupport_ge_two_of_nonconcentrated (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0)
    (hnc : ¬ Paper6Corrected.IsConcentrated S) :
    2 ≤ maxSupport S := by
  have hex : ∃ j, 2 ≤ j ∧ j < S.q ∧ S.p j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hnc ((Paper6Corrected.isConcentrated_iff_profile S (by omega)).mpr h)
  obtain ⟨j, hj2, hjq, hpj⟩ := hex
  have hjlast : j ≠ S.q - 1 := by
    intro heq
    rw [heq] at hpj
    exact hpj hplast
  have hjle : j ≤ S.q - 1 := by omega
  have hjmax : j ≤ maxSupport S := Nat.le_findGreatest hjle (by omega)
  omega

lemma prefix_le_card_sub_one_of_lt_maxSupport (S : NS) (hq : 2 ≤ S.q)
    {J w : ℕ} (hJ2 : 2 ≤ J) (hJq : J ≤ S.q - 1)
    (hJdef : J = maxSupport S) (hw1 : 1 ≤ w) (hwJ : w < J) :
    Paper11.P_w S w ≤ S.Pleft.card - 1 := by
  have hpJ : 0 < S.p J := by rw [hJdef]; exact maxSupport_pos S hq
  have hwq : w ≤ S.q - 1 := by omega
  have hsub : insert J (Finset.Icc 1 w) ⊆ Finset.Icc 1 (S.q - 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_Icc] at hj
    rcases hj with rfl | hj
    · exact Finset.mem_Icc.mpr ⟨by omega, hJq⟩
    · exact Finset.mem_Icc.mpr ⟨hj.1, by omega⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := S.p) hsub
    (fun j _ _ => Nat.zero_le _)
  have hnot : J ∉ Finset.Icc 1 w := by simp; omega
  rw [Finset.sum_insert hnot] at hs
  have hPleft := GeneralProfileBands.Pleft_card_eq_sum_p S hq
  have hmin : min w (S.q - 1) = w := by omega
  unfold Paper11.P_w
  rw [hmin]
  rw [← hPleft] at hs
  omega

/-- Corrected bounds through depth twenty-two, the base input of margin
propagation. -/
def LowerDepthCorrectedBound : Prop :=
  ∀ q : ℕ, q ≤ 22 → CorrectedBoundAt q

lemma margin_base_bound (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) (hlower : LowerDepthCorrectedBound)
    (S : NS) (hq3 : 3 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {J : ℕ} (hJ2 : 2 ≤ J) (hJdef : J = maxSupport S)
    (hqbase : S.q = J + 1) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  have hpJ : 0 < S.p J := by rw [hJdef]; exact maxSupport_pos S (by omega)
  by_cases hq22 : S.q ≤ 22
  · exact hlower S.q hq22 S rfl (by omega)
  · have htop := thm_toplayerallq hfin hlarge S (by omega : 10 ≤ S.q)
      (by simpa [hqbase] using hpJ) hn
    linarith

lemma maxSupport_trunc (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) {J : ℕ}
    (hJdef : J = maxSupport S) (hJle : J ≤ S.q - 2) :
    maxSupport (GeneralTruncation.truncNS S hq) = J := by
  subst J
  let T := GeneralTruncation.truncNS S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hpS : 0 < S.p (maxSupport S) := maxSupport_pos S (by omega)
  have hpT : 0 < T.p (maxSupport T) := maxSupport_pos T (by omega)
  have hlow : maxSupport S ≤ maxSupport T := by
    apply Nat.le_findGreatest (P := fun j => 0 < T.p j) (m := maxSupport S)
    · rw [hTq]
      exact hJle
    · change 0 < T.p (maxSupport S)
      rw [show T.p (maxSupport S) = S.p (maxSupport S) from
        GeneralTruncation.truncNS_p_eq S hq hJle]
      exact hpS
  apply le_antisymm _ hlow
  by_contra hnot
  have hlt : maxSupport S < maxSupport T := by omega
  have hleT := maxSupport_le T
  rw [hTq] at hleT
  have hzero := Nat.findGreatest_is_greatest (P := fun j => 0 < S.p j)
    (n := S.q - 1) hlt (by omega)
  have hpT' : 0 < S.p (maxSupport T) := by
    have hle : maxSupport T ≤ S.q - 2 := by
      have := maxSupport_le T
      rw [hTq] at this
      omega
    rw [← GeneralTruncation.truncNS_p_eq S hq hle]
    exact hpT
  exact hzero hpT'

/-- The propagated margin `M(q,n,J)`. -/
noncomputable def marginValue (q n J : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc (J + 2) q,
    ((profileSlackClosed i n : ℚ) - chainCH i n J)

/-- One exact margin step at depth `q`. -/
theorem margin_step (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) (hn : 2 ≤ S.Pleft.card)
    {J : ℕ} (hJ2 : 2 ≤ J) (hJq : J ≤ S.q - 1)
    (hprefix : ∀ w, 1 ≤ w → w < J → Paper11.P_w S w ≤ S.Pleft.card - 1) :
    (((GeneralTruncation.truncNS S hq).W0 - Bq (S.q - 1) S.Pleft.card : ℤ) : ℚ) +
      ((profileSlackClosed S.q S.Pleft.card : ℚ) - chainCH S.q S.Pleft.card J) ≤
    ((S.W0 - Bq S.q S.Pleft.card : ℤ) : ℚ) := by
  let T := GeneralTruncation.truncNS S hq
  have hsound := lem_capsound S hq hn J hJ2 hprefix
  have hF := thm_chainbound_defect hq hn hJ2 hJq hsound (gLam_zero S S.q)
  have hid := Paper11.LP.truncDefect_cast_eq_neg_defectF S hq hn
  have hrec := (Paper12Recalled.lem_gaprec_closed S hq hplast).2
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTP : T.Pleft = S.Pleft := GeneralTruncation.truncNS_Pleft S hq hplast
  unfold Paper12Recalled.gapClosed at hrec
  change S.W0 - Paper12Recalled.PhiClosed S.q S.Pleft.card =
    T.W0 - Paper12Recalled.PhiClosed T.q T.Pleft.card +
      GeneralTruncation.truncDefect S at hrec
  rw [hTq, hTP] at hrec
  have hrecQ : ((S.W0 : ℤ) : ℚ) - Paper12Recalled.PhiClosed S.q S.Pleft.card =
      ((T.W0 : ℤ) : ℚ) - Paper12Recalled.PhiClosed (S.q - 1) S.Pleft.card +
        (GeneralTruncation.truncDefect S : ℚ) := by exact_mod_cast hrec
  unfold profileSlackClosed
  push_cast
  change _ ≤ ((S.W0 : ℚ) - (Bq S.q S.Pleft.card : ℚ))
  change ((T.W0 : ℚ) - (Bq (S.q - 1) S.Pleft.card : ℚ)) + _ ≤ _ 
  linarith

/-- Strong-induction form of `thm:margin`. -/
theorem thm_margin_aux (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) (hlower : LowerDepthCorrectedBound)
    (q : ℕ) (S : NS) (hq : S.q = q) (hq4 : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) (hn : 2 ≤ S.Pleft.card)
    {J : ℕ} (hJ2 : 2 ≤ J) (hJdef : J = maxSupport S) :
    marginValue q S.Pleft.card J ≤ ((S.W0 - Bq q S.Pleft.card : ℤ) : ℚ) := by
  induction q using Nat.strong_induction_on generalizing S with
  | ind q ih =>
    have hJq : J ≤ S.q - 1 := by rw [hJdef]; exact maxSupport_le S
    have hpJ : 0 < S.p J := by rw [hJdef]; exact maxSupport_pos S (by omega)
    have hqgt : J + 1 < q := by
      have hqge : J + 1 ≤ q := by omega
      by_contra hnot
      have hqe : q = J + 1 := by omega
      have hpzero : S.p J = 0 := by simpa [hq, hqe] using hplast
      exact (ne_of_gt hpJ) hpzero
    have hprefix : ∀ w, 1 ≤ w → w < J → Paper11.P_w S w ≤ S.Pleft.card - 1 := by
      intro w hw1 hwJ
      exact prefix_le_card_sub_one_of_lt_maxSupport S (by omega) hJ2 hJq hJdef hw1 hwJ
    have hstep := margin_step S hq4 hplast hn hJ2 hJq hprefix
    rw [hq] at hstep
    let T := GeneralTruncation.truncNS S hq4
    have hTq : T.q = q - 1 := by
      dsimp [T]
      rw [GeneralTruncation.truncNS_q S hq4, hq]
    have hTP : T.Pleft = S.Pleft := by
      dsimp [T]
      exact GeneralTruncation.truncNS_Pleft S hq4 hplast
    have hnT : 2 ≤ T.Pleft.card := by rwa [hTP]
    have hJT : maxSupport T = J := by
      apply maxSupport_trunc S hq4 hplast hJdef
      omega
    have hsplit : marginValue q S.Pleft.card J =
        marginValue (q - 1) S.Pleft.card J +
          ((profileSlackClosed q S.Pleft.card : ℚ) - chainCH q S.Pleft.card J) := by
      unfold marginValue
      have hs := Finset.sum_Icc_succ_top (a := J + 2) (b := q - 1)
        (by omega) (fun i => ((profileSlackClosed i S.Pleft.card : ℚ) -
          chainCH i S.Pleft.card J))
      have hqq : q - 1 + 1 = q := by omega
      rw [hqq] at hs
      exact hs
    by_cases hqfirst : q = J + 2
    · have hbase := margin_base_bound hfin hlarge hlower T (by omega) hnT
        hJ2 (by simpa [hJT]) (by omega)
      have hbaseQ : ((Bq (q - 1) S.Pleft.card : ℤ) : ℚ) ≤ ((T.W0 : ℤ) : ℚ) := by
        rw [hTq, hTP] at hbase
        exact_mod_cast hbase
      have hzero : marginValue (q - 1) S.Pleft.card J = 0 := by
        simp [marginValue, hqfirst]
      change marginValue q S.Pleft.card J ≤ ((S.W0 - Bq q S.Pleft.card : ℤ) : ℚ)
      rw [hsplit, hzero, zero_add]
      push_cast at hstep hbaseQ ⊢
      linarith
    · have hqmore : J + 2 < q := by omega
      have hpred : T.p (T.q - 1) = 0 := by
        have hgt : maxSupport S < q - 2 := by rw [← hJdef]; omega
        have hz := Nat.findGreatest_is_greatest (P := fun j => 0 < S.p j)
          (n := S.q - 1) (by simpa [maxSupport, hq] using hgt) (by omega)
        have heq : T.p (q - 2) = S.p (q - 2) := by
          dsimp [T]
          exact GeneralTruncation.truncNS_p_eq S hq4 (by omega)
        have hqe : T.q - 1 = q - 2 := by omega
        rw [hqe, heq]
        exact Nat.eq_zero_of_not_pos hz
      have hih := ih (q - 1) (by omega) T hTq (by omega) hpred hnT (by simpa [hJT])
      rw [hTP] at hih
      change marginValue q S.Pleft.card J ≤ ((S.W0 - Bq q S.Pleft.card : ℤ) : ℚ)
      rw [hsplit]
      push_cast at hstep hih ⊢
      linarith

/-- **Theorem `thm:margin`**, conditional on the explicit lower-depth and
small-`n` inputs used by its base case. -/
theorem thm_margin (hfin : TopLayerFiniteSmallNCheck)
    (hlarge : TopLayerLargeQSmallNBound) (hlower : LowerDepthCorrectedBound)
    (S : NS) (hq4 : 4 ≤ S.q) (hplast : S.p (S.q - 1) = 0)
    (hnc : ¬ Paper6Corrected.IsConcentrated S) :
    2 ≤ maxSupport S ∧
      marginValue S.q S.Pleft.card (maxSupport S) ≤
        ((S.W0 - Bq S.q S.Pleft.card : ℤ) : ℚ) := by
  have hJ2 := maxSupport_ge_two_of_nonconcentrated S hq4 hplast hnc
  have hJdef : maxSupport S = maxSupport S := rfl
  have hn : 2 ≤ S.Pleft.card := by
    exact maxSupport_card_ge_two S (by omega) hJ2 (maxSupport_le S)
      (maxSupport_pos S (by omega))
  exact ⟨hJ2, thm_margin_aux hfin hlarge hlower S.q S rfl hq4 hplast hn hJ2 hJdef⟩

end

end NumericalSemigroup.Paper12

#print axioms NumericalSemigroup.Paper12.lem_capdefect_closed
#print axioms NumericalSemigroup.Paper12.margin_base_bound
#print axioms NumericalSemigroup.Paper12.margin_step
#print axioms NumericalSemigroup.Paper12.thm_margin_aux
#print axioms NumericalSemigroup.Paper12.thm_margin
