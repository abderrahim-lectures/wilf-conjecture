import NumericalSemigroup.Paper12Cap
import NumericalSemigroup.Paper12Recalled
import NumericalSemigroup.Paper12Boolean

/-!
# Paper 12, `thm:margin`

The paper uses the closed formula for `Phi_q(n)` at every depth.  This is
important at the first truncation step, from depth four to depth three.
The existing `Paper12.Slack` agrees with that formula at depths at least
five; `paperSlack` below is the literal paper definition at every depth.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12Gap3

noncomputable section

/-- The paper's closed-form `Phi`, meaningful at every depth. -/
abbrev paperPhi (q n : ℕ) : ℤ := Paper12Recalled.PhiClosed q n

/-- `Slack_q(n)` with the paper's closed-form `Phi` at both depths. -/
def paperSlack (q n : ℕ) : ℤ :=
  (paperPhi q n - Paper12.Bq q n) -
    (paperPhi (q - 1) n - Paper12.Bq (q - 1) n)

/-- This is definitionally the closed-form slack already present in
`Paper12Boolean` (not the depth-three-incompatible `Paper12.Slack`). -/
lemma paperSlack_eq_boolSlack (q n : ℕ) : paperSlack q n = Paper12.slack q n := rfl

/-- The paper's exceptional depth-four slack formula. -/
lemma paperSlack_four {n : ℕ} (hn : 2 ≤ n) :
    paperSlack 4 n = -((n : ℤ) * ((n : ℤ) - 1) / 2) := by
  rw [paperSlack_eq_boolSlack]
  exact (Paper12.thm_boollarge (q := 4) (n := n)).2 rfl hn |>.1

/-- Away from the depth-four/three step, this is the root `Paper12.Slack`. -/
lemma paperSlack_eq_slack {q n : ℕ} (hq : 5 ≤ q) :
    paperSlack q n = Paper12.Slack q n := by
  unfold paperSlack Paper12.Slack Paper12.Delta paperPhi
  rw [Paper12Recalled.PhiClosed_eq_Phi q n (by omega),
    Paper12Recalled.PhiClosed_eq_Phi (q - 1) n (by omega)]

/-- The exact margin from `thm:margin`, as a rational number because
`chainCH` is rational. -/
noncomputable def marginCH (q n J : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc (J + 2) q,
    ((paperSlack i n : ℚ) - Paper12.chainCH i n J)

/-- The properties of `J' = max {j : p_j > 0}` needed in the proof. -/
def TopSupport (S : NS) (J : ℕ) : Prop :=
  2 ≤ J ∧ J ≤ S.q - 1 ∧ 0 < S.p J ∧
    ∀ j, J < j → j ≤ S.q - 1 → S.p j = 0

/-- A positive later profile entry forces every earlier prefix to miss at
least one of the left primitives. -/
lemma P_w_le_card_sub_one_of_topSupport {S : NS} {J : ℕ}
    (hq : 2 ≤ S.q) (h : TopSupport S J) {w : ℕ} (_hw : 1 ≤ w) (hwJ : w < J) :
    Paper11.P_w S w ≤ S.Pleft.card - 1 := by
  classical
  have hJ2 := h.1
  have hJq := h.2.1
  have hpJ := h.2.2.1
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S hq]
  unfold Paper11.P_w
  have hJmem : J ∈ Finset.Icc 1 (S.q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsub : Finset.Icc 1 (min w (S.q - 1)) ⊆
      (Finset.Icc 1 (S.q - 1)).erase J := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, hj.1, hj.2.trans (min_le_right _ _)⟩
    intro hjeq
    subst j
    have := hj.2.trans (min_le_left _ _)
    omega
  have hle := Finset.sum_le_sum_of_subset (f := S.p) hsub
  have herase := Finset.sum_erase_add (Finset.Icc 1 (S.q - 1)) S.p hJmem
  omega

/-- In particular, a top support at level at least two gives `n ≥ 2`. -/
lemma two_le_card_of_topSupport {S : NS} {J : ℕ}
    (hq : 2 ≤ S.q) (h : TopSupport S J) : 2 ≤ S.Pleft.card := by
  classical
  have hJ2 := h.1
  have hJq := h.2.1
  have hpJ := h.2.2.1
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S hq]
  have hJmem : J ∈ Finset.Icc 1 (S.q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 (S.q - 1)).erase J := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hp1le : S.p 1 ≤ ∑ j ∈ (Finset.Icc 1 (S.q - 1)).erase J, S.p j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (S.p j)) h1mem
  have herase := Finset.sum_erase_add (Finset.Icc 1 (S.q - 1)) S.p hJmem
  have hp1 := GeneralProfileBands.p_one_pos (S := S)
  omega

/-- The exact surplus recurrence, using the closed-form `Phi` also at depth
three. -/
lemma truncation_surplus_eq (S : NS) (hq : 4 ≤ S.q)
    (hp : S.p (S.q - 1) = 0) {n : ℕ} (hn : S.Pleft.card = n) :
    S.W0 - Paper12.Bq S.q n =
      (GeneralTruncation.truncNS S hq).W0 - Paper12.Bq (S.q - 1) n +
        paperSlack S.q n + GeneralTruncation.truncDefect S := by
  have hrec := (Paper12Recalled.lem_gaprec_closed S hq hp).2
  have hTq : (GeneralTruncation.truncNS S hq).q = S.q - 1 :=
    GeneralTruncation.truncNS_q S hq
  have hTn : (GeneralTruncation.truncNS S hq).Pleft.card = S.Pleft.card := by
    rw [GeneralTruncation.truncNS_Pleft S hq hp]
  have hW : S.W0 - paperPhi S.q S.Pleft.card =
      (GeneralTruncation.truncNS S hq).W0 - paperPhi (S.q - 1) S.Pleft.card +
        GeneralTruncation.truncDefect S := by
    simpa [Paper12Recalled.gapClosed, paperPhi, hTq, hTn,
      GeneralTruncation.truncDefect] using hrec
  rw [hn] at hW
  unfold paperSlack paperPhi
  linarith

/-- The support data pass to the conductor truncation. -/
lemma topSupport_trunc (S : NS) (hq : 4 ≤ S.q)
    (hp : S.p (S.q - 1) = 0) {J : ℕ} (h : TopSupport S J) :
    TopSupport (GeneralTruncation.truncNS S hq) J := by
  have hJlt : J ≤ S.q - 2 := by
    have hJq := h.2.1
    have hpJ := h.2.2.1
    by_contra hnot
    have hJe : J = S.q - 1 := by omega
    rw [hJe, hp] at hpJ
    omega
  have hTq := GeneralTruncation.truncNS_q S hq
  refine ⟨h.1, ?_, ?_, ?_⟩
  · omega
  · rw [GeneralTruncation.truncNS_p_eq S hq hJlt]
    exact h.2.2.1
  · intro j hJj hj
    have hjold : j ≤ S.q - 2 := by omega
    rw [GeneralTruncation.truncNS_p_eq S hq hjold]
    exact h.2.2.2 j hJj (by omega)

/-- One step of the cap-chain estimate and of the telescoping sum. -/
lemma margin_step (S : NS) {J n : ℕ} (hq : 4 ≤ S.q)
    (hp : S.p (S.q - 1) = 0) (hn : S.Pleft.card = n)
    (h : TopSupport S J)
    (hprev : marginCH (S.q - 1) n J ≤
      (((GeneralTruncation.truncNS S hq).W0 - Paper12.Bq (S.q - 1) n : ℤ) : ℚ)) :
    marginCH S.q n J ≤ ((S.W0 - Paper12.Bq S.q n : ℤ) : ℚ) := by
  have hJlt : J ≤ S.q - 2 := by
    have hJq := h.2.1
    have hpJ := h.2.2.1
    by_contra hnot
    have hJe : J = S.q - 1 := by omega
    rw [hJe, hp] at hpJ
    omega
  have hn2 : 2 ≤ n := by
    rw [← hn]
    exact two_le_card_of_topSupport (by omega) h
  have hprefix : ∀ w, 1 ≤ w → w < J → Paper11.P_w S w ≤ S.Pleft.card - 1 := by
    intro w hw hwJ
    exact P_w_le_card_sub_one_of_topSupport (by omega) h hw hwJ
  have hcap : Paper12.CapArray S.q n J (gLam S) := by
    rw [← hn]
    exact Paper12.lem_capsound S hq (by simpa [hn] using hn2) J h.1 hprefix
  have hzero : gLam S S.q 0 = 0 :=
    (Paper12.lem_bandq S hq (by simpa [hn] using hn2)).2.2.2.1 S.q
  have hF : Paper11.LP.defectF S.q n (gLam S) ≤ Paper12.chainCH S.q n J := by
    rw [← hn]
    exact Paper12.thm_chainbound_defect hq (by simpa [hn] using hn2)
      h.1 (by omega) (by simpa [hn] using hcap) hzero
  have hid := Paper11.LP.truncDefect_cast_eq_neg_defectF S hq
    (by simpa [hn] using hn2)
  rw [hn] at hid
  have hR : -(Paper12.chainCH S.q n J) ≤
      (GeneralTruncation.truncDefect S : ℚ) := by
    rw [hid]
    linarith
  have heq := truncation_surplus_eq S hq hp hn
  have hsplit : marginCH S.q n J = marginCH (S.q - 1) n J +
      ((paperSlack S.q n : ℚ) - Paper12.chainCH S.q n J) := by
    have hI : Finset.Icc (J + 2) S.q =
        insert S.q (Finset.Icc (J + 2) (S.q - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : S.q ∉ Finset.Icc (J + 2) (S.q - 1) := by
      simp only [Finset.mem_Icc]
      omega
    unfold marginCH
    rw [hI, Finset.sum_insert hnot]
    ring
  rw [hsplit]
  have heqQ : ((S.W0 - Paper12.Bq S.q n : ℤ) : ℚ) =
      (((GeneralTruncation.truncNS S hq).W0 - Paper12.Bq (S.q - 1) n : ℤ) : ℚ) +
        (paperSlack S.q n : ℚ) + (GeneralTruncation.truncDefect S : ℚ) := by
    exact_mod_cast heq
  rw [heqQ]
  linarith

/-- Iteration above the base depth `J+1`. -/
lemma margin_above_base (J n : ℕ) (hJ : 2 ≤ J)
    (hbase : ∀ T : NS, T.q = J + 1 → T.Pleft.card = n →
      Paper12.Bq (J + 1) n ≤ T.W0) :
    ∀ (d : ℕ) (S : NS), S.q = J + 1 + (d + 1) → S.Pleft.card = n →
      TopSupport S J → S.p (S.q - 1) = 0 →
      marginCH S.q n J ≤ ((S.W0 - Paper12.Bq S.q n : ℤ) : ℚ) := by
  intro d
  induction d with
  | zero =>
      intro S hq hn h hp
      have hq4 : 4 ≤ S.q := by omega
      let T := GeneralTruncation.truncNS S hq4
      have hTq : T.q = J + 1 := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_q S hq4]
        omega
      have hTn : T.Pleft.card = n := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_Pleft S hq4 hp, hn]
      have hb := hbase T hTq hTn
      have hprev : marginCH (S.q - 1) n J ≤
          ((T.W0 - Paper12.Bq (S.q - 1) n : ℤ) : ℚ) := by
        have hm : marginCH (S.q - 1) n J = 0 := by
          unfold marginCH
          have he : S.q - 1 = J + 1 := by omega
          rw [he]
          simp
        rw [hm]
        have hdepth : S.q - 1 = J + 1 := by omega
        rw [hdepth]
        have hb' : 0 ≤ T.W0 - Paper12.Bq (J + 1) n := by omega
        exact_mod_cast hb'
      exact margin_step S hq4 hp hn h hprev
  | succ d ih =>
      intro S hq hn h hp
      have hq4 : 4 ≤ S.q := by omega
      let T := GeneralTruncation.truncNS S hq4
      have hTq : T.q = J + 1 + (d + 1) := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_q S hq4]
        omega
      have hTn : T.Pleft.card = n := by
        dsimp [T]
        rw [GeneralTruncation.truncNS_Pleft S hq4 hp, hn]
      have hTsupport : TopSupport T J := by
        dsimp [T]
        exact topSupport_trunc S hq4 hp h
      have hTp : T.p (T.q - 1) = 0 := by
        have hjeq : T.q - 1 = S.q - 2 := by omega
        rw [hjeq]
        dsimp [T]
        rw [GeneralTruncation.truncNS_p_eq S hq4 (by omega : S.q - 2 ≤ S.q - 2)]
        exact h.2.2.2 (S.q - 2) (by omega) (by omega)
      have hprev := ih T hTq hTn hTsupport hTp
      have hprev' : marginCH (S.q - 1) n J ≤
          ((T.W0 - Paper12.Bq (S.q - 1) n : ℤ) : ℚ) := by
        have hdepth : S.q - 1 = T.q := by omega
        rw [hdepth]
        exact hprev
      exact margin_step S hq4 hp hn h hprev'

/-- **`thm:margin`**, with the base depth-`(J+1)` bound isolated as an
explicit hypothesis.  `TopSupport S J` is exactly the part of
`J=max{j:p_j>0}` used by the paper proof. -/
theorem thm_margin (S : NS) {J : ℕ} (h : TopSupport S J)
    (hp : S.p (S.q - 1) = 0)
    (hbase : ∀ T : NS, T.q = J + 1 → T.Pleft.card = S.Pleft.card →
      Paper12.Bq (J + 1) S.Pleft.card ≤ T.W0) :
    marginCH S.q S.Pleft.card J ≤
      ((S.W0 - Paper12.Bq S.q S.Pleft.card : ℤ) : ℚ) := by
  by_cases hqbase : S.q = J + 1
  · have hb := hbase S hqbase rfl
    have hm : marginCH S.q S.Pleft.card J = 0 := by
      unfold marginCH
      rw [hqbase]
      simp
    rw [hm, hqbase]
    have hb' : 0 ≤ S.W0 - Paper12.Bq (J + 1) S.Pleft.card := by omega
    exact_mod_cast hb'
  · have hq : J + 2 ≤ S.q := by
      have hJq := h.2.1
      have hJ2 := h.1
      omega
    let d := S.q - (J + 2)
    have hqeq : S.q = J + 1 + (d + 1) := by
      dsimp [d]
      omega
    exact margin_above_base J S.Pleft.card h.1 hbase d S hqeq rfl h hp

/-- The largest positive profile level, with zero as the sentinel when no
such level exists. -/
noncomputable def topSupportIndex (S : NS) : ℕ :=
  Nat.findGreatest (fun j => 0 < S.p j) (S.q - 1)

/-- Non-concentration makes `topSupportIndex` the literal maximum positive
profile level required by `thm:margin`. -/
lemma topSupportIndex_spec (S : NS) (hq : 2 ≤ S.q)
    (hnc : ¬ Paper6Corrected.IsConcentrated S) :
    TopSupport S (topSupportIndex S) := by
  classical
  have hex : ∃ j, 2 ≤ j ∧ j < S.q ∧ 0 < S.p j := by
    by_contra hn
    push Not at hn
    apply hnc
    apply (Paper6Corrected.isConcentrated_iff_profile S hq).2
    intro j hj2 hjq
    exact Nat.eq_zero_of_le_zero (hn j hj2 hjq)
  obtain ⟨j, hj2, hjq, hpj⟩ := hex
  have hjle : j ≤ S.q - 1 := by omega
  have hjJ : j ≤ topSupportIndex S := by
    exact Nat.le_findGreatest hjle hpj
  have hpJ : 0 < S.p (topSupportIndex S) := by
    exact Nat.findGreatest_spec (P := fun j => 0 < S.p j) hjle hpj
  refine ⟨by omega, Nat.findGreatest_le _, hpJ, ?_⟩
  intro k hkJ hkq
  by_contra hk
  have hkpos : 0 < S.p k := Nat.pos_of_ne_zero hk
  have := Nat.le_findGreatest (P := fun j => 0 < S.p j) hkq hkpos
  exact (Nat.not_le_of_lt hkJ) this

/-- Literal `thm:margin` for a non-concentrated semigroup, with
`J' = max {j : p_j > 0}` implemented by `Nat.findGreatest`. -/
theorem thm_margin_nonconcentrated (S : NS) (hq : 2 ≤ S.q)
    (hnc : ¬ Paper6Corrected.IsConcentrated S)
    (hp : S.p (S.q - 1) = 0)
    (hbase : ∀ T : NS, T.q = topSupportIndex S + 1 →
      T.Pleft.card = S.Pleft.card →
      Paper12.Bq (topSupportIndex S + 1) S.Pleft.card ≤ T.W0) :
    marginCH S.q S.Pleft.card (topSupportIndex S) ≤
      ((S.W0 - Paper12.Bq S.q S.Pleft.card : ℤ) : ℚ) :=
  thm_margin S (topSupportIndex_spec S hq hnc) hp hbase

/-- The root-`Slack` form applies when the sum starts at depth five. -/
noncomputable def marginCH_rootSlack (q n J : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc (J + 2) q,
    ((Paper12.Slack i n : ℚ) - Paper12.chainCH i n J)

lemma marginCH_eq_rootSlack {q n J : ℕ} (hJ : 3 ≤ J) :
    marginCH q n J = marginCH_rootSlack q n J := by
  unfold marginCH marginCH_rootSlack
  apply Finset.sum_congr rfl
  intro i hi
  rw [paperSlack_eq_slack]
  simp only [Finset.mem_Icc] at hi
  omega

end

end NumericalSemigroup.Paper12Gap3

#print axioms NumericalSemigroup.Paper12Gap3.thm_margin
#print axioms NumericalSemigroup.Paper12Gap3.thm_margin_nonconcentrated
#print axioms NumericalSemigroup.Paper12Gap3.marginCH_eq_rootSlack
#print axioms NumericalSemigroup.Paper12Gap3.paperSlack_four
