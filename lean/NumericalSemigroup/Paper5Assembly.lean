import NumericalSemigroup.TopLayerGeneral
import NumericalSemigroup.Paper5RealBoolean
import NumericalSemigroup.N2General

/-!
# Paper 5 assembly of the depth bounds

This file proves the abstract induction whereby a small-`n` bound
(`lem:d6lp`, `lem:d7n267`, `lem:d7n345`) and a large-`n` Boolean bound
(`cor:d6large`, `cor:d7large`) combine, via top-layer transfer
(`lem:toplayer`), into the all-profile depth bounds `thm:depth6` and
`thm:depth7`.  It also records the conditional form of `cor:largen`
available from `prop:boolallq` and the truncation recurrence.
-/

namespace NumericalSemigroup.Paper5Assembly

open scoped BigOperators
open NumericalSemigroup

/-- `Phi_q(1) = 0` for every `q >= 4`. -/
lemma Phi_one_fc (q : ℕ) (hq : 4 ≤ q) : FinalConditional.Phi q 1 = 0 := by
  rw [GeneralProfileBands.Phi_closed_form q 1 hq]
  have harg : 1 + q - 2 = q - 1 := by omega
  rw [harg, Nat.choose_self]
  norm_num

/-- `Phi_q(2) = 4 - q` for every `q >= 4`. -/
lemma Phi_two_fc (q : ℕ) (hq : 4 ≤ q) : FinalConditional.Phi q 2 = 4 - (q : ℤ) := by
  rw [GeneralProfileBands.Phi_closed_form q 2 hq]
  have harg : 2 + q - 2 = q := by omega
  rw [harg]
  have hle : q - 1 ≤ q := by omega
  have hch : Nat.choose q (q - 1) = q := by
    rw [← Nat.choose_symm hle]
    have hsub : q - (q - 1) = 1 := by omega
    rw [hsub, Nat.choose_one_right]
  rw [hch]
  push_cast
  ring

/-- Generic transfer: if a bound is known for `2 <= n <= 7` with
`p_{q-1}=0`, and for `p_{q-1}=0, n >= 8`, then it holds for every
depth-`q` semigroup (top-layer transfer removes `p_{q-1}>0`). -/
theorem depth_bound_of_small_and_large (q : ℕ) (hq4 : 4 ≤ q)
    (hsmall : ∀ S : NS, S.q = q → S.p (q - 1) = 0 →
      2 ≤ S.Pleft.card → S.Pleft.card ≤ 7 →
      FinalConditional.Phi q S.Pleft.card ≤ S.W0)
    (hlarge : ∀ S : NS, S.q = q → S.p (q - 1) = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi q S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = q → FinalConditional.Phi q S.Pleft.card ≤ S.W0 := by
  have key : ∀ n : ℕ, ∀ S : NS, S.q = q → S.Pleft.card = n →
      FinalConditional.Phi q n ≤ S.W0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hSq hn
      rcases Nat.eq_zero_or_pos n with h0 | hnpos
      · -- impossible: `m` is always a primitive in the first level
        subst h0
        have hqS : 4 ≤ S.q := by omega
        have hm : S.mult ∈ S.Pleft := TopLayerGeneral.mult_mem_Pleft_gen hqS
        have hpos : 0 < S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hm⟩
        omega
      · by_cases h1 : n = 1
        · subst h1
          have hcard : S.Pleft.card = 1 := hn
          have hw := N2General.n1_W0_eq_rho S hcard
          rw [hw, Phi_one_fc q hq4]
          exact_mod_cast Nat.zero_le S.rho
        · by_cases hpzero : S.p (q - 1) = 0
          · by_cases hsmalln : n ≤ 7
            · have hn2 : 2 ≤ n := by omega
              have h := hsmall S hSq hpzero (by omega) (by omega)
              simpa [hn] using h
            · have hn8 : 8 ≤ n := by omega
              have h := hlarge S hSq hpzero (by omega)
              simpa [hn] using h
          · -- top layer is nonempty: reduce to the top-layer-truncated semigroup
            have hpS : 0 < S.p (S.q - 1) := Nat.pos_of_ne_zero (by
              intro h0
              exact hpzero (by simpa [hSq] using h0))
            have hqS4 : 4 ≤ S.q := by omega
            let U := TopLayerGeneral.topNS S hqS4
            have hUq : U.q = q := by
              dsimp [U]
              rw [TopLayerGeneral.topNS_q S hqS4, hSq]
            have hUcard : U.Pleft.card = (TopLayerGeneral.lowPrims S).card := by
              dsimp [U]
              rw [TopLayerGeneral.topNS_Pleft S hqS4]
            have hsplit : S.Pleft.card =
                (TopLayerGeneral.lowPrims S).card + S.p (S.q - 1) :=
              TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims S hqS4
            have hklt : U.Pleft.card < n := by
              rw [hUcard]
              have : 0 < S.p (S.q - 1) := hpS
              omega
            have hUbound : FinalConditional.Phi q U.Pleft.card ≤ U.W0 :=
              ih U.Pleft.card hklt U hUq rfl
            have hUboundQ : (FinalConditional.Phi S.q (TopLayerGeneral.lowPrims S).card : ℚ) ≤
                ((TopLayerGeneral.topNS S hqS4).W0 : ℚ) := by
              have h' : FinalConditional.Phi S.q U.Pleft.card ≤ U.W0 := by
                simpa [hSq] using hUbound
              rw [hUcard] at h'
              exact_mod_cast h'
            have hSboundQ := TopLayerGeneral.toplayer_bound S hqS4 hpS hUboundQ
            have hSboundQ' : (FinalConditional.Phi q n : ℚ) ≤ (S.W0 : ℚ) := by
              simpa [hSq, hn] using hSboundQ
            exact_mod_cast hSboundQ'
  intro S hSq
  exact key S.Pleft.card S hSq rfl

/-- `thm:depth6` from its small-`n` LP input `lem:d6lp` and the large-`n`
corollary `cor:d6large`. -/
theorem thm_depth6_of_lp
    (hlp : ∀ S : NS, S.q = 6 → S.p 5 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 6 →
      FinalConditional.Phi 6 S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 := by
  refine depth_bound_of_small_and_large 6 (by norm_num) ?_ ?_
  · intro S hq hp5 hn2 hn7
    have hp5' : S.p 5 = 0 := by simpa using hp5
    by_cases h2 : S.Pleft.card = 2
    · have h0 := N2General.n2_general_W0_nonneg S h2
      rw [h2, Phi_two_fc 6 (by norm_num)]
      omega
    · by_cases h7 : S.Pleft.card = 7
      · have h := Paper5RealBoolean.cor_d6large S hq hp5' (by omega : 7 ≤ S.Pleft.card)
        simpa [h7] using h
      · have hn3 : 3 ≤ S.Pleft.card := by omega
        have hn6 : S.Pleft.card ≤ 6 := by omega
        exact hlp S hq hp5' hn3 hn6
  · intro S hq hp5 hn8
    have hp5' : S.p 5 = 0 := by simpa using hp5
    exact Paper5RealBoolean.cor_d6large S hq hp5' (by omega)


/-- `cor:d7large` from `thm:depth6`, using `lem:d7bool` and truncation. -/
theorem cor_d7large_of_depth6
    (h6 : ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  classical
  intro S hq hp6 hn8
  have hq4 : 4 ≤ S.q := by omega
  let T := GeneralTruncation.truncNS S hq4
  have hp : S.p (S.q - 1) = 0 := by rw [hq]; exact hp6
  have hrec := GeneralTruncation.lem_gaprec S (by omega : 5 ≤ S.q) hp
  have hgap : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := hrec.2.1
  have hTq : T.q = 6 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hq]
  have hTcard : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hp]
  have hTbound : FinalConditional.Phi 6 T.Pleft.card ≤ T.W0 := h6 T hTq
  have hTgap : 0 ≤ GeneralTruncation.gapG T := by
    unfold GeneralTruncation.gapG
    rw [hTq, Paper5RealBoolean.GeneralTruncation_Phi_eq 6 T.Pleft.card]
    have h := hTbound
    rw [hTcard] at h
    linarith
  have hdef : 0 ≤ GeneralTruncation.truncDefect S := by
    unfold GeneralTruncation.truncDefect
    rw [hq]
    have hchoose : (S.Pleft.card + 7 - 3).choose (7 - 1) =
        (S.Pleft.card + 4).choose 6 := rfl
    rw [hchoose]
    have hbool := Paper5RealBoolean.lem_d7bool S hq hn8
    push_cast
    linarith
  have hSgap : 0 ≤ GeneralTruncation.gapG S := by
    rw [hgap]
    linarith
  unfold GeneralTruncation.gapG at hSgap
  rw [hq, Paper5RealBoolean.GeneralTruncation_Phi_eq 7 S.Pleft.card] at hSgap
  linarith

/-- The `n = 2` clause of `lem:d7n267`: `W_0 >= 0 >= Phi_7(2) = -3`. -/
theorem lem_d7n267_n2 (S : NS) (_hq : S.q = 7) (hn : S.Pleft.card = 2) :
    FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  rw [hn, Phi_two_fc 7 (by norm_num)]
  have h0 := N2General.n2_general_W0_nonneg S hn
  omega


/-- `thm:depth7` from its small-`n` inputs `lem:d7n267`, `lem:d7n345`
and the already-proved `thm:depth6`. -/
theorem thm_depth7_of_small
    (h6 : ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0)
    (h67 : ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      (S.Pleft.card = 6 ∨ S.Pleft.card = 7) →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0)
    (h345 : ∀ S : NS, S.q = 7 → S.p 6 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 5 →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = 7 → FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  refine depth_bound_of_small_and_large 7 (by norm_num) ?_ ?_
  · intro S hq hp6 hn2 hn7
    by_cases h2 : S.Pleft.card = 2
    · exact lem_d7n267_n2 S hq h2
    · by_cases h67n : S.Pleft.card = 6 ∨ S.Pleft.card = 7
      · exact h67 S hq hp6 h67n
      · have h345n : 3 ≤ S.Pleft.card ∧ S.Pleft.card ≤ 5 := by omega
        exact h345 S hq hp6 h345n.1 h345n.2
  · intro S hq hp6 hn8
    exact cor_d7large_of_depth6 h6 S hq hp6 hn8

/-- Exact conditional `cor:largen` step at depth `q`: if the all-profile
large-`n` bound is known at depth `q-1`, then at depth `q` the
`p_{q-1}=0` bound follows from truncation and the Boolean defect.  The
hypothesis is the induction statement actually used by the paper proof;
the paper states only the `p_{q-1}=0` version at depth `q-1`, so this
hypothesis is not discharged for `q >= 9` by the results of this paper. -/
theorem cor_largen_step (q : ℕ) (hq : 7 ≤ q)
    (hprev : ∀ T : NS, T.q = q - 1 → q + 1 ≤ T.Pleft.card →
      FinalConditional.Phi (q - 1) T.Pleft.card ≤ T.W0) :
    ∀ S : NS, S.q = q → S.p (q - 1) = 0 → q + 1 ≤ S.Pleft.card →
      FinalConditional.Phi q S.Pleft.card ≤ S.W0 := by
  classical
  intro S hSq hp hn
  have hq4 : 4 ≤ S.q := by omega
  let T := GeneralTruncation.truncNS S hq4
  have hplast : S.p (S.q - 1) = 0 := by rw [hSq]; exact hp
  have hrec := GeneralTruncation.lem_gaprec S (by omega : 5 ≤ S.q) hplast
  have hgap : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := hrec.2.1
  have hTq : T.q = q - 1 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hSq]
  have hTcard : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hplast]
  have hTbound : FinalConditional.Phi (q - 1) T.Pleft.card ≤ T.W0 :=
    hprev T hTq (by omega)
  have hTgap : 0 ≤ GeneralTruncation.gapG T := by
    unfold GeneralTruncation.gapG
    rw [hTq, Paper5RealBoolean.GeneralTruncation_Phi_eq (q - 1) T.Pleft.card]
    have h := hTbound
    rw [hTcard] at h
    linarith
  have hdef : 0 ≤ GeneralTruncation.truncDefect S := by
    unfold GeneralTruncation.truncDefect
    rw [hSq]
    have hnq : S.q + 1 ≤ S.Pleft.card := by omega
    have hbool := Paper5RealBoolean.semigroup_defect_int S hq4 hnq
    rw [hSq] at hbool
    linarith
  have hSgap : 0 ≤ GeneralTruncation.gapG S := by
    rw [hgap]
    linarith
  unfold GeneralTruncation.gapG at hSgap
  rw [hSq, Paper5RealBoolean.GeneralTruncation_Phi_eq q S.Pleft.card] at hSgap
  linarith


/-- `cor:largen` at depth seven, from the all-profile depth-six bound. -/
theorem cor_largen_q7_of_depth6
    (h6 : ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  intro S hSq hp hn
  have hprev : ∀ T : NS, T.q = 7 - 1 → 7 + 1 ≤ T.Pleft.card →
      FinalConditional.Phi (7 - 1) T.Pleft.card ≤ T.W0 := by
    intro T hTq hTn
    exact h6 T (by simpa using hTq)
  exact cor_largen_step 7 (by norm_num) hprev S hSq hp hn

/-- `cor:largen` at depth eight, from the all-profile depth-seven bound. -/
theorem cor_largen_q8_of_depth7
    (h7 : ∀ S : NS, S.q = 7 → FinalConditional.Phi 7 S.Pleft.card ≤ S.W0) :
    ∀ S : NS, S.q = 8 → S.p 7 = 0 → 9 ≤ S.Pleft.card →
      FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
  intro S hSq hp hn
  have hprev : ∀ T : NS, T.q = 8 - 1 → 8 + 1 ≤ T.Pleft.card →
      FinalConditional.Phi (8 - 1) T.Pleft.card ≤ T.W0 := by
    intro T hTq hTn
    exact h7 T (by simpa using hTq)
  exact cor_largen_step 8 (by norm_num) hprev S hSq hp hn


end NumericalSemigroup.Paper5Assembly
