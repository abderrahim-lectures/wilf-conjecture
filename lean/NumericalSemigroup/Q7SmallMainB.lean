import NumericalSemigroup.Q7SmallFeasCB
import NumericalSemigroup.Paper5Q7Sound

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt numTypes stratumAll repList

noncomputable section

/-- Swap the triangular `Icc 2 7` double sum. -/
lemma sum_Icc2_7_swap {α : Type*} [AddCommMonoid α] (F : Nat → Nat → α) :
    (∑ r ∈ Finset.Icc 2 7, ∑ j ∈ Finset.Icc r 7, F r j)
      = ∑ j ∈ Finset.Icc 2 7, ∑ r ∈ Finset.Icc 2 j, F r j := by
  have h1 : ∀ r ∈ Finset.Icc 2 7,
      (∑ j ∈ Finset.Icc r 7, F r j)
        = ∑ j ∈ Finset.Icc 2 7, if r ≤ j then F r j else 0 := by
    intro r hr
    rw [← Finset.sum_filter]
    have hf : (Finset.Icc 2 7).filter (fun j => r ≤ j) = Finset.Icc r 7 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h
        exact ⟨⟨le_trans (Finset.mem_Icc.mp hr).1 h.1, h.2⟩, h.1⟩
    rw [hf]
  calc
    (∑ r ∈ Finset.Icc 2 7, ∑ j ∈ Finset.Icc r 7, F r j)
        = ∑ r ∈ Finset.Icc 2 7,
            ∑ j ∈ Finset.Icc 2 7, if r ≤ j then F r j else 0 :=
          Finset.sum_congr rfl h1
    _ = ∑ j ∈ Finset.Icc 2 7,
            ∑ r ∈ Finset.Icc 2 7, if r ≤ j then F r j else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 2 7, ∑ r ∈ Finset.Icc 2 j, F r j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.sum_filter]
          have hf : (Finset.Icc 2 7).filter (fun r => r ≤ j) = Finset.Icc 2 j := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · intro h; exact ⟨h.1.1, h.2⟩
            · intro h
              exact ⟨⟨h.1, le_trans h.2 (Finset.mem_Icc.mp hj).2⟩, h.2⟩
          rw [hf]

lemma bLevel_eq_sum_gbeta_Bset (S : NS) (j : Nat) :
    (GeneralProfileBands.bLevel S j : ℚ) =
      ∑ r ∈ Finset.Icc 2 j, (Depth5Gen.gbeta S (Bset S) j r : ℚ) := by
  unfold GeneralProfileBands.bLevel
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [← gbeta_Bset_eq_Pleft S (by omega : 1 ≤ r)]

lemma sum_xVal_level_weight_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (u : Nat → ℚ) :
    (∑ x : XVar (profList S) c, u (xLevel (profList S) c x) * xVal S c x)
      = ∑ j ∈ Finset.Icc 2 7, u j * (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  let F : Nat → Nat → ℚ := fun r j =>
    u j * (Depth5Gen.gbeta S (Bset S) j r : ℚ)
  have hstep1 : (∑ x : XVar (profList S) c,
        u (xLevel (profList S) c x) * xVal S c x)
      = ∑ r ∈ Finset.Icc 2 7,
          ∑ x : XVar (profList S) c,
            (if (xType (profList S) c x).r = r then
              u (xLevel (profList S) c x) else 0) * xVal S c x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    have hmem : (xType (profList S) c x).r ∈ Finset.Icc 2 7 := by
      have hb := typeAt_r_bounds (profList S) c x.val.1
      exact Finset.mem_Icc.mpr (by simpa [xType] using hb)
    rw [Finset.sum_eq_single (xType (profList S) c x).r]
    · simp
    · intro r hr hne
      have hne' : (xType (profList S) c x).r ≠ r := fun h => hne h.symm
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  have hstep2 : (∑ r ∈ Finset.Icc 2 7,
          ∑ x : XVar (profList S) c,
            (if (xType (profList S) c x).r = r then
              u (xLevel (profList S) c x) else 0) * xVal S c x)
      = ∑ r ∈ Finset.Icc 2 7, ∑ j ∈ Finset.Icc r 7, F r j := by
    apply Finset.sum_congr rfl
    intro r hr
    exact sum_xVal_r_levelWeight S hq hp6 hcell hc
      (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 (u := u)
  have hswap : (∑ r ∈ Finset.Icc 2 7, ∑ j ∈ Finset.Icc r 7, F r j)
      = ∑ j ∈ Finset.Icc 2 7, ∑ r ∈ Finset.Icc 2 j, F r j :=
    sum_Icc2_7_swap F
  have hinner : ∀ j ∈ Finset.Icc 2 7,
      (∑ r ∈ Finset.Icc 2 j, F r j) =
        u j * (GeneralProfileBands.bLevel S j : ℚ) := by
    intro j hj
    calc
      (∑ r ∈ Finset.Icc 2 j, F r j)
          = ∑ r ∈ Finset.Icc 2 j,
              u j * (Depth5Gen.gbeta S (Bset S) j r : ℚ) := rfl
      _ = u j * (∑ r ∈ Finset.Icc 2 j,
              (Depth5Gen.gbeta S (Bset S) j r : ℚ)) := by
            rw [Finset.mul_sum]
      _ = u j * (GeneralProfileBands.bLevel S j : ℚ) := by
            rw [bLevel_eq_sum_gbeta_Bset S j]
  calc
    (∑ x : XVar (profList S) c, u (xLevel (profList S) c x) * xVal S c x)
        = ∑ r ∈ Finset.Icc 2 7,
            ∑ x : XVar (profList S) c,
              (if (xType (profList S) c x).r = r then
                u (xLevel (profList S) c x) else 0) * xVal S c x := hstep1
    _ = ∑ r ∈ Finset.Icc 2 7, ∑ j ∈ Finset.Icc r 7, F r j := hstep2
    _ = ∑ j ∈ Finset.Icc 2 7, ∑ r ∈ Finset.Icc 2 j, F r j := hswap
    _ = ∑ j ∈ Finset.Icc 2 7, u j * (GeneralProfileBands.bLevel S j : ℚ) :=
          Finset.sum_congr rfl hinner

lemma Lp_profList_eq_LpFun (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    GeneralProfileBands.Lp S = LpFun (profList S) := by
  unfold GeneralProfileBands.Lp LpFun
  rw [hq]
  have hI : Finset.Icc 1 6 = Finset.Icc 1 5 ∪ {6} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [hI, Finset.sum_union]
  · have h15 : (∑ j ∈ Finset.Icc 1 5, (j - 1) * S.p j) =
        (List.range 5).foldl (fun acc i => acc + i * (profList S).getD i 0) 0 := by
      have hI5 : Finset.Icc 1 5 = Finset.Ico 1 6 := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI5, Finset.sum_Ico_eq_sum_range]
      rw [foldl_add_range_nat (fun i => i * (profList S).getD i 0) 5 0]
      rw [zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hi5 : i < 5 := Finset.mem_range.mp hi
      rw [profList_getD S hi5]
      simp [Nat.add_comm]
    rw [h15, Finset.sum_singleton, hp6]
    simp
  · rw [Finset.disjoint_left]
    intro j hj hjs
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
    omega

lemma Dtotal_eq_sum_Icc (S : NS) (hq : S.q = 7) :
    GeneralProfileBands.Dtotal S = ∑ j ∈ Finset.Icc 2 7, GeneralProfileBands.bLevel S j := by
  unfold GeneralProfileBands.Dtotal
  rw [hq]

lemma Jtotal_eq_sum_Icc (S : NS) (hq : S.q = 7) :
    GeneralProfileBands.Jtotal S = ∑ j ∈ Finset.Icc 2 7, j * GeneralProfileBands.bLevel S j := by
  unfold GeneralProfileBands.Jtotal
  rw [hq]

lemma sum_gbeta_bLevel_eq (S : NS) (hq : S.q = 7) :
    (∑ r ∈ Finset.Icc 2 7, ∑ j ∈ Finset.Icc r 7, Depth5Gen.gbeta S (Bset S) j r)
      = GeneralProfileBands.Dtotal S := by
  rw [sum_Icc2_7_swap (fun r j => Depth5Gen.gbeta S (Bset S) j r)]
  rw [Dtotal_eq_sum_Icc S hq]
  apply Finset.sum_congr rfl
  intro j hj
  unfold GeneralProfileBands.bLevel
  apply Finset.sum_congr rfl
  intro r hr
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  exact gbeta_Bset_eq_Pleft S (by omega : 1 ≤ r)

lemma mult_ge_n_add_Dtotal (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    S.Pleft.card + GeneralProfileBands.Dtotal S ≤ S.mult :=
  Paper5Q7Sound.Pleft_card_add_Dtotal_le_mult hq hp6

lemma rounding_slack_nonneg (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult) :
    0 ≤ (S.rho : ℚ) - c.lam * ((S.Pleft.card : ℚ) +
        (GeneralProfileBands.Dtotal S : ℚ)) - c.extra := by
  classical
  have hmpos : (0 : ℚ) < (S.mult : ℚ) := mult_Q_pos S
  have hldpos : (0 : ℚ) < (c.ld : ℚ) := cell_ld_Q_pos hcell
  have hNle : ((S.Pleft.card + GeneralProfileBands.Dtotal S : Nat) : ℚ) ≤
      (S.mult : ℚ) := by exact_mod_cast mult_ge_n_add_Dtotal S hq hp6
  have hNcast : ((S.Pleft.card + GeneralProfileBands.Dtotal S : Nat) : ℚ) =
      (S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ) := by push_cast; ring
  have hNle' : (S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ) ≤
      (S.mult : ℚ) := by rwa [hNcast] at hNle
  have hlam_nonneg : 0 ≤ c.lam := by
    unfold Cell.lam
    positivity
  by_cases hop : c.isOpen = true
  · -- open cell
    have hpair : c.ln * S.mult < S.rho * c.ld ∧ S.rho * c.rd < c.rn * S.mult := by
      unfold Cell.Contains at hc
      rwa [if_pos hop] at hc
    have hle_nat : c.ln * S.mult + 1 ≤ S.rho * c.ld := by omega
    have hle_Q : ((c.ln * S.mult + 1 : Nat) : ℚ) ≤ ((S.rho * c.ld : Nat) : ℚ) := by
      exact_mod_cast hle_nat
    have hle_Q' : (c.ln : ℚ) * (S.mult : ℚ) + 1 ≤ (S.rho : ℚ) * (c.ld : ℚ) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hle_Q
    have hdiv : c.lam * (S.mult : ℚ) + 1 / (c.ld : ℚ) ≤ (S.rho : ℚ) := by
      have hldne : (c.ld : ℚ) ≠ 0 := ne_of_gt hldpos
      have hrew : c.lam * (S.mult : ℚ) + 1 / (c.ld : ℚ) =
          ((c.ln : ℚ) * (S.mult : ℚ) + 1) / (c.ld : ℚ) := by
        unfold Cell.lam
        field_simp [hldne]
      rw [hrew, div_le_iff₀ hldpos]
      nlinarith [hle_Q']
    have hextra : c.extra = 1 / (c.ld : ℚ) := cell_open_extra_eq hcell hop
    rw [hextra]
    have hlam_mul_le : c.lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
        c.lam * (S.mult : ℚ) :=
      mul_le_mul_of_nonneg_left hNle' hlam_nonneg
    linarith
  · -- point cell
    have hfalse : c.isOpen = false := by
      cases h : c.isOpen <;> simp_all
    have halpha : alphaQ S = c.lam := cell_point_alpha_eq_lam hcell hc hfalse
    have hextra : c.extra = 0 := cell_point_extra_zero hcell hfalse
    have hrho : (S.rho : ℚ) = c.lam * (S.mult : ℚ) := by
      rw [← halpha]
      unfold alphaQ
      field_simp [ne_of_gt hmpos]
    rw [hextra, hrho]
    have hdiff : 0 ≤ (S.mult : ℚ) - ((S.Pleft.card : ℚ) +
        (GeneralProfileBands.Dtotal S : ℚ)) := by linarith
    have := mul_nonneg hlam_nonneg hdiff
    linarith

lemma cast_Dtotal_eq (S : NS) (hq : S.q = 7) :
    (GeneralProfileBands.Dtotal S : ℚ) =
      ∑ j ∈ Finset.Icc 2 7, (GeneralProfileBands.bLevel S j : ℚ) := by
  rw [Dtotal_eq_sum_Icc S hq, Nat.cast_sum]

lemma cast_Jtotal_eq (S : NS) (hq : S.q = 7) :
    (GeneralProfileBands.Jtotal S : ℚ) =
      ∑ j ∈ Finset.Icc 2 7, ((j : Nat) : ℚ) * (GeneralProfileBands.bLevel S j : ℚ) := by
  rw [Jtotal_eq_sum_Icc S hq, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  rfl

lemma sum_seven_minus_bLevel (S : NS) (hq : S.q = 7) :
    (∑ j ∈ Finset.Icc 2 7, ((7 - j : Nat) : ℚ) *
        (GeneralProfileBands.bLevel S j : ℚ))
      = 7 * (GeneralProfileBands.Dtotal S : ℚ) -
          (GeneralProfileBands.Jtotal S : ℚ) := by
  rw [cast_Dtotal_eq S hq, cast_Jtotal_eq S hq, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
  have hcast : ((7 - j : Nat) : ℚ) = (7 : ℚ) - (j : ℚ) := by
    rw [Nat.cast_sub hj7]
    norm_num
  rw [hcast]
  ring

lemma constQ_add_sum_objX_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult) :
    constQ (profList S) c +
        (∑ x : XVar (profList S) c, objX (profList S) c x * xVal S c x)
      = ((S.W0 - FinalConditional.Phi 7 S.Pleft.card : ℤ) : ℚ) -
          ((S.rho : ℚ) - c.lam * ((S.Pleft.card : ℚ) +
            (GeneralProfileBands.Dtotal S : ℚ)) - c.extra) := by
  classical
  let p := profList S
  let nP := nOf p
  let u : Nat → ℚ := fun j =>
    ((((nP : ℤ) * (((7 - j : Nat)) : ℤ) - 7 : ℤ) : ℚ) + c.lam)
  have hobj : (∑ x : XVar p c, objX p c x * xVal S c x)
      = ∑ j ∈ Finset.Icc 2 7, u j * (GeneralProfileBands.bLevel S j : ℚ) := by
    have h := sum_xVal_level_weight_eq S hq hp6 hcell hc u
    simpa [p, u, nP, objX] using h
  have hnP_card : nP = S.Pleft.card := by
    dsimp [nP, p]
    exact nOf_profList_eq_Pleft_card S hq hp6
  rw [← hnP_card]
  have hnP1 : 1 ≤ nP := by
    rw [hnP_card]
    have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
    rw [hcard]
    have hmem1 : (1 : Nat) ∈ Finset.Icc 1 (S.q - 1) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans (GeneralProfileBands.p_one_pos (S := S))
      (Finset.single_le_sum (fun j hj => Nat.zero_le _) hmem1)
  have hconst : constQ p c = (Kfun nP : ℚ) - (nP : ℚ) * (LpFun p : ℚ) +
      c.lam * (nP : ℚ) + c.extra := rfl
  have hK : (Kfun nP : ℚ) =
      (nP : ℚ) * ((nP : ℚ) - 1) * 6 +
        (Nat.choose (nP + 5) 6 : ℚ) - (nP : ℚ) ^ 2 := by
    unfold Kfun
    push_cast
    rw [Nat.cast_sub hnP1]
    ring
  have hsplit : (∑ j ∈ Finset.Icc 2 7,
        u j * (GeneralProfileBands.bLevel S j : ℚ))
      = c.lam * (GeneralProfileBands.Dtotal S : ℚ) +
          ((nP : ℚ) * (7 * (GeneralProfileBands.Dtotal S : ℚ) -
            (GeneralProfileBands.Jtotal S : ℚ)) -
            7 * (GeneralProfileBands.Dtotal S : ℚ)) := by
    have hu : ∀ j ∈ Finset.Icc 2 7,
        u j = c.lam + ((nP : ℚ) * ((7 - j : Nat) : ℚ) - 7) := by
      intro j hj
      dsimp [u]
      push_cast
      ring
    calc
      (∑ j ∈ Finset.Icc 2 7, u j * (GeneralProfileBands.bLevel S j : ℚ))
          = ∑ j ∈ Finset.Icc 2 7,
              (c.lam + ((nP : ℚ) * ((7 - j : Nat) : ℚ) - 7)) *
                (GeneralProfileBands.bLevel S j : ℚ) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hu j hj]
      _ = ∑ j ∈ Finset.Icc 2 7,
              (c.lam * (GeneralProfileBands.bLevel S j : ℚ) +
                ((nP : ℚ) * (((7 - j : Nat) : ℚ) *
                    (GeneralProfileBands.bLevel S j : ℚ)) -
                  7 * (GeneralProfileBands.bLevel S j : ℚ))) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ j ∈ Finset.Icc 2 7,
              c.lam * (GeneralProfileBands.bLevel S j : ℚ)) +
            ((∑ j ∈ Finset.Icc 2 7,
                (nP : ℚ) * (((7 - j : Nat) : ℚ) *
                  (GeneralProfileBands.bLevel S j : ℚ))) -
              ∑ j ∈ Finset.Icc 2 7,
                7 * (GeneralProfileBands.bLevel S j : ℚ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = c.lam * (∑ j ∈ Finset.Icc 2 7,
              (GeneralProfileBands.bLevel S j : ℚ)) +
            ((nP : ℚ) * (∑ j ∈ Finset.Icc 2 7,
                ((7 - j : Nat) : ℚ) *
                  (GeneralProfileBands.bLevel S j : ℚ)) -
              7 * (∑ j ∈ Finset.Icc 2 7,
                (GeneralProfileBands.bLevel S j : ℚ))) := by
            simp only [← Finset.mul_sum]
      _ = c.lam * (GeneralProfileBands.Dtotal S : ℚ) +
            ((nP : ℚ) * (7 * (GeneralProfileBands.Dtotal S : ℚ) -
              (GeneralProfileBands.Jtotal S : ℚ)) -
              7 * (GeneralProfileBands.Dtotal S : ℚ)) := by
            rw [← cast_Dtotal_eq S hq, sum_seven_minus_bLevel S hq]
  have hLp : LpFun p = GeneralProfileBands.Lp S :=
    (Lp_profList_eq_LpFun S hq hp6).symm
  rw [hobj]
  change constQ p c + (∑ j ∈ Finset.Icc 2 7,
      u j * (GeneralProfileBands.bLevel S j : ℚ)) = _
  rw [hconst, hsplit, hK, hLp]
  have hgap := congrArg (fun z : ℤ => (z : ℚ))
    (GeneralProfileBands.gap_expansion S (by omega : 4 ≤ S.q))
  rw [hq] at hgap
  rw [← hnP_card] at hgap
  push_cast at hgap
  push_cast
  rw [hgap]
  ring


lemma direct_soundness (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hcert : DirectOK (profList S) c) :
    0 ≤ S.W0 - FinalConditional.Phi 7 S.Pleft.card := by
  classical
  rcases hcert with ⟨y, hy, hdual, hgt⟩
  have hfeas := primal_feasible0 S hq hp6 hcell hc
  have hweak := weak_dual_finset
    (V := Finset.univ) (R := Finset.univ)
    (A := fun i x => coef0 (profList S) c i x)
    (b := fun i => rhs0 (profList S) c i)
    (c := fun x => objX (profList S) c x)
    (x := fun x => xVal S c x)
    (y := y)
    (by intro x hx; exact xVal_nonneg S c x)
    (by intro i hi; exact hfeas i)
    (by intro i hi; exact hy i)
    (by intro x hx; exact hdual x)
  have hweak' : (∑ i : Row0 (profList S) c, y i * rhs0 (profList S) c i) ≤
      ∑ x : XVar (profList S) c,
        objX (profList S) c x * xVal S c x := by
    simpa using hweak
  have hid := constQ_add_sum_objX_eq S hq hp6 hcell hc
  have hround := rounding_slack_nonneg S hq hp6 hcell hc
  have hG : (-1 : ℚ) <
      ((S.W0 - FinalConditional.Phi 7 S.Pleft.card : ℤ) : ℚ) := by
    have h1 : (-1 : ℚ) < constQ (profList S) c +
        ∑ x : XVar (profList S) c,
          objX (profList S) c x * xVal S c x := by
      linarith [hgt, hweak']
    linarith [hid, hround]
  exact RationalLP.int_nonneg_of_gt_neg_one hG

lemma fixedVal_eq_zVal_of_compat (S : NS) (c : Cell)
    {f : Fixed (profList S) c}
    (hcomp : FixedCompatible (zBool S c) f)
    {k : Fin (numPairs (profList S) c)} {b : Bool} (hk : f k = some b) :
    fixedVal f k = zVal S c k := by
  have hz : zBool S c k = b := hcomp k b hk
  cases b
  · simp [fixedVal, zVal, hk, hz]
  · simp [fixedVal, zVal, hk, hz]

lemma tree_soundness (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hn5 : S.Pleft.card ≤ 5)
    (hcert : SupportTreeOK (profList S) c) :
    0 ≤ S.W0 - FinalConditional.Phi 7 S.Pleft.card := by
  classical
  rcases hcert with ⟨t, ht⟩
  let z : Fin (numPairs (profList S) c) → Bool := zBool S c
  have hcomp0 : FixedCompatible z (fun _ => none) := by
    intro k b hk
    cases hk
  rcases TreeValid.exists_leaf_compatible ht z hcomp0 with ⟨f, y, hleaf, hcomp⟩
  rcases hleaf with ⟨hy, hxdual, hkdual, hgt⟩
  -- primal feasibility for all capacity-model rows
  have hfeas := primal_feasibleC S hq hp6 hcell hc hn5
  -- fixed support values coincide with the semigroup support indicators
  let T : ℚ := ∑ k : Fin (numPairs (profList S) c),
    if (f k).isSome then
      (∑ i : RowC (profList S) c,
        y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k
    else 0
  -- expansion of the dual-primal scalar product over all columns
  have hExpand : (∑ i : RowC (profList S) c,
        y i * (∑ col : Col (profList S) c,
          coefC (profList S) c i col * primalCol S c col))
      = (∑ x : XVar (profList S) c,
          (∑ i : RowC (profList S) c,
            y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x) +
        (∑ k : Fin (numPairs (profList S) c),
          (∑ i : RowC (profList S) c,
            y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k) := by
    calc
      (∑ i : RowC (profList S) c,
          y i * (∑ col : Col (profList S) c,
            coefC (profList S) c i col * primalCol S c col))
          = ∑ i : RowC (profList S) c, ∑ col : Col (profList S) c,
              (y i * coefC (profList S) c i col) * primalCol S c col := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro col hcol
            ring
      _ = ∑ col : Col (profList S) c, ∑ i : RowC (profList S) c,
              (y i * coefC (profList S) c i col) * primalCol S c col :=
            Finset.sum_comm
      _ = ∑ col : Col (profList S) c,
              (∑ i : RowC (profList S) c, y i * coefC (profList S) c i col) *
                primalCol S c col := by
            apply Finset.sum_congr rfl
            intro col hcol
            rw [Finset.sum_mul]
      _ = (∑ x : XVar (profList S) c,
              (∑ i : RowC (profList S) c,
                y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x) +
            (∑ k : Fin (numPairs (profList S) c),
              (∑ i : RowC (profList S) c,
                y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k) := by
            rw [Fintype.sum_sum_type]
            rfl
  -- primal feasibility multiplied by the nonpositive dual vector
  have hFeasIneq : (∑ i : RowC (profList S) c, y i * rhsC (profList S) c i) ≤
      ∑ i : RowC (profList S) c,
        y i * (∑ col : Col (profList S) c,
          coefC (profList S) c i col * primalCol S c col) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonpos_left (hfeas i) (hy i)
  -- the support-variable part is bounded by the fixed-support sum T
  have hKsum_le : (∑ k : Fin (numPairs (profList S) c),
        (∑ i : RowC (profList S) c,
          y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k) ≤ T := by
    dsimp [T]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hf : f k = none
    · have hnot : ¬ ((f k).isSome = true) := by simp [hf]
      rw [if_neg hnot]
      exact mul_nonpos_of_nonpos_of_nonneg (hkdual k hf) (zVal_nonneg S c k)
    · have hsome : ((f k).isSome = true) := by
        cases h : f k with
        | none => exact absurd h hf
        | some b => simp
      rw [if_pos hsome]
  -- substituting fixed support values in the row right-hand sides
  have hfixed_rhs : (∑ i : RowC (profList S) c, y i * fixedRhsC (profList S) c f i)
      = (∑ i : RowC (profList S) c, y i * rhsC (profList S) c i) - T := by
    have h1 : ∀ i : RowC (profList S) c,
        y i * fixedRhsC (profList S) c f i =
          y i * rhsC (profList S) c i -
            ∑ k : Fin (numPairs (profList S) c),
              y i * (if (f k).isSome then
                coefC (profList S) c i (Sum.inr k) * fixedVal f k else 0) := by
      intro i
      unfold fixedRhsC
      rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi => h1 i), Finset.sum_sub_distrib]
    congr 1
    have hk_eq : ∀ k : Fin (numPairs (profList S) c),
        (∑ i : RowC (profList S) c,
            y i * (if (f k).isSome then
              coefC (profList S) c i (Sum.inr k) * fixedVal f k else 0))
          = if (f k).isSome then
              (∑ i : RowC (profList S) c,
                y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k
            else 0 := by
      intro k
      by_cases hf : f k = none
      · have hnot : ¬ ((f k).isSome = true) := by simp [hf]
        rw [if_neg hnot]
        apply Finset.sum_eq_zero
        intro i hi
        rw [if_neg hnot]
        ring
      · have hsome : ((f k).isSome = true) := by
          cases h : f k with
          | none => exact absurd h hf
          | some b => simp
        rw [if_pos hsome]
        have hval : fixedVal f k = zVal S c k := by
          cases h : f k with
          | none => exact absurd h hf
          | some b => exact fixedVal_eq_zVal_of_compat S c hcomp h
        calc
          (∑ i : RowC (profList S) c,
              y i * (if (f k).isSome then
                coefC (profList S) c i (Sum.inr k) * fixedVal f k else 0))
              = ∑ i : RowC (profList S) c,
                  y i * (coefC (profList S) c i (Sum.inr k) * zVal S c k) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [if_pos hsome, hval]
          _ = (∑ i : RowC (profList S) c,
                y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro i hi
                ring
    calc
      (∑ i : RowC (profList S) c, ∑ k : Fin (numPairs (profList S) c),
          y i * (if (f k).isSome then
            coefC (profList S) c i (Sum.inr k) * fixedVal f k else 0))
          = ∑ k : Fin (numPairs (profList S) c), ∑ i : RowC (profList S) c,
              y i * (if (f k).isSome then
                coefC (profList S) c i (Sum.inr k) * fixedVal f k else 0) :=
            Finset.sum_comm
      _ = ∑ k : Fin (numPairs (profList S) c),
            if (f k).isSome then
              (∑ i : RowC (profList S) c,
                y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k
            else 0 := Finset.sum_congr rfl (fun k hk => hk_eq k)
      _ = T := rfl
  -- bound the objective against the x-columns
  have hsumX_le : (∑ x : XVar (profList S) c,
        (∑ i : RowC (profList S) c,
          y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x)
      ≤ ∑ x : XVar (profList S) c,
          objX (profList S) c x * xVal S c x := by
    apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_right (hxdual x) (xVal_nonneg S c x)
  have hred : (∑ i : RowC (profList S) c, y i * fixedRhsC (profList S) c f i)
      ≤ ∑ x : XVar (profList S) c,
          objX (profList S) c x * xVal S c x := by
    have hstep1 : (∑ i : RowC (profList S) c, y i * rhsC (profList S) c i) ≤
        (∑ x : XVar (profList S) c,
          (∑ i : RowC (profList S) c,
            y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x) + T := by
      calc
        (∑ i : RowC (profList S) c, y i * rhsC (profList S) c i)
            ≤ ∑ i : RowC (profList S) c,
                y i * (∑ col : Col (profList S) c,
                  coefC (profList S) c i col * primalCol S c col) := hFeasIneq
        _ = (∑ x : XVar (profList S) c,
                (∑ i : RowC (profList S) c,
                  y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x) +
              (∑ k : Fin (numPairs (profList S) c),
                (∑ i : RowC (profList S) c,
                  y i * coefC (profList S) c i (Sum.inr k)) * zVal S c k) := hExpand
        _ ≤ (∑ x : XVar (profList S) c,
                (∑ i : RowC (profList S) c,
                  y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x) + T := by
              linarith [hKsum_le]
    have hstep2 : (∑ i : RowC (profList S) c, y i * rhsC (profList S) c i) - T ≤
        ∑ x : XVar (profList S) c,
          (∑ i : RowC (profList S) c,
            y i * coefC (profList S) c i (Sum.inl x)) * xVal S c x := by
      linarith
    rw [hfixed_rhs]
    exact le_trans hstep2 hsumX_le
  have hid := constQ_add_sum_objX_eq S hq hp6 hcell hc
  have hround := rounding_slack_nonneg S hq hp6 hcell hc
  have hG : (-1 : ℚ) <
      ((S.W0 - FinalConditional.Phi 7 S.Pleft.card : ℤ) : ℚ) := by
    have h1 : (-1 : ℚ) < constQ (profList S) c +
        ∑ x : XVar (profList S) c,
          objX (profList S) c x * xVal S c x := by
      linarith [hgt, hred]
    linarith [hid, hround]
  exact RationalLP.int_nonneg_of_gt_neg_one hG


theorem lem_d7n345_of_coverage (hcov : Q7SmallCoverage) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 3 ≤ S.Pleft.card →
      S.Pleft.card ≤ 5 → FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  intro S hq hp6 h3 h5
  classical
  have hn_cases : S.Pleft.card = 3 ∨ S.Pleft.card = 4 ∨ S.Pleft.card = 5 := by
    omega
  rcases cells_cover S.rho S.mult S.mult_pos S.rho_lt_mult with ⟨c, hcell, hc⟩
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  have hsum : S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 = S.Pleft.card := by
    rw [← nOf_profList_eq_Pleft_card S hq hp6]
    simp [nOf, profList]
  have hmem : profList S ∈ profilesOf S.Pleft.card := by
    have hlist : profList S = [S.p 1, S.p 2, S.p 3, S.p 4, S.p 5] := by simp [profList]
    rw [hlist]
    exact mem_profilesOf_of hp1 hsum
  have hcert := hcov S.Pleft.card hn_cases (profList S) hmem c hcell
  have hnonneg : 0 ≤ S.W0 - FinalConditional.Phi 7 S.Pleft.card := by
    rcases hcert with hdir | htree
    · exact direct_soundness S hq hp6 hcell hc hdir
    · exact tree_soundness S hq hp6 hcell hc h5 htree
  omega


end

end Q7Small
end GeneralProfilesD7
