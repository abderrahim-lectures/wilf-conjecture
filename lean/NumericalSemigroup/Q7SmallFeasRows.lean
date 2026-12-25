import NumericalSemigroup.Q7SmallRows

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt numTypes stratumAll repList

noncomputable section

lemma nOf_profList_eq_Pleft_card (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    nOf (profList S) = S.Pleft.card := by
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S (by omega)]
  rw [hq]
  have hsplit : (Finset.Icc 1 6 : Finset Nat) = Finset.Icc 1 5 ∪ {6} := by
    ext j; simp [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union]
  · have h15 : (∑ j ∈ Finset.Icc 1 5, S.p j) =
        S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 := by
      have hI : Finset.Icc 1 5 = Finset.Ico 1 6 := by
        ext j; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI, Finset.sum_Ico_eq_sum_range]
      simp [Finset.sum_range_succ, add_assoc]
    rw [h15, Finset.sum_singleton, hp6]
    simp [nOf, profList]
  · rw [Finset.disjoint_left]
    intro j hj hjs
    simp [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
    omega

lemma typeFilter_card_le_cap (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (ti : Fin (numTypes (profList S) c)) :
    (typeFilter S c ti).card ≤ (typeAt (profList S) c ti).cap := by
  rcases typeAt_spec (profList S) c ti with ⟨r0, cu0, hmk⟩
  have htr : (typeAt (profList S) c ti).r = r0 := mkType_some_r hmk
  have htc : (typeAt (profList S) c ti).cu = cu0 := mkType_some_cu hmk
  have hcap : (typeAt (profList S) c ti).cap = capOf (profList S) cu0 :=
    mkType_some_cap hmk
  have hr2 : 2 ≤ r0 := by
    have := typeAt_r_bounds (profList S) c ti
    omega
  have hfilt : typeFilter S c ti =
      Finset.filter (fun z => cuOf S r0 z = cu0) (stratumAll S r0) := by
    unfold typeFilter
    rw [htr, htc]
  rw [hfilt, hcap]
  exact card_filter_cuOf_le_cap S hq hp6 hr2 cu0

lemma sum_gbeta_Bset_le_Br (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {r : Nat} (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    (∑ j ∈ Finset.Icc r 7, Depth5Gen.gbeta S (Bset S) j r) ≤ Br (profList S) r := by
  unfold Br
  rw [nOf_profList_eq_Pleft_card S hq hp6]
  have h := GeneralProfileBands.sum_gbeta_le_choose_gen S (by omega) (r := r) hr1
  unfold GeneralProfileBands.gT at h
  rw [hq] at h
  have hsumEq : (∑ j ∈ Finset.Icc r 7, Depth5Gen.gbeta S S.Pleft j r) =
      ∑ j ∈ Finset.Icc r 7, Depth5Gen.gbeta S (Bset S) j r := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (gbeta_Bset_eq_Pleft S hr1).symm
  rwa [hsumEq] at h

lemma sum_indicator_mul_xVal_eq (S : NS) {c : Cell}
    (P Q : XVar (profList S) c → Prop) [DecidablePred P] [DecidablePred Q]
    (a : ℚ) (hPQ : ∀ x, P x ↔ Q x) :
    (∑ x : XVar (profList S) c, (if P x then a else 0) * xVal S c x) =
      a * ∑ x : XVar (profList S) c, (if Q x then (1 : ℚ) else 0) * xVal S c x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : P x
  · have hq : Q x := (hPQ x).mp h
    simp [h, hq]
  · have hq : ¬ Q x := fun hq => h ((hPQ x).mpr hq)
    simp [h, hq]

/-- Every base (capacity-free) row is satisfied by the semigroup primal point. -/
lemma primal_feasible0 (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult) :
    ∀ row : Row0 (profList S) c,
      (∑ x : XVar (profList S) c, coef0 (profList S) c row x * xVal S c x)
        ≤ rhs0 (profList S) c row := by
  intro row
  rcases hrow : row.val with ti | ri
  · -- type capacity row
    unfold coef0 rhs0
    rw [hrow]
    dsimp only
    calc
      (∑ x : XVar (profList S) c,
          (if x.val.1 = ti then (1 : ℚ) else 0) * xVal S c x)
          = ((typeFilter S c ti).card : ℚ) := sum_xVal_type_eq S hq hp6 hcell hc ti
      _ ≤ ((typeAt (profList S) c ti).cap : ℚ) := by
            exact_mod_cast typeFilter_card_le_cap S hq hp6 hcell hc ti
  · rcases ri with ri | ⟨wi, ri⟩
    · -- exact-length cap row
      unfold coef0 rhs0
      rw [hrow]
      dsimp only
      set r := ri.val + 2 with hrdef
      have hr2 : 2 ≤ r := by omega
      have hr7 : r ≤ 7 := by omega
      have hsum := sum_xVal_r_levelWeight S hq hp6 hcell hc hr2 hr7 (fun _ => (1 : ℚ))
      have hbound := sum_gbeta_Bset_le_Br S hq hp6 (r := r) (by omega) hr7
      calc
        (∑ x : XVar (profList S) c,
            (if (xType (profList S) c x).r = r then (1 : ℚ) else 0) * xVal S c x)
            = ∑ j ∈ Finset.Icc r 7,
                (1 : ℚ) * (Depth5Gen.gbeta S (Bset S) j r : ℚ) := hsum
        _ = ((∑ j ∈ Finset.Icc r 7, Depth5Gen.gbeta S (Bset S) j r : Nat) : ℚ) := by
              push_cast
              apply Finset.sum_congr rfl
              intro j hj
              ring
        _ ≤ (Br (profList S) r : ℚ) := by exact_mod_cast hbound
    · -- Macaulay band row
      unfold coef0 rhs0
      rw [hrow]
      dsimp only
      by_cases h2 : (ri.val + 2) = 2
      · simp only [h2, if_true, reduceIte]
        set w := wi.val + 1 with hwdef
        have hw1 : 1 ≤ w := by omega
        have hw6 : w ≤ 6 := by omega
        have hsum2 := sum_xVal_r_band S hq hp6 hcell hc (r := 2)
          (by norm_num) (by norm_num) hw1
        have hL : (∑ x : XVar (profList S) c,
              (if (xType (profList S) c x).r = 2 ∧
                  2 ≤ xLevel (profList S) c x ∧
                  xLevel (profList S) c x ≤ min 7 (2 + w - 1)
                then (2 : ℚ) else 0) * xVal S c x)
            = 2 * (∑ x : XVar (profList S) c,
              (if (xType (profList S) c x).r = 2 ∧
                  2 ≤ xLevel (profList S) c x ∧
                  xLevel (profList S) c x ≤ min 7 (2 + w - 1)
                then (1 : ℚ) else 0) * xVal S c x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : (xType (profList S) c x).r = 2 ∧
              2 ≤ xLevel (profList S) c x ∧
              xLevel (profList S) c x ≤ min 7 (2 + w - 1) <;> simp [h]
        rw [hL, hsum2]
        have hH1 := H1_profList_eq_gBand_one S hq hp6 hw1 hw6
        rw [hH1]
        have hm := GeneralProfileBands.gBandMacaulay S (by omega) (w := w) (r := 2)
          (by norm_num) hw1
        have hm' : (2 : Nat) * GeneralProfileBands.gBand S w 2 ≤
            (GeneralProfileBands.gBand S w 1 + 1) * GeneralProfileBands.gBand S w 1 := by
          simpa using hm
        exact_mod_cast hm'
      · simp only [h2, if_false, reduceIte]
        set w := wi.val + 1 with hwdef
        set r := ri.val + 2 with hrdef
        have hw1 : 1 ≤ w := by omega
        have hw6 : w ≤ 6 := by omega
        have hr2 : 2 ≤ r := by omega
        have hr7 : r ≤ 7 := by omega
        have hne2 : r ≠ 2 := by rw [hrdef]; exact h2
        have hsumR := sum_xVal_r_band S hq hp6 hcell hc (r := r) hr2 hr7 hw1
        have hrPrev2 : 2 ≤ r - 1 := by omega
        have hrPrev7 : r - 1 ≤ 7 := by omega
        have hsumP := sum_xVal_r_band S hq hp6 hcell hc (r := r - 1) hrPrev2 hrPrev7 hw1
        have hL : (∑ x : XVar (profList S) c,
              ((if (xType (profList S) c x).r = r ∧
                  r ≤ xLevel (profList S) c x ∧
                  xLevel (profList S) c x ≤ min 7 (r + w - 1)
                then (r : ℚ) else 0) -
               (if (xType (profList S) c x).r = r - 1 ∧
                  r - 1 ≤ xLevel (profList S) c x ∧
                  xLevel (profList S) c x ≤ min 7 ((r - 1) + w - 1)
                then ((H1 (profList S) w + r - 1 : Nat) : ℚ) else 0)) * xVal S c x)
            = (r : ℚ) * (∑ x : XVar (profList S) c,
                (if (xType (profList S) c x).r = r ∧
                    r ≤ xLevel (profList S) c x ∧
                    xLevel (profList S) c x ≤ min 7 (r + w - 1)
                  then (1 : ℚ) else 0) * xVal S c x) -
              ((H1 (profList S) w + r - 1 : Nat) : ℚ) *
                (∑ x : XVar (profList S) c,
                  (if (xType (profList S) c x).r = r - 1 ∧
                      r - 1 ≤ xLevel (profList S) c x ∧
                      xLevel (profList S) c x ≤ min 7 ((r - 1) + w - 1)
                    then (1 : ℚ) else 0) * xVal S c x) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hc1 : (xType (profList S) c x).r = r ∧
              r ≤ xLevel (profList S) c x ∧
              xLevel (profList S) c x ≤ min 7 (r + w - 1)
          · rw [if_pos hc1]
            by_cases hc2 : (xType (profList S) c x).r = r - 1 ∧
                r - 1 ≤ xLevel (profList S) c x ∧
                xLevel (profList S) c x ≤ min 7 ((r - 1) + w - 1)
            · rw [if_pos hc2, if_pos hc1, if_pos hc2]; ring
            · rw [if_neg hc2, if_pos hc1, if_neg hc2]; ring
          · by_cases hc2 : (xType (profList S) c x).r = r - 1 ∧
                r - 1 ≤ xLevel (profList S) c x ∧
                xLevel (profList S) c x ≤ min 7 ((r - 1) + w - 1)
            · rw [if_neg hc1, if_pos hc2, if_neg hc1, if_pos hc2]; ring
            · rw [if_neg hc1, if_neg hc2, if_neg hc1, if_neg hc2]; ring
        rw [hL, hsumR, hsumP]
        have hH1 := H1_profList_eq_gBand_one S hq hp6 hw1 hw6
        rw [hH1]
        have hm := GeneralProfileBands.gBandMacaulay S (by omega) (w := w) (r := r)
          (by omega) hw1
        have hmQ : (r : ℚ) * (GeneralProfileBands.gBand S w r : ℚ) ≤
            ((GeneralProfileBands.gBand S w 1 + r - 1 : Nat) : ℚ) *
              (GeneralProfileBands.gBand S w (r - 1) : ℚ) := by
          exact_mod_cast hm
        linarith

end

end Q7Small
end GeneralProfilesD7
