import NumericalSemigroup.Paper7Core
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper6Corrected
import NumericalSemigroup.BoundedWilf
import NumericalSemigroup.N2FinalConditional

/-!
# Paper 7, Sections 3--5: conductor truncation, profile bound, top-heavy theorem

This file formalizes:

* `lem:truncation` (general conductor truncation `T` at depth `q >= 4`);
* `lem:truncinv` and `lem:truncW` (all exact invariant and Wilf differences
  without assuming `p_{q-1} = 0`, extending `GeneralTruncation` which treated
  the constrained case `p_{q-1} = 0`);
* `lem:profile` (sharp profile lower bound for the truncation);
* `cor:conctrunc` (concentrated truncation and the `F`, `G_q`, `R_q`
  recurrence);
* `thm:topheavy` (every minimal-depth counterexample has `q >= 4` and
  `alpha_q >= 1`), conditional only on the explicit recalled
  `RecQ3W0Nonneg` (Eliahou--Fromentin Theorem 1.3, depth-three `W_0 >= 0`).

All declarations below are proved on the project `NS` base without `sorry`,
`native_decide`, or new axioms.
-/

open scoped BigOperators

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper7

open GeneralTruncation GeneralQ4Reductions

noncomputable section

/-- Below the top index, `alpha` is the cardinality of the corresponding
Apéry level. -/
lemma alpha_eq_Xlevel_card (S : NS) {i : ℕ} (hi : i < S.q) :
    S.alpha i = (S.Xlevel i).card := by
  simp [NS.alpha, hi]

/-- At the top index, `alpha` counts decomposable Apéry elements. -/
lemma alpha_q_eq_XqMinusP_card (S : NS) :
    S.alpha S.q = S.XqMinusP.card := by
  simp [NS.alpha]

/-- The zeroth Apéry level is the singleton `{0}`. -/
lemma alpha_zero (S : NS) (hq : 1 ≤ S.q) : S.alpha 0 = 1 :=
  N2Assembly.alpha_zero_NS S hq

/-- Level one has one fewer Apéry element than primitive element. -/
lemma alpha_one_eq (S : NS) (hq : 2 ≤ S.q) :
    S.alpha 1 = S.p 1 - 1 := by
  have h := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq
  omega

/-- In levels `2,...,q-1`, every primitive is Apéry, so `p_i ≤ alpha_i`. -/
lemma p_le_alpha (S : NS) {i : ℕ} (hi : 2 ≤ i) (hiq : i ≤ S.q - 1) :
    S.p i ≤ S.alpha i := by
  rw [alpha_eq_Xlevel_card S (by omega : i < S.q)]
  exact Finset.card_le_card (GeneralQ4Reductions.Plevel_subset_Xlevel_of_two_le S hi)

/-- The old last left level is contained in `Pleft`. -/
lemma Plevel_pred_subset_Pleft (S : NS) (hq : 2 ≤ S.q) :
    S.Plevel (S.q - 1) ⊆ S.Pleft := by
  intro x hx
  exact (S.mem_Pleft).2 ⟨(S.mem_Plevel).1 hx |>.2.2,
    GeneralProfileBands.Plevel_lt_conductor_gen (by omega) (by omega) hx⟩

/-- Left primitives of the truncation are the old left primitives outside
level `q-1`; no vanishing assumption on that level is needed. -/
lemma truncNS_Pleft_sdiff (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).Pleft = S.Pleft \ S.Plevel (S.q - 1) := by
  classical
  ext x
  constructor
  · intro hxT
    have hxT' := ((truncNS S hq).mem_Pleft).1 hxT
    have hxprimT := ((truncNS S hq).mem_primitives).1 hxT'.1
    have hxcT : x < (truncNS S hq).conductor := hxT'.2
    rw [truncNS_conductor] at hxcT
    have hxprimS := (isPrimitive_truncNS_of_lt S hq hxcT).1 hxprimT
    have hxP : x ∈ S.Pleft := (S.mem_Pleft).2
      ⟨(S.mem_primitives).2 hxprimS, by
        have := Nat.sub_lt S.conductor_pos S.mult_pos
        omega⟩
    refine Finset.mem_sdiff.mpr ⟨hxP, ?_⟩
    intro hxlev
    have hge := (inLevel_pred_q_iff S (by omega)).1
      ((S.mem_Plevel).1 hxlev).2.1 |>.1
    omega
  · intro hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxnot⟩
    have hxP' := (S.mem_Pleft).1 hxP
    have hxprimS := (S.mem_primitives).1 hxP'.1
    have hxcS : x < S.conductor := hxP'.2
    have hxltcut : x < S.conductor - S.mult := by
      by_contra hnot
      have hge : S.conductor - S.mult ≤ x := Nat.le_of_not_gt hnot
      have hlev : S.inLevel (S.q - 1) x :=
        (inLevel_pred_q_iff S (by omega)).2 ⟨hge, hxcS⟩
      exact hxnot ((S.mem_Plevel).2 ⟨hxprimS.1, hlev, hxP'.1⟩)
    have hxprimT := (isPrimitive_truncNS_of_lt S hq hxltcut).2 hxprimS
    exact ((truncNS S hq).mem_Pleft).2
      ⟨((truncNS S hq).mem_primitives).2 hxprimT, by
        rw [truncNS_conductor]
        exact hxltcut⟩

/-- The number of left primitives drops exactly by `p_{q-1}`. -/
lemma truncNS_Pleft_card (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).Pleft.card = S.Pleft.card - S.p (S.q - 1) := by
  rw [truncNS_Pleft_sdiff S hq]
  exact Finset.card_sdiff_of_subset (Plevel_pred_subset_Pleft S (by omega))

/-- Apéry counts in levels at most `q-2` are unchanged by truncation. -/
lemma truncNS_alpha_eq_of_le_q_sub_two (S : NS) (hq : 4 ≤ S.q)
    {i : ℕ} (hi : i ≤ S.q - 2) :
    (truncNS S hq).alpha i = S.alpha i := by
  have hTq := truncNS_q S hq
  rw [alpha_eq_Xlevel_card _ (by omega : i < (truncNS S hq).q),
    alpha_eq_Xlevel_card S (by omega : i < S.q),
    truncNS_Xlevel_eq S hq hi]

/-- The decomposable top Apéry elements of `T` are exactly the old level
`q-1` Apéry elements which were not primitive in `S`. -/
lemma truncNS_XqMinusP_eq_sdiff (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).XqMinusP =
      S.Xlevel (S.q - 1) \ S.Plevel (S.q - 1) := by
  classical
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have hcutadd := conductor_sub_mult_add_mult S (by omega)
  ext x
  constructor
  · intro hx
    have hx' : x ∈ T.Xlevel T.q ∧ x ∉ T.primitives := by
      unfold NS.XqMinusP at hx
      exact Finset.mem_filter.mp hx
    have hxlT := (T.mem_Xlevel).1 hx'.1
    have hapT := hxlT.1
    have hlevT := hxlT.2
    rw [T.inLevel_q_iff, truncNS_conductor, truncNS_mult] at hlevT
    have hxge : S.conductor - S.mult ≤ x := hlevT.1
    have hxltS : x < S.conductor := by
      have := hlevT.2
      rwa [hcutadd] at this
    have hxS : x ∈ S := by
      by_contra hxnotS
      exact hx'.2 ((T.mem_primitives).2
        (truncNS_isPrimitive_of_top_notMem S hq hxge hxltS hxnotS))
    have hlevS : S.inLevel (S.q - 1) x :=
      (inLevel_pred_q_iff S (by omega)).2 ⟨hxge, hxltS⟩
    have hapS : S.IsApery x := by
      have hapT' := (T.mem_apery).1 hapT
      unfold NS.IsApery at hapT'
      rw [show T.mult = S.mult from truncNS_mult S hq] at hapT'
      refine ⟨hxS, ?_⟩
      rcases hapT'.2 with hlt | hnot
      · exact Or.inl hlt
      · right
        intro hxmS
        have hxm_lt : x - S.mult < S.conductor - S.mult := by
          by_cases hxmcase : x < S.mult
          · have h0 : x - S.mult = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hxmcase)
            rw [h0]
            exact conductor_sub_mult_pos S (by omega)
          · have hge : S.mult ≤ x := Nat.le_of_not_gt hxmcase
            have hposx : 0 < x := lt_of_lt_of_le S.mult_pos hge
            have hsub : x - S.mult < x := Nat.sub_lt hposx S.mult_pos
            omega
        exact hnot ((truncNS_eq_of_lt hq hxm_lt).2 hxmS)
    refine Finset.mem_sdiff.mpr ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 hapS, hlevS⟩, ?_⟩
    intro hxP
    have hprimS := (S.mem_primitives).1 ((S.mem_Plevel).1 hxP).2.2
    apply hx'.2
    rw [T.mem_primitives]
    refine ⟨truncNS_mem_of_cut_le hq hxge, hprimS.2.1, ?_⟩
    intro y z hyT hzT hyp hzp heq
    have hyge_m : S.mult ≤ y := by
      have := T.mult_le hyT hyp
      rwa [truncNS_mult] at this
    have hzge_m : S.mult ≤ z := by
      have := T.mult_le hzT hzp
      rwa [truncNS_mult] at this
    have hylt : y < S.conductor - S.mult := by
      by_contra hnot
      have : S.conductor - S.mult ≤ y := Nat.le_of_not_gt hnot
      omega
    have hzlt : z < S.conductor - S.mult := by
      by_contra hnot
      have : S.conductor - S.mult ≤ z := Nat.le_of_not_gt hnot
      omega
    exact hprimS.2.2 y z ((truncNS_eq_of_lt hq hylt).1 hyT)
      ((truncNS_eq_of_lt hq hzlt).1 hzT) hyp hzp heq
  · intro hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx, hxnotP⟩
    have hx' := (S.mem_Xlevel).1 hx
    have hapS := hx'.1
    have hapS' := (S.mem_apery).1 hapS
    have hlevS := hx'.2
    have hiler := (inLevel_pred_q_iff S (by omega)).1 hlevS
    rcases hiler with ⟨hxge, hxltS⟩
    have hxTapery : x ∈ T.apery := by
      rw [T.mem_apery]
      unfold NS.IsApery
      refine ⟨truncNS_mem_of_cut_le hq hxge, ?_⟩
      rw [show T.mult = S.mult from truncNS_mult S hq]
      rcases hapS'.2 with hlt | hnot
      · exact Or.inl hlt
      · right
        intro hxmT
        have hxm_lt : x - S.mult < S.conductor - S.mult := by
          by_cases hxmcase : x < S.mult
          · have h0 : x - S.mult = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hxmcase)
            rw [h0]
            exact conductor_sub_mult_pos S (by omega)
          · have hge : S.mult ≤ x := Nat.le_of_not_gt hxmcase
            have hposx : 0 < x := lt_of_lt_of_le S.mult_pos hge
            have hsub : x - S.mult < x := Nat.sub_lt hposx S.mult_pos
            have hcut := conductor_sub_mult_eq S (by omega)
            omega
        exact hnot ((truncNS_eq_of_lt hq hxm_lt).1 hxmT)
    have hlevT : T.inLevel T.q x := by
      rw [T.inLevel_q_iff, truncNS_conductor, truncNS_mult]
      exact ⟨hxge, by rwa [hcutadd]⟩
    have hxTlevel : x ∈ T.Xlevel T.q :=
      (T.mem_Xlevel).2 ⟨hxTapery, hlevT⟩
    have hxnotprimT : x ∉ T.primitives := by
      intro hprimTmem
      have hprimT := (T.mem_primitives).1 hprimTmem
      have hprimS : S.IsPrimitive x := by
        refine ⟨hapS'.1, hprimT.2.1, ?_⟩
        intro y z hy hz hyp hzp heq
        have hyge_m : S.mult ≤ y := S.mult_le hy hyp
        have hzge_m : S.mult ≤ z := S.mult_le hz hzp
        have hylt : y < S.conductor - S.mult := by
          by_contra hnot
          have hygecut : S.conductor - S.mult ≤ y := Nat.le_of_not_gt hnot
          have hsum : S.conductor ≤ y + z := by omega
          omega
        have hzlt : z < S.conductor - S.mult := by
          by_contra hnot
          have hzgecut : S.conductor - S.mult ≤ z := Nat.le_of_not_gt hnot
          have hsum : S.conductor ≤ y + z := by omega
          omega
        have hyT := (truncNS_eq_of_lt hq hylt).2 hy
        have hzT := (truncNS_eq_of_lt hq hzlt).2 hz
        exact hprimT.2.2 y z hyT hzT hyp hzp heq
      exact hxnotP ((S.mem_Plevel).2
        ⟨hapS'.1, hlevS, (S.mem_primitives).2 hprimS⟩)
    unfold NS.XqMinusP
    exact Finset.mem_filter.mpr ⟨hxTlevel, hxnotprimT⟩

/-- The last preserved-range Apéry count decreases exactly by `p_{q-1}`. -/
lemma truncNS_alpha_pred (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).alpha (S.q - 1) =
      S.alpha (S.q - 1) - S.p (S.q - 1) := by
  have hTq := truncNS_q S hq
  have hcard : (S.Xlevel (S.q - 1) \ S.Plevel (S.q - 1)).card =
      (S.Xlevel (S.q - 1)).card - (S.Plevel (S.q - 1)).card :=
    Finset.card_sdiff_of_subset (GeneralQ4Reductions.Plevel_subset_Xlevel_of_two_le S (by omega))
  rw [show (truncNS S hq).alpha (S.q - 1) =
      (truncNS S hq).XqMinusP.card by
        rw [show S.q - 1 = (truncNS S hq).q from hTq.symm]
        exact alpha_q_eq_XqMinusP_card _,
    truncNS_XqMinusP_eq_sdiff S hq, hcard,
    ← alpha_eq_Xlevel_card S (by omega : S.q - 1 < S.q)]
  rfl


/-- Proposition 4.5 in the Paper 7 notation: `d_q = H + alpha_q`. -/
lemma dq_eq_H_add_alpha_q (S : NS) (hq : 2 ≤ S.q) :
    S.dq = H S + S.alpha S.q := by
  rw [N2Assembly.dq_eq_sum_alpha S hq]
  unfold H
  rw [Finset.sum_range_succ]

/-- The last left-level Apéry count is a summand of `H`. -/
lemma alpha_pred_le_H (S : NS) (hq : 2 ≤ S.q) :
    S.alpha (S.q - 1) ≤ H S := by
  unfold H
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

/-- In particular `p_{q-1} ≤ H` for depth at least three. -/
lemma p_pred_le_H (S : NS) (hq : 3 ≤ S.q) :
    S.p (S.q - 1) ≤ H S :=
  le_trans (p_le_alpha S (i := S.q - 1) (by omega) (le_refl _))
    (alpha_pred_le_H S (by omega))

/-- The old last left level has at most `n` elements. -/
lemma p_pred_le_Pleft_card (S : NS) (hq : 2 ≤ S.q) :
    S.p (S.q - 1) ≤ S.Pleft.card := by
  exact Finset.card_le_card (Plevel_pred_subset_Pleft S hq)

/-- The top decomposable count of the truncation is `H-p_{q-1}`. -/
lemma truncNS_dq (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).dq = H S - S.p (S.q - 1) := by
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have h := N2Assembly.dq_eq_sum_alpha T (by rw [hTq]; omega)
  rw [hTq, Nat.sub_add_cancel (by omega : 1 ≤ S.q)] at h
  rw [h]
  have hsum : (∑ i ∈ Finset.range (S.q - 1), T.alpha i) =
      ∑ i ∈ Finset.range (S.q - 1), S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact truncNS_alpha_eq_of_le_q_sub_two S hq (by
      have := Finset.mem_range.mp hi
      omega)
  unfold H
  rw [show Finset.range S.q = Finset.range ((S.q - 1) + 1) by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ S.q)]]
  simp only [Finset.sum_range_succ]
  rw [hsum, truncNS_alpha_pred S hq]
  have hp := p_le_alpha S (show 2 ≤ S.q - 1 by omega) (le_refl _)
  omega

/-- The new last profile entry is `p_{q-1}+p_q+alpha_q`. -/
lemma truncNS_p_pred (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).p (S.q - 1) =
      S.p (S.q - 1) + S.p S.q + S.alpha S.q := by
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have hT := T.p_q_add_dq
  have hS := S.p_q_add_dq
  rw [hTq, truncNS_mult, truncNS_dq S hq] at hT
  rw [dq_eq_H_add_alpha_q S (by omega)] at hS
  have hpH := p_pred_le_H S (by omega)
  omega

/-- Exact difference of left-part cardinalities under truncation:
`|L(S)|-|L(T)|=H`, with no hypothesis on `p_{q-1}`. -/
lemma truncNS_L_card_diff (S : NS) (hq : 4 ≤ S.q) :
    (S.L.card : ℤ) - ((truncNS S hq).L.card : ℤ) = (H S : ℤ) := by
  rw [show (H S : ℤ) = ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ) by
    unfold H
    rw [Nat.cast_sum]]
  set T := truncNS S hq
  have hq1 : 2 ≤ S.q := by omega
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have hqpos : 1 ≤ S.q := by omega
  have hLS := N2Assembly.L_card_eq_sum_alpha S hq1
  have hLT := N2Assembly.L_card_eq_sum_alpha T (by rw [hTq]; omega)
  rw [hTq] at hLT
  have hα : ∀ i ∈ Finset.range (S.q - 1), T.alpha i = S.alpha i := by
    intro i hi
    exact truncNS_alpha_eq_of_le_q_sub_two S hq (by
      have := Finset.mem_range.mp hi
      omega)
  have hLSZ : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q, ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hLS, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, Nat.cast_sub hi_le]
  have hLTZ : (T.L.card : ℤ) =
      ∑ i ∈ Finset.range (S.q - 1),
        (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (T.alpha i : ℤ) := by
    rw [hLT, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ S.q - 1 := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hcoef : (((S.q - 1) - i : ℕ) : ℤ) =
        ((S.q - 1 : ℕ) : ℤ) - (i : ℤ) := Nat.cast_sub hi_le
    rw [Nat.cast_mul, hcoef]
  have hLTZ' : (T.L.card : ℤ) =
      ∑ i ∈ Finset.range (S.q - 1),
        (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hLTZ]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hα i hi]
  have hqsub : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    rw [Nat.cast_sub hqpos]
    norm_num
  have hsum_split :
      (∑ i ∈ Finset.range S.q, ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) =
        (∑ i ∈ Finset.range (S.q - 1),
              ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) +
          1 * (S.alpha (S.q - 1) : ℤ) := by
    rw [show Finset.range S.q = Finset.range ((S.q - 1) + 1) by
      rw [Nat.sub_add_cancel hqpos]]
    rw [Finset.sum_range_succ]
    congr 1
    have hcoef : (S.q : ℤ) - ((S.q - 1 : ℕ) : ℤ) = 1 := by
      rw [hqsub]
      ring
    rw [hcoef]
  have hdiff :
      (∑ i ∈ Finset.range (S.q - 1),
          ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) -
        (∑ i ∈ Finset.range (S.q - 1),
          (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) =
        ∑ i ∈ Finset.range (S.q - 1), (S.alpha i : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hqsub]
    ring
  have hRsplit :
      (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) =
        (∑ i ∈ Finset.range (S.q - 1), (S.alpha i : ℤ)) +
          (S.alpha (S.q - 1) : ℤ) := by
    rw [show Finset.range S.q = Finset.range ((S.q - 1) + 1) by
      rw [Nat.sub_add_cancel hqpos]]
    rw [Finset.sum_range_succ]
  rw [hLSZ, hLTZ', hsum_split]
  have harr :
      (∑ i ∈ Finset.range (S.q - 1),
          ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) +
        1 * (S.alpha (S.q - 1) : ℤ) -
        (∑ i ∈ Finset.range (S.q - 1),
          (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) =
      ((∑ i ∈ Finset.range (S.q - 1),
            ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) -
          (∑ i ∈ Finset.range (S.q - 1),
            (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))) +
        (S.alpha (S.q - 1) : ℤ) := by ring
  rw [harr, hdiff, hRsplit]

/-- Truncation increases the embedding dimension exactly by `alpha_q`. -/
lemma truncNS_embeddingDim (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).embeddingDim = S.embeddingDim + S.alpha S.q := by
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have heS := S.embeddingDim_eq_Pleft_add_pq
  have heT := T.embeddingDim_eq_Pleft_add_pq
  rw [hTq, truncNS_p_pred S hq, truncNS_Pleft_card S hq] at heT
  have hpn := p_pred_le_Pleft_card S (by omega)
  omega

/-- The exact `W_0` difference from Paper 7, `lem:truncW`. -/
lemma truncNS_W0_sub (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (truncNS S hq).W0 =
      (S.p (S.q - 1) : ℤ) * (S.L.card : ℤ) +
        ((S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) - 1) * (H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (S.p (S.q - 1) : ℤ) := by
  set T := truncNS S hq
  have hL := truncNS_L_card_diff S hq
  have hLS : (S.L.card : ℤ) = (T.L.card : ℤ) + (H S : ℤ) := by linarith
  have hpn := p_pred_le_Pleft_card S (by omega)
  have hpH := p_pred_le_H S (by omega)
  have hP : (T.Pleft.card : ℤ) =
      (S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) := by
    rw [truncNS_Pleft_card S hq, Nat.cast_sub hpn]
  have hQ : (T.q : ℤ) = (S.q : ℤ) - 1 := by
    rw [truncNS_q S hq, Nat.cast_sub (by omega : 1 ≤ S.q)]
    norm_num
  have hRho : (T.rho : ℤ) = (S.rho : ℤ) := by rw [truncNS_rho S hq]
  have hTdq : (T.dq : ℤ) = (H S : ℤ) - (S.p (S.q - 1) : ℤ) := by
    rw [truncNS_dq S hq, Nat.cast_sub hpH]
  have hSdqNat := dq_eq_H_add_alpha_q S (by omega)
  have hSdq : (S.dq : ℤ) = (H S : ℤ) + (S.alpha S.q : ℤ) := by
    rw [hSdqNat, Nat.cast_add]
  unfold NS.W0
  rw [hP, hQ, hRho, hTdq, hSdq, hLS]
  ring

/-- The exact Wilf-number difference from Paper 7, `lem:truncW`. -/
lemma truncNS_W_sub (S : NS) (hq : 4 ≤ S.q) :
    S.W - (truncNS S hq).W =
      (S.embeddingDim : ℤ) * (H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * ((truncNS S hq).L.card : ℤ) := by
  set T := truncNS S hq
  have hL := truncNS_L_card_diff S hq
  have hLS : (S.L.card : ℤ) = (T.L.card : ℤ) + (H S : ℤ) := by linarith
  have he : (T.embeddingDim : ℤ) =
      (S.embeddingDim : ℤ) + (S.alpha S.q : ℤ) := by
    rw [truncNS_embeddingDim S hq, Nat.cast_add]
  have hmc : S.mult ≤ S.conductor := by
    have := conductor_sub_mult_pos S (show 2 ≤ S.q by omega)
    omega
  have hc : (T.conductor : ℤ) = (S.conductor : ℤ) - (S.mult : ℤ) := by
    rw [truncNS_conductor S hq, Nat.cast_sub hmc]
  unfold NS.W
  rw [he, hLS, hc]
  ring

/-- Natural-number form of the left-part difference:
`|L(T)| = |L(S)| - H`. -/
lemma truncNS_L_card_nat (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).L.card = S.L.card - H S := by
  set T := truncNS S hq
  have hL := truncNS_L_card_diff S hq
  have hHleZ : (H S : ℤ) ≤ (S.L.card : ℤ) := by
    have : (0 : ℤ) ≤ (T.L.card : ℤ) := by positivity
    linarith
  have hHle : H S ≤ S.L.card := by exact_mod_cast hHleZ
  have hTZ : (T.L.card : ℤ) = (S.L.card : ℤ) - (H S : ℤ) := by linarith
  have hnat : ((S.L.card - H S : ℕ) : ℤ) = (T.L.card : ℤ) := by
    rw [Nat.cast_sub hHle]
    linarith
  exact_mod_cast hnat.symm

/-- Natural-number form of the left-primitive difference:
`n(T) = n(S) - p_{q-1}`. -/
lemma truncNS_n (S : NS) (hq : 4 ≤ S.q) :
    n (truncNS S hq) = n S - S.p (S.q - 1) := by
  unfold n
  rw [truncNS_Pleft_card S hq]

/-- **Lemma `lem:truncinv`**, with all five invariant comparisons and the
already-known depth comparison, for an arbitrary depth-`q ≥ 4` semigroup. -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := truncNS S hq
    T.q = S.q - 1 ∧
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - H S ∧
    (S.L.card : ℤ) - (T.L.card : ℤ) = (H S : ℤ) ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    n T = n S - S.p (S.q - 1) ∧
    T.Pleft.card = S.Pleft.card - S.p (S.q - 1) := by
  intro T
  exact ⟨truncNS_q S hq, truncNS_p_pred S hq, truncNS_alpha_pred S hq,
    truncNS_L_card_nat S hq, truncNS_L_card_diff S hq,
    truncNS_embeddingDim S hq, truncNS_n S hq, truncNS_Pleft_card S hq⟩

/-- **Lemma `lem:truncW`**: both exact Wilf differences under conductor
truncation, without assuming `p_{q-1}=0`. -/
theorem lem_truncW (S : NS) (hq : 4 ≤ S.q) :
    let T := truncNS S hq
    S.W0 - T.W0 =
      (S.p (S.q - 1) : ℤ) * (S.L.card : ℤ) +
        ((S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) - 1) * (H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (S.p (S.q - 1) : ℤ) ∧
    S.W - T.W =
      (S.embeddingDim : ℤ) * (H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * (T.L.card : ℤ) := by
  intro T
  exact ⟨truncNS_W0_sub S hq, truncNS_W_sub S hq⟩

end


/-- `lem:truncation` packaged: the conductor truncation `T` is a numerical
semigroup of depth `q-1` with the same `m` and `rho`, and its primitives and
Apéry elements agree with those of `S` in every level `0 <= j <= q-2`. -/
theorem lem_truncation (S : NS) (hq : 4 ≤ S.q) :
    let T := truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) := by
  intro T
  exact ⟨truncNS_mult S hq, truncNS_conductor S hq, truncNS_q S hq,
    truncNS_rho S hq, fun j hj => truncNS_Plevel_eq S hq hj,
    fun j hj => truncNS_Xlevel_eq S hq hj⟩

/-! ## The profile lower bound for the truncation (`lem:profile`) -/

/-- The left-part cardinality of the truncation in terms of the original
Apéry counts: `|L(T)| = ∑_{i=0}^{q-2} (q-1-i) α_i(S)`. -/
lemma truncNS_L_card_eq_sum (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).L.card =
      ∑ i ∈ Finset.range (S.q - 1), (S.q - 1 - i) * S.alpha i := by
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have h := N2Assembly.L_card_eq_sum_alpha T (by rw [hTq]; omega)
  rw [hTq] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ S.q - 2 := by
    have := Finset.mem_range.mp hi
    omega
  rw [truncNS_alpha_eq_of_le_q_sub_two S hq hile]

/-- **Lemma `lem:profile`**: for depth `q >= 4`,
`|L(T)| >= 1 + ∑_{j=1}^{q-2} (q-1-j) p_j`. -/
theorem lem_profile (S : NS) (hq : 4 ≤ S.q) :
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - j) * S.p j ≤
      (truncNS S hq).L.card := by
  set T := truncNS S hq
  have hq2 : 2 ≤ S.q := by omega
  have h0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have hp1eq : S.p 1 = S.alpha 1 + 1 :=
    GeneralProfileBands.p_one_eq_alpha_one_add_one S hq2
  have hp1pos : 1 ≤ S.p 1 := by omega
  -- Cast the exact cardinality formula to `ℤ`.
  have hLZ : (T.L.card : ℤ) =
      ∑ i ∈ Finset.range (S.q - 1), (((S.q - 1 - i : ℕ) : ℤ) * (S.alpha i : ℤ)) := by
    rw [truncNS_L_card_eq_sum S hq, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul]
  have hsplit : Finset.range (S.q - 1) =
      insert 0 (insert 1 (Finset.Icc 2 (S.q - 2))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (S.q - 2)) := by simp
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 2) := by simp
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert h1not] at hLZ
  -- Simplify the `i = 0` and `i = 1` terms.
  have hcoef0 : ((S.q - 1 - 0 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ S.q)]; norm_num
  have hcoef1 : ((S.q - 1 - 1 : ℕ) : ℤ) = (S.q : ℤ) - 2 := by
    have : S.q - 1 - 1 = S.q - 2 := by omega
    rw [this, Nat.cast_sub (by omega : 2 ≤ S.q)]; norm_num
  have halpha1Z : (S.alpha 1 : ℤ) = (S.p 1 : ℤ) - 1 := by
    have := hp1eq
    have : (S.p 1 : ℤ) = (S.alpha 1 : ℤ) + 1 := by exact_mod_cast this
    linarith
  have hLZ' : (T.L.card : ℤ) =
      ((S.q : ℤ) - 1) + ((S.q : ℤ) - 2) * ((S.p 1 : ℤ) - 1) +
        ∑ i ∈ Finset.Icc 2 (S.q - 2),
          (((S.q - 1 - i : ℕ) : ℤ) * (S.alpha i : ℤ)) := by
    rw [hLZ, hcoef0, hcoef1, h0, halpha1Z]
    ring
  -- Tail inequality `∑ (q-1-i) p_i ≤ ∑ (q-1-i) α_i`.
  have htail : (∑ i ∈ Finset.Icc 2 (S.q - 2),
        (((S.q - 1 - i : ℕ) : ℤ) * (S.p i : ℤ))) ≤
      ∑ i ∈ Finset.Icc 2 (S.q - 2),
        (((S.q - 1 - i : ℕ) : ℤ) * (S.alpha i : ℤ)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hcoef : (0 : ℤ) ≤ ((S.q - 1 - i : ℕ) : ℤ) := by positivity
    have hp : (S.p i : ℤ) ≤ (S.alpha i : ℤ) := by
      exact_mod_cast (lem_alpha S hq2).2.2 i hi'.1 (by omega)
    exact mul_le_mul_of_nonneg_left hp hcoef
  -- Target right-hand side, cast to `ℤ`.
  have hIccsplit : Finset.Icc 1 (S.q - 2) =
      insert 1 (Finset.Icc 2 (S.q - 2)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have htargetZ : ((1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
        (S.q - 1 - j) * S.p j : ℕ) : ℤ) =
      1 + ((S.q : ℤ) - 2) * (S.p 1 : ℤ) +
        ∑ i ∈ Finset.Icc 2 (S.q - 2),
          (((S.q - 1 - i : ℕ) : ℤ) * (S.p i : ℤ)) := by
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 2) := by simp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, hIccsplit, Finset.sum_insert hnot1]
    have hcoef1' : ((S.q - 1 - 1 : ℕ) : ℤ) = (S.q : ℤ) - 2 := hcoef1
    rw [Nat.cast_mul, hcoef1']
    push_cast
    ring
  -- Arithmetic identity linking the two sides.
  have harith : ((S.q : ℤ) - 1) + ((S.q : ℤ) - 2) * ((S.p 1 : ℤ) - 1) =
      1 + ((S.q : ℤ) - 2) * (S.p 1 : ℤ) := by ring
  have hZle : ((1 + ∑ j ∈ Finset.Icc 1 (S.q - 2),
        (S.q - 1 - j) * S.p j : ℕ) : ℤ) ≤ (T.L.card : ℤ) := by
    rw [htargetZ, hLZ']
    linarith
  exact_mod_cast hZle

/-! ## Concentrated truncation (`cor:conctrunc`) -/

/-- A concentrated semigroup has no primitive element in its last left level. -/
lemma concentrated_p_last (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) : S.p (S.q - 1) = 0 :=
  Paper6Corrected.p_eq_zero_of_concentrated hconc (by omega) (by omega)

/-- Conductor truncation preserves concentration and all Apéry counts through
level `q-1`; it also preserves the number `n` of left primitives. -/
theorem concentrated_trunc_invariants (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) :
    let T := GeneralTruncation.truncNS S hq
    Paper6Corrected.IsConcentrated T ∧ T.q = S.q - 1 ∧
      T.Pleft.card = S.Pleft.card ∧
      ∀ i : ℕ, i ≤ S.q - 1 → T.alpha i = S.alpha i := by
  let T := GeneralTruncation.truncNS S hq
  have hplast := concentrated_p_last S hq hconc
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTq2 : 2 ≤ T.q := by omega
  have hTconc : Paper6Corrected.IsConcentrated T := by
    rw [Paper6Corrected.isConcentrated_iff_profile T hTq2]
    intro j hj2 hjlt
    have hjle : j ≤ S.q - 2 := by omega
    rw [GeneralTruncation.truncNS_p_eq S hq hjle]
    exact Paper6Corrected.p_eq_zero_of_concentrated hconc hj2 (by omega)
  have hP : T.Pleft = S.Pleft := GeneralTruncation.truncNS_Pleft S hq hplast
  exact ⟨hTconc, hTq, by rw [hP],
    fun i hi => GeneralTruncation.truncNS_alpha_eq S hq hplast hi⟩

/-- Under concentration, truncation changes `F = W_0 - rho` by exactly
`(n-1)H - q α_q`. -/
theorem concentrated_trunc_F (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) :
    let T := GeneralTruncation.truncNS S hq
    F S - F T = ((S.Pleft.card : ℤ) - 1) * (H S : ℤ) -
      (S.q : ℤ) * (S.alpha S.q : ℤ) := by
  let T := GeneralTruncation.truncNS S hq
  have hplast := concentrated_p_last S hq hconc
  have hW := GeneralTruncation.truncNS_W0_sub S hq hplast
  have hr : T.rho = S.rho := GeneralTruncation.truncNS_rho S hq
  have hcast : (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) = (H S : ℤ) := by
    rw [H, Nat.cast_sum]
  dsimp only
  unfold F
  rw [hr]
  rw [hcast] at hW
  linarith

/-- Pascal's rule gives the one-step difference of the paper's closed-form
profile threshold `Φ_q(n) = n^2 - C(n+q-2,q-1)`. -/
lemma paperPhi_sub_pred (q n : ℕ) (hq : 4 ≤ q) :
    paperPhi (q - 1) n - paperPhi q n =
      (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  have hp := Nat.choose_succ_succ (n + q - 3) (q - 2)
  simp only [Nat.succ_eq_add_one] at hp
  have harg : n + q - 3 + 1 = n + q - 2 := by omega
  have hk : q - 2 + 1 = q - 1 := by omega
  rw [harg, hk] at hp
  have hpZ : (Nat.choose (n + q - 2) (q - 1) : ℤ) =
      (Nat.choose (n + q - 3) (q - 2) : ℤ) +
        (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
    exact_mod_cast hp
  have harg' : n + (q - 1) - 2 = n + q - 3 := by omega
  have hk' : q - 1 - 1 = q - 2 := by omega
  unfold paperPhi
  rw [harg', hk']
  linarith

/-- The closed-form threshold agrees with the project's general profile
threshold `FinalConditional.Phi` whenever the latter's closed form holds
(`q >= 4`). -/
lemma paperPhi_eq_finalConditional (q n : ℕ) (hq : 4 ≤ q) :
    paperPhi q n = FinalConditional.Phi q n :=
  (GeneralProfileBands.Phi_closed_form q n hq).symm

/-- **Corollary `cor:conctrunc`**: a concentrated semigroup of depth `q >= 4`
has concentrated truncation `T` of depth `q-1`, with the same `n` and
`α_i(T) = α_i(S)` for `0 <= i <= q-1`, and satisfies
`F(S) - F(T) = (n-1)H - q α_q` and `G_q(S) = G_{q-1}(T) + R_q`. -/
theorem cor_conctrunc (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) :
    let T := GeneralTruncation.truncNS S hq
    Paper6Corrected.IsConcentrated T ∧ T.q = S.q - 1 ∧
      T.Pleft.card = S.Pleft.card ∧
      (∀ i : ℕ, i ≤ S.q - 1 → T.alpha i = S.alpha i) ∧
      F S - F T = ((S.Pleft.card : ℤ) - 1) * (H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
      G S.q S = G (S.q - 1) T + R S := by
  let T := GeneralTruncation.truncNS S hq
  obtain ⟨hc, htq, hP, ha⟩ := concentrated_trunc_invariants S hq hconc
  have hF := concentrated_trunc_F S hq hconc
  have hPhi := paperPhi_sub_pred S.q S.Pleft.card hq
  have hG : G S.q S = G (S.q - 1) T + R S := by
    unfold G R
    rw [hP]
    have hF' := hF
    dsimp only at hF'
    linarith [hF', hPhi]
  exact ⟨hc, htq, hP, ha, hF, hG⟩

/-! ## Top-heavy counterexamples (`thm:topheavy`) -/

/-- A negative Wilf number is impossible in depth at most three, assuming
only the recalled depth-three bound `RecQ3W0Nonneg`; depths one and two are
unconditional. -/
theorem depth_ge_four_of_W_neg (h3 : RecQ3W0Nonneg) (S : NS)
    (hW : S.W < 0) : 4 ≤ S.q := by
  by_contra hnot
  have hqle : S.q ≤ 3 := by omega
  by_cases hq2 : S.q ≤ 2
  · exact (not_le_of_gt hW) (BoundedWilf.wilf_nonneg_q_le_two S hq2)
  · have hq3 : S.q = 3 := by omega
    have hW0 : 0 ≤ S.W0 := h3 S hq3
    exact (not_le_of_gt hW) (FinalConditional.W_nonneg_of_W0_nonneg S hW0)

/-- At depth at least two the left-primitive count is positive. -/
lemma one_le_Pleft_card (S : NS) (hq : 2 ≤ S.q) : 1 ≤ S.Pleft.card :=
  Finset.card_pos.mpr ⟨S.mult, GeneralProfileBands.mult_mem_Pleft_gen hq⟩

/-- The lower-level Apéry count is positive at every positive depth. -/
lemma one_le_H (S : NS) (hq : 1 ≤ S.q) : 1 ≤ H S := by
  have h0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S hq
  have hmem : 0 ∈ Finset.range S.q := Finset.mem_range.mpr (by omega)
  have hle : S.alpha 0 ≤ H S := by
    unfold H
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (S.alpha i)) hmem
  omega

/-- If `α_q = 0`, the completion identity becomes `m = H + p_q`. -/
lemma mult_eq_H_add_p_of_alpha_top_zero (S : NS) (hq : 2 ≤ S.q)
    (ha : S.alpha S.q = 0) : S.mult = H S + S.p S.q := by
  have hdq := N2Assembly.dq_eq_sum_alpha S hq
  rw [Finset.sum_range_succ] at hdq
  have hp := S.p_q_add_dq
  unfold H
  omega

/-- If `α_q = 0`, then `e H - m = (n-1)H + p_q(H-1) >= 0`. -/
lemma embedding_mul_H_sub_mult_nonneg (S : NS) (hq : 2 ≤ S.q)
    (ha : S.alpha S.q = 0) :
    0 ≤ (S.embeddingDim : ℤ) * (H S : ℤ) - (S.mult : ℤ) := by
  have hm := mult_eq_H_add_p_of_alpha_top_zero S hq ha
  have he := S.embeddingDim_eq_Pleft_add_pq
  have hn := one_le_Pleft_card S hq
  have hH := one_le_H S (by omega)
  have hnZ : (1 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast hn
  have hHZ : (1 : ℤ) ≤ (H S : ℤ) := by exact_mod_cast hH
  have hterm1 : 0 ≤ ((S.Pleft.card : ℤ) - 1) * (H S : ℤ) :=
    mul_nonneg (by linarith) (by positivity)
  have hterm2 : 0 ≤ (S.p S.q : ℤ) * ((H S : ℤ) - 1) :=
    mul_nonneg (by positivity) (by linarith)
  rw [he, hm]
  push_cast
  nlinarith

/-- Last step of `thm:topheavy`: if `α_q = 0` and the truncation has
nonnegative Wilf number, then the original Wilf number is nonnegative. -/
theorem W_nonneg_of_trunc_of_alpha_top_zero (S : NS) (hq : 4 ≤ S.q)
    (ha : S.alpha S.q = 0)
    (hT : 0 ≤ (GeneralTruncation.truncNS S hq).W)
    (hdiff : S.W - (GeneralTruncation.truncNS S hq).W =
      (S.embeddingDim : ℤ) * (H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * ((GeneralTruncation.truncNS S hq).L.card : ℤ)) :
    0 ≤ S.W := by
  have hbase := embedding_mul_H_sub_mult_nonneg S (by omega) ha
  rw [ha] at hdiff
  norm_num at hdiff
  linarith

/-- **Theorem `thm:topheavy`** (conditional on the explicit recalled
`RecQ3W0Nonneg` = Eliahou--Fromentin Theorem 1.3): every counterexample
`W(S) < 0` of minimal depth has `q >= 4` and `α_q >= 1`. -/
theorem thm_topheavy (h3 : RecQ3W0Nonneg) (S : NS)
    (hmin : IsMinimalCounterexample S) :
    4 ≤ S.q ∧ 1 ≤ S.alpha S.q := by
  have hq : 4 ≤ S.q := depth_ge_four_of_W_neg h3 S hmin.1
  let T := GeneralTruncation.truncNS S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTW : 0 ≤ T.W := by
    by_contra hnot
    have hneg : T.W < 0 := lt_of_not_ge hnot
    have hle := hmin.2 T hneg
    rw [hTq] at hle
    omega
  refine ⟨hq, ?_⟩
  by_contra hnot
  have ha : S.alpha S.q = 0 := by omega
  have hnonneg := W_nonneg_of_trunc_of_alpha_top_zero S hq ha hTW
    (truncNS_W_sub S hq)
  exact (not_le_of_gt hmin.1) hnonneg

end Paper7
end NumericalSemigroup
