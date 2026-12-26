import NumericalSemigroup.Paper6Q8Model
import NumericalSemigroup.N2Assembly

/-!
# Semigroup primal feasibility, objective bound and certificate soundness at `q = 8`

This file completes the semantic reduction of Paper 6, Lemma `lem:q8lp`:
* `xOf_rsum`, `hVal_xOf_eq_gBand`, `xOf_primal`: the semigroup point
  `xOf S` satisfies every constraint of `Primal`;
* `primalObj_xOf_eq`, `linConst_add_primalObj_eq_gap`: evaluation of the
  primal objective;
* `Pleft_card_add_Dtotal_le_mult`, `rounding_le_rho`: the rounding gain
  on open cells;
* `lp_objective_bound` and `gap_nonneg_of_dual`: a compressed dual
  certificate with margin `> -1` proves `W_0(S) >= Phi_8(n)`;
* `Q8CertCoverage` and `lem_q8lp_of_certCoverage`: the exact interface
  for the D6 certificate packages.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q8LP

noncomputable section

/-! ## `h_r^{(w)}` as a band count -/

/-- Truncated sum of exact strata with `j ∈ Jset` equals `h_r^{(w)}`. -/
lemma hVal_xOf_eq_gBand {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {w r : Nat} (hw : w ∈ (Finset.Icc 1 8 : Finset Nat))
    (hr : r ∈ (Finset.Icc 2 8 : Finset Nat)) :
    hVal (xOf S) rOf w r = (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hVal
  -- Swap the sums to expose the level `j` first.
  rw [Finset.sum_comm]
  have hstep : ∀ j ∈ Jset,
      (∑ τ : TypeIdx,
        if rOf τ = r ∧ j ≤ min 8 (r + w - 1) then xOf S τ j else 0) =
      if j ≤ min 8 (r + w - 1) then
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    intro j hj
    by_cases hcond : j ≤ min 8 (r + w - 1)
    · rw [if_pos hcond]
      have hcongr : (∑ τ : TypeIdx,
          if rOf τ = r ∧ j ≤ min 8 (r + w - 1) then xOf S τ j else 0) =
          ∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hτ : rOf τ = r <;> simp [hcond, hτ]
      rw [hcongr]
      exact sum_xOf_eq_gbeta hq hp7 hj hr
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro τ _
      have hnot : ¬ (rOf τ = r ∧ j ≤ min 8 (r + w - 1)) := by
        intro hh; exact hcond hh.2
      rw [if_neg hnot]
  rw [Finset.sum_congr rfl hstep]
  -- Use the truncation lemma for the sum of `gbeta`.
  have hMge : r ≤ min 8 (r + w - 1) := by
    rw [le_min_iff]
    constructor
    · exact (Finset.mem_Icc.mp hr).2
    · have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
      omega
  have hM8 : min 8 (r + w - 1) ≤ 8 := min_le_left _ _
  have hsum := gbeta_zero_terms_Jset hq hp7 hc hcont hα hr hMge hM8
  rw [hsum]
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ r)
    (by omega : 1 ≤ w)]
  have hqmin : min S.q (r + w - 1) = min 8 (r + w - 1) := by rw [hq]
  rw [hqmin, Nat.cast_sum]

/-! ## Exact-length capacity row -/

/-- Summing the primal variables over all types of length `r` is at most
`B_r = C(n+r-2, r)`. -/
lemma xOf_rsum {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {r : Nat} (hr : r ∈ (Finset.Icc 2 8 : Finset Nat)) :
    (∑ τ : TypeIdx, ∑ j ∈ Jset,
        if rOf τ = r then xOf S τ j else 0) ≤
      (Bchoose S.Pleft.card r : ℚ) := by
  classical
  have hswap : (∑ τ : TypeIdx, ∑ j ∈ Jset,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ Jset, ∑ τ : TypeIdx,
        if rOf τ = r then xOf S τ j else 0 := by
    exact Finset.sum_comm
  rw [hswap]
  have hgb : (∑ j ∈ Jset, ∑ τ : TypeIdx,
        if rOf τ = r then xOf S τ j else 0) =
      ∑ j ∈ Jset, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_eq_gbeta hq hp7 hj hr
  rw [hgb]
  have hr8 : r ≤ 8 := (Finset.mem_Icc.mp hr).2
  have hzero := gbeta_zero_terms_Jset hq hp7 hc hcont hα (M := 8) hr hr8 le_rfl
  have hleft : (∑ j ∈ Jset, (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ Jset, if j ≤ 8 then (Depth5Gen.gbeta S S.Pleft j r : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (Finset.mem_Icc.mp hj).2]
  rw [hleft, hzero]
  have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  have hle := GeneralProfileBands.sum_gbeta_le_choose_gen S hq2 (r := r) hr1
  have hgT : GeneralProfileBands.gT S r =
      ∑ j ∈ Finset.Icc r S.q, Depth5Gen.gbeta S S.Pleft j r := rfl
  have hsumIcc : (∑ j ∈ Finset.Icc r 8,
      (Depth5Gen.gbeta S S.Pleft j r : ℚ)) =
      ∑ j ∈ Finset.Icc r S.q, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    have hset : Finset.Icc r S.q = Finset.Icc r 8 := by rw [hq]
    rw [hset]
  rw [hsumIcc, ← Nat.cast_sum]
  unfold Bchoose
  exact_mod_cast le_trans (by
    rw [← hgT]; exact hle) le_rfl

/-! ## Level-one band identification and primal feasibility -/

/-- `H1Of (fun j => S.p j) w = h_1^{(w)}` for `1 <= w <= 8`. -/
lemma H1Of_prof_eq_gBand_one (S : NS) (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {w : Nat} (hw : 1 ≤ w) :
    H1Of (fun j => S.p j) w = GeneralProfileBands.gBand S w 1 := by
  classical
  unfold H1Of
  have hg := GeneralProfileBands.gBand_one_eq S (by omega : 2 ≤ S.q) hw
  rw [hg, hq]
  congr 1
  -- Compare `Icc 1 (min w 6)` and `Icc 1 (min 7 w)`, using `p 7 = 0`.
  by_cases hw6 : w ≤ 6
  · have h1 : min w 6 = w := min_eq_left hw6
    have h2 : min 7 w = w := min_eq_right (by omega)
    rw [h1, h2]
  · have hw7 : 7 ≤ w := by omega
    have h1 : min w 6 = 6 := min_eq_right (by omega)
    have h2 : min 7 w = 7 := min_eq_left hw7
    rw [h1, h2]
    have hI : Finset.Icc 1 7 = insert 7 (Finset.Icc 1 6) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (7 : Nat) ∉ Finset.Icc 1 6 := by
      rw [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hnot, hp7, zero_add]

/-- The semigroup-side primal vector `xOf S` satisfies all constraints of
`Primal` for any cell containing `α = ρ / m`. -/
theorem xOf_primal {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) :
    Primal S.Pleft.card rOf (loOf c) (hiOf c) (capOf S)
      (H1Of (fun j => S.p j)) (xOf S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Every type length is in `[2,8]`.
    intro τ
    exact rOf_mem τ
  · -- Nonnegativity.
    intro τ j
    unfold xOf
    by_cases h : j ∈ Jset <;> simp [h]
  · -- Support in the cell window.
    intro τ j hj hsupp
    exact xOf_eq_zero_of_outside hq hp7 hc hcont hα hj hsupp
  · -- Type capacity.
    intro τ
    exact xOf_cap hq hp7 τ
  · -- Exact-length capacity.
    intro r hr
    exact xOf_rsum hq hp7 hc hcont hα hr
  · -- Condensed Macaulay band inequalities.
    intro w hw r hr
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hr2le : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr8 : r ≤ 8 := (Finset.mem_Icc.mp hr).2
    have hr1 : 1 ≤ r := by omega
    have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
    have hval := hVal_xOf_eq_gBand hq hp7 hc hcont hα hw hr
    have hmaca := GeneralProfileBands.gBandMacaulay S hq2 hr1 hw1
    have hH1 := H1Of_prof_eq_gBand_one S hq hp7 hw1
    by_cases hr_eq : r = 2
    · subst r
      rw [if_pos rfl, hval, hH1]
      have hmQ : (2 : ℚ) * (GeneralProfileBands.gBand S w 2 : ℚ) ≤
          ((GeneralProfileBands.gBand S w 1 + 2 - 1 : Nat) : ℚ) *
            (GeneralProfileBands.gBand S w 1 : ℚ) := by
        exact_mod_cast hmaca
      have hnum : ((GeneralProfileBands.gBand S w 1 + 2 - 1 : Nat) : ℚ) =
          ((GeneralProfileBands.gBand S w 1 + 1 : Nat) : ℚ) := by
        congr 1
      rwa [hnum] at hmQ
    · have hrprev : r - 1 ∈ (Finset.Icc 2 8 : Finset Nat) := by
        rw [Finset.mem_Icc]; omega
      have hvalprev := hVal_xOf_eq_gBand hq hp7 hc hcont hα hw hrprev
      rw [if_neg hr_eq, hval, hvalprev, hH1]
      exact_mod_cast hmaca

/-! ## Evaluation of the objective -/

/-- Summing `xOf` over types at a fixed level gives `b_j`. -/
lemma sum_xOf_level_eq_bLevel {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) {j : Nat} (hj : j ∈ Jset) :
    (∑ τ : TypeIdx, xOf S τ j) = (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  have hrOf : ∀ τ : TypeIdx, rOf τ ∈ (Finset.Icc 2 8 : Finset Nat) := rOf_mem
  have h1 : (∑ τ : TypeIdx, xOf S τ j) =
      ∑ τ : TypeIdx, ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
        if rOf τ = r then xOf S τ j else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_eq_single (rOf τ)]
    · simp
    · intro r _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact False.elim (hnot (hrOf τ))
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
        ∑ τ : TypeIdx, if rOf τ = r then xOf S τ j else 0) =
      ∑ r ∈ (Finset.Icc 2 8 : Finset Nat),
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact sum_xOf_eq_gbeta hq hp7 hj hr
  rw [h2]
  unfold GeneralProfileBands.bLevel
  rw [Nat.cast_sum]
  have hsub : Finset.Icc 2 j ⊆ Finset.Icc 2 8 := by
    intro r hr; rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (Finset.mem_Icc.mp hj).2⟩
  symm
  exact Finset.sum_subset hsub (by
    intro r hr8 hrnot
    rw [Finset.mem_Icc] at hr8
    have hnotj : ¬ r ≤ j := by
      intro hle
      apply hrnot
      exact Finset.mem_Icc.mpr ⟨hr8.1, hle⟩
    have hjr : j < r := by omega
    have hrI : r ∈ (Finset.Icc 2 8 : Finset Nat) := Finset.mem_Icc.mpr hr8
    rw [gbeta_eq_zero_of_lt_level hq hp7 hc hcont hα hrI hj hjr]
    norm_num)

/-- Summing `xOf` over all types and levels gives `Dtotal S`. -/
lemma sum_xOf_eq_Dtotal {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) :
    (∑ τ : TypeIdx, ∑ j ∈ Jset, xOf S τ j) =
      (GeneralProfileBands.Dtotal S : ℚ) := by
  classical
  rw [Finset.sum_comm]
  have h1 : (∑ j ∈ Jset, ∑ τ : TypeIdx, xOf S τ j) =
      ∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_xOf_level_eq_bLevel hq hp7 hc hcont hα hj
  rw [h1]
  unfold GeneralProfileBands.Dtotal
  rw [Nat.cast_sum]
  have hset : Finset.Icc 2 S.q = Jset := by
    unfold Jset; rw [hq]
  rw [hset]

/-- Evaluation of the primal variable part of the LP objective. -/
lemma primalObj_xOf_eq {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) :
    primalObj S.Pleft.card c (xOf S) =
      (∑ j ∈ Jset,
        ((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) *
          (GeneralProfileBands.bLevel S j : ℚ)) +
      c.lam * (GeneralProfileBands.Dtotal S : ℚ) := by
  classical
  unfold primalObj
  rw [Finset.sum_comm]
  have hpoint : ∀ j ∈ Jset,
      (∑ τ : TypeIdx,
        (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam) * xOf S τ j) =
      (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam) *
        (GeneralProfileBands.bLevel S j : ℚ) := by
    intro j hj
    rw [← Finset.mul_sum, sum_xOf_level_eq_bLevel hq hp7 hc hcont hα hj]
  rw [Finset.sum_congr rfl hpoint]
  have hsplit : (∑ j ∈ Jset,
      (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + c.lam) *
        (GeneralProfileBands.bLevel S j : ℚ)) =
      (∑ j ∈ Jset,
        ((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) *
          (GeneralProfileBands.bLevel S j : ℚ)) +
      c.lam * (∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  have hD : (∑ j ∈ Jset, (GeneralProfileBands.bLevel S j : ℚ)) =
      (GeneralProfileBands.Dtotal S : ℚ) := by
    unfold GeneralProfileBands.Dtotal
    rw [Nat.cast_sum]
    have hset : Finset.Icc 2 S.q = Jset := by unfold Jset; rw [hq]
    rw [hset]
  rw [hD]

/-- `Lp S` truncated to levels `1..6` (since `p_7 = 0`). -/
lemma Lp_eq_Icc6 {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) :
    GeneralProfileBands.Lp S =
      ∑ j ∈ (Finset.Icc 1 6 : Finset Nat), (j - 1) * S.p j := by
  unfold GeneralProfileBands.Lp
  rw [hq]
  have hI : (Finset.Icc 1 7 : Finset Nat) = Finset.Icc 1 6 ∪ {7} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint (Finset.Icc 1 6 : Finset Nat) ({7} : Finset Nat) := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
    omega
  rw [hI, Finset.sum_union hdisj, Finset.sum_singleton]
  simp [hp7]

/-- The profile sum in `linConst` equals `Lp S`. -/
lemma linConst_p_sum {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) :
    (∑ j ∈ (Finset.Icc 1 6 : Finset Nat),
      (((j : ℚ) - 1) * (S.p j : ℚ))) =
      (GeneralProfileBands.Lp S : ℚ) := by
  classical
  have hcast := congrArg (fun n : Nat => (n : ℚ)) (Lp_eq_Icc6 hq hp7)
  rw [hcast, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.cast_mul]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hcastj : ((j - 1 : Nat) : ℚ) = (j : ℚ) - 1 := by
    rw [Nat.cast_sub hj1]; norm_num
  rw [hcastj]

/-- The constant part of the LP objective plus the primal objective equals
`W_0 - Phi_8(n) - (rho - lam*(n + D))`. -/
lemma linConst_add_primalObj_eq_gap {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) :
    linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
        (fun j => S.p j) c.lam +
      primalObj S.Pleft.card c (xOf S) =
      (S.W0 : ℚ) - (FinalConditional.Phi 8 S.Pleft.card : ℚ) -
        ((S.rho : ℚ) -
          c.lam * ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ))) := by
  classical
  have hprim := primalObj_xOf_eq hq hp7 hc hcont hα
  -- Expansion `W_0 - rho` from `GeneralProfileBands.expansion_beta`.
  have hWZ := GeneralProfileBands.expansion_beta S (by omega : 4 ≤ S.q)
  rw [hq] at hWZ
  have hWQ : (S.W0 : ℚ) - (S.rho : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 7 -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) +
        ∑ j ∈ Jset,
          (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) *
            (GeneralProfileBands.bLevel S j : ℚ)) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) hWZ
    push_cast at h
    -- `Finset.Icc 2 8` is `Jset`.
    simpa [Jset] using h
  unfold linConst
  dsimp only
  rw [hprim]
  have hLp := linConst_p_sum hq hp7
  rw [hLp]
  have hW0 : (S.W0 : ℚ) = (S.rho : ℚ) +
      ((S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 7 -
        (S.Pleft.card : ℚ) * (GeneralProfileBands.Lp S : ℚ) +
        ∑ j ∈ Jset,
          (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) *
            (GeneralProfileBands.bLevel S j : ℚ))) := by
    linarith [hWQ]
  rw [hW0]
  ring

/-! ## Rounding and the `m >= n + D` identity -/

/-- The mass identity `∑_{i=0}^8 α_i = n + Dtotal`. -/
lemma sum_alpha_eq_n_add_Dtotal {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) :
    (∑ i ∈ Finset.range (S.q + 1), S.alpha i) =
      S.Pleft.card + GeneralProfileBands.Dtotal S := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  -- Split `range (q+1)` into `{0,1,q}` and `Icc 2 (q-1)`.
  have hrange : Finset.range (S.q + 1) =
      {0, 1, S.q} ∪ Finset.Icc 2 (S.q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, S.q} : Finset Nat) (Finset.Icc 2 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc] at hj
    rcases hi with rfl | rfl | rfl <;> omega
  rw [hrange, Finset.sum_union hdisj]
  have hnot0 : (0 : Nat) ∉ ({1, S.q} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hnot1 : (1 : Nat) ∉ ({S.q} : Finset Nat) := by
    simp only [Finset.mem_singleton]; omega
  have h3 : (∑ i ∈ ({0, 1, S.q} : Finset Nat), S.alpha i) =
      S.alpha 0 + S.alpha 1 + S.alpha S.q := by
    rw [show ({0, 1, S.q} : Finset Nat) = insert 0 (insert 1 {S.q}) by ext; simp]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert hnot1, Finset.sum_singleton]
    omega
  have halpha0 := N2Assembly.alpha_zero_NS S (by omega : 1 ≤ S.q)
  have halpha1 : S.alpha 1 = S.p 1 - 1 := by
    have := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq2
    omega
  have halphaq : S.alpha S.q = GeneralProfileBands.bLevel S S.q :=
    GeneralProfileBands.alpha_q_eq_bLevel (S := S) hq2
  have hmid : (∑ i ∈ Finset.Icc 2 (S.q - 1), S.alpha i) =
      ∑ i ∈ Finset.Icc 2 (S.q - 1), (S.p i + GeneralProfileBands.bLevel S i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact GeneralProfileBands.alpha_eq_p_add_bLevel (S := S) hq2 hi.1 (by omega)
  rw [h3, halpha0, halpha1, halphaq, hmid]
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S hq2
  have hI1 : Finset.Icc 1 (S.q - 1) =
      insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : Nat) ∉ Finset.Icc 2 (S.q - 1) := by
    rw [Finset.mem_Icc]; omega
  have hcard2 : S.Pleft.card = S.p 1 +
      ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i := by
    rw [hcard, hI1, Finset.sum_insert h1not]
  have hsumB : (∑ i ∈ Finset.Icc 2 (S.q - 1), GeneralProfileBands.bLevel S i) +
      GeneralProfileBands.bLevel S S.q =
      GeneralProfileBands.Dtotal S := by
    unfold GeneralProfileBands.Dtotal
    rw [hq]
    have hI : Finset.Icc 2 8 = insert 8 (Finset.Icc 2 (8 - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h8not : (8 : Nat) ∉ Finset.Icc 2 (8 - 1) := by
      rw [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert h8not, add_comm]
  rw [Finset.sum_add_distrib]
  have hp1pos : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  omega

/-- `n + Dtotal <= m`. -/
lemma Pleft_card_add_Dtotal_le_mult {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) :
    S.Pleft.card + GeneralProfileBands.Dtotal S ≤ S.mult := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  have hdq : S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
    N2Assembly.dq_eq_sum_alpha S hq2
  have hsum := sum_alpha_eq_n_add_Dtotal hq hp7
  have hpqdq := S.p_q_add_dq
  rw [hdq, hsum] at hpqdq
  omega

/-- The rounding bound `ε + λ (n + D) <= ρ` on every concrete cell. -/
lemma rounding_le_rho {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) :
    c.extra + c.lam *
      ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) ≤
      (S.rho : ℚ) := by
  classical
  let N : Nat := S.Pleft.card + GeneralProfileBands.Dtotal S
  have hNle : N ≤ S.mult := Pleft_card_add_Dtotal_le_mult hq hp7
  have hmQ : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hNleQ : (N : ℚ) ≤ (S.mult : ℚ) := by exact_mod_cast hNle
  have hpos := cells36_pos hc
  by_cases hOpen : c.isOpen = true
  · obtain ⟨_, _, _, _, _, hextra⟩ := cells36_open_spec hc hOpen
    have hcont' : c.lam < α ∧ α < c.upper := by
      simpa [CellContains, hOpen] using hcont
    have hltA : c.lam < alphaQ S := by
      rw [← hα]; exact hcont'.1
    have hmulR : (alphaQ S) * (S.mult : ℚ) = (S.rho : ℚ) := by
      unfold alphaQ
      field_simp [ne_of_gt hmQ]
    have hlt_m : c.lam * (S.mult : ℚ) < (S.rho : ℚ) := by
      have h := mul_lt_mul_of_pos_right hltA hmQ
      rwa [hmulR] at h
    have hldQ : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast hpos.1
    -- Integer inequality `ln * m < ld * rho`.
    have hnatltQ : ((c.ln * S.mult : Nat) : ℚ) < ((c.ld * S.rho : Nat) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have h := mul_lt_mul_of_pos_left hlt_m hldQ
      unfold Cell.lam at h
      field_simp [ne_of_gt hldQ] at h
      nlinarith
    have hnatlt : c.ln * S.mult < c.ld * S.rho := by exact_mod_cast hnatltQ
    have hnatle : c.ln * N < c.ld * S.rho :=
      lt_of_le_of_lt (Nat.mul_le_mul_left c.ln hNle) hnatlt
    have hplus : c.ln * N + 1 ≤ c.ld * S.rho := by omega
    have hqle : ((c.ln * N + 1 : Nat) : ℚ) ≤ ((c.ld * S.rho : Nat) : ℚ) := by
      exact_mod_cast hplus
    rw [hextra]
    have hlam_expr : c.lam * (N : ℚ) = (c.ln : ℚ) * (N : ℚ) / (c.ld : ℚ) := by
      unfold Cell.lam; field_simp [ne_of_gt hldQ]
    have hcombine : (1 : ℚ) / (c.ld : ℚ) + c.lam * (N : ℚ) =
        ((c.ln * N + 1 : Nat) : ℚ) / (c.ld : ℚ) := by
      rw [hlam_expr]
      have h1 : ((c.ln * N + 1 : Nat) : ℚ) = (c.ln : ℚ) * (N : ℚ) + 1 := by
        push_cast; ring
      rw [h1, add_div]
      ring
    have hgoal : (1 : ℚ) / (c.ld : ℚ) + c.lam * (N : ℚ) ≤ (S.rho : ℚ) := by
      rw [hcombine, div_le_iff₀ hldQ]
      have hqle' := hqle
      rw [Nat.cast_mul] at hqle'
      rw [mul_comm (S.rho : ℚ) (c.ld : ℚ)]
      exact hqle'
    simpa [N, add_comm, add_left_comm, add_assoc] using hgoal
  · have hfalse : c.isOpen = false := by
      cases hc' : c.isOpen <;> simp_all
    obtain ⟨_, _, _, _, _, _, hlamu, hlammu, hextra⟩ := cells36_point_spec hc hfalse
    have hαlam : α = c.lam := by
      simpa [CellContains, hfalse] using hcont
    have hlam_eq : c.lam = alphaQ S := by
      rw [← hα]; exact hαlam.symm
    have hNQ : ((S.Pleft.card : ℚ) + (GeneralProfileBands.Dtotal S : ℚ)) = (N : ℚ) := by
      dsimp [N]; push_cast; rfl
    rw [hextra, hlam_eq, hNQ]
    unfold alphaQ
    have hN_nonneg : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
    have hrew : (S.rho : ℚ) / (S.mult : ℚ) * (N : ℚ) =
        (S.rho : ℚ) * (N : ℚ) / (S.mult : ℚ) := by field_simp
    rw [hrew, zero_add, div_le_iff₀ hmQ]
    have hmul := mul_le_mul_of_nonneg_left hNleQ hN_nonneg
    rw [mul_comm (S.rho : ℚ) (S.mult : ℚ)]
    linarith [hmul]

/-! ## Objective bound and certificate soundness -/

/-- The LP objective plus rounding correction is at most `W_0 - Phi_8(n)`. -/
theorem lp_objective_bound {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S) :
    linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
        (fun j => S.p j) c.lam +
      primalObj S.Pleft.card c (xOf S) + c.extra ≤
      ((S.W0 - FinalConditional.Phi 8 S.Pleft.card : ℤ) : ℚ) := by
  have hgap := linConst_add_primalObj_eq_gap hq hp7 hc hcont hα
  have hround := rounding_le_rho hq hp7 hc hcont hα
  have hcastPhi : ((S.W0 - FinalConditional.Phi 8 S.Pleft.card : ℤ) : ℚ) =
      (S.W0 : ℚ) - (FinalConditional.Phi 8 S.Pleft.card : ℚ) := by push_cast; ring
  rw [hcastPhi]
  rw [hgap]
  linarith

/-- **Certificate soundness.**  A compressed dual certificate with strict
margin `> -1` proves `W_0(S) >= Phi_8(n)`. -/
theorem gap_nonneg_of_dual {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {c : Cell} (hc : c ∈ cells36) {α : ℚ} (hcont : CellContains c α)
    (hα : α = alphaQ S)
    (yType : TypeIdx → ℚ) (yR : Nat → ℚ) (yH : Nat → Nat → ℚ)
    (hdual : DualFeasible S.Pleft.card c rOf (loOf c) (hiOf c)
      (H1Of (fun j => S.p j)) yType yR yH)
    (hgt : (-1 : ℚ) <
      linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
          (fun j => S.p j) c.lam +
        dualObj S.Pleft.card rOf (capOf S)
          (H1Of (fun j => S.p j)) yType yR yH + c.extra) :
    0 ≤ S.W0 - FinalConditional.Phi 8 S.Pleft.card := by
  have hx : Primal S.Pleft.card rOf (loOf c) (hiOf c) (capOf S)
      (H1Of (fun j => S.p j)) (xOf S) :=
    xOf_primal hq hp7 hc hcont hα
  have hlin := lin_bound_of_dual (n := S.Pleft.card) (c := c)
    (Phi := FinalConditional.Phi 8 S.Pleft.card) (p := fun j => S.p j)
    (rOf := rOf) (loOf := loOf c) (hiOf := hiOf c) (capOf := capOf S)
    (H1 := H1Of (fun j => S.p j)) (x := xOf S) (yType := yType)
    (yR := yR) (yH := yH) hx hdual
  have hobj := lp_objective_bound hq hp7 hc hcont hα
  have hlower : (-1 : ℚ) < ((S.W0 - FinalConditional.Phi 8 S.Pleft.card : ℤ) : ℚ) := by
    linarith
  exact RationalLP.int_nonneg_of_gt_neg_one hlower

/-- **Concrete certificate coverage predicate** for `n ∈ {3,...,8}` at
depth eight.  This is the exact interface that the D6 data modules must
instantiate. -/
def Q8CertCoverage : Prop :=
  ∀ S : NS, S.q = 8 → S.p 7 = 0 →
    3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    ∃ c ∈ cells36, CellContains c (alphaQ S) ∧
      ∃ (yType : TypeIdx → ℚ) (yR : Nat → ℚ) (yH : Nat → Nat → ℚ),
        DualFeasible S.Pleft.card c rOf (loOf c) (hiOf c)
          (H1Of (fun j => S.p j)) yType yR yH ∧
        (-1 : ℚ) <
          linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
              (fun j => S.p j) c.lam +
            dualObj S.Pleft.card rOf (capOf S)
              (H1Of (fun j => S.p j)) yType yR yH + c.extra

/-- **Lemma `lem:q8lp`** conditional on the certificate coverage
predicate `Q8CertCoverage`: for every depth-eight semigroup with
`p_7 = 0` and `3 <= n <= 8`, one has `W_0(S) >= Phi_8(n)`. -/
theorem lem_q8lp_of_certCoverage (hcov : Q8CertCoverage) :
    ∀ S : NS, S.q = 8 → S.p 7 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 := by
  intro S hq hp7 hlo hhi
  rcases hcov S hq hp7 hlo hhi with ⟨c, hc, hcont, yType, yR, yH, hdual, hgt⟩
  have h := gap_nonneg_of_dual hq hp7 hc hcont rfl yType yR yH hdual hgt
  omega

end
end Q8LP
