import NumericalSemigroup.Paper11LPCore

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper11
namespace LP

open GeneralProfileBands
open Paper6Corrected
open Core

noncomputable section

/-- Size validity of a raw type at the depth of `S`. -/
def ValidRaw (S : NS) (τ : Tau) : Prop := 2 ≤ tauR τ ∧ tauR τ ≤ S.q

/-- Convert a size-valid raw type to the semantic subtype. -/
def toType (S : NS) (τ : Tau) (h : ValidRaw S τ) : Core.TypeIdx S :=
  ⟨τ, Finset.mem_Icc.mpr h⟩

/-- The raw-size and semantic-size predicates are definitionally equal. -/
lemma validRaw_iff (S : NS) (τ : Tau) :
    ValidRaw S τ ↔ Core.idxSum τ ∈ Finset.Icc 2 S.q := by
  exact Finset.mem_Icc.symm

/-- Equivalence between size-valid raw types and semantic types. -/
def validTauEquiv (S : NS) : {τ : Tau // ValidRaw S τ} ≃ Core.TypeIdx S where
  toFun τ := ⟨τ.1, Finset.mem_Icc.mpr τ.2⟩
  invFun τ := ⟨τ.1, Finset.mem_Icc.mp τ.2⟩
  left_inv τ := by apply Subtype.ext; rfl
  right_inv τ := by apply Subtype.ext; rfl

/-- Classical decidability of raw size validity. -/
local instance validRawDecidable (S : NS) : DecidablePred (ValidRaw S) :=
  fun _ => Classical.dec _

/-- Reindex a sum supported on size-valid raw types as a semantic-type sum. -/
lemma sum_valid_raw {α : Type*} [AddCommMonoid α] (S : NS) (f : Tau → α) :
    (∑ τ : Tau, if ValidRaw S τ then f τ else 0) =
      ∑ τ' : Core.TypeIdx S, f (τ'.1 : Tau) := by
  classical
  calc
    (∑ τ : Tau, if ValidRaw S τ then f τ else 0) =
        ∑ τ ∈ Finset.univ.filter (ValidRaw S), f τ := by rw [Finset.sum_filter]
    _ = ∑ τ : {τ : Tau // ValidRaw S τ}, f τ.1 := by
      symm
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := ValidRaw S) (fun τ : Tau => f τ))
    _ = ∑ τ' : Core.TypeIdx S, f (τ'.1 : Tau) := by
      exact Fintype.sum_equiv (validTauEquiv S) (fun τ => f τ.1)
        (fun τ' => f (τ'.1 : Tau)) (fun _ => rfl)

/-- The semantic vector on every size-valid raw type; it is zero elsewhere. -/
def xNat (S : NS) (τ : Tau) (j : ℕ) : ℕ := by
  classical
  exact if h : ValidRaw S τ then (Core.stratumType S (toType S τ h) j).card else 0

/-- A size-invalid raw variable vanishes. -/
lemma xNat_eq_zero_of_not_valid {S : NS} {τ : Tau} (h : ¬ ValidRaw S τ) (j : ℕ) :
    xNat S τ j = 0 := by
  unfold xNat
  rw [dif_neg h]

/-- On size-valid types, the raw vector is the natural form of `xOf`. -/
lemma xNat_cast_eq_xOf {S : NS} (τ : Tau) (h : ValidRaw S τ) (j : ℕ) :
    (xNat S τ j : ℚ) = Core.xOf S (toType S τ h) j := by
  classical
  unfold xNat Core.xOf
  rw [dif_pos h]
  by_cases hj : j ∈ Core.Jset S.q
  · simp [hj]
  · rw [if_neg hj]
    have hempty : Core.stratumType S (toType S τ h) j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxG := (Finset.mem_filter.mp hx).1
      have hr2 := Core.rOf_ge_two (toType S τ h)
      have hb := Core.gStratum_level_bounds (S := S) (by omega) hxG
      rw [Core.Jset, Finset.mem_Icc] at hj
      omega
    rw [hempty]
    simp

/-- The public type support agrees with semantic activity. -/
lemma isType_of_pos {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : Tau} (hvalid : ValidRaw S τ) {j : ℕ}
    (hpos : 0 < (Core.stratumType S (toType S τ hvalid) j).card) :
    IsType S.q (pOf S) τ := by
  refine ⟨hvalid.1, hvalid.2, ?_⟩
  intro u hu
  have ha := Core.activeType_of_pos hq hplast hpos u hu
  exact ha

/-- A raw variable outside the type support or free window vanishes. -/
lemma xNat_eq_zero_of_not {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {τ : Tau} {j : ℕ}
    (h : ¬ (IsType S.q (pOf S) τ ∧ levelOK S.q τ j)) : xNat S τ j = 0 := by
  classical
  by_cases hvalid : ValidRaw S τ
  · have hcast := xNat_cast_eq_xOf (S := S) τ hvalid j
    have hz : Core.xOf S (toType S τ hvalid) j = 0 := by
      by_contra hne
      have hnonneg : 0 ≤ Core.xOf S (toType S τ hvalid) j := by
        unfold Core.xOf
        by_cases hj : j ∈ Core.Jset S.q <;> simp [hj]
      have hpos : 0 < Core.xOf S (toType S τ hvalid) j :=
        lt_of_le_of_ne hnonneg (Ne.symm hne)
      have ha := Core.active_and_window_of_xOf_pos hq hplast hpos
      apply h
      refine ⟨?_, ?_⟩
      · refine ⟨hvalid.1, hvalid.2, ?_⟩
        intro u hu
        exact ha.1 u hu
      · exact ha.2.2
    have hz' : (xNat S τ j : ℚ) = 0 := hcast.trans hz
    exact_mod_cast hz' 
  · exact xNat_eq_zero_of_not_valid hvalid j

/-- Sum raw variables of one exact size over all raw types. -/
lemma sum_xNat_with_r {S : NS} (j r : ℕ) :
    (∑ τ : Tau, if tauR τ = r then (xNat S τ j : ℚ) else 0) =
      ∑ τ' : Core.TypeIdx S, if Core.rOf τ' = r then Core.xOf S τ' j else 0 := by
  classical
  have hraw : (∑ τ : Tau, if tauR τ = r then (xNat S τ j : ℚ) else 0) =
      ∑ τ : Tau, if ValidRaw S τ then
        (if tauR τ = r then (xNat S τ j : ℚ) else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hv : ValidRaw S τ
    · simp [hv]
    · have hz := xNat_eq_zero_of_not_valid (S := S) hv j
      simp [hv, hz]
  rw [hraw, sum_valid_raw]
  apply Finset.sum_congr rfl
  intro τ' _
  have hv : ValidRaw S (τ'.1 : Tau) := Finset.mem_Icc.mp (Core.rOf_mem τ')
  have hto : toType S (τ'.1 : Tau) hv = τ' := by apply Subtype.ext; rfl
  rw [xNat_cast_eq_xOf (τ'.1 : Tau) hv j, hto]
  rfl

/-- Sum all raw variables at a fixed level over all raw types. -/
lemma sum_xNat_all {S : NS} (j : ℕ) :
    (∑ τ : Tau, (xNat S τ j : ℚ)) =
      ∑ τ' : Core.TypeIdx S, Core.xOf S τ' j := by
  classical
  have hraw : (∑ τ : Tau, (xNat S τ j : ℚ)) =
      ∑ τ : Tau, if ValidRaw S τ then (xNat S τ j : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hv : ValidRaw S τ
    · simp [hv]
    · have hz := xNat_eq_zero_of_not_valid (S := S) hv j
      simp [hv, hz]
  rw [hraw, sum_valid_raw]
  apply Finset.sum_congr rfl
  intro τ' _
  have hv : ValidRaw S (τ'.1 : Tau) := Finset.mem_Icc.mp (Core.rOf_mem τ')
  have hto : toType S (τ'.1 : Tau) hv = τ' := by apply Subtype.ext; rfl
  rw [xNat_cast_eq_xOf (τ'.1 : Tau) hv j, hto]

/-- A function vanishing outside `2,…,q` has the same sum on `range(q+1)`. -/
lemma sum_range_eq_Jset (q : ℕ) (f : ℕ → ℚ)
    (hf : ∀ j, j ∉ Core.Jset q → f j = 0) :
    (∑ j ∈ Finset.range (q + 1), f j) = ∑ j ∈ Core.Jset q, f j := by
  symm
  apply Finset.sum_subset
  · intro j hj
    rw [Core.Jset, Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j _ hj
    exact hf j hj

/-- The public and semantic capacity formulas agree. -/
lemma capOf_eq_cap (S : NS) (τ : Core.TypeIdx S) :
    Core.capOf S τ = cap (pOf S) (τ.1 : Tau) := by
  classical
  unfold Core.capOf cap Core.bOf bOf pOf
  apply Finset.prod_congr rfl
  intro u _
  by_cases hz : (τ.1 u : ℕ) = 0
  · simp [Core.cnt, hz]
  · simp [Core.cnt, hz]

/-- Type capacity for the raw semantic vector. -/
lemma xNat_cap {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) (τ : Tau) (htype : IsType S.q (pOf S) τ) :
    (∑ j ∈ Finset.range (S.q + 1), xNat S τ j) ≤ cap (pOf S) τ := by
  classical
  let hvalid : ValidRaw S τ := ⟨htype.1, htype.2.1⟩
  let τ' : Core.TypeIdx S := toType S τ hvalid
  have hsum : ((∑ j ∈ Finset.range (S.q + 1), xNat S τ j : ℕ) : ℚ) =
      ∑ j ∈ Core.Jset S.q, Core.xOf S τ' j := by
    rw [Nat.cast_sum]
    have hterms : (∑ j ∈ Finset.range (S.q + 1), (xNat S τ j : ℚ)) =
        ∑ j ∈ Finset.range (S.q + 1), Core.xOf S τ' j := by
      apply Finset.sum_congr rfl
      intro j _
      exact xNat_cast_eq_xOf τ hvalid j
    rw [hterms]
    exact sum_range_eq_Jset S.q (fun j => Core.xOf S τ' j) (by
      intro j hj
      unfold Core.xOf
      simp [hj])
  have hcapQ := Core.xOf_cap (S := S) hq hplast τ'
  have hnat : (∑ j ∈ Finset.range (S.q + 1), xNat S τ j) ≤ Core.capOf S τ' := by
    exact_mod_cast hsum.trans_le hcapQ
  have hcapEq : Core.capOf S τ' = cap (pOf S) τ := by
    change Core.capOf S τ' = cap (pOf S) (τ'.1 : Tau)
    exact capOf_eq_cap S τ'
  rw [hcapEq] at hnat
  exact hnat

/-- The public `beta` agrees with the semantic exact-size fibre sum. -/
lemma beta_cast_eq_sum_xOf {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) (j r : ℕ) :
    (beta S.q (pOf S) (xNat S) j r : ℚ) =
      ∑ τ' : Core.TypeIdx S, if Core.rOf τ' = r then Core.xOf S τ' j else 0 := by
  classical
  rw [← sum_xNat_with_r (S := S) j r]
  unfold beta
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hcond : IsType S.q (pOf S) τ ∧ tauR τ = r ∧ levelOK S.q τ j
  · rw [if_pos hcond]
    simp [hcond.2.1]
  · rw [if_neg hcond]
    by_cases hr : tauR τ = r
    · have hnot : ¬ (IsType S.q (pOf S) τ ∧ levelOK S.q τ j) := by
        intro h
        exact hcond ⟨h.1, hr, h.2⟩
      have hz := xNat_eq_zero_of_not hq hplast hnot
      simp [hr, hz]
    · simp [hr]

/-- The padded profile sum is the number of left primitives. -/
lemma profileSum_pOf {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) : profileSum (pOf S) = S.Pleft.card := by
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  rcases hq with hq | hq
  · rw [hq] at hcard hplast
    simpa [profileSum, pOf, Fin.sum_univ_succ, Finset.sum_Icc_succ_top, hplast, add_assoc] using hcard.symm
  · rw [hq] at hcard hplast
    simpa [profileSum, pOf, Fin.sum_univ_succ, Finset.sum_Icc_succ_top, hplast, add_assoc] using hcard.symm

/-- A degree cap for the raw semantic vector. -/
lemma xNat_rsum {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {r : ℕ} (hr : r ∈ Finset.Icc 2 S.q) :
    (∑ j ∈ Finset.range (S.q + 1), beta S.q (pOf S) (xNat S) j r) ≤
      Nat.choose (profileSum (pOf S) + r - 2) r := by
  classical
  have hQ : ((∑ j ∈ Finset.range (S.q + 1), beta S.q (pOf S) (xNat S) j r : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (S.q + 1),
        (∑ τ' : Core.TypeIdx S, if Core.rOf τ' = r then Core.xOf S τ' j else 0) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact beta_cast_eq_sum_xOf hq hplast j r
  have hrestrict := sum_range_eq_Jset S.q
    (fun j => ∑ τ' : Core.TypeIdx S, if Core.rOf τ' = r then Core.xOf S τ' j else 0) (by
      intro j hj
      apply Finset.sum_eq_zero
      intro τ' _
      by_cases hro : Core.rOf τ' = r
      · have hz : Core.xOf S τ' j = 0 := by unfold Core.xOf; simp [hj]
        simp [hro, hz]
      · simp [hro])
  have hle : ((∑ j ∈ Finset.range (S.q + 1), beta S.q (pOf S) (xNat S) j r : ℕ) : ℚ) ≤
      (Core.Bchoose S.Pleft.card r : ℚ) := by
    rw [hQ, hrestrict, Finset.sum_comm]
    exact Core.xOf_rsum hq hplast hr
  have hn : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hplast
  unfold Core.Bchoose at hle
  rw [hn]
  exact_mod_cast hle


/-- On the semantic vector, `beta` is exactly `gbeta`. -/
lemma beta_eq_gbeta {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {j r : ℕ}
    (hr : r ∈ Finset.Icc 2 S.q) (hj : j ∈ Core.Jset S.q) :
    beta S.q (pOf S) (xNat S) j r = Depth5Gen.gbeta S S.Pleft j r := by
  apply Nat.cast_injective (R := ℚ)
  rw [beta_cast_eq_sum_xOf hq hplast j r,
    ← Core.sum_xOf_eq_gbeta hq hplast hj hr]

/-- The finite degree-one profile band is the general semantic band. -/
lemma h1_eq_gBand_one {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {w : ℕ} (hw : w ∈ Finset.Icc 1 S.q) :
    h1 S.q (pOf S) w = GeneralProfileBands.gBand S w 1 := by
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  rw [GeneralProfileBands.gBand_one_eq S (by omega) hw1]
  rcases hq with hq | hq
  · rw [hq] at hplast hw ⊢
    have hwI := Finset.mem_Icc.mp hw
    have hwlo := hwI.1
    have hwhi := hwI.2
    interval_cases w <;>
      norm_num [h1, pOf, Fin.sum_univ_succ, Finset.sum_Icc_succ_top, hplast, add_assoc]
  · rw [hq] at hplast hw ⊢
    have hwI := Finset.mem_Icc.mp hw
    have hwlo := hwI.1
    have hwhi := hwI.2
    interval_cases w <;>
      norm_num [h1, pOf, Fin.sum_univ_succ, Finset.sum_Icc_succ_top, hplast, add_assoc]

/-- Every higher condensed band of the semantic vector is `gBand`. -/
lemma hbar_cast_eq_gBand {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {r w : ℕ}
    (hr : r ∈ Finset.Icc 2 S.q) (hw : 1 ≤ w) :
    (hbar S.q (pOf S) (xNat S) r w : ℚ) = (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hbar
  rw [if_neg (by have := (Finset.mem_Icc.mp hr).1; omega : r ≠ 1)]
  rw [Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.Icc r (min S.q (r + w - 1)),
      (beta S.q (pOf S) (xNat S) j r : ℚ) =
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    intro j hj
    rw [beta_cast_eq_sum_xOf hq hplast j r]
    have hjI := Finset.mem_Icc.mp hj
    have hrI := Finset.mem_Icc.mp hr
    have hjJ : j ∈ Core.Jset S.q := by
      unfold Core.Jset
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    rw [← Core.sum_xOf_eq_gbeta hq hplast hjJ hr]
  rw [Finset.sum_congr rfl hterm]
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S hr1 hw, Nat.cast_sum]

/-- All condensed Macaulay rows, including rows beyond the certificate's
usual width `q+1-r`, hold for the canonical semantic vector. -/
lemma xNat_macaulay {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {r w : ℕ}
    (hr : r ∈ Finset.Icc 2 S.q) (hw : w ∈ Finset.Icc 1 S.q) :
    r * hbar S.q (pOf S) (xNat S) r w ≤
      (h1 S.q (pOf S) w + r - 1) * hbar S.q (pOf S) (xNat S) (r - 1) w := by
  classical
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hrI := Finset.mem_Icc.mp hr
  have hq2 : 2 ≤ S.q := by omega
  have hr1 : 1 ≤ r := by omega
  have hmac := GeneralProfileBands.gBandMacaulay S hq2 (w := w) (r := r) hr1 hw1
  have h1eq := h1_eq_gBand_one hq hplast hw
  by_cases hr2 : r = 2
  · subst r
    have hbar2 := hbar_cast_eq_gBand hq hplast (r := 2) (w := w) (by simpa using hr) hw1
    have hQ : (2 : ℚ) * (hbar S.q (pOf S) (xNat S) 2 w : ℚ) ≤
        ((h1 S.q (pOf S) w + 2 - 1 : ℕ) : ℚ) * (h1 S.q (pOf S) w : ℚ) := by
      rw [hbar2, h1eq]
      have hcast : (2 : ℚ) * (GeneralProfileBands.gBand S w 2 : ℚ) ≤
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) *
            (GeneralProfileBands.gBand S w 1 : ℚ) := by
        exact_mod_cast hmac
      have hnum : ((GeneralProfileBands.gBand S w 1 + 2 - 1 : ℕ) : ℚ) =
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) := by congr 1
      rw [hnum]
      exact hcast
    have hbar1 : hbar S.q (pOf S) (xNat S) 1 w = h1 S.q (pOf S) w := by
      unfold hbar
      rw [if_pos rfl]
    change (2 : ℕ) * hbar S.q (pOf S) (xNat S) 2 w ≤
      (h1 S.q (pOf S) w + 2 - 1) * hbar S.q (pOf S) (xNat S) 1 w
    rw [hbar1]
    exact_mod_cast hQ
  · have hr3 : 3 ≤ r := by omega
    have hrprev : r - 1 ∈ Finset.Icc 2 S.q := by rw [Finset.mem_Icc]; omega
    have hbar_r := hbar_cast_eq_gBand hq hplast (r := r) (w := w) hr hw1
    have hbar_prev := hbar_cast_eq_gBand hq hplast (r := r - 1) (w := w) hrprev hw1
    have hcast : (r : ℚ) * (GeneralProfileBands.gBand S w r : ℚ) ≤
        ((GeneralProfileBands.gBand S w 1 + r - 1 : ℕ) : ℚ) *
          (GeneralProfileBands.gBand S w (r - 1) : ℚ) := by
      exact_mod_cast hmac
    have hQ : (r : ℚ) * (hbar S.q (pOf S) (xNat S) r w : ℚ) ≤
        ((h1 S.q (pOf S) w + r - 1 : ℕ) : ℚ) *
          (hbar S.q (pOf S) (xNat S) (r - 1) w : ℚ) := by
      rw [hbar_r, hbar_prev, h1eq]
      exact hcast
    exact_mod_cast hQ

/-- Summing all semantic types at one level recovers `bLevel`. -/
lemma sum_xOf_level_eq_bLevel {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) {j : ℕ} (hj : j ∈ Core.Jset S.q) :
    (∑ τ : Core.TypeIdx S, Core.xOf S τ j) = (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  have hrOf : ∀ τ : Core.TypeIdx S, Core.rOf τ ∈ Finset.Icc 2 S.q := Core.rOf_mem
  have h1 : (∑ τ : Core.TypeIdx S, Core.xOf S τ j) =
      ∑ τ : Core.TypeIdx S, ∑ r ∈ Finset.Icc 2 S.q,
        if Core.rOf τ = r then Core.xOf S τ j else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.sum_eq_single (Core.rOf τ)]
    · simp
    · intro r _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hnot
      exact False.elim (hnot (hrOf τ))
  rw [h1, Finset.sum_comm]
  have h2 : (∑ r ∈ Finset.Icc 2 S.q,
        ∑ τ : Core.TypeIdx S, if Core.rOf τ = r then Core.xOf S τ j else 0) =
      ∑ r ∈ Finset.Icc 2 S.q, (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact Core.sum_xOf_eq_gbeta hq hplast hj hr
  rw [h2]
  unfold GeneralProfileBands.bLevel
  rw [Nat.cast_sum]
  have hsub : Finset.Icc 2 j ⊆ Finset.Icc 2 S.q := by
    intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    exact ⟨hr.1, le_trans hr.2 (Finset.mem_Icc.mp hj).2⟩
  symm
  exact Finset.sum_subset hsub (by
    intro r hrq hrnot
    rw [Finset.mem_Icc] at hrq
    have hnotj : ¬ r ≤ j := by
      intro hle
      apply hrnot
      exact Finset.mem_Icc.mpr ⟨hrq.1, hle⟩
    have hjr : j < r := by omega
    have hrI : r ∈ Finset.Icc 2 S.q := Finset.mem_Icc.mpr hrq
    rw [Core.gbeta_eq_zero_of_lt_level_sem (S := S) (by omega) hjr]
    norm_num)

/-- The weighted raw semantic sum is the weighted sum of `bLevel`. -/
lemma sum_xNat_weight {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) :
    (∑ τ : Tau, ∑ j ∈ Core.Jset S.q,
      ((S.Pleft.card : ℚ) * ((S.q : ℚ) - (j : ℚ)) - (S.q : ℚ)) * (xNat S τ j : ℚ)) =
    ∑ j ∈ Core.Jset S.q,
      ((S.Pleft.card : ℚ) * ((S.q : ℚ) - (j : ℚ)) - (S.q : ℚ)) *
        (GeneralProfileBands.bLevel S j : ℚ) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum, sum_xNat_all, sum_xOf_level_eq_bLevel hq hplast hj]

/-- The finite profile weight agrees with the general semigroup weight. -/
lemma Lp_pOf {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) : Lp (pOf S) = GeneralProfileBands.Lp S := by
  rcases hq with hq | hq
  · unfold GeneralProfileBands.Lp
    rw [hq] at hplast ⊢
    norm_num [Lp, pOf, Fin.sum_univ_succ,
      Finset.sum_Icc_succ_top, hplast, add_assoc]
  · unfold GeneralProfileBands.Lp
    rw [hq] at hplast ⊢
    norm_num [Lp, pOf, Fin.sum_univ_succ,
      Finset.sum_Icc_succ_top, hplast, add_assoc]

/-- **Exact objective identity.**  There is no discarded `ρ` term: the
cell-free objective plus `ρ` is exactly `W₀-Φ_q(n)` on the canonical vector. -/
theorem rho_add_L0_eq {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) :
    (S.rho : ℚ) + (L0 S.q (pOf S) (xNat S) : ℚ) =
      ((S.W0 - FinalConditional.Phi S.q S.Pleft.card : ℤ) : ℚ) := by
  classical
  have hn : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hplast
  have hLp : (Lp (pOf S) : ℚ) = (GeneralProfileBands.Lp S : ℚ) := by
    exact_mod_cast Lp_pOf hq hplast
  have hWeight := sum_xNat_weight hq hplast
  have hWZ := GeneralProfileBands.expansion_beta S (by omega : 4 ≤ S.q)
  have hWQ := congrArg (fun z : ℤ => (z : ℚ)) hWZ
  push_cast at hWQ
  have hPhi := GeneralProfileBands.Phi_closed_form S.q S.Pleft.card (by omega)
  unfold L0 Paper6Corrected.Kq
  rw [hn, hPhi]
  push_cast
  change (S.rho : ℚ) + (_ + ∑ τ : Tau, ∑ j ∈ Core.Jset S.q, _) = _
  rw [hLp, hWeight]
  simp only [Core.Jset]
  linarith


/-- The padded semigroup profile satisfies the public side conditions. -/
lemma isFreeProfile_pOf {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) : IsFreeProfile S.q (pOf S) := by
  refine ⟨hq, GeneralProfileBands.p_one_pos, ?_⟩
  intro hq11
  have hp := hplast
  rw [hq11] at hp
  norm_num [pOf] at hp ⊢
  exact hp

/-- The canonical vector is feasible for every all-row finite constraint. -/
theorem xNat_freeFeasibleAll {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) :
    FreeFeasibleAll S.q (pOf S) (xNat S) := by
  refine ⟨isFreeProfile_pOf hq hplast, ?_, ?_, ?_, ?_⟩
  · intro τ j hnot
    exact xNat_eq_zero_of_not hq hplast hnot
  · intro τ htype
    exact xNat_cap hq hplast τ htype
  · intro r hr
    exact xNat_rsum hq hplast hr
  · intro r hr w hw
    exact xNat_macaulay hq hplast hr hw

/-- The canonical vector is feasible in the original restricted-row model. -/
theorem xNat_freeFeasible {S : NS} (hq : S.q = 11 ∨ S.q = 12)
    (hplast : S.p (S.q - 1) = 0) : FreeFeasible S.q (pOf S) (xNat S) :=
  freeFeasible_of_all (xNat_freeFeasibleAll hq hplast)

/-- **Uniform semantic feasibility reduction**, in the strong all-row and
exact-objective form used by the finite certificates. -/
theorem semantic_feasible_strong (S : NS) (q : ℕ)
    (hq : q = 11 ∨ q = 12) (hSq : S.q = q) (hplast : S.p (q - 1) = 0) :
    ∃ x : Tau → ℕ → ℕ,
      FreeFeasibleAll q (pOf S) x ∧
      (S.rho : ℚ) + (L0 q (pOf S) x : ℚ) =
        ((S.W0 - FinalConditional.Phi q (profileSum (pOf S)) : ℤ) : ℚ) := by
  subst q
  refine ⟨xNat S, xNat_freeFeasibleAll hq hplast, ?_⟩
  rw [profileSum_pOf hq hplast]
  exact rho_add_L0_eq hq hplast

/-- The semantic feasibility theorem requested for the cell-free model. -/
theorem semantic_feasible (S : NS) (q : ℕ)
    (hq : q = 11 ∨ q = 12) (hSq : S.q = q) (hplast : S.p (q - 1) = 0) :
    ∃ x : Tau → ℕ → ℕ,
      FreeFeasible q (pOf S) x ∧
      (L0 q (pOf S) x : ℚ) ≤
        ((S.W0 - FinalConditional.Phi q (profileSum (pOf S)) : ℤ) : ℚ) := by
  obtain ⟨x, hx, hid⟩ := semantic_feasible_strong S q hq hSq hplast
  refine ⟨x, freeFeasible_of_all hx, ?_⟩
  have hrho : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
  linarith

/-- A `(4,6)` characterization determines the concrete padded profile. -/
lemma eq_profile460_of_isProfile460 {p : Fin 10 → ℕ}
    (hp : IsProfile460 p) : p = profile460 := by
  funext u
  by_cases hu0 : u.1 = 0
  · have hu : u = 0 := Fin.ext hu0
    subst u
    exact hp.1
  · by_cases hu1 : u.1 = 1
    · have hu : u = 1 := Fin.ext hu1
      subst u
      exact hp.2.1
    · have hu2 : 2 ≤ u.1 := by omega
      rw [hp.2.2 u hu2]
      simp [profile460, hu0, hu1]

/-- On `(4,6)`, every admissible type is supported only on levels one and two. -/
lemma tau_eq_zero_of_isProfile460 {q : ℕ} {p : Fin 10 → ℕ} {τ : Tau}
    (hp : IsProfile460 p) (hτ : IsType q p τ) {u : Fin 10} (hu : 2 ≤ u.1) :
    (τ u : ℕ) = 0 := by
  by_contra hne
  have hpos : 0 < (τ u : ℕ) := Nat.pos_of_ne_zero hne
  have hbpos := hτ.2.2 u hpos
  have hu0 : u.1 ≠ 0 := by omega
  have hbzero : bOf p u = 0 := by simp [bOf, hu0, hp.2.2 u hu]
  omega

/-- The `(4,6)` profile has total size ten. -/
lemma profileSum_of_isProfile460 {p : Fin 10 → ℕ}
    (hp : IsProfile460 p) : profileSum p = 10 := by
  rw [eq_profile460_of_isProfile460 hp]
  norm_num [profileSum, profile460, Fin.sum_univ_succ]

/-- The `(4,6)` profile has weight six. -/
lemma Lp_of_isProfile460 {p : Fin 10 → ℕ} (hp : IsProfile460 p) : Lp p = 6 := by
  rw [eq_profile460_of_isProfile460 hp]
  norm_num [Lp, profile460, Fin.sum_univ_succ]

/-- Specialization of the exact semantic reduction to `(4,6)`. -/
theorem semantic_feasible_profile460 (S : NS) (q : ℕ)
    (hq : q = 11 ∨ q = 12) (hSq : S.q = q) (hplast : S.p (q - 1) = 0)
    (hp : IsProfile460 (pOf S)) :
    ∃ x : Tau → ℕ → ℕ,
      FreeFeasibleAll q (pOf S) x ∧
      (S.rho : ℚ) + (L0 q (pOf S) x : ℚ) =
        ((S.W0 - FinalConditional.Phi q (profileSum (pOf S)) : ℤ) : ℚ) :=
  semantic_feasible_strong S q hq hSq hplast

#print axioms NumericalSemigroup.Paper11.LP.semantic_feasible_strong
#print axioms NumericalSemigroup.Paper11.LP.semantic_feasible
#print axioms NumericalSemigroup.Paper11.LP.semantic_feasible_profile460

end
end LP
end Paper11
end NumericalSemigroup
