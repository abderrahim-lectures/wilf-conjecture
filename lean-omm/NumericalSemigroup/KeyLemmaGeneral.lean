import NumericalSemigroup.RealEnvelope
import NumericalSemigroup.Depth5GenBand
import NumericalSemigroup.Depth5GenStrata

/-!
# Arbitrary-depth band table for concentrated profiles

Generalizes the depth-five band survivor/stratum bijection of `Depth5Bands`
to arbitrary depth `q = S.q`, identifies the general band survivor counts
`bandSurv S (firstLevelPrims S) w r` with the `BandIdentity` band counts
`bandH S r w`, proves the normalized band inequalities `RealEnvelope.IsBandTable`
for `RealEnvelope.bandLam S` when `S` is concentrated, and derives the
concentrated Key Lemma `W0 - rho >= Phi_q(n)` for `n >= q` on the `NS` and
TauCeti bases.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace KeyLemmaGeneral

open Section5 Depth5Bands Depth5Gen BandIdentity

variable {S : NS}

/-- The general band survivor set with `A = firstLevelPrims S` is the
depth-five `bandSurvivors` set. -/
lemma bandSurvivors_eq_bandSurv (S : NS) (w r : ℕ) :
    bandSurvivors S w r = bandSurv S (firstLevelPrims S) w r := rfl

/-- Forward direction of the band Hilbert-strata formula at arbitrary depth. -/
lemma survivor_mem_stratum_gen (hq : 2 ≤ S.q) {w r x : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) (hx : x ∈ bandSurvivors S w r) :
    ∃ j ∈ Finset.Icc r (min S.q (r + w - 1)), x ∈ stratum S j r := by
  rcases survivor_exact_X1 hr hx with ⟨hxexact, hxAp, hm⟩
  have hnotbad := (mem_bandSurvivors.mp hx).2
  have hxge : r * S.mult ≤ x := sumExact_ge (fun a ha => Xlevel_ge_mult (by norm_num) ha) hxexact
  obtain ⟨j, hjq, hlevel⟩ := exists_level_of_apery hxAp
  have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hxAp, hlevel⟩
  have hrj : r ≤ j := by
    by_contra hlt
    have hstep : j + 1 ≤ r := by omega
    have hmul : (j + 1) * S.mult ≤ r * S.mult := Nat.mul_le_mul_right _ hstep
    have hup := hlevel.2
    omega
  have hexactA : x ∈ sumExact (firstLevelPrims S) r :=
    sumExact_mono_subset (X1_subset_firstLevelPrims S) hxexact
  have hhigh : x < r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) := by
    by_contra! hge
    exact hnotbad (Or.inr (Or.inr ⟨hr, hexactA, hge⟩))
  have hcut : r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) =
      (r + w) * S.mult - S.rho := by
    have hw' : r + w = r + (w - 1) + 1 := by omega
    rw [hw']
    have hrho := S.rho_lt_mult
    ring_nf
    omega
  have hjupper : j ≤ r + w - 1 := by
    by_contra hlt
    have hstep : r + w ≤ j := by omega
    have hmul : (r + w) * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hstep
    rw [hcut] at hhigh
    have hlow := hlevel.1
    omega
  have hxlevel : x ∈ aperyLevel S j := by
    by_cases hj : j = S.q
    · subst hj
      rw [mem_aperyLevel_q]
      apply Finset.mem_filter.mpr
      refine ⟨hxX, ?_⟩
      intro hp
      have hnp := not_isPrimitive_of_sumExact
        (fun a ha => by
          unfold firstLevelPrims at ha
          rw [Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · exact S.mult_pos
          · exact Xlevel_pos (by norm_num) ha)
        (firstLevelPrims_subset_S S) (x := x) (r := r) (by
          by_contra hrnot
          have hr1 : r = 1 := by omega
          subst r
          have hx1 : x ∈ S.Xlevel 1 := mem_sumExact_one.mp hxexact
          have hleveq : S.q = 1 := inLevel_unique hlevel ((S.mem_Xlevel).1 hx1).2
          omega) hexactA
      exact hnp ((S.mem_primitives).1 hp)
    · rw [aperyLevel, ite_eq_right hj]
      exact hxX
  have hshort : x ∉ sumLe (firstLevelPrims S) (r - 1) := by
    intro hs
    exact hnotbad (Or.inl ⟨hr, hs⟩)
  exact ⟨j, Finset.mem_Icc.mpr ⟨hrj, le_min hjq hjupper⟩,
    mem_stratum.mpr ⟨hxlevel, hxexact, Or.inr hshort⟩⟩

/-- Reverse direction: every displayed stratum survives its band (arbitrary depth). -/
lemma mem_bandSurvivors_of_stratum_gen {w r j x : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hj : j ∈ Finset.Icc r (min S.q (r + w - 1)))
    (hx : x ∈ stratum S j r) : x ∈ bandSurvivors S w r := by
  rcases mem_stratum.mp hx with ⟨hxlevel, hxexact, hr0 | hshort⟩
  · exfalso
    omega
  have hxX := aperyLevel_subset_Xlevel S j hxlevel
  have hxAp : S.IsApery x := Xlevel_isApery hxX
  have hlevel := ((S.mem_Xlevel).1 hxX).2
  have hxge : r * S.mult ≤ x := sumExact_ge (fun a ha => Xlevel_ge_mult (by norm_num) ha) hxexact
  have hm : S.mult ≤ x := by
    have hrm : S.mult ≤ r * S.mult := by simpa using Nat.mul_le_mul_right S.mult hr
    omega
  apply mem_bandSurvivors.mpr
  refine ⟨sumExact_subset_sumLe (sumExact_mono_subset (X1_subset_firstLevelPrims S) hxexact), ?_⟩
  intro hbad
  rcases hbad with ⟨-, hs⟩ | ⟨-, hsub⟩ | ⟨-, -, hhigh⟩
  · exact hshort hs
  · rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot hsub
  · have hcut : r * S.mult + (w - 1) * S.mult + (S.mult - S.rho) =
        (r + w) * S.mult - S.rho := by
      have hw' : r + w = r + (w - 1) + 1 := by omega
      rw [hw']
      have hrho := S.rho_lt_mult
      ring_nf
      omega
    rw [hcut] at hhigh
    have hju : j ≤ r + w - 1 := (Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)
    have hstep : j + 1 ≤ r + w := by omega
    have hmul : (j + 1) * S.mult ≤ (r + w) * S.mult := Nat.mul_le_mul_right _ hstep
    have hup := hlevel.2
    omega

/-- `bandSurvivors` is the disjoint union of its exact-length level strata
at arbitrary depth. -/
theorem bandSurvivors_eq_biUnion_gen (hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    bandSurvivors S w r =
      (Finset.Icc r (min S.q (r + w - 1))).biUnion (fun j => stratum S j r) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, hxj⟩ := survivor_mem_stratum_gen hq hr hw hx
    exact Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact mem_bandSurvivors_of_stratum_gen hr hw hj hxj

/-- Cardinality form of the arbitrary-depth band Hilbert-strata formula. -/
theorem card_bandSurvivors_gen (hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (bandSurvivors S w r).card =
      ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)), beta S j r := by
  rw [bandSurvivors_eq_biUnion_gen hq hr hw]
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact stratum_disjoint_level hij

/-- The `Depth5Gen.bandSurv` count with `A = firstLevelPrims S` equals the
`BandIdentity` band count `bandH S r w`. -/
theorem card_bandSurv_eq_bandH (hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (bandSurv S (firstLevelPrims S) w r).card = bandH S r w := by
  rw [← bandSurvivors_eq_bandSurv S w r]
  rw [card_bandSurvivors_gen hq hr hw]
  rfl


/-! ## Vanishing of high strata and degree-one band counts -/

/-- Exact-length `r` Apéry strata vanish at levels `j ≥ 2r`. -/
lemma beta_eq_zero_of_two_mul_le {r j : ℕ} (hr : 1 ≤ r) (hj : 2 * r ≤ j) :
    beta S j r = 0 := by
  rw [beta, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_stratum.mp hx with ⟨hxlevel, hxexact, -⟩
  have hxX := aperyLevel_subset_Xlevel S j hxlevel
  have hlevel := ((S.mem_Xlevel).1 hxX).2
  have hBpos : 0 < 2 * S.mult - S.rho := by
    have := S.rho_lt_mult
    have := S.mult_pos
    omega
  have hxlt : x < r * (2 * S.mult - S.rho) := by
    refine sumExact_lt_mul hBpos (fun a ha => ?_) hr hxexact
    simpa using Xlevel_lt_upper (S := S) (j := 1) (x := a) ha
  have hlow := hlevel.1
  have hmul : 2 * (r * S.mult) ≤ j * S.mult := by
    have h := Nat.mul_le_mul_right S.mult hj
    calc 2 * (r * S.mult) = (2 * r) * S.mult := by ring
      _ ≤ j * S.mult := h
  have hrle : S.rho ≤ r * S.rho := by
    calc S.rho = 1 * S.rho := (one_mul _).symm
      _ ≤ r * S.rho := Nat.mul_le_mul_right S.rho hr
  have hEq : r * (2 * S.mult - S.rho) = 2 * (r * S.mult) - r * S.rho := by
    rw [Nat.mul_sub_left_distrib]
    congr 1
    ring
  have hle : r * (2 * S.mult - S.rho) ≤ j * S.mult - S.rho := by
    rw [hEq]
    exact (Nat.sub_le_sub_left hrle _).trans (Nat.sub_le_sub_right hmul S.rho)
  omega

/-- The first exact-length stratum at level one is `X_1`. -/
lemma stratum_one_one_eq (hq : 2 ≤ S.q) : stratum S 1 1 = S.Xlevel 1 := by
  ext x
  rw [mem_stratum]
  constructor
  · rintro ⟨hxa, hxex, -⟩
    rw [mem_sumExact_one] at hxex
    exact hxex
  · intro hx
    refine ⟨?_, mem_sumExact_one.mpr hx, Or.inr ?_⟩
    · rw [aperyLevel, ite_eq_right (by omega : (1 : ℕ) ≠ S.q)]
      exact hx
    · intro hs
      have hx0 : x = 0 := mem_sumLe_zero.mp hs
      have hpos := Xlevel_pos (by norm_num : 1 ≤ 1) hx
      omega

/-- Degree one has only the level-one stratum. -/
lemma beta_one_eq (hq : 2 ≤ S.q) (j : ℕ) (hj0 : j ≠ 0) :
    beta S j 1 = if j = 1 then (S.Xlevel 1).card else 0 := by
  by_cases hj1 : j = 1
  · subst hj1
    simp [beta, stratum_one_one_eq hq]
  · simp only [hj1, if_false]
    rw [beta, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases mem_stratum.mp hx with ⟨hxa, hxex, -⟩
    rw [mem_sumExact_one] at hxex
    have heq := inLevel_unique ((S.mem_Xlevel).1 (aperyLevel_subset_Xlevel S j hxa)).2
      ((S.mem_Xlevel).1 hxex).2
    exact hj1 heq

/-- `bandH S 1 w = |X_1|` for every `w ≥ 1`. -/
lemma bandH_one (hq : 2 ≤ S.q) {w : ℕ} (hw : 1 ≤ w) :
    bandH S 1 w = (S.Xlevel 1).card := by
  unfold bandH
  have hmin : min S.q (1 + w - 1) = min S.q w := by
    rw [show 1 + w - 1 = w by omega]
  rw [hmin]
  have hmem1 : 1 ∈ Finset.Icc 1 (min S.q w) :=
    Finset.mem_Icc.mpr ⟨le_rfl, le_min (by omega) hw⟩
  rw [Finset.sum_eq_single 1]
  · simp [beta, stratum_one_one_eq hq]
  · intro j hj hne
    rw [beta_one_eq hq j (by have := (Finset.mem_Icc.mp hj).1; omega)]
    simp [hne]
  · intro hnot
    exact absurd hmem1 hnot

/-- Sumset cap for the band counts: `bandH S r w ≤ C(n + r - 2, r)`. -/
lemma bandH_le_choose (hconc : S.Pleft = firstLevelPrims S) (hq : 2 ≤ S.q)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hw : 1 ≤ w) :
    bandH S r w ≤ (S.Pleft.card + r - 2).choose r := by
  unfold bandH
  have hsub : Finset.Icc r (min S.q (r + w - 1)) ⊆ Finset.Icc r S.q := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
  have hle : (∑ j ∈ Finset.Icc r (min S.q (r + w - 1)), beta S j r) ≤
      ∑ j ∈ Finset.Icc r S.q, beta S j r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro j hj hnot; exact Nat.zero_le _)
  refine hle.trans ?_
  have hcard : (∑ j ∈ Finset.Icc r S.q, beta S j r) =
      ((Finset.Icc r S.q).biUnion (fun j => stratum S j r)).card := by
    rw [Finset.card_biUnion]
    · rfl
    · intro i hi j hj hij
      exact stratum_disjoint_level hij
  rw [hcard]
  have hsubset : (Finset.Icc r S.q).biUnion (fun j => stratum S j r) ⊆
      sumExact (S.Xlevel 1) r := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    exact (mem_stratum.mp hxj).2.1
  refine (Finset.card_le_card hsubset).trans ?_
  refine (card_sumExact_le (S.Xlevel 1) r).trans ?_
  have hcardX : S.Pleft.card = (S.Xlevel 1).card + 1 :=
    Depth5Bands.Pleft_card_eq hconc
  have heq : (S.Xlevel 1).card + r - 1 = S.Pleft.card + r - 2 := by omega
  rw [heq]

/-! ## Binomial ratio identity and the band table -/

/-- `r * C(n+r-2, r) = (n+r-2) * C(n+r-3, r-1)` over `ℝ`. -/
lemma mul_BR_eq (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (r : ℝ) * RealEnvelope.BR n r =
      ((n + r - 2 : ℕ) : ℝ) * RealEnvelope.BR n (r - 1) := by
  unfold RealEnvelope.BR
  have h := Nat.add_one_mul_choose_eq (n + r - 3) (r - 1)
  have h1 : n + r - 3 + 1 = n + r - 2 := by omega
  have h2 : r - 1 + 1 = r := by omega
  rw [h1, h2] at h
  have harg : n + (r - 1) - 2 = n + r - 3 := by omega
  rw [harg]
  have h' : ((n + r - 2) * (n + r - 3).choose (r - 1) : ℕ) =
      ((n + r - 2).choose r * r : ℕ) := h
  have h'' : (((n + r - 2) * (n + r - 3).choose (r - 1) : ℕ) : ℝ) =
      (((n + r - 2).choose r * r : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  linarith


/-! ## The normalized band table of a concentrated semigroup -/

/-- **Normalized band inequalities for `bandLam`** at arbitrary depth: for a
concentrated numerical semigroup `S` of depth `q ≥ 4`, the table
`λ_{r,w} = bandH S r w / C(n+r-2, r)` satisfies all five `IsBandTable` axioms
(nonnegativity, upper bound `1`, degree monotonicity, width monotonicity and
stability). -/
theorem isBandTable_bandLam (S : NS) (hq : 4 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) :
    RealEnvelope.IsBandTable S.Pleft.card S.q (RealEnvelope.bandLam S) := by
  have hq2 : 2 ≤ S.q := by omega
  have hcard : S.Pleft.card = (S.Xlevel 1).card + 1 :=
    Depth5Bands.Pleft_card_eq hconc
  refine ⟨?nonneg, ?le_one, ?deg, ?wmono, ?stab⟩
  · intro r w hr2 hrq hw1 hwq
    unfold RealEnvelope.bandLam
    exact div_nonneg (Nat.cast_nonneg _) (by unfold RealEnvelope.BR; positivity)
  · intro r w hr2 hrq hw1 hwq
    unfold RealEnvelope.bandLam
    have hH := bandH_le_choose (S := S) hconc hq2 hr2 hrq hw1
    have hHR : (bandH S r w : ℝ) ≤ RealEnvelope.BR S.Pleft.card r := by
      unfold RealEnvelope.BR
      exact_mod_cast hH
    by_cases hpos : 0 < RealEnvelope.BR S.Pleft.card r
    · exact (div_le_one hpos).mpr hHR
    · have hzero : RealEnvelope.BR S.Pleft.card r = 0 :=
        le_antisymm (le_of_not_gt hpos) (by unfold RealEnvelope.BR; positivity)
      simp [hzero]
  · intro r w hr3 hrq hw1 hwq
    have hrn : 1 ≤ S.Pleft.card := by omega
    by_cases hn2 : 2 ≤ S.Pleft.card
    · have hMac := Depth5Gen.bandMacaulay_gen (S := S) (A := firstLevelPrims S)
        (firstLevelPrims_subset_S S) (firstLevelPrims_ge_mult S) hw1 (d := r) (by omega)
      have h1 : (bandSurv S (firstLevelPrims S) w r).card = bandH S r w :=
        card_bandSurv_eq_bandH hq2 (by omega) hw1
      have h0 : (bandSurv S (firstLevelPrims S) w (r - 1)).card =
          bandH S (r - 1) w :=
        card_bandSurv_eq_bandH hq2 (by omega) hw1
      have hone : (bandSurv S (firstLevelPrims S) w 1).card = S.Pleft.card - 1 := by
        rw [card_bandSurv_eq_bandH hq2 (by omega) hw1, bandH_one hq2 hw1, hcard]
        omega
      rw [h1, h0, hone] at hMac
      have hcoeff : (S.Pleft.card - 1 + r - 1) = S.Pleft.card + r - 2 := by omega
      rw [hcoeff] at hMac
      have hMacR : (r : ℝ) * (bandH S r w : ℝ) ≤
          ((S.Pleft.card + r - 2 : ℕ) : ℝ) * (bandH S (r - 1) w : ℝ) := by
        exact_mod_cast hMac
      have hBRr : 0 < RealEnvelope.BR S.Pleft.card r := RealEnvelope.BR_pos hn2
      have hBRprev : 0 < RealEnvelope.BR S.Pleft.card (r - 1) :=
        RealEnvelope.BR_pos hn2
      rw [RealEnvelope.bandLam, RealEnvelope.bandLam, div_le_div_iff₀ hBRr hBRprev]
      have hmul := mul_BR_eq S.Pleft.card r hn2 (by omega)
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hkey : (r : ℝ) * ((bandH S r w : ℝ) * RealEnvelope.BR S.Pleft.card (r - 1))
          ≤ (r : ℝ) * ((bandH S (r - 1) w : ℝ) * RealEnvelope.BR S.Pleft.card r) := by
        calc (r : ℝ) * ((bandH S r w : ℝ) * RealEnvelope.BR S.Pleft.card (r - 1))
            = ((r : ℝ) * (bandH S r w : ℝ)) * RealEnvelope.BR S.Pleft.card (r - 1) := by
                ring
          _ ≤ ((((S.Pleft.card + r - 2 : ℕ) : ℝ) * (bandH S (r - 1) w : ℝ))) *
                RealEnvelope.BR S.Pleft.card (r - 1) :=
                mul_le_mul_of_nonneg_right hMacR (le_of_lt hBRprev)
          _ = (bandH S (r - 1) w : ℝ) *
                (((S.Pleft.card + r - 2 : ℕ) : ℝ) * RealEnvelope.BR S.Pleft.card (r - 1)) := by
                ring
          _ = (bandH S (r - 1) w : ℝ) *
                ((r : ℝ) * RealEnvelope.BR S.Pleft.card r) := by rw [← hmul]
          _ = (r : ℝ) * ((bandH S (r - 1) w : ℝ) * RealEnvelope.BR S.Pleft.card r) := by
                ring
      exact le_of_mul_le_mul_left hkey hrpos
    · -- n = 1: both binomial denominators vanish
      have hneq1 : S.Pleft.card = 1 := by omega
      have hz1 : RealEnvelope.BR S.Pleft.card r = 0 := by
        unfold RealEnvelope.BR
        rw [hneq1]
        have hlt : r - 1 < r := by omega
        rw [show (1 : ℕ) + r - 2 = r - 1 by omega, Nat.choose_eq_zero_of_lt hlt]
        simp
      have hz2 : RealEnvelope.BR S.Pleft.card (r - 1) = 0 := by
        unfold RealEnvelope.BR
        rw [hneq1]
        have hlt : r - 2 < r - 1 := by omega
        rw [show (1 : ℕ) + (r - 1) - 2 = r - 2 by omega, Nat.choose_eq_zero_of_lt hlt]
        simp
      simp [RealEnvelope.bandLam, hz1, hz2]
  · intro r w hr2 hrq hw1 hwq
    unfold RealEnvelope.bandLam
    have hH : bandH S r w ≤ bandH S r (w + 1) := by
      unfold bandH
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        refine ⟨hj.1, ?_⟩
        have hmin : min S.q (r + w - 1) ≤ min S.q (r + (w + 1) - 1) :=
          min_le_min (le_refl _) (by omega)
        exact hj.2.trans hmin
      · intro j hj hnot
        exact Nat.zero_le _
    exact div_le_div_of_nonneg_right (by exact_mod_cast hH)
      (by unfold RealEnvelope.BR; positivity)
  · intro r w hr2 hrq hrw hwq
    unfold RealEnvelope.bandLam
    have hHeq : bandH S r w = bandH S r (w + 1) := by
      have hle : r + w ≤ S.q := by omega
      unfold bandH
      have hmin1 : min S.q (r + w - 1) = r + w - 1 :=
        min_eq_right (by omega)
      have hmin2 : min S.q (r + (w + 1) - 1) = r + w := by
        have heq : r + (w + 1) - 1 = r + w := by omega
        rw [heq]
        exact min_eq_right hle
      rw [hmin1, hmin2]
      have hsplit := Finset.sum_Icc_succ_top (a := r) (b := r + w - 1) (by omega)
        (fun j => beta S j r)
      rw [show r + w - 1 + 1 = r + w by omega] at hsplit
      rw [hsplit]
      have hzero : beta S (r + w) r = 0 :=
        beta_eq_zero_of_two_mul_le (by omega) (by omega)
      rw [hzero, add_zero]
    rw [hHeq]

/-- **Concentrated Key Lemma for `n ≥ q` at arbitrary depth** on the project
`NS` base: for every numerical semigroup `S` with `q(S) ≥ 4`, concentrated
profile and `n = |P ∩ L| ≥ q(S)`,
`W0(S) - ρ(S) ≥ Φ_{q(S)}(n)`. -/
theorem concentrated_key_lemma_n_ge_q (S : NS) (hq : 4 ≤ S.q)
    (hnq : S.q ≤ S.Pleft.card) (hconc : S.Pleft = firstLevelPrims S) :
    NumericalSemigroup.FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) :=
  RealEnvelope.concentrated_W0_sub_rho_ge_phi S hq hnq hconc
    (isBandTable_bandLam S hq hconc)

/-- **Concentrated Key Lemma for `n ≥ q` at arbitrary depth** on the
axioms-first TauCeti `AddSubmonoid ℕ / IsNumericalSemigroup` base. -/
theorem concentrated_key_lemma_n_ge_q_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 4 ≤ TauCetiPath.q S)
    (hconc : TauCetiPath.Pleft S =
      insert (TauCetiPath.mult S) (TauCetiPath.Xlevel S 1))
    (hnq : TauCetiPath.q S ≤ (TauCetiPath.Pleft S).card) :
    NumericalSemigroup.FinalConditional.Phi (TauCetiPath.q S)
        (TauCetiPath.Pleft S).card ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have hq2 : 2 ≤ TauCetiPath.q S := by omega
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hconcT : T.Pleft = firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hnqT : T.q ≤ T.Pleft.card := by
    rw [hqT, TauCetiPath.Pleft_toNS S hS hproper]
    exact hnq
  have h := concentrated_key_lemma_n_ge_q T (by rw [hqT]; exact hq) hnqT hconcT
  rwa [TauCetiPath.W0_toNS, TauCetiPath.rho_toNS, hqT,
    TauCetiPath.Pleft_toNS] at h

/-- Condensed Macaulay inequality for the band counts `bandH` (integer form). -/
theorem bandH_macaulay (hq : 2 ≤ S.q) (hconc : S.Pleft = firstLevelPrims S)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hw : 1 ≤ w) :
    r * bandH S r w ≤ (S.Pleft.card + r - 2) * bandH S (r - 1) w := by
  have hcard : S.Pleft.card = (S.Xlevel 1).card + 1 :=
    Depth5Bands.Pleft_card_eq hconc
  have hMac := Depth5Gen.bandMacaulay_gen (S := S) (A := firstLevelPrims S)
    (firstLevelPrims_subset_S S) (firstLevelPrims_ge_mult S) hw (d := r) (by omega)
  have h1 : (bandSurv S (firstLevelPrims S) w r).card = bandH S r w :=
    card_bandSurv_eq_bandH hq (by omega) hw
  have h0 : (bandSurv S (firstLevelPrims S) w (r - 1)).card =
      bandH S (r - 1) w :=
    card_bandSurv_eq_bandH hq (by omega) hw
  have hone : (bandSurv S (firstLevelPrims S) w 1).card = S.Pleft.card - 1 := by
    rw [card_bandSurv_eq_bandH hq (by omega) hw, bandH_one hq hw, hcard]
    omega
  rw [h1, h0, hone] at hMac
  have hcoeff : (S.Pleft.card - 1 + r - 1) = S.Pleft.card + r - 2 := by omega
  rwa [hcoeff] at hMac

/-- Width stability of the band counts: `bandH S r w = bandH S r (w+1)` once `w ≥ r`. -/
theorem bandH_stabilizes (hq : 2 ≤ S.q) {r w : ℕ}
    (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hrw : r ≤ w) (hwq : w + 1 ≤ S.q - r + 1) :
    bandH S r w = bandH S r (w + 1) := by
  have hle : r + w ≤ S.q := by omega
  unfold bandH
  have hmin1 : min S.q (r + w - 1) = r + w - 1 := min_eq_right (by omega)
  have hmin2 : min S.q (r + (w + 1) - 1) = r + w := by
    have heq : r + (w + 1) - 1 = r + w := by omega
    rw [heq]
    exact min_eq_right hle
  rw [hmin1, hmin2]
  have hsplit := Finset.sum_Icc_succ_top (a := r) (b := r + w - 1) (by omega)
    (fun j => beta S j r)
  rw [show r + w - 1 + 1 = r + w by omega] at hsplit
  rw [hsplit]
  have hzero : beta S (r + w) r = 0 :=
    beta_eq_zero_of_two_mul_le (by omega) (by omega)
  rw [hzero, add_zero]

/-- Unconditional threshold form of Wilf on the `NS` base for concentrated
profiles with `n ≥ q`: the only remaining hypothesis is the threshold
`p_q (|L| - q) ≥ -Φ_q(n)`. -/
theorem wilf_nonneg_of_threshold_concentrated_n_ge_q (S : NS) (hq : 4 ≤ S.q)
    (hnq : S.q ≤ S.Pleft.card) (hconc : S.Pleft = firstLevelPrims S)
    (hthresh : (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≥
      -FinalConditional.Phi S.q S.Pleft.card) :
    0 ≤ S.W :=
  FinalConditional.wilf_nonneg_of_key_lemma_and_threshold S
    (concentrated_key_lemma_n_ge_q S hq hnq hconc) hthresh

/-- Unconditional threshold form of Wilf on the TauCeti base for concentrated
profiles with `n ≥ q`. -/
theorem wilf_nonneg_of_threshold_concentrated_n_ge_q_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 4 ≤ TauCetiPath.q S)
    (hnq : TauCetiPath.q S ≤ (TauCetiPath.Pleft S).card)
    (hconc : TauCetiPath.Pleft S =
      insert (TauCetiPath.mult S) (TauCetiPath.Xlevel S 1))
    (hthresh : (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        ((TauCetiPath.L S).card - TauCetiPath.q S : ℤ) ≥
      -FinalConditional.Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card) :
    0 ≤ TauCetiPath.W S :=
  FinalConditional.wilf_nonneg_of_key_lemma_and_threshold_tauCeti_all S hS
    (concentrated_key_lemma_n_ge_q_tauCeti S hS hq hconc hnq) hthresh

#print axioms card_bandSurv_eq_bandH
#print axioms isBandTable_bandLam
#print axioms concentrated_key_lemma_n_ge_q
#print axioms concentrated_key_lemma_n_ge_q_tauCeti
#print axioms bandH_macaulay
#print axioms bandH_stabilizes
#print axioms wilf_nonneg_of_threshold_concentrated_n_ge_q
#print axioms wilf_nonneg_of_threshold_concentrated_n_ge_q_tauCeti

end KeyLemmaGeneral
end NumericalSemigroup
