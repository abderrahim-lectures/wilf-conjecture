import NumericalSemigroup.Depth5GenStrata

/-!
# Depth-six level strata and band identities

Generalises the depth-five strata API of `Depth5GenStrata` to `q = 6`,
`p_5 = 0`.  Definitions are reused from the existing project library:
`Section5.sumExact`, `Section5.sumLe`, `Depth5Bands.aperyLevel`,
`Depth5Gen.gStratum`, `Depth5Gen.gbeta`, `Depth5Gen.bandSurv`.
-/

namespace NumericalSemigroup
namespace Q6

open scoped BigOperators
open Section5
open Depth5Gen

noncomputable section

/-! ## Basic level facts at `q = 6` -/

lemma mult_mem_Pleft {S : NS} (hq : S.q = 6) : S.mult ∈ S.Pleft := by
  have hprim : S.IsPrimitive S.mult := by
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, ?_⟩
  rw [S.conductor_eq_q_mul_sub_rho, hq]
  have := S.rho_lt_mult
  have := S.mult_pos
  omega

lemma Plevel_lt_conductor {S : NS} (hq : S.q = 6) {j : ℕ}
    (hj1 : 1 ≤ j) (hj5 : j ≤ 5) {x : ℕ} (hx : x ∈ S.Plevel j) :
    x < S.conductor := by
  have hlev := ((S.mem_Plevel).1 hx).2.1
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hmul : (j + 1) * S.mult ≤ 6 * S.mult := Nat.mul_le_mul_right _ (by omega)
  rw [hc, hq]
  omega

lemma Xlevel_inter_Pleft_eq {S : NS} (hq : S.q = 6) {j : ℕ}
    (hj2 : 2 ≤ j) (hj5 : j ≤ 5) :
    S.Xlevel j ∩ S.Pleft = S.Plevel j := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxP⟩
    exact (S.mem_Plevel).2 ⟨Xlevel_mem_S hxX, ((S.mem_Xlevel).1 hxX).2,
      ((S.mem_Pleft).1 hxP).1⟩
  · intro hx
    rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
    have hprim := (S.mem_primitives).1 hxprimMem
    apply Finset.mem_inter.mpr
    constructor
    · apply (S.mem_Xlevel).2
      refine ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩
      by_cases hlt : x < S.mult
      · exact Or.inl hlt
      · right
        intro hsub
        have hj : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hj2
        have hlow := hlev.1
        have := S.rho_lt_mult
        have hpos : 0 < x - S.mult := by omega
        exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
          (by omega : x = S.mult + (x - S.mult))
    · exact (S.mem_Pleft).2 ⟨hxprimMem, Plevel_lt_conductor hq (by omega) hj5 hx⟩

/-- Every left primitive lies in exactly one of the levels `1..5`. -/
lemma Pleft_eq_biUnion_Plevel {S : NS} (hq : S.q = 6) :
    S.Pleft = (Finset.Icc 1 5).biUnion S.Plevel := by
  ext x
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprimMem, hxltc⟩
    have hxprim := (S.mem_primitives).1 hxprimMem
    have hxS := hxprim.1
    have hxpos := hxprim.2.1
    let j := (x + S.rho) / S.mult
    have hm := S.mult_pos
    have hdiv := Nat.div_add_mod (x + S.rho) S.mult
    have hmod := Nat.mod_lt (x + S.rho) hm
    have hj : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
      simpa [j, Nat.mul_comm] using hdiv
    have hxceq : S.conductor = 6 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hjlt : j < 6 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    have hj1 : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hm]
      have hmx : S.mult ≤ x := S.mult_le hxS hxpos
      simp only [one_mul]
      omega
    have hin : S.inLevel j x := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      (S.mem_Plevel).2 ⟨hxS, hin, hxprimMem⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    exact (S.mem_Pleft).2 ⟨(S.mem_Plevel).1 hxj |>.2.2,
      Plevel_lt_conductor hq hj'.1 hj'.2 hxj⟩

/-- Pleft cardinality in terms of the profile when `p_5 = 0`. -/
lemma Pleft_card_eq_profile {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    S.Pleft.card = S.p 1 + S.p 2 + S.p 3 + S.p 4 := by
  classical
  have hsum : (∑ j ∈ Finset.Icc 1 5, (S.Plevel j).card) =
      (S.Plevel 1).card + (S.Plevel 2).card + (S.Plevel 3).card +
        (S.Plevel 4).card + (S.Plevel 5).card := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [Pleft_eq_biUnion_Plevel hq, Finset.card_biUnion]
  · rw [hsum]
    unfold NS.p at hp5 ⊢
    omega
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))

/-! ## Exact-length strata over `Pleft` at `q = 6` -/

/-- Every Apéry-level element of a depth-six semigroup has a shortest
representation length over `Pleft`, between `1` and `j`. -/
lemma exists_gStratum_of_aperyLevel {S : NS} (hq : S.q = 6) {j x : ℕ}
    (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (hx : x ∈ Depth5Bands.aperyLevel S j) :
    ∃ r ∈ Finset.Icc 1 j, x ∈ gStratum S S.Pleft j r := by
  classical
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hxpos : 0 < x := Xlevel_pos hj1 hxX
  have hxS : x ∈ S := Xlevel_mem_S hxX
  by_cases hprim : x ∈ S.primitives
  · have hjne : j ≠ 6 := by
      intro hj6'
      subst hj6'
      have hxq : x ∈ S.XqMinusP := by
        rw [← hq] at hx
        exact Depth5Bands.mem_aperyLevel_q.mp hx
      exact (Finset.mem_filter.mp hxq).2 hprim
    have hj5 : j ≤ 5 := by omega
    have hxltc : x < S.conductor := by
      have hup := Xlevel_lt_upper hxX
      have hc := S.conductor_eq_q_mul_sub_rho
      have hmul : (j + 1) * S.mult ≤ 6 * S.mult := Nat.mul_le_mul_right _ (by omega)
      rw [hc, hq]
      omega
    have hxP : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hxltc⟩
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩, ?_⟩
    refine (mem_gStratum).mpr ⟨hx, ?_, Or.inr ?_⟩
    · exact mem_sumExact_one.mpr hxP
    · intro h0
      have hz : x = 0 := mem_sumLe_zero.mp h0
      omega
  · obtain ⟨l, hpriml, hsuml⟩ := exists_list_primitives S hxS
    have hlen2 : 2 ≤ l.length := by
      cases l with
      | nil => simp at hsuml; omega
      | cons a t =>
          cases t with
          | nil =>
              simp at hsuml
              subst hsuml
              exact absurd ((S.mem_primitives).2 (hpriml a (by simp))) hprim
          | cons b u => simp
    have hmemPleft : ∀ p ∈ l, p ∈ S.Pleft := by
      intro p hp
      have hpprim : S.IsPrimitive p := hpriml p hp
      have hrest : S.mult ≤ (l.erase p).sum := by
        apply list_sum_ge_mult
        · intro q hq'
          exact (hpriml q (List.mem_of_mem_erase hq')).1
        · intro q hq'
          exact (hpriml q (List.mem_of_mem_erase hq')).2.1
        · intro hnil
          have hlen := length_erase_eq l p hp
          rw [hnil] at hlen
          simp at hlen
          omega
      have hsum_eq := sum_eq_add_sum_erase l p hp
      have hpx : p + S.mult ≤ x := by
        rw [← hsuml, hsum_eq]
        exact Nat.add_le_add_left hrest p
      have hpc : p < S.conductor := by
        have := Xlevel_lt_conductor_add_mult hxX
        omega
      exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpprim, hpc⟩
    have hxexact : x ∈ sumExact S.Pleft l.length := by
      rw [← hsuml]
      exact list_sum_mem_sumExact hmemPleft
    have hlenle : l.length ≤ j := by
      have hge : l.length * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hxexact
      have hup := Xlevel_lt_upper hxX
      by_contra hgt
      have hstep : j + 1 ≤ l.length := by omega
      have hmul : (j + 1) * S.mult ≤ l.length * S.mult :=
        Nat.mul_le_mul_right _ hstep
      have := S.rho_lt_mult
      omega
    let P : ℕ → Prop := fun r => x ∈ sumExact S.Pleft r
    have hP : ∃ r, P r := ⟨l.length, hxexact⟩
    let r := Nat.find hP
    have hrmem : x ∈ sumExact S.Pleft r := Nat.find_spec hP
    have hrle : r ≤ l.length := Nat.find_min' hP hxexact
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mem_sumExact_zero] at hrmem
      omega
    have hshort : x ∉ sumLe S.Pleft (r - 1) := by
      intro hs
      rw [mem_sumLe] at hs
      rcases hs with ⟨u, hu, hxu⟩
      exact Nat.find_min hP (by omega) hxu
    exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, mem_gStratum.mpr ⟨hx, hrmem, Or.inr hshort⟩⟩

/-- Partition of `aperyLevel j` into exact-length strata at depth six. -/
theorem card_aperyLevel_eq_sum_gbeta {S : NS} (hq : S.q = 6) {j : ℕ}
    (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    (Depth5Bands.aperyLevel S j).card =
      ∑ r ∈ Finset.Icc 1 j, gbeta S S.Pleft j r := by
  classical
  have hunion : Depth5Bands.aperyLevel S j =
      (Finset.Icc 1 j).biUnion (fun r => gStratum S S.Pleft j r) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := exists_gStratum_of_aperyLevel hq hj1 hj6 hx
      exact Finset.mem_biUnion.mpr ⟨r, hr, hxr⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, -, hxr⟩
      exact gStratum_subset_aperyLevel hxr
  rw [hunion, Finset.card_biUnion]
  · rfl
  · intro r hr t ht hrt
    rcases lt_or_gt_of_ne hrt with hlt | hlt
    · exact gStratum_disjoint_r hlt
    · exact (gStratum_disjoint_r hlt).symm

/-- `α_j` as the sum of the exact-length strata counts at `q = 6`. -/
theorem alpha_eq_sum_gbeta {S : NS} (hq : S.q = 6) {j : ℕ}
    (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    S.alpha j = ∑ r ∈ Finset.Icc 1 j, gbeta S S.Pleft j r := by
  by_cases hj6' : j = 6
  · subst hj6'
    have hcard : S.alpha 6 = (Depth5Bands.aperyLevel S 6).card := by
      have h6q : (6 : ℕ) = S.q := by omega
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [if_neg (show ¬ (6 < S.q) by omega), if_pos h6q, if_pos h6q]
    rw [hcard]
    exact card_aperyLevel_eq_sum_gbeta hq hj1 (by omega)
  · have hjlt : j < S.q := by omega
    have hcard : S.alpha j = (Depth5Bands.aperyLevel S j).card := by
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [if_pos hjlt, if_neg (show ¬ (j = S.q) by omega)]
    rw [hcard]
    exact card_aperyLevel_eq_sum_gbeta hq hj1 hj6

/-! ## Degree-one band counts at `q = 6` -/

lemma gbeta_one_eq_one {S : NS} (hq : S.q = 6) :
    gbeta S S.Pleft 1 1 = S.p 1 - 1 := by
  have hq2 : 2 ≤ S.q := by omega
  have hg1 : gStratum S S.Pleft 1 1 = S.Xlevel 1 := by
    have h1 : gStratum S S.Pleft 1 1 =
        (Depth5Bands.aperyLevel S 1).filter (fun x => x ∈ S.Pleft) := by
      ext x
      rw [mem_gStratum]
      constructor
      · rintro ⟨hx, hxA, -⟩
        exact Finset.mem_filter.mpr ⟨hx, by rwa [mem_sumExact_one] at hxA⟩
      · intro hx
        rcases Finset.mem_filter.mp hx with ⟨hxA, hxP⟩
        refine ⟨hxA, mem_sumExact_one.mpr hxP, Or.inr ?_⟩
        intro h0
        have hz : x = 0 := mem_sumLe_zero.mp h0
        subst hz
        have := Xlevel_pos (by norm_num : 1 ≤ 1)
          (Depth5Bands.aperyLevel_subset_Xlevel S 1 hxA)
        omega
    rw [h1]
    have hap1 : Depth5Bands.aperyLevel S 1 = S.Xlevel 1 := by
      unfold Depth5Bands.aperyLevel
      rw [ite_eq_right (by omega)]
    rw [hap1]
    ext x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, _⟩
      exact hxX
    · intro hxX
      exact Finset.mem_filter.mpr ⟨hxX, Xlevel_one_subset_Pleft hq2 hxX⟩
  have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [Plevel_one_eq hq2, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  unfold gbeta
  rw [hg1, hp1]
  omega

lemma gbeta_one_eq_level {S : NS} (hq : S.q = 6) {j : ℕ}
    (hj2 : 2 ≤ j) (hj5 : j ≤ 5) :
    gbeta S S.Pleft j 1 = S.p j := by
  have hgj : gStratum S S.Pleft j 1 =
      (Depth5Bands.aperyLevel S j).filter (fun x => x ∈ S.Pleft) := by
    ext x
    rw [mem_gStratum]
    constructor
    · rintro ⟨hx, hxA, -⟩
      exact Finset.mem_filter.mpr ⟨hx, by rwa [mem_sumExact_one] at hxA⟩
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hxP⟩
      refine ⟨hxA, mem_sumExact_one.mpr hxP, Or.inr ?_⟩
      intro h0
      have hz : x = 0 := mem_sumLe_zero.mp h0
      subst hz
      have := Xlevel_pos (by omega : 1 ≤ j)
        (Depth5Bands.aperyLevel_subset_Xlevel S j hxA)
      omega
  have hapj : Depth5Bands.aperyLevel S j = S.Xlevel j := by
    unfold Depth5Bands.aperyLevel
    rw [ite_eq_right (by omega)]
  unfold gbeta
  rw [hgj, hapj, Finset.filter_mem_eq_inter, Xlevel_inter_Pleft_eq hq hj2 hj5]
  rfl

lemma gbeta_one_eq_top_zero {S : NS} :
    gbeta S S.Pleft S.q 1 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_gStratum.mp hx) with ⟨hxa, hx1, -⟩
  rw [mem_sumExact_one] at hx1
  have hxq : x ∈ S.XqMinusP := by
    have hx' : x ∈ Depth5Bands.aperyLevel S S.q := hxa
    exact Depth5Bands.mem_aperyLevel_q.mp hx'
  exact (Finset.mem_filter.mp hxq).2 ((S.mem_Pleft).1 hx1).1

/-- Band survivor strata formula at depth six. -/
theorem bandSurv_eq_biUnion_gStratum {S : NS} (hq : S.q = 6) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    bandSurv S S.Pleft w r =
      (Finset.Icc r (min 6 (r + w - 1))).biUnion
        (fun j => gStratum S S.Pleft j r) := by
  classical
  ext x
  constructor
  · intro hx
    have hexact := bandSurv_exact (S := S) hr hx
    have hap := (bandSurv_apery (S := S) (A := S.Pleft) (Pleft_subset_S S)
      (Pleft_ge_mult S) hw hr hx)
    rcases hap with ⟨hxApery, hxcut⟩
    obtain ⟨j, hj6, hlevel⟩ := Depth5Bands.exists_level_of_apery (S := S) hxApery
    have hxge : r * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hexact
    have hjge : r ≤ j := by
      by_contra hlt
      have hstep : j + 1 ≤ r := by omega
      have hmul : (j + 1) * S.mult ≤ r * S.mult := Nat.mul_le_mul_right _ hstep
      have hup := hlevel.2
      omega
    have hjle : j ≤ r + w - 1 := by
      by_contra hlt
      have hstep : r + w ≤ j := by omega
      have hmul : (r + w) * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hstep
      have hlow := hlevel.1
      have := S.rho_lt_mult
      omega
    have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hxApery, hlevel⟩
    have hxa : x ∈ Depth5Bands.aperyLevel S j := by
      by_cases hjq : j = 6
      · subst hjq
        have hxq : x ∈ S.XqMinusP := by
          apply Finset.mem_filter.mpr
          refine ⟨by simpa [hq] using hxX, ?_⟩
          intro hprim
          have hxSum := hexact
          have hr2 : 2 ≤ r := by
            by_contra hlt
            have hr1' : r = 1 := by omega
            rw [hr1', mem_sumExact_one] at hxSum
            have hxltc := (S.mem_Pleft).1 hxSum |>.2
            have hc : S.conductor = 6 * S.mult - S.rho := by
              rw [S.conductor_eq_q_mul_sub_rho, hq]
            have hqlev := (S.inLevel_q_iff).1 (by simpa [hq] using hlevel)
            omega
          exact Depth5Bands.not_isPrimitive_of_sumExact
            (fun a ha => by
              have := Pleft_ge_mult S a ha
              have := S.mult_pos
              omega)
            (Pleft_subset_S S) hr2 hxSum ((S.mem_primitives).1 hprim)
        have h6q : (6 : ℕ) = S.q := by omega
        rw [h6q]
        exact Depth5Bands.mem_aperyLevel_q.mpr hxq
      · have hne : j ≠ S.q := by omega
        unfold Depth5Bands.aperyLevel
        rw [ite_eq_right hne]
        exact hxX
    have hnotshort : x ∉ sumLe S.Pleft (r - 1) := by
      intro hs
      exact (mem_bandSurv.mp hx).2 (Or.inl ⟨hr, hs⟩)
    have hj6' : j ≤ 6 := by omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjge, le_min hj6' hjle⟩,
      mem_gStratum.mpr ⟨hxa, hexact, Or.inr hnotshort⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    rcases (mem_gStratum.mp hxj) with ⟨hxa, hexact, hr0 | hshort⟩
    · omega
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap := Xlevel_isApery hxX
    have hlevel := ((S.mem_Xlevel).1 hxX).2
    have hxge : S.mult ≤ x := Xlevel_ge_mult (by omega) hxX
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hsub
      rcases hap.2 with hlt | hnot
      · omega
      · exact hnot hsub.2
    have hcut : x < (r + w) * S.mult - S.rho := by
      have hup := hlevel.2
      have hjle : j ≤ r + w - 1 := (hj'.2.trans (min_le_right _ _))
      have hstep : j + 1 ≤ r + w := by omega
      have hmul : (j + 1) * S.mult ≤ (r + w) * S.mult :=
        Nat.mul_le_mul_right _ hstep
      omega
    refine mem_bandSurv.mpr ⟨sumExact_subset_sumLe hexact, ?_⟩
    intro hb
    rcases hb with ⟨h1, hs⟩ | ⟨hmle, hmsub⟩ | ⟨h1, h1ex, h1cut⟩
    · exact hshort hs
    · exact hnotap ⟨hmle, hmsub⟩
    · rw [band_cut_eq S.mult S.rho w r S.rho_lt_mult hw] at h1cut
      exact not_le_of_gt hcut h1cut

/-- The band Hilbert counts `h_r^{(w)} = Σ_j β_{j,r}` at depth six. -/
theorem card_bandSurv_eq_sum_gbeta {S : NS} (hq : S.q = 6) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (bandSurv S S.Pleft w r).card =
      ∑ j ∈ Finset.Icc r (min 6 (r + w - 1)), gbeta S S.Pleft j r := by
  classical
  rw [bandSurv_eq_biUnion_gStratum hq hr hw]
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact gStratum_disjoint_level hij

/-- Degree-one band counts for the six bands used at depth six:
`h_1^{(w)} = Σ_{j ≤ min(w,4)} p_j - 1`. -/
theorem card_bandSurv_one {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {w : ℕ} (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    (bandSurv S S.Pleft w 1).card =
      (∑ j ∈ Finset.Icc 1 (min w 4), S.p j) - 1 := by
  classical
  have hcard := card_bandSurv_eq_sum_gbeta hq (w := w) (r := 1) le_rfl hw1
  rw [show 1 + w - 1 = w by omega] at hcard
  rw [hcard]
  have hwmin : min 6 w = w := min_eq_right hw6
  rw [hwmin]
  have hb1 := gbeta_one_eq_one hq
  have hb2 := gbeta_one_eq_level hq (j := 2) (by norm_num) (by norm_num)
  have hb3 := gbeta_one_eq_level hq (j := 3) (by norm_num) (by norm_num)
  have hb4 := gbeta_one_eq_level hq (j := 4) (by norm_num) (by norm_num)
  have hb5 := gbeta_one_eq_level hq (j := 5) (by norm_num) (by norm_num)
  have hb6 : gbeta S S.Pleft 6 1 = 0 := by
    rw [show (6 : ℕ) = S.q by omega]
    exact gbeta_one_eq_top_zero
  have hp1pos : 1 ≤ S.p 1 := by
    have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
      unfold NS.p
      rw [Plevel_one_eq (by omega : 2 ≤ S.q),
        Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
    omega
  have hsumEval : ∀ M, 1 ≤ M → M ≤ 6 →
      (∑ j ∈ Finset.Icc 1 M, gbeta S S.Pleft j 1) =
        (∑ j ∈ Finset.Icc 1 (min M 4), S.p j) - 1 := by
    intro M hM1 hM6
    interval_cases M <;>
      simp [hb1, hb2, hb3, hb4, hb5, hb6, hp5, Finset.sum_Icc_succ_top] <;>
      omega
  exact hsumEval w hw1 hw6

end

end Q6
end NumericalSemigroup
