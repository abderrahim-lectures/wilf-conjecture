import NumericalSemigroup.Depth5GenStrata
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.EnvelopeBoolean

/-!
# General-profile bands, exact-length strata and normalized tables

This file formalizes, for an arbitrary numerical semigroup `S : NS`, the
general-depth (`q >= 4`) band machinery of Paper 5
(`papers/wilf-general-profiles.tex`, Section 2):

* the exact-length strata `gStratum S Pleft j r` and their counts
  `gbeta S Pleft j r`, over the full left-primitive set `Pleft = P ∩ L`;
* the partition of every Apéry level into exact-length strata
  (`alpha_eq_sum_gbeta_gen`) and the resulting expansion of `W_0 - rho`
  (`expansion_alpha`, `expansion_beta`);
* the band survivor sets `bandSurv S Pleft w r`, their exact Hilbert counts
  `h_r^{(w)} = sum_j beta_{j,r}` and the degree-one count
  `h_1^{(w)} = sum_{j=1}^{min(w,q-1)} p_j - 1`;
* the condensed Macaulay inequality for the general band and the normalized
  table `lambda_{r,w} = h_r^{(w)} / B_r` with its monotonicity and sum
  identities (`lem:lambda`);
* the closed form `Phi_q(n) = n^2 - C(n+q-2,q-1)` (`lem:phi`).

All declarations below are proved without `sorry` or `native_decide`.
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-! ## Elementary `Pleft` and level facts -/

/-- A left primitive (an element of `Pleft`) is a primitive element below `c`. -/
lemma Pleft_primitive {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1

/-- Every left primitive is below the conductor. -/
lemma Pleft_lt_conductor {S : NS} {a : ℕ} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

/-- A primitive element of level `j < q` lies below the conductor. -/
lemma Plevel_lt_conductor_gen {S : NS} {j x : ℕ}
    (hj1 : 1 ≤ j) (hjlt : j < S.q) (hx : x ∈ S.Plevel j) : x < S.conductor := by
  have hlev := ((S.mem_Plevel).1 hx).2.1
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hrho := S.rho_lt_mult
  have hm := S.mult_pos
  rw [hc]
  -- `x < (j+1)m - rho ≤ q m - rho`
  have hstep : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
    Nat.sub_le_sub_right hmul S.rho
  omega

/-- For `2 ≤ j < q`, an Apéry element of level `j` is left-primitive exactly
when it is a primitive of level `j`. -/
lemma Xlevel_inter_Pleft_eq_gen {S : NS} {j : ℕ}
    (hj2 : 2 ≤ j) (hjlt : j < S.q) :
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
        have hj : 2 * S.mult ≤ j * S.mult :=
          Nat.mul_le_mul_right S.mult hj2
        have hlow := hlev.1
        have hrho := S.rho_lt_mult
        have hm := S.mult_pos
        have hpos : 0 < x - S.mult := by omega
        exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
          (by omega : x = S.mult + (x - S.mult))
    · exact (S.mem_Pleft).2 ⟨hxprimMem, Plevel_lt_conductor_gen (by omega) hjlt hx⟩

/-- Every left primitive lies in a unique level `1 ≤ j ≤ q-1`. -/
lemma Pleft_eq_biUnion_Plevel_gen (S : NS) (hq : 2 ≤ S.q) :
    S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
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
    have hc := S.conductor_eq_q_mul_sub_rho
    have hjlt : j < S.q := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have hlt' : x + S.rho < S.q * S.mult := by
        rw [← S.conductor_add_rho]
        omega
      simpa using hlt'
    have hj1 : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hm]
      have hmx : S.mult ≤ x := S.mult_le hxS hxpos
      simp only [one_mul]
      omega
    have hin : S.inLevel j x := by
      unfold NS.inLevel
      have hrho := S.rho_lt_mult
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      (S.mem_Plevel).2 ⟨hxS, hin, hxprimMem⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    exact (S.mem_Pleft).2 ⟨(S.mem_Plevel).1 hxj |>.2.2,
      Plevel_lt_conductor_gen hj'.1 (by omega) hxj⟩

/-- The number of left primitives is the sum of the profile entries. -/
lemma Pleft_card_eq_sum_p (S : NS) (hq : 2 ≤ S.q) :
    S.Pleft.card = ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j := by
  classical
  rw [Pleft_eq_biUnion_Plevel_gen S hq]
  rw [Finset.card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))

/-- `p_1 = α_1 + 1`: level one has the unique primitive `m` plus `X_1`. -/
lemma p_one_eq_alpha_one_add_one (S : NS) (hq : 2 ≤ S.q) :
    S.p 1 = S.alpha 1 + 1 := by
  classical
  have hP1 := Depth5Gen.Plevel_one_eq (S := S) hq
  have hcard : (S.Plevel 1).card = (S.Xlevel 1).card + 1 := by
    rw [hP1]
    exact Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)
  have hα : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [if_pos (by omega : 1 < S.q)]
  unfold NS.p
  omega

/-- `β_{j,1} = p_j` for `2 ≤ j < q`. -/
lemma gbeta_one_eq_of_lt {S : NS} {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < S.q) :
    gbeta S S.Pleft j 1 = S.p j := by
  have hg : gStratum S S.Pleft j 1 =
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
  unfold gbeta
  rw [hg]
  have hap : Depth5Bands.aperyLevel S j = S.Xlevel j := by
    unfold Depth5Bands.aperyLevel
    rw [if_neg (by omega : j ≠ S.q)]
  rw [hap, Finset.filter_mem_eq_inter, Xlevel_inter_Pleft_eq_gen hj2 hjlt]
  rfl

/-- `β_{1,1} = p_1 - 1`. -/
lemma gbeta_one_one {S : NS} (hq : 2 ≤ S.q) :
    gbeta S S.Pleft 1 1 = S.p 1 - 1 := by
  have hg : gStratum S S.Pleft 1 1 = S.Xlevel 1 := by
    ext x
    rw [mem_gStratum]
    constructor
    · rintro ⟨hx, hxA, -⟩
      rw [mem_sumExact_one] at hxA
      have hxApery : x ∈ Depth5Bands.aperyLevel S 1 := hx
      unfold Depth5Bands.aperyLevel at hxApery
      rw [if_neg (by omega : (1 : ℕ) ≠ S.q)] at hxApery
      exact hxApery
    · intro hxX
      refine ⟨?_, ?_, Or.inr ?_⟩
      · unfold Depth5Bands.aperyLevel
        rw [if_neg (by omega : (1 : ℕ) ≠ S.q)]
        exact hxX
      · exact mem_sumExact_one.mpr (Depth5Gen.Xlevel_one_subset_Pleft (S := S) hq hxX)
      · intro h0
        have hz : x = 0 := mem_sumLe_zero.mp h0
        subst hz
        exact absurd (Xlevel_pos (by omega) hxX) (by omega)
  unfold gbeta
  rw [hg]
  have := p_one_eq_alpha_one_add_one S hq
  have hα : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [if_pos (by omega : 1 < S.q)]
  omega

/-- `β_{q,1} = 0`: decomposable top-level Apéry elements are not sums of one
left primitive. -/
lemma gbeta_q_one {S : NS} : gbeta S S.Pleft S.q 1 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_gStratum.mp hx) with ⟨hxa, hx1, -⟩
  rw [mem_sumExact_one] at hx1
  have hxq : x ∈ S.XqMinusP := by
    have hx' : x ∈ Depth5Bands.aperyLevel S S.q := hxa
    exact Depth5Bands.mem_aperyLevel_q.mp hx'
  exact (Finset.mem_filter.mp hxq).2 ((S.mem_Pleft).1 hx1).1

end

end NumericalSemigroup.GeneralProfileBands

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-! ## Exact-length strata over `Pleft` at arbitrary depth -/

/-- Every Apéry-level element has a shortest representation length over
`Pleft`, between `1` and its level `j`. -/
lemma exists_gStratum_of_aperyLevel_gen {S : NS} {j x : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q) (hx : x ∈ Depth5Bands.aperyLevel S j) :
    ∃ r ∈ Finset.Icc 1 j, x ∈ gStratum S S.Pleft j r := by
  classical
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hxpos : 0 < x := Xlevel_pos hj1 hxX
  have hxS : x ∈ S := Xlevel_mem_S hxX
  by_cases hprim : x ∈ S.primitives
  · -- primitive case: `j < q` and `x` is a left primitive
    have hjne : j ≠ S.q := by
      intro hjeq
      have hxq : x ∈ S.XqMinusP := by
        rw [hjeq] at hx
        exact Depth5Bands.mem_aperyLevel_q.mp hx
      exact (Finset.mem_filter.mp hxq).2 hprim
    have hjlt : j < S.q := lt_of_le_of_ne hjq hjne
    have hxltc : x < S.conductor := by
      have hup := Xlevel_lt_upper hxX
      have hc := S.conductor_eq_q_mul_sub_rho
      have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult (by omega)
      have hrho := S.rho_lt_mult
      have hm := S.mult_pos
      rw [hc]
      omega
    have hxP : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hxltc⟩
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩, ?_⟩
    refine (mem_gStratum).mpr ⟨hx, ?_, Or.inr ?_⟩
    · exact mem_sumExact_one.mpr hxP
    · intro h0
      have hz : x = 0 := mem_sumLe_zero.mp h0
      omega
  · -- decomposable case: take the shortest representation length
    obtain ⟨l, hpriml, hsuml⟩ := exists_list_primitives S hxS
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
        Nat.mul_le_mul_right S.mult hstep
      have hrho := S.rho_lt_mult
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

/-- Partition of `aperyLevel j` into the exact-length strata. -/
theorem card_aperyLevel_eq_sum_gbeta_gen {S : NS} {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q) :
    (Depth5Bands.aperyLevel S j).card =
      ∑ r ∈ Finset.Icc 1 j, gbeta S S.Pleft j r := by
  classical
  have hunion : Depth5Bands.aperyLevel S j =
      (Finset.Icc 1 j).biUnion (fun r => gStratum S S.Pleft j r) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := exists_gStratum_of_aperyLevel_gen hj1 hjq hx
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

/-- `α_j` is the sum of its exact-length strata counts. -/
theorem alpha_eq_sum_gbeta_gen (S : NS) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = ∑ r ∈ Finset.Icc 1 j, gbeta S S.Pleft j r := by
  by_cases hjeq : j = S.q
  · subst j
    have hcard : S.alpha S.q = (Depth5Bands.aperyLevel S S.q).card := by
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_pos rfl]
    rw [hcard]
    exact card_aperyLevel_eq_sum_gbeta_gen hj1 le_rfl
  · have hjlt : j < S.q := lt_of_le_of_ne hjq hjeq
    have hcard : S.alpha j = (Depth5Bands.aperyLevel S j).card := by
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [if_pos hjlt, ite_eq_right (by omega : j ≠ S.q)]
    rw [hcard]
    exact card_aperyLevel_eq_sum_gbeta_gen hj1 hjq

/-- The band survivor set in degree `r` is exactly the union of the
exact-length strata in levels `r ≤ j ≤ min(q, r+w-1)`. -/
theorem bandSurv_eq_biUnion_gStratum_gen (S : NS) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    Depth5Gen.bandSurv S S.Pleft w r =
      (Finset.Icc r (min S.q (r + w - 1))).biUnion
        (fun j => gStratum S S.Pleft j r) := by
  classical
  ext x
  constructor
  · intro hx
    have hexact := Depth5Gen.bandSurv_exact (S := S) hr hx
    have hap := Depth5Gen.bandSurv_apery (S := S) (A := S.Pleft)
      (Depth5Gen.Pleft_subset_S S) (Depth5Gen.Pleft_ge_mult S) hw hr hx
    rcases hap with ⟨hxApery, hxcut⟩
    obtain ⟨j, hjq, hlevel⟩ := Depth5Bands.exists_level_of_apery (S := S) hxApery
    have hxge : r * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hexact
    have hjge : r ≤ j := by
      by_contra hlt
      have hstep : j + 1 ≤ r := by omega
      have hmul : (j + 1) * S.mult ≤ r * S.mult :=
        Nat.mul_le_mul_right S.mult hstep
      have hup := hlevel.2
      have hrho := S.rho_lt_mult
      omega
    have hjle : j ≤ r + w - 1 := by
      by_contra hlt
      have hstep : r + w ≤ j := by omega
      have hmul : (r + w) * S.mult ≤ j * S.mult :=
        Nat.mul_le_mul_right S.mult hstep
      have hlow := hlevel.1
      have hrho := S.rho_lt_mult
      omega
    have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hxApery, hlevel⟩
    have hxa : x ∈ Depth5Bands.aperyLevel S j := by
      by_cases hjqeq : j = S.q
      · subst j
        have hxq : x ∈ S.XqMinusP := by
          apply Finset.mem_filter.mpr
          refine ⟨hxX, ?_⟩
          intro hprim
          have hr2 : 2 ≤ r := by
            by_contra hlt
            have hr1' : r = 1 := by omega
            rw [hr1', mem_sumExact_one] at hexact
            have hxltc := Pleft_lt_conductor hexact
            have hc : S.conductor ≤ x := ((S.inLevel_q_iff).1 hlevel).1
            omega
          exact Depth5Bands.not_isPrimitive_of_sumExact
            (fun a ha => by
              have := Pleft_ge_mult S a ha
              have := S.mult_pos
              omega)
            (Depth5Gen.Pleft_subset_S S) hr2 hexact ((S.mem_primitives).1 hprim)
        exact Depth5Bands.mem_aperyLevel_q.mpr hxq
      · have hne : j ≠ S.q := hjqeq
        unfold Depth5Bands.aperyLevel
        rw [ite_eq_right hne]
        exact hxX
    have hnotshort : x ∉ sumLe S.Pleft (r - 1) := by
      intro hs
      exact (Depth5Gen.mem_bandSurv.mp hx).2 (Or.inl ⟨hr, hs⟩)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjge, le_min hjq hjle⟩,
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
        Nat.mul_le_mul_right S.mult hstep
      have hrho := S.rho_lt_mult
      omega
    refine Depth5Gen.mem_bandSurv.mpr ⟨sumExact_subset_sumLe hexact, ?_⟩
    intro hb
    rcases hb with ⟨h1, hs⟩ | ⟨hmle, hmsub⟩ | ⟨h1, h1ex, h1cut⟩
    · exact hshort hs
    · exact hnotap ⟨hmle, hmsub⟩
    · rw [Depth5Gen.band_cut_eq S.mult S.rho w r S.rho_lt_mult hw] at h1cut
      exact not_le_of_gt hcut h1cut

/-- The band Hilbert count `h_r^{(w)}` as a sum of exact-length strata
(valid for all `r ≥ 1`, `w ≥ 1`). -/
theorem card_bandSurv_eq_sum_gbeta_gen (S : NS) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (Depth5Gen.bandSurv S S.Pleft w r).card =
      ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
        gbeta S S.Pleft j r := by
  classical
  rw [bandSurv_eq_biUnion_gStratum_gen S hr hw]
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact gStratum_disjoint_level hij

end

end NumericalSemigroup.GeneralProfileBands

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-! ## Band counts, total strata, and the sumset cap -/

/-- The band-`w` Hilbert number `h_r^{(w)} = |bandSurv S Pleft w r|`. -/
noncomputable def gBand (S : NS) (w r : ℕ) : ℕ :=
  (Depth5Gen.bandSurv S S.Pleft w r).card

/-- The exact-`r` stratum count `T_r = sum_{j=r}^q β_{j,r}`. -/
noncomputable def gT (S : NS) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r S.q, gbeta S S.Pleft j r

/-- The level-`j` total of exact-length strata with length at least `2`:
`b_j = sum_{r≥2} β_{j,r}` (supported on `2 ≤ r ≤ j`). -/
noncomputable def bLevel (S : NS) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r

/-- The weighted profile sum `L_p = sum_{j=1}^{q-1} (j-1) p_j`. -/
noncomputable def Lp (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (S.q - 1), (j - 1) * S.p j

/-- The total `D = sum_{j=2}^q b_j`. -/
noncomputable def Dtotal (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 2 S.q, bLevel S j

/-- The weighted total `J = sum_{j=2}^q j b_j`. -/
noncomputable def Jtotal (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 2 S.q, j * bLevel S j

lemma gBand_zero (S : NS) (w : ℕ) : gBand S w 0 = 1 := by
  unfold gBand
  rw [Depth5Gen.bandSurv_zero]
  rfl

/-- Hilbert count formula `h_r^{(w)} = sum_j β_{j,r}`. -/
lemma gBand_eq_sum_gbeta (S : NS) {w r : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    gBand S w r =
      ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
        gbeta S S.Pleft j r := by
  unfold gBand
  exact card_bandSurv_eq_sum_gbeta_gen S hr hw

/-- At maximal width `w = q - r + 1`, the band count is the total `T_r`. -/
lemma gBand_max_width (S : NS) {r : ℕ} (hrq : r ≤ S.q) (hr : 1 ≤ r) :
    gBand S (S.q - r + 1) r = gT S r := by
  unfold gBand gT
  have hmin : min S.q (r + (S.q - r + 1) - 1) = S.q := by omega
  rw [card_bandSurv_eq_sum_gbeta_gen S hr (by omega)]
  rw [hmin]

/-- Band counts are monotone in the width `w ≥ 1`. -/
lemma gBand_mono_w (S : NS) {w w' r : ℕ} (hr : 1 ≤ r)
    (hw : 1 ≤ w) (hww : w ≤ w') :
    gBand S w r ≤ gBand S w' r := by
  have hw' : 1 ≤ w' := le_trans hw hww
  rw [gBand_eq_sum_gbeta S hr hw, gBand_eq_sum_gbeta S hr hw']
  have hminle : min S.q (r + w - 1) ≤ min S.q (r + w' - 1) := by
    exact min_le_min (le_refl S.q) (by omega)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, le_trans hj.2 hminle⟩
  · intro x hx _
    exact Nat.zero_le _

/-! ## Degree-one band count and the Macaulay bound -/

/-- `m` itself is left-primitive at every depth `q ≥ 2`. -/
lemma mult_mem_Pleft_gen {S : NS} (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft := by
  have hprim : S.IsPrimitive S.mult := by
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, ?_⟩
  rw [S.conductor_eq_q_mul_sub_rho]
  have hm := S.mult_pos
  have hrho := S.rho_lt_mult
  have hmul : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  omega

/-- `p_1 ≥ 1`, since `m ∈ Plevel 1`. -/
lemma p_one_pos {S : NS} : 1 ≤ S.p 1 := by
  unfold NS.p
  apply Finset.card_pos.mpr
  refine ⟨S.mult, (S.mem_Plevel).2 ⟨S.mult_mem, ?_, ?_⟩⟩
  · unfold NS.inLevel
    have hm := S.mult_pos
    have hrho := S.rho_lt_mult
    constructor <;> omega
  · exact (S.mem_primitives).2
      ⟨S.mult_mem, S.mult_pos, by
        intro y z hy hz hypos hzpos heq
        have hyge := S.mult_le hy hypos
        have hzge := S.mult_le hz hzpos
        omega⟩

/-- Splitting the bottom index off an `Icc` sum in an additive monoid. -/
lemma sum_Icc_one_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, f j) = f 1 + ∑ j ∈ Finset.Icc 2 N, f j := by
  have hI : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by
    simp [Finset.mem_Icc]
  rw [hI, Finset.sum_insert hnot]

/-- General sumset cap: for every `r ≥ 1`,
`sum_{j=r}^q β_{j,r} ≤ C(n + r - 2, r)` where `n = |Pleft|`. -/
theorem sum_gbeta_le_choose_gen (S : NS) (hq : 2 ≤ S.q) {r : ℕ} (hr : 1 ≤ r) :
    gT S r ≤ (S.Pleft.card + r - 2).choose r := by
  classical
  have hmP : S.mult ∈ S.Pleft := mult_mem_Pleft_gen hq
  have herase : (S.Pleft.erase S.mult).card = S.Pleft.card - 1 := by
    rw [Finset.card_erase_of_mem hmP]
  -- The union of the strata lies in the exact `r`-fold sumset of `Pleft \ {m}`.
  have hsub : (Finset.Icc r S.q).biUnion (fun j => gStratum S S.Pleft j r) ⊆
      sumExact (S.Pleft.erase S.mult) r := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases (mem_gStratum.mp hxj) with ⟨hxa, hexact, -⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap := Xlevel_isApery hxX
    have hxge : r * S.mult ≤ x := sumExact_ge (Depth5Gen.Pleft_ge_mult S) hexact
    have hmx : S.mult ≤ x := by
      have : S.mult ≤ r * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult hr
      omega
    have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hsubm
      rcases hap.2 with hlt | hnot
      · omega
      · exact hnot hsubm.2
    exact sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hexact hnot
  have hcard := (Finset.card_le_card hsub).trans
    (Depth5Bands.card_sumExact_le (S.Pleft.erase S.mult) r)
  have hsum : (∑ j ∈ Finset.Icc r S.q, gbeta S S.Pleft j r) =
      ((Finset.Icc r S.q).biUnion (fun j => gStratum S S.Pleft j r)).card := by
    rw [Finset.card_biUnion]
    · rfl
    · exact fun i _ j _ hij => gStratum_disjoint_level hij
  unfold gT
  rw [hsum]
  have hchoose : ((S.Pleft.erase S.mult).card + r - 1).choose r =
      (S.Pleft.card + r - 2).choose r := by
    rw [herase]
    have hn : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
    congr 1
    omega
  rwa [hchoose] at hcard

/-- Every band Hilbert number is bounded by `B_r = C(n+r-2,r)`. -/
lemma gBand_le_choose (S : NS) (hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    gBand S w r ≤ (S.Pleft.card + r - 2).choose r := by
  rw [gBand_eq_sum_gbeta S hr hw]
  have hsub : Finset.Icc r (min S.q (r + w - 1)) ⊆ Finset.Icc r S.q := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, le_trans hj.2 (min_le_left _ _)⟩
  have hle : (∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
        gbeta S S.Pleft j r) ≤ gT S r := by
    unfold gT
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => Nat.zero_le _)
  exact hle.trans (sum_gbeta_le_choose_gen S hq hr)

/-- Paper's degree-one band formula:
`h_1^{(w)} = sum_{j=1}^{min(w,q-1)} p_j - 1`. -/
theorem gBand_one_eq (S : NS) (hq : 2 ≤ S.q) {w : ℕ} (hw : 1 ≤ w) :
    gBand S w 1 =
      (∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j) - 1 := by
  classical
  have h1 := gBand_eq_sum_gbeta (S := S) (w := w) (r := 1) (by norm_num) hw
  -- `min q (1+w-1) = min q w`
  have harg : min S.q (1 + w - 1) = min S.q w := by congr 2; omega
  rw [harg] at h1
  rw [h1]
  by_cases hwq : w < S.q
  · -- `w < q`: both index bounds equal `w`
    have hmin1 : min S.q w = w := by omega
    have hmin2 : min (S.q - 1) w = w := by omega
    rw [hmin1, hmin2]
    have hsplit := sum_Icc_one_split (fun j => gbeta S S.Pleft j 1) hw
    rw [hsplit]
    have hg1 : gbeta S S.Pleft 1 1 = S.p 1 - 1 := gbeta_one_one hq
    rw [hg1]
    have hrest : (∑ j ∈ Finset.Icc 2 w, gbeta S S.Pleft j 1) =
        ∑ j ∈ Finset.Icc 2 w, S.p j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact gbeta_one_eq_of_lt hj.1 (by omega)
    rw [hrest]
    have hpsplit := sum_Icc_one_split (fun j => S.p j) hw
    have hp1 := p_one_pos (S := S)
    omega
  · -- `q ≤ w`: the sum runs to level `q`, where `β_{q,1} = 0`
    have hqw : S.q ≤ w := by omega
    have hmin1 : min S.q w = S.q := by omega
    have hmin2 : min (S.q - 1) w = S.q - 1 := by omega
    rw [hmin1, hmin2]
    have hq1 : 1 ≤ S.q - 1 := by omega
    have hI : Finset.Icc 1 S.q = Finset.Icc 1 (S.q - 1) ∪ {S.q} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (S.q - 1)) ({S.q} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro j hj hjs
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
      omega
    rw [hI, Finset.sum_union hdisj, Finset.sum_singleton, gbeta_q_one]
    have hsplit := sum_Icc_one_split (fun j => gbeta S S.Pleft j 1) hq1
    rw [hsplit]
    have hg1 : gbeta S S.Pleft 1 1 = S.p 1 - 1 := gbeta_one_one hq
    rw [hg1]
    have hrest : (∑ j ∈ Finset.Icc 2 (S.q - 1), gbeta S S.Pleft j 1) =
        ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact gbeta_one_eq_of_lt hj.1 (by omega)
    rw [hrest]
    have hpsplit := sum_Icc_one_split (fun j => S.p j) hq1
    have hp1 := p_one_pos (S := S)
    omega

/-- `h_1^{(w)} ≤ n - 1`, where `n = |Pleft|`. -/
theorem gBand_one_le (S : NS) (hq : 2 ≤ S.q) {w : ℕ} (hw : 1 ≤ w) :
    gBand S w 1 ≤ S.Pleft.card - 1 := by
  rw [gBand_one_eq S hq hw]
  have hcard := Pleft_card_eq_sum_p S hq
  have hsub : Finset.Icc 1 (min (S.q - 1) w) ⊆ Finset.Icc 1 (S.q - 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, le_trans hj.2 (min_le_left _ _)⟩
  have hle : (∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j) ≤
      ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [hcard]
  have hp1 := p_one_pos (S := S)
  have hpos : 1 ≤ ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j := by
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (S.q - 1) := by
      rw [Finset.mem_Icc]; omega
    have hle1 : S.p 1 ≤ ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (S.p j)) hmem1
    omega
  omega

/-- General band-Macaulay inequality:
`r h_r^{(w)} ≤ (h_1^{(w)} + r - 1) h_{r-1}^{(w)}` for `r ≥ 1`. -/
theorem gBandMacaulay (S : NS) (hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    r * gBand S w r ≤ (gBand S w 1 + r - 1) * gBand S w (r - 1) := by
  have h := Depth5Gen.bandMacaulay_gen (S := S) (A := S.Pleft) (w := w)
    (Depth5Gen.Pleft_subset_S S) (Depth5Gen.Pleft_ge_mult S) hw (d := r) hr
  simpa [gBand] using h

end

end NumericalSemigroup.GeneralProfileBands

/-! ## Width sum of band counts and the expansion of `W_0 - ρ` -/

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-- Summing the band counts over widths recovers the weighted exact-strata
sum: for `1 ≤ r ≤ q`,
`∑_{w=1}^{q-r} h_r^{(w)} = ∑_{j=r}^{q-1} (q-j) β_{j,r}`. -/
theorem sum_gBand_eq_widths (S : NS) {r : ℕ} (hr : 1 ≤ r) (hrq : r ≤ S.q) :
    (∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r) =
      ∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * gbeta S S.Pleft j r := by
  have hinner : ∀ w ∈ Finset.Icc 1 (S.q - r),
      gBand S w r = ∑ t ∈ Finset.range w, gbeta S S.Pleft (r + t) r := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    have hw1 : 1 ≤ w := hw.1
    have hwq : w ≤ S.q - r := hw.2
    rw [gBand_eq_sum_gbeta S hr hw1]
    have hmin : min S.q (r + w - 1) = r + (w - 1) := by omega
    rw [hmin]
    have hI : Finset.Icc r (r + (w - 1)) = Finset.Ico r (r + (w - 1) + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range]
    have hlen : r + (w - 1) + 1 - r = w := by omega
    rw [hlen]
  rw [Finset.sum_congr rfl hinner]
  have hIcc : Finset.Icc 1 (S.q - r) = Finset.Ico 1 (S.q - r + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hrewrite : (∑ k ∈ Finset.range (S.q - r + 1 - 1),
      ∑ t ∈ Finset.range (1 + k), gbeta S S.Pleft (r + t) r) =
      ∑ i ∈ Finset.range (S.q - r),
        ∑ t ∈ Finset.range (i + 1), gbeta S S.Pleft (r + t) r := by
    rw [show S.q - r + 1 - 1 = S.q - r by omega]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show 1 + i = i + 1 by omega]
  rw [hrewrite]
  rw [TauCetiPath.sum_prefix_identity (fun t => gbeta S S.Pleft (r + t) r) (S.q - r)]
  let g : ℕ → ℕ := fun t => (S.q - (r + t)) * gbeta S S.Pleft (r + t) r
  have hstep : (∑ t ∈ Finset.range (S.q - r),
        (S.q - r - t) * gbeta S S.Pleft (r + t) r) =
      ∑ t ∈ Finset.range (S.q - r), g t := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    unfold g
    have : S.q - r - t = S.q - (r + t) := by omega
    rw [this]
  rw [hstep]
  have hshift : (∑ t ∈ Finset.range (S.q - r), g t) =
      ∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * gbeta S S.Pleft j r := by
    rw [show Finset.Icc r (S.q - 1) = Finset.Ico r (S.q - 1 + 1) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : S.q - 1 + 1 - r = S.q - r := by omega
    rw [hlen]
  exact hshift

/-- The general-profile expansion in the Apéry counts `α_i`:
`W_0 - ρ = ∑_{i=0}^{q-1} (n(q-i)-q) α_i - q α_q`. -/
theorem expansion_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ)))
      - (S.q : ℤ) * (S.alpha S.q : ℤ) := by
  have hL := N2Assembly.L_card_eq_sum_alpha S hq
  have hdq := N2Assembly.dq_eq_sum_alpha S hq
  have hW : S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.q : ℤ) * (S.dq : ℤ) := by
    unfold NS.W0
    ring
  rw [hW]
  have hLZ : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q,
        ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hL]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_sub hiq]
  have hdqZ : (S.dq : ℤ) =
      (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) + (S.alpha S.q : ℤ) := by
    rw [hdq, Finset.sum_range_succ]
    push_cast
    ring
  rw [hLZ, hdqZ]
  rw [mul_add]
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  have hAB : (∑ i ∈ Finset.range S.q,
        (S.Pleft.card : ℤ) * (((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))) -
      (∑ i ∈ Finset.range S.q, (S.q : ℤ) * (S.alpha i : ℤ)) =
      ∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [sub_add_eq_sub_sub, hAB]

/-- For `2 ≤ j < q`, `α_j = p_j + b_j`. -/
lemma alpha_eq_p_add_bLevel {S : NS} (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjlt : j < S.q) :
    S.alpha j = S.p j + bLevel S j := by
  have hα := alpha_eq_sum_gbeta_gen S (by omega : 1 ≤ j) (by omega : j ≤ S.q)
  rw [hα]
  have hsplit := sum_Icc_one_split (fun r => gbeta S S.Pleft j r) (by omega : 1 ≤ j)
  rw [hsplit]
  have h1 : gbeta S S.Pleft j 1 = S.p j := gbeta_one_eq_of_lt hj2 hjlt
  rw [h1]
  rfl

/-- At the top level, `α_q = b_q`. -/
lemma alpha_q_eq_bLevel {S : NS} (hq : 2 ≤ S.q) :
    S.alpha S.q = bLevel S S.q := by
  have hα := alpha_eq_sum_gbeta_gen S (by omega : 1 ≤ S.q) le_rfl
  rw [hα]
  have hsplit := sum_Icc_one_split (fun r => gbeta S S.Pleft S.q r) (by omega : 1 ≤ S.q)
  rw [hsplit, gbeta_q_one, bLevel, zero_add]

end

end NumericalSemigroup.GeneralProfileBands

/-! ## Expanding `W_0 - ρ` in profile entries and `b_j` -/

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-- Split form of `expansion_alpha`, separating levels `0`, `1`, `2..q-1`
and the top level. -/
lemma expansion_alpha_split (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      ((S.Pleft.card : ℤ) * (S.q : ℤ) - (S.q : ℤ)) +
      ((S.Pleft.card : ℤ) * ((S.q : ℤ) - 1) - (S.q : ℤ)) *
        ((S.p 1 : ℤ) - 1) +
      (∑ j ∈ Finset.Icc 2 (S.q - 1),
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (S.alpha j : ℤ))) -
      (S.q : ℤ) * (S.alpha S.q : ℤ) := by
  rw [expansion_alpha S (by omega : 2 ≤ S.q)]
  have h0 := N2Assembly.alpha_zero_NS S (by omega : 1 ≤ S.q)
  have h1 : S.p 1 = S.alpha 1 + 1 := p_one_eq_alpha_one_add_one S (by omega)
  have hα1 : (S.alpha 1 : ℤ) = (S.p 1 : ℤ) - 1 := by
    have : (S.p 1 : ℤ) = (S.alpha 1 : ℤ) + 1 := by exact_mod_cast h1
    omega
  have hrange : Finset.range S.q =
      insert 0 (insert 1 (Finset.Icc 2 (S.q - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (S.q - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert h0not, Finset.sum_insert h1not]
  rw [h0, hα1]
  ring_nf

/-- The profile-only part of the expansion collects into
`n(n-1)(q-1) - n L_p`. -/
lemma expansion_p_part (S : NS) (hq : 4 ≤ S.q) :
    ((S.Pleft.card : ℤ) * (S.q : ℤ) - (S.q : ℤ)) +
      ((S.Pleft.card : ℤ) * ((S.q : ℤ) - 1) - (S.q : ℤ)) *
        ((S.p 1 : ℤ) - 1) +
      (∑ j ∈ Finset.Icc 2 (S.q - 1),
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (S.p j : ℤ))) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) := by
  classical
  let s := Finset.Icc 2 (S.q - 1)
  let pZ : ℕ → ℤ := fun j => (S.p j : ℤ)
  let N : ℤ := ∑ j ∈ s, pZ j
  let W : ℤ := ∑ j ∈ s, ((j : ℤ) - 1) * pZ j
  -- split `Pleft.card = p_1 + N`
  have hcard := Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  have hsplit := sum_Icc_one_split (fun j => S.p j) (by omega : 1 ≤ S.q - 1)
  have hn : (S.Pleft.card : ℤ) = pZ 1 + N := by
    rw [hcard, hsplit]
    push_cast
    rfl
  -- identify `Lp` with `W`
  have hLp : (Lp S : ℤ) = W := by
    unfold Lp
    rw [Nat.cast_sum]
    have hcast : (∑ j ∈ Finset.Icc 1 (S.q - 1), ↑((j - 1) * S.p j)) =
        ∑ j ∈ Finset.Icc 1 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_mul, Nat.cast_sub hj.1]
      norm_num
    rw [hcast]
    have hsplitZ := sum_Icc_one_split
      (fun j : ℕ => ((j : ℤ) - 1) * (S.p j : ℤ)) (by omega : 1 ≤ S.q - 1)
    rw [hsplitZ]
    have hzero : (((1 : ℕ) : ℤ) - 1) * (S.p 1 : ℤ) = 0 := by norm_num
    rw [hzero, zero_add]
  -- rewrite the `(q - j)` weighted sum
  have hsum_qj : (∑ j ∈ s, (((S.q : ℤ) - (j : ℤ)) * pZ j)) =
      ((S.q : ℤ) - 1) * N - W := by
    have hterm : ∀ j ∈ s,
        (((S.q : ℤ) - (j : ℤ)) * pZ j) =
          (((S.q : ℤ) - 1) * pZ j) - (((j : ℤ) - 1) * pZ j) := by
      intro j hj
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.mul_sum]
  -- rewrite the whole `j`-sum
  have hsum_main : (∑ j ∈ s,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          pZ j)) =
      (S.Pleft.card : ℤ) * (((S.q : ℤ) - 1) * N - W) - (S.q : ℤ) * N := by
    have hterm : ∀ j ∈ s,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          pZ j) =
          (S.Pleft.card : ℤ) * (((S.q : ℤ) - (j : ℤ)) * pZ j) -
            (S.q : ℤ) * pZ j := by
      intro j hj
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_qj]
  -- substitute and finish by pure algebra
  simp only [pZ] at hsum_main hn ⊢
  rw [hsum_main, hLp, hn]
  ring

end

end NumericalSemigroup.GeneralProfileBands

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-- Exact general-profile expansion of `W_0 - ρ` in the level quantities
`b_j = sum_{r≥2} β_{j,r}`:
`W_0 - ρ = n(n-1)(q-1) - n L_p + ∑_{j=2}^q (n(q-j)-q) b_j`. -/
theorem expansion_beta (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) +
        ∑ j ∈ Finset.Icc 2 S.q,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (bLevel S j : ℤ)) := by
  classical
  let s := Finset.Icc 2 (S.q - 1)
  let coef : ℕ → ℤ := fun j =>
    (S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)
  -- split the `alpha` sum into `p` and `b` parts
  have hα : ∀ j ∈ s, (S.alpha j : ℤ) = (S.p j : ℤ) + (bLevel S j : ℤ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [alpha_eq_p_add_bLevel (S := S) (by omega : 2 ≤ S.q) hj.1 (by omega)]
    push_cast
    rfl
  have hsum_pb : (∑ j ∈ s, coef j * (S.alpha j : ℤ)) =
      (∑ j ∈ s, coef j * (S.p j : ℤ)) +
        ∑ j ∈ s, coef j * (bLevel S j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hα j hj]
    ring
  -- combine the `b`-sum on `2..q-1` with the top term `-q b_q`
  have hcombine : (∑ j ∈ s, coef j * (bLevel S j : ℤ)) -
        (S.q : ℤ) * (bLevel S S.q : ℤ) =
      ∑ j ∈ Finset.Icc 2 S.q, coef j * (bLevel S j : ℤ) := by
    have hI : Finset.Icc 2 S.q = s ∪ {S.q} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, s]
      omega
    have hdisj : Disjoint s ({S.q} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro j hj hjs
      simp only [Finset.mem_Icc, Finset.mem_singleton, s] at hj hjs
      omega
    rw [hI, Finset.sum_union hdisj, Finset.sum_singleton]
    have hcoefq : coef S.q = -(S.q : ℤ) := by
      unfold coef
      ring
    rw [hcoefq]
    ring
  have hαq : (S.alpha S.q : ℤ) = (bLevel S S.q : ℤ) := by
    rw [alpha_q_eq_bLevel (S := S) (by omega : 2 ≤ S.q)]
  have hαq' : (S.alpha S.q : ℤ) = (bLevel S S.q : ℤ) := hαq
  rw [expansion_alpha_split S hq, hαq', hsum_pb]
  rw [show ((S.Pleft.card : ℤ) * (S.q : ℤ) - (S.q : ℤ)) +
      ((S.Pleft.card : ℤ) * ((S.q : ℤ) - 1) - (S.q : ℤ)) *
        ((S.p 1 : ℤ) - 1) +
      ((∑ j ∈ s, coef j * (S.p j : ℤ)) +
        ∑ j ∈ s, coef j * (bLevel S j : ℤ)) -
      (S.q : ℤ) * (bLevel S S.q : ℤ) =
      (((S.Pleft.card : ℤ) * (S.q : ℤ) - (S.q : ℤ)) +
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - 1) - (S.q : ℤ)) *
          ((S.p 1 : ℤ) - 1) +
        (∑ j ∈ s, coef j * (S.p j : ℤ))) +
      ((∑ j ∈ s, coef j * (bLevel S j : ℤ)) -
        (S.q : ℤ) * (bLevel S S.q : ℤ)) by ring]
  rw [hcombine, expansion_p_part S hq]

/-- The equivalent `D, J` form of the expansion:
`W_0 - ρ = n(n-1)(q-1) - n L_p + (n-1) q D - n J`. -/
theorem expansion_beta_DJ (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) +
        ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) * (Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (Jtotal S : ℤ) := by
  rw [expansion_beta S hq]
  have hsum : (∑ j ∈ Finset.Icc 2 S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (bLevel S j : ℤ))) =
      ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) * (Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (Jtotal S : ℤ) := by
    unfold Dtotal Jtotal
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    ring
  rw [hsum]
  ring

end

end NumericalSemigroup.GeneralProfileBands


/-! ## The closed form of `Phi_q` (Lemma `lem:phi`) -/

namespace NumericalSemigroup.GeneralProfileBands

/-- The elementary binomial identity behind the `q = 4` base case:
`C(n+2, 3) = n^2 + C(n, 3)`. -/
lemma choose_add_two_three (n : ℕ) : (n + 2).choose 3 = n ^ 2 + n.choose 3 := by
  have h1 : (n + 2).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 := by
    simpa using Nat.choose_succ_succ (n + 1) 2
  have h2 : (n + 1).choose 2 = n + n.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ n 1
  have h3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
    simpa using Nat.choose_succ_succ n 2
  have h2m : n.choose 2 + n.choose 2 = n * (n - 1) := by
    have h := Nat.two_mul_choose_two n
    omega
  have hn : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => simp
    | succ k =>
        simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
        ring
  rw [h1, h2, h3]
  calc n + n.choose 2 + (n.choose 2 + n.choose 3)
      = (n.choose 2 + n.choose 2) + n + n.choose 3 := by ring
    _ = n * (n - 1) + n + n.choose 3 := by rw [h2m]
    _ = n ^ 2 + n.choose 3 := by rw [hn]

/-- The exact depth recurrence
`Phi_{q+1}(n) = Phi_q(n) - C(n+q-2, q)` for `q ≥ 4`. -/
lemma Phi_succ (q n : ℕ) (hq : 4 ≤ q) :
    NumericalSemigroup.FinalConditional.Phi (q + 1) n =
      NumericalSemigroup.FinalConditional.Phi q n -
        (Nat.choose (n + q - 2) q : ℤ) := by
  unfold NumericalSemigroup.FinalConditional.Phi
  have hI : Finset.Ico 4 (q + 1) = insert q (Finset.Ico 4 q) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hqnot : q ∉ Finset.Ico 4 q := by
    simp only [Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_insert hqnot]
  ring

/-- **Lemma `lem:phi`** (hockey-stick closed form):
for `q ≥ 4` and every `n`,
`Phi_q(n) = -C(n,3) - ∑_{r=4}^{q-1} C(n+r-2,r) = n^2 - C(n+q-2,q-1)`. -/
theorem Phi_closed_form (q n : ℕ) (hq : 4 ≤ q) :
    NumericalSemigroup.FinalConditional.Phi q n =
      (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
  induction q, hq using Nat.le_induction with
  | base =>
      unfold NumericalSemigroup.FinalConditional.Phi
      have hI : Finset.Ico 4 4 = (∅ : Finset ℕ) := by simp
      rw [hI, Finset.sum_empty, sub_zero]
      have h := choose_add_two_three n
      have hZ : ((n + 2).choose 3 : ℤ) = (n : ℤ) ^ 2 + (n.choose 3 : ℤ) := by
        rw [h]
        push_cast
        ring
      have harg : n + 4 - 2 = n + 2 := by omega
      have hk : 4 - 1 = 3 := by norm_num
      rw [harg, hk, hZ]
      ring
  | succ q hq ih =>
      rw [Phi_succ q n hq, ih]
      have hpascal := Nat.choose_succ_succ (n + q - 2) (q - 1)
      simp only [Nat.succ_eq_add_one] at hpascal
      have harg1 : n + q - 2 + 1 = n + q - 1 := by omega
      have harg2 : q - 1 + 1 = q := by omega
      rw [harg1, harg2] at hpascal
      have hpZ : ((n + q - 1).choose q : ℤ) =
          ((n + q - 2).choose (q - 1) : ℤ) + ((n + q - 2).choose q : ℤ) := by
        exact_mod_cast hpascal
      have hargS : n + (q + 1) - 2 = n + q - 1 := by omega
      have hkS : q + 1 - 1 = q := by omega
      rw [hargS, hkS, hpZ]
      ring

end NumericalSemigroup.GeneralProfileBands


/-! ## The normalized band table `λ_{r,w}` (`lem:lambda`) -/

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-- `B_r = C(n + r - 2, r)` as a natural number. -/
def gB (n r : ℕ) : ℕ := (n + r - 2).choose r

/-- The normalized band entry `λ_{r,w} = h_r^{(w)} / B_r`, with
`λ_{r,0} = 0`. -/
noncomputable def gLam (S : NS) (r w : ℕ) : ℚ :=
  if w = 0 then 0 else
    (gBand S w r : ℚ) / (gB S.Pleft.card r : ℚ)

lemma gB_pos {n r : ℕ} (hn : 2 ≤ n) : 0 < gB n r := by
  unfold gB
  exact Nat.choose_pos (by omega)

lemma gB_cast_eq_B (n r : ℕ) : (gB n r : ℚ) = EnvelopeBoolean.B n r := by
  unfold gB EnvelopeBoolean.B
  push_cast
  rfl

lemma gB_cast_pos {n r : ℕ} (hn : 2 ≤ n) : (0 : ℚ) < (gB n r : ℚ) := by
  exact_mod_cast gB_pos (r := r) hn

/-- `r * B_r = (n+r-2) * B_{r-1}` in `ℚ` (for `r ≥ 1`). -/
lemma gB_mul_succ_cast {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (gB n r : ℚ) * (r : ℚ) = (gB n (r - 1) : ℚ) * ((n + r - 2 : ℕ) : ℚ) := by
  have h := EnvelopeBoolean.B_succ_mul (n := n) hn (r - 1)
  have hsucc : r - 1 + 1 = r := by omega
  have harg : n + (r - 1) - 1 = n + r - 2 := by omega
  rw [hsucc, harg] at h
  rw [gB_cast_eq_B n r, gB_cast_eq_B n (r - 1)]
  -- h has `B n r * r = B n (r-1) * (n+r-2)` in `ℚ`
  exact h

lemma gLam_zero (S : NS) (r : ℕ) : gLam S r 0 = 0 := by
  simp [gLam]

lemma gLam_def {S : NS} {r w : ℕ} (hw : w ≠ 0) :
    gLam S r w = (gBand S w r : ℚ) / (gB S.Pleft.card r : ℚ) := by
  simp [gLam, hw]

lemma gLam_nonneg (S : NS) (hn : 2 ≤ S.Pleft.card) (r w : ℕ) :
    0 ≤ gLam S r w := by
  by_cases hw : w = 0
  · subst hw
    rw [gLam_zero]
  · rw [gLam_def hw]
    exact div_nonneg (by positivity) (le_of_lt (gB_cast_pos hn))

lemma gLam_le_one (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {r : ℕ} (hr : 2 ≤ r) (w : ℕ) :
    gLam S r w ≤ 1 := by
  by_cases hw : w = 0
  · subst hw
    rw [gLam_zero]
    norm_num
  · rw [gLam_def hw]
    have hle : gBand S w r ≤ gB S.Pleft.card r := by
      unfold gB
      exact gBand_le_choose S hq (by omega) (by omega)
    have hpos : (0 : ℚ) < (gB S.Pleft.card r : ℚ) := gB_cast_pos hn
    rw [div_le_one hpos]
    exact_mod_cast hle

lemma gLam_mono_w (S : NS) (hn : 2 ≤ S.Pleft.card) {r : ℕ}
    (hr : 2 ≤ r) (w : ℕ) :
    gLam S r w ≤ gLam S r (w + 1) := by
  by_cases hw : w = 0
  · subst hw
    rw [gLam_zero]
    exact gLam_nonneg S hn r 1
  · have hw1 : 1 ≤ w := by omega
    have hw' : w + 1 ≠ 0 := by omega
    rw [gLam_def hw, gLam_def hw']
    have hpos : (0 : ℚ) < (gB S.Pleft.card r : ℚ) := gB_cast_pos hn
    apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
    exact_mod_cast gBand_mono_w S (by omega : 1 ≤ r) hw1 (Nat.le_succ w)

lemma gLam_mono_r (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {r w : ℕ} (hr : 3 ≤ r) :
    gLam S r w ≤ gLam S (r - 1) w := by
  by_cases hw : w = 0
  · subst hw
    rw [gLam_zero, gLam_zero]
  · have hw1 : 1 ≤ w := by omega
    rw [gLam_def hw, gLam_def hw]
    -- reduce to the integer band-Macaulay inequality
    have hmac := gBandMacaulay S hq (by omega : 1 ≤ r) hw1
    have h1le := gBand_one_le S hq hw1
    have hnb : gBand S w 1 + r - 1 ≤ S.Pleft.card + r - 2 := by omega
    have hnat : r * gBand S w r ≤
        (S.Pleft.card + r - 2) * gBand S w (r - 1) := by
      have hmul : (gBand S w 1 + r - 1) * gBand S w (r - 1) ≤
          (S.Pleft.card + r - 2) * gBand S w (r - 1) :=
        Nat.mul_le_mul_right (gBand S w (r - 1)) hnb
      exact hmac.trans hmul
    have hr1 : 1 ≤ r := by omega
    have hBrel := gB_mul_succ_cast (n := S.Pleft.card) hn hr1
    -- cast the integer inequality to `ℚ`
    have hcast : (r : ℚ) * (gBand S w r : ℚ) ≤
        ((S.Pleft.card + r - 2 : ℕ) : ℚ) * (gBand S w (r - 1) : ℚ) := by
      exact_mod_cast hnat
    have hBr : (0 : ℚ) < (gB S.Pleft.card r : ℚ) := gB_cast_pos hn
    have hBrm : (0 : ℚ) < (gB S.Pleft.card (r - 1) : ℚ) := gB_cast_pos hn
    rw [div_le_div_iff₀ hBr hBrm]
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hmain : (r : ℚ) * ((gBand S w r : ℚ) * (gB S.Pleft.card (r - 1) : ℚ)) ≤
        (r : ℚ) * ((gBand S w (r - 1) : ℚ) * (gB S.Pleft.card r : ℚ)) := by
      have h1 := mul_le_mul_of_nonneg_right hcast (le_of_lt hBrm)
      -- h1 : r * h_r * B_{r-1} ≤ (n+r-2) * h_{r-1} * B_{r-1}
      nlinarith [h1, hBrel, hBr, hBrm]
    exact (mul_le_mul_iff_left₀ hrpos).mp (by simpa [mul_comm] using hmain)

end

end NumericalSemigroup.GeneralProfileBands

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-- Triangular interchange for arbitrary additive monoids. -/
lemma sum_triangular_gen {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (Q : ℕ) :
    (∑ j ∈ Finset.Icc 2 Q, ∑ r ∈ Finset.Icc 2 j, g j r) =
      ∑ r ∈ Finset.Icc 2 Q, ∑ j ∈ Finset.Icc r Q, g j r := by
  classical
  have hL : (∑ j ∈ Finset.Icc 2 Q, ∑ r ∈ Finset.Icc 2 j, g j r) =
      ∑ j ∈ Finset.Icc 2 Q,
        ∑ r ∈ Finset.Icc 2 Q, (if r ≤ j then g j r else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [← Finset.sum_filter]
    have hf : (Finset.Icc 2 Q).filter (fun r => r ≤ j) = Finset.Icc 2 j := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hf]
  have hR : (∑ r ∈ Finset.Icc 2 Q, ∑ j ∈ Finset.Icc r Q, g j r) =
      ∑ r ∈ Finset.Icc 2 Q,
        ∑ j ∈ Finset.Icc 2 Q, (if r ≤ j then g j r else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [← Finset.sum_filter]
    have hf : (Finset.Icc 2 Q).filter (fun j => r ≤ j) = Finset.Icc r Q := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hf]
  rw [hL, hR, Finset.sum_comm]

/-- `B_r * λ_{r,w} = h_r^{(w)}` for `w ≥ 1`. -/
lemma gB_mul_gLam {S : NS} (hn : 2 ≤ S.Pleft.card) {r w : ℕ} (hw : 1 ≤ w) :
    (gB S.Pleft.card r : ℚ) * gLam S r w = (gBand S w r : ℚ) := by
  rw [gLam_def (by omega : w ≠ 0)]
  have hne : (gB S.Pleft.card r : ℚ) ≠ 0 := ne_of_gt (gB_cast_pos hn)
  field_simp [hne]

/-- The top-stratum identity `∑_r B_r (λ_{r,W_r}-λ_{r,W_r-1}) = α_q`. -/
theorem alpha_q_eq_sum_B_lambda (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (S.alpha S.q : ℚ) =
      ∑ r ∈ Finset.Icc 2 S.q,
        (gB S.Pleft.card r : ℚ) *
          (gLam S r (S.q + 1 - r) - gLam S r (S.q - r)) := by
  classical
  have hterm : ∀ r ∈ Finset.Icc 2 S.q,
      (gB S.Pleft.card r : ℚ) *
          (gLam S r (S.q + 1 - r) - gLam S r (S.q - r)) =
        (gbeta S S.Pleft S.q r : ℚ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr2 : 2 ≤ r := hr.1
    have hrq : r ≤ S.q := hr.2
    by_cases hreq : r = S.q
    · -- top index: `W_r = 1` and `λ_{q,0} = 0`
      subst r
      have hW0 : S.q - S.q = 0 := by omega
      rw [hW0, gLam_zero, sub_zero]
      have hW1 : S.q + 1 - S.q = 1 := by omega
      rw [hW1]
      rw [gB_mul_gLam hn (by norm_num : 1 ≤ 1)]
      rw [gBand_eq_sum_gbeta S (by omega : 1 ≤ S.q) (by norm_num : 1 ≤ 1)]
      have hI : Finset.Icc S.q (min S.q (S.q + 1 - 1)) = {S.q} := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_singleton]
        omega
      rw [hI, Finset.sum_singleton]
    · -- `r < q`: subtract the `j ≤ q-1` band counts
      have hrlt : r < S.q := lt_of_le_of_ne hrq hreq
      have hW1 : 1 ≤ S.q + 1 - r := by omega
      have hW0 : 1 ≤ S.q - r := by omega
      have hne1 : S.q + 1 - r ≠ 0 := by omega
      have hne0 : S.q - r ≠ 0 := by omega
      have h1 : (gB S.Pleft.card r : ℚ) * gLam S r (S.q + 1 - r) =
          (gBand S (S.q + 1 - r) r : ℚ) := gB_mul_gLam hn hW1
      have h0 : (gB S.Pleft.card r : ℚ) * gLam S r (S.q - r) =
          (gBand S (S.q - r) r : ℚ) := gB_mul_gLam hn hW0
      rw [mul_sub, h1, h0]
      -- compare the two band sums
      have hb1 : gBand S (S.q + 1 - r) r =
          ∑ j ∈ Finset.Icc r S.q, gbeta S S.Pleft j r := by
        rw [gBand_eq_sum_gbeta S (by omega : 1 ≤ r) hW1]
        congr 1
        congr 1
        omega
      have hb0 : gBand S (S.q - r) r =
          ∑ j ∈ Finset.Icc r (S.q - 1), gbeta S S.Pleft j r := by
        rw [gBand_eq_sum_gbeta S (by omega : 1 ≤ r) hW0]
        congr 1
        congr 1
        omega
      rw [hb1, hb0]
      have hI : Finset.Icc r S.q = Finset.Icc r (S.q - 1) ∪ {S.q} := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Icc r (S.q - 1)) ({S.q} : Finset ℕ) := by
        rw [Finset.disjoint_left]
        intro j hj hjs
        simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
        omega
      rw [hI, Finset.sum_union hdisj, Finset.sum_singleton]
      push_cast
      ring
  calc (S.alpha S.q : ℚ) =
      ∑ r ∈ Finset.Icc 2 S.q, (gbeta S S.Pleft S.q r : ℚ) := by
        rw [alpha_q_eq_bLevel (S := S) (by omega : 2 ≤ S.q)]
        unfold bLevel
        push_cast
        rfl
    _ = ∑ r ∈ Finset.Icc 2 S.q,
        (gB S.Pleft.card r : ℚ) *
          (gLam S r (S.q + 1 - r) - gLam S r (S.q - r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact (hterm r hr).symm

/-- The mass identity `C = ∑_{i<q} α_i = n + ∑_{r=2}^{q-1} B_r λ_{r,W_r-1}`. -/
theorem C_eq_n_add_sum_B_lambda (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    ((∑ i ∈ Finset.range S.q, S.alpha i : ℕ) : ℚ) =
      (S.Pleft.card : ℚ) +
      ∑ r ∈ Finset.Icc 2 (S.q - 1),
        (gB S.Pleft.card r : ℚ) * gLam S r (S.q - r) := by
  classical
  -- First express the left side using `p_j + b_j`.
  have hrange : Finset.range S.q =
      insert 0 (insert 1 (Finset.Icc 2 (S.q - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (S.q - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hα0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega : 1 ≤ S.q)
  have hα1 : S.alpha 1 = S.p 1 - 1 := by
    have := p_one_eq_alpha_one_add_one S (by omega : 2 ≤ S.q)
    omega
  have hLHS_nat : (∑ i ∈ Finset.range S.q, S.alpha i) =
      S.Pleft.card + ∑ i ∈ Finset.Icc 2 (S.q - 1), bLevel S i := by
    rw [hrange, Finset.sum_insert h0not, Finset.sum_insert h1not, hα0, hα1]
    have hsum_i : (∑ i ∈ Finset.Icc 2 (S.q - 1), S.alpha i) =
        (∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i) +
          ∑ i ∈ Finset.Icc 2 (S.q - 1), bLevel S i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact alpha_eq_p_add_bLevel (S := S) (by omega : 2 ≤ S.q) hi.1 (by omega)
    rw [hsum_i]
    have hcard := Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
    have hsplit := sum_Icc_one_split (fun j => S.p j) (by omega : 1 ≤ S.q - 1)
    rw [hcard, hsplit]
    have hp1 := p_one_pos (S := S)
    omega
  -- Triangular swap for the `bLevel` sum.
  have htri : (∑ i ∈ Finset.Icc 2 (S.q - 1), bLevel S i) =
      ∑ r ∈ Finset.Icc 2 (S.q - 1),
        ∑ j ∈ Finset.Icc r (S.q - 1), gbeta S S.Pleft j r := by
    have hcast : (∑ i ∈ Finset.Icc 2 (S.q - 1), bLevel S i) =
        ∑ j ∈ Finset.Icc 2 (S.q - 1),
          ∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold bLevel
      rfl
    rw [hcast]
    exact sum_triangular_gen (fun j r => gbeta S S.Pleft j r) (S.q - 1)
  -- Rewrite the `λ` sum via `B_r λ_{r,q-r} = h_r^{(q-r)}`.
  have hRHS : (∑ r ∈ Finset.Icc 2 (S.q - 1),
        (gB S.Pleft.card r : ℚ) * gLam S r (S.q - r)) =
      ∑ r ∈ Finset.Icc 2 (S.q - 1),
        ∑ j ∈ Finset.Icc r (S.q - 1), (gbeta S S.Pleft j r : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hw : 1 ≤ S.q - r := by omega
    rw [gB_mul_gLam hn hw]
    have hb : gBand S (S.q - r) r =
        ∑ j ∈ Finset.Icc r (S.q - 1), gbeta S S.Pleft j r := by
      rw [gBand_eq_sum_gbeta S (by omega : 1 ≤ r) hw]
      congr 1
      congr 1
      omega
    rw [hb]
    push_cast
    rfl
  rw [hLHS_nat, htri]
  push_cast
  rw [hRHS]

end

end NumericalSemigroup.GeneralProfileBands

/-! ## Sumset caps and the gap form `G_q(S) = W_0 - Phi_q(n)` -/

namespace NumericalSemigroup.GeneralProfileBands

noncomputable section

/-- Cap for exact two-fold sums: `∑_{j=2}^q β_{j,2} ≤ C(n, 2)`. -/
lemma sumset_cap_two (S : NS) (hq : 2 ≤ S.q) :
    gT S 2 ≤ (S.Pleft.card).choose 2 := by
  have h := sum_gbeta_le_choose_gen S hq (r := 2) (by norm_num)
  have harg : S.Pleft.card + 2 - 2 = S.Pleft.card := by omega
  rwa [harg] at h

/-- Cap for exact three-fold sums: `∑_{j=3}^q β_{j,3} ≤ C(n+1, 3)`. -/
lemma sumset_cap_three (S : NS) (hq : 2 ≤ S.q) :
    gT S 3 ≤ (S.Pleft.card + 1).choose 3 := by
  have h := sum_gbeta_le_choose_gen S hq (r := 3) (by norm_num)
  have harg : S.Pleft.card + 3 - 2 = S.Pleft.card + 1 := by omega
  rwa [harg] at h

/-- The paper's target gap `G_q(S) = W_0(S) - Φ_q(n)` written via the
`n, L_p, D, J` expansion. -/
theorem gap_expansion (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - NumericalSemigroup.FinalConditional.Phi S.q S.Pleft.card =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) +
        (Nat.choose (S.Pleft.card + S.q - 2) (S.q - 1) : ℤ) -
        (S.Pleft.card : ℤ) ^ 2 +
        (S.rho : ℤ) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) +
        ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) * (Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (Jtotal S : ℤ) := by
  have hphi := Phi_closed_form S.q S.Pleft.card hq
  rw [hphi]
  linear_combination expansion_beta_DJ S hq

/-- Bundled form of Lemma `lem:lambda` (the normalized table inequalities). -/
theorem lambda_inequalities (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (∀ r w, 2 ≤ r → r ≤ S.q → 0 ≤ gLam S r w) ∧
    (∀ r w, 2 ≤ r → r ≤ S.q → gLam S r w ≤ 1) ∧
    (∀ r w, 2 ≤ r → r ≤ S.q → gLam S r w ≤ gLam S r (w + 1)) ∧
    (∀ r w, 3 ≤ r → r ≤ S.q → gLam S r w ≤ gLam S (r - 1) w) ∧
    gLam S 2 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r w _ _; exact gLam_nonneg S hn r w
  · intro r w hr _; exact gLam_le_one S (by omega) hn hr w
  · intro r w hr _; exact gLam_mono_w S hn hr w
  · intro r w hr _; exact gLam_mono_r S (by omega) hn hr
  · exact gLam_zero S 2

end

end NumericalSemigroup.GeneralProfileBands

#print axioms NumericalSemigroup.GeneralProfileBands.card_bandSurv_eq_sum_gbeta_gen
#print axioms NumericalSemigroup.GeneralProfileBands.gBand_one_eq
#print axioms NumericalSemigroup.GeneralProfileBands.gBandMacaulay
#print axioms NumericalSemigroup.GeneralProfileBands.sum_gbeta_le_choose_gen
#print axioms NumericalSemigroup.GeneralProfileBands.expansion_alpha
#print axioms NumericalSemigroup.GeneralProfileBands.expansion_beta
#print axioms NumericalSemigroup.GeneralProfileBands.expansion_beta_DJ
#print axioms NumericalSemigroup.GeneralProfileBands.Phi_closed_form
#print axioms NumericalSemigroup.GeneralProfileBands.alpha_q_eq_sum_B_lambda
#print axioms NumericalSemigroup.GeneralProfileBands.C_eq_n_add_sum_B_lambda
#print axioms NumericalSemigroup.GeneralProfileBands.gap_expansion
#print axioms NumericalSemigroup.GeneralProfileBands.lambda_inequalities
