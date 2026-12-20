import NumericalSemigroup.Depth5GenBand

/-!
# Exact-length strata over `Pleft` at depth five

General-profile analogue of the `β_{j,r}` stratification of
`Depth5Bands`: the generator set is `A = Pleft` (all left primitives)
instead of `{m} ∪ X_1`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5
open ValueBand
open HilbertBand

noncomputable section

lemma Pleft_subset_S (S : NS) : ∀ a ∈ S.Pleft, a ∈ S := by
  intro a ha
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

lemma Pleft_ge_mult (S : NS) : ∀ a ∈ S.Pleft, S.mult ≤ a := by
  intro a ha
  have h := (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1
  exact S.mult_le h.1 h.2.1

lemma mult_mem_Pleft {S : NS} (hq : S.q = 5) : S.mult ∈ S.Pleft := by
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

lemma Plevel_one_eq {S : NS} (hq : 2 ≤ S.q) :
    S.Plevel 1 = insert S.mult (S.Xlevel 1) := by
  ext x
  constructor
  · intro hx
    rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
    have hprim := (S.mem_primitives).1 hxprimMem
    by_cases hxm : x = S.mult
    · subst hxm; simp
    · apply Finset.mem_insert_of_mem
      apply (S.mem_Xlevel).2
      have hxlt : x < 2 * S.mult - S.rho := hlev.2
      have hxge : S.mult ≤ x := S.mult_le hxS hprim.2.1
      refine ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩
      right
      intro hsub
      have hpos : 0 < x - S.mult := by omega
      exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
        (by omega : x = S.mult + (x - S.mult))
  · intro hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxX
    · refine (S.mem_Plevel).2 ⟨S.mult_mem, ?_, (S.mem_primitives).2 ?_⟩
      · unfold NS.inLevel
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      · refine ⟨S.mult_mem, S.mult_pos, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hyge := S.mult_le hy hypos
        have hzge := S.mult_le hz hzpos
        omega
    · have hxap := (S.mem_Xlevel).1 hxX
      have hlev := hxap.2
      have hxS := Xlevel_mem_S hxX
      have hprim : S.IsPrimitive x := by
        refine ⟨hxS, Xlevel_pos (by norm_num) hxX, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hyge := S.mult_le hy hypos
        have hzge := S.mult_le hz hzpos
        have hup := hlev.2
        have := S.rho_lt_mult
        omega
      exact (S.mem_Plevel).2 ⟨hxS, hlev, (S.mem_primitives).2 hprim⟩

lemma Xlevel_one_subset_Pleft {S : NS} (hq : 2 ≤ S.q) :
    S.Xlevel 1 ⊆ S.Pleft := by
  intro x hx
  have hxS := Xlevel_mem_S hx
  have hlev := ((S.mem_Xlevel).1 hx).2
  have hprim : S.IsPrimitive x := by
    refine ⟨hxS, Xlevel_pos (by norm_num) hx, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    have hup := hlev.2
    have := S.rho_lt_mult
    omega
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, ?_⟩
  rw [S.conductor_eq_q_mul_sub_rho]
  have hup := hlev.2
  have hmul : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right _ hq
  omega

lemma Plevel_lt_conductor {S : NS} (hq : S.q = 5) {j : ℕ}
    (hj2 : 1 ≤ j) (hj4 : j ≤ 4) {x : ℕ} (hx : x ∈ S.Plevel j) :
    x < S.conductor := by
  have hlev := ((S.mem_Plevel).1 hx).2.1
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hmul : (j + 1) * S.mult ≤ 5 * S.mult := Nat.mul_le_mul_right _ (by omega)
  rw [hc, hq]
  omega

lemma Xlevel_inter_Pleft_eq {S : NS} (hq : S.q = 5) {j : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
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
    · exact (S.mem_Pleft).2 ⟨hxprimMem, Plevel_lt_conductor hq (by omega) hj4 hx⟩

/-- Every left primitive lies in exactly one of the levels `1..4`. -/
lemma Pleft_eq_biUnion_Plevel {S : NS} (hq : S.q = 5) :
    S.Pleft = (Finset.Icc 1 4).biUnion S.Plevel := by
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
    have hxceq : S.conductor = 5 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hjlt : j < 5 := by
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

/-- Exact-length `r` strata inside `aperyLevel j`, over the generator set `A`. -/
noncomputable def gStratum (S : NS) (A : Finset ℕ) (j r : ℕ) : Finset ℕ := by
  classical
  exact (Depth5Bands.aperyLevel S j).filter (fun x =>
    x ∈ sumExact A r ∧ (r = 0 ∨ x ∉ sumLe A (r - 1)))

noncomputable def gbeta (S : NS) (A : Finset ℕ) (j r : ℕ) : ℕ :=
  (gStratum S A j r).card

lemma mem_gStratum {S : NS} {A : Finset ℕ} {j r x : ℕ} :
    x ∈ gStratum S A j r ↔
      x ∈ Depth5Bands.aperyLevel S j ∧ x ∈ sumExact A r ∧
        (r = 0 ∨ x ∉ sumLe A (r - 1)) := by
  classical
  unfold gStratum
  simp

lemma gStratum_subset_aperyLevel {S : NS} {A : Finset ℕ} {j r : ℕ} :
    gStratum S A j r ⊆ Depth5Bands.aperyLevel S j := by
  intro x hx
  exact (mem_gStratum.mp hx).1

lemma gStratum_disjoint_level {S : NS} {A : Finset ℕ} {i j r : ℕ} (hij : i ≠ j) :
    Disjoint (gStratum S A i r) (gStratum S A j r) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := Depth5Bands.aperyLevel_subset_Xlevel S i (gStratum_subset_aperyLevel hxi)
  have hj := Depth5Bands.aperyLevel_subset_Xlevel S j (gStratum_subset_aperyLevel hxj)
  exact hij (inLevel_unique ((S.mem_Xlevel).1 hi).2 ((S.mem_Xlevel).1 hj).2)

lemma gStratum_disjoint_r {S : NS} {A : Finset ℕ} {j r t : ℕ} (hrt : r < t) :
    Disjoint (gStratum S A j r) (gStratum S A j t) := by
  rw [Finset.disjoint_left]
  intro x hxr hxt
  rcases (mem_gStratum.mp hxt).2.2 with ht0 | hshort
  · omega
  · exact hshort (mem_sumLe.mpr ⟨r, by omega, (mem_gStratum.mp hxr).2.1⟩)

lemma gStratum_zero_eq_empty {S : NS} {A : Finset ℕ} {j : ℕ} (hj : 1 ≤ j) :
    gStratum S A j 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_gStratum.mp hx) with ⟨hxa, hx0, -⟩
  rw [mem_sumExact_zero] at hx0
  subst hx0
  have := Xlevel_pos hj (Depth5Bands.aperyLevel_subset_Xlevel S j hxa)
  omega

/-- Every Apéry-level element of a depth-five semigroup has a shortest
representation length over `Pleft`, between `1` and `j`. -/
lemma exists_gStratum_of_aperyLevel {S : NS} (hq : S.q = 5) {j x : ℕ}
    (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (hx : x ∈ Depth5Bands.aperyLevel S j) :
    ∃ r ∈ Finset.Icc 1 j, x ∈ gStratum S S.Pleft j r := by
  classical
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hxpos : 0 < x := Xlevel_pos hj1 hxX
  have hxS : x ∈ S := Xlevel_mem_S hxX
  by_cases hprim : x ∈ S.primitives
  · have hjne : j ≠ 5 := by
      intro hj5'
      subst hj5'
      have hxq : x ∈ S.XqMinusP := by
        rw [← hq] at hx
        exact Depth5Bands.mem_aperyLevel_q.mp hx
      exact (Finset.mem_filter.mp hxq).2 hprim
    have hj4 : j ≤ 4 := by omega
    have hxltc : x < S.conductor := by
      have hup := Xlevel_lt_upper hxX
      have hc := S.conductor_eq_q_mul_sub_rho
      have hmul : (j + 1) * S.mult ≤ 5 * S.mult := Nat.mul_le_mul_right _ (by omega)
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

/-- Partition of `aperyLevel j` into the exact-length strata. -/
theorem card_aperyLevel_eq_sum_gbeta {S : NS} (hq : S.q = 5) {j : ℕ}
    (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    (Depth5Bands.aperyLevel S j).card =
      ∑ r ∈ Finset.Icc 1 j, gbeta S S.Pleft j r := by
  classical
  have hunion : Depth5Bands.aperyLevel S j =
      (Finset.Icc 1 j).biUnion (fun r => gStratum S S.Pleft j r) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := exists_gStratum_of_aperyLevel hq hj1 hj5 hx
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

/-- `α_j` as the sum of the exact-length strata counts. -/
theorem alpha_eq_sum_gbeta {S : NS} (hq : S.q = 5) {j : ℕ}
    (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    S.alpha j = ∑ r ∈ Finset.Icc 1 j, gbeta S S.Pleft j r := by
  by_cases hj5' : j = 5
  · subst hj5'
    have hcard : S.alpha 5 = (Depth5Bands.aperyLevel S 5).card := by
      have h5q : (5 : ℕ) = S.q := by omega
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [if_neg (show ¬ (5 < S.q) by omega), if_pos h5q, if_pos h5q]
    rw [hcard]
    exact card_aperyLevel_eq_sum_gbeta hq hj1 (by omega)
  · have hjlt : j < S.q := by omega
    have hcard : S.alpha j = (Depth5Bands.aperyLevel S j).card := by
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [if_pos hjlt, if_neg (show ¬ (j = S.q) by omega)]
    rw [hcard]
    exact card_aperyLevel_eq_sum_gbeta hq hj1 hj5

/-- `β_{j,1}` is `p_j` for `2 ≤ j ≤ 4`, and `p_1 - 1` for `j = 1`. -/
lemma gbeta_one_eq (S : NS) (hq : S.q = 5) :
    gbeta S S.Pleft 1 1 = S.p 1 - 1 ∧
    gbeta S S.Pleft 2 1 = S.p 2 ∧
    gbeta S S.Pleft 3 1 = S.p 3 ∧
    gbeta S S.Pleft 4 1 = S.p 4 := by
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
      rw [if_neg (by omega)]
    rw [hap1]
    ext x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxP⟩
      exact hxX
    · intro hxX
      exact Finset.mem_filter.mpr ⟨hxX, Xlevel_one_subset_Pleft hq2 hxX⟩
  have hg2 : gStratum S S.Pleft 2 1 =
      (Depth5Bands.aperyLevel S 2).filter (fun x => x ∈ S.Pleft) := by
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
      have := Xlevel_pos (by norm_num : 1 ≤ 2)
        (Depth5Bands.aperyLevel_subset_Xlevel S 2 hxA)
      omega
  have hg3 : gStratum S S.Pleft 3 1 =
      (Depth5Bands.aperyLevel S 3).filter (fun x => x ∈ S.Pleft) := by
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
      have := Xlevel_pos (by norm_num : 1 ≤ 3)
        (Depth5Bands.aperyLevel_subset_Xlevel S 3 hxA)
      omega
  have hg4 : gStratum S S.Pleft 4 1 =
      (Depth5Bands.aperyLevel S 4).filter (fun x => x ∈ S.Pleft) := by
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
      have := Xlevel_pos (by norm_num : 1 ≤ 4)
        (Depth5Bands.aperyLevel_subset_Xlevel S 4 hxA)
      omega
  have hcard1 : gbeta S S.Pleft 1 1 = (S.Xlevel 1).card := by
    unfold gbeta
    rw [hg1]
  have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [Plevel_one_eq hq2, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcard1, hp1]; omega
  · unfold gbeta
    rw [hg2]
    have hap2 : Depth5Bands.aperyLevel S 2 = S.Xlevel 2 := by
      unfold Depth5Bands.aperyLevel; rw [if_neg (by omega)]
    rw [hap2, Finset.filter_mem_eq_inter,
      Xlevel_inter_Pleft_eq hq (by norm_num) (by norm_num)]
    rfl
  · unfold gbeta
    rw [hg3]
    have hap3 : Depth5Bands.aperyLevel S 3 = S.Xlevel 3 := by
      unfold Depth5Bands.aperyLevel; rw [if_neg (by omega)]
    rw [hap3, Finset.filter_mem_eq_inter,
      Xlevel_inter_Pleft_eq hq (by norm_num) (by norm_num)]
    rfl
  · unfold gbeta
    rw [hg4]
    have hap4 : Depth5Bands.aperyLevel S 4 = S.Xlevel 4 := by
      unfold Depth5Bands.aperyLevel; rw [if_neg (by omega)]
    rw [hap4, Finset.filter_mem_eq_inter,
      Xlevel_inter_Pleft_eq hq (by norm_num) (by norm_num)]
    rfl

lemma gbeta_five_one_eq_zero (S : NS) (hq : S.q = 5) : gbeta S S.Pleft 5 1 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_gStratum.mp hx) with ⟨hxa, hx1, -⟩
  rw [mem_sumExact_one] at hx1
  have hxq : x ∈ S.XqMinusP := by
    have hx' : x ∈ Depth5Bands.aperyLevel S S.q := by
      rw [show S.q = 5 from hq]; exact hxa
    exact Depth5Bands.mem_aperyLevel_q.mp hx'
  exact (Finset.mem_filter.mp hxq).2 ((S.mem_Pleft).1 hx1).1

/-- Pleft cardinality in terms of the profile when `p_4 = 0`. -/
lemma Pleft_card_eq_profile {S : NS} (hq : S.q = 5) (hp4 : S.p 4 = 0) :
    S.Pleft.card = S.p 1 + S.p 2 + S.p 3 := by
  classical
  have hsum : (∑ j ∈ Finset.Icc 1 4, (S.Plevel j).card) =
      (S.Plevel 1).card + (S.Plevel 2).card + (S.Plevel 3).card +
        (S.Plevel 4).card := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [Pleft_eq_biUnion_Plevel hq, Finset.card_biUnion]
  · rw [hsum]
    unfold NS.p at hp4 ⊢
    omega
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))

/-- Band survivor strata formula for the general generator set `Pleft`. -/
theorem bandSurv_eq_biUnion_gStratum {S : NS} (hq : S.q = 5) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    bandSurv S S.Pleft w r =
      (Finset.Icc r (min 5 (r + w - 1))).biUnion
        (fun j => gStratum S S.Pleft j r) := by
  classical
  ext x
  constructor
  · intro hx
    have hexact := bandSurv_exact (S := S) hr hx
    have hap := (bandSurv_apery (S := S) (A := S.Pleft) (Pleft_subset_S S)
      (Pleft_ge_mult S) hw hr hx)
    rcases hap with ⟨hxApery, hxcut⟩
    obtain ⟨j, hj5, hlevel⟩ := Depth5Bands.exists_level_of_apery (S := S) hxApery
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
      by_cases hjq : j = 5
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
            have hc : S.conductor = 5 * S.mult - S.rho := by
              rw [S.conductor_eq_q_mul_sub_rho, hq]
            have hlow := hlevel.1
            omega
          exact Depth5Bands.not_isPrimitive_of_sumExact
            (fun a ha => by
              have := Pleft_ge_mult S a ha
              have := S.mult_pos
              omega)
            (Pleft_subset_S S) hr2 hxSum ((S.mem_primitives).1 hprim)
        have hq' : (5 : ℕ) = S.q := by omega
        rw [hq']
        exact Depth5Bands.mem_aperyLevel_q.mpr hxq
      · have hne : j ≠ S.q := by omega
        unfold Depth5Bands.aperyLevel
        rw [if_neg hne]
        exact hxX
    have hnotshort : x ∉ sumLe S.Pleft (r - 1) := by
      intro hs
      exact (mem_bandSurv.mp hx).2 (Or.inl ⟨hr, hs⟩)
    have hj5' : j ≤ 5 := by omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjge, le_min hj5' hjle⟩,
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

/-- The band Hilbert counts `h_r^{(w)} = Σ_j β_{j,r}`. -/
theorem card_bandSurv_eq_sum_gbeta {S : NS} (hq : S.q = 5) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (bandSurv S S.Pleft w r).card =
      ∑ j ∈ Finset.Icc r (min 5 (r + w - 1)), gbeta S S.Pleft j r := by
  classical
  rw [bandSurv_eq_biUnion_gStratum hq hr hw]
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact gStratum_disjoint_level hij

/-- The degree-one band counts for `w = 1, 2, 3` in terms of the profile. -/
theorem card_bandSurv_one {S : NS} (hq : S.q = 5) :
    (bandSurv S S.Pleft 1 1).card = S.p 1 - 1 ∧
    (bandSurv S S.Pleft 2 1).card = S.p 1 + S.p 2 - 1 ∧
    (bandSurv S S.Pleft 3 1).card = S.p 1 + S.p 2 + S.p 3 - 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := gbeta_one_eq S hq
  have hb1 : (bandSurv S S.Pleft 1 1).card = gbeta S S.Pleft 1 1 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    norm_num
  have hb2 : (bandSurv S S.Pleft 2 1).card =
      gbeta S S.Pleft 1 1 + gbeta S S.Pleft 2 1 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 1 (min 5 (1 + 2 - 1)) = {1, 2} by decide]
    simp
  have hb3 : (bandSurv S S.Pleft 3 1).card =
      gbeta S S.Pleft 1 1 + gbeta S S.Pleft 2 1 + gbeta S S.Pleft 3 1 := by
    rw [card_bandSurv_eq_sum_gbeta hq (by norm_num) (by norm_num)]
    rw [show Finset.Icc 1 (min 5 (1 + 3 - 1)) = {1, 2, 3} by decide]
    simp
    omega
  have hple1 : 1 ≤ S.p 1 := by
    unfold NS.p
    apply Finset.card_pos.mpr
    refine ⟨S.mult, (S.mem_Plevel).2 ⟨S.mult_mem, ?_, (S.mem_primitives).2 ?_⟩⟩
    · unfold NS.inLevel
      have := S.rho_lt_mult
      have := S.mult_pos
      omega
    · refine ⟨S.mult_mem, S.mult_pos, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hyge := S.mult_le hy hypos
      have hzge := S.mult_le hz hzpos
      omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hb1, h1]
  · rw [hb2, h1, h2]; omega
  · rw [hb3, h1, h2, h3]; omega

/-- Sumset cap over `Pleft \\ {m}`: for each `r ≥ 1`,
`Σ_{j=r}^5 β_{j,r} ≤ C(|Pleft| + r - 2, r)`. -/
theorem sum_gbeta_le_choose {S : NS} (hq : S.q = 5) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc r 5, gbeta S S.Pleft j r ≤
      (S.Pleft.card + r - 2).choose r := by
  classical
  have hmP : S.mult ∈ S.Pleft := mult_mem_Pleft hq
  have herase : (S.Pleft.erase S.mult).card = S.Pleft.card - 1 := by
    rw [Finset.card_erase_of_mem hmP]
  have hsub : (Finset.Icc r 5).biUnion (fun j => gStratum S S.Pleft j r) ⊆
      sumExact (S.Pleft.erase S.mult) r := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases (mem_gStratum.mp hxj) with ⟨hxa, hexact, -⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap := Xlevel_isApery hxX
    have hxge : r * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hexact
    have hmx : S.mult ≤ x := by
      have : S.mult ≤ r * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult hr
      omega
    have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hsub
      rcases hap.2 with hlt | hnot
      · omega
      · exact hnot hsub.2
    exact sumExact_erase_mult (Pleft_subset_S S) hexact hnot
  have hcard := (Finset.card_le_card hsub).trans (Depth5Bands.card_sumExact_le (S.Pleft.erase S.mult) r)
  have hdisj : ∀ i ∈ Finset.Icc r 5, ∀ j ∈ Finset.Icc r 5, i ≠ j →
      Disjoint (gStratum S S.Pleft i r) (gStratum S S.Pleft j r) := by
    intro i hi j hj hij
    exact gStratum_disjoint_level hij
  have hsum : (∑ j ∈ Finset.Icc r 5, gbeta S S.Pleft j r) =
      ((Finset.Icc r 5).biUnion (fun j => gStratum S S.Pleft j r)).card := by
    rw [Finset.card_biUnion]
    · rfl
    · exact fun i hi j hj hij => gStratum_disjoint_level hij
  rw [hsum]
  have hchoose : ((S.Pleft.erase S.mult).card + r - 1).choose r =
      (S.Pleft.card + r - 2).choose r := by
    rw [herase]
    have hn : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
    congr 1
    omega
  rwa [hchoose] at hcard

end

end Depth5Gen
end NumericalSemigroup
