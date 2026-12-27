import NumericalSemigroup.Paper10Profile120
import NumericalSemigroup.Paper8Generated

/-!
# Paper 10, Theorem `thm:120`

The profile `(1,2,0)` and its two numerical boundary examples.
All numerical Apéry tables are certified by `AperyCertificate.checkApery`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5
open AperyCertificate
open Profile120

/-- A generated semigroup's left primitives are its listed generators when
primitivity and the conductor bound have been proved for each generator. -/
lemma Pleft_eq_of_primitive_generators (D : Paper8Witnesses.GeneratedData)
    (hprim : ∀ g ∈ D.gs, D.NS.IsPrimitive g)
    (hgsC : ∀ g ∈ D.gs, g < D.C) : D.NS.Pleft = D.gs.toFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxprimem, hxc⟩ := (NS.mem_Pleft).1 hx
    have hxprim := (NS.mem_primitives).1 hxprimem
    have hxbelow : x < D.C := by rwa [D.conductor] at hxc
    rcases (D.mem_NS).1 hxprim.1 with ⟨l, hl, hsum⟩ | htail
    · cases l with
      | nil =>
          have hxpos := hxprim.2.1
          simp at hsum
          omega
      | cons g t =>
          cases t with
          | nil =>
              simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
              rw [← hsum]
              exact List.mem_toFinset.mpr (hl g (by simp))
          | cons b u =>
              exfalso
              apply hxprim.2.2 g (b :: u).sum
              · exact D.generator_mem_NS (hl g (by simp))
              · apply (D.mem_NS).2
                left
                refine ⟨b :: u, ?_, rfl⟩
                intro z hz
                exact hl z (by simp [hz])
              · have hg := D.hgs g (hl g (by simp))
                have := D.h2
                omega
              · have hb := D.hgs b (hl b (by simp))
                have := D.h2
                simp only [List.sum_cons] at hsum ⊢
                omega
              · simp only [List.sum_cons] at hsum ⊢
                omega
    · omega
  · intro hx
    have hxgs : x ∈ D.gs := List.mem_toFinset.mp hx
    rw [NS.mem_Pleft]
    exact ⟨(NS.mem_primitives).2 (hprim x hxgs), by
      rw [D.conductor]
      exact hgsC x hxgs⟩

/-- Apéry-table data for `S₀ = ⟨7,15,17⟩ ∪ [28,∞)`. -/
def sharpData : Paper8Witnesses.GeneratedData where
  m := 7
  gs := [7, 15, 17]
  C := 28
  wL := [0, 15, 30, 17, 32, 33, 34]
  wF := fun r => [0, 15, 30, 17, 32, 33, 34].getD r 0
  reps := [[], [15], [15, 15], [17], [15, 17], [], []]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The sharp numerical semigroup from Theorem `thm:120`. -/
abbrev sharpNS : NS := sharpData.NS

/-- Multiplicity of the sharp example. -/
lemma sharp_mult : sharpNS.mult = 7 := sharpData.mult

/-- Conductor of the sharp example. -/
lemma sharp_conductor : sharpNS.conductor = 28 := sharpData.conductor

/-- The sharp example has depth four. -/
lemma sharp_q : sharpNS.q = 4 := by
  rw [sharpData.q]
  decide

/-- The sharp example has `ρ = 0`. -/
lemma sharp_rho : sharpNS.rho = 0 := by
  rw [sharpData.rho]
  decide

/-- The generator `7` is primitive in the sharp example. -/
lemma sharp_seven_primitive : sharpNS.IsPrimitive 7 := by
  rw [AperyCertificate.isPrimitive_iff_table sharpData.apery]
  rw [sharp_mult]
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num [Paper8Witnesses.GeneratedData.w, sharpData, sharp_mult]
  · intro y hypos hylt
    interval_cases y <;> norm_num [Paper8Witnesses.GeneratedData.w, sharpData, sharp_mult]

/-- The generator `15` is primitive in the sharp example. -/
lemma sharp_fifteen_primitive : sharpNS.IsPrimitive 15 := by
  rw [AperyCertificate.isPrimitive_iff_table sharpData.apery]
  rw [sharp_mult]
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num [Paper8Witnesses.GeneratedData.w, sharpData, sharp_mult]
  · intro y hypos hylt
    interval_cases y <;> norm_num [Paper8Witnesses.GeneratedData.w, sharpData, sharp_mult]

/-- The generator `17` is primitive in the sharp example. -/
lemma sharp_seventeen_primitive : sharpNS.IsPrimitive 17 := by
  rw [AperyCertificate.isPrimitive_iff_table sharpData.apery]
  rw [sharp_mult]
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num [Paper8Witnesses.GeneratedData.w, sharpData, sharp_mult]
  · intro y hypos hylt
    interval_cases y <;> norm_num [Paper8Witnesses.GeneratedData.w, sharpData, sharp_mult]

/-- Every listed generator of the sharp example is primitive. -/
lemma sharp_generators_primitive : ∀ g ∈ sharpData.gs, sharpData.NS.IsPrimitive g := by
  intro g hg
  change g ∈ [7, 15, 17] at hg
  simp at hg
  rcases hg with rfl | rfl | rfl
  · exact sharp_seven_primitive
  · exact sharp_fifteen_primitive
  · exact sharp_seventeen_primitive

/-- Every listed generator of the sharp example lies below its conductor. -/
lemma sharp_generators_lt_conductor : ∀ g ∈ sharpData.gs, g < sharpData.C := by
  intro g hg
  change g ∈ [7, 15, 17] at hg
  simp at hg
  rcases hg with rfl | rfl | rfl <;> norm_num [sharpData]

/-- The sharp example has exactly the displayed left primitives. -/
lemma sharp_Pleft : sharpNS.Pleft = {7, 15, 17} := by
  rw [Pleft_eq_of_primitive_generators sharpData
    sharp_generators_primitive sharp_generators_lt_conductor]
  decide

/-- The sharp example has three left primitives. -/
lemma sharp_Pleft_card : sharpNS.Pleft.card = 3 := by
  rw [sharp_Pleft]
  decide

/-- The sharp example has eight left elements. -/
lemma sharp_L_card : sharpNS.L.card = 8 := by
  rw [sharpData.L_card]
  decide

/-- The sharp example has six decomposable elements in its top interval. -/
lemma sharp_dq : sharpNS.dq = 6 := by
  rw [sharpData.dq_count]
  decide

/-- The sharp example has one primitive in its top interval. -/
lemma sharp_p_four : sharpNS.p 4 = 1 := by
  have h := sharpNS.p_q_add_dq
  rw [sharp_q, sharp_dq, sharp_mult] at h
  omega

/-- The sharp example attains `W₀ = 0`. -/
lemma sharp_W0 : sharpNS.W0 = 0 := by
  unfold NS.W0
  rw [sharp_Pleft_card, sharp_L_card, sharp_q, sharp_dq, sharp_rho]
  decide

/-- The sharp example has Wilf number four. -/
lemma sharp_W : sharpNS.W = 4 := by
  rw [Paper9.prop_22, sharp_q, sharp_p_four, sharp_L_card, sharp_W0]
  decide

/-- The level-zero Apéry count of the sharp example. -/
lemma sharp_alpha_zero : sharpNS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table sharpData.apery]
  simp only [NS.inLevel, sharp_q, sharp_mult, sharp_rho]
  decide

/-- The level-one Apéry count of the sharp example. -/
lemma sharp_alpha_one : sharpNS.alpha 1 = 0 := by
  rw [AperyCertificate.alpha_eq_table sharpData.apery]
  simp only [NS.inLevel, sharp_q, sharp_mult, sharp_rho]
  decide

/-- The level-two Apéry count of the sharp example. -/
lemma sharp_alpha_two : sharpNS.alpha 2 = 2 := by
  rw [AperyCertificate.alpha_eq_table sharpData.apery]
  simp only [NS.inLevel, sharp_q, sharp_mult, sharp_rho]
  decide

/-- The level-three Apéry count of the sharp example. -/
lemma sharp_alpha_three : sharpNS.alpha 3 = 0 := by
  rw [AperyCertificate.alpha_eq_table sharpData.apery]
  simp only [NS.inLevel, sharp_q, sharp_mult, sharp_rho]
  decide

/-- The non-primitive top Apéry count of the sharp example. -/
lemma sharp_alpha_four : sharpNS.alpha 4 = 3 := by
  have hq2 : 2 ≤ sharpNS.q := by rw [sharp_q]; norm_num
  have h := N2Assembly.dq_eq_sum_alpha sharpNS hq2
  rw [sharp_q, sharp_dq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [sharp_alpha_zero, sharp_alpha_one, sharp_alpha_two, sharp_alpha_three] at h
  omega

/-- Apéry-table data for `S₁ = ⟨8,10,11⟩ ∪ [26,∞)`. -/
def exceptionalData : Paper8Witnesses.GeneratedData where
  m := 8
  gs := [8, 10, 11]
  C := 26
  wL := [0, 33, 10, 11, 20, 21, 22, 31]
  wF := fun r => [0, 33, 10, 11, 20, 21, 22, 31].getD r 0
  reps := [[], [], [10], [11], [10, 10], [10, 11], [11, 11], [10, 10, 11]]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The exceptional numerical semigroup from the proof of `thm:120`. -/
abbrev exceptionalNS : NS := exceptionalData.NS

/-- Multiplicity of the exceptional example. -/
lemma exceptional_mult : exceptionalNS.mult = 8 := exceptionalData.mult

/-- Conductor of the exceptional example. -/
lemma exceptional_conductor : exceptionalNS.conductor = 26 := exceptionalData.conductor

/-- The exceptional example has depth four. -/
lemma exceptional_q : exceptionalNS.q = 4 := by
  rw [exceptionalData.q]
  decide

/-- The exceptional example has `ρ = 6`. -/
lemma exceptional_rho : exceptionalNS.rho = 6 := by
  rw [exceptionalData.rho]
  decide

/-- The exceptional example has exactly the displayed left primitives. -/
lemma exceptional_Pleft : exceptionalNS.Pleft = {8, 10, 11} := by
  rw [exceptionalData.Pleft_eq (by decide) (by decide)]
  decide

/-- The exceptional example has three left primitives. -/
lemma exceptional_Pleft_card : exceptionalNS.Pleft.card = 3 := by
  rw [exceptional_Pleft]
  decide

/-- The exceptional example has eleven left elements. -/
lemma exceptional_L_card : exceptionalNS.L.card = 11 := by
  rw [exceptionalData.L_card]
  decide

/-- The exceptional top decomposable count. -/
lemma exceptional_dq : exceptionalNS.dq = 8 := by
  rw [exceptionalData.dq_count]
  decide

/-- The exceptional example has `W₀ = 7`. -/
lemma exceptional_W0 : exceptionalNS.W0 = 7 := by
  unfold NS.W0
  rw [exceptional_Pleft_card, exceptional_L_card, exceptional_q,
    exceptional_dq, exceptional_rho]
  decide

/-- The exceptional example has level-zero Apéry count one. -/
lemma exceptional_alpha_zero : exceptionalNS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table exceptionalData.apery]
  simp only [NS.inLevel, exceptional_q, exceptional_mult, exceptional_rho]
  decide

/-- The exceptional example has level-one Apéry count zero. -/
lemma exceptional_alpha_one : exceptionalNS.alpha 1 = 0 := by
  rw [AperyCertificate.alpha_eq_table exceptionalData.apery]
  simp only [NS.inLevel, exceptional_q, exceptional_mult, exceptional_rho]
  decide

/-- The exceptional example has level-two Apéry count two. -/
lemma exceptional_alpha_two : exceptionalNS.alpha 2 = 2 := by
  rw [AperyCertificate.alpha_eq_table exceptionalData.apery]
  simp only [NS.inLevel, exceptional_q, exceptional_mult, exceptional_rho]
  decide

/-- The exceptional example has level-three Apéry count three. -/
lemma exceptional_alpha_three : exceptionalNS.alpha 3 = 3 := by
  rw [AperyCertificate.alpha_eq_table exceptionalData.apery]
  simp only [NS.inLevel, exceptional_q, exceptional_mult, exceptional_rho]
  decide

/-- The exceptional example has two non-primitive top Apéry elements. -/
lemma exceptional_alpha_four : exceptionalNS.alpha 4 = 2 := by
  have hq2 : 2 ≤ exceptionalNS.q := by rw [exceptional_q]; norm_num
  have h := N2Assembly.dq_eq_sum_alpha exceptionalNS hq2
  rw [exceptional_q, exceptional_dq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [exceptional_alpha_zero, exceptional_alpha_one,
    exceptional_alpha_two, exceptional_alpha_three] at h
  omega

/-- The sharp example has exactly profile `(1,2,0)`. -/
lemma sharp_profile : Profile120 sharpNS := by
  -- Put the two non-multiplicity primitives in level two.
  have h15P : 15 ∈ sharpNS.Pleft := by rw [sharp_Pleft]; simp
  have h17P : 17 ∈ sharpNS.Pleft := by rw [sharp_Pleft]; simp
  have h15primem := (sharpNS.mem_Pleft.mp h15P).1
  have h17primem := (sharpNS.mem_Pleft.mp h17P).1
  have h15S := (sharpNS.mem_primitives.mp h15primem).1
  have h17S := (sharpNS.mem_primitives.mp h17primem).1
  have h15lev : sharpNS.inLevel 2 15 := by
    unfold NS.inLevel
    rw [sharp_mult, sharp_rho]
    norm_num
  have h17lev : sharpNS.inLevel 2 17 := by
    unfold NS.inLevel
    rw [sharp_mult, sharp_rho]
    norm_num
  have h15X : 15 ∈ sharpNS.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num)
      ((sharpNS.mem_Plevel).mpr ⟨h15S, h15lev, h15primem⟩)
  have h17X : 17 ∈ sharpNS.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num)
      ((sharpNS.mem_Plevel).mpr ⟨h17S, h17lev, h17primem⟩)
  have hP : sharpNS.Pleft = {sharpNS.mult, 15, 17} := by
    rw [sharp_mult]
    exact sharp_Pleft
  have hd := profile_data_of_generators sharp_q hP
    (by rw [sharp_mult]; norm_num) (by rw [sharp_mult]; norm_num) (by norm_num) h15X h17X
  refine ⟨sharp_q, ?_, ?_, ?_⟩
  · simp [NS.p, hd.1]
  · norm_num [NS.p, hd.2.1]
  · simp [NS.p, hd.2.2.1]

/-- The complete sharpness assertion in Theorem `thm:120`. -/
theorem thm120_sharp : Profile120 sharpNS ∧ sharpNS.W0 = 0 ∧ sharpNS.W = 4 :=
  ⟨sharp_profile, sharp_W0, sharp_W⟩

/-- The exceptional example has exactly profile `(1,2,0)`. -/
lemma exceptional_profile : Profile120 exceptionalNS := by
  -- Put `10` and `11` in level two using `m = 8` and `ρ = 6`.
  have h10P : 10 ∈ exceptionalNS.Pleft := by rw [exceptional_Pleft]; simp
  have h11P : 11 ∈ exceptionalNS.Pleft := by rw [exceptional_Pleft]; simp
  have h10primem := (exceptionalNS.mem_Pleft.mp h10P).1
  have h11primem := (exceptionalNS.mem_Pleft.mp h11P).1
  have h10S := (exceptionalNS.mem_primitives.mp h10primem).1
  have h11S := (exceptionalNS.mem_primitives.mp h11primem).1
  have h10lev : exceptionalNS.inLevel 2 10 := by
    unfold NS.inLevel
    rw [exceptional_mult, exceptional_rho]
    norm_num
  have h11lev : exceptionalNS.inLevel 2 11 := by
    unfold NS.inLevel
    rw [exceptional_mult, exceptional_rho]
    norm_num
  have h10X : 10 ∈ exceptionalNS.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num)
      ((exceptionalNS.mem_Plevel).mpr ⟨h10S, h10lev, h10primem⟩)
  have h11X : 11 ∈ exceptionalNS.Xlevel 2 :=
    Paper7.Plevel_subset_Xlevel_of_two_le (by norm_num)
      ((exceptionalNS.mem_Plevel).mpr ⟨h11S, h11lev, h11primem⟩)
  have hP : exceptionalNS.Pleft = {exceptionalNS.mult, 10, 11} := by
    rw [exceptional_mult]
    exact exceptional_Pleft
  have hd := profile_data_of_generators exceptional_q hP
    (by rw [exceptional_mult]; norm_num) (by rw [exceptional_mult]; norm_num)
    (by norm_num) h10X h11X
  refine ⟨exceptional_q, ?_, ?_, ?_⟩
  · simp [NS.p, hd.1]
  · norm_num [NS.p, hd.2.1]
  · simp [NS.p, hd.2.2.1]

/-- The exceptional example's complete profile and Apéry/Wilf data. -/
theorem exceptional_thm120_data : Profile120 exceptionalNS ∧
    exceptionalNS.alpha 0 = 1 ∧ exceptionalNS.alpha 1 = 0 ∧
    exceptionalNS.alpha 2 = 2 ∧ exceptionalNS.alpha 3 = 3 ∧
    exceptionalNS.alpha 4 = 2 ∧ exceptionalNS.W0 = 7 :=
  ⟨exceptional_profile, exceptional_alpha_zero, exceptional_alpha_one,
    exceptional_alpha_two, exceptional_alpha_three, exceptional_alpha_four,
    exceptional_W0⟩


end Paper10
end NumericalSemigroup
