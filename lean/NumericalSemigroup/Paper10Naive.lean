import NumericalSemigroup.Paper10Core
import NumericalSemigroup.Paper10NaiveWitnessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# Paper 10, `prop:naive`: kernel-certified finite counterexamples

The two explicit semigroups in the paper are constructed by `ofGenerators`.
Their Apéry tables and all displayed invariants are checked by kernel
reduction.  The `K ≥ 7` assertion is isolated as `RegionBNaiveInput`, so the
finite part is unconditional and the only missing input is exactly the
Region-B family conclusion, not an axiom.
-/

namespace NumericalSemigroup.Paper10

open NumericalSemigroup.AperyCertificate
open NumericalSemigroup.Paper10.NaiveData

/-- Insertions at a fresh element are equal precisely when their tails are equal. -/
lemma eq_of_insert_eq_insert_not_mem {α : Type*} [DecidableEq α]
    {a : α} {s t : Finset α} (hs : a ∉ s) (ht : a ∉ t)
    (h : insert a s = insert a t) : s = t := by
  ext x
  by_cases hx : x = a
  · subst x
    simp only [hs, ht, iff_self]
  · have hh := Finset.ext_iff.mp h x
    simpa only [Finset.mem_insert, hx, false_or] using hh

/-- Certificate data for `(m,ρ,Δ)=(55,1,(27,30,35,36))`. -/
def witnessData4 : Paper8Witnesses.GeneratedData where
  m := 55
  gs := gens4
  C := 219
  wL := wL4
  wF := w4
  reps := reps4
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup for the `K=4` counterexample. -/
abbrev witnessNS4 : NS := witnessData4.NS

/-- Its multiplicity is `55`. -/
lemma witness4_mult : witnessNS4.mult = 55 := witnessData4.mult

/-- Its conductor is `4*55-1=219`. -/
lemma witness4_conductor : witnessNS4.conductor = 219 := witnessData4.conductor

/-- Its depth is four. -/
lemma witness4_q : witnessNS4.q = 4 := by rw [witnessData4.q]; decide

/-- Its top-box deficit is `ρ=1`. -/
lemma witness4_rho : witnessNS4.rho = 1 := by rw [witnessData4.rho]; decide

/-- Its left primitives are exactly `55` and the four displayed shifts. -/
lemma witness4_Pleft : witnessNS4.Pleft = {55, 82, 85, 90, 91} := by
  calc
    witnessNS4.Pleft = gens4.toFinset :=
      witnessData4.Pleft_eq (by decide) (by decide)
    _ = {55, 82, 85, 90, 91} := by decide

/-- Its first Apéry level is the four displayed shifted generators. -/
lemma witness4_Xlevel_one : witnessNS4.Xlevel 1 = {82, 85, 90, 91} := by
  have hPlevel : witnessNS4.Plevel 1 = {55, 82, 85, 90, 91} := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hxP := Paper9.mem_Pleft_of_Plevel_below (S := witnessNS4) (j := 1) (x := x)
        (by norm_num) (by rw [witness4_q]; norm_num) hx
      rwa [witness4_Pleft] at hxP
    · intro x hx
      have hxP : x ∈ witnessNS4.Pleft := by rwa [witness4_Pleft]
      have hprim := (witnessNS4.mem_Pleft.mp hxP).1
      have hxS := (witnessNS4.mem_primitives.mp hprim).1
      refine (witnessNS4.mem_Plevel).mpr ⟨hxS, ?_, hprim⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [NS.inLevel, witness4_mult, witness4_rho]
  have hins : insert witnessNS4.mult (witnessNS4.Xlevel 1) = insert 55 {82, 85, 90, 91} := by
    rw [← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one, hPlevel]
  rw [witness4_mult] at hins
  exact eq_of_insert_eq_insert_not_mem
    (by simpa only [witness4_mult] using Section5.mult_not_mem_Xlevel_one witnessNS4)
    (by decide) hins

/-- The offset set is exactly `Δ=(27,30,35,36)`. -/
lemma witness4_Delta : Delta witnessNS4 = {27, 30, 35, 36} := by
  rw [Delta, witness4_Xlevel_one, witness4_mult]
  decide

/-- The `K=4` witness has a concentrated depth-four profile. -/
lemma witness4_concentrated : ConcentratedQ4 witnessNS4 := by
  refine ⟨witness4_q, ?_⟩
  rw [Section5.firstLevelPrims, witness4_Pleft, witness4_mult, witness4_Xlevel_one]

/-- The left-primitive count is `K+1=5`. -/
lemma witness4_Pleft_card : witnessNS4.Pleft.card = 5 := by
  rw [witness4_Pleft]
  decide

/-- The number of left elements is `26`. -/
lemma witness4_L_card : witnessNS4.L.card = 26 := by
  rw [witnessData4.L_card]
  decide

/-- `α₀=1`. -/
lemma witness4_alpha_zero : witnessNS4.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table witnessData4.apery]
  simp only [NS.inLevel, witness4_q, witness4_mult, witness4_rho]
  decide

/-- `α₁=4`. -/
lemma witness4_alpha_one : witnessNS4.alpha 1 = 4 := by
  rw [AperyCertificate.alpha_eq_table witnessData4.apery]
  simp only [NS.inLevel, witness4_q, witness4_mult, witness4_rho]
  decide

/-- `α₂=0`. -/
lemma witness4_alpha_two : witnessNS4.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table witnessData4.apery]
  simp only [NS.inLevel, witness4_q, witness4_mult, witness4_rho]
  decide

/-- `α₃=10`, equal to the naive-pattern value. -/
lemma witness4_alpha_three : witnessNS4.alpha 3 = 10 := by
  rw [AperyCertificate.alpha_eq_table witnessData4.apery]
  simp only [NS.inLevel, witness4_q, witness4_mult, witness4_rho]
  decide

/-- The top decomposable count is `d₄=33`, computed by the generated checker. -/
lemma witness4_dq : witnessNS4.dq = 33 := by
  rw [witnessData4.dq_count]
  decide

/-- The lower Apéry-level sum is `H=1+4+0+10=15`. -/
lemma witness4_H : Paper7.H witnessNS4 = 15 := by
  unfold Paper7.H
  rw [witness4_q]
  norm_num [Finset.sum_range_succ, witness4_alpha_zero, witness4_alpha_one,
    witness4_alpha_two, witness4_alpha_three]

/-- `α₄=18`, unlike the naive-pattern value `20`. -/
lemma witness4_alpha_four : witnessNS4.alpha 4 = 18 := by
  have h := Paper7.dq_eq_H_add_alpha_q witnessNS4 (by rw [witness4_q]; norm_num)
  rw [witness4_dq, witness4_H, witness4_q] at h
  omega

/-- The Wilf constant is `W₀=-1`. -/
lemma witness4_W0 : witnessNS4.W0 = -1 := by
  unfold NS.W0
  rw [witness4_Pleft_card, witness4_L_card, witness4_q, witness4_dq, witness4_rho]
  decide

/-- The top primitive count is `p₄=22`. -/
lemma witness4_p_four : witnessNS4.p 4 = 22 := by
  have h := witnessNS4.p_q_add_dq
  rw [witness4_q, witness4_dq, witness4_mult] at h
  omega

/-- The embedding dimension is `27`. -/
lemma witness4_embeddingDim : witnessNS4.embeddingDim = 27 := by
  rw [witnessNS4.embeddingDim_eq_Pleft_add_pq, witness4_q,
    witness4_Pleft_card, witness4_p_four]

/-- The ordinary Wilf number is positive: `W=483`. -/
lemma witness4_W : witnessNS4.W = 483 := by
  unfold NS.W
  rw [witness4_embeddingDim, witness4_L_card, witness4_conductor]
  decide

/-- Certificate data for `(m,ρ,Δ)=(89,0,(45,48,50,58,59))`. -/
def witnessData5 : Paper8Witnesses.GeneratedData where
  m := 89
  gs := gens5
  C := 356
  wL := wL5
  wF := w5
  reps := reps5
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The actual numerical semigroup for the `K=5` counterexample. -/
abbrev witnessNS5 : NS := witnessData5.NS

/-- Its multiplicity is `89`. -/
lemma witness5_mult : witnessNS5.mult = 89 := witnessData5.mult

/-- Its conductor is `4*89=356`. -/
lemma witness5_conductor : witnessNS5.conductor = 356 := witnessData5.conductor

/-- Its depth is four. -/
lemma witness5_q : witnessNS5.q = 4 := by rw [witnessData5.q]; decide

/-- Its top-box deficit is `ρ=0`. -/
lemma witness5_rho : witnessNS5.rho = 0 := by rw [witnessData5.rho]; decide

/-- Its left primitives are exactly `89` and the five displayed shifts. -/
lemma witness5_Pleft : witnessNS5.Pleft = {89, 134, 137, 139, 147, 148} := by
  calc
    witnessNS5.Pleft = gens5.toFinset :=
      witnessData5.Pleft_eq (by decide) (by decide)
    _ = {89, 134, 137, 139, 147, 148} := by decide

/-- Its first Apéry level is the five displayed shifted generators. -/
lemma witness5_Xlevel_one : witnessNS5.Xlevel 1 = {134, 137, 139, 147, 148} := by
  have hPlevel : witnessNS5.Plevel 1 = {89, 134, 137, 139, 147, 148} := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hxP := Paper9.mem_Pleft_of_Plevel_below (S := witnessNS5) (j := 1) (x := x)
        (by norm_num) (by rw [witness5_q]; norm_num) hx
      rwa [witness5_Pleft] at hxP
    · intro x hx
      have hxP : x ∈ witnessNS5.Pleft := by rwa [witness5_Pleft]
      have hprim := (witnessNS5.mem_Pleft.mp hxP).1
      have hxS := (witnessNS5.mem_primitives.mp hprim).1
      refine (witnessNS5.mem_Plevel).mpr ⟨hxS, ?_, hprim⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [NS.inLevel, witness5_mult, witness5_rho]
  have hins : insert witnessNS5.mult (witnessNS5.Xlevel 1) =
      insert 89 {134, 137, 139, 147, 148} := by
    rw [← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one, hPlevel]
  rw [witness5_mult] at hins
  exact eq_of_insert_eq_insert_not_mem
    (by simpa only [witness5_mult] using Section5.mult_not_mem_Xlevel_one witnessNS5)
    (by decide) hins

/-- The offset set is exactly `Δ=(45,48,50,58,59)`. -/
lemma witness5_Delta : Delta witnessNS5 = {45, 48, 50, 58, 59} := by
  rw [Delta, witness5_Xlevel_one, witness5_mult]
  decide

/-- The `K=5` witness has a concentrated depth-four profile. -/
lemma witness5_concentrated : ConcentratedQ4 witnessNS5 := by
  refine ⟨witness5_q, ?_⟩
  rw [Section5.firstLevelPrims, witness5_Pleft, witness5_mult, witness5_Xlevel_one]

/-- The left-primitive count is `K+1=6`. -/
lemma witness5_Pleft_card : witnessNS5.Pleft.card = 6 := by
  rw [witness5_Pleft]
  decide

/-- The number of left elements is `34`. -/
lemma witness5_L_card : witnessNS5.L.card = 34 := by
  rw [witnessData5.L_card]
  decide

/-- `α₀=1`. -/
lemma witness5_alpha_zero : witnessNS5.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table witnessData5.apery]
  simp only [NS.inLevel, witness5_q, witness5_mult, witness5_rho]
  decide

/-- `α₁=5`. -/
lemma witness5_alpha_one : witnessNS5.alpha 1 = 5 := by
  rw [AperyCertificate.alpha_eq_table witnessData5.apery]
  simp only [NS.inLevel, witness5_q, witness5_mult, witness5_rho]
  decide

/-- `α₂=0`. -/
lemma witness5_alpha_two : witnessNS5.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table witnessData5.apery]
  simp only [NS.inLevel, witness5_q, witness5_mult, witness5_rho]
  decide

/-- `α₃=15`, equal to the naive-pattern value. -/
lemma witness5_alpha_three : witnessNS5.alpha 3 = 15 := by
  rw [AperyCertificate.alpha_eq_table witnessData5.apery]
  simp only [NS.inLevel, witness5_q, witness5_mult, witness5_rho]
  decide

/-- The top decomposable count is `d₄=52`, computed by the generated checker. -/
lemma witness5_dq : witnessNS5.dq = 52 := by
  rw [witnessData5.dq_count]
  decide

/-- The lower Apéry-level sum is `H=1+5+0+15=21`. -/
lemma witness5_H : Paper7.H witnessNS5 = 21 := by
  unfold Paper7.H
  rw [witness5_q]
  norm_num [Finset.sum_range_succ, witness5_alpha_zero, witness5_alpha_one,
    witness5_alpha_two, witness5_alpha_three]

/-- `α₄=31`, unlike the naive-pattern value `35`. -/
lemma witness5_alpha_four : witnessNS5.alpha 4 = 31 := by
  have h := Paper7.dq_eq_H_add_alpha_q witnessNS5 (by rw [witness5_q]; norm_num)
  rw [witness5_dq, witness5_H, witness5_q] at h
  omega

/-- The Wilf constant is `W₀=-4`. -/
lemma witness5_W0 : witnessNS5.W0 = -4 := by
  unfold NS.W0
  rw [witness5_Pleft_card, witness5_L_card, witness5_q, witness5_dq, witness5_rho]
  decide

/-- The top primitive count is `p₄=37`. -/
lemma witness5_p_four : witnessNS5.p 4 = 37 := by
  have h := witnessNS5.p_q_add_dq
  rw [witness5_q, witness5_dq, witness5_mult] at h
  omega

/-- The embedding dimension is `43`. -/
lemma witness5_embeddingDim : witnessNS5.embeddingDim = 43 := by
  rw [witnessNS5.embeddingDim_eq_Pleft_add_pq, witness5_q,
    witness5_Pleft_card, witness5_p_four]

/-- The ordinary Wilf number is positive: `W=1106`. -/
lemma witness5_W : witnessNS5.W = 1106 := by
  unfold NS.W
  rw [witness5_embeddingDim, witness5_L_card, witness5_conductor]
  decide

/-- The naive pattern at parameter `K`, including both Apéry counts and `W₀`. -/
def NaivePattern (S : NS) (K : ℕ) : Prop :=
  S.alpha 0 = 1 ∧ S.alpha 1 = K ∧ S.alpha 2 = 0 ∧
    S.alpha 3 = (K + 1).choose 2 ∧ S.alpha 4 = (K + 2).choose 3 ∧
    S.W0 = (S.rho : ℤ) - ((K + 1).choose 3 : ℤ)

/-- A near-miss at parameter `K` outside the naive pattern. -/
def NaiveRefutationAt (K : ℕ) : Prop :=
  ∃ S : NS, ConcentratedQ4 S ∧ S.alpha 1 = K ∧ S.W0 < 0 ∧ ¬ NaivePattern S K

/-- The `K=4` table is an actual counterexample outside the pattern. -/
theorem naive_refutation_K4 : NaiveRefutationAt 4 := by
  refine ⟨witnessNS4, witness4_concentrated, witness4_alpha_one, ?_, ?_⟩
  · rw [witness4_W0]
    norm_num
  · intro h
    have h4 := h.2.2.2.2.1
    rw [witness4_alpha_four] at h4
    norm_num [Nat.choose] at h4

/-- The `K=5` table is an actual counterexample outside the pattern. -/
theorem naive_refutation_K5 : NaiveRefutationAt 5 := by
  refine ⟨witnessNS5, witness5_concentrated, witness5_alpha_one, ?_, ?_⟩
  · rw [witness5_W0]
    norm_num
  · intro h
    have h4 := h.2.2.2.2.1
    rw [witness5_alpha_four] at h4
    norm_num [Nat.choose] at h4

/-- The two finite cases of `prop:naive`, with no external hypothesis. -/
theorem prop_naive_finite : NaiveRefutationAt 4 ∧ NaiveRefutationAt 5 :=
  ⟨naive_refutation_K4, naive_refutation_K5⟩

/-- Exact Region-B input needed for the `K≥7` part of `prop:naive`.
This is a proposition, not an axiom; it can be discharged by `thm:regionb`. -/
def RegionBNaiveInput : Prop :=
  ∀ K : ℕ, 7 ≤ K → ∃ S : NS, ConcentratedQ4 S ∧ S.alpha 1 = K ∧
    S.alpha 2 = 0 ∧ S.alpha 3 = (K + 1).choose 2 - 2 ∧
    S.alpha 4 = (K + 2).choose 3 - 2 * K ∧ S.W0 < 0

/-- The Region-B formulas are outside the naive pattern because `α₃` is two
below `C(K+1,2)`, not merely because the numerical `W₀` happens to differ. -/
lemma regionB_outside_pattern {K : ℕ} {S : NS} (hK : 7 ≤ K)
    (h3 : S.alpha 3 = (K + 1).choose 2 - 2) : ¬ NaivePattern S K := by
  intro h
  have hp := h.2.2.2.1
  rw [h3] at hp
  have hc : 2 ≤ (K + 1).choose 2 := by
    have hmono : Nat.choose 8 2 ≤ Nat.choose (K + 1) 2 :=
      Nat.choose_le_choose 2 (by omega)
    exact (by decide : 2 ≤ Nat.choose 8 2).trans hmono
  omega

/-- Conditional assembly of the complete `prop:naive`: the finite witnesses
are proved here and every `K≥7` comes from the explicitly stated Region-B input. -/
theorem prop_naive_of_regionB (hregion : RegionBNaiveInput) :
    NaiveRefutationAt 4 ∧ NaiveRefutationAt 5 ∧
      ∀ K : ℕ, 7 ≤ K → NaiveRefutationAt K := by
  refine ⟨naive_refutation_K4, naive_refutation_K5, ?_⟩
  intro K hK
  rcases hregion K hK with ⟨S, hconc, h1, h2, h3, h4, hW0⟩
  exact ⟨S, hconc, h1, hW0, regionB_outside_pattern hK h3⟩


end NumericalSemigroup.Paper10
