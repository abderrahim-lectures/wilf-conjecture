import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Q4Bands
import NumericalSemigroup.Paper8Generated
import NumericalSemigroup.Paper10Boxes

/-!
# Paper 10: `thm:K3` and `cor:K3near`

Standalone aggregation of the verified structural proof, the exact finite-box
wrapper, and the kernel-checked `m = 30` Apéry-table witness.
-/


/-! ## Source component: `m6_K3.lean` -/


/-!
# Paper 10, `thm:K3` and the structural part of `cor:K3near`

The finite small-multiplicity assertion is isolated from the general structural
classification. No external theorem or finite-search statement is assumed.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup
namespace Paper10
namespace K3

open Section5

/-- The hypothesis of `thm:K3`: depth four, concentration, and four left
primitives (equivalently `K = 3` in the paper's notation). -/
def Concentrated (S : NS) : Prop :=
  S.q = 4 ∧ S.Pleft = firstLevelPrims S ∧ S.Pleft.card = 4

/-- The first Apéry level has three elements under the `K = 3` hypothesis. -/
lemma alpha_one (S : NS) (h : Concentrated S) : S.alpha 1 = 3 := by
  have hm : S.mult ∉ S.Xlevel 1 := by
    intro hm
    exact Section5.not_isApery_mult S (Section5.Xlevel_isApery hm)
  have hP := congrArg Finset.card h.2.1
  rw [firstLevelPrims, Finset.card_insert_of_notMem hm, h.2.2] at hP
  have ha : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [if_pos (by rw [h.1]; norm_num : 1 < S.q)]
  rw [ha]
  omega

/-- The zeroth Apéry level is a singleton at depth four. -/
lemma alpha_zero (S : NS) (h : Concentrated S) : S.alpha 0 = 1 := by
  exact (Paper9.prop_45 S (by rw [h.1]; norm_num : 2 ≤ S.q)).2.2

/-- The defect `40 + 4α₂ - 4α₄` appearing in the proof of `thm:K3`. -/
noncomputable def defect (S : NS) : ℤ :=
  40 + 4 * (S.alpha 2 : ℤ) - 4 * (S.alpha 4 : ℤ)

/-- The exact defect form of `W₀` for a concentrated `K = 3` semigroup. -/
lemma W0_eq (S : NS) (h : Concentrated S) :
    S.W0 = (S.rho : ℤ) - 4 + defect S := by
  have hW := GeneralQ4Reductions.concentrated_W0_sub_rho_NS S h.1 h.2.1
  rw [h.2.2] at hW
  unfold defect
  norm_num at hW ⊢
  linarith

/-- Theorem C at `k = 4` says exactly that the defect is nonnegative. -/
lemma defect_nonneg (S : NS) (h : Concentrated S) : 0 ≤ defect S := by
  have hC := Q4Bands.theorem_C_concentrated_unconditional S h.1 h.2.1
    (by rw [h.2.2] : 4 ≤ S.Pleft.card)
  rw [h.2.2] at hC
  norm_num [Section5.R, Nat.choose] at hC
  unfold defect
  linarith

/-- **Paper 10, `thm:K3`**: every concentrated depth-four semigroup with four
left primitives satisfies `W₀ ≥ ρ - 4`. -/
theorem thm_K3 (S : NS) (h : Concentrated S) :
    (S.rho : ℤ) - 4 ≤ S.W0 := by
  rw [W0_eq S h]
  have hd := defect_nonneg S h
  linarith

/-- The overlap `ov₃` is bounded by the exact three-sum count `v`. -/
lemma ov3_le_v (S : NS) : ov3 S ≤ v S := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_inter] at hx ⊢
  exact ⟨hx.1.1, hx.2⟩

/-- The overlap `ov₄` is bounded by the exact four-sum count `z`. -/
lemma ov4_le_z (S : NS) : ov4 S ≤ z S := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_inter] at hx ⊢
  exact ⟨hx.1.1, hx.2⟩

/-- In a negative `W₀` case the defect is exactly zero and `ρ ≤ 3`. -/
lemma defect_eq_zero_of_W0_neg (S : NS) (h : Concentrated S)
    (hneg : S.W0 < 0) : defect S = 0 ∧ S.rho ≤ 3 := by
  have hd := defect_nonneg S h
  have hW := W0_eq S h
  have hr : S.rho ≤ 3 := by omega
  have hd0 : defect S = 0 := by
    unfold defect at hd hW ⊢
    omega
  exact ⟨hd0, hr⟩

/-- The structural part of **`cor:K3near`**.  The proof replaces the paper's
integer table and residue argument by direct consequences of the six bands:
they give `a₂+u = 6`, `2a₂ ≤ v`, and `3v ≤ 5a₂` in the equality case. -/
theorem near_iff (S : NS) (h : Concentrated S) :
    S.W0 < 0 ↔
      S.rho ≤ 3 ∧ S.alpha 0 = 1 ∧ S.alpha 1 = 3 ∧
        S.alpha 2 = 0 ∧ S.alpha 3 = 6 ∧ S.alpha 4 = 10 := by
  constructor
  · intro hneg
    obtain ⟨hd0, hrho⟩ := defect_eq_zero_of_W0_neg S h hneg
    have ha4targetZ : 4 * (S.alpha 4 : ℤ) = 40 + 4 * (S.alpha 2 : ℤ) := by
      unfold defect at hd0
      linarith
    have ha4target : 4 * S.alpha 4 = 40 + 4 * S.alpha 2 := by
      exact_mod_cast ha4targetZ
    have ha4 := Section5.alpha_four_eq h.1 h.2.1
    have hM := Q4Bands.macaulayBoundsFor_concentrated S h.1 h.2.1
      (by rw [h.2.2] : 4 ≤ S.Pleft.card)
    have h2 := hM.lemma_two
    have h3 := hM.lemma_three
    rw [h.2.2] at h2 h3
    norm_num [Section5.R, Nat.choose] at h2
    norm_num at h3
    have hov3 := ov3_le_v S
    have hov4 := ov4_le_z S
    have ho3 : ov3 S = 0 := by omega
    have hvw : v S + w S = 10 := by omega
    have hq0 : z S - ov4 S = S.alpha 2 + v S := by omega
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := Q4Bands.q4_bands S h.1 h.2.1
    rw [h.2.2] at hb1 hb2 hb3 hb4 hb5 hb6
    norm_num at hb1 hb2 hb3 hb4 hb5 hb6
    have hau : S.alpha 2 + u S = 6 := by omega
    have ha20 : S.alpha 2 = 0 := by omega
    have hv0 : v S = 0 := by omega
    have hu : u S = 6 := by omega
    have ha3eq := Section5.alpha_three_eq h.1 h.2.1
    rw [hv0, ho3, hu] at ha3eq
    norm_num at ha3eq
    have ha40 : S.alpha 4 = 10 := by omega
    exact ⟨hrho, alpha_zero S h, alpha_one S h, ha20, ha3eq, ha40⟩
  · rintro ⟨hrho, ha0, ha1, ha20, ha3, ha40⟩
    have hW := W0_eq S h
    unfold defect at hW
    rw [ha20, ha40] at hW
    norm_num at hW
    have hrhoZ : (S.rho : ℤ) ≤ 3 := by exact_mod_cast hrho
    linarith

/-- The exact identities in the near-miss case, except for the finite
small-multiplicity exclusion and the separate witness. -/
theorem near_identities (S : NS) (h : Concentrated S) (hneg : S.W0 < 0) :
    S.dq = 20 ∧ S.L.card = 19 ∧ S.p 4 = S.mult - 20 ∧
      S.W0 = (S.rho : ℤ) - 4 ∧
      S.W = 15 * (S.mult : ℤ) - 304 + (S.rho : ℤ) := by
  obtain ⟨hrho, ha0, ha1, ha2, ha3, ha4⟩ := (near_iff S h).mp hneg
  have h45 := Paper9.prop_45 S (by rw [h.1]; norm_num : 2 ≤ S.q)
  rw [h.1] at h45
  have hd : S.dq = 20 := by
    rw [h45.1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [ha0, ha1, ha2, ha3, ha4]
  have hL : S.L.card = 19 := by
    rw [h45.2.1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [ha0, ha1, ha2, ha3]
  have hpadd := S.p_q_add_dq
  rw [h.1, hd] at hpadd
  have hp : S.p 4 = S.mult - 20 := by omega
  have hW0 : S.W0 = (S.rho : ℤ) - 4 := by
    have hW := W0_eq S h
    have hd0 := (defect_eq_zero_of_W0_neg S h hneg).1
    rw [hd0] at hW
    linarith
  have hW := Paper9.prop_22 S
  rw [h.1, hL, hW0] at hW
  have hpZ : (S.p 4 : ℤ) = (S.mult : ℤ) - 20 := by
    have hpaddZ : (S.p 4 : ℤ) + 20 = (S.mult : ℤ) := by exact_mod_cast hpadd
    linarith
  rw [hpZ] at hW
  refine ⟨hd, hL, hp, hW0, ?_⟩
  rw [hW]
  ring

end K3
end Paper10
end NumericalSemigroup


/-! ## Source component: `m6_K3Witness.lean` -/


/-! # The kernel-certified `m = 30` near-miss for Paper 10, `cor:K3near`. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup
namespace Paper10
namespace K3
namespace Witness

open Section5
open Paper8Witnesses

/-- The four generators `30,44,48,49` of the displayed witness. -/
def gens : List ℕ := [30, 44, 48, 49]

/-- The Apéry table, indexed by residues modulo `30`. -/
def wL : List ℕ :=
  [0, 121, 92, 93, 124, 125, 96, 97, 98, 129, 130, 131, 132, 133,
    44, 135, 136, 137, 48, 49, 140, 141, 142, 143, 144, 145, 146, 147,
    88, 119]

/-- Generator representations of the Apéry entries below the conductor `118`;
empty lists denote tail entries, as required by `checkApery`. -/
def reps : List (List ℕ) :=
  [[],
   [],
   [44, 48],
   [44, 49],
   [],
   [],
   [48, 48],
   [48, 49],
   [49, 49],
   [],
   [],
   [],
   [],
   [],
   [44],
   [],
   [],
   [],
   [48],
   [49],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [44, 44],
   []]

/-- The complete generated-semigroup certificate, checked by kernel reduction. -/
def data : GeneratedData where
  m := 30
  gs := gens
  C := 118
  wL := wL
  wF := fun r => wL.getD r 0
  reps := reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The certified table is an Apéry table of the actual semigroup. -/
lemma apery : AperyCertificate.IsAperyTable data.NS data.w := data.apery

/-- Multiplicity of the witness. -/
lemma mult : data.NS.mult = 30 := data.mult

/-- Conductor of the witness. -/
lemma conductor : data.NS.conductor = 118 := data.conductor

/-- Depth of the witness. -/
lemma q : data.NS.q = 4 := by rw [data.q]; decide

/-- The depth-four residue `ρ = 2`. -/
lemma rho : data.NS.rho = 2 := by rw [data.rho]; decide

/-- The left primitives are exactly the four displayed generators. -/
lemma Pleft : data.NS.Pleft = {30, 44, 48, 49} := by
  rw [data.Pleft_eq (by decide) (by decide)]
  decide

/-- There are four left primitives. -/
lemma Pleft_card : data.NS.Pleft.card = 4 := by rw [Pleft]; decide

/-- The generated-semigroup API certifies the concentrated profile. -/
lemma concentratedProfile : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  rw [rho]
  decide

/-- Convert the vanishing profile entries to the `Pleft = {m} ∪ X₁` form. -/
lemma Pleft_eq_firstLevelPrims : data.NS.Pleft = firstLevelPrims data.NS := by
  have hp2 : data.NS.p 2 = 0 := concentratedProfile 2 (by norm_num) (by rw [q]; norm_num)
  have hp3 : data.NS.p 3 = 0 := concentratedProfile 3 (by norm_num) (by rw [q]; norm_num)
  have hE2 : data.NS.Plevel 2 = ∅ := Finset.card_eq_zero.mp hp2
  have hE3 : data.NS.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
  have hP : data.NS.Pleft = data.NS.Plevel 1 := by
    rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 data.NS q, hE2, hE3]
    simp
  rw [hP, firstLevelPrims,
    ← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one data.NS]

/-- The witness satisfies the exact hypothesis of `thm:K3`. -/
lemma concentrated : K3.Concentrated data.NS := ⟨q, Pleft_eq_firstLevelPrims, Pleft_card⟩

/-- The zeroth Apéry level count is one. -/
lemma alpha_zero : data.NS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- The first Apéry level count is three. -/
lemma alpha_one : data.NS.alpha 1 = 3 := by
  rw [AperyCertificate.alpha_eq_table apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- The second Apéry level is empty. -/
lemma alpha_two : data.NS.alpha 2 = 0 := by
  rw [AperyCertificate.alpha_eq_table apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- The third Apéry level has six elements. -/
lemma alpha_three : data.NS.alpha 3 = 6 := by
  rw [AperyCertificate.alpha_eq_table apery]
  simp only [NS.inLevel, q, mult, rho]
  decide

/-- There are ten decomposable Apéry elements in the top level, obtained from
Proposition 4.5 and the computable `d₄` count (avoiding any noncomputable
primitive-set evaluation). -/
lemma alpha_four : data.NS.alpha 4 = 10 := by
  have hdq : data.NS.dq = 20 := by
    rw [data.dq_count]
    decide
  have h45 := Paper9.prop_45 data.NS (by rw [q]; norm_num : 2 ≤ data.NS.q)
  rw [q] at h45
  have hsum := h45.1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  rw [hdq, alpha_zero, alpha_one, alpha_two, alpha_three] at hsum
  omega

/-- The left count is `19`. -/
lemma L_card : data.NS.L.card = 19 := by
  rw [data.L_card]
  decide

/-- The top decomposable count is `d₄ = 20`. -/
lemma dq : data.NS.dq = 20 := by
  rw [data.dq_count]
  decide

/-- The top primitive count is `p₄ = 10`. -/
lemma p_four : data.NS.p 4 = 10 := by
  have h := data.NS.p_q_add_dq
  rw [q, mult, dq] at h
  omega

/-- The embedding dimension is `14`. -/
lemma embeddingDim : data.NS.embeddingDim = 14 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, Pleft_card, q, p_four]

/-- The witness has `W₀ = -2`. -/
lemma W0 : data.NS.W0 = -2 := by
  unfold NS.W0
  rw [Pleft_card, L_card, q, dq, rho]
  norm_num

/-- The witness has Wilf number `W = 148`. -/
lemma W : data.NS.W = 148 := by
  unfold NS.W
  rw [embeddingDim, L_card, conductor]
  norm_num

/-- The witness is a near-miss. -/
lemma near : data.NS.W0 < 0 := by rw [W0]; norm_num

/-- All numerical data in the paper's first `K = 3` example. -/
theorem summary :
    data.NS.mult = 30 ∧ data.NS.rho = 2 ∧ data.NS.q = 4 ∧
      data.NS.Pleft = {30, 44, 48, 49} ∧
      data.NS.alpha 0 = 1 ∧ data.NS.alpha 1 = 3 ∧ data.NS.alpha 2 = 0 ∧
      data.NS.alpha 3 = 6 ∧ data.NS.alpha 4 = 10 ∧
      data.NS.dq = 20 ∧ data.NS.L.card = 19 ∧ data.NS.p 4 = 10 ∧
      data.NS.W0 = -2 ∧ data.NS.W = 148 :=
  ⟨mult, rho, q, Pleft, alpha_zero, alpha_one, alpha_two, alpha_three,
    alpha_four, dq, L_card, p_four, W0, W⟩

end Witness
end K3
end Paper10
end NumericalSemigroup



/-! ## Source component: `m6_K3Complete.lean` -/


/-!
# Paper 10, `cor:K3near`, with its finite box input made explicit

The general structural argument is unconditional.  The sole finite-search
input is `Paper10.K3BoxCheck`, the explicit predicate checked independently by
`m6_verify_k3.py` and `research/formalization-paper10/verify_boxes10.py`.
-/

namespace NumericalSemigroup
namespace Paper10
namespace K3

open Section5

/-- A `K3.Concentrated` hypothesis packages the project's `ConcentratedQ4`. -/
lemma concentratedQ4 (S : NS) (h : Concentrated S) : ConcentratedQ4 S :=
  ⟨h.1, h.2.1⟩

/-- Under `K = 3`, the residue set `Δ` has exactly three elements. -/
lemma card_Delta (S : NS) (h : Concentrated S) : (Delta S).card = 3 := by
  have hc := Pleft_card_eq_one_add_Delta S h.2.1
  rw [h.2.2] at hc
  omega

/-- Every `K = 3` semigroup is definitionally its model-semigroup realization,
up to proof irrelevance for the validity witnesses. -/
lemma eq_cleanNSOfData (S : NS) (h : Concentrated S) :
    S = cleanNSOfData S.mult S.rho (Delta S)
      (concentratedQ4_validData S h.1 h.2.1) := by
  simpa [cleanNSOfData] using concentratedQ4_eq_cleanNS S h.1 h.2.1

/-- The explicit `m ≤ 29` finite check implies `m ≥ 30` for every near-miss. -/
theorem thirty_le_mult_of_box (hbox : K3BoxCheck)
    (S : NS) (h : Concentrated S) (hneg : S.W0 < 0) : 30 ≤ S.mult := by
  by_contra hlt
  have hm : S.mult ≤ 29 := by omega
  have hvalid := concentratedQ4_validData S h.1 h.2.1
  have hnonneg := hbox S.mult S.rho (Delta S) hvalid (card_Delta S h) hm
  have heq := eq_cleanNSOfData S h
  rw [← heq] at hnonneg
  exact (not_lt_of_ge hnonneg) hneg

/-- In the near-miss case, the formula for `W` and `m ≥ 30` give `W ≥ 146`. -/
theorem wilf_ge_146_of_box (hbox : K3BoxCheck)
    (S : NS) (h : Concentrated S) (hneg : S.W0 < 0) : 146 ≤ S.W := by
  have hm := thirty_le_mult_of_box hbox S h hneg
  have hi := near_identities S h hneg
  have hmZ : (30 : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast hm
  rw [hi.2.2.2.2]
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  linarith

/-- **Paper 10, `cor:K3near`**.  All structural and identity conclusions are
proved for arbitrary admissible parameters.  The only input is the explicitly
named exact finite predicate `K3BoxCheck`, used solely for `m ≥ 30`. -/
theorem cor_K3near_of_box (hbox : K3BoxCheck)
    (S : NS) (h : Concentrated S) (hneg : S.W0 < 0) :
    S.rho ≤ 3 ∧ S.alpha 0 = 1 ∧ S.alpha 1 = 3 ∧
      S.alpha 2 = 0 ∧ S.alpha 3 = 6 ∧ S.alpha 4 = 10 ∧
      S.dq = 20 ∧ S.L.card = 19 ∧ S.p 4 = S.mult - 20 ∧
      S.W0 = (S.rho : ℤ) - 4 ∧
      S.W = 15 * (S.mult : ℤ) - 304 + (S.rho : ℤ) ∧
      30 ≤ S.mult ∧ 146 ≤ S.W := by
  have hn := (near_iff S h).mp hneg
  have hi := near_identities S h hneg
  have hm := thirty_le_mult_of_box hbox S h hneg
  have hW := wilf_ge_146_of_box hbox S h hneg
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
    hn.2.2.2.2.2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
    hi.2.2.2.2, hm, hW⟩

end K3
end Paper10
end NumericalSemigroup

