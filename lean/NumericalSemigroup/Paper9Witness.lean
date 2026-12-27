import NumericalSemigroup.Paper9WitnessData
import NumericalSemigroup.Paper7Truncation

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# Paper 9, `ex:witness`: a kernel-checked compact mixed near-miss

The literal table is generated and independently checked by
`m10_verify_witness9.py`.  All semantic conclusions below concern the actual
`NumericalSemigroup.NS` constructed by `Paper8Witnesses.GeneratedData`.
-/

namespace NumericalSemigroup.Paper9

open NumericalSemigroup
open NumericalSemigroup.AperyCertificate
open NumericalSemigroup.Paper9.M10WitnessData

/-- The displayed semigroup, with its checked Apéry table and representations. -/
def witnessData : Paper8Witnesses.GeneratedData where
  m := 480
  gs := gens
  C := 1920
  wL := wL
  wF := w
  reps := reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by
    intro r hr
    rfl
  hgap := by decide

/-- The actual numerical semigroup `〈gens〉 ∪ [1920,∞)`. -/
abbrev witnessNS : NS := witnessData.NS

lemma witness_mult : witnessNS.mult = 480 := witnessData.mult
lemma witness_conductor : witnessNS.conductor = 1920 := witnessData.conductor
lemma witness_q : witnessNS.q = 4 := by rw [witnessData.q]; decide
lemma witness_rho : witnessNS.rho = 0 := by rw [witnessData.rho]; decide

lemma generator_cases {g : ℕ} (hg : g ∈ gens) :
    g = 480 ∨ g = 728 ∨ g = 729 ∨ g = 732 ∨
      g = 741 ∨ g = 760 ∨ g = 799 ∨ g = 1194 := by
  simpa [gens] using hg

lemma witness_mem_pos_ge {x : ℕ} (hx : x ∈ witnessNS) (hxpos : 0 < x) : 480 ≤ x := by
  have h := witnessData.mem_pos_ge_m hx hxpos
  exact h

lemma witness_eq_480_of_mem_lt_728 {x : ℕ} (hx : x ∈ witnessNS)
    (hxpos : 0 < x) (hxlt : x < 728) : x = 480 := by
  rcases (witnessData.mem_NS).1 hx with ⟨l, hl, hsum⟩ | htail
  · cases l with
    | nil => simp at hsum; omega
    | cons g t =>
        have hg : g ∈ gens := hl g (by simp)
        have hgge : 480 ≤ g := witnessData.hgs g hg
        cases t with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            have hgx : g = x := by simpa using hsum
            have hglt : g < 728 := by omega
            rcases generator_cases hg with h | h | h | h | h | h | h | h <;> omega
        | cons b u =>
            have hbge : 480 ≤ b := witnessData.hgs b (hl b (by simp))
            simp only [List.sum_cons] at hsum
            omega
  · change 1920 ≤ x at htail
    omega

lemma witness_generator_primitive {g : ℕ} (hg : g ∈ gens) :
    witnessNS.IsPrimitive g := by
  have hgge : 480 ≤ g := witnessData.hgs g hg
  have hg_cases := generator_cases hg
  have hg_small_or : g < 960 ∨ g = 1194 := by
    rcases hg_cases with h | h | h | h | h | h | h | h <;> omega
  refine ⟨witnessData.generator_mem_NS hg, by omega, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : 480 ≤ y := witness_mem_pos_ge hy hypos
  have hzge : 480 ≤ z := witness_mem_pos_ge hz hzpos
  rcases hg_small_or with hsmall | hgb
  · omega
  · subst g
    have hylt : y < 728 := by omega
    have hzlt : z < 728 := by omega
    have hyeq : y = 480 := witness_eq_480_of_mem_lt_728 hy hypos hylt
    have hzeq : z = 480 := witness_eq_480_of_mem_lt_728 hz hzpos hzlt
    omega

lemma witness_Pleft_subset : witnessNS.Pleft ⊆ gens.toFinset := by
  intro x hx
  obtain ⟨hxprimem, hxc⟩ := (NumericalSemigroup.NS.mem_Pleft).1 hx
  have hxprim := (NumericalSemigroup.NS.mem_primitives).1 hxprimem
  rw [witness_conductor] at hxc
  rcases (witnessData.mem_NS).1 hxprim.1 with ⟨l, hl, hsum⟩ | htail
  · cases l with
    | nil => simp at hsum; have := hxprim.2.1; omega
    | cons g t =>
        have hg : g ∈ gens := hl g (by simp)
        cases t with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            rw [← hsum]
            exact List.mem_toFinset.mpr hg
        | cons b u =>
            exfalso
            apply hxprim.2.2 g (b :: u).sum
            · exact witnessData.generator_mem_NS hg
            · apply (witnessData.mem_NS).2
              left
              refine ⟨b :: u, ?_, rfl⟩
              intro z hz
              exact hl z (by simp [hz])
            · have hgge : 480 ≤ g := witnessData.hgs g hg
              omega
            · have hbge : 480 ≤ b := witnessData.hgs b (hl b (by simp))
              simp only [List.sum_cons]
              omega
            · simp only [List.sum_cons] at hsum ⊢
              omega
  · change 1920 ≤ x at htail
    omega

lemma witness_Pleft_eq_list : witnessNS.Pleft = gens.toFinset := by
  apply Finset.Subset.antisymm witness_Pleft_subset
  intro x hx
  have hxg : x ∈ gens := List.mem_toFinset.mp hx
  rw [NumericalSemigroup.NS.mem_Pleft]
  refine ⟨(NumericalSemigroup.NS.mem_primitives).2
    (witness_generator_primitive hxg), ?_⟩
  rw [witness_conductor]
  rcases generator_cases hxg with h | h | h | h | h | h | h | h <;> omega

lemma witness_Pleft : witnessNS.Pleft =
    {480, 728, 729, 732, 741, 760, 799, 1194} := by
  rw [witness_Pleft_eq_list]
  decide

lemma witness_Pleft_card : witnessNS.Pleft.card = 8 := by
  rw [witness_Pleft]
  decide

lemma witness_L_card : witnessNS.L.card = 45 := by
  rw [witnessData.L_card]
  decide

lemma witness_dq : witnessNS.dq = 92 := by
  rw [witnessData.dq_count]
  decide

lemma witness_alpha_zero : witnessNS.alpha 0 = 1 := by
  rw [AperyCertificate.alpha_eq_table witnessData.apery]
  simp only [NumericalSemigroup.NS.inLevel, witness_q, witness_mult, witness_rho]
  decide

lemma witness_alpha_one : witnessNS.alpha 1 = 6 := by
  rw [AperyCertificate.alpha_eq_table witnessData.apery]
  simp only [NumericalSemigroup.NS.inLevel, witness_q, witness_mult, witness_rho]
  decide

lemma witness_alpha_two : witnessNS.alpha 2 = 1 := by
  rw [AperyCertificate.alpha_eq_table witnessData.apery]
  simp only [NumericalSemigroup.NS.inLevel, witness_q, witness_mult, witness_rho]
  decide

lemma witness_alpha_three : witnessNS.alpha 3 = 21 := by
  rw [AperyCertificate.alpha_eq_table witnessData.apery]
  simp only [NumericalSemigroup.NS.inLevel, witness_q, witness_mult, witness_rho]
  decide

lemma witness_H : Paper7.H witnessNS = 29 := by
  unfold Paper7.H
  rw [witness_q]
  norm_num [Finset.sum_range_succ, witness_alpha_zero, witness_alpha_one,
    witness_alpha_two, witness_alpha_three]

lemma witness_alpha_four : witnessNS.alpha 4 = 63 := by
  have h := Paper7.dq_eq_H_add_alpha_q witnessNS (by rw [witness_q]; decide)
  rw [witness_dq, witness_H, witness_q] at h
  omega

lemma witness_p_four : witnessNS.p 4 = 388 := by
  have h := witnessNS.p_q_add_dq
  rw [witness_q, witness_dq, witness_mult] at h
  omega

lemma witness_embeddingDim : witnessNS.embeddingDim = 396 := by
  rw [witnessNS.embeddingDim_eq_Pleft_add_pq, witness_q,
    witness_Pleft_card, witness_p_four]

lemma witness_W0 : witnessNS.W0 = -8 := by
  unfold NumericalSemigroup.NS.W0
  rw [witness_Pleft_card, witness_L_card, witness_q, witness_dq, witness_rho]
  decide

lemma witness_W : witnessNS.W = 15900 := by
  unfold NumericalSemigroup.NS.W
  rw [witness_embeddingDim, witness_L_card, witness_conductor]
  decide

lemma witness_p_three : witnessNS.p 3 = 0 := by
  unfold NumericalSemigroup.NS.p
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx' := (NumericalSemigroup.NS.mem_Plevel).1 hx
  have hxlevel := hx'.2.1
  have hxc : x < witnessNS.conductor := by
    rw [NumericalSemigroup.NS.inLevel, witness_mult, witness_rho] at hxlevel
    rw [witness_conductor]
    omega
  have hxPleft : x ∈ witnessNS.Pleft :=
    (NumericalSemigroup.NS.mem_Pleft).2 ⟨hx'.2.2, hxc⟩
  rw [witness_Pleft] at hxPleft
  rw [NumericalSemigroup.NS.inLevel, witness_mult, witness_rho] at hxlevel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxPleft
  rcases hxPleft with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma witness_p_pred : witnessNS.p (witnessNS.q - 1) = 0 := by
  rw [witness_q]
  norm_num [witness_p_three]

lemma witness_q4 : 4 ≤ witnessNS.q := by norm_num [witness_q]

/-- The paper's truncation at `c-m = 1440`, not a separate semigroup model. -/
noncomputable def witnessTrunc : NS :=
  GeneralTruncation.truncNS witnessNS witness_q4

lemma witnessTrunc_mult : witnessTrunc.mult = 480 := by
  unfold witnessTrunc
  rw [GeneralTruncation.truncNS_mult witnessNS witness_q4, witness_mult]

lemma witnessTrunc_conductor : witnessTrunc.conductor = 1440 := by
  unfold witnessTrunc
  rw [GeneralTruncation.truncNS_conductor witnessNS witness_q4,
    witness_conductor, witness_mult]

lemma witnessTrunc_q : witnessTrunc.q = 3 := by
  unfold witnessTrunc
  rw [GeneralTruncation.truncNS_q witnessNS witness_q4, witness_q]

lemma witnessTrunc_rho : witnessTrunc.rho = 0 := by
  unfold witnessTrunc
  rw [GeneralTruncation.truncNS_rho witnessNS witness_q4, witness_rho]

lemma witnessTrunc_Pleft_card : witnessTrunc.Pleft.card = 8 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_Pleft_card witnessNS witness_q4,
    witness_Pleft_card, witness_p_pred]

lemma witnessTrunc_L_card : witnessTrunc.L.card = 16 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_L_card_nat witnessNS witness_q4, witness_L_card, witness_H]

lemma witnessTrunc_dq : witnessTrunc.dq = 29 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_dq witnessNS witness_q4, witness_H, witness_p_pred]

lemma witnessTrunc_embeddingDim : witnessTrunc.embeddingDim = 459 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_embeddingDim witnessNS witness_q4,
    witness_embeddingDim, witness_q, witness_alpha_four]

lemma witnessTrunc_p_three : witnessTrunc.p 3 = 451 := by
  have h := witnessTrunc.p_q_add_dq
  rw [witnessTrunc_q, witnessTrunc_dq, witnessTrunc_mult] at h
  omega

lemma witnessTrunc_alpha_zero : witnessTrunc.alpha 0 = 1 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_alpha_eq_of_le_q_sub_two witnessNS witness_q4
    (i := 0) (by norm_num [witness_q]), witness_alpha_zero]

lemma witnessTrunc_alpha_one : witnessTrunc.alpha 1 = 6 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_alpha_eq_of_le_q_sub_two witnessNS witness_q4
    (i := 1) (by norm_num [witness_q]), witness_alpha_one]

lemma witnessTrunc_alpha_two : witnessTrunc.alpha 2 = 1 := by
  unfold witnessTrunc
  rw [Paper7.truncNS_alpha_eq_of_le_q_sub_two witnessNS witness_q4
    (i := 2) (by norm_num [witness_q]), witness_alpha_two]

lemma witnessTrunc_alpha_three : witnessTrunc.alpha 3 = 21 := by
  have h := Paper7.truncNS_alpha_pred witnessNS witness_q4
  rw [witness_q] at h
  norm_num [witness_alpha_three, witness_p_three] at h
  unfold witnessTrunc
  exact h

lemma witnessTrunc_W0 : witnessTrunc.W0 = 41 := by
  unfold NumericalSemigroup.NS.W0
  rw [witnessTrunc_Pleft_card, witnessTrunc_L_card, witnessTrunc_q,
    witnessTrunc_dq, witnessTrunc_rho]
  decide

lemma witnessTrunc_W : witnessTrunc.W = 5904 := by
  unfold NumericalSemigroup.NS.W
  rw [witnessTrunc_embeddingDim, witnessTrunc_L_card, witnessTrunc_conductor]
  decide

lemma witness_W0_difference : witnessNS.W0 - witnessTrunc.W0 = -49 := by
  rw [witness_W0, witnessTrunc_W0]
  decide

lemma witness_W_difference : witnessNS.W - witnessTrunc.W = 9996 := by
  rw [witness_W, witnessTrunc_W]
  decide

lemma witness_truncW0_formula :
    witnessNS.W0 - witnessTrunc.W0 =
      (witnessNS.p (witnessNS.q - 1) : ℤ) * (witnessNS.L.card : ℤ) +
        ((witnessNS.Pleft.card : ℤ) - (witnessNS.p (witnessNS.q - 1) : ℤ) - 1) *
          (Paper7.H witnessNS : ℤ) -
        (witnessNS.q : ℤ) * (witnessNS.alpha witnessNS.q : ℤ) -
        ((witnessNS.q : ℤ) - 1) * (witnessNS.p (witnessNS.q - 1) : ℤ) := by
  unfold witnessTrunc
  exact Paper7.truncNS_W0_sub witnessNS witness_q4

lemma witness_truncW_formula :
    witnessNS.W - witnessTrunc.W =
      (witnessNS.embeddingDim : ℤ) * (Paper7.H witnessNS : ℤ) -
        (witnessNS.mult : ℤ) -
        (witnessNS.alpha witnessNS.q : ℤ) * (witnessTrunc.L.card : ℤ) := by
  unfold witnessTrunc
  exact Paper7.truncNS_W_sub witnessNS witness_q4

/-- `ex:witness`, original semigroup: every invariant displayed in Paper 9. -/
theorem ex_witness :
    witnessNS.mult = 480 ∧ witnessNS.conductor = 1920 ∧
    witnessNS.q = 4 ∧ witnessNS.rho = 0 ∧
    witnessNS.Pleft = {480, 728, 729, 732, 741, 760, 799, 1194} ∧
    witnessNS.Pleft.card = 8 ∧ witnessNS.embeddingDim = 396 ∧
    witnessNS.L.card = 45 ∧ witnessNS.p 4 = 388 ∧ witnessNS.dq = 92 ∧
    witnessNS.alpha 0 = 1 ∧ witnessNS.alpha 1 = 6 ∧
    witnessNS.alpha 2 = 1 ∧ witnessNS.alpha 3 = 21 ∧
    witnessNS.alpha 4 = 63 ∧ Paper7.H witnessNS = 29 ∧
    witnessNS.W0 = -8 ∧ witnessNS.W = 15900 := by
  exact ⟨witness_mult, witness_conductor, witness_q, witness_rho,
    witness_Pleft, witness_Pleft_card, witness_embeddingDim, witness_L_card,
    witness_p_four, witness_dq, witness_alpha_zero, witness_alpha_one,
    witness_alpha_two, witness_alpha_three, witness_alpha_four, witness_H,
    witness_W0, witness_W⟩

/-- `ex:witness`, conductor truncation and the two displayed differences. -/
theorem ex_witness_truncation :
    witnessTrunc.mult = 480 ∧ witnessTrunc.conductor = 1440 ∧
    witnessTrunc.q = 3 ∧ witnessTrunc.rho = 0 ∧
    witnessTrunc.Pleft.card = 8 ∧ witnessTrunc.embeddingDim = 459 ∧
    witnessTrunc.L.card = 16 ∧ witnessTrunc.p 3 = 451 ∧ witnessTrunc.dq = 29 ∧
    witnessTrunc.alpha 0 = 1 ∧ witnessTrunc.alpha 1 = 6 ∧
    witnessTrunc.alpha 2 = 1 ∧ witnessTrunc.alpha 3 = 21 ∧
    witnessTrunc.W0 = 41 ∧ witnessTrunc.W = 5904 ∧
    witnessNS.W0 - witnessTrunc.W0 = -49 ∧
    witnessNS.W - witnessTrunc.W = 9996 := by
  exact ⟨witnessTrunc_mult, witnessTrunc_conductor, witnessTrunc_q,
    witnessTrunc_rho, witnessTrunc_Pleft_card, witnessTrunc_embeddingDim,
    witnessTrunc_L_card, witnessTrunc_p_three, witnessTrunc_dq,
    witnessTrunc_alpha_zero, witnessTrunc_alpha_one, witnessTrunc_alpha_two,
    witnessTrunc_alpha_three, witnessTrunc_W0, witnessTrunc_W,
    witness_W0_difference, witness_W_difference⟩

end NumericalSemigroup.Paper9
