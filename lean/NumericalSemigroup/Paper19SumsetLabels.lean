import NumericalSemigroup.Paper19Sumset
import NumericalSemigroup.Paper19Slack
import NumericalSemigroup.Paper19Section45M3

/-!
# Paper 19: sumset labels

This module states and proves the sumset results of Section 8 on top of the
ported `Paper19Sumset` development.  The printed equalities
`(L+L)∩[c,c+m)=D` and `2A∩[c,c+m)=D` are read on the bounded window
`I_q`; the windowed versions are proved as `thm_sumset1` and
`thm_sumset2A` (the literal whole-`D` reading is false because `D` is
unbounded).  Equality rigidity in `thm:sumsetlower` is isolated as the
explicit proposition `SumsetLowerConverse`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup.NS

namespace NumericalSemigroup
namespace Paper19

noncomputable section

/-! ## Exact sumset identities on the bounded window -/

/-- **Paper 19 `thm:sumset1`** (corrected windowed form):
`(L+L) ∩ [0,c) = L`, `(L+L) ∩ [c,c+m) = D_q = D ∩ I_q`,
`P_q = I_q \ (L+L)` and `|D_q| = d_q = m - p_q`. -/
theorem thm_sumset1 (S : NS) (hq2 : 2 ≤ S.q) :
    (sumset S.L S.L).filter (fun x => x < S.conductor) = S.L ∧
    (sumset S.L S.L).filter
        (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult) = S.Dq ∧
    S.Plevel S.q = S.levelFinset S.q \ sumset S.L S.L ∧
    S.Dq.card = S.mult - S.p S.q := by
  exact ⟨S.sumset_L_inter_lt_conductor, S.sumset_L_inter_level_q,
    S.Plevel_q_eq_levelFinset_sdiff_sumset hq2, S.card_Dq_eq_mult_sub_p hq2⟩

/-- **Paper 19 `thm:sumset2A`** (corrected windowed form): with
`A = L \ {0}`, `2A ∩ [0,c) = L \ ({0} ∪ (P ∩ L))`,
`2A ∩ [c,c+m) = D_q`, `|2A ∩ [0,c)| = |L| - 1 - n` and
`|2A| = |L+L| - n - 1`. -/
theorem thm_sumset2A (S : NS) (hq2 : 2 ≤ S.q) :
    (sumset S.Apos S.Apos).filter (fun x => x < S.conductor) =
        S.L \ (insert 0 S.Pleft) ∧
    (sumset S.Apos S.Apos).filter
        (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult) = S.Dq ∧
    ((sumset S.Apos S.Apos).filter (fun x => x < S.conductor)).card =
        S.L.card - 1 - S.Pleft.card ∧
    (sumset S.Apos S.Apos).card = (sumset S.L S.L).card - S.Pleft.card - 1 := by
  exact ⟨S.sumset_A_inter_lt_conductor, S.sumset_A_inter_level_q,
    S.card_sumset_A_inter_lt_conductor, S.card_sumset_A_eq⟩

/-! ## Lower bounds -/

/-- The equality-case implication in `thm:sumsetlower`: equality in
Cauchy–Davenport forces `τ = 0`.  This is the AP-rigidity step, isolated as
an explicit proposition. -/
def SumsetLowerConverse (S : NS) : Prop :=
  (sumset S.L S.L).card = 2 * S.L.card - 1 → S.tau = 0

/-- If `L = {0,m,...,(ℓ-1)m}` then `τ = 0`. -/
lemma tau_eq_zero_of_L_eq_multiples (S : NS)
    (hL : S.L = (Finset.range S.L.card).image (fun i => i * S.mult)) :
    S.tau = 0 := by
  have hqle : S.q ≤ S.L.card := S.q_le_card_L
  have hsub : (Finset.range S.q).image (fun i => i * S.mult) ⊆ S.L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact S.mul_mult_mem_L (Finset.mem_range.mp hi)
  have hcard_q : ((Finset.range S.q).image (fun i => i * S.mult)).card = S.q := by
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.mul_right_cancel S.mult_pos h),
      Finset.card_range]
  have hq_le_L : S.q ≤ S.L.card := by
    rw [← hcard_q]
    exact Finset.card_le_card hsub
  have hL_le_q : S.L.card ≤ S.q := by
    by_contra hlt
    have hqlt : S.q < S.L.card := by omega
    have hmemrange : S.q ∈ Finset.range S.L.card := Finset.mem_range.mpr hqlt
    have hmemL : S.q * S.mult ∈ S.L := by
      rw [hL]
      exact Finset.mem_image.mpr ⟨S.q, hmemrange, rfl⟩
    have hltc : S.q * S.mult < S.conductor := ((S.mem_L).1 hmemL).2
    have hgec : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
    omega
  unfold NS.tau
  omega

/-- **Paper 19 `thm:sumsetlower`**, conditional only on the AP-rigidity
implication `SumsetLowerConverse`. -/
theorem thm_sumsetlower (S : NS) (hconv : SumsetLowerConverse S) (hq2 : 2 ≤ S.q) :
    (sumset S.L S.L).card ≥ 2 * S.L.card - 1 ∧
    ((sumset S.L S.L).card = 2 * S.L.card - 1 ↔
      S.L = (Finset.range S.L.card).image (fun i => i * S.mult)) ∧
    (S.L = (Finset.range S.L.card).image (fun i => i * S.mult) ↔ S.tau = 0) ∧
    (S.tau = 0 → S.q = S.L.card ∧ S.embeddingDim = S.mult ∧
      S.Pleft.card = 1 ∧ S.p S.q = S.mult - 1 ∧ S.dq = 1 ∧ S.W = (S.rho : ℤ)) := by
  have hlow := S.card_sumset_L_ge_two_mul_card_sub_one
  refine ⟨hlow, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      have hτ := hconv heq
      have hℓq : S.L.card = S.q := (S.tau_eq_zero_iff).mp hτ
      simpa [hℓq] using S.L_eq_multiples_of_tau_zero hτ
    · intro hL
      have hτ := tau_eq_zero_of_L_eq_multiples S hL
      exact S.card_sumset_L_eq_of_tau_zero hτ
  · constructor
    · intro hL
      exact tau_eq_zero_of_L_eq_multiples S hL
    · intro hτ
      have hℓq : S.L.card = S.q := (S.tau_eq_zero_iff).mp hτ
      simpa [hℓq] using S.L_eq_multiples_of_tau_zero hτ
  · intro hτ
    have hLeq := S.L_eq_multiples_of_tau_zero hτ
    have hℓq : S.L.card = S.q := (S.tau_eq_zero_iff).mp hτ
    have he : S.embeddingDim = S.mult :=
      Paper19M3.embeddingDim_eq_mult_of_tau_zero S hτ
    -- `Pleft = {m}`
    have hm_lt_c : S.mult < S.conductor := S.mult_lt_conductor_of_q_ge_two hq2
    have hPleft_eq : S.Pleft = {S.mult} := by
      ext x
      constructor
      · intro hx
        have hx' := (S.mem_Pleft).1 hx
        have hxprim : S.IsPrimitive x := (S.mem_primitives).1 hx'.1
        have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxprim.1, hx'.2⟩
        have hxmem : x ∈ (Finset.range S.L.card).image (fun i => i * S.mult) := by
          have hxq : x ∈ (Finset.range S.q).image (fun i => i * S.mult) := by
            rwa [hLeq] at hxL
          rw [hℓq]
          exact hxq
        rcases Finset.mem_image.mp hxmem with ⟨i, hi, rfl⟩
        have hi_lt : i < S.L.card := Finset.mem_range.mp hi
        rw [Finset.mem_singleton]
        by_contra hne
        have hi0 : 0 < i := by
          by_contra h0
          have hzero : i = 0 := by omega
          subst hzero
          have : 0 < 0 * S.mult := hxprim.2.1
          simp at this
        have hi_ge2 : 2 ≤ i := by
          by_contra hlt
          have hi1 : i = 1 := by omega
          subst hi1
          simpa using hne
        have hdecomp : i * S.mult = S.mult + (i - 1) * S.mult := by
          have hi' : i = (i - 1) + 1 := by omega
          calc i * S.mult = ((i - 1) + 1) * S.mult :=
                congrArg (fun n => n * S.mult) hi'
            _ = (i - 1) * S.mult + S.mult := by rw [Nat.add_mul, one_mul]
            _ = S.mult + (i - 1) * S.mult := by rw [Nat.add_comm]
        have hS1 : S.mult ∈ S := S.mult_mem
        have hS2 : (i - 1) * S.mult ∈ S := S.mul_mult_mem (i - 1)
        have hp1 : 0 < S.mult := S.mult_pos
        have hp2 : 0 < (i - 1) * S.mult := by
          have hi_gt1 : 0 < i - 1 := by omega
          exact Nat.mul_pos hi_gt1 S.mult_pos
        exact hxprim.2.2 S.mult ((i - 1) * S.mult) hS1 hS2 hp1 hp2 hdecomp
      · intro hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact (S.mem_Pleft).2 ⟨S.mult_mem_primitives, hm_lt_c⟩
    have hn : S.Pleft.card = 1 := by rw [hPleft_eq, Finset.card_singleton]
    have hp : S.p S.q = S.mult - 1 := by
      have heq := S.embeddingDim_eq_Pleft_add_pq
      rw [he, hn] at heq
      omega
    have hdq : S.dq = 1 := by
      have hadd := S.p_q_add_dq
      have hm := S.mult_pos
      omega
    have hW : S.W = (S.rho : ℤ) := by
      unfold NS.W
      have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
      have hconv : S.conductor + S.rho = S.q * S.mult := S.conductor_add_rho
      rw [he, hℓq]
      have hZ : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
        have := congrArg (fun n : ℕ => (n : ℤ)) hconv
        push_cast at this
        linarith
      rw [hZ]
      ring
    exact ⟨hℓq.symm, he, hn, hp, hdq, hW⟩

/-! ## Multiples in the second window and `LLlower` -/

/-- **Paper 19 `thm:sumsetmultiples`**: `(L+L)∩[c+m,2c)` contains
`{km : q+1 ≤ k ≤ 2q-2}`, hence has size at least `q-2`. -/
theorem thm_sumsetmultiples (S : NS) (hq2 : 2 ≤ S.q) :
    (∀ k : ℕ, S.q + 1 ≤ k → k ≤ 2 * S.q - 2 →
      k * S.mult ∈ (sumset S.L S.L).filter
        (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor)) ∧
    S.q - 2 ≤ ((sumset S.L S.L).filter
        (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor)).card := by
  refine ⟨?_, S.card_sumset_L_second_window_ge hq2⟩
  intro k hk1 hk2
  exact S.multiples_mem_sumset_L_second_window hk1 hk2

/-- **Paper 19 `cor:LLlower`**: `|L+L| ≥ |L| + q - 2`. -/
theorem cor_LLlower (S : NS) (hq2 : 2 ≤ S.q) :
    S.L.card + S.q - 2 ≤ (sumset S.L S.L).card := by
  classical
  let T := (sumset S.L S.L).filter
    (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
  let T1 := (sumset S.L S.L).filter
    (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor)
  have hT1sub : T1 ⊆ T := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega, hx.2.2⟩
  have hT1card : S.q - 2 ≤ T1.card := by
    simpa [T1] using S.card_sumset_L_second_window_ge hq2
  have hTcard : S.q - 2 ≤ T.card := le_trans hT1card (Finset.card_le_card hT1sub)
  have hadd : (sumset S.L S.L).card = S.L.card + T.card := by
    simpa [T] using S.card_sumset_L_eq_card_L_add_T
  omega

/-! ## Upper bounds -/

/-- The window `T=(L+L)∩[c,2c)` has cardinality at most
`c - max(p_q, min(c, 2κ+1))`. -/
lemma card_sumset_window_le (S : NS) (hq2 : 2 ≤ S.q) :
    ((sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card ≤
      S.conductor - max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) := by
  have htot := S.card_sumset_L_le_conductor_sub_max hq2
  have hadd := S.card_sumset_L_eq_card_L_add_T
  let T := (sumset S.L S.L).filter
    (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
  have hadd' : (sumset S.L S.L).card = S.L.card + T.card := hadd
  have hmaxle : max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) ≤ S.conductor := by
    have hp : S.p S.q ≤ S.conductor := by
      have h := S.p_q_add_dq
      have hmc : S.mult < S.conductor := S.mult_lt_conductor_of_q_ge_two hq2
      omega
    exact max_le hp (min_le_left _ _)
  omega

/-- **Paper 19 `thm:sumsetupper`**: upper bound for the window counts and for
`|L+L|`. -/
theorem thm_sumsetupper (S : NS) (hq2 : 2 ≤ S.q) :
    ((sumset S.L S.L).filter
        (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)).card ≤
        S.conductor - max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) ∧
    (sumset S.L S.L).card ≤
        S.L.card + S.conductor -
          max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) := by
  exact ⟨card_sumset_window_le S hq2, S.card_sumset_L_le_conductor_sub_max hq2⟩

/-- **Paper 19 `cor:sumsetgenus`**, conditional on the AP-rigidity
implication `SumsetLowerConverse`: if `τ > 0`, then `|L+L| ≥ 2|L|` and
`c ≥ |L| + p_q`, so `g ≥ p_q = e - n`. -/
theorem cor_sumsetgenus (S : NS) (hconv : SumsetLowerConverse S) (hq2 : 2 ≤ S.q)
    (hτ : 0 < S.tau) :
    2 * S.L.card ≤ (sumset S.L S.L).card ∧
    S.L.card + S.p S.q ≤ S.conductor ∧
    S.p S.q ≤ S.genus ∧ S.p S.q = S.embeddingDim - S.Pleft.card := by
  have hlow := S.card_sumset_L_ge_two_mul_card_sub_one
  have hne : (sumset S.L S.L).card ≠ 2 * S.L.card - 1 := by
    intro heq
    have hzero := hconv heq
    omega
  have hLL : 2 * S.L.card ≤ (sumset S.L S.L).card := by omega
  have hup := S.card_sumset_L_le_conductor_sub_max hq2
  have hmax : S.p S.q ≤ max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) := le_max_left _ _
  have hmaxle : max (S.p S.q) (min S.conductor (2 * S.Ktop + 1)) ≤ S.conductor := by
    have hp : S.p S.q ≤ S.conductor := by
      have h := S.p_q_add_dq
      have hmc : S.mult < S.conductor := S.mult_lt_conductor_of_q_ge_two hq2
      omega
    exact max_le hp (min_le_left _ _)
  have hcp : S.L.card + S.p S.q ≤ S.conductor := by omega
  have hg : S.p S.q ≤ S.genus := by
    have hLg := S.L_card_add_genus_eq_conductor
    omega
  have he : S.p S.q = S.embeddingDim - S.Pleft.card := by
    have h := S.embeddingDim_eq_Pleft_add_pq
    have hnle : S.Pleft.card ≤ S.embeddingDim := by
      rw [h]; omega
    omega
  exact ⟨hLL, hcp, hg, he⟩

/-! ## General equality form -/

/-- **Paper 19 `thm:sumseteqgeneral`**: `|L+L| = |L| + |T|` with
`T=(L+L)∩[c,2c)`, `T ⊆ [c, 2 max L]`, `|L+L| ≤ c + |L| - 3`, and
equality `|L+L| = 3|L| - 3` forces `c ≥ 2|L|`. -/
theorem thm_sumseteqgeneral (S : NS) (hq2 : 2 ≤ S.q) :
    let T := (sumset S.L S.L).filter (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
    (sumset S.L S.L).card = S.L.card + T.card ∧
    T ⊆ Finset.Icc S.conductor (2 * S.maxL) ∧
    (sumset S.L S.L).card ≤ S.L.card + S.conductor - 3 ∧
    ((sumset S.L S.L).card = 3 * S.L.card - 3 → 2 * S.L.card ≤ S.conductor) := by
  intro T
  have hTcard : (sumset S.L S.L).card = S.L.card + T.card :=
    S.card_sumset_L_eq_card_L_add_T
  have hTsub : T ⊆ Finset.Icc S.conductor (2 * S.maxL) := by
    intro x hx
    rw [Finset.mem_filter, mem_sumset] at hx
    rcases hx with ⟨⟨a, ha, b, hb, rfl⟩, hc, _⟩
    have ha' : a ≤ S.maxL := S.le_maxL ha
    have hb' : b ≤ S.maxL := S.le_maxL hb
    rw [Finset.mem_Icc]
    exact ⟨hc, by omega⟩
  have hmaxle : S.maxL + 2 ≤ S.conductor := S.maxL_le_conductor_sub_two
  have hTbound : T.card ≤ S.conductor - 3 := by
    by_cases hc2 : S.conductor ≤ 2 * S.maxL
    · have hle := Finset.card_le_card hTsub
      rw [Nat.card_Icc] at hle
      omega
    · have hlt : 2 * S.maxL < S.conductor := by omega
      have hTempty : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := hTsub hx
        rw [Finset.mem_Icc] at hx'
        omega
      rw [hTempty]
      simp
  have hLL : (sumset S.L S.L).card ≤ S.L.card + S.conductor - 3 := by
    have hc3 : 3 ≤ S.conductor := by
      have hm2 : 2 ≤ S.mult := Paper19M3.mult_ge_two S
      have hmc : S.mult < S.conductor := S.mult_lt_conductor_of_q_ge_two hq2
      omega
    omega
  refine ⟨hTcard, hTsub, hLL, ?_⟩
  intro heq
  omega

end

end Paper19
end NumericalSemigroup
