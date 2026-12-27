import NumericalSemigroup.Paper8Generated
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.Paper7Core

/-!
# Paper 10, `prop:q2`: depth-two truncation counterexamples

The four numerical semigroups in this file are constructed by the existing
`GeneratedData` interface.  Their Apéry tables and all finite invariant
calculations are checked by Lean's kernel, without native decision procedures.

At depth two the conductor truncation can have smaller multiplicity than the
original semigroup.  The paper nevertheless displays the first Apéry level of
the truncation using the *old* multiplicity.  We define that old-modulus
notion explicitly as `aperyAt` and `XlevelAt`; it is not silently identified
with `NS.alpha` when the two multiplicities differ.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10
namespace Q2

open NumericalSemigroup.AperyCertificate

/-- Kernel-certified data for `S₁ = ⟨3,4⟩ ∪ [6,∞)`. -/
def s1Data : Paper8Witnesses.GeneratedData where
  m := 3
  gs := [3, 4]
  C := 6
  wL := [0, 4, 8]
  wF := fun r => [0, 4, 8].getD r 0
  reps := [[], [4], [4, 4]]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- Kernel-certified data for `S₂ = ⟨3,5,7⟩`. -/
def s2Data : Paper8Witnesses.GeneratedData where
  m := 3
  gs := [3, 5, 7]
  C := 5
  wL := [0, 7, 5]
  wF := fun r => [0, 7, 5].getD r 0
  reps := [[], [7], [5]]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- Kernel-certified data for `T₁ = {0} ∪ [3,∞)`. -/
def t1Data : Paper8Witnesses.GeneratedData where
  m := 3
  gs := [3, 4, 5]
  C := 3
  wL := [0, 4, 5]
  wF := fun r => [0, 4, 5].getD r 0
  reps := [[], [4], [5]]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- Kernel-certified data for `T₂ = {0} ∪ [2,∞) = ⟨2,3⟩`. -/
def t2Data : Paper8Witnesses.GeneratedData where
  m := 2
  gs := [2, 3]
  C := 2
  wL := [0, 3]
  wF := fun r => [0, 3].getD r 0
  reps := [[], [3]]
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by intro r hr; rfl
  hgap := by decide

/-- The first depth-two semigroup in the paper. -/
abbrev S1 : NS := s1Data.NS

/-- The second depth-two semigroup in the paper. -/
abbrev S2 : NS := s2Data.NS

/-- The conductor truncation of `S₁` at `6-3 = 3`. -/
abbrev T1 : NS := t1Data.NS

/-- The conductor truncation of `S₂` at `5-3 = 2`. -/
abbrev T2 : NS := t2Data.NS

/-- Every integer at least `5` is a sum of the generators `3,5,7`. -/
lemma inMonoid_three_five_seven_of_five_le (n : ℕ) (hn : 5 ≤ n) :
    InMonoid [3, 5, 7] n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h5 : n = 5
    · subst n
      exact ⟨[5], by simp, by norm_num⟩
    by_cases h6 : n = 6
    · subst n
      exact ⟨[3, 3], by simp, by norm_num⟩
    by_cases h7 : n = 7
    · subst n
      exact ⟨[7], by simp, by norm_num⟩
    have hn8 : 8 ≤ n := by omega
    have hrec : InMonoid [3, 5, 7] (n - 3) := ih (n - 3) (by omega) (by omega)
    have h3 : InMonoid [3, 5, 7] 3 := InMonoid.of_mem (by simp)
    have hadd := InMonoid.add h3 hrec
    have heq : 3 + (n - 3) = n := by omega
    rw [heq] at hadd
    exact hadd

/-- The certified `S₂` is exactly the numerical semigroup `⟨3,5,7⟩`; the tail
used by `ofGenerators` is therefore redundant. -/
lemma s2_carrier_eq_monoid :
    S2.carrier = {n | InMonoid [3, 5, 7] n} := by
  ext n
  change (InMonoid [3, 5, 7] n ∨ 5 ≤ n) ↔ InMonoid [3, 5, 7] n
  constructor
  · rintro (h | h)
    · exact h
    · exact inMonoid_three_five_seven_of_five_le n h
  · intro h
    exact Or.inl h

/-- The multiplicity of `S₁` is `3`. -/
lemma s1_mult : S1.mult = 3 := s1Data.mult

/-- The conductor of `S₁` is `6`. -/
lemma s1_conductor : S1.conductor = 6 := s1Data.conductor

/-- The depth of `S₁` is `2`. -/
lemma s1_q : S1.q = 2 := by rw [s1Data.q]; decide

/-- The conductor remainder of `S₁` is `0`. -/
lemma s1_rho : S1.rho = 0 := by rw [s1Data.rho]; decide

/-- The multiplicity of `S₂` is `3`. -/
lemma s2_mult : S2.mult = 3 := s2Data.mult

/-- The conductor of `S₂` is `5`. -/
lemma s2_conductor : S2.conductor = 5 := s2Data.conductor

/-- The depth of `S₂` is `2`. -/
lemma s2_q : S2.q = 2 := by rw [s2Data.q]; decide

/-- The conductor remainder of `S₂` is `1`. -/
lemma s2_rho : S2.rho = 1 := by rw [s2Data.rho]; decide

/-- The multiplicity of `T₁` is `3`. -/
lemma t1_mult : T1.mult = 3 := t1Data.mult

/-- The conductor of `T₁` is `3`. -/
lemma t1_conductor : T1.conductor = 3 := t1Data.conductor

/-- The depth of `T₁` is `1`. -/
lemma t1_q : T1.q = 1 := by rw [t1Data.q]; decide

/-- The conductor remainder of `T₁` is `0`. -/
lemma t1_rho : T1.rho = 0 := by rw [t1Data.rho]; decide

/-- The multiplicity of `T₂` drops to `2`. -/
lemma t2_mult : T2.mult = 2 := t2Data.mult

/-- The conductor of `T₂` is `2`. -/
lemma t2_conductor : T2.conductor = 2 := t2Data.conductor

/-- The literal depth of `T₂` in `Basic.lean` is `1`. -/
lemma t2_q : T2.q = 1 := by rw [t2Data.q]; decide

/-- The literal remainder of `T₂` is `0`, unlike its old-modulus value `1`. -/
lemma t2_rho : T2.rho = 0 := by rw [t2Data.rho]; decide

/-- Membership in `T₁` is exactly zero or the tail from `3`. -/
lemma t1_mem_iff (n : ℕ) : n ∈ T1 ↔ n = 0 ∨ 3 ≤ n := by
  constructor
  · intro hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · exact Or.inr (t1Data.mem_pos_ge_m hn (Nat.pos_of_ne_zero h0))
  · rintro (rfl | hn)
    · exact T1.zero_mem
    · exact (t1Data.mem_NS).2 (Or.inr hn)

/-- Membership in `T₂` is exactly zero or the tail from `2`. -/
lemma t2_mem_iff (n : ℕ) : n ∈ T2 ↔ n = 0 ∨ 2 ≤ n := by
  constructor
  · intro hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · exact Or.inr (t2Data.mem_pos_ge_m hn (Nat.pos_of_ne_zero h0))
  · rintro (rfl | hn)
    · exact T2.zero_mem
    · exact (t2Data.mem_NS).2 (Or.inr hn)

/-- `T₁` has exactly the carrier of the general conductor truncation of `S₁`. -/
lemma t1_carrier_eq_truncCarrier : T1.carrier = GeneralTruncation.truncCarrier S1 := by
  ext n
  change (n ∈ T1 ↔ n ∈ GeneralTruncation.truncCarrier S1)
  rw [t1_mem_iff, GeneralTruncation.mem_truncCarrier_iff, s1_conductor, s1_mult]
  norm_num only [Nat.reduceSub]
  constructor
  · rintro (rfl | hn)
    · exact Or.inl ⟨by norm_num, S1.zero_mem⟩
    · exact Or.inr hn
  · rintro (⟨hn, hmem⟩ | hn)
    · by_cases h0 : n = 0
      · exact Or.inl h0
      · have hge := s1Data.mem_pos_ge_m hmem (Nat.pos_of_ne_zero h0)
        change 3 ≤ n at hge
        omega
    · exact Or.inr hn

/-- `T₂` has exactly the carrier of the general conductor truncation of `S₂`. -/
lemma t2_carrier_eq_truncCarrier : T2.carrier = GeneralTruncation.truncCarrier S2 := by
  ext n
  change (n ∈ T2 ↔ n ∈ GeneralTruncation.truncCarrier S2)
  rw [t2_mem_iff, GeneralTruncation.mem_truncCarrier_iff, s2_conductor, s2_mult]
  norm_num only [Nat.reduceSub]
  constructor
  · rintro (rfl | hn)
    · exact Or.inl ⟨by norm_num, S2.zero_mem⟩
    · exact Or.inr hn
  · rintro (⟨hn, hmem⟩ | hn)
    · by_cases h0 : n = 0
      · exact Or.inl h0
      · have hge := s2Data.mem_pos_ge_m hmem (Nat.pos_of_ne_zero h0)
        change 3 ≤ n at hge
        omega
    · exact Or.inr hn

/-- The left part of `S₁` has three elements. -/
lemma s1_L_card : S1.L.card = 3 := by rw [s1Data.L_card]; decide

/-- The top decomposable interval of `S₁` has three elements. -/
lemma s1_dq : S1.dq = 3 := by rw [s1Data.dq_count]; decide

/-- The left part of `S₂` has two elements. -/
lemma s2_L_card : S2.L.card = 2 := by rw [s2Data.L_card]; decide

/-- The top decomposable interval of `S₂` has one element. -/
lemma s2_dq : S2.dq = 1 := by rw [s2Data.dq_count]; decide

/-- The left part of `T₁` is the singleton `{0}`. -/
lemma t1_L_card : T1.L.card = 1 := by rw [t1Data.L_card]; decide

/-- The left part of `T₂` is the singleton `{0}`. -/
lemma t2_L_card : T2.L.card = 1 := by rw [t2Data.L_card]; decide

/-- The zeroth Apéry level of `S₁` is a singleton. -/
lemma s1_alpha_zero : S1.alpha 0 = 1 :=
  N2Assembly.alpha_zero_NS S1 (by rw [s1_q]; decide)

/-- The first Apéry level of `S₁` is a singleton. -/
lemma s1_alpha_one : S1.alpha 1 = 1 := by
  rw [AperyCertificate.alpha_eq_table s1Data.apery]
  simp only [s1_q, s1_mult, s1_rho, NS.inLevel]
  decide

/-- The top decomposable Apéry count of `S₁` is `1`. -/
lemma s1_alpha_two : S1.alpha 2 = 1 := by
  have h := N2Assembly.dq_eq_sum_alpha S1 (by rw [s1_q])
  rw [s1_q] at h
  norm_num [Finset.sum_range_succ, s1_alpha_zero, s1_alpha_one, s1_dq] at h
  omega

/-- The zeroth Apéry level of `S₂` is a singleton. -/
lemma s2_alpha_zero : S2.alpha 0 = 1 :=
  N2Assembly.alpha_zero_NS S2 (by rw [s2_q]; decide)

/-- The first Apéry level of `S₂` is empty. -/
lemma s2_alpha_one : S2.alpha 1 = 0 := by
  rw [AperyCertificate.alpha_eq_table s2Data.apery]
  simp only [s2_q, s2_mult, s2_rho, NS.inLevel]
  decide

/-- The top decomposable Apéry count of `S₂` is `0`. -/
lemma s2_alpha_two : S2.alpha 2 = 0 := by
  have h := N2Assembly.dq_eq_sum_alpha S2 (by rw [s2_q])
  rw [s2_q] at h
  norm_num [Finset.sum_range_succ, s2_alpha_zero, s2_alpha_one, s2_dq] at h
  omega

/-- At depth two, the left primitives are exactly the primitives in level one. -/
lemma Pleft_eq_Plevel_one_of_q_two (S : NS) (hq : S.q = 2) :
    S.Pleft = S.Plevel 1 := by
  classical
  ext x
  rw [S.mem_Pleft, S.mem_Plevel]
  have hc : S.conductor = 2 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  constructor
  · rintro ⟨hxP, hxc⟩
    have hxprim := (S.mem_primitives).1 hxP
    have hlow : 1 * S.mult - S.rho ≤ x := by
      simp only [one_mul]
      exact le_trans (Nat.sub_le _ _) (S.mult_le hxprim.1 hxprim.2.1)
    have hup : x < 2 * S.mult - S.rho := by rwa [hc] at hxc
    exact ⟨hxprim.1, ⟨hlow, by simpa using hup⟩, hxP⟩
  · rintro ⟨hxS, hxlev, hxP⟩
    refine ⟨hxP, ?_⟩
    have hup : x < 2 * S.mult - S.rho := by simpa using hxlev.2
    rwa [hc]

/-- At depth one there are no primitives strictly below the conductor. -/
lemma Pleft_card_eq_zero_of_q_one (S : NS) (hq : S.q = 1) :
    S.Pleft.card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx' := (S.mem_Pleft).1 hx
  have hp := (S.mem_primitives).1 hx'.1
  have hm := S.mult_le hp.1 hp.2.1
  have hc := S.conductor_le_q_mul
  rw [hq, one_mul] at hc
  have hxc := hx'.2
  omega

/-- The first left profile entry of `S₁` is `2`. -/
lemma s1_p_one : S1.p 1 = 2 := by
  have h := GeneralProfileBands.p_one_eq_alpha_one_add_one S1 (by rw [s1_q])
  rw [s1_alpha_one] at h
  omega

/-- The last profile entry of `S₁` is `0`. -/
lemma s1_p_two : S1.p 2 = 0 := by
  have h := S1.p_q_add_dq
  rw [s1_q, s1_dq, s1_mult] at h
  omega

/-- The first left profile entry of `S₂` is `1`. -/
lemma s2_p_one : S2.p 1 = 1 := by
  have h := GeneralProfileBands.p_one_eq_alpha_one_add_one S2 (by rw [s2_q])
  rw [s2_alpha_one] at h
  omega

/-- The last profile entry of `S₂` is `2`. -/
lemma s2_p_two : S2.p 2 = 2 := by
  have h := S2.p_q_add_dq
  rw [s2_q, s2_dq, s2_mult] at h
  omega

/-- The top decomposable interval of `T₁` is empty. -/
lemma t1_dq : T1.dq = 0 := by rw [t1Data.dq_count]; decide

/-- The top decomposable interval of `T₂` is empty. -/
lemma t2_dq : T2.dq = 0 := by rw [t2Data.dq_count]; decide

/-- The only profile entry of `T₁` is `3`. -/
lemma t1_p_one : T1.p 1 = 3 := by
  have h := T1.p_q_add_dq
  rw [t1_q, t1_dq, t1_mult] at h
  omega

/-- The only profile entry of `T₂` is `2`. -/
lemma t2_p_one : T2.p 1 = 2 := by
  have h := T2.p_q_add_dq
  rw [t2_q, t2_dq, t2_mult] at h
  omega

/-- `S₁` has two left primitives below its conductor, namely `3` and `4`. -/
lemma s1_Pleft_card : S1.Pleft.card = 2 := by
  rw [Pleft_eq_Plevel_one_of_q_two S1 s1_q]
  exact s1_p_one

/-- `S₂` has one left primitive below its conductor, namely `3`. -/
lemma s2_Pleft_card : S2.Pleft.card = 1 := by
  rw [Pleft_eq_Plevel_one_of_q_two S2 s2_q]
  exact s2_p_one

/-- `T₁` has no primitive strictly below its conductor. -/
lemma t1_Pleft_card : T1.Pleft.card = 0 :=
  Pleft_card_eq_zero_of_q_one T1 t1_q

/-- `T₂` has no primitive strictly below its conductor. -/
lemma t2_Pleft_card : T2.Pleft.card = 0 :=
  Pleft_card_eq_zero_of_q_one T2 t2_q

/-- The embedding dimension of `S₁` is `2`. -/
lemma s1_embeddingDim : S1.embeddingDim = 2 := by
  rw [S1.embeddingDim_eq_Pleft_add_pq, s1_q, s1_Pleft_card, s1_p_two]

/-- The embedding dimension of `S₂` is `3`. -/
lemma s2_embeddingDim : S2.embeddingDim = 3 := by
  rw [S2.embeddingDim_eq_Pleft_add_pq, s2_q, s2_Pleft_card, s2_p_two]

/-- The embedding dimension of `T₁` is `3`. -/
lemma t1_embeddingDim : T1.embeddingDim = 3 := by
  rw [T1.embeddingDim_eq_Pleft_add_pq, t1_q, t1_Pleft_card, t1_p_one]

/-- The embedding dimension of `T₂` is `2`. -/
lemma t2_embeddingDim : T2.embeddingDim = 2 := by
  rw [T2.embeddingDim_eq_Pleft_add_pq, t2_q, t2_Pleft_card, t2_p_one]

/-- The Apéry level sum of `S₁` is `2`. -/
lemma s1_H : Paper7.H S1 = 2 := by
  unfold Paper7.H
  rw [s1_q]
  norm_num [Finset.sum_range_succ, s1_alpha_zero, s1_alpha_one]

/-- The Apéry level sum of `S₂` is `1`. -/
lemma s2_H : Paper7.H S2 = 1 := by
  unfold Paper7.H
  rw [s2_q]
  norm_num [Finset.sum_range_succ, s2_alpha_zero, s2_alpha_one]

/-- The Wilf number of `S₁` is `0`. -/
lemma s1_W : S1.W = 0 := by
  unfold NS.W
  rw [s1_embeddingDim, s1_L_card, s1_conductor]
  decide

/-- The Wilf number of `S₂` is `1`. -/
lemma s2_W : S2.W = 1 := by
  unfold NS.W
  rw [s2_embeddingDim, s2_L_card, s2_conductor]
  decide

/-- The Wilf number of `T₁` is `0`. -/
lemma t1_W : T1.W = 0 := by
  unfold NS.W
  rw [t1_embeddingDim, t1_L_card, t1_conductor]
  decide

/-- The Wilf number of `T₂` is `0`. -/
lemma t2_W : T2.W = 0 := by
  unfold NS.W
  rw [t2_embeddingDim, t2_L_card, t2_conductor]
  decide


/-- Apéry membership with respect to an explicitly supplied modulus. -/
def IsAperyAt (S : NS) (m x : ℕ) : Prop :=
  x ∈ S ∧ (x < m ∨ x - m ∉ S)

/-- Every Apéry element at any fixed modulus lies below `conductor + modulus`. -/
lemma aperyAt_lt_conductor_add {S : NS} {m x : ℕ} (hx : IsAperyAt S m x) :
    x < S.conductor + m := by
  by_contra hge
  have hge' : S.conductor + m ≤ x := Nat.le_of_not_gt hge
  have hxm_ge : S.conductor ≤ x - m :=
    Nat.le_sub_of_add_le' (by rw [Nat.add_comm]; exact hge')
  have hxm_mem : x - m ∈ S := S.mem_of_conductor_le hxm_ge
  rcases hx.2 with hlt | hnot
  · have hbad : S.conductor + m < m := Nat.lt_of_le_of_lt hge' hlt
    exact (Nat.not_lt_of_ge (Nat.le_add_left m S.conductor)) hbad
  · exact hnot hxm_mem

/-- The finite Apéry set computed with an explicitly supplied modulus. -/
noncomputable def aperyAt (S : NS) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (S.conductor + m)).filter (fun x => IsAperyAt S m x)

/-- Membership in `aperyAt` is exactly the displayed old-modulus condition. -/
lemma mem_aperyAt {S : NS} {m x : ℕ} :
    x ∈ aperyAt S m ↔ IsAperyAt S m x := by
  classical
  unfold aperyAt
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (aperyAt_lt_conductor_add h), h⟩

/-- The Eliahou interval `Iⱼ` with explicitly supplied `m` and `ρ`. -/
def InLevelAt (m rho j n : ℕ) : Prop :=
  j * m - rho ≤ n ∧ n < (j + 1) * m - rho

/-- Apéry level `j` with explicitly supplied `m` and `ρ`. -/
noncomputable def XlevelAt (S : NS) (m rho j : ℕ) : Finset ℕ := by
  classical
  exact (aperyAt S m).filter (fun x => InLevelAt m rho j x)

/-- Membership in an old-modulus Apéry level. -/
lemma mem_XlevelAt {S : NS} {m rho j x : ℕ} :
    x ∈ XlevelAt S m rho j ↔ x ∈ aperyAt S m ∧ InLevelAt m rho j x := by
  classical
  unfold XlevelAt
  exact Finset.mem_filter

/-- The old-modulus Apéry set of `T₁` is `{0,4,5}`. -/
lemma t1_aperyAt_three : aperyAt T1 3 = {0, 4, 5} := by
  classical
  ext x
  rw [mem_aperyAt]
  constructor
  · intro hx
    have hlt := aperyAt_lt_conductor_add hx
    rw [t1_conductor] at hlt
    norm_num at hlt
    interval_cases x <;> simp_all [IsAperyAt, t1_mem_iff]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      norm_num [IsAperyAt, t1_mem_iff]

/-- The old-modulus Apéry set of `T₂` is `{0,4,2}`, exactly as in the paper. -/
lemma t2_aperyAt_three : aperyAt T2 3 = {0, 4, 2} := by
  classical
  ext x
  rw [mem_aperyAt]
  constructor
  · intro hx
    have hlt := aperyAt_lt_conductor_add hx
    rw [t2_conductor] at hlt
    norm_num at hlt
    interval_cases x <;> simp_all [IsAperyAt, t2_mem_iff]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      norm_num [IsAperyAt, t2_mem_iff]

/-- The first old-modulus Apéry level of `T₁` is `{4,5}`. -/
lemma t1_old_X_one : XlevelAt T1 3 0 1 = {4, 5} := by
  classical
  unfold XlevelAt
  rw [t1_aperyAt_three]
  ext x
  simp [InLevelAt]
  omega

/-- The first old-modulus Apéry level of `T₂` is `{2,4}`. -/
lemma t2_old_X_one : XlevelAt T2 3 1 1 = {2, 4} := by
  classical
  unfold XlevelAt
  rw [t2_aperyAt_three]
  ext x
  simp [InLevelAt]
  omega

/-- The paper's old-modulus `α₁(T₁)` value is `2`. -/
lemma t1_old_level_one_card : (XlevelAt T1 3 0 1).card = 2 := by
  rw [t1_old_X_one]
  decide

/-- The paper's old-modulus `α₁(T₂)` value is `2`. -/
lemma t2_old_level_one_card : (XlevelAt T2 3 1 1).card = 2 := by
  rw [t2_old_X_one]
  decide

/-- Every decomposable top Apéry element lies in the top decomposable interval. -/
lemma XqMinusP_subset_Dq (S : NS) : S.XqMinusP ⊆ S.Dq := by
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  have hxX := (S.mem_Xlevel).1 hx'.1
  apply (S.mem_Dq).2
  exact ⟨((S.mem_apery).1 hxX.1).1, hxX.2, hx'.2⟩

/-- If the top decomposable interval is empty, the literal top `alpha` is zero. -/
lemma alpha_q_eq_zero_of_dq_eq_zero (S : NS) (hdq : S.dq = 0) :
    S.alpha S.q = 0 := by
  have hD : S.Dq = ∅ := Finset.card_eq_zero.mp hdq
  have hX : S.XqMinusP = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxD := XqMinusP_subset_Dq S hx
    rw [hD] at hxD
    simp at hxD
  simp [NS.alpha, hX]

/-- With the literal `Basic.lean` convention, `T₁.alpha 1` is `0`, not `2`. -/
lemma t1_alpha_one_literal : T1.alpha 1 = 0 := by
  have h := alpha_q_eq_zero_of_dq_eq_zero T1 t1_dq
  rwa [t1_q] at h

/-- With the literal `Basic.lean` convention, `T₂.alpha 1` is `0`, not `2`. -/
lemma t2_alpha_one_literal : T2.alpha 1 = 0 := by
  have h := alpha_q_eq_zero_of_dq_eq_zero T2 t2_dq
  rwa [t2_q] at h

/-- First refutation: `α₁(T₁) = 2 ≠ -1 = α₁(S₁)-p₁(S₁)` in the paper's
old-modulus reading of the left-hand side. -/
theorem alpha_identity_fails_S1 :
    ((XlevelAt T1 S1.mult S1.rho 1).card : ℤ) ≠
      (S1.alpha 1 : ℤ) - (S1.p 1 : ℤ) := by
  rw [s1_mult, s1_rho, t1_old_level_one_card, s1_alpha_one, s1_p_one]
  decide

/-- The same `α₁` identity also fails for `S₂`, with `2 ≠ -1`; this is the
additional displayed refutation in the paper's proof. -/
theorem alpha_identity_also_fails_S2 :
    ((XlevelAt T2 S2.mult S2.rho 1).card : ℤ) ≠
      (S2.alpha 1 : ℤ) - (S2.p 1 : ℤ) := by
  rw [s2_mult, s2_rho, t2_old_level_one_card, s2_alpha_one, s2_p_one]
  decide

/-- Second refutation: `e(T₂) = 2 ≠ 3 = e(S₂)+α₂(S₂)`. -/
theorem embedding_identity_fails_S2 :
    T2.embeddingDim ≠ S2.embeddingDim + S2.alpha 2 := by
  rw [t2_embeddingDim, s2_embeddingDim, s2_alpha_two]
  decide

/-- Third refutation: `p₁(T₂) = 2 ≠ 3 = p₁(S₂)+p₂(S₂)+α₂(S₂)`. -/
theorem profile_identity_fails_S2 :
    T2.p 1 ≠ S2.p 1 + S2.p 2 + S2.alpha 2 := by
  rw [t2_p_one, s2_p_one, s2_p_two, s2_alpha_two]
  decide

/-- Fourth refutation: the Wilf difference is `1`, while the depth-at-least-three
truncation formula predicts `0` for `S₂`. -/
theorem wilf_identity_fails_S2 :
    S2.W - T2.W ≠
      (S2.embeddingDim : ℤ) * (Paper7.H S2 : ℤ) - (S2.mult : ℤ) -
        (S2.alpha 2 : ℤ) * (T2.L.card : ℤ) := by
  rw [s2_W, t2_W, s2_embeddingDim, s2_H, s2_mult, s2_alpha_two, t2_L_card]
  decide

/-- The other three truncation identities do hold for `S₁`, as stated in the
paper; this isolates the failure there to the `α₁` identity. -/
theorem s1_companion_identities :
    T1.embeddingDim = S1.embeddingDim + S1.alpha 2 ∧
    T1.p 1 = S1.p 1 + S1.p 2 + S1.alpha 2 ∧
    S1.W - T1.W =
      (S1.embeddingDim : ℤ) * (Paper7.H S1 : ℤ) - (S1.mult : ℤ) -
        (S1.alpha 2 : ℤ) * (T1.L.card : ℤ) := by
  rw [t1_embeddingDim, s1_embeddingDim, s1_alpha_two,
    t1_p_one, s1_p_one, s1_p_two, s1_W, t1_W, s1_H, s1_mult, t1_L_card]
  decide

/-- **Paper 10, `prop:q2`.** The four truncation identities used at depth at
least three fail at depth two.  The first statement uses the paper's explicitly
displayed old-modulus Apéry level; the other three are ordinary `NS` invariants. -/
theorem prop_q2 :
    (((XlevelAt T1 S1.mult S1.rho 1).card : ℤ) ≠
      (S1.alpha 1 : ℤ) - (S1.p 1 : ℤ)) ∧
    T2.embeddingDim ≠ S2.embeddingDim + S2.alpha 2 ∧
    T2.p 1 ≠ S2.p 1 + S2.p 2 + S2.alpha 2 ∧
    S2.W - T2.W ≠
      (S2.embeddingDim : ℤ) * (Paper7.H S2 : ℤ) - (S2.mult : ℤ) -
        (S2.alpha 2 : ℤ) * (T2.L.card : ℤ) :=
  ⟨alpha_identity_fails_S1, embedding_identity_fails_S2,
    profile_identity_fails_S2, wilf_identity_fails_S2⟩


end Q2
end Paper10
end NumericalSemigroup
