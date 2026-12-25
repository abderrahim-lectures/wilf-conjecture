import NumericalSemigroup.Paper30KunzInvariants

/-!
# Paper 30: lower-bound wall witnesses (Proposition `prop:lower-bound-walls`)

Five explicit numerical semigroups, given by their Kunz codes, violate the
candidate lower bounds on the embedding dimension.  All invariants are
computed exactly from the Kunz bridge.
-/

open NumericalSemigroup
open NumericalSemigroup.Paper30Census
open NumericalSemigroup.Paper30Walls

namespace NumericalSemigroup.Paper30Walls

set_option linter.unusedSimpArgs false

/-! ## Generic bridge ingredients -/

lemma kunz_of_validKunz (m : Nat) (k : List Nat) (h : validKunz m k = true) :
    IsKunzList m k :=
  ((validKunz_eq_true_iff m k).1 h).1

/-- Semantic invariants of `S = nsOfCode m k hk` expressed via `rowOf m k`. -/
lemma rowOf_ns_spec (m : Nat) (k : List Nat) (hk : IsKunzList m k) :
    let r := rowOf m k
    let S := nsOfCode m k hk
    S.mult = r.m ∧ S.conductor = r.c ∧ S.q = r.q ∧ S.rho = r.rho ∧
    S.embeddingDim = r.e ∧ S.Pleft.card = r.n ∧ S.L.card = r.ell ∧
    S.dq = r.dq ∧ S.p S.q = r.pq ∧ S.W = r.W ∧ S.W0 = r.W0 := by
  let r := rowOf m k
  let S := nsOfCode m k hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change S.mult = m
    exact nsOfCode_mult m k hk
  · exact (rowOf_c_eq_nsOfCode m k hk).symm
  · exact (rowOf_q_eq m k hk).symm
  · exact (rowOf_rho_eq m k hk).symm
  · exact (rowOf_e_eq m k hk).symm
  · exact (rowOf_n_eq m k hk).symm
  · exact (rowOf_ell_eq m k hk).symm
  · exact (rowOf_dq_eq m k hk).symm
  · exact (rowOf_pq_eq m k hk).symm
  · exact (rowOf_W_eq m k hk).symm
  · exact (rowOf_W0_eq m k hk).symm

/-! ## Witness (i): `S = ⟨3,4⟩`, gaps `{1,2,5}`, Kunz code `[1,2]` -/

def codeLB1 : List Nat := [1, 2]
lemma codeLB1_valid : validKunz 3 codeLB1 = true := by decide
lemma codeLB1_kunz : IsKunzList 3 codeLB1 := kunz_of_validKunz 3 codeLB1 codeLB1_valid
noncomputable def SLB1 : NS := nsOfCode 3 codeLB1 codeLB1_kunz

lemma rowOf_LB1_spec :
    rowOf 3 codeLB1 =
      ({ m := 3, c := 6, q := 2, rho := 0, e := 2, n := 2, ell := 3,
         dq := 3, pq := 0, W := 0, W0 := 0 } : Row) := by decide

lemma SLB1_spec :
    SLB1.mult = 3 ∧ SLB1.conductor = 6 ∧ SLB1.q = 2 ∧ SLB1.rho = 0 ∧
    SLB1.embeddingDim = 2 ∧ SLB1.Pleft.card = 2 ∧ SLB1.L.card = 3 ∧
    SLB1.dq = 3 ∧ SLB1.p SLB1.q = 0 ∧ SLB1.W = 0 ∧ SLB1.W0 = 0 := by
  have h := rowOf_ns_spec 3 codeLB1 codeLB1_kunz
  simp only [SLB1, rowOf_LB1_spec] at h
  exact h

theorem lower_bound_wall_i :
    SLB1.embeddingDim < (SLB1.Pleft.card - 1) * SLB1.dq := by
  rcases SLB1_spec with ⟨_, _, _, _, he, hn, _, hdq, _, _, _⟩
  rw [he, hn, hdq]; norm_num

/-! ## Witness (ii): gaps `{1,2,3,4,7,8,9,13,14,19}`, Kunz code `[1,2,3,4]` -/

def codeLB2 : List Nat := [1, 2, 3, 4]
lemma codeLB2_valid : validKunz 5 codeLB2 = true := by decide
lemma codeLB2_kunz : IsKunzList 5 codeLB2 := kunz_of_validKunz 5 codeLB2 codeLB2_valid
noncomputable def SLB2 : NS := nsOfCode 5 codeLB2 codeLB2_kunz

lemma rowOf_LB2_spec :
    rowOf 5 codeLB2 =
      ({ m := 5, c := 20, q := 4, rho := 0, e := 2, n := 2, ell := 10,
         dq := 5, pq := 0, W := 0, W0 := 0 } : Row) := by decide

lemma SLB2_spec :
    SLB2.mult = 5 ∧ SLB2.conductor = 20 ∧ SLB2.q = 4 ∧ SLB2.rho = 0 ∧
    SLB2.embeddingDim = 2 ∧ SLB2.Pleft.card = 2 ∧ SLB2.L.card = 10 ∧
    SLB2.dq = 5 ∧ SLB2.p SLB2.q = 0 ∧ SLB2.W = 0 ∧ SLB2.W0 = 0 := by
  have h := rowOf_ns_spec 5 codeLB2 codeLB2_kunz
  simp only [SLB2, rowOf_LB2_spec] at h
  exact h

theorem lower_bound_wall_ii :
    2 * SLB2.embeddingDim < SLB2.dq := by
  rcases SLB2_spec with ⟨_, _, _, _, he, _, _, hdq, _, _, _⟩
  rw [he, hdq]; norm_num

/-! ## Witness (iii): gaps `{1,2,3,4,7,9}`, Kunz code `[1,2,1,2]` -/

def codeLB3 : List Nat := [1, 2, 1, 2]
lemma codeLB3_valid : validKunz 5 codeLB3 = true := by decide
lemma codeLB3_kunz : IsKunzList 5 codeLB3 := kunz_of_validKunz 5 codeLB3 codeLB3_valid
noncomputable def SLB3 : NS := nsOfCode 5 codeLB3 codeLB3_kunz

lemma rowOf_LB3_spec :
    rowOf 5 codeLB3 =
      ({ m := 5, c := 10, q := 2, rho := 0, e := 3, n := 3, ell := 4,
         dq := 5, pq := 0, W := 2, W0 := 2 } : Row) := by decide

lemma SLB3_spec :
    SLB3.mult = 5 ∧ SLB3.conductor = 10 ∧ SLB3.q = 2 ∧ SLB3.rho = 0 ∧
    SLB3.embeddingDim = 3 ∧ SLB3.Pleft.card = 3 ∧ SLB3.L.card = 4 ∧
    SLB3.dq = 5 ∧ SLB3.p SLB3.q = 0 ∧ SLB3.W = 2 ∧ SLB3.W0 = 2 := by
  have h := rowOf_ns_spec 5 codeLB3 codeLB3_kunz
  simp only [SLB3, rowOf_LB3_spec] at h
  exact h

theorem lower_bound_wall_iii :
    SLB3.embeddingDim * SLB3.L.card < SLB3.Pleft.card * SLB3.dq := by
  rcases SLB3_spec with ⟨_, _, _, _, he, hn, hell, hdq, _, _, _⟩
  rw [he, hn, hell, hdq]; norm_num

/-! ## Witness (iv): gaps `{1,2,3,4,5,6,9,11,13}`, Kunz code `[1,2,1,2,1,2]` -/

def codeLB4 : List Nat := [1, 2, 1, 2, 1, 2]
lemma codeLB4_valid : validKunz 7 codeLB4 = true := by decide
lemma codeLB4_kunz : IsKunzList 7 codeLB4 := kunz_of_validKunz 7 codeLB4 codeLB4_valid
noncomputable def SLB4 : NS := nsOfCode 7 codeLB4 codeLB4_kunz

lemma rowOf_LB4_spec :
    rowOf 7 codeLB4 =
      ({ m := 7, c := 14, q := 2, rho := 0, e := 4, n := 4, ell := 5,
         dq := 7, pq := 0, W := 6, W0 := 6 } : Row) := by decide

lemma SLB4_spec :
    SLB4.mult = 7 ∧ SLB4.conductor = 14 ∧ SLB4.q = 2 ∧ SLB4.rho = 0 ∧
    SLB4.embeddingDim = 4 ∧ SLB4.Pleft.card = 4 ∧ SLB4.L.card = 5 ∧
    SLB4.dq = 7 ∧ SLB4.p SLB4.q = 0 ∧ SLB4.W = 6 ∧ SLB4.W0 = 6 := by
  have h := rowOf_ns_spec 7 codeLB4 codeLB4_kunz
  simp only [SLB4, rowOf_LB4_spec] at h
  exact h

theorem lower_bound_wall_iv :
    SLB4.embeddingDim * SLB4.L.card < (SLB4.Pleft.card - 1) * SLB4.dq := by
  rcases SLB4_spec with ⟨_, _, _, _, he, hn, hell, hdq, _, _, _⟩
  rw [he, hn, hell, hdq]; norm_num

/-! ## Witness (v): `⟨13,14,16,18,19⟩ ∪ [26,∞)`, Kunz code
`[1,2,1,2,1,1,2,2,2,2,2,2]` (genus 20, outside the genus ≤ 13 census) -/

def codeLB5 : List Nat := [1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2]

lemma codeLB5_kunz : IsKunzList 13 codeLB5 := by
  refine ⟨by norm_num, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < 12 := by simpa [codeLB5] using hi
    interval_cases i <;> decide
  · intro i j hi hj hij
    have hi' : i < 12 := by simpa [codeLB5] using hi
    have hj' : j < 12 := by simpa [codeLB5] using hj
    interval_cases i <;> interval_cases j <;> simp_all [nthDef, codeLB5]
  · intro i j hi hj hij
    have hi' : i < 12 := by simpa [codeLB5] using hi
    have hj' : j < 12 := by simpa [codeLB5] using hj
    interval_cases i <;> interval_cases j <;> simp_all [nthDef, codeLB5]

noncomputable def SLB5 : NS := nsOfCode 13 codeLB5 codeLB5_kunz

lemma rowOf_LB5_spec :
    rowOf 13 codeLB5 =
      ({ m := 13, c := 26, q := 2, rho := 0, e := 5, n := 5, ell := 6,
         dq := 13, pq := 0, W := 4, W0 := 4 } : Row) := by decide

lemma SLB5_spec :
    SLB5.mult = 13 ∧ SLB5.conductor = 26 ∧ SLB5.q = 2 ∧ SLB5.rho = 0 ∧
    SLB5.embeddingDim = 5 ∧ SLB5.Pleft.card = 5 ∧ SLB5.L.card = 6 ∧
    SLB5.dq = 13 ∧ SLB5.p SLB5.q = 0 ∧ SLB5.W = 4 ∧ SLB5.W0 = 4 := by
  have h := rowOf_ns_spec 13 codeLB5 codeLB5_kunz
  simp only [SLB5, rowOf_LB5_spec] at h
  exact h

theorem lower_bound_wall_v :
    2 * SLB5.embeddingDim * SLB5.L.card < SLB5.Pleft.card * SLB5.dq := by
  rcases SLB5_spec with ⟨_, _, _, _, he, hn, hell, hdq, _, _, _⟩
  rw [he, hn, hell, hdq]; norm_num

/-! ## Packaged statement -/

structure LowerBoundWitness where
  S : NS
  m : Nat
  q : Nat
  e : Nat
  n : Nat
  ell : Nat
  dq : Nat
  invariant_m : S.mult = m
  invariant_q : S.q = q
  invariant_e : S.embeddingDim = e
  invariant_n : S.Pleft.card = n
  invariant_ell : S.L.card = ell
  invariant_dq : S.dq = dq

theorem lower_bound_wall_i_fails :
    ∃ S : NS, S.embeddingDim < (S.Pleft.card - 1) * S.dq :=
  ⟨SLB1, lower_bound_wall_i⟩

theorem lower_bound_wall_ii_fails :
    ∃ S : NS, 2 * S.embeddingDim < S.dq :=
  ⟨SLB2, lower_bound_wall_ii⟩

theorem lower_bound_wall_iii_fails :
    ∃ S : NS, S.embeddingDim * S.L.card < S.Pleft.card * S.dq :=
  ⟨SLB3, lower_bound_wall_iii⟩

theorem lower_bound_wall_iv_fails :
    ∃ S : NS, S.embeddingDim * S.L.card < (S.Pleft.card - 1) * S.dq :=
  ⟨SLB4, lower_bound_wall_iv⟩

theorem lower_bound_wall_v_fails :
    ∃ S : NS, 2 * S.embeddingDim * S.L.card < S.Pleft.card * S.dq :=
  ⟨SLB5, lower_bound_wall_v⟩

theorem lower_bound_walls :
    (∃ S : NS, S.embeddingDim < (S.Pleft.card - 1) * S.dq) ∧
    (∃ S : NS, 2 * S.embeddingDim < S.dq) ∧
    (∃ S : NS, S.embeddingDim * S.L.card < S.Pleft.card * S.dq) ∧
    (∃ S : NS, S.embeddingDim * S.L.card < (S.Pleft.card - 1) * S.dq) ∧
    (∃ S : NS, 2 * S.embeddingDim * S.L.card < S.Pleft.card * S.dq) :=
  ⟨lower_bound_wall_i_fails, lower_bound_wall_ii_fails,
   lower_bound_wall_iii_fails, lower_bound_wall_iv_fails,
   lower_bound_wall_v_fails⟩

end NumericalSemigroup.Paper30Walls

/-! ## Explicit gap sets -/

lemma SLB1_gaps : SLB1.gapsFinset = {1, 2, 5} := by
  ext n
  rw [NS.mem_gapsFinset]
  have hc : SLB1.conductor = 6 := by
    rcases SLB1_spec with ⟨_, hc, _⟩; exact hc
  by_cases hbig : 6 ≤ n
  · have hmem : n ∈ SLB1 := SLB1.mem_of_conductor_le (by omega)
    have hnG : n ∉ ({1, 2, 5} : Finset Nat) := by simp; omega
    simp [hmem, hnG]
  · have hn : n < 6 := by omega
    have hmemS : n ∈ SLB1 ↔ Xget 3 codeLB1 (n % 3) ≤ n :=
      mem_nsOfCode 3 codeLB1 codeLB1_kunz n
    rw [hmemS]
    interval_cases n <;> decide

lemma SLB2_gaps :
    SLB2.gapsFinset = {1, 2, 3, 4, 7, 8, 9, 13, 14, 19} := by
  ext n
  rw [NS.mem_gapsFinset]
  have hc : SLB2.conductor = 20 := by
    rcases SLB2_spec with ⟨_, hc, _⟩; exact hc
  by_cases hbig : 20 ≤ n
  · have hmem : n ∈ SLB2 := SLB2.mem_of_conductor_le (by omega)
    have hnG : n ∉ ({1, 2, 3, 4, 7, 8, 9, 13, 14, 19} : Finset Nat) := by simp; omega
    simp [hmem, hnG]
  · have hn : n < 20 := by omega
    have hmemS : n ∈ SLB2 ↔ Xget 5 codeLB2 (n % 5) ≤ n :=
      mem_nsOfCode 5 codeLB2 codeLB2_kunz n
    rw [hmemS]
    interval_cases n <;> decide

lemma SLB3_gaps : SLB3.gapsFinset = {1, 2, 3, 4, 7, 9} := by
  ext n
  rw [NS.mem_gapsFinset]
  have hc : SLB3.conductor = 10 := by
    rcases SLB3_spec with ⟨_, hc, _⟩; exact hc
  by_cases hbig : 10 ≤ n
  · have hmem : n ∈ SLB3 := SLB3.mem_of_conductor_le (by omega)
    have hnG : n ∉ ({1, 2, 3, 4, 7, 9} : Finset Nat) := by simp; omega
    simp [hmem, hnG]
  · have hn : n < 10 := by omega
    have hmemS : n ∈ SLB3 ↔ Xget 5 codeLB3 (n % 5) ≤ n :=
      mem_nsOfCode 5 codeLB3 codeLB3_kunz n
    rw [hmemS]
    interval_cases n <;> decide

lemma SLB4_gaps : SLB4.gapsFinset = {1, 2, 3, 4, 5, 6, 9, 11, 13} := by
  ext n
  rw [NS.mem_gapsFinset]
  have hc : SLB4.conductor = 14 := by
    rcases SLB4_spec with ⟨_, hc, _⟩; exact hc
  by_cases hbig : 14 ≤ n
  · have hmem : n ∈ SLB4 := SLB4.mem_of_conductor_le (by omega)
    have hnG : n ∉ ({1, 2, 3, 4, 5, 6, 9, 11, 13} : Finset Nat) := by simp; omega
    simp [hmem, hnG]
  · have hn : n < 14 := by omega
    have hmemS : n ∈ SLB4 ↔ Xget 7 codeLB4 (n % 7) ≤ n :=
      mem_nsOfCode 7 codeLB4 codeLB4_kunz n
    rw [hmemS]
    interval_cases n <;> decide

lemma SLB5_gaps :
    SLB5.gapsFinset =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 21, 22, 23, 24, 25} := by
  ext n
  rw [NS.mem_gapsFinset]
  have hc : SLB5.conductor = 26 := by
    rcases SLB5_spec with ⟨_, hc, _⟩; exact hc
  by_cases hbig : 26 ≤ n
  · have hmem : n ∈ SLB5 := SLB5.mem_of_conductor_le (by omega)
    have hnG : n ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17,
        20, 21, 22, 23, 24, 25} : Finset Nat) := by simp; omega
    simp [hmem, hnG]
  · have hn : n < 26 := by omega
    have hmemS : n ∈ SLB5 ↔ Xget 13 codeLB5 (n % 13) ≤ n :=
      mem_nsOfCode 13 codeLB5 codeLB5_kunz n
    rw [hmemS]
    interval_cases n <;> decide
