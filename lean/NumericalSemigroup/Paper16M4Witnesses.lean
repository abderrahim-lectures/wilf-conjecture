import NumericalSemigroup.Paper16M4DepthTwoNS

open NumericalSemigroup
open NumericalSemigroup.Paper30Census
open NumericalSemigroup.Paper30Walls

namespace Paper16

lemma c1_hm : 2 ≤ 32 + 0 + 1 := by norm_num
lemma c1_hN : 0 < 32 := by norm_num
lemma c1_hNU : 32 ∉ c1U := by decide

/-- The actual numerical semigroup in `prop:c1false`. -/
noncomputable def c1NS : NS := depthTwoNS 32 0 c1U c1_hm

lemma c1_row : rowOf 33 (kunzList 32 0 c1U) =
    ({ m := 33, c := 66, q := 2, rho := 0, e := 14, n := 7, ell := 8,
       dq := 26, pq := 7, W := 46, W0 := 4 } : Row) := by decide

/-- Semantic values for the `m = 33` counterexample. -/
theorem c1NS_spec :
    c1NS.mult = 33 ∧ c1NS.conductor = 66 ∧ c1NS.q = 2 ∧ c1NS.rho = 0 ∧
    c1NS.embeddingDim = 14 ∧ c1NS.Pleft.card = 7 ∧ c1NS.L.card = 8 ∧
    c1NS.dq = 26 ∧ c1NS.p c1NS.q = 7 ∧ c1NS.W = 46 ∧ c1NS.W0 = 4 := by
  have hm := depthTwoNS_mult 32 0 c1U c1_hm
  have hc := rowOf_c_eq_nsOfCode 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hq := rowOf_q_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hr := rowOf_rho_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have he := rowOf_e_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hn := rowOf_n_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hl := rowOf_ell_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hd := rowOf_dq_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hp := rowOf_pq_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hW := rowOf_W_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  have hW0 := rowOf_W0_eq 33 (kunzList 32 0 c1U)
    (isKunzList_depthTwo 32 0 c1U c1_hm)
  simp only [c1_row] at hc hq hr he hn hl hd hp hW hW0
  exact ⟨hm, hc.symm, hq.symm, hr.symm, he.symm, hn.symm, hl.symm, hd.symm, hp.symm, hW.symm, hW0.symm⟩

lemma c4_hm : 2 ≤ 30 + 0 + 1 := by norm_num
lemma c4_hN : 0 < 30 := by norm_num
lemma c4_hNU : 30 ∉ c4U := by decide

/-- The first actual numerical semigroup in `prop:c4strongfalse`. -/
noncomputable def c4NS : NS := depthTwoNS 30 0 c4U c4_hm

lemma c4_row : rowOf 31 (kunzList 30 0 c4U) =
    ({ m := 31, c := 62, q := 2, rho := 0, e := 10, n := 8, ell := 9,
       dq := 29, pq := 2, W := 28, W0 := 14 } : Row) := by decide

theorem c4NS_spec :
    c4NS.mult = 31 ∧ c4NS.conductor = 62 ∧ c4NS.q = 2 ∧ c4NS.rho = 0 ∧
    c4NS.embeddingDim = 10 ∧ c4NS.Pleft.card = 8 ∧ c4NS.L.card = 9 ∧
    c4NS.dq = 29 ∧ c4NS.p c4NS.q = 2 ∧ c4NS.W = 28 ∧ c4NS.W0 = 14 := by
  have hm := depthTwoNS_mult 30 0 c4U c4_hm
  have hc := rowOf_c_eq_nsOfCode 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hq := rowOf_q_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hr := rowOf_rho_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have he := rowOf_e_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hn := rowOf_n_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hl := rowOf_ell_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hd := rowOf_dq_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hp := rowOf_pq_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hW := rowOf_W_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  have hW0 := rowOf_W0_eq 31 (kunzList 30 0 c4U)
    (isKunzList_depthTwo 30 0 c4U c4_hm)
  simp only [c4_row] at hc hq hr he hn hl hd hp hW hW0
  exact ⟨hm, hc.symm, hq.symm, hr.symm, he.symm, hn.symm, hl.symm, hd.symm, hp.symm, hW.symm, hW0.symm⟩

lemma c4Second_hm : 2 ≤ 36 + 0 + 1 := by norm_num
lemma c4Second_hNU : 36 ∉ c4SecondU := by decide

/-- The second actual numerical semigroup in `prop:c4strongfalse`. -/
noncomputable def c4SecondNS : NS := depthTwoNS 36 0 c4SecondU c4Second_hm

lemma c4Second_row : rowOf 37 (kunzList 36 0 c4SecondU) =
    ({ m := 37, c := 74, q := 2, rho := 0, e := 15, n := 8, ell := 9,
       dq := 30, pq := 7, W := 61, W0 := 12 } : Row) := by decide

theorem c4SecondNS_W0 : c4SecondNS.W0 = 12 := by
  change (nsOfCode 37 (kunzList 36 0 c4SecondU)
    (isKunzList_depthTwo 36 0 c4SecondU c4Second_hm)).W0 = 12
  have h := rowOf_W0_eq 37 (kunzList 36 0 c4SecondU)
    (isKunzList_depthTwo 36 0 c4SecondU c4Second_hm)
  simpa only [c4Second_row] using h.symm

/-- The arithmetic and semantic `W₀` values agree for all three witnesses. -/
theorem witnesses_W0_agree :
    c1NS.W0 = w0Formula 32 0 c1U ∧
    c4NS.W0 = w0Formula 30 0 c4U ∧
    c4SecondNS.W0 = w0Formula 36 0 c4SecondU := by
  have h1 : c1NS.W0 = 4 := c1NS_spec.2.2.2.2.2.2.2.2.2.2
  have h4 : c4NS.W0 = 14 := c4NS_spec.2.2.2.2.2.2.2.2.2.2
  rw [h1, h4, c4SecondNS_W0, c1false_arithmetic.1,
    c4strongfalse_arithmetic.1, c4second_arithmetic.1]
  exact ⟨rfl, rfl, rfl⟩

#print axioms c1NS_spec
#print axioms c4NS_spec
#print axioms witnesses_W0_agree

end Paper16
