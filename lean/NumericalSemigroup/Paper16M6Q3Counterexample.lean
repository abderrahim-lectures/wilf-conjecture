import NumericalSemigroup.Paper15Frontier

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper16
namespace Depth3

open Paper30Census Paper30Walls

noncomputable section


/-- The depth-three Kunz vector `(3,1)` at multiplicity three. -/
def counterK : List ℕ := [3, 1]

lemma counterHK : IsKunzList 3 counterK := by
  refine ⟨by norm_num, by decide, ?_, ?_, ?_⟩
  · intro i hi
    simp [counterK] at hi
    interval_cases i <;> norm_num [counterK, nthDef]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> norm_num [counterK, nthDef] at *
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> norm_num [counterK, nthDef] at *

/-- Its associated numerical semigroup. -/
noncomputable def counterS : NS := nsOfCode 3 counterK counterHK

lemma counter_tail : codeXTail 3 0 counterK = [10, 5] := by decide

lemma counter_mult : counterS.mult = 3 := nsOfCode_mult 3 counterK counterHK
lemma counter_conductor : counterS.conductor = 8 := by
  unfold counterS
  rw [← rowOf_c_eq_nsOfCode 3 counterK counterHK]
  decide
lemma counter_q : counterS.q = 3 := by
  unfold counterS
  rw [← rowOf_q_eq 3 counterK counterHK]
  decide
lemma counter_rho : counterS.rho = 1 := by
  unfold counterS
  rw [← rowOf_rho_eq 3 counterK counterHK]
  decide
lemma counter_L_card : counterS.L.card = 4 := by
  unfold counterS
  rw [← rowOf_ell_eq 3 counterK counterHK]
  decide
lemma counter_p_three : counterS.p 3 = 0 := by
  rw [← counter_q]
  unfold counterS
  rw [← rowOf_pq_eq 3 counterK counterHK]
  decide

/-- The Apéry set is `{0,10,5}`. -/
lemma counter_apery : counterS.apery = {0, 10, 5} := by
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · subst x
      simp
    · have hxXt : x ∈ codeXTail 3 0 counterK :=
        (mem_Xt_iff_apery 3 counterK counterHK).2 ⟨hx, hx0⟩
      rw [counter_tail] at hxXt
      simp at hxXt
      rcases hxXt with rfl | rfl
      · simp
      · simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (counterS.mem_apery).2 counterS.isApery_zero
    · exact ((mem_Xt_iff_apery 3 counterK counterHK (x := 10)).1 (by rw [counter_tail]; simp)).1
    · exact ((mem_Xt_iff_apery 3 counterK counterHK (x := 5)).1 (by rw [counter_tail]; simp)).1

lemma counter_Xlevel_one : counterS.Xlevel 1 = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  rw [counterS.mem_Xlevel, counter_apery] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨(rfl | rfl | rfl), hlev⟩
  · rw [counterS.inLevel_iff_levelF_eq] at hlev
    norm_num [NS.levelF, counter_rho, counter_mult] at hlev
  · rw [counterS.inLevel_iff_levelF_eq] at hlev
    norm_num [NS.levelF, counter_rho, counter_mult] at hlev
  · rw [counterS.inLevel_iff_levelF_eq] at hlev
    norm_num [NS.levelF, counter_rho, counter_mult] at hlev

lemma counter_Xlevel_two : counterS.Xlevel 2 = {5} := by
  ext x
  rw [counterS.mem_Xlevel, counter_apery]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl | rfl), hlev⟩
    · rw [counterS.inLevel_iff_levelF_eq] at hlev
      norm_num [NS.levelF, counter_rho, counter_mult] at hlev
    · rw [counterS.inLevel_iff_levelF_eq] at hlev
      norm_num [NS.levelF, counter_rho, counter_mult] at hlev
    · simp
  · intro hx
    rw [hx]
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    rw [counterS.inLevel_iff_levelF_eq]
    norm_num [NS.levelF, counter_rho, counter_mult]

/-- All numerical data for the counterexample to the paper's depth-three
profile and `|L|` upper-bound assertions. -/
theorem q3_counterexample_data :
    counterS.mult = 3 ∧ counterS.q = 3 ∧ counterS.rho = 1 ∧
      (counterS.Xlevel 1).card = 0 ∧ (counterS.Xlevel 2).card = 1 ∧
      counterS.p 3 = 0 ∧ counterS.L.card = 4 := by
  exact ⟨counter_mult, counter_q, counter_rho, by rw [counter_Xlevel_one]; simp,
    by rw [counter_Xlevel_two]; simp, counter_p_three, counter_L_card⟩

/-- In particular, the profile triple is `(0,1,0)`, contradicting the
necessary conditions stated in `thm:q3profile` and `cor:q3rho`. -/
theorem q3_profile_claim_false :
    ¬ ((counterS.Xlevel 1).card + (counterS.Xlevel 2).card + counterS.p 3 =
        counterS.mult - 1 ∧ 1 ≤ counterS.p 3 ∧
        (counterS.Xlevel 1).card ≤ (counterS.mult - 2 - counterS.rho) / 2) := by
  rw [counter_Xlevel_one, counter_Xlevel_two, counter_p_three,
    counter_mult, counter_rho]
  norm_num


end
end Depth3
end Paper16
end NumericalSemigroup
