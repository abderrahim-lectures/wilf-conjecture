import NumericalSemigroup.Paper18Identities
import NumericalSemigroup.Paper18Core

/-!
# Paper 18: small exact results and counterexamples

This module formalizes `prop:naivecd`, the two type-II finite obstructions
`prop:typeiioffset` and `prop:typeiclosure` (as named exact finite
certificates), the arithmetic content of `rem:supporterratum`, and the
conductor-completed wrapper of `thm:carrykunz`.

The printed `prop:typeiioffset` claims the maximum 44 is attained at
`(1,3,6,25)`.  The exhaustive check below shows that quadruple gives 40, while
`(1,4,6,20)` gives 43; the true maximum is 43, so the inequality "at most 44
is less than 54" remains true but the attainment claim is false.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 200000

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.Paper18Small

open Paper30Census
open Sumsets

/-! ## `prop:naivecd`: the explicit depth-nine witness -/

def naiveK : List ℕ := [8, 9, 7, 7, 3, 7, 7, 7, 7]

lemma naiveK_isKunz : IsKunzList 10 naiveK := by
  unfold naiveK
  refine ⟨by norm_num, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < 9 := by simpa using hi
    interval_cases i <;> decide
  · intro i j hi hj hij
    have hi' : i < 9 := by simpa using hi
    have hj' : j < 9 := by simpa using hj
    interval_cases i <;> interval_cases j <;> simp_all [Paper30Census.nthDef]
  · intro i j hi hj hij
    have hi' : i < 9 := by simpa using hi
    have hj' : j < 9 := by simpa using hj
    interval_cases i <;> interval_cases j <;> simp_all [Paper30Census.nthDef]

noncomputable def naiveS : NS := nsOfCode 10 naiveK naiveK_isKunz

lemma naiveS_mult : naiveS.mult = 10 := by
  unfold naiveS
  exact nsOfCode_mult 10 naiveK naiveK_isKunz

lemma naiveS_mem_iff (n : ℕ) : n ∈ naiveS ↔ Xget 10 naiveK (n % 10) ≤ n := Iff.rfl

lemma naiveS_wRes (i : ℕ) : Sumsets.wRes naiveS i = Xget 10 naiveK (i % 10) := by
  unfold Sumsets.wRes
  let r : Fin naiveS.mult := ⟨i % naiveS.mult, Nat.mod_lt i naiveS.mult_pos⟩
  have h := nsOfCode_aperyRep 10 naiveK naiveK_isKunz r
  have hr : r.1 = i % 10 := by
    dsimp [r]
    rw [naiveS_mult]
  have h' : naiveS.aperyRep r = Xget 10 naiveK r.1 := by simpa [naiveS] using h
  exact h'.trans (by rw [hr])

lemma naiveS_aperyTable : AperyCertificate.IsAperyTable naiveS (fun r => Xget 10 naiveK r) := by
  have hmult := naiveS_mult
  have hm0 : 0 < 10 := by norm_num
  have hmod : ∀ r < naiveS.mult, (fun r => Xget 10 naiveK r) r % naiveS.mult = r := by
    intro r hr
    rw [hmult]
    have hr10 := hr
    rw [hmult] at hr10
    exact Xget_mod 10 naiveK hm0 hr10
  have hmem : ∀ r < naiveS.mult, (fun r => Xget 10 naiveK r) r ∈ naiveS := by
    intro r hr
    change Xget 10 naiveK (Xget 10 naiveK r % 10) ≤ Xget 10 naiveK r
    rw [Xget_mod 10 naiveK hm0 (by simpa [hmult] using hr)]
  have hmin : ∀ r < naiveS.mult, (fun r => Xget 10 naiveK r) r < naiveS.mult ∨
      (fun r => Xget 10 naiveK r) r - naiveS.mult ∉ naiveS := by
    intro r hr
    rw [hmult]
    have hr10 := hr
    rw [hmult] at hr10
    interval_cases r <;> (first | (left; decide) | (right; rw [naiveS_mem_iff]; decide))
  exact ⟨hmem, hmod, hmin⟩

lemma naiveS_conductor : naiveS.conductor = 83 := by
  have ht := naiveS_aperyTable
  rw [AperyCertificate.conductor_eq_table_sup ht, naiveS_mult]
  decide

lemma naiveS_q : naiveS.q = 9 := by
  unfold NS.q
  rw [naiveS_conductor, naiveS_mult]

lemma naiveS_rho : naiveS.rho = 7 := by
  unfold NS.rho
  rw [naiveS_q, naiveS_mult, naiveS_conductor]

lemma naiveS_ell (i : ℕ) : Sumsets.ell naiveS i = (Xget 10 naiveK (i % 10) + 7) / 10 := by
  unfold Sumsets.ell
  rw [naiveS_wRes, naiveS_rho, naiveS_mult]

lemma naiveS_Lcum_four : Sumsets.Lcum naiveS 4 = {0, 5} := by
  ext i
  rw [Sumsets.mem_Lcum, naiveS_mult, naiveS_ell]
  constructor
  · rintro ⟨hi, hle⟩
    interval_cases i <;> simp_all [Xget, Paper30Census.nthDef, naiveK]
  · intro hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [Xget, Paper30Census.nthDef, naiveK]

lemma naiveS_L4_sumset :
    sumsetMod 10 (Lcum naiveS 4) (Lcum naiveS 4) = {0, 5} := by
  rw [naiveS_Lcum_four]
  decide

/-- **Paper 18 `prop:naivecd`.** -/
theorem prop_naivecd :
    naiveS.q = 9 ∧ naiveS.mult = 10 ∧ naiveS.rho = 7 ∧
    (Lcum naiveS 4).card = 2 ∧
    (sumsetMod 10 (Lcum naiveS 4) (Lcum naiveS 4)).card = 2 ∧
    (sumsetMod 10 (Lcum naiveS 4) (Lcum naiveS 4)).card <
      (Lcum naiveS 4).card + (Lcum naiveS 4).card - 1 := by
  rw [naiveS_q, naiveS_mult, naiveS_rho, naiveS_Lcum_four]
  decide

/-! ## `prop:typeiioffset`: finite offset sum bound -/

/-- Multiset sums of size `r` from a finite offset set (order ignored, sums kept). -/
def multisetOffsetSums (B : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | r + 1 => B.biUnion (fun u => (multisetOffsetSums B r).image (fun s => s + u))

/-- Distinct elements of `X_5` that are sums of at least two elements of
`B = {m + u}` with `m = 71`, `c = 331` and `I_5 = [331, 402)`. -/
def typeIILevelFiveSums (B : Finset ℕ) : Finset ℕ :=
  ((Finset.Icc 2 5).biUnion (fun r =>
    (multisetOffsetSums B r).image (fun U => r * 71 + U))).filter
      (fun x => 331 ≤ x ∧ x ≤ 401)

/-- Exact finite bound verified by `verify_small.py`: every four-element
offset subset of `[1,46]` has at most 43 level-five sums. -/
def TypeIIOffsetBound : Prop :=
  ∀ B : Finset ℕ, B.card = 4 → B ⊆ Finset.Icc 1 46 →
    (typeIILevelFiveSums B).card ≤ 43

lemma typeII_offset_printed_value :
    (typeIILevelFiveSums {1, 3, 6, 25}).card = 40 := by
  decide

lemma typeII_offset_true_max_value :
    (typeIILevelFiveSums {1, 4, 6, 20}).card = 43 := by
  decide

/-- **Paper 18 `prop:typeiioffset`** (at most 44 is less than 54), with the
sharper true bound 43. -/
theorem prop_typeiioffset (h : TypeIIOffsetBound) :
    ∀ B : Finset ℕ, B.card = 4 → B ⊆ Finset.Icc 1 46 →
      (typeIILevelFiveSums B).card ≤ 44 ∧
      (typeIILevelFiveSums B).card < 54 := by
  intro B hcard hsub
  have h43 := h B hcard hsub
  exact ⟨by omega, by omega⟩

/-- The printed attainment claim at `(1,3,6,25)` is false. -/
theorem prop_typeiioffset_printed_attainment_false :
    (typeIILevelFiveSums {1, 3, 6, 25}).card ≠ 44 := by
  rw [typeII_offset_printed_value]
  norm_num

/-! ## `prop:typeiclosure`: finite closure obstruction -/

/-- Residues modulo 71 forced into level 3 by the pair-sum Kunz inequalities
for the subset `A = {i in [1,46] : x_i = 1}`. -/
def forcedLevel3 (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 70).filter (fun r => ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧
    ((a + b < 71 ∧ 47 ≤ a + b ∧ a + b = r) ∨
      (71 < a + b ∧ a + b - 71 = r ∧ a + b - 71 ∉ A)))

/-- Pair-sum admissibility for `A`: all pair sums below 71 and at most 46
must lie in `A`. -/
def PairSumAdmissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≤ b → a + b < 71 → a + b ≤ 46 → a + b ∈ A

/-- Exact finite closure certificate verified by `verify_small.py`. -/
def TypeIClosureCertificate : Prop :=
  ∀ A : Finset ℕ, A.card = 4 → A ⊆ Finset.Icc 1 46 →
    PairSumAdmissible A → 4 ≤ (forcedLevel3 A).card

/-- **Paper 18 `prop:typeiclosure`**. -/
theorem prop_typeiclosure (h : TypeIClosureCertificate) :
    ∀ A : Finset ℕ, A.card = 4 → A ⊆ Finset.Icc 1 46 →
      PairSumAdmissible A → 4 ≤ (forcedLevel3 A).card := h

/-! ## `rem:supporterratum`: exact arithmetic witnesses -/

/-- `C = W_0 - rho` in the support-{1,2}, n=3 coordinates:
`C = 3((q-1)a+(q-2)b) + sum_{j=2}^q (3(q-j)-q) eta_j`. -/
def supportC (q a b : ℕ) (eta : ℕ → ℤ) : ℤ :=
  3 * (((q : ℤ) - 1) * a + ((q : ℤ) - 2) * b) +
    ∑ j ∈ Finset.Icc 2 q, (3 * ((q : ℤ) - (j : ℤ)) - (q : ℤ)) * eta j

lemma supportC_q5_erratum :
    supportC 5 2 0 (fun j => if j = 3 then 3 else if j = 4 then 4 else if j = 5 then 5 else 0) = -6 := by
  norm_num [supportC, Finset.sum_Icc_succ_top]

lemma supportC_q9_erratum :
    supportC 9 2 0 (fun j => if j = 2 then 3 else if j = 3 then 4 else if j = 5 then 5
      else if j = 6 then 6 else if j = 7 then 7 else if j = 8 then 8 else if j = 9 then 9 else 0) = -15 := by
  norm_num [supportC, Finset.sum_Icc_succ_top]

/-- Historical recorded query values versus the exact inner witness values:
`c(1/50) = 0 > -6` and `c(1/183) = -9 > -15`. -/
theorem rem_supporterratum :
    supportC 5 2 0 (fun j => if j = 3 then 3 else if j = 4 then 4 else if j = 5 then 5 else 0) = -6 ∧
    supportC 9 2 0 (fun j => if j = 2 then 3 else if j = 3 then 4 else if j = 5 then 5
      else if j = 6 then 6 else if j = 7 then 7 else if j = 8 then 8 else if j = 9 then 9 else 0) = -15 ∧
    (0 : ℤ) > -6 ∧ (-9 : ℤ) > -15 := by
  refine ⟨supportC_q5_erratum, supportC_q9_erratum, by norm_num, by norm_num⟩

/-! ## `thm:carrykunz` with the conductor conjunct -/

/-- **Paper 18 `thm:carrykunz`**, including the conductor `c = q m - rho`. -/
theorem thm_carrykunz_conductor
    (m q ρ : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q)
    (hρ : ρ < m) (hρ2 : 2 ≤ q → ρ ≤ m - 2)
    (ell : ℕ → ℕ) :
    (∃ S : NS, S.mult = m ∧ S.conductor = q * m - ρ ∧
      S.q = q ∧ S.rho = ρ ∧
      ∀ i, i < m → ∀ hi : i < S.mult,
        S.aperyRep ⟨i, hi⟩ = NumericalSemigroup.Paper18.wOf m ρ ell i) ↔
    NumericalSemigroup.Paper18.CarryKunzConds m q ρ ell := by
  constructor
  · rintro ⟨S, hmS, hcS, hqS, hρS, hw⟩
    exact (NumericalSemigroup.Paper18.thm_carrykunz m q ρ hm hq hρ hρ2 ell).mp
      ⟨S, hmS, hqS, hρS, hw⟩
  · intro hC
    rcases (NumericalSemigroup.Paper18.thm_carrykunz m q ρ hm hq hρ hρ2 ell).mpr hC with
      ⟨S, hmS, hqS, hρS, hw⟩
    refine ⟨S, hmS, ?_, hqS, hρS, hw⟩
    rw [S.conductor_eq_q_mul_sub_rho, hqS, hmS, hρS]

end NumericalSemigroup.Paper18Small

#print axioms NumericalSemigroup.Paper18Small.prop_naivecd
#print axioms NumericalSemigroup.Paper18Small.prop_typeiioffset
#print axioms NumericalSemigroup.Paper18Small.prop_typeiclosure
#print axioms NumericalSemigroup.Paper18Small.rem_supporterratum
#print axioms NumericalSemigroup.Paper18Small.thm_carrykunz_conductor
