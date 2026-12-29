import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper7Truncation
import NumericalSemigroup.Paper28KneserLevel

/-!
# Paper 15, Type-I section: core definitions and recalled Kneser labels

The finite exclusions are in `Paper15TypeIBridge.lean`.  This file fixes the
meaning of a critical type-I minimal-depth counterexample and treats the two
recalled Kneser labels.  `RecalledKneserMinScreen` is deliberately a `Prop`:
it is the recalled Corollary 3.3 of `wilf-apery-realisability`, not a new proof
of Kneser's theorem.  The explicit counterexample is proved by the kernel
Apéry-table checker, with no reflective/native decision procedure.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper15.TypeI

open NS Sumsets AperyCertificate

/-- The critical type-I package used in Section 6 of Paper 15.  `R` is
`S ∪ {c-1}`; the last field records that the largest Apéry element is
primitive, which is the critical-edge alternative giving `p₄ ≥ 2`. -/
structure IsTypeIMinimalCounterexample (S : NS) : Prop where
  minimal : Paper7.IsMinimalCounterexample S
  augmented : ∃ R : NS, R.carrier = {x : ℕ | x ∈ S ∨ x = S.frob} ∧
    R.mult = S.mult ∧ R.conductor = S.conductor - 1 ∧
    R.embeddingDim = S.embeddingDim ∧ R.W = 0 ∧ R.rho = S.rho + 1 ∧
    R.rho ≤ S.mult - 2 ∧
    (∀ j ≤ 3, R.Xlevel j = S.Xlevel j ∧ R.Plevel j = S.Plevel j)
  max_primitive : S.conductor + S.mult - 1 ∈ S.primitives
  /-- The recalled critical-Type-I base alternative (`p₄ = 0,1` are the
  other critical types), included explicitly rather than inferred from
  top-heaviness. -/
  two_le_pq : 2 ≤ S.p S.q

/-- The depth-four specialization used by the finite Type-I screens. -/
def IsTypeIQ4Counterexample (S : NS) : Prop :=
  IsTypeIMinimalCounterexample S ∧ S.q = 4

/-- The maximal Apéry element is in the top level. -/
lemma max_apery_mem_Xlevel_q (S : NS) :
    S.conductor + S.mult - 1 ∈ S.Xlevel S.q := by
  rw [S.conductor_add_mult_sub_one]
  rw [S.mem_Xlevel]
  refine ⟨S.frob_add_mult_apery, (S.inLevel_q_iff).2 ⟨?_, ?_⟩⟩
  · unfold NS.conductor
    have hm := S.mult_pos
    omega
  · have hm := S.mult_pos
    unfold NS.conductor
    omega

/-- Accessor for the critical-Type-I base bound. -/
lemma two_le_pq_of_typeI {S : NS} (hS : IsTypeIMinimalCounterexample S) :
    2 ≤ S.p S.q := hS.two_le_pq

/-- Divisors entering the valid minimum Kneser screen.  For `0 < m` and
`r* < m`, `1` belongs to this finite set, so the minimum below is defined. -/
def screenDivisors (m rstar : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun d => d ∣ m ∧ ¬ (m / d) ∣ rstar)

lemma one_mem_screenDivisors {m rstar : ℕ} (hm : 1 < m)
    (hr0 : 0 < rstar) (hr : rstar < m) : 1 ∈ screenDivisors m rstar := by
  rw [screenDivisors, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr hm, one_dvd m, ?_⟩
  simp only [Nat.div_one]
  intro hdvd
  have hle := Nat.le_of_dvd hr0 hdvd
  omega

/-- The integer expression whose minimum over `screenDivisors` is used in the
recalled screen.  The `a` list contains the levels `a₁,...,aₖ`. -/
def kneserDivisorTerm (d : ℕ) (a : List ℕ) (cards : ℕ → ℕ) : ℕ :=
  d * (((a.map (fun j => (cards j + d - 1) / d)).sum) + 1 - a.length)

noncomputable def kneserScreenMinimum (m rstar : ℕ) (a : List ℕ) (cards : ℕ → ℕ) : ℕ := by
  classical
  exact if h : 1 < m ∧ 0 < rstar ∧ rstar < m then
    (screenDivisors m rstar).inf' ⟨1, one_mem_screenDivisors h.1 h.2.1 h.2.2⟩
      (fun d => kneserDivisorTerm d a cards)
  else 0

/-- Recalled Corollary 3.3 of `wilf-apery-realisability`, in the minimum form
printed as `lem:kneserscreen` in Paper 15.  It is a proposition to be supplied
by a recalled-result wrapper, not an axiom and not an own theorem. -/
def RecalledKneserMinScreen : Prop :=
  ∀ (S : NS) (a : List ℕ), 4 ≤ S.q → 1 ≤ a.length →
    (∀ j ∈ a, 1 ≤ j) → a.sum + a.length - 1 ≤ S.q - 1 →
    (Lcum S (a.sum + a.length - 1)).card <
      kneserScreenMinimum S.mult (S.mult - 1 - S.rho) a (fun j => (Lcum S j).card) →
    False

/-- Wrapper for `lem:kneserscreen`.  No stronger all-divisor assertion is made. -/
theorem lem_kneserscreen (hrec : RecalledKneserMinScreen)
    (S : NS) (a : List ℕ) (hq : 4 ≤ S.q) (hk : 1 ≤ a.length)
    (ha : ∀ j ∈ a, 1 ≤ j) (hr : a.sum + a.length - 1 ≤ S.q - 1)
    (hlt : (Lcum S (a.sum + a.length - 1)).card <
      kneserScreenMinimum S.mult (S.mult - 1 - S.rho) a (fun j => (Lcum S j).card)) :
    False := hrec S a hq hk ha hr hlt

/-! ### The explicit realizable counterexample to the all-divisor screen -/

def kneserFalseGens : List ℕ := [4, 6, 17, 19]
def kneserFalseW : List ℕ := [0, 17, 6, 19]
def kneserFalseReps : List (List ℕ) := [[], [17], [6], [19]]

def kneserFalseNS : NS := ofGenerators 4 (by decide) (by decide)
  kneserFalseGens (by decide) (by decide) 16 (by decide) (by decide)

lemma kneserFalse_check : checkApery 4 kneserFalseGens 16 kneserFalseW kneserFalseReps = true := by
  decide

lemma kneserFalse_table : IsAperyTable kneserFalseNS (fun r => kneserFalseW.getD r 0) :=
  checkApery_sound 4 (by decide) (by decide) kneserFalseGens (by decide) (by decide)
    16 (by decide) (by decide) kneserFalseW kneserFalseReps kneserFalse_check

lemma kneserFalse_mult : kneserFalseNS.mult = 4 :=
  mult_ofGenerators 4 (by decide) (by decide) kneserFalseGens (by decide) (by decide)
    16 (by decide) (by decide)

lemma kneserFalse_conductor : kneserFalseNS.conductor = 16 := by
  rw [conductor_eq_table_sup kneserFalse_table, kneserFalse_mult]
  decide

lemma kneserFalse_q : kneserFalseNS.q = 4 := by
  rw [NS.q, kneserFalse_conductor, kneserFalse_mult]

lemma kneserFalse_rho : kneserFalseNS.rho = 0 := by
  rw [NS.rho, kneserFalse_q, kneserFalse_mult, kneserFalse_conductor]

lemma kneserFalse_apery : kneserFalseNS.apery = {0, 17, 6, 19} := by
  rw [apery_eq_image kneserFalse_table, kneserFalse_mult]
  decide

lemma kneserFalse_wRes (i : ℕ) (hi : i < 4) :
    wRes kneserFalseNS i = kneserFalseW.getD i 0 := by
  have hi' : i < kneserFalseNS.mult := by simpa [kneserFalse_mult] using hi
  rw [wRes_eq_aperyRep kneserFalseNS hi']
  exact (aperyTable_eq_aperyRep kneserFalse_table hi').symm

lemma kneserFalse_L1 : Lcum kneserFalseNS 1 = {0, 2} := by
  ext i
  rw [mem_Lcum, kneserFalse_mult]
  constructor
  · intro hi
    have hi4 : i < 4 := hi.1
    have hlevel : ell kneserFalseNS i ≤ 1 := hi.2
    interval_cases i <;>
      simp [kneserFalse_wRes, kneserFalse_rho, kneserFalse_mult, ell, kneserFalseW] at hlevel ⊢
  · intro hi
    have hi4 : i < 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    refine ⟨hi4, ?_⟩
    have hi' : i = 0 ∨ i = 2 := by simpa using hi
    rcases hi' with rfl | rfl <;>
      simp [kneserFalse_wRes, kneserFalse_rho, kneserFalse_mult, ell, kneserFalseW]

lemma kneserFalse_L3 : Lcum kneserFalseNS 3 = {0, 2} := by
  ext i
  rw [mem_Lcum, kneserFalse_mult]
  constructor
  · intro hi
    have hi4 : i < 4 := hi.1
    have hlevel : ell kneserFalseNS i ≤ 3 := hi.2
    interval_cases i <;>
      simp [kneserFalse_wRes, kneserFalse_rho, kneserFalse_mult, ell, kneserFalseW] at hlevel ⊢
  · intro hi
    have hi4 : i < 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    refine ⟨hi4, ?_⟩
    have hi' : i = 0 ∨ i = 2 := by simpa using hi
    rcases hi' with rfl | rfl <;>
      simp [kneserFalse_wRes, kneserFalse_rho, kneserFalse_mult, ell, kneserFalseW]

/-- Residue stabilizer of a finite subset of `{0,...,m-1}` under addition. -/
def residueStabilizer (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun g => ∀ a ∈ A, (a + g) % m ∈ A)

lemma kneserFalse_sumset : sumsetMod 4 {0, 2} {0, 2} = {0, 2} := by decide

lemma kneserFalse_stabilizer : residueStabilizer 4 {0, 2} = {0, 2} := by decide

/-- `lem:kneserfalse`: the concrete data, the failed `d=1` inequality, and
the valid inequality at the actual stabilizer order `d=2`. -/
theorem lem_kneserfalse :
    kneserFalseNS.q = 4 ∧ kneserFalseNS.mult = 4 ∧ kneserFalseNS.rho = 0 ∧
    kneserFalseNS.apery = {0, 17, 6, 19} ∧
    (Lcum kneserFalseNS 1).card = 2 ∧ (Lcum kneserFalseNS 3).card = 2 ∧
    kneserFalseNS.mult - 1 - kneserFalseNS.rho = 3 ∧
    1 ∈ screenDivisors 4 3 ∧
    (Lcum kneserFalseNS 3).card < kneserDivisorTerm 1 [1, 1]
      (fun j => (Lcum kneserFalseNS j).card) ∧
    (residueStabilizer 4 ({0, 2} : Finset ℕ)).card = 2 ∧
    kneserDivisorTerm 2 [1, 1] (fun j => (Lcum kneserFalseNS j).card) ≤
      (Lcum kneserFalseNS 3).card := by
  rw [kneserFalse_q, kneserFalse_mult, kneserFalse_rho, kneserFalse_apery,
    kneserFalse_L1, kneserFalse_L3, kneserFalse_stabilizer]
  norm_num [kneserDivisorTerm, screenDivisors, kneserFalse_L1, kneserFalse_L3]

end Paper15.TypeI
end NumericalSemigroup
