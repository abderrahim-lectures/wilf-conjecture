import NumericalSemigroup.Paper16Labels

/-!
# Paper 16: completion of the small remaining labels

This module completes two partial labels of Paper 16:

* `prop:momentfalse`: the counterexamples `muHat = type - 1` and
  "the first three moments determine `W_0`" on actual numerical semigroups;
* `cor:q3Lbound`: attainment of both endpoint bounds by explicit depth-three
  numerical semigroups (`|L| = 3` and `|L| = floor(3m/2)`).

No axiom, `sorry`, `admit` or `native_decide` occurs.
-/

open scoped BigOperators
open Finset
open _root_.Paper16

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

noncomputable def S567 : NS :=
  depthTwoNS 4 0 ({1, 2} : Finset ℕ) (by norm_num)

lemma S567_mult : S567.mult = 5 := by
  unfold S567
  simpa using depthTwoNS_mult 4 0 ({1, 2} : Finset ℕ) (by norm_num)

lemma S567_conductor : S567.conductor = 10 := by
  unfold S567
  have h := depthTwoNS_conductor 4 0 ({1, 2} : Finset ℕ) (by norm_num)
    (by norm_num) (by decide)
  simpa using h

lemma S567_q : S567.q = 2 := by
  unfold S567
  exact depthTwoNS_q 4 0 ({1, 2} : Finset ℕ) (by norm_num)
    (by norm_num) (by decide)

lemma S567_rho : S567.rho = 0 := by
  unfold S567
  simpa using depthTwoNS_rho 4 0 ({1, 2} : Finset ℕ) (by norm_num)
    (by norm_num) (by decide)

lemma S567_mem_iff (n : ℕ) :
    n ∈ S567 ↔
      n % 5 = 0 ∨
      (n % 5 = 1 ∧ 6 ≤ n) ∨
      (n % 5 = 2 ∧ 7 ≤ n) ∨
      ((n % 5 = 3 ∨ n % 5 = 4) ∧ 13 ≤ n) := by
  unfold S567
  rw [mem_depthTwoNS_iff]
  have hdecomp : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 5
  · change (0 + 5 * depthTwoX 4 ({1, 2} : Finset ℕ) 0 ≤ n) ↔ _
    rw [show depthTwoX 4 ({1, 2} : Finset ℕ) 0 = 0 from rfl]
    constructor <;> intro hh <;> omega
  · change (1 + 5 * depthTwoX 4 ({1, 2} : Finset ℕ) 1 ≤ n) ↔ _
    rw [show depthTwoX 4 ({1, 2} : Finset ℕ) 1 = 1 from rfl]
    constructor <;> intro hh <;> omega
  · change (2 + 5 * depthTwoX 4 ({1, 2} : Finset ℕ) 2 ≤ n) ↔ _
    rw [show depthTwoX 4 ({1, 2} : Finset ℕ) 2 = 1 from rfl]
    constructor <;> intro hh <;> omega
  · change (3 + 5 * depthTwoX 4 ({1, 2} : Finset ℕ) 3 ≤ n) ↔ _
    rw [show depthTwoX 4 ({1, 2} : Finset ℕ) 3 = 2 from rfl]
    constructor <;> intro hh <;> omega
  · change (4 + 5 * depthTwoX 4 ({1, 2} : Finset ℕ) 4 ≤ n) ↔ _
    rw [show depthTwoX 4 ({1, 2} : Finset ℕ) 4 = 2 from rfl]
    constructor <;> intro hh <;> omega

lemma S567_gaps : S567.gapsFinset = ({1, 2, 3, 4, 8, 9} : Finset ℕ) := by
  ext n
  rw [S567.mem_gapsFinset, S567_mem_iff]
  have hn : n ∈ ({1, 2, 3, 4, 8, 9} : Finset ℕ) ↔
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 9 := by
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [hn]
  omega

lemma S567_PF : PF S567 = ({8, 9} : Finset ℕ) := by
  ext x
  rw [mem_PF]
  have hgap : ∀ y : ℕ, y ∉ S567 ↔ y ∈ ({1, 2, 3, 4, 8, 9} : Finset ℕ) := fun y => by
    rw [← S567.mem_gapsFinset, S567_gaps]
  have h5 : (5 : ℕ) ∈ S567 := by
    rw [S567_mem_iff]; norm_num
  have h6 : (6 : ℕ) ∈ S567 := by
    rw [S567_mem_iff]; norm_num
  have h7 : (7 : ℕ) ∈ S567 := by
    rw [S567_mem_iff]; norm_num
  have h8gap : (8 : ℕ) ∉ S567 := (hgap 8).mpr (by simp)
  have h9gap : (9 : ℕ) ∉ S567 := (hgap 9).mpr (by simp)
  constructor
  · rintro ⟨hxg, hs⟩
    have hxset : x ∈ ({1, 2, 3, 4, 8, 9} : Finset ℕ) := (hgap x).mp hxg
    have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 8 ∨ x = 9 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hxset
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
    · have h8 : (8 : ℕ) ∈ S567 := hs 7 h7 (by norm_num)
      exact False.elim (h8gap h8)
    · have h8 : (8 : ℕ) ∈ S567 := hs 6 h6 (by norm_num)
      exact False.elim (h8gap h8)
    · have h8 : (8 : ℕ) ∈ S567 := hs 5 h5 (by norm_num)
      exact False.elim (h8gap h8)
    · have h9 : (9 : ℕ) ∈ S567 := hs 5 h5 (by norm_num)
      exact False.elim (h9gap h9)
    · simp
    · simp
  · intro hx
    have hxset : x = 8 ∨ x = 9 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    have hxg : x ∉ S567 := (hgap x).mpr (by
      rcases hxset with rfl | rfl <;> simp)
    refine ⟨hxg, ?_⟩
    intro s hs hpos
    have h5s : 5 ≤ s := by
      by_contra hlt
      have hslt : s < 5 := by omega
      have hsgap : s ∈ ({1, 2, 3, 4, 8, 9} : Finset ℕ) := by
        have h1 : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
        simp [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hnotmem : s ∉ S567 := (hgap s).mpr hsgap
      exact hnotmem hs
    have hsum13 : 13 ≤ x + s := by
      rcases hxset with rfl | rfl <;> omega
    have hnotgap : x + s ∉ ({1, 2, 3, 4, 8, 9} : Finset ℕ) := by
      simp [Finset.mem_insert, Finset.mem_singleton]
      omega
    by_contra hnotS
    exact hnotgap ((hgap (x + s)).mp hnotS)

lemma S567_type : type S567 = 2 := by
  unfold type
  rw [S567_PF]
  simp

lemma S567_orderedReps : orderedReps 4 ({1, 2} : Finset ℕ) = 3 := by
  unfold orderedReps V
  decide

lemma S567_muHat : muHat (P := QType S567) = 0 := by
  have hUsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (4 - 1) := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp
  have h := depthTwo_muHat_QType 4 0 ({1, 2} : Finset ℕ) (by norm_num)
    (by norm_num) (by decide) hUsub
  change muHat (P := QType S567) = 0
  rw [show S567 = depthTwoNS 4 0 ({1, 2} : Finset ℕ) (by norm_num) from rfl, h]
  unfold muFormula
  rw [S567_orderedReps]
  norm_num

/-- Statement of the third failure in `prop:momentfalse`. -/
def MomentFalseMuHat : Prop :=
  ¬ (∀ S : NS, muHat (P := QType S) = (type S : ℤ) - 1)

theorem prop_momentfalse_muhat : MomentFalseMuHat := by
  intro h
  have hS := h S567
  rw [S567_muHat, S567_type] at hS
  norm_num at hS

noncomputable def S33 : NS := depthTwoNS 2 0 (∅ : Finset ℕ) (by norm_num)
noncomputable def S41 : NS := depthTwoNS 2 1 ({1} : Finset ℕ) (by norm_num)

lemma S33_mem_iff (n : ℕ) :
    n ∈ S33 ↔
      n % 3 = 0 ∨ (n % 3 = 1 ∧ 7 ≤ n) ∨ (n % 3 = 2 ∧ 8 ≤ n) := by
  unfold S33
  rw [mem_depthTwoNS_iff]
  have hdecomp : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 3
  · change (0 + 3 * depthTwoX 2 (∅ : Finset ℕ) 0 ≤ n) ↔ _
    rw [show depthTwoX 2 (∅ : Finset ℕ) 0 = 0 from rfl]
    constructor <;> intro hh <;> omega
  · change (1 + 3 * depthTwoX 2 (∅ : Finset ℕ) 1 ≤ n) ↔ _
    rw [show depthTwoX 2 (∅ : Finset ℕ) 1 = 2 from rfl]
    constructor <;> intro hh <;> omega
  · change (2 + 3 * depthTwoX 2 (∅ : Finset ℕ) 2 ≤ n) ↔ _
    rw [show depthTwoX 2 (∅ : Finset ℕ) 2 = 2 from rfl]
    constructor <;> intro hh <;> omega

lemma S33_gaps : S33.gapsFinset = ({1, 2, 4, 5} : Finset ℕ) := by
  ext n
  rw [S33.mem_gapsFinset, S33_mem_iff]
  have hn : n ∈ ({1, 2, 4, 5} : Finset ℕ) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 := by
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [hn]
  omega

lemma S41_mem_iff (n : ℕ) :
    n ∈ S41 ↔
      n % 4 = 0 ∨ (n % 4 = 1 ∧ 5 ≤ n) ∨ (n % 4 = 2 ∧ 10 ≤ n) ∨
        (n % 4 = 3 ∧ 7 ≤ n) := by
  unfold S41
  rw [mem_depthTwoNS_iff]
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · change (0 + 4 * depthTwoX 2 ({1} : Finset ℕ) 0 ≤ n) ↔ _
    rw [show depthTwoX 2 ({1} : Finset ℕ) 0 = 0 from rfl]
    constructor <;> intro hh <;> omega
  · change (1 + 4 * depthTwoX 2 ({1} : Finset ℕ) 1 ≤ n) ↔ _
    rw [show depthTwoX 2 ({1} : Finset ℕ) 1 = 1 from rfl]
    constructor <;> intro hh <;> omega
  · change (2 + 4 * depthTwoX 2 ({1} : Finset ℕ) 2 ≤ n) ↔ _
    rw [show depthTwoX 2 ({1} : Finset ℕ) 2 = 2 from rfl]
    constructor <;> intro hh <;> omega
  · change (3 + 4 * depthTwoX 2 ({1} : Finset ℕ) 3 ≤ n) ↔ _
    rw [show depthTwoX 2 ({1} : Finset ℕ) 3 = 1 from rfl]
    constructor <;> intro hh <;> omega

lemma S41_gaps : S41.gapsFinset = ({1, 2, 3, 6} : Finset ℕ) := by
  ext n
  rw [S41.mem_gapsFinset, S41_mem_iff]
  have hn : n ∈ ({1, 2, 3, 6} : Finset ℕ) ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
    simp [Finset.mem_insert, Finset.mem_singleton]
  rw [hn]
  omega

lemma S33_W0 : S33.W0 = 0 := by
  have hUsub : (∅ : Finset ℕ) ⊆ Finset.Icc 1 (2 - 1) := by simp
  have h := depthTwo_W0 2 0 (∅ : Finset ℕ) (by norm_num) (by norm_num) (by decide) hUsub
  change S33.W0 = 0
  rw [show S33 = depthTwoNS 2 0 (∅ : Finset ℕ) (by norm_num) from rfl, h]
  unfold w0Formula alphaCount
  decide

lemma S41_W0 : S41.W0 = 1 := by
  have hUsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (2 - 1) := by
    intro u hu; simp only [Finset.mem_singleton] at hu; subst u; simp
  have h := depthTwo_W0 2 1 ({1} : Finset ℕ) (by norm_num) (by norm_num) (by decide) hUsub
  change S41.W0 = 1
  rw [show S41 = depthTwoNS 2 1 ({1} : Finset ℕ) (by norm_num) from rfl, h]
  unfold w0Formula alphaCount
  decide

lemma S33_tau1 : _root_.Paper16.Moments.tau S33.gapMomentSequence 1 = -1 :=
  _root_.Paper16.Moments.tau_one _

lemma S41_tau1 : _root_.Paper16.Moments.tau S41.gapMomentSequence 1 = -1 :=
  _root_.Paper16.Moments.tau_one _

lemma S33_tau2 : _root_.Paper16.Moments.tau S33.gapMomentSequence 2 = 4 := by
  rw [show _root_.Paper16.Moments.tau S33.gapMomentSequence 2 =
    S33.gapMomentSequence 0 from _root_.Paper16.Moments.tau_two _]
  simp only [NS.gapMomentSequence, S33_gaps, _root_.Paper16.Moments.binomialMoment_zero]
  norm_num

lemma S41_tau2 : _root_.Paper16.Moments.tau S41.gapMomentSequence 2 = 4 := by
  rw [show _root_.Paper16.Moments.tau S41.gapMomentSequence 2 =
    S41.gapMomentSequence 0 from _root_.Paper16.Moments.tau_two _]
  simp only [NS.gapMomentSequence, S41_gaps, _root_.Paper16.Moments.binomialMoment_zero]
  norm_num

lemma S33_tau3 : _root_.Paper16.Moments.tau S33.gapMomentSequence 3 = -4 := by
  rw [show _root_.Paper16.Moments.tau S33.gapMomentSequence 3 =
    S33.gapMomentSequence 1 - (S33.gapMomentSequence 0) ^ 2 from
      _root_.Paper16.Moments.tau_three _]
  simp only [NS.gapMomentSequence, S33_gaps,
    _root_.Paper16.Moments.binomialMoment]
  norm_num [Nat.choose]

lemma S41_tau3 : _root_.Paper16.Moments.tau S41.gapMomentSequence 3 = -4 := by
  rw [show _root_.Paper16.Moments.tau S41.gapMomentSequence 3 =
    S41.gapMomentSequence 1 - (S41.gapMomentSequence 0) ^ 2 from
      _root_.Paper16.Moments.tau_three _]
  simp only [NS.gapMomentSequence, S41_gaps,
    _root_.Paper16.Moments.binomialMoment]
  norm_num [Nat.choose]

/-- Statement of the fourth failure in `prop:momentfalse`. -/
def MomentFalseW0 : Prop :=
  ¬ (∀ S T : NS,
    _root_.Paper16.Moments.tau S.gapMomentSequence 1 =
        _root_.Paper16.Moments.tau T.gapMomentSequence 1 →
    _root_.Paper16.Moments.tau S.gapMomentSequence 2 =
        _root_.Paper16.Moments.tau T.gapMomentSequence 2 →
    _root_.Paper16.Moments.tau S.gapMomentSequence 3 =
        _root_.Paper16.Moments.tau T.gapMomentSequence 3 →
    S.W0 = T.W0)

theorem prop_momentfalse_moments : MomentFalseW0 := by
  intro h
  have hW := h S33 S41 (by rw [S33_tau1, S41_tau1]) (by rw [S33_tau2, S41_tau2])
    (by rw [S33_tau3, S41_tau3])
  rw [S33_W0, S41_W0] at hW
  norm_num at hW

/-! ## `cor:q3Lbound`: attainment of the two endpoint bounds -/

/-- The lower-endpoint semigroup `T_m = {n | n % m = 0 ∨ 3m ≤ n}`.  Its left
part is `{0, m, 2m}`, so `|L| = 3`. -/
noncomputable def q3LowerNS (m : ℕ) (hm : 3 ≤ m) : NS where
  carrier := {n : ℕ | n % m = 0 ∨ 3 * m ≤ n}
  zero_mem := by simp
  add_mem := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left
      rw [Nat.add_mod, ha, hb]
      simp
    · right; omega
    · right; omega
    · right; omega
  finite_compl := by
    apply (Set.finite_Iio (3 * m)).subset
    intro n hn
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hn ⊢
    by_contra h
    exact hn (Or.inr (Nat.le_of_not_gt h))
  exists_gap := by
    refine ⟨1, ?_⟩
    simp only [Set.mem_ofPred_eq, not_or]
    constructor
    · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
      omega
    · omega

lemma q3LowerNS_mult (m : ℕ) (hm : 3 ≤ m) :
    (q3LowerNS m hm).mult = m := by
  apply le_antisymm
  · exact (q3LowerNS m hm).mult_le (x := m) (by
      change m % m = 0 ∨ 3 * m ≤ m
      simp) (by omega)
  · have hmem : (q3LowerNS m hm).mult ∈ (q3LowerNS m hm) :=
      (q3LowerNS m hm).mult_mem
    have hpos : 0 < (q3LowerNS m hm).mult := (q3LowerNS m hm).mult_pos
    change (q3LowerNS m hm).mult % m = 0 ∨ 3 * m ≤ (q3LowerNS m hm).mult at hmem
    by_contra hle
    have hlt : (q3LowerNS m hm).mult < m := by omega
    rcases hmem with hdiv | hge
    · have hzero : (q3LowerNS m hm).mult = 0 := by
        have hrew : (q3LowerNS m hm).mult % m = (q3LowerNS m hm).mult :=
          Nat.mod_eq_of_lt hlt
        omega
      omega
    · omega

lemma q3LowerNS_conductor (m : ℕ) (hm : 3 ≤ m) :
    (q3LowerNS m hm).conductor = 3 * m := by
  have hfrob : (q3LowerNS m hm).frob = 3 * m - 1 := by
    apply le_antisymm
    · have hnot : (q3LowerNS m hm).frob ∉ (q3LowerNS m hm) :=
        (q3LowerNS m hm).frob_not_mem
      change ¬ ((q3LowerNS m hm).frob % m = 0 ∨
        3 * m ≤ (q3LowerNS m hm).frob) at hnot
      omega
    · apply (q3LowerNS m hm).le_frob
      change ¬ ((3 * m - 1) % m = 0 ∨ 3 * m ≤ 3 * m - 1)
      rintro (hzero | hge)
      · have hmod : (3 * m - 1) % m = m - 1 := by
          have h : 3 * m - 1 = 2 * m + (m - 1) := by omega
          rw [h, Nat.mul_add_mod_self_right]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · omega
  unfold NS.conductor
  rw [hfrob]
  omega

lemma q3LowerNS_L (m : ℕ) (hm : 3 ≤ m) :
    (q3LowerNS m hm).L = ({0, m, 2 * m} : Finset ℕ) := by
  ext n
  rw [NS.mem_L]
  have hc := q3LowerNS_conductor m hm
  constructor
  · rintro ⟨hnS, hnc⟩
    rw [hc] at hnc
    change n % m = 0 ∨ 3 * m ≤ n at hnS
    have hdiv : n % m = 0 := by omega
    have hdecomp : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have hqle : n / m < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m)]
      exact hnc
    rw [hdiv, add_zero] at hdecomp
    have hqcases : n / m = 0 ∨ n / m = 1 ∨ n / m = 2 := by
      generalize hq : n / m = q at hqle ⊢
      omega
    rcases hqcases with hq | hq | hq
    · have hn0 : n = 0 := by rw [hq] at hdecomp; simpa using hdecomp
      simp [hn0]
    · have hnm : n = m := by rw [hq] at hdecomp; simpa using hdecomp
      simp [hnm]
    · have hn2 : n = 2 * m := by
        rw [hq] at hdecomp
        rw [Nat.mul_comm m 2] at hdecomp
        exact hdecomp
      simp [hn2]
  · intro hn
    have hn' : n = 0 ∨ n = m ∨ n = 2 * m := by simpa using hn
    rcases hn' with h0 | h1 | h2
    · rw [h0]
      constructor
      · change 0 % m = 0 ∨ 3 * m ≤ 0; simp
      · rw [hc]; omega
    · rw [h1]
      constructor
      · change m % m = 0 ∨ 3 * m ≤ m; simp
      · rw [hc]; omega
    · rw [h2]
      constructor
      · change (2 * m) % m = 0 ∨ 3 * m ≤ 2 * m
        left
        rw [show 2 * m = m * 2 by ring, Nat.mul_mod_right]
      · rw [hc]; omega

/-- Predicate for the upper-endpoint construction. -/
def q3UpperPred (m n : ℕ) : Prop :=
  n = 0 ∨ n = m ∨
    (∃ a ∈ Finset.Icc ((m + 1) / 2) (m - 2), n = m + a) ∨
    (2 * m ≤ n ∧ n ≤ 3 * m - 2) ∨
    3 * m ≤ n

lemma q3UpperPred_P3 {m n : ℕ} (h1 : 2 * m ≤ n) (h2 : n ≤ 3 * m - 2) :
    q3UpperPred m n := by
  unfold q3UpperPred
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))

lemma q3UpperPred_P4 {m n : ℕ} (h : 3 * m ≤ n) : q3UpperPred m n := by
  unfold q3UpperPred
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The upper-endpoint semigroup of multiplicity `m`. -/
noncomputable def q3UpperNS (m : ℕ) (hm : 3 ≤ m) : NS where
  carrier := {n : ℕ | q3UpperPred m n}
  zero_mem := by
    change q3UpperPred m 0
    exact Or.inl rfl
  add_mem := by
    intro a b ha hb
    change q3UpperPred m a at ha
    change q3UpperPred m b at hb
    change q3UpperPred m (a + b)
    unfold q3UpperPred at ha hb ⊢
    rcases ha with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨ha1, ha2⟩ | ha
    · simpa only [zero_add] using hb
    · rcases hb with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨hb1, hb2⟩ | hb
      · right; left; ring
      · apply q3UpperPred_P3 <;> omega
      · apply q3UpperPred_P3
        · have hy' := Finset.mem_Icc.mp hy
          omega
        · have hy' := Finset.mem_Icc.mp hy
          omega
      · apply q3UpperPred_P4; omega
      · apply q3UpperPred_P4; omega
    · rcases hb with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨hb1, hb2⟩ | hb
      · right; right; left; exact ⟨x, hx, by omega⟩
      · apply q3UpperPred_P3
        · have hx' := Finset.mem_Icc.mp hx
          omega
        · have hx' := Finset.mem_Icc.mp hx
          omega
      · apply q3UpperPred_P4
        have hx' := Finset.mem_Icc.mp hx
        have hy' := Finset.mem_Icc.mp hy
        omega
      · apply q3UpperPred_P4
        have hx' := Finset.mem_Icc.mp hx
        omega
      · apply q3UpperPred_P4
        have hx' := Finset.mem_Icc.mp hx
        omega
    · rcases hb with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨hb1, hb2⟩ | hb
      · apply q3UpperPred_P3 <;> omega
      · apply q3UpperPred_P4; omega
      · apply q3UpperPred_P4
        have hy' := Finset.mem_Icc.mp hy
        omega
      · apply q3UpperPred_P4; omega
      · apply q3UpperPred_P4; omega
    · rcases hb with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨hb1, hb2⟩ | hb
      · apply q3UpperPred_P4; omega
      · apply q3UpperPred_P4; omega
      · apply q3UpperPred_P4
        have hy' := Finset.mem_Icc.mp hy
        omega
      · apply q3UpperPred_P4; omega
      · apply q3UpperPred_P4; omega
  finite_compl := by
    apply (Set.finite_Iio (3 * m)).subset
    intro n hn
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hn ⊢
    by_contra h
    apply hn
    unfold q3UpperPred
    exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_of_not_gt h))))
  exists_gap := by
    refine ⟨1, ?_⟩
    change ¬ q3UpperPred m 1
    unfold q3UpperPred
    omega

lemma q3UpperNS_mult (m : ℕ) (hm : 3 ≤ m) :
    (q3UpperNS m hm).mult = m := by
  apply le_antisymm
  · exact (q3UpperNS m hm).mult_le (x := m) (by
      change q3UpperPred m m
      unfold q3UpperPred
      exact Or.inr (Or.inl rfl)) (by omega)
  · have hmem : (q3UpperNS m hm).mult ∈ (q3UpperNS m hm) :=
      (q3UpperNS m hm).mult_mem
    have hpos : 0 < (q3UpperNS m hm).mult := (q3UpperNS m hm).mult_pos
    change q3UpperPred m (q3UpperNS m hm).mult at hmem
    by_contra hle
    have hlt : (q3UpperNS m hm).mult < m := by omega
    unfold q3UpperPred at hmem
    rcases hmem with h0 | h1 | ⟨a, ha, hae⟩ | ⟨ha1, ha2⟩ | ha
    · omega
    · omega
    · have ha' := Finset.mem_Icc.mp ha
      omega
    · omega
    · omega

lemma q3UpperNS_conductor (m : ℕ) (hm : 3 ≤ m) :
    (q3UpperNS m hm).conductor = 3 * m := by
  have hfrob : (q3UpperNS m hm).frob = 3 * m - 1 := by
    apply le_antisymm
    · have hnot : (q3UpperNS m hm).frob ∉ (q3UpperNS m hm) :=
        (q3UpperNS m hm).frob_not_mem
      change ¬ q3UpperPred m (q3UpperNS m hm).frob at hnot
      unfold q3UpperPred at hnot
      omega
    · apply (q3UpperNS m hm).le_frob
      change ¬ q3UpperPred m (3 * m - 1)
      unfold q3UpperPred
      rintro (h0 | h1 | ⟨a, ha, hae⟩ | ⟨ha1, ha2⟩ | hlast)
      · omega
      · omega
      · have ha' := Finset.mem_Icc.mp ha
        omega
      · omega
      · omega
  unfold NS.conductor
  rw [hfrob]
  omega

lemma q3UpperNS_q (m : ℕ) (hm : 3 ≤ m) : (q3UpperNS m hm).q = 3 := by
  unfold NS.q
  rw [q3UpperNS_conductor m hm, q3UpperNS_mult m hm]
  have h : 3 * m + m - 1 = m * 3 + (m - 1) := by omega
  rw [h, Nat.mul_add_div (by omega : 0 < m)]
  have hdiv : (m - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv]

def q3UpperL (m : ℕ) : Finset ℕ :=
  ({0, m, 2 * m} : Finset ℕ) ∪
    ((Finset.Icc ((m + 1) / 2) (m - 2)).image (fun a => m + a)) ∪
    ((Finset.Icc 1 (m - 2)).image (fun a => 2 * m + a))

lemma q3UpperNS_L (m : ℕ) (hm : 3 ≤ m) :
    (q3UpperNS m hm).L = q3UpperL m := by
  ext n
  rw [NS.mem_L]
  have hc := q3UpperNS_conductor m hm
  constructor
  · rintro ⟨hnS, hnc⟩
    rw [hc] at hnc
    change q3UpperPred m n at hnS
    unfold q3UpperPred at hnS
    unfold q3UpperL
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Icc]
    rcases hnS with h0 | h1 | ⟨a, ha, hae⟩ | ⟨ha1, ha2⟩ | ha
    · left; left; left; omega
    · left; left; right; left; omega
    · left; right; exact ⟨a, Finset.mem_Icc.mp ha, by omega⟩
    · by_cases heq : n = 2 * m
      · left; left; right; right; omega
      · right
        refine ⟨n - 2 * m, ⟨by omega, by omega⟩, by omega⟩
    · omega
  · intro hn
    unfold q3UpperL at hn
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Icc] at hn
    constructor
    · change q3UpperPred m n
      rcases hn with h | h
      · rcases h with h012 | hA
        · rcases h012 with h0 | h1 | h2
          · rw [h0]; exact Or.inl rfl
          · rw [h1]; exact Or.inr (Or.inl rfl)
          · rw [h2]
            exact q3UpperPred_P3 (by omega) (by omega)
        · rcases hA with ⟨a, ha, hae⟩
          rw [← hae]
          exact Or.inr (Or.inr (Or.inl ⟨a, by simp only [Finset.mem_Icc]; exact ha, rfl⟩))
      · rcases h with ⟨a, ha, hae⟩
        rw [← hae]
        exact q3UpperPred_P3 (by omega) (by omega)
    · rw [hc]
      omega

lemma q3UpperL_card (m : ℕ) (hm : 3 ≤ m) :
    (q3UpperL m).card = m + 1 + (m - 2) / 2 := by
  unfold q3UpperL
  have hA : (Finset.Icc ((m + 1) / 2) (m - 2)).card = (m - 2) / 2 := by
    rw [Nat.card_Icc]
    omega
  have hB : (Finset.Icc 1 (m - 2)).card = m - 2 := by
    rw [Nat.card_Icc]
    omega
  have hdisj1 : Disjoint ({0, m, 2 * m} : Finset ℕ)
      ((Finset.Icc ((m + 1) / 2) (m - 2)).image (fun a => m + a)) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases Finset.mem_image.mp hxi with ⟨a, ha, hae⟩
    have ha' := Finset.mem_Icc.mp ha
    rcases hx with rfl | rfl | rfl <;> omega
  have hdisj2 : Disjoint ({0, m, 2 * m} : Finset ℕ)
      ((Finset.Icc 1 (m - 2)).image (fun a => 2 * m + a)) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases Finset.mem_image.mp hxi with ⟨a, ha, hae⟩
    have ha' := Finset.mem_Icc.mp ha
    rcases hx with rfl | rfl | rfl <;> omega
  have hdisj3 : Disjoint
      ((Finset.Icc ((m + 1) / 2) (m - 2)).image (fun a => m + a))
      ((Finset.Icc 1 (m - 2)).image (fun a => 2 * m + a)) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    rcases Finset.mem_image.mp hx with ⟨a, ha, hae⟩
    rcases Finset.mem_image.mp hxi with ⟨b, hb, hbe⟩
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  have hcard0 : ({0, m, 2 * m} : Finset ℕ).card = 3 := by
    have h0m : (0 : ℕ) ≠ m := by omega
    have h02 : (0 : ℕ) ≠ 2 * m := by omega
    have hm2 : m ≠ 2 * m := by omega
    simp [h0m, h02, hm2]
  have hcardA :
      ((Finset.Icc ((m + 1) / 2) (m - 2)).image (fun a => m + a)).card =
        (m - 2) / 2 := by
    rw [Finset.card_image_of_injective]
    · exact hA
    · intro a b hab
      dsimp at hab
      omega
  have hcardB :
      ((Finset.Icc 1 (m - 2)).image (fun a => 2 * m + a)).card = m - 2 := by
    rw [Finset.card_image_of_injective]
    · exact hB
    · intro a b hab
      dsimp at hab
      omega
  let A : Finset ℕ := ({0, m, 2 * m} : Finset ℕ)
  let B : Finset ℕ := (Finset.Icc ((m + 1) / 2) (m - 2)).image (fun a => m + a)
  let C : Finset ℕ := (Finset.Icc 1 (m - 2)).image (fun a => 2 * m + a)
  have hdisjAB : Disjoint A B := hdisj1
  have hdisjAC : Disjoint A C := hdisj2
  have hdisjBC : Disjoint B C := hdisj3
  have hcardA' : B.card = (m - 2) / 2 := hcardA
  have hcardB' : C.card = m - 2 := hcardB
  change (A ∪ B ∪ C).card = m + 1 + (m - 2) / 2
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro x hx hxC
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact (Finset.disjoint_left.mp hdisjAC) hxA hxC
    · exact (Finset.disjoint_left.mp hdisjBC) hxB hxC
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hdisjAB]
  change A.card + B.card + C.card = m + 1 + (m - 2) / 2
  change ({0, m, 2 * m} : Finset ℕ).card + B.card + C.card = m + 1 + (m - 2) / 2
  rw [hcard0, hcardA', hcardB']
  omega

lemma q3LowerL_card (m : ℕ) (hm : 3 ≤ m) :
    ({0, m, 2 * m} : Finset ℕ).card = 3 := by
  have h0m : (0 : ℕ) ≠ m := by omega
  have h02 : (0 : ℕ) ≠ 2 * m := by omega
  have hm2 : m ≠ 2 * m := by omega
  simp [h0m, h02, hm2]

/-- **Paper 16, `cor:q3Lbound` (lower endpoint attained)**: for every `m ≥ 3`
there is a depth-three numerical semigroup of multiplicity `m` with `|L| = 3`. -/
theorem cor_q3Lbound_lower_attained (m : ℕ) (hm : 3 ≤ m) :
    ∃ S : NS, S.mult = m ∧ S.q = 3 ∧ S.rho = 0 ∧ S.L.card = 3 := by
  refine ⟨q3LowerNS m hm, q3LowerNS_mult m hm, ?_, ?_, ?_⟩
  · unfold NS.q
    rw [q3LowerNS_conductor m hm, q3LowerNS_mult m hm]
    have h : 3 * m + m - 1 = m * 3 + (m - 1) := by omega
    rw [h, Nat.mul_add_div (by omega : 0 < m)]
    rw [Nat.div_eq_of_lt (by omega : m - 1 < m)]
  · unfold NS.rho
    rw [show (q3LowerNS m hm).q = 3 from by
      unfold NS.q
      rw [q3LowerNS_conductor m hm, q3LowerNS_mult m hm]
      have h : 3 * m + m - 1 = m * 3 + (m - 1) := by omega
      rw [h, Nat.mul_add_div (by omega : 0 < m)]
      rw [Nat.div_eq_of_lt (by omega : m - 1 < m)]]
    rw [q3LowerNS_conductor m hm, q3LowerNS_mult m hm]
    omega
  · rw [q3LowerNS_L m hm]
    exact q3LowerL_card m hm

/-- **Paper 16, `cor:q3Lbound` (upper endpoint attained)**: for every `m ≥ 3`
there is a depth-three numerical semigroup of multiplicity `m` with
`|L| = ⌊3m/2⌋`. -/
theorem cor_q3Lbound_upper_attained (m : ℕ) (hm : 3 ≤ m) :
    ∃ S : NS, S.mult = m ∧ S.q = 3 ∧ S.rho = 0 ∧ S.L.card = (3 * m) / 2 := by
  refine ⟨q3UpperNS m hm, q3UpperNS_mult m hm, q3UpperNS_q m hm, ?_, ?_⟩
  · unfold NS.rho
    rw [q3UpperNS_q m hm, q3UpperNS_mult m hm, q3UpperNS_conductor m hm]
    omega
  · rw [q3UpperNS_L m hm, q3UpperL_card m hm]
    omega

/-- **Paper 16, `prop:momentfalse` (complete statement)**: each of the four
claims in the proposition is false. -/
theorem prop_momentfalse :
    (¬ (∀ S : NS, _root_.Paper16.Moments.tau S.gapMomentSequence 4 ≤ 0)) ∧
    (¬ (∀ S : NS, 0 < _root_.Paper16.Moments.tau S.gapMomentSequence 5)) ∧
    MomentFalseMuHat ∧ MomentFalseW0 := by
  refine ⟨prop_momentfalse_tau45.1, prop_momentfalse_tau45.2, ?_, ?_⟩
  · exact prop_momentfalse_muhat
  · exact prop_momentfalse_moments

end

end Paper16
end NumericalSemigroup

