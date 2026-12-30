import NumericalSemigroup.Paper12SupportWitnesses

/-! # Paper 18: the exact collision example -/

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.Paper18.Collision

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

/-- The free-chamber objective for two level-two offsets.  The pair `(a,b)`
represents actual generator values; `rho/m` is alpha and `(a-m)/m`,
`(b-m)/m` are the effective offsets.  Multiset sums are counted separately,
including collisions. -/
def freeChamberValue (q m rho a b : ℕ) : ℤ :=
  6 * ((q : ℤ) - 1) - 6 +
    ∑ r ∈ Finset.Icc 2 q, ∑ k ∈ Finset.range (r + 1),
      if (k * a + (r - k) * b + rho) / m ≤ q then
        (3 * ((q : ℤ) - (((k * a + (r - k) * b + rho) / m : ℕ) : ℤ)) - q)
      else 0

/-- Direct substitution for `(q,m,rho,a,b)=(10,101,50,160,240)`. -/
theorem freeChamberValue_eq_nine : freeChamberValue 10 101 50 160 240 = 9 := by
  norm_num [freeChamberValue, Finset.sum_Icc_succ_top, Finset.sum_range_succ]

namespace data

def wL : List ℕ := [0,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,720,1024,1025,1026,320,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,640,1045,1046,1047,240,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,960,961,962,963,560,965,966,967,160,969,970,971,972,973,974,975,976,977,978,979,980,880,982,983,984,480,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,800,1003,1004,1005,400,1007,1008,1009]

def reps : List (List ℕ) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[240,160,160,160],[],[],[],[160,160],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[160,160,160,160],[],[],[],[240],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[240,160,160],[],[],[],[160],[],[],[],[],[],[],[],[],[],[],[],[],[240,160,160,160,160],[],[],[],[160,160,160],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[160,160,160,160,160],[],[],[],[240,160],[],[],[]]

def generated : Paper8Witnesses.GeneratedData where
  m := 101
  gs := [101, 160, 240]
  C := 960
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

lemma mult : generated.NS.mult = 101 := generated.mult
lemma conductor : generated.NS.conductor = 960 := generated.conductor
lemma q : generated.NS.q = 10 := by rw [generated.q]; decide
lemma rho : generated.NS.rho = 50 := by rw [generated.rho]; decide

lemma Pleft : generated.NS.Pleft = {101, 160, 240} := by
  have hP := Paper28.Saturation.Pleft_eq_filter generated.NS generated.w
    generated.apery 101 generated.mult wL (fun r => rfl)
  rw [hP, conductor]
  decide

def G₁ : Finset ℕ := {101}
def G₂ : Finset ℕ := {160, 240}

lemma Pleft_union : generated.NS.Pleft = G₁ ∪ G₂ := by rw [Pleft]; decide

lemma level_one : ∀ x ∈ G₁, generated.NS.inLevel 1 x := by
  intro x hx
  simp only [G₁, Finset.mem_singleton] at hx
  subst x
  unfold NS.inLevel
  rw [mult, rho]
  decide

lemma level_two : ∀ x ∈ G₂, generated.NS.inLevel 2 x := by
  intro x hx
  simp only [G₂, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · unfold NS.inLevel
    rw [mult, rho]
    decide
  · unfold NS.inLevel
    rw [mult, rho]
    decide

lemma profile_and_n :
    Paper12.Support.Profile generated.NS 10 1 2 ∧ generated.NS.Pleft.card = 3 := by
  have h := Paper12.Support.profile_of_Pleft_levels_one_two_card q Pleft_union
    level_one level_two (by norm_num)
  simpa [G₁, G₂] using h

lemma profile : Paper12.Support.Profile generated.NS 10 1 2 := profile_and_n.1
lemma n : generated.NS.Pleft.card = 3 := profile_and_n.2
lemma p_two : generated.NS.p 2 = 2 := profile.2.2.1
lemma p_zero (j : ℕ) (hj : 3 ≤ j) (hjq : j < 10) : generated.NS.p j = 0 :=
  profile.2.2.2 j hj hjq

lemma Lp : GeneralProfileBands.Lp generated.NS = 2 := by
  unfold GeneralProfileBands.Lp
  rw [q]
  norm_num [Finset.sum_Icc_succ_top]
  rw [p_two]
  norm_num [p_zero 3, p_zero 4, p_zero 5, p_zero 6, p_zero 7, p_zero 8, p_zero 9]

lemma L_card : generated.NS.L.card = 58 := by
  rw [generated.L_card]
  decide

lemma dq : generated.NS.dq = 13 := by
  rw [generated.dq_count]
  decide

lemma W0 : generated.NS.W0 = 94 := by
  unfold NS.W0
  rw [n, L_card, q, dq, rho]
  norm_num

lemma W0_sub_rho : generated.NS.W0 - (generated.NS.rho : ℤ) = 44 := by
  rw [W0, rho]
  norm_num

end data

/-- **Paper 18 `prop:collision`.**  The semigroup is the existing
`GeneratedData.NS`, hence definitionally
`〈101,160,240〉 ∪ [960,∞)`. -/
theorem prop_collision :
    data.generated.NS.mult = 101 ∧ data.generated.NS.conductor = 960 ∧
    data.generated.NS.q = 10 ∧ data.generated.NS.Pleft.card = 3 ∧
    Paper12.Support.Profile data.generated.NS 10 1 2 ∧
    GeneralProfileBands.Lp data.generated.NS = 2 ∧
    data.generated.NS.L.card = 58 ∧ data.generated.NS.dq = 13 ∧
    data.generated.NS.W0 = 94 ∧
    data.generated.NS.W0 - (data.generated.NS.rho : ℤ) = 44 ∧
    3 * 160 = 2 * 240 ∧ 3 * 160 = 480 ∧
    freeChamberValue 10 101 50 160 240 = 9 ∧
    freeChamberValue 10 101 50 160 240 <
      data.generated.NS.W0 - (data.generated.NS.rho : ℤ) := by
  refine ⟨data.mult, data.conductor, data.q, data.n, data.profile,
    data.Lp, data.L_card, data.dq, data.W0, data.W0_sub_rho,
    by norm_num, by norm_num, freeChamberValue_eq_nine, ?_⟩
  rw [freeChamberValue_eq_nine, data.W0_sub_rho]
  norm_num

end NumericalSemigroup.Paper18.Collision

#print axioms NumericalSemigroup.Paper18.Collision.freeChamberValue_eq_nine
#print axioms NumericalSemigroup.Paper18.Collision.data.Pleft
#print axioms NumericalSemigroup.Paper18.Collision.data.profile
#print axioms NumericalSemigroup.Paper18.Collision.prop_collision
