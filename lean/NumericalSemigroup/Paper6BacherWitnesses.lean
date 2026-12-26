import NumericalSemigroup.Paper6Bacher

set_option maxRecDepth 100000

/-!
# Paper 6: concrete Bacher witnesses and `prop:ordinaryfail`

The two `BacherData` instances `bacher18` and `bacher78` are the semigroups
of Examples `ex:q1810` and `ex:q785` in Paper 6 v3.  All numeric fields are
checked by kernel `decide`/`norm_num`; no `native_decide` is used.
-/

open scoped BigOperators
open NumericalSemigroup
open BacherOrdinaryFail

namespace BacherOrdinaryFail

/-- Bacher's depth-18, `n = 10` witness. -/
def bacher18 : BacherData where
  h := 16
  r := 9
  B := 17
  a := 19
  ap := 13
  bp := 11
  q := 18
  d := 410338673
  m := 105046700315
  g := 124332617951
  c := 1890840605670
  hr2 := by decide
  hB2 := by decide
  hhB := by decide
  hh2 := by decide
  hm2 := by decide
  hc2 := by decide
  hmc := by decide
  hq4 := by decide
  hc_eq := by decide
  hd_eq := by decide
  hg_eq := by decide
  hc_def := by decide
  hg_gt_m := by decide
  hgd_lt_2m := by decide
  hhd_lt_m := by decide
  hlevel_h := by decide
  hlevel_bound := by decide
  hres_disjoint := by decide
  hres_lt := by decide
  hrem_h := by decide
  hnext := by decide

/-- Bacher's depth-78, `n = 5` witness. -/
def bacher78 : BacherData where
  h := 73
  r := 4
  B := 74
  a := 79
  ap := 66
  bp := 61
  q := 78
  d := 5476
  m := 29181738
  g := 31574761
  c := 2276175564
  hr2 := by decide
  hB2 := by decide
  hhB := by decide
  hh2 := by decide
  hm2 := by decide
  hc2 := by decide
  hmc := by decide
  hq4 := by decide
  hc_eq := by decide
  hd_eq := by decide
  hg_eq := by decide
  hc_def := by decide
  hg_gt_m := by decide
  hgd_lt_2m := by decide
  hhd_lt_m := by decide
  hlevel_h := by decide
  hlevel_bound := by decide
  hres_disjoint := by decide
  hres_lt := by decide
  hrem_h := by decide
  hnext := by decide

namespace Paper6Bacher

open BacherOrdinaryFail

lemma bacher18_L : bacher18.NS.L.card = 3363140 := by
  rw [bacher18.L_card_eq_sum]
  decide

lemma bacher18_dq : bacher18.NS.dq = 2042975 := by
  rw [bacher18.dq_eq_choose]
  decide

lemma bacher18_W0 : bacher18.NS.W0 = -3142150 := by
  unfold NS.W0
  rw [bacher18.Pleft_card_eq, bacher18.q_eq, bacher18.rho_eq,
    bacher18_L, bacher18_dq]
  dsimp only [bacher18]
  norm_num

lemma bacher18_Phi : FinalConditional.Phi 18 10 = -3124450 := by
  rw [GeneralProfileBands.Phi_closed_form 18 10 (by norm_num)]
  decide

lemma bacher18_W0_lt_Phi :
    bacher18.NS.W0 < FinalConditional.Phi 18 10 := by
  rw [bacher18_W0, bacher18_Phi]
  norm_num

lemma bacher78_L : bacher78.NS.L.card = 20777601 := by
  rw [bacher78.L_card_eq_sum]
  decide

lemma bacher78_dq : bacher78.NS.dq = 1353275 := by
  rw [bacher78.dq_eq_choose]
  decide

lemma bacher78_W0 : bacher78.NS.W0 = -1667445 := by
  unfold NS.W0
  rw [bacher78.Pleft_card_eq, bacher78.q_eq, bacher78.rho_eq,
    bacher78_L, bacher78_dq]
  dsimp only [bacher78]
  norm_num

lemma bacher78_Phi : FinalConditional.Phi 78 5 = -1663715 := by
  rw [GeneralProfileBands.Phi_closed_form 78 5 (by norm_num)]
  decide

lemma bacher78_W0_lt_Phi :
    bacher78.NS.W0 < FinalConditional.Phi 78 5 := by
  rw [bacher78_W0, bacher78_Phi]
  norm_num

/-- **Proposition `prop:ordinaryfail`** of Paper 6 v3, with the two Bacher
semigroups. -/
theorem paper6_prop_ordinaryfail : Paper6Audit.Statement_prop_ordinaryfail := by
  constructor
  · refine ⟨bacher18.NS, bacher18.q_eq, ?_, ?_, bacher18.rho_eq, bacher18_W0_lt_Phi⟩
    · rw [bacher18.Pleft_card_eq]; rfl
    · exact bacher18.Pleft_eq_firstLevelPrims
  · refine ⟨bacher78.NS, bacher78.q_eq, ?_, ?_, bacher78.rho_eq, bacher78_W0_lt_Phi⟩
    · rw [bacher78.Pleft_card_eq]; rfl
    · exact bacher78.Pleft_eq_firstLevelPrims

end Paper6Bacher

end BacherOrdinaryFail
