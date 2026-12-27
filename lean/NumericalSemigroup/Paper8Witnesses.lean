import NumericalSemigroup.Paper6BacherWitnesses
import NumericalSemigroup.Paper6StrongFail
import NumericalSemigroup.Paper8Q12Rho3074
import NumericalSemigroup.Paper8Q20Rho278

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# Paper 8: the strong-failure threshold

The two Bacher examples give an unconditional proof that the least `rho` of a
concentrated strong failure is zero.  New kernel-certified Apéry tables give
the exact `(12,5)` and `(20,3)` strong-only witnesses with `rho = 3074` and
`278`; the existing structural `(14,4)` certificate supplies `rho = 913`.

Restricted minimality is deliberately separated from the witness theorem.
The three `Saturated*Minimality` propositions below are explicit statements
about exact saturated realizations of the activation paths used by the
project's finite searches.  They are hypotheses of the final assembly, never
axioms.
-/

open scoped BigOperators
open NumericalSemigroup
open BacherOrdinaryFail
open BacherOrdinaryFail.Paper6Bacher

namespace Paper8Witnesses

/-- A strong-only witness with its exact depth, left-primitive count, `rho`,
`W0`, and strong defect. -/
def StrongOnlyWitnessAt (q n rho : ℕ) (w0 defect : ℤ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ S.rho = rho ∧
    Paper6Audit.Concentrated S ∧ S.W0 = w0 ∧
    S.W0 - (S.rho : ℤ) - FinalConditional.Phi q n = defect ∧
    FinalConditional.Phi q n ≤ S.W0 ∧
    S.W0 - (S.rho : ℤ) < FinalConditional.Phi q n

/-! ## `prop:rhomin`: the two Bacher witnesses and the exact minimum -/

lemma bacher18_concentrated : Paper6Audit.Concentrated bacher18.NS :=
  bacher18.Pleft_eq_firstLevelPrims

lemma bacher78_concentrated : Paper6Audit.Concentrated bacher78.NS :=
  bacher78.Pleft_eq_firstLevelPrims

lemma bacher18_Pleft_card : bacher18.NS.Pleft.card = 10 := by
  rw [bacher18.Pleft_card_eq]
  decide

lemma bacher78_Pleft_card : bacher78.NS.Pleft.card = 5 := by
  rw [bacher78.Pleft_card_eq]
  decide

lemma bacher18_strong_defect : bacher18.NS.W0 - (bacher18.NS.rho : ℤ) -
    FinalConditional.Phi 18 10 = -17700 := by
  rw [bacher18_W0, bacher18.rho_eq, bacher18_Phi]
  norm_num

lemma bacher78_strong_defect : bacher78.NS.W0 - (bacher78.NS.rho : ℤ) -
    FinalConditional.Phi 78 5 = -3730 := by
  rw [bacher78_W0, bacher78.rho_eq, bacher78_Phi]
  norm_num

lemma bacher18_invariants :
    bacher18.NS.q = 18 ∧ bacher18.NS.Pleft.card = 10 ∧
    bacher18.NS.rho = 0 ∧ bacher18.NS.L.card = 3363140 ∧
    bacher18.NS.dq = 2042975 ∧ bacher18.NS.W0 = -3142150 ∧
    FinalConditional.Phi 18 10 = -3124450 ∧
    bacher18.NS.W0 < FinalConditional.Phi 18 10 :=
  ⟨bacher18.q_eq, bacher18_Pleft_card, bacher18.rho_eq,
    bacher18_L, bacher18_dq, bacher18_W0, bacher18_Phi,
    bacher18_W0_lt_Phi⟩

lemma bacher78_invariants :
    bacher78.NS.q = 78 ∧ bacher78.NS.Pleft.card = 5 ∧
    bacher78.NS.rho = 0 ∧ bacher78.NS.L.card = 20777601 ∧
    bacher78.NS.dq = 1353275 ∧ bacher78.NS.W0 = -1667445 ∧
    FinalConditional.Phi 78 5 = -1663715 ∧
    bacher78.NS.W0 < FinalConditional.Phi 78 5 :=
  ⟨bacher78.q_eq, bacher78_Pleft_card, bacher78.rho_eq,
    bacher78_L, bacher78_dq, bacher78_W0, bacher78_Phi,
    bacher78_W0_lt_Phi⟩

/-- **Proposition `prop:rhomin`.** Zero is the least possible `rho` among
concentrated failures of `W0-rho ≥ Phi`. -/
theorem prop_rhomin : IsLeast
    {r : ℕ | ∃ S : NS, Paper6Audit.Concentrated S ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi S.q S.Pleft.card ∧
      r = S.rho} 0 := by
  constructor
  · refine ⟨bacher18.NS, bacher18_concentrated, ?_, bacher18.rho_eq.symm⟩
    have hq : bacher18.NS.q = 18 := bacher18.q_eq
    have hp : bacher18.NS.Pleft.card = 10 := bacher18_Pleft_card
    rw [hq, hp, bacher18.rho_eq]
    simpa using bacher18_W0_lt_Phi
  · intro r hr
    exact Nat.zero_le r

/-! ## The exact `(14,4)` invariant and strong-only statements -/

lemma strong14_W0 : Paper6StrongFail14.S14.W0 = 355 := by
  have h := Paper6StrongFail14.W0_sub_rho14
  rw [Paper6StrongFail14.S14_rho] at h
  omega

lemma strong14_defect : Paper6StrongFail14.S14.W0 -
    (Paper6StrongFail14.S14.rho : ℤ) - FinalConditional.Phi 14 4 = -14 := by
  rw [strong14_W0, Paper6StrongFail14.S14_rho, Paper6StrongFail14.Phi14_4]
  norm_num

lemma strong14_only : FinalConditional.Phi 14 4 ≤ Paper6StrongFail14.S14.W0 ∧
    Paper6StrongFail14.S14.W0 - (Paper6StrongFail14.S14.rho : ℤ) <
      FinalConditional.Phi 14 4 := by
  rw [strong14_W0, Paper6StrongFail14.S14_rho, Paper6StrongFail14.Phi14_4]
  norm_num

lemma strong14_invariants : Paper6StrongFail14.S14.mult = 1125 ∧
    Paper6StrongFail14.S14.conductor = 14837 ∧
    Paper6StrongFail14.S14.q = 14 ∧ Paper6StrongFail14.S14.rho = 913 ∧
    Paper6StrongFail14.S14.Pleft.card = 4 ∧
    Paper6StrongFail14.S14.L.card = 1453 ∧
    Paper6StrongFail14.S14.dq = 455 ∧ Paper6StrongFail14.S14.W0 = 355 ∧
    FinalConditional.Phi 14 4 = -544 :=
  ⟨Paper6StrongFail14.S14_mult, Paper6StrongFail14.S14_conductor,
    Paper6StrongFail14.S14_q, Paper6StrongFail14.S14_rho,
    Paper6StrongFail14.Pleft_card, Paper6StrongFail14.L_card_14,
    Paper6StrongFail14.dq_eq_455, strong14_W0, Paper6StrongFail14.Phi14_4⟩

/-! ## The three unconditional strong-only witnesses -/

lemma strong12_witness : StrongOnlyWitnessAt 12 5 3074 1727 (-7) := by
  let S := Q12Rho3074.data.NS
  have hc : Paper5StrongFail.IsConcentrated S := Q12Rho3074.concentrated
  have hq2 : 2 ≤ S.q := by rw [Q12Rho3074.q]; norm_num
  refine ⟨S, Q12Rho3074.q, Q12Rho3074.Pleft_card, Q12Rho3074.rho,
    Paper6StrongFail.concentrated_of_paper5 hq2 hc, Q12Rho3074.W0,
    Q12Rho3074.strong_defect, Q12Rho3074.strong_only.1,
    Q12Rho3074.strong_only.2⟩

lemma strong14_witness : StrongOnlyWitnessAt 14 4 913 355 (-14) :=
  ⟨Paper6StrongFail14.S14, Paper6StrongFail14.S14_q,
    Paper6StrongFail14.Pleft_card, Paper6StrongFail14.S14_rho,
    Paper6StrongFail14.concentrated14, strong14_W0, strong14_defect,
    strong14_only.1, strong14_only.2⟩

lemma strong20_witness : StrongOnlyWitnessAt 20 3 278 72 (-5) := by
  let S := Q20Rho278.data.NS
  have hc : Paper5StrongFail.IsConcentrated S := Q20Rho278.concentrated
  have hq2 : 2 ≤ S.q := by rw [Q20Rho278.q]; norm_num
  refine ⟨S, Q20Rho278.q, Q20Rho278.Pleft_card, Q20Rho278.rho,
    Paper6StrongFail.concentrated_of_paper5 hq2 hc, Q20Rho278.W0,
    Q20Rho278.strong_defect, Q20Rho278.strong_only.1,
    Q20Rho278.strong_only.2⟩

/-- The unconditional part of **Proposition `prop:strongonly`**. -/
theorem prop_strongonly_witnesses :
    StrongOnlyWitnessAt 12 5 3074 1727 (-7) ∧
    StrongOnlyWitnessAt 14 4 913 355 (-14) ∧
    StrongOnlyWitnessAt 20 3 278 72 (-5) :=
  ⟨strong12_witness, strong14_witness, strong20_witness⟩

/-- The exact generator/conductor table of **Proposition `prop:strongonly`**. -/
lemma strongonly_generators :
    (Q12Rho3074.data.NS.Pleft = {4153, 5025, 5028, 5083, 5091} ∧
      Q12Rho3074.data.NS.conductor = 46762) ∧
    (Paper6StrongFail14.S14.Pleft = {1125, 1316, 1327, 1330} ∧
      Paper6StrongFail14.S14.conductor = 14837) ∧
    (Q20Rho278.data.NS.Pleft = {339, 379, 380} ∧
      Q20Rho278.data.NS.conductor = 6502) := by
  refine ⟨⟨Q12Rho3074.Pleft, Q12Rho3074.conductor⟩, ?_, ?_⟩
  · refine ⟨?_, Paper6StrongFail14.S14_conductor⟩
    rw [Paper6StrongFail14.Pleft14_eq]
    rfl
  · exact ⟨Q20Rho278.Pleft, Q20Rho278.conductor⟩

/-! ## Explicit exact-saturated search statements -/

/-- Sum of the shifts in a symmetric multiset. -/
def shiftSum {n r : ℕ} (t : Fin n → ℕ) (s : Sym (Fin n) r) : ℕ :=
  ∑ i : Fin n, (s : Multiset (Fin n)).count i * t i

/-- Collision-freeness of all multiset sums of degrees `0,...,R`, including
cross-degree collisions and the zero sum. -/
def CollisionFreeUpTo (m R n : ℕ) (t : Fin n → ℕ) : Prop :=
  Function.Injective (fun x : (r : Fin (R + 1)) × Sym (Fin n) r.1 =>
    shiftSum t x.2 % m)

/-- The level-window condition `k ≤ r*(t/m)+rho/m < k+1`, in integers. -/
def SatWindow (m rho r k t : ℕ) : Prop :=
  k * m ≤ r * t + rho ∧ r * t + rho < (k + 1) * m

/-- Activation path of saturated `P20`: degrees `2..9` at carry one and
`10..18` at carry two. -/
def P20Active : List (ℕ × ℕ) :=
  (List.range 8).map (fun i => (i + 2, 1)) ++
    (List.range 9).map (fun i => (i + 10, 2))

/-- Activation path of saturated `P14`: degrees `2..6` at carry one and
`7..12` at carry two. -/
def P14Active : List (ℕ × ℕ) :=
  (List.range 5).map (fun i => (i + 2, 1)) ++
    (List.range 6).map (fun i => (i + 7, 2))

/-- Activation path of saturated `P*`: degrees `2..5` at carry one and
`6..10` at carry two. -/
def PStarActive : List (ℕ × ℕ) :=
  (List.range 4).map (fun i => (i + 2, 1)) ++
    (List.range 5).map (fun i => (i + 6, 2))

/-- An exact strong-only realization of a saturated family.  The generator
carrier, the exact level windows and full collision-freeness are all part of
the statement; no external search result is assumed by this definition. -/
def SaturatedFamilyFailure (q n R : ℕ) (active : List (ℕ × ℕ))
    (m rho : ℕ) (t : Fin (n - 1) → ℕ) : Prop :=
  2 ≤ m ∧ rho < m ∧
  (∀ i, 0 < t i ∧ t i < m - rho) ∧
  Nat.Coprime m ((List.ofFn t).foldl Nat.gcd 0) ∧
  (∀ i, ∀ rk ∈ active, SatWindow m rho rk.1 rk.2 (t i)) ∧
  CollisionFreeUpTo m R (n - 1) t ∧
  ∃ S : NS, S.q = q ∧ S.rho = rho ∧ S.mult = m ∧
    S.carrier = AperyCertificate.genCarrier
      (m :: List.ofFn (fun i => m + t i)) (q * m - rho) ∧
    S.Pleft.card = n ∧ Paper6Audit.Concentrated S ∧
    FinalConditional.Phi q n ≤ S.W0 ∧
    S.W0 - (S.rho : ℤ) < FinalConditional.Phi q n

/-- Exact finite-search statement: no saturated `P20` strong-only realization
has `rho < 278`. -/
def SaturatedP20Minimality : Prop :=
  ∀ (m rho : ℕ) (t : Fin 2 → ℕ),
    SaturatedFamilyFailure 20 3 18 P20Active m rho t → 278 ≤ rho

/-- Exact finite-search statement: no saturated `P14` strong-only realization
has `rho < 913`. -/
def SaturatedP14Minimality : Prop :=
  ∀ (m rho : ℕ) (t : Fin 3 → ℕ),
    SaturatedFamilyFailure 14 4 12 P14Active m rho t → 913 ≤ rho

/-- Exact finite-search statement: no saturated `P*` strong-only realization
has `rho < 3074`. -/
def SaturatedPStarMinimality : Prop :=
  ∀ (m rho : ℕ) (t : Fin 4 → ℕ),
    SaturatedFamilyFailure 12 5 10 PStarActive m rho t → 3074 ≤ rho

/-- **Proposition `prop:strongonly`**, with the three restricted ledger
searches as explicit hypotheses. -/
theorem prop_strongonly_of_searches
    (h20 : SaturatedP20Minimality)
    (h14 : SaturatedP14Minimality)
    (hstar : SaturatedPStarMinimality) :
    (StrongOnlyWitnessAt 12 5 3074 1727 (-7) ∧
      StrongOnlyWitnessAt 14 4 913 355 (-14) ∧
      StrongOnlyWitnessAt 20 3 278 72 (-5)) ∧
    (SaturatedP20Minimality ∧ SaturatedP14Minimality ∧
      SaturatedPStarMinimality) ∧ 278 < 913 ∧ 913 < 3074 := by
  exact ⟨prop_strongonly_witnesses, ⟨h20, h14, hstar⟩, by norm_num, by norm_num⟩

end Paper8Witnesses

#print axioms Paper8Witnesses.prop_rhomin
#print axioms Paper8Witnesses.prop_strongonly_witnesses
#print axioms Paper8Witnesses.strongonly_generators
#print axioms Paper8Witnesses.prop_strongonly_of_searches
#print axioms Paper8Witnesses.SaturatedP20Minimality
#print axioms Paper8Witnesses.SaturatedP14Minimality
#print axioms Paper8Witnesses.SaturatedPStarMinimality
