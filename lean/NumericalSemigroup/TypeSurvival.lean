import NumericalSemigroup.SemigroupInterval
import NumericalSemigroup.Q6CheckBridge

/-!
# Membership of semigroup types in `rawRich` and `richTypes`

This file proves that the level count vector of a chosen representation of
a stratum element `x ∈ gStratum S Pleft j r` (with `2 ≤ j ≤ 6`,
`2 ≤ r ≤ 6`) appears in `Q6Checker.countVectors`, has positive capacity,
and survives `finishType` in the cell containing `α = ρ / m`.  It also
defines the canonical type-index map used to partition strata into type
fibers.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

/-! ## The profile list and its `bCount` values -/

/-- The profile list `(p_1,p_2,p_3,p_4)` of a depth-six semigroup. -/
def prof (S : NS) : List Nat := [S.p 1, S.p 2, S.p 3, S.p 4]

lemma nOf_prof (S : NS) :
    nOf (prof S) = S.p 1 + S.p 2 + S.p 3 + S.p 4 := by
  simp [nOf, prof]

lemma bCount_prof_one (S : NS) : bCount (prof S) 1 = S.p 1 - 1 := by
  simp [bCount, prof]

lemma bCount_prof_two (S : NS) : bCount (prof S) 2 = S.p 2 := by
  norm_num [bCount, prof]

lemma bCount_prof_three (S : NS) : bCount (prof S) 3 = S.p 3 := by
  norm_num [bCount, prof]

lemma bCount_prof_four (S : NS) : bCount (prof S) 4 = S.p 4 := by
  norm_num [bCount, prof]

lemma bCount_prof_eq_card {S : NS} (hq : S.q = 6) {u : Nat}
    (hu1 : 1 ≤ u) (hu4 : u ≤ 4) :
    bCount (prof S) u = (Bpart S u).card := by
  interval_cases u
  · rw [bCount_prof_one, card_Bpart_one hq]
  · rw [bCount_prof_two, card_Bpart hq (by norm_num) (by norm_num)]
  · rw [bCount_prof_three, card_Bpart hq (by norm_num) (by norm_num)]
  · rw [bCount_prof_four, card_Bpart hq (by norm_num) (by norm_num)]

/-- `capFactor b c` is positive whenever `c = 0` or `b > 0`. -/
lemma capFactor_pos {b c : Nat} (h : c = 0 ∨ 0 < b) : 0 < capFactor b c := by
  unfold capFactor
  by_cases hc : c = 0
  · simp [hc]
  · have hbpos : 0 < b := h.resolve_left hc
    have hbne : b ≠ 0 := Nat.ne_of_gt hbpos
    simp only [hc, hbne, ite_false]
    rw [nchoose_eq_natChoose]
    exact Nat.choose_pos (by omega)

/-- The capacity of the actual level count vector of a multiset over `B` is
positive. -/
lemma cvCap_prof_pos {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {r : Nat} {m : Sym Nat r}
    (hm : ∀ a ∈ (m : Multiset Nat), a ∈ Bset S) :
    0 < cvCap (prof S) (levelCounts S m).1 (levelCounts S m).2.1
      (levelCounts S m).2.2.1 (levelCounts S m).2.2.2 := by
  have hpos : ∀ u ∈ Finset.Icc 1 4,
      0 < capFactor (bCount (prof S) u)
        (Multiset.count u ((m : Multiset Nat).map (lvlOf S))) := by
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    by_cases hc : Multiset.count u ((m : Multiset Nat).map (lvlOf S)) = 0
    · exact capFactor_pos (Or.inl hc)
    · have hcpos : 0 < Multiset.count u ((m : Multiset Nat).map (lvlOf S)) :=
        Nat.pos_of_ne_zero hc
      rw [Multiset.count_pos] at hcpos
      rw [Multiset.mem_map] at hcpos
      rcases hcpos with ⟨a, ha, hae⟩
      have hmemB : a ∈ Bset S := hm a ha
      have hmemBp : a ∈ Bpart S u := mem_Bpart.mpr ⟨hmemB, hae⟩
      have hcardpos : 0 < (Bpart S u).card := Finset.card_pos.mpr ⟨a, hmemBp⟩
      have hbcount : bCount (prof S) u = (Bpart S u).card :=
        bCount_prof_eq_card hq hu'.1 hu'.2
      exact capFactor_pos (Or.inr (by omega))
  unfold cvCap levelCounts
  simp only [Prod.fst, Prod.snd]
  repeat' apply Nat.mul_pos
  · exact hpos 1 (by simp)
  · exact hpos 2 (by simp)
  · exact hpos 3 (by simp)
  · exact hpos 4 (by simp)

/-! ## Completeness of `countVectors` -/

lemma countVectors_complete :
    ∀ r : Fin 7, ∀ c1 : Fin 7, ∀ c2 : Fin 7, ∀ c3 : Fin 7, ∀ c4 : Fin 7,
      (2 ≤ r.val ∧ r.val ≤ 6 ∧ c1.val + c2.val + c3.val + c4.val = r.val) →
        (r.val, c1.val, c2.val, c3.val, c4.val) ∈ countVectors := by
  decide

lemma mem_countVectors {r c1 c2 c3 c4 : Nat}
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (hsum : c1 + c2 + c3 + c4 = r) :
    (r, c1, c2, c3, c4) ∈ countVectors := by
  have h1 : c1 ≤ 6 := by omega
  have h2 : c2 ≤ 6 := by omega
  have h3 : c3 ≤ 6 := by omega
  have h4 : c4 ≤ 6 := by omega
  have hr : r ≤ 6 := hr6
  exact countVectors_complete ⟨r, by omega⟩ ⟨c1, by omega⟩ ⟨c2, by omega⟩
    ⟨c3, by omega⟩ ⟨c4, by omega⟩ ⟨hr2, hr6, hsum⟩

/-! ## `rawRich` membership -/

lemma mem_rawRich_iff {p : List Nat} {R : Rich} :
    R ∈ rawRich p ↔
      (R.r, R.c1, R.c2, R.c3, R.c4) ∈ countVectors ∧
      R.cap = cvCap p R.c1 R.c2 R.c3 R.c4 ∧
      R.S = R.c1 + 2 * R.c2 + 3 * R.c3 + 4 * R.c4 ∧
      R.n1 = R.c1 ∧ 0 < R.cap := by
  unfold rawRich
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hopt⟩
    rcases t with ⟨r, c1, c2, c3, c4⟩
    dsimp only at hopt
    by_cases hcap : cvCap p c1 c2 c3 c4 = 0
    · simp [hcap] at hopt
    · simp only [hcap, ite_false, Option.some.injEq] at hopt
      subst hopt
      refine ⟨ht, rfl, ?_, rfl, ?_⟩
      · ring
      · exact Nat.pos_of_ne_zero hcap
  · rintro ⟨hmem, hcap, hS, hn1, hpos⟩
    refine ⟨(R.r, R.c1, R.c2, R.c3, R.c4), hmem, ?_⟩
    have hpos' : 0 < cvCap p R.c1 R.c2 R.c3 R.c4 := by rwa [hcap] at hpos
    have hcapne : cvCap p R.c1 R.c2 R.c3 R.c4 ≠ 0 := Nat.ne_of_gt hpos'
    simp only [hcapne, ite_false]
    congr 1
    cases R
    simp_all

/-! ## `finishType` table bridges and survival -/

lemma ceilMult_eq_ceOf (c : Cell) {k : Nat} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    ceilMult c k = ceOf c k := by
  interval_cases k <;> rfl

lemma tmaxOff_eq_toOf (c : Cell) {r : Nat} (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    tmaxOff c r = toOf c r := by
  interval_cases r <;> rfl

/-- The type of a stratum element survives in the cell `i`. -/
lemma finishType_survives {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j r x : Nat} (hi : i < 20) (hj2 : 2 ≤ j) (hj6 : j ≤ 6)
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (hx : x ∈ gStratum S S.Pleft j r)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    let m := repSym S r x
    let v := levelCounts S m
    let R : Rich := ⟨r, tauSum v, v.1, cvCap (prof S) v.1 v.2.1 v.2.2.1 v.2.2.2,
      v.1, v.2.1, v.2.2.1, v.2.2.2⟩
    R ∈ rawRich (prof S) ∧
    ∃ info : TypeInfo,
      finishType (cellAt i) R.r R.S R.n1 R.cap = some info ∧
      info.r = r ∧ info.lo ≤ j ∧ j ≤ info.hi ∧
      info.cap = cvCap (prof S) v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  intro m v R
  have hspec := repSym_spec r x (exists_sym_of_mem_gStratum hx)
  have hmB : ∀ a ∈ (m : Multiset Nat), a ∈ Bset S := hspec.2
  have hvsum : v.1 + v.2.1 + v.2.2.1 + v.2.2.2 = r :=
    levelCounts_sum_eq hq hp5 hmB
  have hmemcv : (r, v.1, v.2.1, v.2.2.1, v.2.2.2) ∈ countVectors :=
    mem_countVectors hr2 hr6 hvsum
  have hcap : 0 < cvCap (prof S) v.1 v.2.1 v.2.2.1 v.2.2.2 :=
    cvCap_prof_pos hq hp5 hmB
  have hmemR : R ∈ rawRich (prof S) := by
    rw [mem_rawRich_iff]
    refine ⟨hmemcv, rfl, ?_, rfl, hcap⟩
    rfl
  refine ⟨hmemR, ?_⟩
  -- compute the checker interval
  have hmin := tmin_le_level hq hp5 hi hr2 hr6 hx hcell
  have hmax := level_le_tmax hq hp5 hi hr2 hr6 hx hcell
  dsimp only at hmin hmax
  have hrj : r ≤ j := stratum_r_le_level hx
  -- identify the checker tmin / tmax with our expressions
  let tmin : Nat := if v.1 + 1 ≥ r then tauSum v
    else tauSum v - ceOf (cellAt i) (r - (v.1 + 1))
  let tmax : Nat := tauSum v + toOf (cellAt i) r
  have hmin' : tmin ≤ j := by
    dsimp only [tmin, v, m]
    exact hmin
  have hmax' : j ≤ tmax := by
    dsimp only [tmax, v, m]
    exact hmax
  have hlo_le : max r tmin ≤ min 6 tmax := by
    have hmaxle : max r tmin ≤ j := max_le hrj hmin'
    exact le_min (le_trans hmaxle hj6) (le_trans hmaxle hmax')
  have hfin : finishType (cellAt i) R.r R.S R.n1 R.cap =
      some ⟨r, max r tmin, min 6 tmax, R.cap⟩ := by
    unfold finishType
    -- reduce R fields
    have hRr : R.r = r := rfl
    have hRS : R.S = tauSum v := rfl
    have hRn1 : R.n1 = v.1 := rfl
    have hRcap : R.cap = cvCap (prof S) v.1 v.2.1 v.2.2.1 v.2.2.2 := rfl
    rw [hRr, hRS, hRn1, hRcap]
    -- rewrite ceilMult and tmaxOff
    have hceil : ∀ k, 1 ≤ k → k ≤ 5 →
        ceilMult (cellAt i) k = ceOf (cellAt i) k :=
      fun k hk1 hk5 => ceilMult_eq_ceOf (cellAt i) hk1 hk5
    have htmo : tmaxOff (cellAt i) r = toOf (cellAt i) r :=
      tmaxOff_eq_toOf (cellAt i) hr2 hr6
    -- unfold lets and rewrite
    dsimp only
    rw [htmo]
    -- first if is tmin; second if is lo≤hi
    by_cases hc : v.1 + 1 ≥ r
    · simp only [hc, ite_true]
      have hloeq : max r (tauSum v) ≤ min 6 (tauSum v + toOf (cellAt i) r) := by
        simpa [tmin, tmax, hc] using hlo_le
      rw [if_pos hloeq]
      congr 1
      simp only [tmin, tmax, hc, ite_true]
    · simp only [hc, ite_false]
      have hk1 : 1 ≤ r - (v.1 + 1) := by omega
      have hk5 : r - (v.1 + 1) ≤ 5 := by omega
      rw [hceil _ hk1 hk5]
      have hloeq : max r (tauSum v - ceOf (cellAt i) (r - (v.1 + 1))) ≤
          min 6 (tauSum v + toOf (cellAt i) r) := by
        simpa [tmin, tmax, hc] using hlo_le
      rw [if_pos hloeq]
      congr 1
      simp only [tmin, tmax, hc, ite_false]
  refine ⟨⟨r, max r tmin, min 6 tmax, R.cap⟩, hfin, rfl, ?_, ?_, rfl⟩
  · dsimp only
    exact max_le hrj hmin'
  · dsimp only
    exact le_min hj6 hmax'

end
end Q6LP
