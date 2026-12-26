import NumericalSemigroup.Paper6Q8BigM

/-!
# Paper 6: completion of the semantic reduction for `lem:q8lp`

This module proves the big-M capacity rows from `lem:ckpm`, verifies
`Q8Feasible` for the concrete point `(xNat, zNat)`, and assembles
`Paper6Q8.Q8SemanticReduction`.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

namespace Paper6Q8

noncomputable section

/-- Support indicator `z_{r,j}` for the stratum `(j,r)`: `1` iff the
stratum count `β_{j,r}` is positive. -/
def zNat (p : Fin 6 → ℕ) (c : Cell) (x : Tau → ℕ → ℕ) (r j : ℕ) : ℕ :=
  if beta p c x j r = 0 then 0 else 1


/-! ## Small arithmetic helpers (atomic in the big terms) -/

lemma two_le_of_ne_one {n : ℕ} (h1 : 1 ≤ n) (hne : n ≠ 1) : 2 ≤ n :=
  Nat.succ_le_of_lt (lt_of_le_of_ne h1 (Ne.symm hne))

private lemma not_two_le_one : ¬ (2 : ℕ) ≤ 1 := by decide


lemma arith_ckpm_two {gu gv sum out B : ℕ}
    (hck : gu + gv - 1 + out ≤ B) (hlow : sum ≤ out)
    (hpos : 0 < gu ∨ 0 < gv) :
    gu + gv + sum ≤ B + 1 := by omega

lemma arith_slack_one {g sum B M : ℕ} (hg : g ≤ M) (hs : sum ≤ B) :
    g + sum ≤ B + 1 + M := by omega

lemma arith_slack_zero {sum B M : ℕ} (hs : sum ≤ B) :
    sum ≤ B + 1 + M * (1 + 1) := by
  have h2 : M * (1 + 1) = M + M := by ring
  rw [h2]
  omega

lemma arith_add_cap {gu gv Br Bs B : ℕ} (h1 : gu ≤ Br) (h2 : gv ≤ Bs)
    (h3 : Br + Bs ≤ B + 1) : gu + gv ≤ B + 1 := by omega

lemma arith_slack_half {g B M : ℕ} (hg : g ≤ M) :
    g + M ≤ B + 1 + M * (1 + 1) := by
  have h2 : M * (1 + 1) = M + M := by ring
  rw [h2]
  omega

lemma arith_slack_pos {g sum B M : ℕ} (hg : g ≤ M) (hs : sum ≤ B) :
    g + sum + M ≤ B + 1 + M * (1 + 1) := by
  have h2 : M * (1 + 1) = M + M := by ring
  rw [h2]
  omega

private lemma bigM_row_A {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8 : r + s ≤ 8) (hr1 : r = 1) (hs1 : s = 1) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  subst r
  subst s
  rw [if_pos ht8]
  have hu : u ∈ suppLevels p := mem_supp_of_mem_StrataSet_one ha
  have hne_u : (Paper6Constraints.stratumA S u 1).Nonempty :=
    nonempty_stratumA_one_of_mem_supp hq hu
  have hgu : 0 < G u 1 := gbeta_one_pos_of_mem_supp hq hu
  have ha1 : (if 2 ≤ 1 then zNat p c x 1 u else 0) = 0 := if_neg not_two_le_one
  have ha2 : (if 2 ≤ 1 then zNat p c x 1 v else 0) = 0 := if_neg not_two_le_one
  have hb1 : (if 2 ≤ 1 then (1 : ℕ) else 0) = 0 := if_neg not_two_le_one
  rw [ha1, ha2, hb1, Nat.zero_add, Nat.add_zero, Nat.mul_zero]
  have hne_v : (Paper6Constraints.stratumA S v 1).Nonempty :=
    nonempty_stratumA_one_of_mem_supp hq (mem_supp_of_mem_StrataSet_one hb)
  have hck := ckpm_two hq hca hcb (le_refl 1) (le_refl 1)
    (by norm_num) hne_u hne_v
  have hca_card : (Paper6Constraints.stratumA S u 1).card = G u 1 := rfl
  have hcb_card : (Paper6Constraints.stratumA S v 1).card = G v 1 := rfl
  rw [hca_card, hcb_card, BandCount_eq_choose hq hp7 (1 + 1)] at hck
  have hlow := lower_le_outside (S := S) hq hp7 hcQ hcontQ hα
    (u := u) (v := v) (t := 1 + 1) (by norm_num) (by norm_num)
  rw [hcnta, hcntb]
  exact arith_ckpm_two (gu := G u 1) (gv := G v 1) hck hlow (Or.inl hgu)

private lemma bigM_row_B {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8 : r + s ≤ 8) (hr1 : r = 1) (hs2 : 2 ≤ s) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  subst r
  rw [if_pos ht8]
  have htI : 1 + s ∈ Finset.Icc 2 8 :=
    Finset.mem_Icc.mpr ⟨Nat.add_le_add hra hrb, ht8⟩
  have hu : u ∈ suppLevels p := mem_supp_of_mem_StrataSet_one ha
  have hne_u : (Paper6Constraints.stratumA S u 1).Nonempty :=
    nonempty_stratumA_one_of_mem_supp hq hu
  have hgu : 0 < G u 1 := gbeta_one_pos_of_mem_supp hq hu
  have hb1 : (if 2 ≤ s then zNat p c x s v else 0) = zNat p c x s v := if_pos hs2
  have hb2 : (if 2 ≤ 1 then zNat p c x 1 u else 0) = 0 := if_neg not_two_le_one
  have hb3 : (if 2 ≤ s then (1 : ℕ) else 0) = 1 := if_pos hs2
  have hb4 : (if 2 ≤ 1 then (1 : ℕ) else 0) = 0 := if_neg not_two_le_one
  rw [hb1, hb2, hb3, hb4, Nat.add_zero, Nat.mul_one]
  have hzs_ind : zNat p c x s v = if G v s = 0 then 0 else 1 := by
    rw [hz_eq hs2, hcntb]
  by_cases hzb : G v s = 0
  · have hz0 : zNat p c x s v = 0 := by
      rw [hzs_ind]; simp [hzb]
    rw [hz0, Nat.mul_zero, hcntb, hzb, hcnta]
    have hlow := xNat_lower_le_B (S := S) hq hp7 hcQ hcontQ hα
      (u := u) (v := v) (t := 1 + s) htI
    have hbase := arith_slack_one (g := G u 1) hGa hlow
    simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hbase
  · have hz1 : zNat p c x s v = 1 := by
      rw [hzs_ind]; simp [hzb]
    have hposS : 0 < stratumCount p c x v s := by
      rw [hcntb]; exact Nat.pos_of_ne_zero hzb
    have hne_v : (Paper6Constraints.stratumA S v s).Nonempty :=
      nonempty_stratumA_of_pos hq hp7 hcQ hcontQ hα hb hposS
    have hck := ckpm_two hq hca hcb (le_refl 1) hrb ht8 hne_u hne_v
    have hca_card : (Paper6Constraints.stratumA S u 1).card = G u 1 := rfl
    have hcb_card : (Paper6Constraints.stratumA S v s).card = G v s := rfl
    rw [hca_card, hcb_card, BandCount_eq_choose hq hp7 (1 + s)] at hck
    have hlow := lower_le_outside (S := S) hq hp7 hcQ hcontQ hα
      (u := u) (v := v) (t := 1 + s) (Nat.add_le_add (le_refl 1) hrb) ht8
    rw [hcnta, hcntb, hz1, Nat.mul_one]
    exact Nat.add_le_add_right (arith_ckpm_two (gu := G u 1) (gv := G v s) hck hlow (Or.inl hgu)) (Mbig p)

private lemma bigM_row_C {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8 : r + s ≤ 8) (hs1 : s = 1) (hr2 : 2 ≤ r) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  subst s
  rw [if_pos ht8]
  have htI : r + 1 ∈ Finset.Icc 2 8 :=
    Finset.mem_Icc.mpr ⟨Nat.add_le_add hra hrb, ht8⟩
  have hc1 : (if 2 ≤ r then zNat p c x r u else 0) = zNat p c x r u := if_pos hr2
  have hc2 : (if 2 ≤ 1 then zNat p c x 1 v else 0) = 0 := if_neg not_two_le_one
  have hc3 : (if 2 ≤ r then (1 : ℕ) else 0) = 1 := if_pos hr2
  have hc4 : (if 2 ≤ 1 then (1 : ℕ) else 0) = 0 := if_neg not_two_le_one
  rw [hc1, hc2, hc3, hc4, Nat.add_zero, Nat.mul_one]
  have hv : v ∈ suppLevels p := mem_supp_of_mem_StrataSet_one hb
  have hne_v : (Paper6Constraints.stratumA S v 1).Nonempty :=
    nonempty_stratumA_one_of_mem_supp hq hv
  have hgv : 0 < G v 1 := gbeta_one_pos_of_mem_supp hq hv
  have hzr_ind : zNat p c x r u = if G u r = 0 then 0 else 1 := by
    rw [hz_eq hr2, hcnta]
  by_cases hza : G u r = 0
  · have hz0 : zNat p c x r u = 0 := by
      rw [hzr_ind]; simp [hza]
    rw [hz0, Nat.mul_zero, hcnta, hza, hcntb]
    have hlow := xNat_lower_le_B (S := S) hq hp7 hcQ hcontQ hα
      (u := u) (v := v) (t := r + 1) htI
    have hbase := arith_slack_one (g := G v 1) hGb hlow
    simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hbase
  · have hz1 : zNat p c x r u = 1 := by
      rw [hzr_ind]; simp [hza]
    have hposS : 0 < stratumCount p c x u r := by
      rw [hcnta]; exact Nat.pos_of_ne_zero hza
    have hne_u2 : (Paper6Constraints.stratumA S u r).Nonempty :=
      nonempty_stratumA_of_pos hq hp7 hcQ hcontQ hα ha hposS
    have hck := ckpm_two hq hca hcb hra (le_refl 1) ht8 hne_u2 hne_v
    have hca_card : (Paper6Constraints.stratumA S u r).card = G u r := rfl
    have hcb_card : (Paper6Constraints.stratumA S v 1).card = G v 1 := rfl
    rw [hca_card, hcb_card, BandCount_eq_choose hq hp7 (r + 1)] at hck
    have hlow := lower_le_outside (S := S) hq hp7 hcQ hcontQ hα
      (u := u) (v := v) (t := r + 1) (Nat.add_le_add hra (le_refl 1)) ht8
    rw [hcnta, hcntb, hz1, Nat.mul_one]
    exact Nat.add_le_add_right (arith_ckpm_two (gu := G u r) (gv := G v 1) hck hlow (Or.inr hgv)) (Mbig p)

private lemma bigM_row_D {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8 : r + s ≤ 8) (hr2 : 2 ≤ r) (hs2 : 2 ≤ s) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  rw [if_pos ht8]
  have htI : r + s ∈ Finset.Icc 2 8 :=
    Finset.mem_Icc.mpr ⟨Nat.add_le_add hra hrb, ht8⟩
  have hd1 : (if 2 ≤ r then zNat p c x r u else 0) = zNat p c x r u := if_pos hr2
  have hd2 : (if 2 ≤ s then zNat p c x s v else 0) = zNat p c x s v := if_pos hs2
  have hd3 : (if 2 ≤ r then (1 : ℕ) else 0) = 1 := if_pos hr2
  have hd4 : (if 2 ≤ s then (1 : ℕ) else 0) = 1 := if_pos hs2
  rw [hd1, hd2, hd3, hd4]
  have hzr_ind : zNat p c x r u = if G u r = 0 then 0 else 1 := by
    rw [hz_eq hr2, hcnta]
  have hzs_ind : zNat p c x s v = if G v s = 0 then 0 else 1 := by
    rw [hz_eq hs2, hcntb]
  by_cases hza : G u r = 0
  · by_cases hzb : G v s = 0
    · have hzr0 : zNat p c x r u = 0 := by rw [hzr_ind]; simp [hza]
      have hzs0 : zNat p c x s v = 0 := by rw [hzs_ind]; simp [hzb]
      rw [hzr0, hzs0, hcnta, hcntb, hza, hzb]
      simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero]
      have hlow := xNat_lower_le_B (S := S) hq hp7 hcQ hcontQ hα
        (u := u) (v := v) (t := r + s) htI
      have hbase := arith_slack_zero (M := Mbig p) hlow
      simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hbase
    · have hzr0 : zNat p c x r u = 0 := by rw [hzr_ind]; simp [hza]
      have hzs1 : zNat p c x s v = 1 := by rw [hzs_ind]; simp [hzb]
      rw [hzr0, hzs1, hcnta, hcntb, hza]
      have hlow := xNat_lower_le_B (S := S) hq hp7 hcQ hcontQ hα
        (u := u) (v := v) (t := r + s) htI
      have hbase := arith_slack_pos hGb hlow
      simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_one] using hbase
  · by_cases hzb : G v s = 0
    · have hzr1 : zNat p c x r u = 1 := by rw [hzr_ind]; simp [hza]
      have hzs0 : zNat p c x s v = 0 := by rw [hzs_ind]; simp [hzb]
      rw [hzr1, hzs0, hcnta, hcntb, hzb]
      have hlow := xNat_lower_le_B (S := S) hq hp7 hcQ hcontQ hα
        (u := u) (v := v) (t := r + s) htI
      have hbase := arith_slack_pos hGa hlow
      simpa only [Nat.add_zero, Nat.mul_one] using hbase
    · have hzr1 : zNat p c x r u = 1 := by rw [hzr_ind]; simp [hza]
      have hzs1 : zNat p c x s v = 1 := by rw [hzs_ind]; simp [hzb]
      have hposa : 0 < stratumCount p c x u r := by
        rw [hcnta]; exact Nat.pos_of_ne_zero hza
      have hposb : 0 < stratumCount p c x v s := by
        rw [hcntb]; exact Nat.pos_of_ne_zero hzb
      have hne_a2 : (Paper6Constraints.stratumA S u r).Nonempty :=
        nonempty_stratumA_of_pos hq hp7 hcQ hcontQ hα ha hposa
      have hne_b2 : (Paper6Constraints.stratumA S v s).Nonempty :=
        nonempty_stratumA_of_pos hq hp7 hcQ hcontQ hα hb hposb
      have hck := ckpm_two hq hca hcb hra hrb ht8 hne_a2 hne_b2
      have hca_card : (Paper6Constraints.stratumA S u r).card = G u r := rfl
      have hcb_card : (Paper6Constraints.stratumA S v s).card = G v s := rfl
      rw [hca_card, hcb_card, BandCount_eq_choose hq hp7 (r + s)] at hck
      have hlow := lower_le_outside (S := S) hq hp7 hcQ hcontQ hα
        (u := u) (v := v) (t := r + s) (Nat.add_le_add hra hrb) ht8
      have hGpos : 0 < G u r := by rw [← hcnta]; exact hposa
      rw [hcnta, hcntb, hzr1, hzs1]
      exact Nat.add_le_add_right
        (arith_ckpm_two (gu := G u r) (gv := G v s) hck hlow (Or.inl hGpos)) (Mbig p * (1 + 1))

private lemma bigM_row_E1 {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8neg : ¬ r + s ≤ 8) (hr1 : r = 1) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  subst r
  rw [if_neg ht8neg]
  have hgt : 8 < 1 + s := not_le.mp ht8neg
  have hsne : s ≠ 1 := by
    intro h
    subst s
    exact absurd hgt (by norm_num : ¬ (8 : ℕ) < 1 + 1)
  have hs2 : 2 ≤ s := two_le_of_ne_one hrb hsne
  have hb1 : (if 2 ≤ s then zNat p c x s v else 0) = zNat p c x s v := if_pos hs2
  have hb2 : (if 2 ≤ 1 then zNat p c x 1 u else 0) = 0 := if_neg not_two_le_one
  have hb3 : (if 2 ≤ s then (1 : ℕ) else 0) = 1 := if_pos hs2
  have hb4 : (if 2 ≤ 1 then (1 : ℕ) else 0) = 0 := if_neg not_two_le_one
  rw [hb1, hb2, hb3, hb4, Nat.add_zero, Nat.mul_one]
  have hu : u ∈ suppLevels p := mem_supp_of_mem_StrataSet_one ha
  have hgu : 0 < G u 1 := gbeta_one_pos_of_mem_supp hq hu
  have hzs_ind : zNat p c x s v = if G v s = 0 then 0 else 1 := by
    rw [hz_eq hs2, hcntb]
  by_cases hzb : G v s = 0
  · have hz0 : zNat p c x s v = 0 := by rw [hzs_ind]; simp [hzb]
    rw [hz0, Nat.mul_zero, hcntb, hzb, hcnta]
    exact (by
      simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] using
        (arith_slack_one (g := G u 1) (sum := 0)
          (B := Nat.choose (profileSum p + (1 + s) - 2) (1 + s))
          (M := Mbig p) hGa (Nat.zero_le _)))
  · have hz1 : zNat p c x s v = 1 := by rw [hzs_ind]; simp [hzb]
    rw [hz1, Nat.mul_one, hcnta, hcntb]
    have hbase := arith_add_cap hGaB hGbB hBsum
    simpa only [Nat.zero_add, Nat.add_zero] using
      Nat.add_le_add_right hbase (Mbig p)

private lemma bigM_row_E2 {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8neg : ¬ r + s ≤ 8) (hs1 : s = 1) (hr2 : 2 ≤ r) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  subst s
  rw [if_neg ht8neg]
  have hc1 : (if 2 ≤ r then zNat p c x r u else 0) = zNat p c x r u := if_pos hr2
  have hc2 : (if 2 ≤ 1 then zNat p c x 1 v else 0) = 0 := if_neg not_two_le_one
  have hc3 : (if 2 ≤ r then (1 : ℕ) else 0) = 1 := if_pos hr2
  have hc4 : (if 2 ≤ 1 then (1 : ℕ) else 0) = 0 := if_neg not_two_le_one
  rw [hc1, hc2, hc3, hc4, Nat.add_zero, Nat.mul_one]
  have hv : v ∈ suppLevels p := mem_supp_of_mem_StrataSet_one hb
  have hgv : 0 < G v 1 := gbeta_one_pos_of_mem_supp hq hv
  have hzr_ind : zNat p c x r u = if G u r = 0 then 0 else 1 := by
    rw [hz_eq hr2, hcnta]
  by_cases hza : G u r = 0
  · have hz0 : zNat p c x r u = 0 := by rw [hzr_ind]; simp [hza]
    rw [hz0, Nat.mul_zero, hcnta, hza, hcntb]
    exact (by
      simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] using
        (arith_slack_one (g := G v 1) (sum := 0)
          (B := Nat.choose (profileSum p + (r + 1) - 2) (r + 1))
          (M := Mbig p) hGb (Nat.zero_le _)))
  · have hz1 : zNat p c x r u = 1 := by rw [hzr_ind]; simp [hza]
    rw [hz1, Nat.mul_one, hcnta, hcntb]
    have hbase := arith_add_cap hGaB hGbB hBsum
    simpa only [Nat.zero_add, Nat.add_zero] using
      Nat.add_le_add_right hbase (Mbig p)

private lemma bigM_row_E3 {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) (ht8neg : ¬ r + s ≤ 8) (hr2 : 2 ≤ r) (hs2 : 2 ≤ s) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  subst t
  subst lower
  subst zTerm
  subst rhsM
  let p : Fin 6 → ℕ := pOf S
  let c : Cell := ofQ8Cell cQ
  let x : Tau → ℕ → ℕ := xNat S p c
  let G : ℕ → ℕ → ℕ := fun u r => Depth5Gen.gbeta S S.Pleft u r
  let M : ℕ := Mbig p
  have hca : 1 ≤ u := one_le_level_of_mem_StrataSet ha
  have hcb : 1 ≤ v := one_le_level_of_mem_StrataSet hb
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  have hcnta : stratumCount p c x u r = G u r :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  have hcntb : stratumCount p c x v s = G v s :=
    stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα hb
  have hMa : stratumCount p c x u r ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 ha
  have hMb : stratumCount p c x v s ≤ M :=
    stratumCount_xNat_le_Mbig hq hp7 hcQ hcontQ hα hp1 hb
  have hBa : stratumCount p c x u r ≤
      Nat.choose (profileSum p + r - 2) r :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha
  have hBb : stratumCount p c x v s ≤
      Nat.choose (profileSum p + s - 2) s :=
    stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 hb
  have hGa : G u r ≤ M := by rw [← hcnta]; exact hMa
  have hGb : G v s ≤ M := by rw [← hcntb]; exact hMb
  have hGaB : G u r ≤ Nat.choose (profileSum p + r - 2) r := by
    rw [← hcnta]; exact hBa
  have hGbB : G v s ≤ Nat.choose (profileSum p + s - 2) s := by
    rw [← hcntb]; exact hBb
  have hBsum : Nat.choose (profileSum p + r - 2) r +
        Nat.choose (profileSum p + s - 2) s ≤
      Nat.choose (profileSum p + (r + s) - 2) (r + s) + 1 := by
    have h := gB_add_le_succ (profileSum p) hra hrb
    simpa [gB] using h
  have hz_eq : ∀ {u' r' : ℕ}, 2 ≤ r' →
      zNat p c x r' u' = if stratumCount p c x u' r' = 0 then 0 else 1 := by
    intro u' r' hr2
    have hrne : r' ≠ 1 := by
      have hlt : 1 < r' := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hr2
      exact Nat.ne_of_gt hlt
    unfold zNat stratumCount
    rw [if_neg hrne]
  rw [if_neg ht8neg]
  have hd1 : (if 2 ≤ r then zNat p c x r u else 0) = zNat p c x r u := if_pos hr2
  have hd2 : (if 2 ≤ s then zNat p c x s v else 0) = zNat p c x s v := if_pos hs2
  have hd3 : (if 2 ≤ r then (1 : ℕ) else 0) = 1 := if_pos hr2
  have hd4 : (if 2 ≤ s then (1 : ℕ) else 0) = 1 := if_pos hs2
  rw [hd1, hd2, hd3, hd4]
  have hzr_ind : zNat p c x r u = if G u r = 0 then 0 else 1 := by
    rw [hz_eq hr2, hcnta]
  have hzs_ind : zNat p c x s v = if G v s = 0 then 0 else 1 := by
    rw [hz_eq hs2, hcntb]
  by_cases hza : G u r = 0
  · by_cases hzb : G v s = 0
    · have hzr0 : zNat p c x r u = 0 := by rw [hzr_ind]; simp [hza]
      have hzs0 : zNat p c x s v = 0 := by rw [hzs_ind]; simp [hzb]
      rw [hzr0, hzs0, hcnta, hcntb, hza, hzb]
      simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero]
      exact Nat.zero_le _
    · have hzr0 : zNat p c x r u = 0 := by rw [hzr_ind]; simp [hza]
      have hzs1 : zNat p c x s v = 1 := by rw [hzs_ind]; simp [hzb]
      rw [hzr0, hzs1, hcnta, hcntb, hza]
      simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_one] using
        (arith_slack_half (g := G v s)
          (B := Nat.choose (profileSum p + (r + s) - 2) (r + s))
          (M := Mbig p) hGb)
  · by_cases hzb : G v s = 0
    · have hzr1 : zNat p c x r u = 1 := by rw [hzr_ind]; simp [hza]
      have hzs0 : zNat p c x s v = 0 := by rw [hzs_ind]; simp [hzb]
      rw [hzr1, hzs0, hcnta, hcntb, hzb]
      simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_one] using
        (arith_slack_half (g := G u r)
          (B := Nat.choose (profileSum p + (r + s) - 2) (r + s))
          (M := Mbig p) hGa)
    · have hzr1 : zNat p c x r u = 1 := by rw [hzr_ind]; simp [hza]
      have hzs1 : zNat p c x s v = 1 := by rw [hzs_ind]; simp [hzb]
      rw [hzr1, hzs1, hcnta, hcntb]
      have hbase := arith_add_cap hGaB hGbB hBsum
      simpa only [Nat.add_zero] using
        Nat.add_le_add_right hbase (Mbig p * (1 + 1))

/-- The multi-source capacity rows of `Q8Feasible`, proved from
`lem:ckpm` (when both strata are present) and the big-M slack (otherwise). -/
lemma bigM_row_core {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r v s t lower zTerm rhsM : ℕ}
    (ht : t = r + s)
    (hlower : lower = if t ≤ 8 then
      ∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t else 0)
    (hzTerm : zTerm = (if 2 ≤ r then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) r u else 0) +
      (if 2 ≤ s then zNat (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) s v else 0))
    (hrhsM : rhsM = (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0))
    (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hb : (v, s) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) v s +
        lower + Mbig (pOf S) * zTerm ≤
      Nat.choose (profileSum (pOf S) + t - 2) t + 1 + Mbig (pOf S) * rhsM := by
  classical
  have hra : 1 ≤ r := one_le_len_of_mem_StrataSet ha
  have hrb : 1 ≤ s := one_le_len_of_mem_StrataSet hb
  by_cases ht8e : r + s ≤ 8
  · by_cases hr1e : r = 1
    · by_cases hs1e : s = 1
      · exact bigM_row_A hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hr1e hs1e
      · have hs2e : 2 ≤ s := two_le_of_ne_one hrb hs1e
        exact bigM_row_B hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hr1e hs2e
    · have hr2e : 2 ≤ r := two_le_of_ne_one hra hr1e
      by_cases hs1e : s = 1
      · exact bigM_row_C hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hs1e hr2e
      · have hs2e : 2 ≤ s := two_le_of_ne_one hrb hs1e
        exact bigM_row_D hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hr2e hs2e
  · by_cases hr1e : r = 1
    · exact bigM_row_E1 hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hr1e
    · have hr2e : 2 ≤ r := two_le_of_ne_one hra hr1e
      by_cases hs1e : s = 1
      · exact bigM_row_E2 hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hs1e hr2e
      · have hs2e : 2 ≤ s := two_le_of_ne_one hrb hs1e
        exact bigM_row_E3 hq hp7 hcQ hcontQ hα hp1 ht hlower hzTerm hrhsM ha hb ht8e hr2e hs2e

end

end Paper6Q8
