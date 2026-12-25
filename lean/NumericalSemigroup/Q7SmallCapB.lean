import NumericalSemigroup.Q7SmallFeasRows

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt numTypes stratumAll repList

noncomputable section

lemma mem_pairsOf_bounds {p : List Nat} {c : Cell} {r j : Nat}
    (h : (r, j) ∈ pairsOf p c) : 2 ≤ r ∧ r ≤ 7 ∧ r ≤ j ∧ j ≤ 7 := by
  unfold pairsOf at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  rcases h with ⟨i, hi, k, hk, hsome⟩
  by_cases hb : bvNonempty (typesOf p c) (i + 2) (i + 2 + k)
  · simp only [hb, if_true] at hsome
    injection hsome with hpair
    injection hpair with h1 h2
    omega
  · simp only [hb, if_false] at hsome
    simp at hsome

lemma pairsOf_nodupB (p : List Nat) (c : Cell) : (pairsOf p c).Nodup := by
  unfold pairsOf
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    apply List.Nodup.filterMap (f := fun k : Nat =>
      let r := i + 2
      let j := r + k
      if bvNonempty (typesOf p c) r j then some (r, j) else none)
    · intro a a' b hb hb'
      have hfa : (if bvNonempty (typesOf p c) (i + 2) (i + 2 + a)
          then some (i + 2, i + 2 + a) else none) = some b := by simpa using hb
      have hfa' : (if bvNonempty (typesOf p c) (i + 2) (i + 2 + a')
          then some (i + 2, i + 2 + a') else none) = some b := by simpa using hb'
      by_cases ha : bvNonempty (typesOf p c) (i + 2) (i + 2 + a)
      · simp only [ha, if_true] at hfa
        have hba : b = (i + 2, i + 2 + a) := (Option.some.inj hfa).symm
        by_cases ha' : bvNonempty (typesOf p c) (i + 2) (i + 2 + a')
        · simp only [ha', if_true] at hfa'
          have hba' : b = (i + 2, i + 2 + a') := (Option.some.inj hfa').symm
          have := hba.symm.trans hba'
          injection this with _ h2
          omega
        · simp only [ha', if_false] at hfa'
          simp at hfa'
      · simp only [ha, if_false] at hfa
        simp at hfa
    · exact List.nodup_range
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_range, List.getElem_range] at hi hj ⊢
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro pair h1 h2
    simp only [List.mem_filterMap, List.mem_range] at h1 h2
    rcases h1 with ⟨a, ha, hsome1⟩
    rcases h2 with ⟨b, hb, hsome2⟩
    by_cases hA : bvNonempty (typesOf p c) (i + 2) (i + 2 + a)
    · simp only [hA, if_true] at hsome1
      have hpair1 : pair = (i + 2, i + 2 + a) := (Option.some.inj hsome1).symm
      by_cases hB : bvNonempty (typesOf p c) (j + 2) (j + 2 + b)
      · simp only [hB, if_true] at hsome2
        have hpair2 : pair = (j + 2, j + 2 + b) := (Option.some.inj hsome2).symm
        rw [hpair1] at hpair2
        injection hpair2 with h1' _
        omega
      · simp only [hB, if_false] at hsome2; simp at hsome2
    · simp only [hA, if_false] at hsome1; simp at hsome1

lemma strataAt_mem (p : List Nat) (c : Cell) (i : Fin (strataOf p c).length) :
    strataAt p c i ∈ strataOf p c := by
  unfold strataAt
  exact List.get_mem _ _

lemma mem_strataOf_cases {p : List Nat} {c : Cell} {u r : Nat}
    (h : (u, r) ∈ strataOf p c) :
    (r = 1 ∧ u ∈ supp p) ∨ (2 ≤ r ∧ r ≤ 7 ∧ r ≤ u ∧ u ≤ 7 ∧
      (r, u) ∈ pairsOf p c) := by
  unfold strataOf at h
  rw [List.mem_append] at h
  rcases h with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨x, hx, hxeq⟩
    have hu : x = u := by injection hxeq
    have hr : 1 = r := by injection hxeq
    subst hu; subst hr
    exact Or.inl ⟨rfl, hx⟩
  · rw [List.mem_map] at h2
    rcases h2 with ⟨pr, hpr, hprEq⟩
    have hu : pr.2 = u := by injection hprEq
    have hr : pr.1 = r := by injection hprEq
    have hb := mem_pairsOf_bounds hpr
    refine Or.inr ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [← hr, ← hu]
    exact hpr

lemma pairAt_bounds (p : List Nat) (c : Cell)
    (k : Fin ((pairsOf p c).length)) :
    2 ≤ (pairAt p c k).1 ∧ (pairAt p c k).1 ≤ 7 ∧
      (pairAt p c k).1 ≤ (pairAt p c k).2 ∧ (pairAt p c k).2 ≤ 7 := by
  have hmem : pairAt p c k ∈ pairsOf p c := by
    unfold pairAt
    exact List.get_mem _ _
  exact mem_pairsOf_bounds hmem

lemma Br_one (p : List Nat) : Br p 1 = nOf p - 1 := by
  unfold Br
  have harg : nOf p + 1 - 2 = nOf p - 1 := by omega
  rw [harg, Nat.choose_one_right]

lemma bCount_profList_le_nOf_sub_one (S : NS) {u : Nat}
    (hu : u ∈ supp (profList S)) :
    bCount (profList S) u ≤ nOf (profList S) - 1 := by
  rw [mem_supp_iff] at hu
  have hu1 : 1 ≤ u := hu.1
  have hu5 : u ≤ 5 := hu.2.1
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  interval_cases u
  · rw [bCount_profList_one, nOf_profList]; omega
  · rw [bCount_profList_two, nOf_profList]; omega
  · rw [bCount_profList_three, nOf_profList]; omega
  · rw [bCount_profList_four, nOf_profList]; omega
  · rw [bCount_profList_five, nOf_profList]; omega

lemma stratum_card_le_Br (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (i : Fin (strataOf (profList S) c).length) :
    (AStrata S (strataAt (profList S) c i).1 (strataAt (profList S) c i).2).card ≤
      Br (profList S) (strataAt (profList S) c i).2 := by
  set u := (strataAt (profList S) c i).1 with hu
  set r := (strataAt (profList S) c i).2 with hr
  have hmem := strataAt_mem (profList S) c i
  have hmem' : (u, r) ∈ strataOf (profList S) c := by
    rw [hu, hr]; exact hmem
  rcases mem_strataOf_cases hmem' with ⟨hr1, huSupp⟩ | ⟨hr2, hr7, hru, hu7, hpair⟩
  · have hu1 : 1 ≤ u := (mem_supp_iff _ _).mp huSupp |>.1
    have hcard : (AStrata S u r).card = bCount (profList S) u := by
      rw [hr1]
      exact AStrata_one_card_eq_bCount S hq hp6 hu1
    rw [hcard, hr1, Br_one]
    exact bCount_profList_le_nOf_sub_one S huSupp
  · have hrNe1 : r ≠ 1 := by omega
    by_cases huR : u ∈ Finset.Icc r 7
    · rw [card_AStrata_eq_gbeta (S := S) (u := u) (r := r) hrNe1]
      have hle := Finset.single_le_sum
        (f := fun j => Depth5Gen.gbeta S (Bset S) j r)
        (fun j hj => Nat.zero_le _) huR
      exact hle.trans (sum_gbeta_Bset_le_Br S hq hp6 (by omega) hr7)
    · have hempty : AStrata S u r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxr := AStrata_r_le_level S hr2 hx
        have hx7 := AStrata_level_le_seven S hq (by omega) hx
        exact huR (Finset.mem_Icc.mpr ⟨hxr, hx7⟩)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

lemma two_choose_le_Mbig (n r s : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (hs1 : 1 ≤ s) (hs7 : s ≤ 7) :
    Nat.choose (n + r - 2) r + Nat.choose (n + s - 2) s ≤ Mbig n := by
  interval_cases n <;> interval_cases r <;> interval_cases s <;> decide

lemma one_le_nOf_profList (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    1 ≤ nOf (profList S) := by
  rw [nOf_profList_eq_Pleft_card S hq hp6]
  exact Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft hq⟩

lemma capacity_ineq_strata (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (hn5 : nOf (profList S) ≤ 5)
    (i j : Fin (strataOf (profList S) c).length) :
    let u := (strataAt (profList S) c i).1
    let r := (strataAt (profList S) c i).2
    let v := (strataAt (profList S) c j).1
    let s := (strataAt (profList S) c j).2
    let t := r + s
    (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t) +
      (AStrata S u r).card + (AStrata S v s).card +
      Mbig (nOf (profList S)) *
        ((if 2 ≤ r then (if 0 < (AStrata S u r).card then 1 else 0) else 0) +
         (if 2 ≤ s then (if 0 < (AStrata S v s).card then 1 else 0) else 0))
      ≤ Br (profList S) t + 1 +
        Mbig (nOf (profList S)) *
          ((if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0)) := by
  classical
  dsimp only
  set u := (strataAt (profList S) c i).1 with hu_def
  set r := (strataAt (profList S) c i).2 with hr_def
  set v := (strataAt (profList S) c j).1 with hv_def
  set s := (strataAt (profList S) c j).2 with hs_def
  set t := r + s with ht_def
  set zr := (if 2 ≤ r then (if 0 < (AStrata S u r).card then 1 else 0) else 0) with hzr_def
  set zs := (if 2 ≤ s then (if 0 < (AStrata S v s).card then 1 else 0) else 0) with hzs_def
  set nz := (if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0) with hnz_def
  have hmi : ((strataAt (profList S) c i).1, (strataAt (profList S) c i).2) ∈
      strataOf (profList S) c := by
    simpa using strataAt_mem (profList S) c i
  have hmj : ((strataAt (profList S) c j).1, (strataAt (profList S) c j).2) ∈
      strataOf (profList S) c := by
    simpa using strataAt_mem (profList S) c j
  have hci := mem_strataOf_cases hmi
  have hcj := mem_strataOf_cases hmj
  rw [← hu_def, ← hr_def] at hci
  rw [← hv_def, ← hs_def] at hcj
  have hri1 : 1 ≤ r := by
    rcases hci with ⟨h,_⟩ | ⟨h,_,_,_,_⟩ <;> omega
  have hsi1 : 1 ≤ s := by
    rcases hcj with ⟨h,_⟩ | ⟨h,_,_,_,_⟩ <;> omega
  have hui1 : 1 ≤ u := by
    rcases hci with ⟨_,hu⟩ | ⟨_,_,h,_,_⟩
    · exact (mem_supp_iff _ _).mp hu |>.1
    · omega
  have hvi1 : 1 ≤ v := by
    rcases hcj with ⟨_,hv⟩ | ⟨_,_,h,_,_⟩
    · exact (mem_supp_iff _ _).mp hv |>.1
    · omega
  have ha_pos_if_one : r = 1 → 0 < (AStrata S u r).card := by
    intro hr1
    have hcard := AStrata_one_card_eq_bCount S hq hp6 hui1
    have hpos : 0 < bCount (profList S) u := by
      rcases hci with ⟨_,hu⟩ | ⟨h,_,_,_,_⟩
      · exact ((mem_supp_iff _ _).mp hu).2.2
      · omega
    rw [hr1, hcard]
    exact hpos
  have hb_pos_if_one : s = 1 → 0 < (AStrata S v s).card := by
    intro hs1
    have hcard := AStrata_one_card_eq_bCount S hq hp6 hvi1
    have hpos : 0 < bCount (profList S) v := by
      rcases hcj with ⟨_,hv⟩ | ⟨h,_,_,_,_⟩
      · exact ((mem_supp_iff _ _).mp hv).2.2
      · omega
    rw [hs1, hcard]
    exact hpos
  have hlow_le : (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t) ≤
      Nat.choose (S.Pleft.card + t - 2) t := by
    have h := beta_sum_le (S := S) hq (r := r) (s := s) (u := u) (v := v) hri1 hsi1
    simpa [t, u, v, r, s] using h
  have hBt : Br (profList S) t = Nat.choose (S.Pleft.card + t - 2) t := by
    unfold Br
    rw [nOf_profList_eq_Pleft_card S hq hp6]
  have hMbound : (AStrata S u r).card + (AStrata S v s).card ≤
      Mbig (nOf (profList S)) := by
    have h1 := stratum_card_le_Br S hq hp6 hcell hc i
    have h2 := stratum_card_le_Br S hq hp6 hcell hc j
    have h1' : (AStrata S u r).card ≤ Nat.choose (nOf (profList S) + r - 2) r := by
      rw [← hu_def, ← hr_def] at h1
      simpa [Br] using h1
    have h2' : (AStrata S v s).card ≤ Nat.choose (nOf (profList S) + s - 2) s := by
      rw [← hv_def, ← hs_def] at h2
      simpa [Br] using h2
    have hfin := two_choose_le_Mbig (nOf (profList S)) r s
      (one_le_nOf_profList S hq hp6) hn5 hri1
      (by rcases hci with ⟨h,_⟩ | ⟨_,h7,_,_,_⟩ <;> omega)
      hsi1
      (by rcases hcj with ⟨h,_⟩ | ⟨_,h7,_,_,_⟩ <;> omega)
    omega
  by_cases hboth : 0 < (AStrata S u r).card ∧ 0 < (AStrata S v s).card
  · have hcap := capacity_ineq_of_nonempty (S := S) hq (r := r) (s := s) (u := u) (v := v)
      hri1 hsi1 hui1 hvi1 (Finset.card_pos.mp hboth.1) (Finset.card_pos.mp hboth.2)
    have hcap' : (AStrata S u r).card + (AStrata S v s).card +
        (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
          Depth5Gen.gbeta S (Bset S) ell t) ≤ Br (profList S) t + 1 := by
      rw [hBt]
      simpa [t, u, v, r, s] using hcap
    have hzr : zr = (if 2 ≤ r then 1 else 0) := by
      rw [hzr_def]
      by_cases h2 : 2 ≤ r
      · simp [h2, hboth.1]
      · simp [h2]
    have hzs : zs = (if 2 ≤ s then 1 else 0) := by
      rw [hzs_def]
      by_cases h2 : 2 ≤ s
      · simp [h2, hboth.2]
      · simp [h2]
    have hzsum : zr + zs = nz := by rw [hzr, hzs, hnz_def]
    rw [hzsum]
    omega
  · have hempty : (AStrata S u r).card = 0 ∨ (AStrata S v s).card = 0 := by
      by_cases ha : (AStrata S u r).card = 0
      · exact Or.inl ha
      · right
        by_contra hb
        exact hboth ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb⟩
    have hz_le : zr + zs ≤ nz := by
      rw [hzr_def, hzs_def, hnz_def]
      split_ifs <;> omega
    have hgap : zr + zs + 1 ≤ nz := by
      rcases hempty with ha0 | hb0
      · have hr2 : 2 ≤ r := by
          by_contra hnot
          have hr1 : r = 1 := by omega
          have := ha_pos_if_one hr1
          omega
        rw [hzr_def, hzs_def, hnz_def]
        rw [if_pos hr2]
        simp only [ha0, lt_irrefl, if_false]
        split_ifs <;> omega
      · have hs2 : 2 ≤ s := by
          by_contra hnot
          have hs1 : s = 1 := by omega
          have := hb_pos_if_one hs1
          omega
        rw [hzr_def, hzs_def, hnz_def]
        rw [if_pos hs2]
        simp only [hb0, lt_irrefl, if_false]
        split_ifs <;> omega
    have hlow' : (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t) ≤ Br (profList S) t := by
      rw [hBt]; exact hlow_le
    have hlowM : (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
        Depth5Gen.gbeta S (Bset S) ell t) +
        (AStrata S u r).card + (AStrata S v s).card ≤
        Br (profList S) t + 1 + Mbig (nOf (profList S)) := by omega
    have hmul := Nat.mul_le_mul_left (Mbig (nOf (profList S))) hgap
    have hmul' : Mbig (nOf (profList S)) * (zr + zs) + Mbig (nOf (profList S)) ≤
        Mbig (nOf (profList S)) * nz := by
      simpa [Nat.mul_add, Nat.mul_one, add_comm] using hmul
    calc
      (∑ ell ∈ Finset.Ico t (min 7 (u + v - 2) + 1),
          Depth5Gen.gbeta S (Bset S) ell t) +
        (AStrata S u r).card + (AStrata S v s).card +
        Mbig (nOf (profList S)) * (zr + zs)
          ≤ (Br (profList S) t + 1 + Mbig (nOf (profList S))) +
              Mbig (nOf (profList S)) * (zr + zs) :=
            Nat.add_le_add_right hlowM _
      _ = (Br (profList S) t + 1) +
              (Mbig (nOf (profList S)) * (zr + zs) + Mbig (nOf (profList S))) := by ring
      _ ≤ (Br (profList S) t + 1) + Mbig (nOf (profList S)) * nz :=
            Nat.add_le_add_left hmul' _
      _ = Br (profList S) t + 1 + Mbig (nOf (profList S)) * nz := by ring

end

end Q7Small
end GeneralProfilesD7
