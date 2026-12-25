import NumericalSemigroup.Q7SmallProofs

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt numTypes stratumAll repList

noncomputable section

lemma foldl_add_range_nat (f : Nat → Nat) (n acc : Nat) :
    (List.range n).foldl (fun a i => a + f i) acc =
      acc + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl, List.foldl_nil]
      rw [ih, Finset.sum_range_succ]
      ring

lemma H1_eq_sum_range (p : List Nat) (w : Nat) :
    H1 p w = ∑ i ∈ Finset.range (min w 5), bCount p (i + 1) := by
  unfold H1
  have h := foldl_add_range_nat (fun i => bCount p (i + 1)) (min w 5) 0
  simpa using h

lemma profList_getD (S : NS) {i : Nat} (hi : i < 5) :
    (profList S).getD i 0 = S.p (i + 1) := by
  interval_cases i <;> simp [profList]

lemma H1_profList_eq_gBand_one (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {w : Nat} (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    H1 (profList S) w = GeneralProfileBands.gBand S w 1 := by
  rw [H1_eq_sum_range, GeneralProfileBands.gBand_one_eq S (by omega) hw1]
  have hq6 : S.q - 1 = 6 := by omega
  rw [hq6, min_eq_right (by omega : w ≤ 6)]
  have hI : Finset.Icc 1 w = Finset.Ico 1 (w + 1) := by
    ext j; simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hI, Finset.sum_Ico_eq_sum_range]
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  interval_cases w <;>
    simp [Finset.sum_range_succ, profList_getD, bCount, profList, hp6] <;> omega

lemma sum_xVal_r_le_level (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r h : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) (hh7 : h ≤ 7) :
    (∑ x : XVar (profList S) c,
        (if (xType (profList S) c x).r = r ∧ r ≤ xLevel (profList S) c x ∧
            xLevel (profList S) c x ≤ h then (1 : ℚ) else 0) * xVal S c x)
      = ∑ j ∈ Finset.Icc r h, (Depth5Gen.gbeta S (Bset S) j r : ℚ) := by
  let u : Nat → ℚ := fun j => if j ≤ h then 1 else 0
  have hwt := sum_xVal_r_levelWeight S hq hp6 hcell hc hr2 hr7 u
  have hL : (∑ x : XVar (profList S) c,
        (if (xType (profList S) c x).r = r ∧ r ≤ xLevel (profList S) c x ∧
            xLevel (profList S) c x ≤ h then (1 : ℚ) else 0) * xVal S c x)
      = ∑ x : XVar (profList S) c,
          (if (xType (profList S) c x).r = r then u (xLevel (profList S) c x) else 0) *
            xVal S c x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxprop := x.property
    have hlo := typeAt_lo_ge_r (profList S) c x.val.1
    have htr : (xType (profList S) c x).r = (typeAt (profList S) c x.val.1).r := rfl
    have hge : (xType (profList S) c x).r ≤ xLevel (profList S) c x := by
      have h1 : (xType (profList S) c x).lo ≤ x.val.2.val := hxprop.1
      have h2 : (xType (profList S) c x).r ≤ (xType (profList S) c x).lo := hlo
      exact le_trans h2 h1
    by_cases hrr : (xType (profList S) c x).r = r
    · by_cases hjh : xLevel (profList S) c x ≤ h
      · have hge' : r ≤ xLevel (profList S) c x := by rwa [hrr] at hge
        simp [u, hrr, hge', hjh]
      · have hge' : r ≤ xLevel (profList S) c x := by rwa [hrr] at hge
        simp [u, hrr, hge', hjh]
    · simp [u, hrr]
  rw [hL, hwt]
  have hsumfilter : (∑ j ∈ Finset.Icc r 7,
      u j * (Depth5Gen.gbeta S (Bset S) j r : ℚ)) =
      ∑ j ∈ (Finset.Icc r 7).filter (fun j => j ≤ h),
        (Depth5Gen.gbeta S (Bset S) j r : ℚ) := by
    have h1 : (∑ j ∈ Finset.Icc r 7,
        u j * (Depth5Gen.gbeta S (Bset S) j r : ℚ)) =
        ∑ j ∈ Finset.Icc r 7,
          (if j ≤ h then (Depth5Gen.gbeta S (Bset S) j r : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [u]
      by_cases hjh : j ≤ h <;> simp [hjh]
    rw [h1, ← Finset.sum_filter]
  rw [hsumfilter]
  have hI : (Finset.Icc r 7).filter (fun j => j ≤ h) = Finset.Icc r h := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hI]

lemma sum_xVal_r_exactLevel (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r j0 : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) (hj0 : j0 ∈ Finset.Icc r 7) :
    (∑ x : XVar (profList S) c,
        (if (xType (profList S) c x).r = r ∧ xLevel (profList S) c x = j0
          then (1 : ℚ) else 0) * xVal S c x)
      = (Depth5Gen.gbeta S (Bset S) j0 r : ℚ) := by
  let u : Nat → ℚ := fun j => if j = j0 then 1 else 0
  have hwt := sum_xVal_r_levelWeight S hq hp6 hcell hc hr2 hr7 u
  have hL : (∑ x : XVar (profList S) c,
        (if (xType (profList S) c x).r = r ∧ xLevel (profList S) c x = j0
          then (1 : ℚ) else 0) * xVal S c x)
      = ∑ x : XVar (profList S) c,
          (if (xType (profList S) c x).r = r then u (xLevel (profList S) c x) else 0) *
            xVal S c x := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hrr : (xType (profList S) c x).r = r
    · by_cases hjk : xLevel (profList S) c x = j0 <;> simp [u, hrr, hjk]
    · simp [u, hrr]
  rw [hL, hwt]
  rw [Finset.sum_eq_single j0]
  · simp [u]
  · intro j hj hne
    simp [u, hne]
  · intro hnot
    exact absurd hj0 hnot

lemma sum_xVal_r_band (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r w : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) (hw1 : 1 ≤ w) :
    (∑ x : XVar (profList S) c,
        (if (xType (profList S) c x).r = r ∧
            r ≤ xLevel (profList S) c x ∧
            xLevel (profList S) c x ≤ min 7 (r + w - 1)
          then (1 : ℚ) else 0) * xVal S c x)
      = (GeneralProfileBands.gBand S w r : ℚ) := by
  have h := sum_xVal_r_le_level S hq hp6 hcell hc hr2 hr7
    (h := min 7 (r + w - 1)) (min_le_left _ _)
  rw [h]
  have hG := GeneralProfileBands.gBand_eq_sum_gbeta (S := S) (r := r) (w := w) (by omega) hw1
  rw [hq] at hG
  rw [hG]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  rw [gbeta_Bset_eq_Pleft S (by omega : 1 ≤ r)]

end

end Q7Small
end GeneralProfilesD7
