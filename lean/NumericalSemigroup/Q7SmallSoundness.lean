import NumericalSemigroup.Q7SmallModel
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.Paper5Assembly
import NumericalSemigroup.RationalLP

/-!
# Soundness of the depth-seven `n = 3,4,5` relaxation (`lem:d7n345`)

This file proves that a numerical semigroup `S` with `q(S) = 7`, `p_6 = 0`,
and `n = |P ∩ L| ∈ {3,4,5}` produces a feasible primal solution of the
type/level/band/capacity relaxation, whose objective is `G_7(S)` up to a
nonnegative cell-rounding slack.  Consequently, a verified dual certificate
(or support-branch tree) for the profile-cell pair implies
`W_0(S) ≥ Φ_7(n)`.
-/

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-! ## 1. Elementary arithmetic for the computable floor/ceiling -/

lemma floorMul_le_rat (num den : Nat) (hden : 0 < den) (c : Int) :
    ((floorMul num den c : Int) : ℚ) ≤ (c : ℚ) * (num : ℚ) / (den : ℚ) := by
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  unfold floorMul
  by_cases hc : c ≥ 0
  · rw [if_pos hc]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    rw [Int.toNat_natCast]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [le_div_iff₀ hdenQ]
    have h := Nat.div_mul_le_self (n * num) den
    have hQ : (((n * num) / den : Nat) : ℚ) * (den : ℚ) ≤ (n : ℚ) * (num : ℚ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using h :
        ((n * num) / den) * den ≤ n * num)
    exact hQ
  · have hcneg : c < 0 := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
    have hc' : c = - (m : ℤ) := by omega
    rw [if_neg hc, hc']
    have hneg : - (-(m : ℤ)) = (m : ℤ) := by ring
    rw [hneg, Int.toNat_natCast]
    simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
    set q := (m * num + den - 1) / den with hqdef
    have hle : (m * num : ℚ) / (den : ℚ) ≤ (q : ℚ) := by
      rw [div_le_iff₀ hdenQ]
      have hdiv := Nat.div_add_mod (m * num + den - 1) den
      have hrem := Nat.mod_lt (m * num + den - 1) hden
      have hden1 : 1 ≤ den := hden
      have h1 : m * num ≤ q * den := by
        set T := den * q with hTdef
        have hdiv' : T + (m * num + den - 1) % den = m * num + den - 1 := by
          simpa [T] using hdiv
        have hqT : q * den = T := by rw [Nat.mul_comm]
        rw [hqT]
        omega
      exact_mod_cast h1
    have hmul : (-(m : ℚ)) * (num : ℚ) / (den : ℚ) =
        - ((m : ℚ) * (num : ℚ) / (den : ℚ)) := by ring
    rw [hmul]
    linarith

lemma ceilPos_le_rat (num den : Nat) (hden : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (ceilPos num den : ℚ) := by
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  unfold ceilPos
  rw [div_le_iff₀ hdenQ]
  set q := (num + den - 1) / den with hqdef
  have hdiv := Nat.div_add_mod (num + den - 1) den
  have hrem := Nat.mod_lt (num + den - 1) hden
  have hden1 : 1 ≤ den := hden
  have h1 : num ≤ q * den := by
    set T := den * q with hTdef
    have hdiv' : T + (num + den - 1) % den = num + den - 1 := by
      simpa [T] using hdiv
    have hqT : q * den = T := by rw [Nat.mul_comm]
    rw [hqT]
    omega
  exact_mod_cast h1

/-- If an integer `j` satisfies `j > y - 1`, then `⌊y⌋ ≤ j`. -/
lemma floor_le_of_gt_sub_one {j : ℤ} {y : ℚ} (h : y - 1 < (j : ℚ)) :
    (Int.floor y : ℤ) ≤ j := by
  rw [Int.floor_le_iff]
  linarith

/-- If `j < y` for integer `j` and rational `y`, then `j < ⌈y⌉`. -/
lemma lt_ceil_of_lt {j : ℤ} {y : ℚ} (h : (j : ℚ) < y) :
    j < Int.ceil y := by
  rw [Int.lt_ceil]
  exact_mod_cast h


/-! ## 2. Semigroup strata and the `B = Pleft \ {m}` model -/

/-- The five-entry profile list of `S`. -/
def profList (S : NS) : List Nat :=
  [S.p 1, S.p 2, S.p 3, S.p 4, S.p 5]

lemma nOf_profList (S : NS) : nOf (profList S) = S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 := by
  rfl

lemma bCount_profList_one (S : NS) : bCount (profList S) 1 = S.p 1 - 1 := by
  simp [bCount, profList]

lemma bCount_profList_two (S : NS) : bCount (profList S) 2 = S.p 2 := by
  simp [bCount, profList]

lemma bCount_profList_three (S : NS) : bCount (profList S) 3 = S.p 3 := by
  simp [bCount, profList]

lemma bCount_profList_four (S : NS) : bCount (profList S) 4 = S.p 4 := by
  simp [bCount, profList]

lemma bCount_profList_five (S : NS) : bCount (profList S) 5 = S.p 5 := by
  simp [bCount, profList]

lemma bCount_profList_ge_six (S : NS) {u : Nat} (hu : 6 ≤ u) :
    bCount (profList S) u = 0 := by
  unfold bCount
  rw [if_neg (by omega : u ≠ 1), if_neg (by omega : ¬ u ≤ 5)]

lemma Bset_subset_Pleft (S : NS) : Bset S ⊆ S.Pleft := by
  intro x hx
  exact (Finset.mem_erase.mp hx).2

lemma Bset_subset_S (S : NS) : ∀ x ∈ Bset S, x ∈ S := by
  intro x hx
  exact Depth5Gen.Pleft_subset_S S x (Bset_subset_Pleft S hx)

lemma Bset_ge_mult (S : NS) : ∀ x ∈ Bset S, S.mult ≤ x := by
  intro x hx
  exact Depth5Gen.Pleft_ge_mult S x (Bset_subset_Pleft S hx)

/-- Every `B = Pleft \ {m}` element lies below the conductor. -/
lemma Bset_lt_conductor (S : NS) {x : Nat} (hx : x ∈ Bset S) : x < S.conductor := by
  exact ((S.mem_Pleft).1 (Bset_subset_Pleft S hx)).2

/-- For exact length `r ≥ 1`, the `B`-strata and the `Pleft`-strata coincide
on Apéry levels. -/
lemma gStratum_Bset_eq_Pleft (S : NS) {j r : Nat} (hr : 1 ≤ r) :
    Depth5Gen.gStratum S (Bset S) j r = Depth5Gen.gStratum S S.Pleft j r := by
  classical
  ext x
  constructor
  · intro hx
    rw [Depth5Gen.mem_gStratum] at hx ⊢
    rcases hx with ⟨ha, hex, hnot⟩
    have hnot' : x ∉ sumLe (Bset S) (r - 1) := by
      rcases hnot with h0 | h
      · omega
      · exact h
    refine ⟨ha, sumExact_mono_subset (Bset_subset_Pleft S) hex, Or.inr ?_⟩
    intro hle
    apply hnot'
    rw [mem_sumLe] at hle ⊢
    rcases hle with ⟨s, hs, hxs⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j ha
    have hxap := Xlevel_isApery hxX
    have hxm : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨hmx, hsub⟩
      rcases hxap.2 with hlt | hnot''
      · omega
      · exact hnot'' hsub
    exact ⟨s, hs, sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hxs hxm⟩
  · intro hx
    rw [Depth5Gen.mem_gStratum] at hx ⊢
    rcases hx with ⟨ha, hex, hnot⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j ha
    have hxap := Xlevel_isApery hxX
    have hxm : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨hmx, hsub⟩
      rcases hxap.2 with hlt | hnot'
      · omega
      · exact hnot' hsub
    refine ⟨ha, sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hex hxm, Or.inr ?_⟩
    intro hle
    have hleP : x ∈ sumLe S.Pleft (r - 1) :=
      sumLe_mono_subset (Bset_subset_Pleft S) hle
    rcases hnot with h0 | h
    · omega
    · exact h hleP

lemma gbeta_Bset_eq_Pleft (S : NS) {j r : Nat} (hr : 1 ≤ r) :
    Depth5Gen.gbeta S (Bset S) j r = Depth5Gen.gbeta S S.Pleft j r := by
  unfold Depth5Gen.gbeta
  rw [gStratum_Bset_eq_Pleft S hr]

/-- Membership in an Apéry level implies membership in the corresponding level. -/
lemma aperyLevel_inLevel (S : NS) {j x : Nat} (hj : 1 ≤ j)
    (hx : x ∈ Depth5Bands.aperyLevel S j) : S.inLevel j x := by
  exact ((S.mem_Xlevel).1 (Depth5Bands.aperyLevel_subset_Xlevel S j hx)).2

/-- The primitive `B`-stratum `A_{u,1}` coincides with the `gStratum` at `r=1`. -/
lemma AStrata_one_eq_gStratum (S : NS) {u : Nat} (hu : 1 ≤ u) :
    AStrata S u 1 = Depth5Gen.gStratum S (Bset S) u 1 := by
  classical
  ext x
  constructor
  · intro hx
    rw [Depth5Gen.mem_gStratum]
    have hmem := mem_AStrata_one.mp hx
    have hxB : x ∈ Bset S := hmem.1
    have hxS : x ∈ S := Bset_subset_S S x hxB
    have hxprim := (S.mem_primitives).1
      ((S.mem_Pleft).1 (Bset_subset_Pleft S hxB)).1
    have hxpos : 0 < x := hxprim.2.1
    have hxne : x ≠ S.mult := (Finset.mem_erase.mp hxB).1
    refine ⟨?_, mem_sumExact_one.mpr hxB, Or.inr ?_⟩
    · by_cases hult : u < S.q
      · rw [Depth5Bands.mem_aperyLevel_of_lt hult]
        have hxap : S.IsApery x := by
          refine ⟨hxS, Or.inr ?_⟩
          intro hsub
          have hposxm : 0 < x - S.mult := by
            have hge := Bset_ge_mult S x hxB
            omega
          exact hxprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hposxm
            (by omega : x = S.mult + (x - S.mult))
        have hxapMem : x ∈ S.apery := (S.mem_apery).mpr hxap
        exact (S.mem_Xlevel).mpr ⟨hxapMem, hmem.2⟩
      · exfalso
        have hlow := hmem.2.1
        have hxltc : x < S.conductor := Bset_lt_conductor S hxB
        have hc : S.conductor = S.q * S.mult - S.rho :=
          S.conductor_eq_q_mul_sub_rho
        have huq : S.q ≤ u := by omega
        have hmul : S.q * S.mult ≤ u * S.mult := Nat.mul_le_mul_right S.mult huq
        have hsub : S.q * S.mult - S.rho ≤ u * S.mult - S.rho :=
          Nat.sub_le_sub_right hmul S.rho
        omega
    · intro h0
      have hz : x = 0 := mem_sumLe_zero.mp h0
      omega
  · intro hx
    rw [Depth5Gen.mem_gStratum] at hx
    rcases hx with ⟨ha, hex, hnot⟩
    have hxB : x ∈ Bset S := mem_sumExact_one.mp hex
    exact (mem_AStrata_one).mpr ⟨hxB, aperyLevel_inLevel S hu ha⟩

lemma AStrata_one_card_eq_gbeta (S : NS) {u : Nat} (hu : 1 ≤ u) :
    (AStrata S u 1).card = Depth5Gen.gbeta S (Bset S) u 1 := by
  unfold Depth5Gen.gbeta
  rw [AStrata_one_eq_gStratum S hu]

/-- At `q = 7` with `p_6 = 0`, the `r=1` `B`-stratum cardinal is the
profile count `b_u`. -/
lemma AStrata_one_card_eq_bCount (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {u : Nat} (hu : 1 ≤ u) :
    (AStrata S u 1).card = bCount (profList S) u := by
  rw [AStrata_one_card_eq_gbeta S hu, gbeta_Bset_eq_Pleft S le_rfl]
  by_cases hu1 : u = 1
  · subst u
    rw [GeneralProfileBands.gbeta_one_one (S := S) (by omega), bCount_profList_one]
  · by_cases hu6 : u ≤ 6
    · have hu2 : 2 ≤ u := by omega
      have hult : u < S.q := by omega
      rw [GeneralProfileBands.gbeta_one_eq_of_lt (S := S) hu2 hult]
      interval_cases u
      · exact (bCount_profList_two S).symm
      · exact (bCount_profList_three S).symm
      · exact (bCount_profList_four S).symm
      · exact (bCount_profList_five S).symm
      · rw [hp6, bCount_profList_ge_six S (by omega)]
    · have hu7 : 7 ≤ u := by omega
      by_cases huq : u = 7
      · subst u
        rw [← hq, GeneralProfileBands.gbeta_q_one (S := S)]
        exact (bCount_profList_ge_six S (by omega)).symm
      · have hu8 : 8 ≤ u := by omega
        have hempty : Depth5Gen.gStratum S S.Pleft u 1 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Depth5Gen.mem_gStratum] at hx
          have hlev := aperyLevel_inLevel S (by omega : 1 ≤ u) hx.1
          have hxap := Xlevel_isApery (Depth5Bands.aperyLevel_subset_Xlevel S u hx.1)
          have hltcm : x < S.conductor + S.mult := S.apery_lt_conductor_add_mult hxap
          have hc : S.conductor = 7 * S.mult - S.rho := by
            rw [S.conductor_eq_q_mul_sub_rho, hq]
          have hlow := hlev.1
          have hm := S.mult_pos
          have h8m := Nat.mul_le_mul_right S.mult hu8
          have h8sub : 8 * S.mult - S.rho ≤ u * S.mult - S.rho :=
            Nat.sub_le_sub_right h8m S.rho
          have hcm : 8 * S.mult - S.rho = S.conductor + S.mult := by
            have := S.q_succ_mul_sub_rho
            rw [hq] at this
            simpa using this
          omega
        have hg : Depth5Gen.gbeta S S.Pleft u 1 = 0 := by
          unfold Depth5Gen.gbeta
          rw [hempty]
          simp
        rw [hg]
        exact (bCount_profList_ge_six S (by omega)).symm

/-- For `r ≥ 2`, an element of level `u` cannot be an exact `r`-fold sum
unless `u ≥ r`. -/
lemma AStrata_r_le_level (S : NS) {u r x : Nat} (hr : 2 ≤ r)
    (hx : x ∈ AStrata S u r) : r ≤ u := by
  have hxg : x ∈ Depth5Gen.gStratum S (Bset S) u r := by
    rw [← AStrata_eq_gStratum (S := S) (u := u) (r := r) (by omega)]
    exact hx
  have hxex : x ∈ sumExact (Bset S) r := (Depth5Gen.mem_gStratum.mp hxg).2.1
  have hxlev : S.inLevel u x := AStrata_inLevel hx
  have hxge : r * S.mult ≤ x := sumExact_ge (Bset_ge_mult S) hxex
  by_contra hlt
  have hu1 : u + 1 ≤ r := by omega
  have hup : (u + 1) * S.mult ≤ r * S.mult := Nat.mul_le_mul_right S.mult hu1
  have hup' : (u + 1) * S.mult - S.rho ≤ r * S.mult := by omega
  have : x < (u + 1) * S.mult - S.rho := hxlev.2
  omega

/-- In a depth-seven semigroup, every `A_{u,r}` element has heap level at
most `7`. -/
lemma AStrata_level_le_seven (S : NS) (hq : S.q = 7) {u r x : Nat}
    (hu : 1 ≤ u) (hx : x ∈ AStrata S u r) : u ≤ 7 := by
  have hxlev : S.inLevel u x := AStrata_inLevel hx
  have hxlt : x < S.conductor + S.mult := by
    by_cases hr1 : r = 1
    · subst r
      have hxB := (mem_AStrata_one.mp hx).1
      have hxc := Bset_lt_conductor S hxB
      omega
    · have hxap : S.IsApery x := by
        have hxg : x ∈ Depth5Gen.gStratum S (Bset S) u r := by
          rw [← AStrata_eq_gStratum (S := S) (u := u) (r := r) hr1]; exact hx
        exact Xlevel_isApery (Depth5Bands.aperyLevel_subset_Xlevel S u
          (Depth5Gen.gStratum_subset_aperyLevel hxg))
      exact S.apery_lt_conductor_add_mult hxap
  have hm := S.mult_pos
  have hlow := hxlev.1
  by_contra hgt
  have h8 : 8 ≤ u := by omega
  have h8m := Nat.mul_le_mul_right S.mult h8
  have h8sub : 8 * S.mult - S.rho ≤ u * S.mult - S.rho :=
    Nat.sub_le_sub_right h8m S.rho
  have hcm : 8 * S.mult - S.rho = S.conductor + S.mult := by
    have := S.q_succ_mul_sub_rho
    rw [hq] at this
    simpa using this
  omega

end

end Q7Small
end GeneralProfilesD7
