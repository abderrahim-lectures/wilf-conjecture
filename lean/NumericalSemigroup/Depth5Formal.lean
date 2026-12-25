import NumericalSemigroup.P4Elim
import NumericalSemigroup.Q5Bands

/-!
# Paper 3 (`wilf-depth5`) formalization

New declarations for the own statements of `papers/wilf-depth5.tex`
(version 2): `prop:depth5family`, `cor:depth5false`, `thm:depth5sharp`,
`cor:depth5sharp`, `thm:depth5equality`, `prop:p4elim`, `cor:p4elim`,
`thm:depth5A`, `thm:depth5B`, together with supporting lemmas.
Existing declarations recorded for `lem:depth5bands`, `lem:macaulaybands`,
`lem:cumideal`, `def:phi5` and `thm:depth5concentrated` are cited in
`results/formalization-depth5.md`.
-/

/-!
# Depth-five pure `P_3` profile `(1,0,n-1,0)`

This file formalizes Theorem `thm:depth5B` of `papers/wilf-depth5.tex`:
a depth-five numerical semigroup with profile `(1,0,n-1,0)` satisfies
`W_0(S) - rho(S) >= Phi_5(n)` for every `rho(S)`.
-/

namespace NumericalSemigroup
namespace Depth5ProfileB

open scoped BigOperators
open Section5
open Depth5Gen

noncomputable section

variable {S : NS}

/-- Under profile `(1,0,n-1,0)`, deleting the multiplicity from `Pleft`
leaves exactly `Plevel 3`. -/
lemma Pleft_erase_mult_eq_Plevel3 (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0) :
    S.Pleft.erase S.mult = S.Plevel 3 := by
  have hP2 : S.Plevel 2 = ∅ :=
    Finset.card_eq_zero.mp (show (S.Plevel 2).card = 0 from hp2)
  rw [Pleft_erase_mult_eq hq hp1 hp4, hP2, Finset.empty_union]

/-- Every exact-`r` stratum element over `Pleft` in profile `(1,0,n-1,0)`
is a sum of `r` elements of `Plevel 3`, hence is at least `r(3m-rho)`. -/
lemma gStratum_ge_P3 (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0)
    {j r x : ℕ} (hj : 1 ≤ j) (hx : x ∈ gStratum S S.Pleft j r) :
    r * (3 * S.mult - S.rho) ≤ x := by
  rcases mem_gStratum.mp hx with ⟨hxa, hexact, -⟩
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hap : S.IsApery x := Xlevel_isApery hxX
  have hxS : x ∈ S := Xlevel_mem_S hxX
  have hxpos : 0 < x := Xlevel_pos hj hxX
  have hxge : S.mult ≤ x := S.mult_le hxS hxpos
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro h
    rcases hap.2 with hlt | hnot
    · omega
    · exact hnot h.2
  have hxer := sumExact_erase_mult (S := S) (A := S.Pleft)
    (Pleft_subset_S S) hexact hnot
  rw [Pleft_erase_mult_eq_Plevel3 hq hp1 hp2 hp4] at hxer
  exact sumExact_ge (A := S.Plevel 3) (m := 3 * S.mult - S.rho)
    (fun a ha => ((S.mem_Plevel).1 ha).2.1.1) hxer

/-- No stratum over `Pleft` has exact length at least three:
`3(3m-rho) > 6m-rho >=` every Apéry upper level bound. -/
lemma gStratum_empty_of_three_le (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0)
    {j r x : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (hr : 3 ≤ r)
    (hx : x ∈ gStratum S S.Pleft j r) : False := by
  have hge := gStratum_ge_P3 hq hp1 hp2 hp4 hj1 hx
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j (mem_gStratum.mp hx).1
  have hup : x < (j + 1) * S.mult - S.rho :=
    ((S.mem_Xlevel).1 hxX).2.2
  have hbase : 3 * (3 * S.mult - S.rho) ≤ r * (3 * S.mult - S.rho) :=
    Nat.mul_le_mul_right (3 * S.mult - S.rho) hr
  have hupper : (j + 1) * S.mult - S.rho ≤ 6 * S.mult - S.rho :=
    Nat.sub_le_sub_right
      (Nat.mul_le_mul_right S.mult (by omega : j + 1 ≤ 6)) S.rho
  have hcmp : 6 * S.mult - S.rho < 3 * (3 * S.mult - S.rho) := by
    have hm := S.mult_pos
    have hrlt := S.rho_lt_mult
    omega
  omega

/-- No exact-length-two stratum over `Pleft` occurs in levels `j <= 4`:
`2(3m-rho) > 5m-rho >=` the upper bound of every level `j <= 4`. -/
lemma gStratum_empty_two_of_le_four (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0)
    {j x : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    (hx : x ∈ gStratum S S.Pleft j 2) : False := by
  have hge := gStratum_ge_P3 hq hp1 hp2 hp4 hj1 hx
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j (mem_gStratum.mp hx).1
  have hup : x < (j + 1) * S.mult - S.rho :=
    ((S.mem_Xlevel).1 hxX).2.2
  have hupper : (j + 1) * S.mult - S.rho ≤ 5 * S.mult - S.rho :=
    Nat.sub_le_sub_right
      (Nat.mul_le_mul_right S.mult (by omega : j + 1 ≤ 5)) S.rho
  have hcmp : 5 * S.mult - S.rho < 2 * (3 * S.mult - S.rho) := by
    have hm := S.mult_pos
    have hrlt := S.rho_lt_mult
    omega
  omega

lemma gbeta_eq_zero_of_three_le (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0)
    {j r : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (hr : 3 ≤ r) :
    gbeta S S.Pleft j r = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact gStratum_empty_of_three_le hq hp1 hp2 hp4 hj1 hj5 hr hx

lemma gbeta_two_eq_zero_of_le_four (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    gbeta S S.Pleft j 2 = 0 := by
  unfold gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact gStratum_empty_two_of_le_four hq hp1 hp2 hp4 hj1 hj4 hx

/-- The Apéry counts in profile `(1,0,n-1,0)`: `alpha_1 = alpha_2 = alpha_4 = 0`,
`alpha_3 = p_3`, and `alpha_5 = beta_{5,2}`. -/
theorem pureP3_alpha_eqs (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0) :
    S.alpha 1 = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = S.p 3 ∧
      S.alpha 4 = 0 ∧ S.alpha 5 = gbeta S S.Pleft 5 2 := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := gbeta_one_eq S hq
  have h51 : gbeta S S.Pleft 5 1 = 0 := gbeta_five_one_eq_zero S hq
  have h22 : gbeta S S.Pleft 2 2 = 0 :=
    gbeta_two_eq_zero_of_le_four hq hp1 hp2 hp4 (j := 2) (by norm_num) (by norm_num)
  have h32 : gbeta S S.Pleft 3 2 = 0 :=
    gbeta_two_eq_zero_of_le_four hq hp1 hp2 hp4 (j := 3) (by norm_num) (by norm_num)
  have h33 : gbeta S S.Pleft 3 3 = 0 :=
    gbeta_eq_zero_of_three_le hq hp1 hp2 hp4 (j := 3) (r := 3)
      (by norm_num) (by norm_num) (by norm_num)
  have h42 : gbeta S S.Pleft 4 2 = 0 :=
    gbeta_two_eq_zero_of_le_four hq hp1 hp2 hp4 (j := 4) (by norm_num) (by norm_num)
  have h43 : gbeta S S.Pleft 4 3 = 0 :=
    gbeta_eq_zero_of_three_le hq hp1 hp2 hp4 (j := 4) (r := 3)
      (by norm_num) (by norm_num) (by norm_num)
  have h44 : gbeta S S.Pleft 4 4 = 0 :=
    gbeta_eq_zero_of_three_le hq hp1 hp2 hp4 (j := 4) (r := 4)
      (by norm_num) (by norm_num) (by norm_num)
  have h53 : gbeta S S.Pleft 5 3 = 0 :=
    gbeta_eq_zero_of_three_le hq hp1 hp2 hp4 (j := 5) (r := 3)
      (by norm_num) (by norm_num) (by norm_num)
  have h54 : gbeta S S.Pleft 5 4 = 0 :=
    gbeta_eq_zero_of_three_le hq hp1 hp2 hp4 (j := 5) (r := 4)
      (by norm_num) (by norm_num) (by norm_num)
  have h55 : gbeta S S.Pleft 5 5 = 0 :=
    gbeta_eq_zero_of_three_le hq hp1 hp2 hp4 (j := 5) (r := 5)
      (by norm_num) (by norm_num) (by norm_num)
  have hα1 : S.alpha 1 = 0 := by
    rw [alpha_one_eq S hq, hp1]
  have hα2 : S.alpha 2 = 0 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 2) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 2 = {1, 2} by decide]
    simp [hg2, hp2, h22]
  have hα3 : S.alpha 3 = S.p 3 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 3) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [hg3, h32, h33]
  have hα4 : S.alpha 4 = 0 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 4) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp [hg4, hp4, h42, h43, h44]
  have hα5 : S.alpha 5 = gbeta S S.Pleft 5 2 := by
    have h := alpha_eq_sum_gbeta (S := S) hq (j := 5) (by norm_num) (by norm_num)
    rw [h, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp [h51, h53, h54, h55]
  exact ⟨hα1, hα2, hα3, hα4, hα5⟩

/-- Support of `alpha_5`: at most `C(|Pleft|, 2)` exact-two sums. -/
theorem pureP3_alpha5_le_choose_two (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0) :
    S.alpha 5 ≤ S.Pleft.card.choose 2 := by
  obtain ⟨-, -, -, -, hα5⟩ := pureP3_alpha_eqs (S := S) hq hp1 hp2 hp4
  rw [hα5]
  have h := sum_gbeta_le_choose (S := S) hq (r := 2) (by norm_num)
  have h22 : gbeta S S.Pleft 2 2 = 0 :=
    gbeta_two_eq_zero_of_le_four hq hp1 hp2 hp4 (j := 2) (by norm_num) (by norm_num)
  have h32 : gbeta S S.Pleft 3 2 = 0 :=
    gbeta_two_eq_zero_of_le_four hq hp1 hp2 hp4 (j := 3) (by norm_num) (by norm_num)
  have h42 : gbeta S S.Pleft 4 2 = 0 :=
    gbeta_two_eq_zero_of_le_four hq hp1 hp2 hp4 (j := 4) (by norm_num) (by norm_num)
  rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide] at h
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, h22, h32, h42, Nat.zero_add] at h
  have hc : S.Pleft.card + 2 - 2 = S.Pleft.card := by omega
  rwa [hc] at h

/-- Exact `W_0 - rho` formula in profile `(1,0,n-1,0)`. -/
theorem pureP3_W0_sub_rho_eq (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0) :
    S.W0 - (S.rho : ℤ) =
      2 * (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) -
        5 * (S.alpha 5 : ℤ) := by
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ :=
    pureP3_alpha_eqs (S := S) hq hp1 hp2 hp4
  have hcard : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 :=
    Pleft_card_eq_profile hq hp4
  have hp3n : S.p 3 = S.Pleft.card - 1 := by
    rw [hp1, hp2] at hcard
    omega
  have hPleft_pos : 1 ≤ S.Pleft.card := by omega
  have hα3Z : (S.alpha 3 : ℤ) = (S.Pleft.card : ℤ) - 1 := by
    rw [hα3, hp3n, Nat.cast_sub hPleft_pos]
    simp
  have hW := q5_W0_sub_rho (S := S) hq
  rw [hW, hα1, hα2, hα3Z, hα4, hα5]
  ring

/-- **Theorem `thm:depth5B`**: for depth five and profile `(1,0,n-1,0)`,
`W_0(S) - rho(S) >= Phi_5(n)`. -/
theorem depth5_pure_P3 (S : NS) (n : ℕ) (hq : S.q = 5)
    (hn : S.Pleft.card = n) (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0)
    (hp3 : S.p 3 = n - 1) (hp4 : S.p 4 = 0) :
    Depth5P4.phi n ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  have hWZ := pureP3_W0_sub_rho_eq (S := S) hq hp1 hp2 hp4
  have hcap := pureP3_alpha5_le_choose_two (S := S) hq hp1 hp2 hp4
  have hWZ' : S.W0 - (S.rho : ℤ) =
      2 * (n : ℤ) * ((n : ℤ) - 1) - 5 * (S.alpha 5 : ℤ) := by
    simpa [hn] using hWZ
  have hWQ : (S.W0 : ℚ) - (S.rho : ℚ) =
      2 * (n : ℚ) * ((n : ℚ) - 1) - 5 * (S.alpha 5 : ℚ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hWZ'
    push_cast at hcast
    exact hcast
  have hcap' : S.alpha 5 ≤ n.choose 2 := by
    simpa [hn] using hcap
  have hcapQ : (S.alpha 5 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    have h := hcap'
    have hQ : (S.alpha 5 : ℚ) ≤ (n.choose 2 : ℚ) := by exact_mod_cast h
    rw [Nat.cast_choose_two] at hQ
    exact hQ
  have hcard : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 :=
    Pleft_card_eq_profile hq hp4
  have hn1 : 1 ≤ n := by
    rw [hp1, hp2] at hcard
    omega
  have hn1Q : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
  have hquad : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) := by nlinarith
  have hrem : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
    by_cases h1 : n = 1
    · subst h1
      norm_num
    · have h2n : (0 : ℚ) ≤ (n : ℚ) - 2 := by
        have hn2 : 2 ≤ n := by omega
        have hn2Q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        linarith
      exact mul_nonneg hquad h2n
  have hchoose4 : (0 : ℚ) ≤ (n.choose 4 : ℚ) := by positivity
  unfold Depth5P4.phi
  rw [hWQ]
  nlinarith [hcapQ, hrem, hchoose4]

/-- `|L| = 2n+3` in profile `(1,0,n-1,0)`. -/
theorem pureP3_L_card (S : NS) (n : ℕ) (hq : S.q = 5)
    (hn : S.Pleft.card = n) (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0)
    (hp3 : S.p 3 = n - 1) (hp4 : S.p 4 = 0) :
    S.L.card = 2 * n + 3 := by
  have hL := q5_L_card (S := S) hq
  obtain ⟨hα1, hα2, hα3, hα4, -⟩ :=
    pureP3_alpha_eqs (S := S) hq hp1 hp2 hp4
  have hcard : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 :=
    Pleft_card_eq_profile hq hp4
  have hn1 : 1 ≤ n := by
    rw [hp1, hp2] at hcard
    omega
  rw [hL, hα1, hα2, hα3, hα4, hp3]
  omega

/-- `d_5 = n + alpha_5` in profile `(1,0,n-1,0)`. -/
theorem pureP3_dq (S : NS) (n : ℕ) (hq : S.q = 5)
    (hn : S.Pleft.card = n) (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0)
    (hp3 : S.p 3 = n - 1) (hp4 : S.p 4 = 0) :
    S.dq = n + S.alpha 5 := by
  have hdq := q5_dq (S := S) hq
  obtain ⟨hα1, hα2, hα3, hα4, -⟩ :=
    pureP3_alpha_eqs (S := S) hq hp1 hp2 hp4
  have hcard : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 :=
    Pleft_card_eq_profile hq hp4
  have hn1 : 1 ≤ n := by
    rw [hp1, hp2] at hcard
    omega
  rw [hdq, hα1, hα2, hα3, hα4, hp3]
  omega

/-- Intermediate sharp bound `W_0 - rho >= -n(n-1)/2`. -/
theorem pureP3_W0_sub_rho_lower (S : NS) (n : ℕ) (hq : S.q = 5)
    (hn : S.Pleft.card = n) (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0)
    (_hp3 : S.p 3 = n - 1) (hp4 : S.p 4 = 0) :
    -((n : ℚ) * ((n : ℚ) - 1) / 2) ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  have hWZ := pureP3_W0_sub_rho_eq (S := S) hq hp1 hp2 hp4
  have hcap := pureP3_alpha5_le_choose_two (S := S) hq hp1 hp2 hp4
  have hWZ' : S.W0 - (S.rho : ℤ) =
      2 * (n : ℤ) * ((n : ℤ) - 1) - 5 * (S.alpha 5 : ℤ) := by
    simpa [hn] using hWZ
  have hWQ : (S.W0 : ℚ) - (S.rho : ℚ) =
      2 * (n : ℚ) * ((n : ℚ) - 1) - 5 * (S.alpha 5 : ℚ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hWZ'
    push_cast at hcast
    exact hcast
  have hcap' : S.alpha 5 ≤ n.choose 2 := by
    simpa [hn] using hcap
  have hcapQ : (S.alpha 5 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    have hQ : (S.alpha 5 : ℚ) ≤ (n.choose 2 : ℚ) := by exact_mod_cast hcap'
    rw [Nat.cast_choose_two] at hQ
    exact hQ
  rw [hWQ]
  nlinarith [hcapQ]

/-- Self-contained form with `n = |Pleft|` and `p_3 = |Pleft| - 1`. -/
theorem depth5_pure_P3_self (S : NS) (hq : S.q = 5)
    (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0)
    (hp3 : S.p 3 = S.Pleft.card - 1) (hp4 : S.p 4 = 0) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) :=
  depth5_pure_P3 S S.Pleft.card hq rfl hp1 hp2 hp3 hp4

/-- Reduced hypothesis form: when `p_1 = 1, p_2 = 0` and `p_4 = 0`, the
profile automatically has the pure `P_3` shape `(1,0,n-1,0)` with
`n = |Pleft|`. -/
theorem depth5_pure_P3_of_p (S : NS) (hq : S.q = 5)
    (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0) (hp4 : S.p 4 = 0) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  have hcard : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 :=
    Pleft_card_eq_profile hq hp4
  have hp3 : S.p 3 = S.Pleft.card - 1 := by
    rw [hp1, hp2] at hcard
    omega
  exact depth5_pure_P3_self S hq hp1 hp2 hp3 hp4

/-- Bundled Apéry data for profile `(1,0,n-1,0)`: `alpha_1 = alpha_2 = alpha_4 = 0`,
`alpha_3 = n-1`, and `alpha_5 <= C(n,2)`. -/
theorem pureP3_apery_data (S : NS) (n : ℕ) (hq : S.q = 5)
    (hn : S.Pleft.card = n) (hp1 : S.p 1 = 1) (hp2 : S.p 2 = 0)
    (hp3 : S.p 3 = n - 1) (hp4 : S.p 4 = 0) :
    S.alpha 1 = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = n - 1 ∧
      S.alpha 4 = 0 ∧ S.alpha 5 ≤ n.choose 2 := by
  obtain ⟨hα1, hα2, hα3, hα4, -⟩ :=
    pureP3_alpha_eqs (S := S) hq hp1 hp2 hp4
  have hcap := pureP3_alpha5_le_choose_two (S := S) hq hp1 hp2 hp4
  refine ⟨hα1, hα2, ?_, hα4, ?_⟩
  · rw [hα3, hp3]
  · simpa [hn] using hcap


end

end Depth5ProfileB
end NumericalSemigroup

/-!
# Paper 3, Proposition `prop:p4elim` and Corollary `cor:p4elim`

This file bundles the `p_4`-deletion results of `P4Elim.lean` in the form of
`papers/wilf-depth5.tex` (v2) and derives the two arithmetic corollaries and
the two `Φ₅`-transfer implications.

No new axioms and no forbidden proof tokens.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Depth5P4Elim

open Section5 Depth5Gen

noncomputable section

variable {S : NS}

/-- The deleted semigroup `U = p4delete S hq` of Proposition `prop:p4elim`. -/
abbrev U (S : NS) (hq : S.q = 5) : NS := Depth5Gen.p4delete S hq

/-- `Δ = W₀(S) - W₀(U)` of Proposition `prop:p4elim`. -/
noncomputable def p4Delta (S : NS) (hq : S.q = 5) : ℤ :=
  S.W0 - (Depth5Gen.p4delete S hq).W0

/-- Membership form of `U`: generated by `P₁ ∪ P₂ ∪ P₃`, plus the tail. -/
lemma p4delete_mem_iff (hq : S.q = 5) (x : ℕ) :
    x ∈ Depth5Gen.p4delete S hq ↔
      S.conductor ≤ x ∨
        ∃ l : List ℕ,
          (∀ a ∈ l, a ∈ S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3) ∧ l.sum = x := by
  change x ∈ Depth5Gen.Uset S ↔ _
  unfold Depth5Gen.Uset Depth5Gen.A123
  rfl

lemma p4delete_p_eq {j : ℕ} (hq : S.q = 5) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (Depth5Gen.p4delete S hq).p j = S.p j := by
  unfold NS.p
  rw [Depth5Gen.p4delete_Plevel_eq hq hj1 hj3]

lemma p4delete_p_four (hq : S.q = 5) :
    (Depth5Gen.p4delete S hq).p 4 = 0 := by
  unfold NS.p
  rw [Depth5Gen.p4delete_Plevel_four hq]
  simp

/-- Bundled invariant part of Proposition `prop:p4elim`: `U` has the same
`m, c, q, ρ` as `S` and profile `(p₁, p₂, p₃, 0)`. -/
theorem p4delete_invariants (hq : S.q = 5) :
    (Depth5Gen.p4delete S hq).mult = S.mult ∧
    (Depth5Gen.p4delete S hq).conductor = S.conductor ∧
    (Depth5Gen.p4delete S hq).q = S.q ∧
    (Depth5Gen.p4delete S hq).rho = S.rho ∧
    (Depth5Gen.p4delete S hq).p 1 = S.p 1 ∧
    (Depth5Gen.p4delete S hq).p 2 = S.p 2 ∧
    (Depth5Gen.p4delete S hq).p 3 = S.p 3 ∧
    (Depth5Gen.p4delete S hq).p 4 = 0 ∧
    (Depth5Gen.p4delete S hq).Pleft.card = S.p 1 + S.p 2 + S.p 3 := by
  refine ⟨Depth5Gen.p4delete_mult hq, Depth5Gen.p4delete_conductor hq,
    Depth5Gen.p4delete_q hq, Depth5Gen.p4delete_rho hq, ?_, ?_, ?_, ?_, ?_⟩
  · exact p4delete_p_eq hq (by norm_num) (by norm_num)
  · exact p4delete_p_eq hq (by norm_num) (by norm_num)
  · exact p4delete_p_eq hq (by norm_num) (by norm_num)
  · exact p4delete_p_four hq
  · exact Depth5Gen.p4delete_Pleft_card hq

/-- `n = k + s` in the notation of Proposition `prop:p4elim`. -/
lemma Pleft_card_eq_p4delete_add (hq : S.q = 5) :
    S.Pleft.card = (Depth5Gen.p4delete S hq).Pleft.card + S.p 4 := by
  rw [Depth5Gen.p4delete_Pleft_card hq, Depth5Gen.Pleft_card_eq_profile_all hq]

/-- The left primitives of `U` are exactly `P₁ ∪ P₂ ∪ P₃` as a set. -/
lemma p4delete_Pleft_eq_union (hq : S.q = 5) :
    (Depth5Gen.p4delete S hq).Pleft =
      S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3 :=
  Depth5Gen.p4delete_Pleft hq

/-- The profile of `U` is `(p₁, p₂, p₃, 0)` at depth five. -/
lemma p4delete_profile_eq (hq : S.q = 5) :
    (Depth5Gen.p4delete S hq).profile =
      fun i : Fin ((Depth5Gen.p4delete S hq).q - 1) =>
        if i.1 = 3 then 0 else S.p (i.1 + 1) := by
  funext i
  have hqU : (Depth5Gen.p4delete S hq).q = 5 := by
    rw [Depth5Gen.p4delete_q hq]
    exact hq
  have hi : i.1 < 4 := by
    have := i.2
    omega
  unfold NS.profile
  interval_cases i.1
  · exact p4delete_p_eq hq (by norm_num) (by norm_num)
  · exact p4delete_p_eq hq (by norm_num) (by norm_num)
  · exact p4delete_p_eq hq (by norm_num) (by norm_num)
  · simp [p4delete_p_four hq]

/-- The proof inputs of Proposition `prop:p4elim`: left-part decomposition,
`δ = d₅(S) - d₅(U)` bounds, and the chain lower bound for `|L(U)|`. -/
theorem p4elim_proof_inputs (hq : S.q = 5) :
    S.L = (Depth5Gen.p4delete S hq).L ∪ S.Plevel 4 ∧
    Disjoint (Depth5Gen.p4delete S hq).L (S.Plevel 4) ∧
    S.L.card = (Depth5Gen.p4delete S hq).L.card + S.p 4 ∧
    (Depth5Gen.p4delete S hq).Dq ⊆ S.Dq ∧
    (Depth5Gen.p4delete S hq).dq ≤ S.dq ∧
    S.dq - (Depth5Gen.p4delete S hq).dq ≤ S.p 4 * (S.p 1 + S.p 2) ∧
    1 + 4 * S.p 1 + 3 * S.p 2 + 2 * S.p 3 ≤
      (Depth5Gen.p4delete S hq).L.card := by
  refine ⟨Depth5Gen.p4delete_L_union hq, Depth5Gen.p4delete_L_disjoint hq,
    Depth5Gen.p4delete_L_card hq, Depth5Gen.Dq_p4delete_subset hq,
    Depth5Gen.dq_p4delete_le hq, Depth5Gen.dq_diff_le_p4_mul hq,
    Depth5Gen.L_U_card_ge hq⟩

/-- Proposition `prop:p4elim`, difference form:
`Δ = W₀(S) - W₀(U) ≥ s(1 + s - p₂ + 3p₃)`. -/
theorem p4elim_Delta_ge (hq : S.q = 5) :
    (S.p 4 : ℤ) * (1 + (S.p 4 : ℤ) - (S.p 2 : ℤ) + 3 * (S.p 3 : ℤ)) ≤
      p4Delta S hq :=
  Depth5Gen.W0_sub_W0_p4delete_ge hq

/-- The hypotheses needed for the arithmetic transfer lemmas. -/
lemma p4_transfer_hyp (hq : S.q = 5) :
    1 ≤ (Depth5Gen.p4delete S hq).Pleft.card ∧
      S.p 2 ≤ (Depth5Gen.p4delete S hq).Pleft.card - 1 := by
  have hmP : S.mult ∈ S.Plevel 1 := Depth5Gen.mult_mem_Plevel_one (S := S)
  have hp1 : 1 ≤ S.p 1 := by
    unfold NS.p
    exact Finset.card_pos.mpr ⟨S.mult, hmP⟩
  constructor
  · rw [Depth5Gen.p4delete_Pleft_card hq]
    omega
  · rw [Depth5Gen.p4delete_Pleft_card hq]
    omega

/-- Corollary `cor:p4elim`, first inequality:
`Δ + C(n,4) - C(k,4) ≥ s²`. -/
theorem p4elim_cor_binomial (hq : S.q = 5) :
    (S.p 4 : ℤ) ^ 2 ≤
      p4Delta S hq + (S.Pleft.card.choose 4 : ℤ) -
        ((Depth5Gen.p4delete S hq).Pleft.card.choose 4 : ℤ) := by
  obtain ⟨hk, hp2⟩ := p4_transfer_hyp (S := S) hq
  have hΔ : (S.p 4 : ℤ) *
      (1 + (S.p 4 : ℤ) - (S.p 2 : ℤ) + 3 * (S.p 3 : ℤ)) ≤ p4Delta S hq :=
    p4elim_Delta_ge hq
  have h := Depth5P4.binomial_remainder_lower
    (k := (Depth5Gen.p4delete S hq).Pleft.card)
    (s := S.p 4) (p₂ := S.p 2) (p₃ := S.p 3) (Δ := p4Delta S hq) hk hp2 hΔ
  have hkadd : (Depth5Gen.p4delete S hq).Pleft.card + S.p 4 = S.Pleft.card :=
    (Pleft_card_eq_p4delete_add (S := S) hq).symm
  rw [hkadd] at h
  exact h

/-- Corollary `cor:p4elim`, second inequality in `ℚ`:
`Δ + Φ₅(k) - Φ₅(k+s) ≥ 0`. -/
theorem p4elim_cor_phi (hq : S.q = 5) :
    0 ≤ (p4Delta S hq : ℚ) +
      Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card -
      Depth5P4.phi S.Pleft.card := by
  obtain ⟨hk, hp2⟩ := p4_transfer_hyp (S := S) hq
  have hΔ : (S.p 4 : ℤ) *
      (1 + (S.p 4 : ℤ) - (S.p 2 : ℤ) + 3 * (S.p 3 : ℤ)) ≤ p4Delta S hq :=
    p4elim_Delta_ge hq
  have h := Depth5P4.corrected_transfer
    (k := (Depth5Gen.p4delete S hq).Pleft.card)
    (s := S.p 4) (p₂ := S.p 2) (p₃ := S.p 3) (Δ := p4Delta S hq) hk hp2 hΔ
  have hkadd : (Depth5Gen.p4delete S hq).Pleft.card + S.p 4 = S.Pleft.card :=
    (Pleft_card_eq_p4delete_add (S := S) hq).symm
  rw [hkadd] at h
  exact h

/-- Corollary `cor:p4elim`, second inequality doubled to integers:
`2Δ + 2(C(n,4) - C(k,4)) + (n(n-1)² - k(k-1)²) ≥ 0`. -/
theorem p4elim_cor_phi_twice (hq : S.q = 5) :
    0 ≤ 2 * p4Delta S hq +
      2 * ((S.Pleft.card.choose 4 : ℤ) -
        ((Depth5Gen.p4delete S hq).Pleft.card.choose 4 : ℤ)) +
      (Depth5P4.h2 S.Pleft.card -
        Depth5P4.h2 (Depth5Gen.p4delete S hq).Pleft.card) := by
  obtain ⟨hk, hp2⟩ := p4_transfer_hyp (S := S) hq
  have hΔ : (S.p 4 : ℤ) *
      (1 + (S.p 4 : ℤ) - (S.p 2 : ℤ) + 3 * (S.p 3 : ℤ)) ≤ p4Delta S hq :=
    p4elim_Delta_ge hq
  have h := Depth5P4.corrected_remainder_twice
    (k := (Depth5Gen.p4delete S hq).Pleft.card)
    (s := S.p 4) (p₂ := S.p 2) (p₃ := S.p 3) (Δ := p4Delta S hq) hk hp2 hΔ
  have hkadd : (Depth5Gen.p4delete S hq).Pleft.card + S.p 4 = S.Pleft.card :=
    (Pleft_card_eq_p4delete_add (S := S) hq).symm
  rw [hkadd] at h
  exact h

/-- First transfer implication of Corollary `cor:p4elim`:
`W₀(U) ≥ Φ₅(k)` implies `W₀(S) ≥ Φ₅(n)`. -/
theorem p4elim_transfer_W0 (hq : S.q = 5)
    (hU : Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card ≤
      ((Depth5Gen.p4delete S hq).W0 : ℚ)) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  have hcor := p4elim_cor_phi (S := S) hq
  have hΔQ : (p4Delta S hq : ℚ) =
      (S.W0 : ℚ) - ((Depth5Gen.p4delete S hq).W0 : ℚ) := by
    unfold p4Delta
    push_cast
    ring
  linarith

/-- Second transfer implication, in the stronger (unrestricted) form. -/
theorem p4elim_transfer_W0_sub_rho_strong (hq : S.q = 5)
    (hU : Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card ≤
      ((Depth5Gen.p4delete S hq).W0 : ℚ) - ((Depth5Gen.p4delete S hq).rho : ℚ)) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  have hcor := p4elim_cor_phi (S := S) hq
  have hΔQ : (p4Delta S hq : ℚ) =
      (S.W0 : ℚ) - ((Depth5Gen.p4delete S hq).W0 : ℚ) := by
    unfold p4Delta
    push_cast
    ring
  have hρQ : ((Depth5Gen.p4delete S hq).rho : ℚ) = (S.rho : ℚ) := by
    rw [Depth5Gen.p4delete_rho hq]
  linarith

/-- Second transfer implication of Corollary `cor:p4elim` (paper form,
assuming `U` is concentrated): `W₀(U) - ρ ≥ Φ₅(k)` implies
`W₀(S) - ρ ≥ Φ₅(n)`. -/
theorem p4elim_transfer_W0_sub_rho (hq : S.q = 5)
    (_hconc : (Depth5Gen.p4delete S hq).Pleft =
      firstLevelPrims (Depth5Gen.p4delete S hq))
    (hU : Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card ≤
      ((Depth5Gen.p4delete S hq).W0 : ℚ) - ((Depth5Gen.p4delete S hq).rho : ℚ)) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) :=
  p4elim_transfer_W0_sub_rho_strong (S := S) hq hU

/-- Final bundled corollary `cor:p4elim`: the two inequalities and the two
implications. -/
theorem p4elim_corollary (hq : S.q = 5) :
    ((S.p 4 : ℤ) ^ 2 ≤
        p4Delta S hq + (S.Pleft.card.choose 4 : ℤ) -
          ((Depth5Gen.p4delete S hq).Pleft.card.choose 4 : ℤ)) ∧
      (0 ≤ (p4Delta S hq : ℚ) +
        Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card -
        Depth5P4.phi S.Pleft.card) ∧
      (∀ (_hconc : (Depth5Gen.p4delete S hq).Pleft =
          firstLevelPrims (Depth5Gen.p4delete S hq)),
        Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card ≤
          ((Depth5Gen.p4delete S hq).W0 : ℚ) - ((Depth5Gen.p4delete S hq).rho : ℚ) →
        Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ)) ∧
      (Depth5P4.phi (Depth5Gen.p4delete S hq).Pleft.card ≤
          ((Depth5Gen.p4delete S hq).W0 : ℚ) →
        Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ)) := by
  refine ⟨p4elim_cor_binomial hq, p4elim_cor_phi hq, ?_, ?_⟩
  · intro hconc hU
    exact p4elim_transfer_W0_sub_rho hq hconc hU
  · intro hU
    exact p4elim_transfer_W0 hq hU


end

end Depth5P4Elim
end NumericalSemigroup

namespace NumericalSemigroup
namespace Depth5Formal

open Section5

/-- The base-five set `B_n = {0, 1, 5, ..., 5^(n-3)}` for `n >= 3`. -/
noncomputable def Bpow (n : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (n - 2)).image (fun i => 5 ^ i))

lemma mem_Bpow {n x : ℕ} :
    x ∈ Bpow n ↔ x = 0 ∨ ∃ i, i < n - 2 ∧ x = 5 ^ i := by
  simp only [Bpow, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, rfl⟩

lemma card_Bpow {n : ℕ} (hn : 3 ≤ n) : (Bpow n).card = n - 1 := by
  have h0not : (0 : ℕ) ∉ (Finset.range (n - 2)).image (fun i => 5 ^ i) := by
    simp
  rw [Bpow, Finset.card_insert_of_notMem h0not]
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_range]
    omega
  · intro a _ b _ hab
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 5) hab

lemma list_sum_map_range (f : ℕ → ℕ) (k : ℕ) :
    (List.map f (List.range k)).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Finset.sum_range_succ]

lemma ofDigits_map_range (f : ℕ → ℕ) (k : ℕ) :
    Nat.ofDigits 5 (List.map f (List.range k)) =
      ∑ i ∈ Finset.range k, f i * 5 ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih]
      simp [Finset.sum_range_succ, List.length_map, List.length_range, Nat.mul_comm]

/-- Base-five digit counts of a multiset over `Bpow n`. -/
def powDigits (n : ℕ) (m : Multiset ℕ) : List ℕ :=
  (List.range (n - 2)).map (fun i => m.count (5 ^ i))

lemma powDigits_length (n : ℕ) (m : Multiset ℕ) :
    (powDigits n m).length = n - 2 := by
  simp [powDigits]

lemma powDigits_lt_five {n r : ℕ} {m : Multiset ℕ} (hm : m.card = r) (hr : r ≤ 4) :
    ∀ d ∈ powDigits n m, d < 5 := by
  intro d hd
  simp only [powDigits, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨i, hi, rfl⟩
  have hle : m.count (5 ^ i) ≤ m.card := Multiset.count_le_card _ _
  omega

lemma multiset_sum_eq_ofDigits {n : ℕ} {m : Multiset ℕ}
    (hmem : ∀ a ∈ m, a ∈ Bpow n) :
    m.sum = Nat.ofDigits 5 (powDigits n m) := by
  classical
  have hmap := Finset.sum_multiset_map_count m (fun a : ℕ => a)
  have hsum1 : (Multiset.map (fun a : ℕ => a) m).sum =
      ∑ a ∈ m.toFinset, m.count a * a := by
    simpa [nsmul_eq_mul] using hmap
  rw [Multiset.map_id'] at hsum1
  have hsub : m.toFinset ⊆ Bpow n := by
    intro a ha
    exact hmem a (Multiset.mem_toFinset.mp ha)
  have hsumB : ∑ a ∈ Bpow n, m.count a * a =
      ∑ a ∈ m.toFinset, m.count a * a := by
    symm
    apply Finset.sum_subset hsub
    intro a haB ham
    have hnot : a ∉ m := by
      intro hmemm
      exact ham (Multiset.mem_toFinset.mpr hmemm)
    simp [Multiset.count_eq_zero.mpr hnot]
  have hsplit : ∑ a ∈ Bpow n, m.count a * a =
      ∑ i ∈ Finset.range (n - 2), m.count (5 ^ i) * 5 ^ i := by
    rw [Bpow]
    have h0not : (0 : ℕ) ∉ (Finset.range (n - 2)).image (fun i => 5 ^ i) := by simp
    rw [Finset.sum_insert h0not]
    rw [Nat.mul_zero, Nat.zero_add]
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 5) hab
  rw [hsum1, ← hsumB, hsplit, ← ofDigits_map_range (fun i => m.count (5 ^ i)) (n - 2)]
  rfl

lemma multiset_card_split {n r : ℕ} {m : Multiset ℕ}
    (hmem : ∀ a ∈ m, a ∈ Bpow n) (hcard : m.card = r) :
    m.count 0 + ∑ i ∈ Finset.range (n - 2), m.count (5 ^ i) = r := by
  classical
  have hsum := Multiset.sum_count_eq_card (s := Bpow n) (m := m) hmem
  rw [Bpow] at hsum
  have h0not : (0 : ℕ) ∉ (Finset.range (n - 2)).image (fun i => 5 ^ i) := by simp
  rw [Finset.sum_insert h0not, Finset.sum_image] at hsum
  · rw [hsum, hcard]
  · intro a _ b _ hab
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 5) hab

lemma symSum_injOn_Bpow {n r : ℕ} (hr : r ≤ 4) :
    Set.InjOn Depth5Bands.symSum ((Bpow n).sym r : Set (Sym ℕ r)) := by
  classical
  intro m1 hm1 m2 hm2 heq
  have hmem1 : ∀ a ∈ (m1 : Multiset ℕ), a ∈ Bpow n :=
    Finset.mem_sym_iff.mp hm1
  have hmem2 : ∀ a ∈ (m2 : Multiset ℕ), a ∈ Bpow n :=
    Finset.mem_sym_iff.mp hm2
  have hcard1 : (m1 : Multiset ℕ).card = r := m1.2
  have hcard2 : (m2 : Multiset ℕ).card = r := m2.2
  have hsum_eq : (m1 : Multiset ℕ).sum = (m2 : Multiset ℕ).sum := by
    simpa [Depth5Bands.symSum] using heq
  have hdig1 : (m1 : Multiset ℕ).sum =
      Nat.ofDigits 5 (powDigits n (m1 : Multiset ℕ)) :=
    multiset_sum_eq_ofDigits hmem1
  have hdig2 : (m2 : Multiset ℕ).sum =
      Nat.ofDigits 5 (powDigits n (m2 : Multiset ℕ)) :=
    multiset_sum_eq_ofDigits hmem2
  have hdig_eq : Nat.ofDigits 5 (powDigits n (m1 : Multiset ℕ)) =
      Nat.ofDigits 5 (powDigits n (m2 : Multiset ℕ)) := by
    rw [← hdig1, ← hdig2, hsum_eq]
  have hlen : (powDigits n (m1 : Multiset ℕ)).length =
      (powDigits n (m2 : Multiset ℕ)).length := by
    rw [powDigits_length, powDigits_length]
  have hlt1 := powDigits_lt_five (n := n) (r := r) hcard1 hr
  have hlt2 := powDigits_lt_five (n := n) (r := r) hcard2 hr
  have hlist : powDigits n (m1 : Multiset ℕ) = powDigits n (m2 : Multiset ℕ) :=
    Nat.ofDigits_inj_of_len_eq (by norm_num : 1 < 5) hlen hlt1 hlt2 hdig_eq
  have hcountPow : ∀ i, i < n - 2 →
      (m1 : Multiset ℕ).count (5 ^ i) = (m2 : Multiset ℕ).count (5 ^ i) := by
    intro i hi
    have hget := congrArg (fun l : List ℕ => l.getD i 0) hlist
    have h1 : (powDigits n (m1 : Multiset ℕ)).getD i 0 =
        (m1 : Multiset ℕ).count (5 ^ i) := by
      simp [powDigits, List.getD_eq_getElem?_getD, hi]
    have h2 : (powDigits n (m2 : Multiset ℕ)).getD i 0 =
        (m2 : Multiset ℕ).count (5 ^ i) := by
      simp [powDigits, List.getD_eq_getElem?_getD, hi]
    rw [h1, h2] at hget
    exact hget
  have hsplit1 := multiset_card_split hmem1 hcard1
  have hsplit2 := multiset_card_split hmem2 hcard2
  have hsumPow : ∑ i ∈ Finset.range (n - 2),
      (m1 : Multiset ℕ).count (5 ^ i) =
      ∑ i ∈ Finset.range (n - 2), (m2 : Multiset ℕ).count (5 ^ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hcountPow i (Finset.mem_range.mp hi)
  have hcount0 : (m1 : Multiset ℕ).count 0 = (m2 : Multiset ℕ).count 0 := by
    omega
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  by_cases ha : a ∈ Bpow n
  · rw [mem_Bpow] at ha
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · exact hcount0
    · exact hcountPow i hi
  · have hzero1 : (m1 : Multiset ℕ).count a = 0 := by
      rw [Multiset.count_eq_zero]
      intro hma
      exact ha (hmem1 a hma)
    have hzero2 : (m2 : Multiset ℕ).count a = 0 := by
      rw [Multiset.count_eq_zero]
      intro hma
      exact ha (hmem2 a hma)
    rw [hzero1, hzero2]

theorem card_sumExact_Bpow {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hr4 : r ≤ 4) :
    (sumExact (Bpow n) r).card = (n + r - 2).choose r := by
  classical
  rw [Depth5Bands.sumExact_eq_image_symSum]
  rw [Finset.card_image_of_injOn]
  · rw [Depth5Bands.card_sym]
    have hcard := card_Bpow hn
    have h : (Bpow n).card + r - 1 = n + r - 2 := by omega
    rw [h]
  · exact symSum_injOn_Bpow (n := n) (r := r) hr4

end Depth5Formal
end NumericalSemigroup
namespace NumericalSemigroup
namespace Depth5Formal

lemma sharp_phi_identity (n : ℕ) (hn : 1 ≤ n) :
    4 * (n : ℚ) * ((n : ℚ) - 1) +
        (2 * (n : ℚ) - 5) * (n.choose 2 : ℚ) +
        ((n : ℚ) - 5) * ((n + 1).choose 3 : ℚ) -
        5 * ((n + 2).choose 4 : ℚ) =
      Depth5P4.phi n := by
  have h2 : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have h3 : ((n + 1).choose 3 : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 :=
    Depth5Bands.cast_choose_three n hn
  have h4 : ((n + 2).choose 4 : ℚ) =
      ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 24 := by
    have h := Depth5Bands.cast_choose_four (n + 2)
    push_cast at h
    rw [h]
    ring
  rw [h2, h3, h4]
  unfold Depth5P4.phi
  rw [Depth5Bands.cast_choose_four n]
  ring

end Depth5Formal
end NumericalSemigroup

/-!
# Paper 3, Theorem `thm:depth5A` (`p₁ = 1`, `p₄ = 0`, `ρ = 0`)

This file records the paper-form statement of Theorem A, its edge case `n = 1`,
the rational/integer forms of `Φ₅`, and the affine TauCeti-base wrapper.

The `n ≥ 3` and `n = 2` cases are the already-proved general `p₁ = 1,
p₄ = 0` theorems `Depth5Gen.depth5_general_p1one` and
`Depth5Gen.depth5_general_p1one_n2`.  The new `n = 1` input is derived from
the Apéry-level stratification: when `|Pleft| = 1` it must be `{m}`, so every
positive-level Apéry element would be a positive multiple of `m`, which
contradicts the Apéry property.  Hence `α₁ = ... = α₅ = 0`, and Proposition 4.5
gives `d₅ = 1`, `|L| = 5`, and `W₀ = ρ`.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Section5

namespace NumericalSemigroup
namespace Depth5Formal

noncomputable section

variable {S : NS}

/-! ## The `n = 1` edge case -/

/-- Exact sums from the singleton `{m}` are the nonnegative multiples of `m`. -/
lemma sumExact_singleton_eq (m r x : ℕ) :
    x ∈ Section5.sumExact ({m} : Finset ℕ) r ↔ x = r * m := by
  induction r generalizing x with
  | zero =>
      rw [Section5.mem_sumExact_zero]
      simp
  | succ r ih =>
      rw [Section5.mem_sumExact_succ]
      constructor
      · rintro ⟨y, hy, a, ha, hxa⟩
        rw [ih] at hy
        have ham : a = m := Finset.mem_singleton.mp ha
        rw [← hxa, hy, ham]
        ring
      · intro hx
        refine ⟨r * m, (ih (r * m)).mpr rfl, m, Finset.mem_singleton_self m, ?_⟩
        rw [hx]
        ring

/-- If `|Pleft| = 1` at depth five, then `Pleft = {m}`. -/
lemma Pleft_eq_singleton_mult (hq : S.q = 5) (hn1 : S.Pleft.card = 1) :
    S.Pleft = {S.mult} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn1
  have hm : S.mult ∈ S.Pleft := Depth5Gen.mult_mem_Pleft (S := S) hq
  rw [ha] at hm
  have hma : S.mult = a := Finset.mem_singleton.mp hm
  simp [ha, hma]

/-- Multiples of the multiplicity belong to the semigroup. -/
lemma mul_mult_mem (k : ℕ) : k * S.mult ∈ S := by
  induction k with
  | zero =>
      have h0 : (0 : ℕ) ∈ S := S.zero_mem
      simpa using h0
  | succ k ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih S.mult_mem

/-- Under `|Pleft| = 1`, every positive Apéry level is empty. -/
lemma aperyLevel_eq_empty_of_Pleft_card_one (hq : S.q = 5)
    (hn1 : S.Pleft.card = 1) {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    Depth5Bands.aperyLevel S j = ∅ := by
  classical
  have hP : S.Pleft = {S.mult} := Pleft_eq_singleton_mult (S := S) hq hn1
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hxr⟩ :=
    Depth5Gen.exists_gStratum_of_aperyLevel (S := S) hq hj1 hj5 hx
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hxsum : x ∈ Section5.sumExact S.Pleft r :=
    (Depth5Gen.mem_gStratum.mp hxr).2.1
  rw [hP] at hxsum
  have hxeq : x = r * S.mult :=
    (sumExact_singleton_eq S.mult r x).mp hxsum
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hap : S.IsApery x := Section5.Xlevel_isApery hxX
  have hxge : S.mult ≤ x := by
    rw [hxeq]
    simpa using Nat.mul_le_mul_right S.mult hr1
  have hr_eq : r = (r - 1) + 1 := by omega
  have hxdecomp : x = (r - 1) * S.mult + S.mult := by
    calc
      x = r * S.mult := hxeq
      _ = ((r - 1) + 1) * S.mult := congrArg (fun t => t * S.mult) hr_eq
      _ = (r - 1) * S.mult + S.mult := by rw [Nat.add_mul, one_mul]
  have hsub_mem : x - S.mult ∈ S := by
    have hsub_eq : x - S.mult = (r - 1) * S.mult := by omega
    rw [hsub_eq]
    exact mul_mult_mem (r - 1)
  rcases hap.2 with hlt | hnot
  · omega
  · exact hnot hsub_mem

/-- Under `|Pleft| = 1`, all positive Apéry counts vanish. -/
lemma alpha_eq_zero_of_Pleft_card_one (hq : S.q = 5)
    (hn1 : S.Pleft.card = 1) {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    S.alpha j = 0 := by
  classical
  have hap := aperyLevel_eq_empty_of_Pleft_card_one (S := S) hq hn1 hj1 hj5
  rw [Depth5Gen.alpha_eq_sum_gbeta (S := S) hq hj1 hj5]
  apply Finset.sum_eq_zero
  intro r _
  unfold Depth5Gen.gbeta
  have hg : Depth5Gen.gStratum S S.Pleft j r = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxap : x ∈ Depth5Bands.aperyLevel S j :=
      Depth5Gen.gStratum_subset_aperyLevel hx
    rw [hap] at hxap
    simp at hxap
  simp [hg]

/-- The five positive Apéry counts vanish when `|Pleft| = 1`. -/
theorem n1_alpha_eq_zero (hq : S.q = 5) (hn1 : S.Pleft.card = 1) :
    S.alpha 1 = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = 0 ∧
      S.alpha 4 = 0 ∧ S.alpha 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact alpha_eq_zero_of_Pleft_card_one (S := S) hq hn1 (by norm_num) (by norm_num)
  · exact alpha_eq_zero_of_Pleft_card_one (S := S) hq hn1 (by norm_num) (by norm_num)
  · exact alpha_eq_zero_of_Pleft_card_one (S := S) hq hn1 (by norm_num) (by norm_num)
  · exact alpha_eq_zero_of_Pleft_card_one (S := S) hq hn1 (by norm_num) (by norm_num)
  · exact alpha_eq_zero_of_Pleft_card_one (S := S) hq hn1 (by norm_num) (by norm_num)

/-- Under `|Pleft| = 1`, `d₅ = 1`. -/
lemma n1_dq_eq_one (hq : S.q = 5) (hn1 : S.Pleft.card = 1) : S.dq = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := n1_alpha_eq_zero (S := S) hq hn1
  rw [Depth5Gen.q5_dq (S := S) hq, h1, h2, h3, h4, h5]

/-- Under `|Pleft| = 1`, `|L| = 5`. -/
lemma n1_L_card_eq_five (hq : S.q = 5) (hn1 : S.Pleft.card = 1) :
    S.L.card = 5 := by
  obtain ⟨h1, h2, h3, h4, _h5⟩ := n1_alpha_eq_zero (S := S) hq hn1
  rw [Depth5Gen.q5_L_card (S := S) hq, h1, h2, h3, h4]

/-- Under `|Pleft| = 1`, `W₀ = ρ`. -/
theorem n1_W0_eq_rho (hq : S.q = 5) (hn1 : S.Pleft.card = 1) :
    S.W0 = (S.rho : ℤ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := n1_alpha_eq_zero (S := S) hq hn1
  have h := Depth5Gen.q5_W0_sub_rho (S := S) hq
  rw [hn1, h1, h2, h3, h4, h5] at h
  omega

/-- Under `|Pleft| = 1` and `ρ = 0`, `W₀ = 0`. -/
theorem n1_W0_eq_zero (hq : S.q = 5) (hn1 : S.Pleft.card = 1)
    (hrho : S.rho = 0) : S.W0 = 0 := by
  rw [n1_W0_eq_rho (S := S) hq hn1, hrho]
  norm_num

/-! ## Rational and integer forms of `Φ₅` -/

/-- The paper's integer formula `Φ₅(n) = -C(n,4) - n(n-1)²/2`, written without
division as `-C(n,4) - C(n,2)(n-1)`. -/
def Phi5Int (n : ℕ) : ℤ :=
  -(n.choose 4 : ℤ) - (n.choose 2 : ℤ) * ((n : ℤ) - 1)

/-- `FinalConditional.Phi 5` agrees with the paper's integer formula. -/
lemma Phi5Int_eq_FinalConditional (n : ℕ) :
    FinalConditional.Phi 5 n = Phi5Int n := by
  apply Int.cast_injective (α := ℚ)
  rw [TauCetiTransport.Phi_five_eq_phi5 n, Phi5Int, Depth5P4.phi]
  push_cast
  rw [Nat.cast_choose_two ℚ n, Depth5P4.cast_choose_four n]
  ring

/-- The rational `Depth5P4.phi` is the cast of the paper's integer `Φ₅`. -/
lemma phi_eq_Phi5Int_cast (n : ℕ) :
    Depth5P4.phi n = (Phi5Int n : ℚ) := by
  rw [← Phi5Int_eq_FinalConditional n, TauCetiTransport.Phi_five_eq_phi5 n]

/-- Cast to `ℚ` gives the paper's literal formula `-C(n,4) - n(n-1)²/2`. -/
lemma Phi5Int_cast_eq_paper (n : ℕ) :
    (Phi5Int n : ℚ) =
      -(n.choose 4 : ℚ) - (n : ℚ) * ((n : ℚ) - 1) ^ 2 / 2 := by
  rw [← phi_eq_Phi5Int_cast n]
  unfold Depth5P4.phi
  ring

/-! ## Theorem `thm:depth5A` on the `NS` base -/

/-- **Theorem `thm:depth5A`**: for `q = 5`, `p₁ = 1`, `p₄ = 0` and `ρ = 0`,
`W₀(S) - ρ(S) ≥ Φ₅(n)`. -/
theorem depth5_A_paper (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp4 : S.p 4 = 0) (hrho : S.rho = 0) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) - (S.rho : ℚ) := by
  by_cases hn1 : S.Pleft.card = 1
  · have hzero : S.W0 = 0 := n1_W0_eq_zero (S := S) hq hn1 hrho
    have hphi1 : Depth5P4.phi 1 = 0 := by
      unfold Depth5P4.phi
      have hc : (1 : ℕ).choose 4 = 0 := Nat.choose_eq_zero_of_lt (by norm_num)
      rw [hc]
      norm_num
    rw [hn1, hzero, hrho, hphi1]
    norm_num
  · by_cases hn2 : S.Pleft.card = 2
    · have h := Depth5Gen.depth5_general_p1one_n2 (S := S) hq hp1 hp4 hn2
      have hrhoQ : (S.rho : ℚ) = 0 := by rw [hrho]; norm_num
      linarith
    · have hprof := Depth5Gen.Pleft_card_eq_profile (S := S) hq hp4
      rw [hp1] at hprof
      have hn3 : 3 ≤ S.Pleft.card := by omega
      have h := Depth5Gen.depth5_general_p1one (S := S) hq hp1 hp4 hn3
      have hrhoQ : (S.rho : ℚ) = 0 := by rw [hrho]; norm_num
      linarith

/-- The same theorem with the integer difference `W₀ - ρ` cast to `ℚ`,
matching the literal paper expression. -/
theorem depth5_A_paper_int (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp4 : S.p 4 = 0) (hrho : S.rho = 0) :
    Depth5P4.phi S.Pleft.card ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) := by
  have h := depth5_A_paper (S := S) hq hp1 hp4 hrho
  have hcast : ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) =
      (S.W0 : ℚ) - (S.rho : ℚ) := by
    push_cast
    ring
  rwa [hcast]

/-- Under `ρ = 0`, the paper bound is equivalently `W₀(S) ≥ Φ₅(n)`. -/
theorem depth5_A_paper_W0 (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp4 : S.p 4 = 0) (hrho : S.rho = 0) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  simpa [hrho] using depth5_A_paper (S := S) hq hp1 hp4 hrho

/-- Integer form of Theorem `thm:depth5A` using
`FinalConditional.Phi 5` (equivalently `Phi5Int`). -/
theorem depth5_A_paper_PhiInt (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp4 : S.p 4 = 0) (hrho : S.rho = 0) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
  have h := depth5_A_paper_int (S := S) hq hp1 hp4 hrho
  rw [← TauCetiTransport.Phi_five_eq_phi5 S.Pleft.card] at h
  exact_mod_cast h

/-- Integer form directly with the paper's `Phi5Int`. -/
theorem depth5_A_paper_Phi5Int (hq : S.q = 5) (hp1 : S.p 1 = 1)
    (hp4 : S.p 4 = 0) (hrho : S.rho = 0) :
    Phi5Int S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
  have h := depth5_A_paper_PhiInt (S := S) hq hp1 hp4 hrho
  rwa [Phi5Int_eq_FinalConditional] at h

/-! ## Affine TauCeti-base wrapper -/

/-- **Theorem `thm:depth5A` on the axioms-first TauCeti/`AddSubmonoid ℕ`
base**, in integer-difference cast form. -/
theorem depth5_A_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 5)
    (hp1 : TauCetiPath.p S 1 = 1) (hp4 : TauCetiPath.p S 4 = 0)
    (hrho : TauCetiPath.rho S = 0) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤
      ((TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) : ℤ) : ℚ) := by
  have hq2 : 2 ≤ TauCetiPath.q S := by omega
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = 5 := by
    dsimp [T]
    rw [TauCetiPath.q_toNS, hq]
  have hp1T : T.p 1 = 1 := by
    dsimp [T]
    rw [← FinalConditional.p_toNS S hS hproper 1]
    exact hp1
  have hp4T : T.p 4 = 0 := by
    dsimp [T]
    rw [← FinalConditional.p_toNS S hS hproper 4]
    exact hp4
  have hrhoT : T.rho = 0 := by
    dsimp [T]
    rw [TauCetiPath.rho_toNS, hrho]
  have hres := depth5_A_paper_int (S := T) hqT hp1T hp4T hrhoT
  have hcard : T.Pleft.card = TauCetiPath.nLeft S := by
    dsimp [T]
    rw [TauCetiPath.Pleft_toNS]
    rfl
  have hW0 : T.W0 = TauCetiPath.W0 S := by
    dsimp [T]
    exact TauCetiPath.W0_toNS S hS hproper
  have hrhoEq : T.rho = TauCetiPath.rho S := by
    dsimp [T]
    exact TauCetiPath.rho_toNS S hS hproper
  simpa [hcard, hW0, hrhoEq] using hres

/-- The same TauCeti wrapper in rational-difference form. -/
theorem depth5_A_tauCeti_rat (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 5)
    (hp1 : TauCetiPath.p S 1 = 1) (hp4 : TauCetiPath.p S 4 = 0)
    (hrho : TauCetiPath.rho S = 0) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤
      (TauCetiPath.W0 S : ℚ) - (TauCetiPath.rho S : ℚ) := by
  have h := depth5_A_tauCeti S hS hq hp1 hp4 hrho
  have hcast : ((TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) : ℤ) : ℚ) =
      (TauCetiPath.W0 S : ℚ) - (TauCetiPath.rho S : ℚ) := by
    push_cast
    ring
  rwa [hcast] at h

/-- Integer form of the TauCeti wrapper. -/
theorem depth5_A_tauCeti_PhiInt (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hp1 : TauCetiPath.p S 1 = 1) (hp4 : TauCetiPath.p S 4 = 0)
    (hrho : TauCetiPath.rho S = 0) :
    FinalConditional.Phi 5 (TauCetiPath.nLeft S) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have h := depth5_A_tauCeti S hS hq hp1 hp4 hrho
  rw [← TauCetiTransport.Phi_five_eq_phi5 (TauCetiPath.nLeft S)] at h
  exact_mod_cast h

/-- TauCeti wrapper with the paper's integer `Phi5Int`. -/
theorem depth5_A_tauCeti_Phi5Int (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hp1 : TauCetiPath.p S 1 = 1) (hp4 : TauCetiPath.p S 4 = 0)
    (hrho : TauCetiPath.rho S = 0) :
    Phi5Int (TauCetiPath.nLeft S) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have h := depth5_A_tauCeti_PhiInt S hS hq hp1 hp4 hrho
  rwa [Phi5Int_eq_FinalConditional] at h

/-- TauCeti wrapper under `ρ = 0` in the `W₀ ≥ Φ₅(n)` form. -/
theorem depth5_A_tauCeti_W0 (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 5)
    (hp1 : TauCetiPath.p S 1 = 1) (hp4 : TauCetiPath.p S 4 = 0)
    (hrho : TauCetiPath.rho S = 0) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤ (TauCetiPath.W0 S : ℚ) := by
  simpa [hrho] using depth5_A_tauCeti_rat S hS hq hp1 hp4 hrho

end

end Depth5Formal
end NumericalSemigroup

/-!
# The general sharpness family `S(B)` at depth five

This file formalizes Theorem `thm:depth5sharp` of `papers/wilf-depth5.tex` (v2):
for a finite set `B ⊆ ℕ` containing `0`, with `D = max B`, `n = |B| + 1`,
set `m = 14D+5`, `ρ = 4D+1`, `a = 19D+7`, `A = a+B`, `c = 5m-ρ` and

  `S(B) = ⟨{m} ∪ A⟩ ∪ [c, ∞)`.

We prove from the carrier definition that `q = 5`, the profile is `(n,0,0,0)`,
and
  `α₀=1, α₁=n-1, α₂=0, α₃=|2B|, α₄=|3B|, α₅=|4B|`,
hence
  `W₀(S(B)) - ρ = 4n(n-1) + (2n-5)|2B| + (n-5)|3B| - 5|4B|`.

No forbidden proof tokens are used.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Depth5Sharp

open Section5

/-! ## Parameters and the carrier -/

/-- Multiplicity parameter `m = 14D+5`. -/
def multD (D : ℕ) : ℕ := 14 * D + 5

/-- Residue parameter `ρ = 4D+1`. -/
def rhoD (D : ℕ) : ℕ := 4 * D + 1

/-- Shift parameter `a = 19D+7`. -/
def aD (D : ℕ) : ℕ := 19 * D + 7

/-- Conductor parameter `c = 66D+24 = 5m-ρ`. -/
def cD (D : ℕ) : ℕ := 66 * D + 24

/-- The shifted set `A = a + B`. -/
def AD (B : Finset ℕ) (D : ℕ) : Finset ℕ := B.image (fun b => aD D + b)

/-- The cardinality `|rB|` of the exact `r`-fold sumset of `B`. -/
def bB (B : Finset ℕ) (r : ℕ) : ℕ := (sumExact B r).card

/-- Elements generated by `{m} ∪ A`: `k*m` plus a sum of `r` elements of `A`. -/
def Gen (B : Finset ℕ) (D n : ℕ) : Prop :=
  ∃ k r y, y ∈ sumExact (AD B D) r ∧ n = k * multD D + y

/-- Carrier of `S(B) = ⟨{m} ∪ A⟩ ∪ [c, ∞)`. -/
def sharpCarrier (B : Finset ℕ) (D : ℕ) : Set ℕ :=
  {n | Gen B D n ∨ cD D ≤ n}

/-! ## Elementary arithmetic -/

lemma rhoD_lt_multD (D : ℕ) : rhoD D < multD D := by
  unfold rhoD multD; omega

lemma multD_pos (D : ℕ) : 0 < multD D := by
  unfold multD; omega

lemma rhoD_pos (D : ℕ) : 0 < rhoD D := by
  unfold rhoD; omega

lemma cD_pos (D : ℕ) : 0 < cD D := by
  unfold cD; omega

lemma aD_gt_multD (D : ℕ) : multD D < aD D := by
  unfold multD aD; omega

lemma cD_eq_five_mul_sub_rho (D : ℕ) : cD D = 5 * multD D - rhoD D := by
  unfold cD multD rhoD; omega

lemma cD_bounds (D : ℕ) :
    4 * multD D < cD D ∧ cD D < 5 * multD D := by
  unfold cD multD; omega

lemma conductor_add_mult_sub_one_eq_cD (D : ℕ) :
    cD D + multD D - 1 = 80 * D + 28 := by
  unfold cD multD; omega

/-! ## Sumset bounds for `A = a + B` -/

lemma mem_AD_bounds {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {y : ℕ} (hy : y ∈ AD B D) : aD D ≤ y ∧ y ≤ aD D + D := by
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  have hbD := hD b hb
  constructor <;> [omega; omega]

lemma AD_pos {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {y : ℕ} (hy : y ∈ AD B D) : 0 < y := by
  have h := (mem_AD_bounds hD hy).1
  have hm := aD_gt_multD D
  have := multD_pos D
  omega

/-- Every element of `r`-fold sums of `A` is bounded above by `r(a+D)`. -/
lemma sumExact_upper {A : Finset ℕ} {hi : ℕ} (hhi : ∀ x ∈ A, x ≤ hi) :
    ∀ {r x : ℕ}, x ∈ sumExact A r → x ≤ r * hi := by
  intro r
  induction r with
  | zero =>
      intro x hx
      rw [mem_sumExact_zero] at hx
      subst hx
      simp
  | succ r ih =>
      intro x hx
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      have hyhi := ih hy
      have hahi := hhi a ha
      calc y + a ≤ r * hi + hi := Nat.add_le_add hyhi hahi
        _ = (r + 1) * hi := by ring

lemma sumExact_AD_bounds {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {r y : ℕ} (hy : y ∈ sumExact (AD B D) r) :
    r * aD D ≤ y ∧ y ≤ r * (aD D + D) := by
  constructor
  · exact sumExact_ge (fun x hx => (mem_AD_bounds hD hx).1) hy
  · exact sumExact_upper (fun x hx => (mem_AD_bounds hD hx).2) hy

lemma sumExact_AD_pos {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {r y : ℕ} (hr : 1 ≤ r) (hy : y ∈ sumExact (AD B D) r) : 0 < y := by
  have h := (sumExact_AD_bounds hD hy).1
  have ha := aD_gt_multD D
  have hm := multD_pos D
  have : r * 1 ≤ r * aD D := Nat.mul_le_mul_left r (by omega)
  omega

/-! ## The shift of sumsets and `|rA| = |rB|` -/

/-- `sumExact (a + B) r` is the translate by `r*a` of `sumExact B r`. -/
lemma sumExact_AD_eq_image {B : Finset ℕ} {D : ℕ} (r : ℕ) :
    sumExact (AD B D) r =
      (sumExact B r).image (fun z => r * aD D + z) := by
  induction r with
  | zero =>
      ext x
      simp [sumExact]
  | succ r ih =>
      ext x
      constructor
      · intro hx
        rw [mem_sumExact_succ] at hx
        rcases hx with ⟨y, hy, a, ha, rfl⟩
        rw [ih, Finset.mem_image] at hy
        rcases hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
        apply Finset.mem_image.mpr
        refine ⟨z + b, ?_, ?_⟩
        · rw [mem_sumExact_succ]
          exact ⟨z, hz, b, hb, rfl⟩
        · rw [show (r + 1) * aD D = r * aD D + aD D by ring]
          omega
      · intro hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨z, hz, rfl⟩
        rw [mem_sumExact_succ] at hz
        rcases hz with ⟨z', hz', b, hb, rfl⟩
        rw [mem_sumExact_succ]
        refine ⟨r * aD D + z', ?_, aD D + b, ?_, ?_⟩
        · rw [ih]
          exact Finset.mem_image.mpr ⟨z', hz', rfl⟩
        · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
        · rw [show (r + 1) * aD D = r * aD D + aD D by ring]
          omega

lemma card_sumExact_AD_eq_bB {B : Finset ℕ} {D : ℕ} (r : ℕ) :
    (sumExact (AD B D) r).card = bB B r := by
  rw [sumExact_AD_eq_image]
  rw [Finset.card_image_of_injective]
  · rfl
  · intro x y hxy
    dsimp only at hxy
    exact Nat.add_left_cancel hxy

/-! ## Conductor: `c-1` is not generated -/

lemma no_mul_in_interval {m lo hi j : ℕ} (h1 : j * m < lo) (h2 : hi < (j + 1) * m)
    {k : ℕ} (hlo : lo ≤ k * m) (hhi : k * m ≤ hi) : False := by
  by_cases hk : k ≤ j
  · have : k * m ≤ j * m := Nat.mul_le_mul_right m hk
    omega
  · have hk' : j + 1 ≤ k := by omega
    have : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hk'
    omega

lemma not_gen_cD_sub_one {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    ¬ Gen B D (cD D - 1) := by
  rintro ⟨k, r, y, hy, heq⟩
  have hb := sumExact_AD_bounds hD hy
  have hc : cD D - 1 = 66 * D + 23 := by unfold cD; omega
  have hr3 : r ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ r := by omega
    have hlow : 4 * aD D ≤ r * aD D := Nat.mul_le_mul_right (aD D) h4
    have hle : 4 * aD D ≤ cD D - 1 := by
      have h1 : 4 * aD D ≤ r * aD D := hlow
      have h2 : r * aD D ≤ y := hb.1
      have h3 : y ≤ k * multD D + y := Nat.le_add_left _ _
      have h4 : k * multD D + y = cD D - 1 := heq.symm
      omega
    unfold aD cD at hle
    omega
  have hkm_lo : cD D - 1 - (r * (aD D + D)) ≤ k * multD D := by
    have h : k * multD D + y = cD D - 1 := heq.symm
    omega
  have hkm_hi : k * multD D ≤ cD D - 1 - r * aD D := by
    have h : k * multD D + y = cD D - 1 := heq.symm
    omega
  interval_cases r
  · have hy0 : y = 0 := by
      have hy' : y ∈ ({0} : Finset ℕ) := hy
      simpa using hy'
    subst hy0
    have hkm : k * multD D = cD D - 1 := by omega
    have h1 : 4 * multD D < cD D - 1 := by unfold multD cD; omega
    have h2 : cD D - 1 < 5 * multD D := by unfold multD cD; omega
    exact no_mul_in_interval (j := 4) h1 h2 (le_of_eq hkm.symm) (le_of_eq hkm)
  · have h1 : 3 * multD D < cD D - 1 - 1 * (aD D + D) := by
      unfold multD cD aD; omega
    have h2 : cD D - 1 - 1 * aD D < 4 * multD D := by
      unfold multD cD aD; omega
    exact no_mul_in_interval (j := 3) h1 h2 hkm_lo hkm_hi
  · have h1 : 1 * multD D < cD D - 1 - 2 * (aD D + D) := by
      unfold multD cD aD; omega
    have h2 : cD D - 1 - 2 * aD D < 2 * multD D := by
      unfold multD cD aD; omega
    exact no_mul_in_interval (j := 1) h1 h2 hkm_lo hkm_hi
  · have h1 : 0 * multD D < cD D - 1 - 3 * (aD D + D) := by
      unfold multD cD aD; omega
    have h2 : cD D - 1 - 3 * aD D < 1 * multD D := by
      unfold multD cD aD; omega
    exact no_mul_in_interval (j := 0) h1 h2 hkm_lo hkm_hi

/-! ## The numerical semigroup `S(B)` -/

noncomputable def sharpNS (B : Finset ℕ) (D : ℕ) (hD : ∀ b ∈ B, b ≤ D) : NS where
  carrier := sharpCarrier B D
  zero_mem := by
    show Gen B D 0 ∨ cD D ≤ 0
    left
    refine ⟨0, 0, 0, ?_, ?_⟩
    · exact mem_sumExact_zero.mpr rfl
    · simp
  add_mem := by
    intro a b ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · left
        rcases ha with ⟨k1, r1, y1, hy1, rfl⟩
        rcases hb with ⟨k2, r2, y2, hy2, rfl⟩
        refine ⟨k1 + k2, r1 + r2, y1 + y2, ?_, ?_⟩
        · exact sumExact_add_mem hy1 hy2
        · ring
      · right
        omega
    · right
      omega
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio (cD D))
    intro n hn
    change ¬ (Gen B D n ∨ cD D ≤ n) at hn
    simp only [Set.mem_Iio]
    omega
  exists_gap := by
    refine ⟨cD D - 1, ?_⟩
    change ¬ (Gen B D (cD D - 1) ∨ cD D ≤ cD D - 1)
    rintro (h | h)
    · exact not_gen_cD_sub_one hD h
    · have := cD_pos D; omega

lemma mem_sharpNS_iff {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) (n : ℕ) :
    n ∈ sharpNS B D hD ↔ Gen B D n ∨ cD D ≤ n := Iff.rfl

/-! ## Multiplicity and conductor -/

lemma mem_pos_ge_multD {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {n : ℕ} (hn : n ∈ sharpNS B D hD) (hpos : 0 < n) : multD D ≤ n := by
  rcases hn with hgen | htail
  · rcases hgen with ⟨k, r, y, hy, rfl⟩
    by_cases hk : k = 0
    · subst hk
      rw [Nat.zero_mul, Nat.zero_add] at *
      by_cases hr : r = 0
      · subst hr
        rw [mem_sumExact_zero] at hy
        subst hy
        omega
      · have hr1 : 1 ≤ r := by omega
        have hypos := sumExact_AD_pos hD hr1 hy
        have hlow := (sumExact_AD_bounds hD hy).1
        have ha : aD D ≤ r * aD D := by
          calc aD D = 1 * aD D := by ring
            _ ≤ r * aD D := Nat.mul_le_mul_right (aD D) hr1
        have hma := aD_gt_multD D
        omega
    · have hk1 : 1 ≤ k := by omega
      have : multD D ≤ k * multD D := by
        calc multD D = 1 * multD D := by ring
          _ ≤ k * multD D := Nat.mul_le_mul_right (multD D) hk1
      omega
  · have hc_le : multD D ≤ cD D := by
      have := cD_bounds D
      omega
    omega

lemma mult_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).mult = multD D := by
  apply le_antisymm
  · have hm : Gen B D (multD D) := ⟨1, 0, 0, mem_sumExact_zero.mpr rfl, by ring⟩
    have hmem : multD D ∈ sharpNS B D hD := Or.inl hm
    exact NS.mult_le (S := sharpNS B D hD) hmem (multD_pos D)
  · exact mem_pos_ge_multD hD (NS.mult_mem (sharpNS B D hD)) (NS.mult_pos (sharpNS B D hD))

lemma conductor_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).conductor = cD D := by
  have hgap : cD D - 1 ∉ sharpNS B D hD := by
    rw [mem_sharpNS_iff]
    rintro (h | h)
    · exact not_gen_cD_sub_one hD h
    · have := cD_pos D; omega
  have h1 : cD D - 1 ≤ (sharpNS B D hD).frob := NS.le_frob hgap
  have h2 : (sharpNS B D hD).frob ≤ cD D - 1 := by
    by_contra h
    have hge : cD D ≤ (sharpNS B D hD).frob := by omega
    exact (NS.frob_not_mem (sharpNS B D hD)) (Or.inr hge)
  unfold NS.conductor
  have := cD_pos D
  omega

lemma q_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).q = 5 := by
  unfold NS.q
  rw [conductor_sharpNS hD, mult_sharpNS hD]
  have hlo : 5 * multD D ≤ cD D + multD D - 1 := by
    unfold cD multD; omega
  have hhi : cD D + multD D - 1 < (5 + 1) * multD D := by
    unfold cD multD; omega
  exact Nat.div_eq_of_lt_le hlo hhi

lemma rho_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).rho = rhoD D := by
  unfold NS.rho
  rw [q_sharpNS hD, mult_sharpNS hD, conductor_sharpNS hD]
  unfold multD cD rhoD
  omega


/-! ## Primitive elements and the profile -/

lemma Gen_mem {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) {n : ℕ}
    (hn : Gen B D n) : n ∈ sharpNS B D hD := Or.inl hn

lemma AD_subset_S {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) {x : ℕ}
    (hx : x ∈ AD B D) : x ∈ sharpNS B D hD := by
  apply Or.inl
  refine ⟨0, 1, x, ?_, by simp⟩
  exact (mem_sumExact_one).mpr hx

lemma multD_not_mem_AD {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    multD D ∉ AD B D := by
  intro h
  have hb := (mem_AD_bounds hD h).1
  have := aD_gt_multD D
  omega

lemma isPrimitive_iff_of_lt_conductor {B : Finset ℕ} {D : ℕ}
    (hD : ∀ b ∈ B, b ≤ D) {x : ℕ}
    (hxS : x ∈ sharpNS B D hD) (hxpos : 0 < x) (hxc : x < cD D) :
    (sharpNS B D hD).IsPrimitive x ↔ x = multD D ∨ x ∈ AD B D := by
  constructor
  · intro hprim
    rcases hxS with hgen | htail
    · rcases hgen with ⟨k, r, y, hy, heq⟩
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.zero_mul, Nat.zero_add] at heq
        subst heq
        by_cases hr0 : r = 0
        · subst hr0
          rw [mem_sumExact_zero] at hy
          subst hy
          omega
        · by_cases hr1 : r = 1
          · subst hr1
            exact Or.inr ((mem_sumExact_one).mp hy)
          · have hr2 : 2 ≤ r := by omega
            rw [show r = (r - 1) + 1 by omega, mem_sumExact_succ] at hy
            rcases hy with ⟨y', hy', a, ha, hxy⟩
            have hy'S : y' ∈ sharpNS B D hD := by
              apply Or.inl
              exact ⟨0, r - 1, y', hy', by simp⟩
            have haS : a ∈ sharpNS B D hD := AD_subset_S hD ha
            have hy'pos : 0 < y' := by
              apply sumExact_AD_pos hD (r := r - 1) (by omega) hy'
            have hapos : 0 < a := AD_pos hD ha
            exact absurd hxy.symm (hprim.2.2 y' a hy'S haS hy'pos hapos)
      · have hk1 : 1 ≤ k := by omega
        by_cases hxm : x = multD D
        · exact Or.inl hxm
        · exfalso
          have hxeq : x = multD D + (x - multD D) := by
            have : multD D ≤ k * multD D := by
              calc multD D = 1 * multD D := by ring
                _ ≤ k * multD D := Nat.mul_le_mul_right (multD D) hk1
            omega
          have hsubmem : x - multD D ∈ sharpNS B D hD := by
            apply Or.inl
            refine ⟨k - 1, r, y, hy, ?_⟩
            have hk_eq : k = (k - 1) + 1 := by omega
            have hkm : k * multD D = multD D + (k - 1) * multD D := by
              conv_lhs => rw [hk_eq]
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            have hx' : x = multD D + ((k - 1) * multD D + y) := by
              calc x = k * multD D + y := heq
                _ = (multD D + (k - 1) * multD D) + y := by rw [hkm]
                _ = multD D + ((k - 1) * multD D + y) := by rw [Nat.add_assoc]
            exact Nat.sub_eq_of_eq_add' hx'
          have hsubpos : 0 < x - multD D := by
            by_contra h0
            have hz : x - multD D = 0 := by omega
            apply hxm
            omega
          have hmmem : multD D ∈ sharpNS B D hD := by
            have := NS.mult_mem (sharpNS B D hD)
            rwa [mult_sharpNS hD] at this
          exact hprim.2.2 (multD D) (x - multD D)
            hmmem hsubmem (multD_pos D) hsubpos hxeq
    · omega
  · intro h
    rcases h with rfl | hAD
    · refine ⟨Or.inl ⟨1, 0, 0, mem_sumExact_zero.mpr rfl, by ring⟩, multD_pos D, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hyge := mem_pos_ge_multD hD hy hypos
      have hzge := mem_pos_ge_multD hD hz hzpos
      omega
    · have hxS' : x ∈ sharpNS B D hD := AD_subset_S hD hAD
      have hxpos' : 0 < x := AD_pos hD hAD
      refine ⟨hxS', hxpos', ?_⟩
      intro y z hy hz hypos hzpos heq
      have hyge := mem_pos_ge_multD hD hy hypos
      have hzge := mem_pos_ge_multD hD hz hzpos
      have hbnd := mem_AD_bounds hD hAD
      have hlt : aD D + D < 2 * multD D := by unfold aD multD; omega
      omega

lemma Pleft_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Pleft = insert (multD D) (AD B D) := by
  ext x
  rw [NS.mem_Pleft, Finset.mem_insert]
  constructor
  · rintro ⟨hprimMem, hxc⟩
    have hprim := (NS.mem_primitives).1 hprimMem
    have hxcD : x < cD D := by rwa [conductor_sharpNS hD] at hxc
    have hiff := (isPrimitive_iff_of_lt_conductor hD hprim.1 hprim.2.1 hxcD).1 hprim
    rcases hiff with rfl | hAD
    · exact Or.inl rfl
    · exact Or.inr hAD
  · intro h
    have hprim : (sharpNS B D hD).IsPrimitive x := by
      rcases h with rfl | hAD
      · have hxc : multD D < cD D := by unfold multD cD; omega
        exact (isPrimitive_iff_of_lt_conductor hD
          (Or.inl ⟨1, 0, 0, mem_sumExact_zero.mpr rfl, by ring⟩)
          (multD_pos D) hxc).2 (Or.inl rfl)
      · have hxc : x < cD D := by
          have hb := mem_AD_bounds hD hAD
          unfold aD cD at *
          omega
        exact (isPrimitive_iff_of_lt_conductor hD (AD_subset_S hD hAD)
          (AD_pos hD hAD) hxc).2 (Or.inr hAD)
    have hxc : x < cD D := by
      rcases h with rfl | hAD
      · unfold multD cD; omega
      · have hb := mem_AD_bounds hD hAD
        unfold aD cD at *
        omega
    exact ⟨(NS.mem_primitives).2 hprim, by rwa [conductor_sharpNS hD]⟩

lemma Pleft_card_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Pleft.card = B.card + 1 := by
  rw [Pleft_sharpNS hD, Finset.card_insert_of_notMem (multD_not_mem_AD hD)]
  congr 1
  unfold AD
  rw [Finset.card_image_of_injective]
  intro x y hxy
  exact Nat.add_left_cancel hxy

lemma inLevel_sharpNS_iff {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (j x : ℕ) :
    (sharpNS B D hD).inLevel j x ↔
      j * multD D - rhoD D ≤ x ∧ x < (j + 1) * multD D - rhoD D := by
  unfold NS.inLevel
  rw [mult_sharpNS hD, rho_sharpNS hD]

lemma multD_mem_level_one {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).inLevel 1 (multD D) := by
  rw [inLevel_sharpNS_iff hD]
  unfold multD rhoD
  constructor <;> omega

lemma AD_mem_level_one {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {x : ℕ} (hx : x ∈ AD B D) :
    (sharpNS B D hD).inLevel 1 x := by
  rw [inLevel_sharpNS_iff hD]
  have hb := mem_AD_bounds hD hx
  unfold multD rhoD aD at *
  constructor <;> omega

lemma Plevel_one_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Plevel 1 = insert (multD D) (AD B D) := by
  rw [← Pleft_sharpNS hD]
  ext x
  rw [NS.mem_Plevel, NS.mem_Pleft]
  constructor
  · rintro ⟨hxS, hlev, hprim⟩
    have hxc : x < cD D := by
      have hup := (inLevel_sharpNS_iff hD 1 x).1 hlev |>.2
      unfold multD rhoD cD at *
      omega
    exact ⟨hprim, by rwa [conductor_sharpNS hD]⟩
  · rintro ⟨hprim, hxc⟩
    have hxprim := (NS.mem_primitives).1 hprim
    have hxcD : x < cD D := by rwa [conductor_sharpNS hD] at hxc
    refine ⟨hxprim.1, ?_, hprim⟩
    rcases (isPrimitive_iff_of_lt_conductor hD hxprim.1 hxprim.2.1 hxcD).1 hxprim with rfl | hAD
    · exact multD_mem_level_one hD
    · exact AD_mem_level_one hD hAD

lemma Plevel_sharpNS_eq {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    {j : ℕ} (hjlo : 2 ≤ j) (hjhi : j ≤ 4) :
    (sharpNS B D hD).Plevel j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases (NS.mem_Plevel).1 hx with ⟨hxS, hlev, hxprim⟩
  have hxc : x < cD D := by
    have hup := (inLevel_sharpNS_iff hD j x).1 hlev |>.2
    have hle : (j + 1) * multD D ≤ 5 * multD D :=
      Nat.mul_le_mul_right (multD D) (by omega)
    have hsub := Nat.sub_le_sub_right hle (rhoD D)
    have hc : 5 * multD D - rhoD D = cD D := by
      unfold multD rhoD cD; omega
    omega
  have hxcS : x < (sharpNS B D hD).conductor := by rwa [conductor_sharpNS hD]
  have hxP : x ∈ (sharpNS B D hD).Pleft := (NS.mem_Pleft).2 ⟨hxprim, hxcS⟩
  rw [Pleft_sharpNS hD] at hxP
  have hlev1 : (sharpNS B D hD).inLevel 1 x := by
    rcases Finset.mem_insert.mp hxP with rfl | hAD
    · exact multD_mem_level_one hD
    · exact AD_mem_level_one hD hAD
  have hjeq : j = 1 := inLevel_unique hlev hlev1
  omega

lemma p_one_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).p 1 = B.card + 1 := by
  unfold NS.p
  rw [Plevel_one_sharpNS hD, ← Pleft_sharpNS hD]
  exact Pleft_card_sharpNS hD

lemma p_two_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).p 2 = 0 := by
  unfold NS.p
  rw [Plevel_sharpNS_eq hD (j := 2) (by norm_num) (by norm_num)]
  simp

lemma p_three_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).p 3 = 0 := by
  unfold NS.p
  rw [Plevel_sharpNS_eq hD (j := 3) (by norm_num) (by norm_num)]
  simp

lemma p_four_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).p 4 = 0 := by
  unfold NS.p
  rw [Plevel_sharpNS_eq hD (j := 4) (by norm_num) (by norm_num)]
  simp

lemma Pleft_card_eq_n {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Pleft.card = B.card + 1 := Pleft_card_sharpNS hD


/-! ## Residues of sumsets and a normal form -/

lemma mem_sumExact_AD_iff {B : Finset ℕ} {D r x : ℕ} :
    x ∈ sumExact (AD B D) r ↔
      ∃ z ∈ sumExact B r, x = r * aD D + z := by
  rw [sumExact_AD_eq_image, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, hz, hzx.symm⟩
  · rintro ⟨z, hz, hxz⟩
    exact ⟨z, hz, hxz.symm⟩

/-- The four residue intervals of `1A, 3A, 2A, 4A`. -/
def inRes (D s r : ℕ) : Prop :=
  (s = 1 ∧ 5 * D + 2 ≤ r ∧ r ≤ 6 * D + 2) ∨
  (s = 2 ∧ 10 * D + 4 ≤ r ∧ r ≤ 12 * D + 4) ∨
  (s = 3 ∧ D + 1 ≤ r ∧ r ≤ 4 * D + 1) ∨
  (s = 4 ∧ 6 * D + 3 ≤ r ∧ r ≤ 10 * D + 3)

lemma inRes_pos {D s r : ℕ} (h : inRes D s r) : 0 < r := by
  rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega

lemma inRes_unique {D s t r : ℕ} (hs : inRes D s r) (ht : inRes D t r) : s = t := by
  unfold inRes at hs ht
  rcases hs with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
  rcases ht with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ <;>
  first | rfl | omega

lemma mod_eq_one {B : Finset ℕ} {D x : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ sumExact (AD B D) 1) :
    x % multD D = 5 * D + 2 + (x - aD D) := by
  rw [mem_sumExact_AD_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzD : z ≤ 1 * D := sumExact_upper hD hz
  have hzD' : z ≤ D := by simpa using hzD
  have hdecomp : 1 * aD D + z = 1 * multD D + (5 * D + 2 + z) := by
    unfold aD multD; omega
  have hlt : 5 * D + 2 + z < multD D := by unfold multD; omega
  have hsub : 1 * aD D + z - aD D = z := by unfold aD; omega
  rw [hsub, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma mod_eq_two {B : Finset ℕ} {D x : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ sumExact (AD B D) 2) :
    x % multD D = 10 * D + 4 + (x - 2 * aD D) := by
  rw [mem_sumExact_AD_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzD : z ≤ 2 * D := sumExact_upper hD hz
  have hdecomp : 2 * aD D + z = 2 * multD D + (10 * D + 4 + z) := by
    unfold aD multD; omega
  have hlt : 10 * D + 4 + z < multD D := by unfold multD; omega
  have hsub : 2 * aD D + z - 2 * aD D = z := by omega
  rw [hsub, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma mod_eq_three {B : Finset ℕ} {D x : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ sumExact (AD B D) 3) :
    x % multD D = D + 1 + (x - 3 * aD D) := by
  rw [mem_sumExact_AD_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzD : z ≤ 3 * D := sumExact_upper hD hz
  have hdecomp : 3 * aD D + z = 4 * multD D + (D + 1 + z) := by
    unfold aD multD; omega
  have hlt : D + 1 + z < multD D := by unfold multD; omega
  have hsub : 3 * aD D + z - 3 * aD D = z := by omega
  rw [hsub, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma mod_eq_four {B : Finset ℕ} {D x : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ sumExact (AD B D) 4) :
    x % multD D = 6 * D + 3 + (x - 4 * aD D) := by
  rw [mem_sumExact_AD_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzD : z ≤ 4 * D := sumExact_upper hD hz
  have hdecomp : 4 * aD D + z = 5 * multD D + (6 * D + 3 + z) := by
    unfold aD multD; omega
  have hlt : 6 * D + 3 + z < multD D := by unfold multD; omega
  have hsub : 4 * aD D + z - 4 * aD D = z := by omega
  rw [hsub, hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma mod_inRes {B : Finset ℕ} {D s x : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hx : x ∈ sumExact (AD B D) s) :
    inRes D s (x % multD D) := by
  rw [mem_sumExact_AD_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzD : z ≤ s * D := sumExact_upper hD hz
  interval_cases s
  · left
    refine ⟨rfl, ?_, ?_⟩
    · have hx1 : 1 * aD D + z ∈ sumExact (AD B D) 1 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_one hD hx1
      have hsub : 1 * aD D + z - aD D = z := by unfold aD; omega
      rw [h, hsub]
      omega
    · have hx1 : 1 * aD D + z ∈ sumExact (AD B D) 1 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_one hD hx1
      have hsub : 1 * aD D + z - aD D = z := by unfold aD; omega
      rw [h, hsub]
      omega
  · right; left
    refine ⟨rfl, ?_, ?_⟩
    · have hx2 : 2 * aD D + z ∈ sumExact (AD B D) 2 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_two hD hx2
      have hsub : 2 * aD D + z - 2 * aD D = z := by omega
      rw [h, hsub]
      omega
    · have hx2 : 2 * aD D + z ∈ sumExact (AD B D) 2 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_two hD hx2
      have hsub : 2 * aD D + z - 2 * aD D = z := by omega
      rw [h, hsub]
      omega
  · right; right; left
    refine ⟨rfl, ?_, ?_⟩
    · have hx3 : 3 * aD D + z ∈ sumExact (AD B D) 3 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_three hD hx3
      have hsub : 3 * aD D + z - 3 * aD D = z := by omega
      rw [h, hsub]
      omega
    · have hx3 : 3 * aD D + z ∈ sumExact (AD B D) 3 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_three hD hx3
      have hsub : 3 * aD D + z - 3 * aD D = z := by omega
      rw [h, hsub]
      omega
  · right; right; right
    refine ⟨rfl, ?_, ?_⟩
    · have hx4 : 4 * aD D + z ∈ sumExact (AD B D) 4 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_four hD hx4
      have hsub : 4 * aD D + z - 4 * aD D = z := by omega
      rw [h, hsub]
      omega
    · have hx4 : 4 * aD D + z ∈ sumExact (AD B D) 4 :=
        mem_sumExact_AD_iff.mpr ⟨z, hz, rfl⟩
      have h := mod_eq_four hD hx4
      have hsub : 4 * aD D + z - 4 * aD D = z := by omega
      rw [h, hsub]
      omega

lemma sumExact_AD_normal_form {B : Finset ℕ} {D s t k x y : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (ht : t ≤ 4)
    (hx : x ∈ sumExact (AD B D) s) (hy : y ∈ sumExact (AD B D) t)
    (heq : x = k * multD D + y) :
    k = 0 ∧ t = s ∧ x = y := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [mem_sumExact_zero] at hy
    subst hy
    rw [Nat.add_zero] at heq
    have hin := mod_inRes hD hs1 hs4 hx
    have hpos := inRes_pos hin
    have hzero : x % multD D = 0 := by
      rw [heq]
      rw [Nat.mul_comm k (multD D)]
      exact Nat.mul_mod_right _ _
    omega
  · have ht1 : 1 ≤ t := by omega
    have hxin := mod_inRes hD hs1 hs4 hx
    have hyin := mod_inRes hD ht1 ht hy
    have hmodxy : x % multD D = y % multD D := by
      rw [heq, Nat.mul_add_mod_self_right]
    have hyin' : inRes D t (x % multD D) := by rwa [hmodxy]
    have hst : s = t := inRes_unique hxin hyin'
    subst hst
    rw [mem_sumExact_AD_iff] at hx hy
    rcases hx with ⟨z, hz, hxeq⟩
    rcases hy with ⟨z', hz', hyeq⟩
    have hzD : z ≤ s * D := sumExact_upper hD hz
    have hz'D : z' ≤ s * D := sumExact_upper hD hz'
    have hsD : s * D ≤ 4 * D := Nat.mul_le_mul_right D hs4
    have hzlt : z < multD D := by unfold multD; omega
    have hcancel : z = k * multD D + z' := by
      have h1 : s * aD D + z = k * multD D + (s * aD D + z') := by
        calc s * aD D + z = x := hxeq.symm
          _ = k * multD D + y := heq
          _ = k * multD D + (s * aD D + z') := by rw [hyeq]
      have h2 : k * multD D + (s * aD D + z') =
          s * aD D + (k * multD D + z') := by omega
      rw [h2] at h1
      exact Nat.add_left_cancel h1
    have hk0 : k = 0 := by
      by_contra hk
      have hk1 : 1 ≤ k := by omega
      have : multD D ≤ k * multD D := by
        calc multD D = 1 * multD D := by ring
          _ ≤ k * multD D := Nat.mul_le_mul_right (multD D) hk1
      omega
    subst hk0
    simp only [Nat.zero_mul, Nat.zero_add] at hcancel
    refine ⟨rfl, rfl, ?_⟩
    rw [hxeq, hyeq, hcancel]

/-! ## Apéry elements: passage to sumsets -/

lemma Gen_add {B : Finset ℕ} {D a b : ℕ}
    (ha : Gen B D a) (hb : Gen B D b) : Gen B D (a + b) := by
  rcases ha with ⟨k1, r1, y1, hy1, rfl⟩
  rcases hb with ⟨k2, r2, y2, hy2, rfl⟩
  refine ⟨k1 + k2, r1 + r2, y1 + y2, sumExact_add_mem hy1 hy2, ?_⟩
  ring

lemma eq_sumExact_of_isApery_gen {B : Finset ℕ} {D x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hxAp : x ∈ (sharpNS B D hD).apery) (hxGen : Gen B D x) :
    ∃ r, x ∈ sumExact (AD B D) r := by
  rcases hxGen with ⟨k, r, y, hy, heq⟩
  have hAp := (NS.mem_apery).1 hxAp
  have hap2 := hAp.2
  rw [mult_sharpNS hD] at hap2
  have hk0 : k = 0 := by
    by_contra hk
    have hk1 : 1 ≤ k := by omega
    have hge : multD D ≤ k * multD D := by
      calc multD D = 1 * multD D := by ring
        _ ≤ k * multD D := Nat.mul_le_mul_right (multD D) hk1
    have hxge : multD D ≤ x := by omega
    rcases hap2 with hlt | hnot
    · omega
    · apply hnot
      apply Or.inl
      refine ⟨k - 1, r, y, hy, ?_⟩
      have hk_eq : k = (k - 1) + 1 := by omega
      have hkm : k * multD D = multD D + (k - 1) * multD D := by
        conv_lhs => rw [hk_eq]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hx' : x = multD D + ((k - 1) * multD D + y) := by
        calc x = k * multD D + y := heq
          _ = (multD D + (k - 1) * multD D) + y := by rw [hkm]
          _ = multD D + ((k - 1) * multD D + y) := by rw [Nat.add_assoc]
      exact Nat.sub_eq_of_eq_add' hx'
  subst hk0
  simp only [Nat.zero_mul, Nat.zero_add] at heq
  exact ⟨r, by rwa [heq]⟩

lemma isApery_lt_conductor_mem_sumExact {B : Finset ℕ} {D x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hxAp : x ∈ (sharpNS B D hD).apery) (hxc : x < cD D) :
    ∃ r, x ∈ sumExact (AD B D) r := by
  have hxS := ((NS.mem_apery).1 hxAp).1
  rcases hxS with hgen | htail
  · exact eq_sumExact_of_isApery_gen hD hxAp hgen
  · omega

lemma gen_of_not_primitive_of_lt_conductor_add_mult {B : Finset ℕ} {D x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hxS : x ∈ sharpNS B D hD) (hxpos : 0 < x)
    (hxnotprim : x ∉ (sharpNS B D hD).primitives)
    (hxlt : x < cD D + multD D) : Gen B D x := by
  have hnot : ¬ (∀ y z : ℕ, y ∈ sharpNS B D hD → z ∈ sharpNS B D hD →
      0 < y → 0 < z → x ≠ y + z) := by
    intro hall
    exact hxnotprim ((NS.mem_primitives).2 ⟨hxS, hxpos, hall⟩)
  push Not at hnot
  rcases hnot with ⟨y, z, hyS, hzS, hypos, hzpos, hxy⟩
  have hyc : y < cD D := by
    by_contra hge
    have hge' : cD D ≤ y := by omega
    have hzlt : z < multD D := by omega
    have hzge := mem_pos_ge_multD hD hzS hzpos
    omega
  have hzc : z < cD D := by
    by_contra hge
    have hge' : cD D ≤ z := by omega
    have hylt : y < multD D := by omega
    have hyge := mem_pos_ge_multD hD hyS hypos
    omega
  have hyGen : Gen B D y := by
    rcases hyS with h | h
    · exact h
    · omega
  have hzGen : Gen B D z := by
    rcases hzS with h | h
    · exact h
    · omega
  have hsum := Gen_add hyGen hzGen
  rw [← hxy] at hsum
  exact hsum

lemma XqMinusP_mem_sumExact {B : Finset ℕ} {D x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ (sharpNS B D hD).XqMinusP) :
    ∃ r, x ∈ sumExact (AD B D) r := by
  classical
  unfold NS.XqMinusP at hx
  rw [Finset.mem_filter] at hx
  rcases hx with ⟨hxX, hxnotprim⟩
  have hxX' := (NS.mem_Xlevel).1 hxX
  have hxAp := hxX'.1
  have hlev := hxX'.2
  have hq : (sharpNS B D hD).q = 5 := q_sharpNS hD
  have hxS := ((NS.mem_apery).1 hxAp).1
  have hxpos : 0 < x := by
    have hlev5 : (sharpNS B D hD).inLevel 5 x := by rwa [hq] at hlev
    have hlow := ((inLevel_sharpNS_iff hD 5 x).1 hlev5).1
    have hc : 5 * multD D - rhoD D = cD D := by unfold multD rhoD cD; omega
    have hcpos := cD_pos D
    omega
  have hxlt : x < cD D + multD D := by
    have hlt := NS.apery_lt_conductor_add_mult (S := sharpNS B D hD)
      ((NS.mem_apery).1 hxAp)
    rw [conductor_sharpNS hD, mult_sharpNS hD] at hlt
    exact hlt
  have hxnotprim' : x ∉ (sharpNS B D hD).primitives := hxnotprim
  have hGen := gen_of_not_primitive_of_lt_conductor_add_mult hD hxS hxpos hxnotprim' hxlt
  exact eq_sumExact_of_isApery_gen hD hxAp hGen

lemma sumExact_index_le_four {B : Finset ℕ} {D r x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ sumExact (AD B D) r) (hlt : x < cD D + multD D) : r ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ r := by omega
  have hlow : 5 * aD D ≤ r * aD D := Nat.mul_le_mul_right (aD D) h5
  have hxlow := (sumExact_AD_bounds hD hx).1
  unfold aD cD multD at *
  omega

lemma sumExact_index_le_three {B : Finset ℕ} {D r x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D)
    (hx : x ∈ sumExact (AD B D) r) (hlt : x < cD D) : r ≤ 3 := by
  by_contra h
  have h4 : 4 ≤ r := by omega
  have hlow : 4 * aD D ≤ r * aD D := Nat.mul_le_mul_right (aD D) h4
  have hxlow := (sumExact_AD_bounds hD hx).1
  unfold aD cD at *
  omega


lemma card_AD (B : Finset ℕ) (D : ℕ) : (AD B D).card = B.card := by
  unfold AD
  rw [Finset.card_image_of_injective]
  intro x y hxy
  exact Nat.add_left_cancel hxy

/-! ## Apéry levels for the sharp family -/

lemma sumExact_AD_subset_S {B : Finset ℕ} {D s x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D) (hx : x ∈ sumExact (AD B D) s) :
    x ∈ sharpNS B D hD := by
  apply Or.inl
  exact ⟨0, s, x, hx, by simp⟩

lemma Xlevel_lt_conductor {B : Finset ℕ} {D j x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D) (hj : j ≤ 4)
    (hx : x ∈ (sharpNS B D hD).Xlevel j) : x < cD D := by
  have hlev := ((NS.mem_Xlevel).1 hx).2
  have hup := ((inLevel_sharpNS_iff hD j x).1 hlev).2
  have hmul' : (j + 1) * multD D ≤ 5 * multD D := by
    have : j + 1 ≤ 5 := by omega
    exact Nat.mul_le_mul_right (multD D) this
  have hsub := Nat.sub_le_sub_right hmul' (rhoD D)
  have hc : 5 * multD D - rhoD D = cD D := by unfold multD rhoD cD; omega
  omega

lemma sumExact_AD_apery {B : Finset ℕ} {D s x : ℕ}
    (hD : ∀ b ∈ B, b ≤ D) (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hx : x ∈ sumExact (AD B D) s) :
    (sharpNS B D hD).IsApery x := by
  have hxS : x ∈ sharpNS B D hD := sumExact_AD_subset_S hD hx
  have hxge : multD D ≤ x := by
    have hlow := (sumExact_AD_bounds hD hx).1
    have hsa : aD D ≤ s * aD D := by
      calc aD D = 1 * aD D := by ring
        _ ≤ s * aD D := Nat.mul_le_mul_right (aD D) hs1
    have hma := aD_gt_multD D
    omega
  refine ⟨hxS, ?_⟩
  by_cases hlt : x < (sharpNS B D hD).mult
  · exact Or.inl hlt
  · right
    rw [mult_sharpNS hD] at hlt ⊢
    intro hxmS
    have hxub := (sumExact_AD_bounds hD hx).2
    have hsubub : s * (aD D + D) ≤ 4 * (aD D + D) :=
      Nat.mul_le_mul_right (aD D + D) hs4
    have hxm_lt_c : x - multD D < cD D := by
      unfold aD cD multD at *
      omega
    have hgen : Gen B D (x - multD D) := by
      rcases hxmS with h | h
      · exact h
      · omega
    rcases hgen with ⟨k, t, y, hy, heq⟩
    have hyle : y ≤ x - multD D := by omega
    have ht : t ≤ 4 := by
      apply sumExact_index_le_four hD hy
      have hcpos := cD_pos D
      have hmpos := multD_pos D
      omega
    have hxeq : x = (k + 1) * multD D + y := by
      have hsub : multD D + (x - multD D) = x := Nat.add_sub_cancel' hxge
      calc x = multD D + (x - multD D) := hsub.symm
        _ = multD D + (k * multD D + y) := by rw [heq]
        _ = (k + 1) * multD D + y := by ring
    have hnf := sumExact_AD_normal_form hD hs1 hs4 ht hx hy hxeq
    omega

lemma Xlevel_one_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Xlevel 1 = AD B D := by
  ext x
  constructor
  · intro hx
    have hx' := (NS.mem_Xlevel).1 hx
    have hxc := Xlevel_lt_conductor hD (j := 1) (by norm_num) hx
    obtain ⟨r, hr⟩ := isApery_lt_conductor_mem_sumExact hD hx'.1 hxc
    have hr3 : r ≤ 3 := sumExact_index_le_three hD hr hxc
    have hlow := ((inLevel_sharpNS_iff hD 1 x).1 hx'.2).1
    have hup := ((inLevel_sharpNS_iff hD 1 x).1 hx'.2).2
    rcases (sumExact_AD_bounds hD hr) with ⟨hmin, hmax⟩
    interval_cases r
    · rw [mem_sumExact_zero] at hr
      subst hr
      unfold multD rhoD at hlow
      omega
    · exact (mem_sumExact_one).mp hr
    · unfold aD multD rhoD at *
      omega
    · unfold aD multD rhoD at *
      omega
  · intro hx
    refine (NS.mem_Xlevel).2 ⟨(NS.mem_apery).2 ?_, ?_⟩
    · exact sumExact_AD_apery hD (s := 1) (by norm_num) (by norm_num)
        (mem_sumExact_one.mpr hx)
    · rw [inLevel_sharpNS_iff hD]
      have hb := mem_AD_bounds hD hx
      unfold multD rhoD aD at *
      constructor <;> omega

lemma Xlevel_two_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Xlevel 2 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' := (NS.mem_Xlevel).1 hx
  have hxc := Xlevel_lt_conductor hD (j := 2) (by norm_num) hx
  obtain ⟨r, hr⟩ := isApery_lt_conductor_mem_sumExact hD hx'.1 hxc
  have hr3 : r ≤ 3 := sumExact_index_le_three hD hr hxc
  have hlow := ((inLevel_sharpNS_iff hD 2 x).1 hx'.2).1
  have hup := ((inLevel_sharpNS_iff hD 2 x).1 hx'.2).2
  rcases (sumExact_AD_bounds hD hr) with ⟨hmin, hmax⟩
  interval_cases r
  · rw [mem_sumExact_zero] at hr
    subst hr
    unfold multD rhoD at hlow
    omega
  · unfold aD multD rhoD at *
    omega
  · unfold aD multD rhoD at *
    omega
  · unfold aD multD rhoD at *
    omega

lemma Xlevel_three_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Xlevel 3 = sumExact (AD B D) 2 := by
  ext x
  constructor
  · intro hx
    have hx' := (NS.mem_Xlevel).1 hx
    have hxc := Xlevel_lt_conductor hD (j := 3) (by norm_num) hx
    obtain ⟨r, hr⟩ := isApery_lt_conductor_mem_sumExact hD hx'.1 hxc
    have hr3 : r ≤ 3 := sumExact_index_le_three hD hr hxc
    have hlow := ((inLevel_sharpNS_iff hD 3 x).1 hx'.2).1
    have hup := ((inLevel_sharpNS_iff hD 3 x).1 hx'.2).2
    rcases (sumExact_AD_bounds hD hr) with ⟨hmin, hmax⟩
    interval_cases r
    · rw [mem_sumExact_zero] at hr
      subst hr
      unfold multD rhoD at hlow
      omega
    · unfold aD multD rhoD at *
      omega
    · exact hr
    · unfold aD multD rhoD at *
      omega
  · intro hx
    refine (NS.mem_Xlevel).2 ⟨(NS.mem_apery).2 ?_, ?_⟩
    · exact sumExact_AD_apery hD (s := 2) (by norm_num) (by norm_num) hx
    · rw [inLevel_sharpNS_iff hD]
      have hb := sumExact_AD_bounds hD hx
      unfold aD multD rhoD at *
      constructor <;> omega

lemma Xlevel_four_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).Xlevel 4 = sumExact (AD B D) 3 := by
  ext x
  constructor
  · intro hx
    have hx' := (NS.mem_Xlevel).1 hx
    have hxc := Xlevel_lt_conductor hD (j := 4) (by norm_num) hx
    obtain ⟨r, hr⟩ := isApery_lt_conductor_mem_sumExact hD hx'.1 hxc
    have hr3 : r ≤ 3 := sumExact_index_le_three hD hr hxc
    have hlow := ((inLevel_sharpNS_iff hD 4 x).1 hx'.2).1
    have hup := ((inLevel_sharpNS_iff hD 4 x).1 hx'.2).2
    rcases (sumExact_AD_bounds hD hr) with ⟨hmin, hmax⟩
    interval_cases r
    · rw [mem_sumExact_zero] at hr
      subst hr
      unfold multD rhoD at hlow
      omega
    · unfold aD multD rhoD at *
      omega
    · unfold aD multD rhoD at *
      omega
    · exact hr
  · intro hx
    refine (NS.mem_Xlevel).2 ⟨(NS.mem_apery).2 ?_, ?_⟩
    · exact sumExact_AD_apery hD (s := 3) (by norm_num) (by norm_num) hx
    · rw [inLevel_sharpNS_iff hD]
      have hb := sumExact_AD_bounds hD hx
      unfold aD multD rhoD at *
      constructor <;> omega

lemma XqMinusP_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).XqMinusP = sumExact (AD B D) 4 := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := XqMinusP_mem_sumExact hD hx
    have hq := q_sharpNS hD
    unfold NS.XqMinusP at hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxXq, -⟩
    have hxX5 : x ∈ (sharpNS B D hD).Xlevel 5 := by
      rwa [hq] at hxXq
    have hlev5 := ((NS.mem_Xlevel).1 hxX5).2
    have hAp := ((NS.mem_Xlevel).1 hxX5).1
    have hlow := ((inLevel_sharpNS_iff hD 5 x).1 hlev5).1
    have hlt := NS.apery_lt_conductor_add_mult (S := sharpNS B D hD)
      ((NS.mem_apery).1 hAp)
    rw [conductor_sharpNS hD, mult_sharpNS hD] at hlt
    have hr4 : r ≤ 4 := sumExact_index_le_four hD hr hlt
    have hc : 5 * multD D - rhoD D = cD D := by unfold multD rhoD cD; omega
    have hb := sumExact_AD_bounds hD hr
    have hrge : 4 ≤ r := by
      by_contra h
      have hr3 : r ≤ 3 := by omega
      have hle : r * (aD D + D) ≤ 3 * (aD D + D) :=
        Nat.mul_le_mul_right (aD D + D) hr3
      unfold aD cD multD rhoD at *
      omega
    have hr_eq : r = 4 := by omega
    rwa [hr_eq] at hr
  · intro hx
    have hAp : (sharpNS B D hD).IsApery x :=
      sumExact_AD_apery hD (s := 4) (by norm_num) (by norm_num) hx
    have hlev5 : (sharpNS B D hD).inLevel 5 x := by
      rw [inLevel_sharpNS_iff hD]
      have hb := sumExact_AD_bounds hD hx
      unfold aD multD rhoD at *
      constructor <;> omega
    have hnotprim : ¬ (sharpNS B D hD).IsPrimitive x :=
      Depth5Bands.not_isPrimitive_of_sumExact (S := sharpNS B D hD)
        (A := AD B D) (fun a ha => AD_pos hD ha)
        (fun a ha => AD_subset_S hD ha) (by norm_num) hx
    have hnotmem : x ∉ (sharpNS B D hD).primitives := by
      intro hm
      exact hnotprim ((NS.mem_primitives).1 hm)
    unfold NS.XqMinusP
    rw [Finset.mem_filter]
    refine ⟨?_, hnotmem⟩
    rw [q_sharpNS hD]
    exact (NS.mem_Xlevel).2 ⟨(NS.mem_apery).2 hAp, hlev5⟩

/-! ## The `α_i` and the `W₀ - ρ` formula -/

lemma alpha_zero_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).alpha 0 = 1 := by
  have hq := q_sharpNS hD
  have hα : (sharpNS B D hD).alpha 0 = ((sharpNS B D hD).Xlevel 0).card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
  rw [hα, Depth5Gen.Xlevel_zero_eq]
  simp

lemma alpha_one_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).alpha 1 = B.card := by
  have hq := q_sharpNS hD
  have hα : (sharpNS B D hD).alpha 1 = ((sharpNS B D hD).Xlevel 1).card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
  rw [hα, Xlevel_one_sharpNS hD, card_AD]

lemma alpha_two_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).alpha 2 = 0 := by
  have hq := q_sharpNS hD
  have hα : (sharpNS B D hD).alpha 2 = ((sharpNS B D hD).Xlevel 2).card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
  rw [hα, Xlevel_two_sharpNS hD]
  simp

lemma alpha_three_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).alpha 3 = bB B 2 := by
  have hq := q_sharpNS hD
  have hα : (sharpNS B D hD).alpha 3 = ((sharpNS B D hD).Xlevel 3).card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
  rw [hα, Xlevel_three_sharpNS hD, card_sumExact_AD_eq_bB]

lemma alpha_four_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).alpha 4 = bB B 3 := by
  have hq := q_sharpNS hD
  have hα : (sharpNS B D hD).alpha 4 = ((sharpNS B D hD).Xlevel 4).card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega)]
  rw [hα, Xlevel_four_sharpNS hD, card_sumExact_AD_eq_bB]

lemma alpha_five_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).alpha 5 = bB B 4 := by
  have hq := q_sharpNS hD
  have hα : (sharpNS B D hD).alpha 5 = ((sharpNS B D hD).XqMinusP).card := by
    unfold NS.alpha
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [hα, XqMinusP_sharpNS hD, card_sumExact_AD_eq_bB]

lemma dq_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).dq = B.card + 1 + bB B 2 + bB B 3 + bB B 4 := by
  have hq := q_sharpNS hD
  have hdq := Depth5Gen.q5_dq (sharpNS B D hD) hq
  rw [alpha_one_sharpNS hD, alpha_two_sharpNS hD,
    alpha_three_sharpNS hD, alpha_four_sharpNS hD, alpha_five_sharpNS hD] at hdq
  omega

lemma L_card_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).L.card = 4 * (B.card + 1) + 1 + 2 * bB B 2 + bB B 3 := by
  have hq := q_sharpNS hD
  have hL := Depth5Gen.q5_L_card (sharpNS B D hD) hq
  rw [alpha_one_sharpNS hD, alpha_two_sharpNS hD,
    alpha_three_sharpNS hD, alpha_four_sharpNS hD] at hL
  omega

lemma W0_sub_rho_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D) :
    (sharpNS B D hD).W0 - ((sharpNS B D hD).rho : ℤ) =
      4 * ((B.card + 1 : ℕ) : ℤ) * (((B.card + 1 : ℕ) : ℤ) - 1) +
        (2 * ((B.card + 1 : ℕ) : ℤ) - 5) * (bB B 2 : ℤ) +
        (((B.card + 1 : ℕ) : ℤ) - 5) * (bB B 3 : ℤ) -
        5 * (bB B 4 : ℤ) := by
  have hq := q_sharpNS hD
  have hP := Pleft_card_sharpNS hD
  have hW := Depth5Gen.q5_W0_sub_rho (sharpNS B D hD) hq
  rw [alpha_one_sharpNS hD, alpha_two_sharpNS hD,
    alpha_three_sharpNS hD, alpha_four_sharpNS hD, alpha_five_sharpNS hD] at hW
  rw [hP] at hW
  -- substitute `B.card + 1 - 1 = B.card` in Int
  have hcast : ((B.card + 1 : ℕ) : ℤ) - 1 = (B.card : ℤ) := by
    push_cast
    ring
  rw [hcast] at hW
  rw [hW]
  push_cast
  ring


lemma profile_apply_sharpNS {B : Finset ℕ} {D : ℕ} (hD : ∀ b ∈ B, b ≤ D)
    (i : ℕ) (hi : i < (sharpNS B D hD).q - 1) :
    (sharpNS B D hD).profile ⟨i, hi⟩ = if i = 0 then B.card + 1 else 0 := by
  have hq := q_sharpNS hD
  have hi4 : i < 4 := by omega
  unfold NS.profile
  have hpi : (sharpNS B D hD).p (i + 1) =
      if i = 0 then B.card + 1 else 0 := by
    interval_cases i
    · simpa using p_one_sharpNS hD
    · simpa using p_two_sharpNS hD
    · simpa using p_three_sharpNS hD
    · simpa using p_four_sharpNS hD
  simpa using hpi

/-- Paper statement of `thm:depth5sharp` for a parameter `D` that is the maximum
of `B` (we only need `D ∈ B` for the paper match and `b ≤ D` for all `b ∈ B`). -/
theorem depth5sharp_core (B : Finset ℕ) (D : ℕ) (h0 : 0 ∈ B)
    (hDmem : D ∈ B) (hDmax : ∀ b ∈ B, b ≤ D) :
    let S := sharpNS B D hDmax
    let n := B.card + 1
    S.mult = 14 * D + 5 ∧
    S.conductor = 66 * D + 24 ∧
    S.conductor = 5 * S.mult - S.rho ∧
    S.q = 5 ∧ S.rho = 4 * D + 1 ∧
    S.p 1 = n ∧ S.p 2 = 0 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
    S.Pleft.card = n ∧
    S.alpha 0 = 1 ∧ S.alpha 1 = n - 1 ∧ S.alpha 2 = 0 ∧
    S.alpha 3 = bB B 2 ∧ S.alpha 4 = bB B 3 ∧ S.alpha 5 = bB B 4 ∧
    S.dq = n + bB B 2 + bB B 3 + bB B 4 ∧
    S.L.card = 4 * n + 1 + 2 * bB B 2 + bB B 3 ∧
    S.W0 - (S.rho : ℤ) =
      4 * (n : ℤ) * ((n : ℤ) - 1) +
        (2 * (n : ℤ) - 5) * (bB B 2 : ℤ) +
        ((n : ℤ) - 5) * (bB B 3 : ℤ) -
        5 * (bB B 4 : ℤ) := by
  dsimp only
  have hq := q_sharpNS hDmax
  have hmult := mult_sharpNS hDmax
  have hcond := conductor_sharpNS hDmax
  have hrho := rho_sharpNS hDmax
  have hp1 := p_one_sharpNS hDmax
  have hp2 := p_two_sharpNS hDmax
  have hp3 := p_three_sharpNS hDmax
  have hp4 := p_four_sharpNS hDmax
  have hP := Pleft_card_sharpNS hDmax
  have hα0 := alpha_zero_sharpNS hDmax
  have hα1 := alpha_one_sharpNS hDmax
  have hα2 := alpha_two_sharpNS hDmax
  have hα3 := alpha_three_sharpNS hDmax
  have hα4 := alpha_four_sharpNS hDmax
  have hα5 := alpha_five_sharpNS hDmax
  have hdq := dq_sharpNS hDmax
  have hL := L_card_sharpNS hDmax
  have hW := W0_sub_rho_sharpNS hDmax
  refine ⟨hmult, hcond, ?_, hq, hrho, hp1, hp2, hp3, hp4, hP,
    hα0, ?_, hα2, hα3, hα4, hα5, hdq, hL, hW⟩
  · rw [hcond, hmult, hrho]
    unfold multD cD rhoD
    omega
  · rw [hα1]
    omega

/-- `D = max B` for a finite set `B` containing `0`. -/
def maxB (B : Finset ℕ) (h0 : 0 ∈ B) : ℕ := B.max' ⟨0, h0⟩

lemma maxB_mem (B : Finset ℕ) (h0 : 0 ∈ B) : maxB B h0 ∈ B :=
  Finset.max'_mem B ⟨0, h0⟩

lemma le_maxB (B : Finset ℕ) (h0 : 0 ∈ B) {b : ℕ} (hb : b ∈ B) : b ≤ maxB B h0 :=
  Finset.le_max' B b hb

/-- The semigroup `S(B)` of Theorem `thm:depth5sharp`. -/
noncomputable def sharpS (B : Finset ℕ) (h0 : 0 ∈ B) : NS :=
  sharpNS B (maxB B h0) (fun _ hb => le_maxB B h0 hb)

/-- **Theorem `thm:depth5sharp`** of `papers/wilf-depth5.tex`. -/
theorem depth5sharp (B : Finset ℕ) (h0 : 0 ∈ B) :
    let D := maxB B h0
    let S := sharpS B h0
    let n := B.card + 1
    S.mult = 14 * D + 5 ∧
    S.conductor = 66 * D + 24 ∧
    S.conductor = 5 * S.mult - S.rho ∧
    S.q = 5 ∧ S.rho = 4 * D + 1 ∧
    S.p 1 = n ∧ S.p 2 = 0 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
    S.Pleft.card = n ∧
    S.alpha 0 = 1 ∧ S.alpha 1 = n - 1 ∧ S.alpha 2 = 0 ∧
    S.alpha 3 = bB B 2 ∧ S.alpha 4 = bB B 3 ∧ S.alpha 5 = bB B 4 ∧
    S.dq = n + bB B 2 + bB B 3 + bB B 4 ∧
    S.L.card = 4 * n + 1 + 2 * bB B 2 + bB B 3 ∧
    S.W0 - (S.rho : ℤ) =
      4 * (n : ℤ) * ((n : ℤ) - 1) +
        (2 * (n : ℤ) - 5) * (bB B 2 : ℤ) +
        ((n : ℤ) - 5) * (bB B 3 : ℤ) -
        5 * (bB B 4 : ℤ) := by
  dsimp only
  have h := depth5sharp_core B (maxB B h0) h0 (maxB_mem B h0)
    (fun b hb => le_maxB B h0 hb)
  simpa [sharpS, maxB] using h

end Depth5Sharp
end NumericalSemigroup

namespace NumericalSemigroup
namespace Depth5Formal

open Depth5Sharp Section5

lemma Bpow_zero_mem (n : ℕ) : 0 ∈ Bpow n := by
  simp [Bpow]

lemma Bpow_le_pow {n : ℕ} (hn : 3 ≤ n) {b : ℕ} (hb : b ∈ Bpow n) :
    b ≤ 5 ^ (n - 3) := by
  rw [mem_Bpow] at hb
  rcases hb with rfl | ⟨i, hi, rfl⟩
  · positivity
  · exact Nat.pow_le_pow_right (by norm_num : 0 < 5) (by omega)

lemma Bpow_max {n : ℕ} (hn : 3 ≤ n) :
    Depth5Sharp.maxB (Bpow n) (Bpow_zero_mem n) = 5 ^ (n - 3) := by
  apply le_antisymm
  · exact Bpow_le_pow hn (Depth5Sharp.maxB_mem (Bpow n) (Bpow_zero_mem n))
  · apply Depth5Sharp.le_maxB
    rw [mem_Bpow]
    exact Or.inr ⟨n - 3, by omega, rfl⟩

lemma bB_Bpow {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    Depth5Sharp.bB (Bpow n) r = (n + r - 2).choose r := by
  unfold Depth5Sharp.bB
  exact card_sumExact_Bpow hn hr1 hr4

/-- **Corollary `cor:depth5sharp`**, base-five part: for `n ≥ 3` the
base-five family `B_n` attains `Φ₅(n)` in Theorem `thm:depth5sharp`. -/
theorem depth5sharp_Bpow {n : ℕ} (hn : 3 ≤ n) :
    let S := Depth5Sharp.sharpS (Bpow n) (Bpow_zero_mem n)
    S.q = 5 ∧ S.rho = 4 * 5 ^ (n - 3) + 1 ∧
      S.p 1 = n ∧ S.p 2 = 0 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
      (S.W0 : ℚ) - (S.rho : ℚ) = Depth5P4.phi n := by
  dsimp only
  unfold Depth5Sharp.sharpS
  let h0 : 0 ∈ Bpow n := Bpow_zero_mem n
  let B := Bpow n
  let D := Depth5Sharp.maxB B h0
  have hDmax : ∀ b ∈ B, b ≤ D := fun b hb => Depth5Sharp.le_maxB B h0 hb
  have hD : D = 5 ^ (n - 3) := Bpow_max hn
  have hcardn : B.card + 1 = n := by
    have := card_Bpow hn
    change (Bpow n).card + 1 = n
    omega
  have hq := Depth5Sharp.q_sharpNS (B := B) (D := D) hDmax
  have hrho := Depth5Sharp.rho_sharpNS (B := B) (D := D) hDmax
  have hp1 := Depth5Sharp.p_one_sharpNS (B := B) (D := D) hDmax
  have hp2 := Depth5Sharp.p_two_sharpNS (B := B) (D := D) hDmax
  have hp3 := Depth5Sharp.p_three_sharpNS (B := B) (D := D) hDmax
  have hp4 := Depth5Sharp.p_four_sharpNS (B := B) (D := D) hDmax
  have hW := Depth5Sharp.W0_sub_rho_sharpNS (B := B) (D := D) hDmax
  have hb2 : Depth5Sharp.bB B 2 = n.choose 2 := by
    change Depth5Sharp.bB (Bpow n) 2 = n.choose 2
    exact bB_Bpow hn (by norm_num) (by norm_num)
  have hb3 : Depth5Sharp.bB B 3 = (n + 1).choose 3 := by
    change Depth5Sharp.bB (Bpow n) 3 = (n + 1).choose 3
    exact bB_Bpow hn (by norm_num) (by norm_num)
  have hb4 : Depth5Sharp.bB B 4 = (n + 2).choose 4 := by
    change Depth5Sharp.bB (Bpow n) 4 = (n + 2).choose 4
    exact bB_Bpow hn (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq
  · rw [hrho, hD]
    unfold Depth5Sharp.rhoD
    ring
  · rw [hp1, hcardn]
  · exact hp2
  · exact hp3
  · exact hp4
  · rw [hcardn, hb2, hb3, hb4] at hW
    have hWQ := congrArg (fun z : ℤ => (z : ℚ)) hW
    push_cast at hWQ
    rw [hWQ]
    exact sharp_phi_identity n (by omega)

lemma sharpNS_zero_carrier :
    (Depth5Sharp.sharpNS ({0} : Finset ℕ) 0
      (by intro b hb; simp at hb; omega)).carrier =
      {x : ℕ | 24 ≤ x ∨ ∃ k r : ℕ, x = 5 * k + 7 * r} := by
  ext x
  constructor
  · intro hx
    change Depth5Sharp.Gen {0} 0 x ∨ Depth5Sharp.cD 0 ≤ x at hx
    rcases hx with ⟨k, r, y, hy, hxy⟩ | htail
    · right
      have hAD : Depth5Sharp.AD {0} 0 = {7} := by
        simp [Depth5Sharp.AD, Depth5Sharp.aD]
      rw [hAD] at hy
      have hy7 : y = r * 7 := N2Semigroup.mem_sumExact_singleton.mp hy
      refine ⟨k, r, ?_⟩
      have hm : Depth5Sharp.multD 0 = 5 := by unfold Depth5Sharp.multD; norm_num
      rw [hm] at hxy
      rw [hxy, hy7]
      ring
    · left
      have hc : Depth5Sharp.cD 0 = 24 := by unfold Depth5Sharp.cD; norm_num
      rw [hc] at htail
      exact htail
  · intro hx
    change Depth5Sharp.Gen {0} 0 x ∨ Depth5Sharp.cD 0 ≤ x
    rcases hx with htail | ⟨k, r, hxkr⟩
    · right
      have hc : Depth5Sharp.cD 0 = 24 := by unfold Depth5Sharp.cD; norm_num
      rw [hc]
      exact htail
    · left
      refine ⟨k, r, r * 7, ?_, ?_⟩
      · rw [show Depth5Sharp.AD {0} 0 = {7} by simp [Depth5Sharp.AD, Depth5Sharp.aD]]
        exact N2Semigroup.mem_sumExact_singleton.mpr rfl
      · have hm : Depth5Sharp.multD 0 = 5 := by unfold Depth5Sharp.multD; norm_num
        rw [hm, hxkr]
        ring

/-- Corollary `cor:depth5sharp`, base-five part and `n = 2` witness. -/
theorem cor_depth5sharp :
    (∀ n ≥ 3, let S := Depth5Sharp.sharpS (Bpow n) (Bpow_zero_mem n)
      (S.W0 : ℚ) - (S.rho : ℚ) = Depth5P4.phi n) ∧
    (let S := Depth5Sharp.sharpS ({0} : Finset ℕ) (Finset.mem_singleton_self 0)
     S.q = 5 ∧ S.rho = 1 ∧ S.Pleft.card = 2 ∧
       S.carrier = {x : ℕ | 24 ≤ x ∨ ∃ k r : ℕ, x = 5 * k + 7 * r} ∧
       (S.W0 : ℚ) - (S.rho : ℚ) = Depth5P4.phi 2) := by
  constructor
  · intro n hn
    exact (depth5sharp_Bpow hn).2.2.2.2.2.2
  · dsimp only
    unfold Depth5Sharp.sharpS
    let h0 : 0 ∈ ({0} : Finset ℕ) := Finset.mem_singleton_self 0
    have hmax : Depth5Sharp.maxB ({0} : Finset ℕ) h0 = 0 := by
      apply le_antisymm
      · have := Depth5Sharp.maxB_mem ({0} : Finset ℕ) h0
        simpa using this
      · exact Nat.zero_le _
    have hDmax : ∀ b ∈ ({0} : Finset ℕ), b ≤ Depth5Sharp.maxB ({0} : Finset ℕ) h0 :=
      fun b hb => Depth5Sharp.le_maxB ({0} : Finset ℕ) h0 hb
    have hDzero : ∀ b ∈ ({0} : Finset ℕ), b ≤ 0 := by
      intro b hb; simp at hb; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Depth5Sharp.q_sharpNS (B := {0}) (D := Depth5Sharp.maxB {0} h0) hDmax
    · change (Depth5Sharp.sharpNS {0} (Depth5Sharp.maxB {0} h0) hDmax).rho = 1
      rw [Depth5Sharp.rho_sharpNS (B := {0}) (D := Depth5Sharp.maxB {0} h0) hDmax, hmax]
      unfold Depth5Sharp.rhoD
      norm_num
    · change (Depth5Sharp.sharpNS {0} (Depth5Sharp.maxB {0} h0) hDmax).Pleft.card = 2
      rw [Depth5Sharp.Pleft_card_sharpNS (B := {0}) (D := Depth5Sharp.maxB {0} h0) hDmax]
      simp
    · change Depth5Sharp.sharpCarrier {0} (Depth5Sharp.maxB {0} h0) = _
      rw [hmax]
      exact sharpNS_zero_carrier
    · have hW := Depth5Sharp.W0_sub_rho_sharpNS (B := {0})
        (D := Depth5Sharp.maxB {0} h0) hDmax
      have hb2 : Depth5Sharp.bB ({0} : Finset ℕ) 2 = 1 := by
        unfold Depth5Sharp.bB
        have hset : sumExact ({0} : Finset ℕ) 2 = {0} := by
          ext ν
          rw [N2Semigroup.mem_sumExact_singleton]
          simp
        rw [hset]; simp
      have hb3 : Depth5Sharp.bB ({0} : Finset ℕ) 3 = 1 := by
        unfold Depth5Sharp.bB
        have hset : sumExact ({0} : Finset ℕ) 3 = {0} := by
          ext ν
          rw [N2Semigroup.mem_sumExact_singleton]
          simp
        rw [hset]; simp
      have hb4 : Depth5Sharp.bB ({0} : Finset ℕ) 4 = 1 := by
        unfold Depth5Sharp.bB
        have hset : sumExact ({0} : Finset ℕ) 4 = {0} := by
          ext ν
          rw [N2Semigroup.mem_sumExact_singleton]
          simp
        rw [hset]; simp
      have hcard : (({0} : Finset ℕ).card + 1) = 2 := by simp
      rw [hcard, hb2, hb3, hb4] at hW
      have hWQ := congrArg (fun z : ℤ => (z : ℚ)) hW
      push_cast at hWQ
      rw [hWQ]
      have hphi2 : Depth5P4.phi 2 = -1 := by
        unfold Depth5P4.phi
        rw [Nat.choose_eq_zero_of_lt (by norm_num : 2 < 4)]
        norm_num
      rw [hphi2]

end Depth5Formal
end NumericalSemigroup

/-!
# Equality arithmetic for the concentrated depth-five bound

Pure rational-arithmetic equality cases behind `thm:depth5equality`.
The inputs are the two sumset bounds and the five band-Macaulay
inequalities of `Depth5Bands`; the conclusion is the forced vanishing of
all strata except `β_{3,2} = C(n,2)`, `β_{4,3} = C(n+1,3)`,
`β_{5,4} = C(n+2,4)`.
-/

open scoped BigOperators

set_option maxHeartbeats 1200000

namespace NumericalSemigroup
namespace Depth5Equality

open Depth5Bands

/-- The vector value of `Fform` on the equality configuration is `Phi`. -/
theorem Fform_vector_eq_Phi (n : ℕ) (hn : 1 ≤ n) :
    Depth5Phi.Fform (n : ℚ) 0 (n.choose 2 : ℚ) 0
      ((n + 1).choose 3 : ℚ) 0 0 ((n + 2).choose 4 : ℚ) 0 =
      Depth5Phi.Phi (n : ℚ) := by
  unfold Depth5Phi.Fform Depth5Phi.Phi
  have h2 : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have h3 := Depth5Bands.cast_choose_three n hn
  have h4 := Depth5Bands.cast_choose_four (n + 2)
  rw [h2, h3, h4]
  push_cast
  ring

/-- Equality in the rational depth-five certificate forces the beta vector
`(0, C(n,2), 0, C(n+1,3), 0, 0, C(n+2,4), 0)`. -/
theorem eq_vector_of_Fform_eq_Phi (n A B C D E F G H : ℕ) (hn : 1 ≤ n)
    (hcap2 : A + B ≤ n.choose 2)
    (hcap3 : C + D + E ≤ (n + 1).choose 3)
    (h13 : 3 * C ≤ (n + 1) * A)
    (h14 : 4 * F ≤ (n + 2) * C)
    (h15 : 5 * H ≤ (n + 3) * F)
    (h24 : 4 * (F + G) ≤ (n + 2) * (C + D))
    (h33 : 3 * (C + D + E) ≤ (n + 1) * (A + B))
    (hF : Depth5Phi.Fform (n : ℚ) (A : ℚ) (B : ℚ) (C : ℚ) (D : ℚ)
        (E : ℚ) (F : ℚ) (G : ℚ) (H : ℚ) = Depth5Phi.Phi (n : ℚ)) :
    A = 0 ∧ B = n.choose 2 ∧ C = 0 ∧ D = (n + 1).choose 3 ∧
      E = 0 ∧ F = 0 ∧ G = (n + 2).choose 4 ∧ H = 0 := by
  -- Cast the numerical hypotheses to `ℚ`.
  have hcap2q : (A : ℚ) + (B : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    have h : ((A + B : ℕ) : ℚ) ≤ (n.choose 2 : ℚ) := by exact_mod_cast hcap2
    push_cast at h
    rwa [Nat.cast_choose_two] at h
  have hcap3q : (C : ℚ) + (D : ℚ) + (E : ℚ) ≤
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
    have h : ((C + D + E : ℕ) : ℚ) ≤ ((n + 1).choose 3 : ℚ) := by
      exact_mod_cast hcap3
    push_cast at h
    rwa [Depth5Bands.cast_choose_three n hn] at h
  have h13q : 3 * (C : ℚ) ≤ ((n : ℚ) + 1) * (A : ℚ) := by
    have h : ((3 * C : ℕ) : ℚ) ≤ (((n + 1) * A : ℕ) : ℚ) := by
      exact_mod_cast h13
    push_cast at h; exact h
  have h14q : 4 * (F : ℚ) ≤ ((n : ℚ) + 2) * (C : ℚ) := by
    have h : ((4 * F : ℕ) : ℚ) ≤ (((n + 2) * C : ℕ) : ℚ) := by
      exact_mod_cast h14
    push_cast at h; exact h
  have h15q : 5 * (H : ℚ) ≤ ((n : ℚ) + 3) * (F : ℚ) := by
    have h : ((5 * H : ℕ) : ℚ) ≤ (((n + 3) * F : ℕ) : ℚ) := by
      exact_mod_cast h15
    push_cast at h; exact h
  have h24q : 4 * ((F : ℚ) + (G : ℚ)) ≤
      ((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) := by
    have h : ((4 * (F + G) : ℕ) : ℚ) ≤ (((n + 2) * (C + D) : ℕ) : ℚ) := by
      exact_mod_cast h24
    push_cast at h; exact h
  have h33q : 3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) ≤
      ((n : ℚ) + 1) * ((A : ℚ) + (B : ℚ)) := by
    have h : ((3 * (C + D + E) : ℕ) : ℚ) ≤
        (((n + 1) * (A + B) : ℕ) : ℚ) := by
      exact_mod_cast h33
    push_cast at h; exact h
  -- Nonnegativity of the natural variables in `ℚ`.
  have hAn : (0 : ℚ) ≤ (A : ℚ) := by positivity
  have hBn : (0 : ℚ) ≤ (B : ℚ) := by positivity
  have hCn : (0 : ℚ) ≤ (C : ℚ) := by positivity
  have hDn : (0 : ℚ) ≤ (D : ℚ) := by positivity
  have hEn : (0 : ℚ) ≤ (E : ℚ) := by positivity
  have hFn : (0 : ℚ) ≤ (F : ℚ) := by positivity
  have hGn : (0 : ℚ) ≤ (G : ℚ) := by positivity
  have hHn : (0 : ℚ) ≤ (H : ℚ) := by positivity
  -- The nonnegative slacks.
  have hT15 : 0 ≤ ((n : ℚ) + 3) * (F : ℚ) - 5 * (H : ℚ) := by linarith
  have hT24 : 0 ≤ ((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) -
      4 * ((F : ℚ) + (G : ℚ)) := by linarith
  have hT14 : 0 ≤ ((n : ℚ) + 2) * (C : ℚ) - 4 * (F : ℚ) := by linarith
  have hT24m : 0 ≤ (5 / 4 : ℚ) * (((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) -
      4 * ((F : ℚ) + (G : ℚ))) := mul_nonneg (by norm_num) hT24
  have hT14m : 0 ≤ (3 / 4 : ℚ) * (((n : ℚ) + 2) * (C : ℚ) -
      4 * (F : ℚ)) := mul_nonneg (by norm_num) hT14
  -- The exact slack decomposition of `Fform - Phi`.
  have hsum0 : (Depth5Phi.Qform (n : ℚ) (A : ℚ) (B : ℚ) (C : ℚ) (D : ℚ) (E : ℚ) +
        Depth5Phi.K (n : ℚ))
      + (((n : ℚ) + 3) * (F : ℚ) - 5 * (H : ℚ))
      + (5 / 4 : ℚ) * (((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) -
          4 * ((F : ℚ) + (G : ℚ)))
      + (3 / 4 : ℚ) * (((n : ℚ) + 2) * (C : ℚ) - 4 * (F : ℚ)) = 0 := by
    have hred := Depth5Phi.reduction_identity (n : ℚ) (A : ℚ) (B : ℚ)
      (C : ℚ) (D : ℚ) (E : ℚ) (F : ℚ) (G : ℚ) (H : ℚ)
    have htarg := Depth5Phi.target_identity (n : ℚ)
    rw [hF] at hred
    linarith
  have hQK_nonneg : 0 ≤ Depth5Phi.Qform (n : ℚ) (A : ℚ) (B : ℚ)
      (C : ℚ) (D : ℚ) (E : ℚ) + Depth5Phi.K (n : ℚ) := by
    by_cases hn2 : 2 ≤ n
    · have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
      have hQ := Depth5Phi.integer_cases_nonneg n (A : ℚ) (B : ℚ) (C : ℚ)
        (D : ℚ) (E : ℚ) hn2Z (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) hcap2q hcap3q h13q h33q
      push_cast at hQ
      exact hQ
    · have hn1' : n = 1 := by omega
      subst n
      norm_num at hcap2 hcap3
      have hA : A = 0 := by omega
      have hB : B = 0 := by omega
      have hC : C = 0 := by omega
      have hD : D = 0 := by omega
      have hE : E = 0 := by omega
      subst A; subst B; subst C; subst D; subst E
      norm_num [Depth5Phi.Qform, Depth5Phi.K]
  -- Equality forces all four pieces of the slack decomposition to vanish.
  have hQK0 : Depth5Phi.Qform (n : ℚ) (A : ℚ) (B : ℚ) (C : ℚ) (D : ℚ)
      (E : ℚ) + Depth5Phi.K (n : ℚ) = 0 := by linarith
  have hT15z : ((n : ℚ) + 3) * (F : ℚ) - 5 * (H : ℚ) = 0 := by linarith
  have hT24z : ((n : ℚ) + 2) * ((C : ℚ) + (D : ℚ)) -
      4 * ((F : ℚ) + (G : ℚ)) = 0 := by linarith
  have hT14z : ((n : ℚ) + 2) * (C : ℚ) - 4 * (F : ℚ) = 0 := by linarith
  -- Case `n = 1` is immediate from the sumset caps.
  by_cases hn1 : n = 1
  · subst n
    norm_num at hcap2 hcap3
    have hA : A = 0 := by omega
    have hB : B = 0 := by omega
    have hC : C = 0 := by omega
    have hD : D = 0 := by omega
    have hE : E = 0 := by omega
    have hF' : F = 0 := by omega
    have hG : G = 0 := by omega
    have hH : H = 0 := by omega
    subst A; subst B; subst C; subst D; subst E; subst F; subst G; subst H
    norm_num
  have hn2 : 2 ≤ n := by omega
  -- From here on, force `A = C = E = 0`, `B = C(n,2)`, `D = C(n+1,3)`.
  have hmain : (A : ℚ) = 0 ∧ (B : ℚ) = (n.choose 2 : ℚ) ∧
      (C : ℚ) = 0 ∧ (D : ℚ) = ((n + 1).choose 3 : ℚ) ∧ (E : ℚ) = 0 := by
    by_cases h6 : 6 ≤ n
    · -- Large `n` case from `large_certificate`.
      have hlarge := Depth5Phi.large_certificate (n : ℚ) (A : ℚ) (B : ℚ)
        (C : ℚ) (D : ℚ) (E : ℚ)
      have hD9 : 0 ≤ ((n : ℚ) + 30) / 4 - 9 := by linarith [show (6 : ℚ) ≤ n by exact_mod_cast h6]
      have hD5 : 0 ≤ ((n : ℚ) + 30) / 4 - 5 := by linarith [show (6 : ℚ) ≤ n by exact_mod_cast h6]
      have hD3 : 0 ≤ (((n : ℚ) + 30) / 4) / 3 := by positivity
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
      have hmu : 0 ≤ -(2 * (n : ℚ) - 5 -
          ((n : ℚ) + 30) / 4 * ((n : ℚ) + 1) / 3) := by
        have hn6q : (6 : ℚ) ≤ n := by exact_mod_cast h6
        nlinarith [sq_nonneg ((n : ℚ) - 6)]
      have hT2n : 0 ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 - (A : ℚ) - (B : ℚ) := by linarith
      have hT33n : 0 ≤ ((n : ℚ) + 1) * ((A : ℚ) + (B : ℚ)) -
          3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) := by linarith
      let t1 : ℚ := (((n : ℚ) + 30) / 4 - 9) * (C : ℚ)
      let t2 : ℚ := (((n : ℚ) + 30) / 4 - 5) * (E : ℚ)
      let t3 : ℚ := (((n : ℚ) + 30) / 4) / 3 *
        (((n : ℚ) + 1) * ((A : ℚ) + (B : ℚ)) -
          3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)))
      let t4 : ℚ := (-(2 * (n : ℚ) - 5 -
          ((n : ℚ) + 30) / 4 * ((n : ℚ) + 1) / 3)) *
        ((n : ℚ) * ((n : ℚ) - 1) / 2 - (A : ℚ) - (B : ℚ))
      let t5 : ℚ := (n : ℚ) * (A : ℚ)
      have ht1 : 0 ≤ t1 := mul_nonneg hD9 hCn
      have ht2 : 0 ≤ t2 := mul_nonneg hD5 hEn
      have ht3 : 0 ≤ t3 := mul_nonneg hD3 hT33n
      have ht4 : 0 ≤ t4 := mul_nonneg hmu hT2n
      have ht5 : 0 ≤ t5 := mul_nonneg hn0 hAn
      have hsumlarge : t1 + t2 + t3 + t4 + t5 = 0 := by
        dsimp only [t1, t2, t3, t4, t5]
        rw [← hlarge]
        exact hQK0
      have ht1z : t1 = 0 := by linarith
      have ht2z : t2 = 0 := by linarith
      have ht3z : t3 = 0 := by linarith
      have ht4z : t4 = 0 := by linarith
      have ht5z : t5 = 0 := by linarith
      have hnpos : (0 : ℚ) < n := by
        have : (0 : ℚ) < 6 := by norm_num
        linarith [show (6 : ℚ) ≤ n by exact_mod_cast h6]
      have hA0q : (A : ℚ) = 0 := by
        have hmul : (n : ℚ) * (A : ℚ) = 0 := by simpa [t5] using ht5z
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hnpos)
      have hE0q : (E : ℚ) = 0 := by
        have hcoef : ((n : ℚ) + 30) / 4 - 5 ≠ 0 := by
          linarith [show (6 : ℚ) ≤ n by exact_mod_cast h6]
        have hmul : (((n : ℚ) + 30) / 4 - 5) * (E : ℚ) = 0 := by
          simpa [t2] using ht2z
        exact (mul_eq_zero.mp hmul).resolve_left hcoef
      have hT2zero : (n : ℚ) * ((n : ℚ) - 1) / 2 - (A : ℚ) - (B : ℚ) = 0 := by
        have hcoef : -(2 * (n : ℚ) - 5 -
            ((n : ℚ) + 30) / 4 * ((n : ℚ) + 1) / 3) ≠ 0 := by
          have hn6q : (6 : ℚ) ≤ n := by exact_mod_cast h6
          have hpos : 0 < -(2 * (n : ℚ) - 5 -
              ((n : ℚ) + 30) / 4 * ((n : ℚ) + 1) / 3) := by
            nlinarith [sq_nonneg ((n : ℚ) - 6)]
          exact ne_of_gt hpos
        have hmul : (-(2 * (n : ℚ) - 5 -
            ((n : ℚ) + 30) / 4 * ((n : ℚ) + 1) / 3)) *
            ((n : ℚ) * ((n : ℚ) - 1) / 2 - (A : ℚ) - (B : ℚ)) = 0 := by
          simpa only [t4] using ht4z
        exact (mul_eq_zero.mp hmul).resolve_left hcoef
      have hT33zero : ((n : ℚ) + 1) * ((A : ℚ) + (B : ℚ)) -
          3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) = 0 := by
        have hcoef : (((n : ℚ) + 30) / 4) / 3 ≠ 0 := by positivity
        have hmul : ((((n : ℚ) + 30) / 4) / 3) *
            (((n : ℚ) + 1) * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) = 0 := by
          simpa [t3] using ht3z
        exact (mul_eq_zero.mp hmul).resolve_left hcoef
      have hC0q : (C : ℚ) = 0 := by
        have h := h13q
        rw [hA0q] at h
        -- 3*C ≤ 0 and C ≥ 0
        linarith
      have hB0q : (B : ℚ) = (n.choose 2 : ℚ) := by
        have hcast : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
          rw [Nat.cast_choose_two]
        linarith
      have hD0q : (D : ℚ) = ((n + 1).choose 3 : ℚ) := by
        have hb : (B : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
          rw [hB0q, Nat.cast_choose_two]
        have h3d : 3 * (D : ℚ) = ((n : ℚ) + 1) * (B : ℚ) := by
          linarith
        rw [hb] at h3d
        have htarget := Depth5Bands.cast_choose_three n hn
        linarith
      exact ⟨hA0q, hB0q, hC0q, hD0q, hE0q⟩
    · -- Small `n` cases `2 ≤ n ≤ 5`; use the exact slack decompositions.
      have hn5 : n ≤ 5 := by omega
      have hsmall : (A : ℚ) = 0 ∧ (B : ℚ) = (n.choose 2 : ℚ) ∧
          (C : ℚ) = 0 ∧ (D : ℚ) = ((n + 1).choose 3 : ℚ) ∧ (E : ℚ) = 0 := by
        interval_cases n
        · -- n = 2
          norm_num at hcap2 hcap3 h13 h14 h15 h24 h33
          have hc2 : (A : ℚ) + (B : ℚ) ≤ 1 := by exact_mod_cast hcap2
          have hc3 : (C : ℚ) + (D : ℚ) + (E : ℚ) ≤ 1 := by exact_mod_cast hcap3
          have hc13 : (C : ℚ) ≤ (A : ℚ) := by exact_mod_cast h13
          have hdecomp : Depth5Phi.Qform 2 (A : ℚ) (B : ℚ) (C : ℚ)
              (D : ℚ) (E : ℚ) + Depth5Phi.K 2 =
              (1 - (A : ℚ) - (B : ℚ)) + 8 * (1 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (2 / 3 : ℚ) * (3 * (A : ℚ) - 3 * (C : ℚ)) +
                (C : ℚ) + 3 * (E : ℚ) := by
            norm_num [Depth5Phi.Qform, Depth5Phi.K]; ring
          have hsum : (1 - (A : ℚ) - (B : ℚ)) +
              8 * (1 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
              (2 / 3 : ℚ) * (3 * (A : ℚ) - 3 * (C : ℚ)) +
              (C : ℚ) + 3 * (E : ℚ) = 0 := by
            rw [← hdecomp]; exact hQK0
          have hp1 : 0 ≤ 1 - (A : ℚ) - (B : ℚ) := by linarith
          have hp2 : 0 ≤ 1 - (C : ℚ) - (D : ℚ) - (E : ℚ) := by linarith
          have hp3 : 0 ≤ (2 / 3 : ℚ) * (3 * (A : ℚ) - 3 * (C : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp4 : 0 ≤ (C : ℚ) := hCn
          have hp5 : 0 ≤ 3 * (E : ℚ) := by positivity
          have hCz : (C : ℚ) = 0 := by linarith
          have hAz : (A : ℚ) = 0 := by linarith
          have hEz : (E : ℚ) = 0 := by linarith
          have hBz : (B : ℚ) = 1 := by linarith
          have hDz : (D : ℚ) = 1 := by linarith
          refine ⟨hAz, ?_, hCz, ?_, hEz⟩ <;> norm_num [Nat.choose, hBz, hDz]
        · -- n = 3
          norm_num at hcap2 hcap3 h13 h14 h15 h24 h33
          have hc3 : (C : ℚ) + (D : ℚ) + (E : ℚ) ≤ 4 := by exact_mod_cast hcap3
          have hc13 : 3 * (C : ℚ) ≤ 4 * (A : ℚ) := by exact_mod_cast h13
          have hc33 : 3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) ≤
              4 * ((A : ℚ) + (B : ℚ)) := by exact_mod_cast h33
          have hdecomp : Depth5Phi.Qform 3 (A : ℚ) (B : ℚ) (C : ℚ)
              (D : ℚ) (E : ℚ) + Depth5Phi.K 3 =
              (15 / 2 : ℚ) * (4 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (3 / 4 : ℚ) * (4 * (A : ℚ) - 3 * (C : ℚ)) +
                (1 / 4 : ℚ) * (4 * ((A : ℚ) + (B : ℚ)) -
                  3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) +
                (3 / 2 : ℚ) * (C : ℚ) + (13 / 4 : ℚ) * (E : ℚ) := by
            norm_num [Depth5Phi.Qform, Depth5Phi.K]; ring
          have hsum : (15 / 2 : ℚ) * (4 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (3 / 4 : ℚ) * (4 * (A : ℚ) - 3 * (C : ℚ)) +
                (1 / 4 : ℚ) * (4 * ((A : ℚ) + (B : ℚ)) -
                  3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) +
                (3 / 2 : ℚ) * (C : ℚ) + (13 / 4 : ℚ) * (E : ℚ) = 0 := by
            rw [← hdecomp]; exact hQK0
          have hp1 : 0 ≤ (15 / 2 : ℚ) *
              (4 - (C : ℚ) - (D : ℚ) - (E : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp2 : 0 ≤ (3 / 4 : ℚ) * (4 * (A : ℚ) - 3 * (C : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp3 : 0 ≤ (1 / 4 : ℚ) * (4 * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) := by
            apply mul_nonneg (by norm_num); linarith
          have hp4 : 0 ≤ (3 / 2 : ℚ) * (C : ℚ) := by positivity
          have hp5 : 0 ≤ (13 / 4 : ℚ) * (E : ℚ) := by positivity
          have hterm1 : 4 - (C : ℚ) - (D : ℚ) - (E : ℚ) = 0 := by linarith
          have hterm2 : 4 * (A : ℚ) - 3 * (C : ℚ) = 0 := by linarith
          have hterm3 : 4 * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) = 0 := by linarith
          have hCz : (C : ℚ) = 0 := by linarith
          have hEz : (E : ℚ) = 0 := by linarith
          have hAz : (A : ℚ) = 0 := by linarith
          have hDz : (D : ℚ) = 4 := by linarith
          have hBz : (B : ℚ) = 3 := by linarith
          refine ⟨hAz, ?_, hCz, ?_, hEz⟩ <;> norm_num [Nat.choose, hBz, hDz]
        · -- n = 4
          norm_num at hcap2 hcap3 h13 h14 h15 h24 h33
          have hc3 : (C : ℚ) + (D : ℚ) + (E : ℚ) ≤ 10 := by exact_mod_cast hcap3
          have hc13 : 3 * (C : ℚ) ≤ 5 * (A : ℚ) := by exact_mod_cast h13
          have hc33 : 3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) ≤
              5 * ((A : ℚ) + (B : ℚ)) := by exact_mod_cast h33
          have hdecomp : Depth5Phi.Qform 4 (A : ℚ) (B : ℚ) (C : ℚ)
              (D : ℚ) (E : ℚ) + Depth5Phi.K 4 =
              (67 / 10 : ℚ) * (10 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (4 / 5 : ℚ) * (5 * (A : ℚ) - 3 * (C : ℚ)) +
                (3 / 5 : ℚ) * (5 * ((A : ℚ) + (B : ℚ)) -
                  3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) +
                (19 / 10 : ℚ) * (C : ℚ) + (7 / 2 : ℚ) * (E : ℚ) := by
            norm_num [Depth5Phi.Qform, Depth5Phi.K]; ring
          have hsum : (67 / 10 : ℚ) * (10 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (4 / 5 : ℚ) * (5 * (A : ℚ) - 3 * (C : ℚ)) +
                (3 / 5 : ℚ) * (5 * ((A : ℚ) + (B : ℚ)) -
                  3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) +
                (19 / 10 : ℚ) * (C : ℚ) + (7 / 2 : ℚ) * (E : ℚ) = 0 := by
            rw [← hdecomp]; exact hQK0
          have hp1 : 0 ≤ (67 / 10 : ℚ) *
              (10 - (C : ℚ) - (D : ℚ) - (E : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp2 : 0 ≤ (4 / 5 : ℚ) * (5 * (A : ℚ) - 3 * (C : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp3 : 0 ≤ (3 / 5 : ℚ) * (5 * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) := by
            apply mul_nonneg (by norm_num); linarith
          have hp4 : 0 ≤ (19 / 10 : ℚ) * (C : ℚ) := by positivity
          have hp5 : 0 ≤ (7 / 2 : ℚ) * (E : ℚ) := by positivity
          have hterm1 : 10 - (C : ℚ) - (D : ℚ) - (E : ℚ) = 0 := by linarith
          have hterm2 : 5 * (A : ℚ) - 3 * (C : ℚ) = 0 := by linarith
          have hterm3 : 5 * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) = 0 := by linarith
          have hCz : (C : ℚ) = 0 := by linarith
          have hEz : (E : ℚ) = 0 := by linarith
          have hAz : (A : ℚ) = 0 := by linarith
          have hDz : (D : ℚ) = 10 := by linarith
          have hBz : (B : ℚ) = 6 := by linarith
          refine ⟨hAz, ?_, hCz, ?_, hEz⟩ <;> norm_num [Nat.choose, hBz, hDz]
        · -- n = 5
          norm_num at hcap2 hcap3 h13 h14 h15 h24 h33
          have hc3 : (C : ℚ) + (D : ℚ) + (E : ℚ) ≤ 20 := by exact_mod_cast hcap3
          have hc13 : 3 * (C : ℚ) ≤ 6 * (A : ℚ) := by exact_mod_cast h13
          have hc33 : 3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) ≤
              6 * ((A : ℚ) + (B : ℚ)) := by exact_mod_cast h33
          have hdecomp : Depth5Phi.Qform 5 (A : ℚ) (B : ℚ) (C : ℚ)
              (D : ℚ) (E : ℚ) + Depth5Phi.K 5 =
              (25 / 4 : ℚ) * (20 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (1 / 12 : ℚ) * (6 * (A : ℚ) - 3 * (C : ℚ)) +
                (5 / 6 : ℚ) * (6 * ((A : ℚ) + (B : ℚ)) -
                  3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) +
                (9 / 2 : ℚ) * (A : ℚ) + (15 / 4 : ℚ) * (E : ℚ) := by
            norm_num [Depth5Phi.Qform, Depth5Phi.K]; ring
          have hsum : (25 / 4 : ℚ) * (20 - (C : ℚ) - (D : ℚ) - (E : ℚ)) +
                (1 / 12 : ℚ) * (6 * (A : ℚ) - 3 * (C : ℚ)) +
                (5 / 6 : ℚ) * (6 * ((A : ℚ) + (B : ℚ)) -
                  3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) +
                (9 / 2 : ℚ) * (A : ℚ) + (15 / 4 : ℚ) * (E : ℚ) = 0 := by
            rw [← hdecomp]; exact hQK0
          have hp1 : 0 ≤ (25 / 4 : ℚ) *
              (20 - (C : ℚ) - (D : ℚ) - (E : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp2 : 0 ≤ (1 / 12 : ℚ) * (6 * (A : ℚ) - 3 * (C : ℚ)) := by
            apply mul_nonneg (by norm_num); linarith
          have hp3 : 0 ≤ (5 / 6 : ℚ) * (6 * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ))) := by
            apply mul_nonneg (by norm_num); linarith
          have hp4 : 0 ≤ (9 / 2 : ℚ) * (A : ℚ) := by positivity
          have hp5 : 0 ≤ (15 / 4 : ℚ) * (E : ℚ) := by positivity
          have hterm1 : 20 - (C : ℚ) - (D : ℚ) - (E : ℚ) = 0 := by linarith
          have hterm2 : 6 * (A : ℚ) - 3 * (C : ℚ) = 0 := by linarith
          have hterm3 : 6 * ((A : ℚ) + (B : ℚ)) -
              3 * ((C : ℚ) + (D : ℚ) + (E : ℚ)) = 0 := by linarith
          have hAz : (A : ℚ) = 0 := by linarith
          have hEz : (E : ℚ) = 0 := by linarith
          have hCz : (C : ℚ) = 0 := by linarith
          have hDz : (D : ℚ) = 20 := by linarith
          have hBz : (B : ℚ) = 10 := by linarith
          refine ⟨hAz, ?_, hCz, ?_, hEz⟩ <;> norm_num [Nat.choose, hBz, hDz]
      exact hsmall
  obtain ⟨hA0q, hB0q, hC0q, hD0q, hE0q⟩ := hmain
  -- Top slacks give `F = 0`, `H = 0`, and `G = C(n+2,4)`.
  have hF0q : (F : ℚ) = 0 := by
    rw [hC0q] at hT14z
    linarith
  have hH0q : (H : ℚ) = 0 := by
    rw [hF0q] at hT15z
    linarith
  have hG0q : (G : ℚ) = ((n + 2).choose 4 : ℚ) := by
    have hGrel : 4 * (G : ℚ) = ((n : ℚ) + 2) * (D : ℚ) := by
      rw [hC0q, hF0q] at hT24z
      linarith
    rw [hD0q] at hGrel
    have hGcast : (((n + 2).choose 4 : ℕ) : ℚ) =
        ((n : ℚ) + 2) * (((n + 1).choose 3 : ℕ) : ℚ) / 4 := by
      rw [Depth5Bands.cast_choose_four (n + 2), Depth5Bands.cast_choose_three n hn]
      push_cast
      ring
    linarith
  -- Convert back to natural-number equalities.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hA0q
  · exact_mod_cast hB0q
  · exact_mod_cast hC0q
  · exact_mod_cast hD0q
  · exact_mod_cast hE0q
  · exact_mod_cast hF0q
  · exact_mod_cast hG0q
  · exact_mod_cast hH0q

end Depth5Equality
end NumericalSemigroup

open scoped BigOperators

namespace NumericalSemigroup
namespace Depth5Formal

open Section5 Depth5Bands

/-- For an Apéry element, a representation by at most `k` elements of
`firstLevelPrims S = {m} ∪ X₁` can be replaced by one using only `X₁`. -/
lemma sumLe_firstLevelPrims_apery_iff {S : NS} {k x : ℕ}
    (hxap : x ∈ S.apery) (hxcase : x = 0 ∨ S.mult ≤ x) :
    x ∈ sumLe (firstLevelPrims S) k ↔ x ∈ sumLe (S.Xlevel 1) k := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · subst hx0
      exact mem_sumLe.mpr ⟨0, Nat.zero_le k, mem_sumExact_zero.mpr rfl⟩
    · rw [mem_sumLe] at hx
      rcases hx with ⟨r, hrk, hxr⟩
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, mem_sumExact_zero] at hxr
        exact hx0 hxr
      have hxge : S.mult ≤ x := by
        have h := sumExact_ge (firstLevelPrims_ge_mult S) hxr
        calc S.mult = 1 * S.mult := (one_mul _).symm
          _ ≤ r * S.mult := Nat.mul_le_mul_right _ hr1
          _ ≤ x := h
      have hap := (S.mem_apery).1 hxap
      have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
        intro h
        rcases hap.2 with hlt | hnot
        · omega
        · exact hnot h.2
      have hxer := sumExact_erase_mult (firstLevelPrims_subset_S S) hxr hnot
      rw [erase_mult_firstLevelPrims S] at hxer
      exact mem_sumLe.mpr ⟨r, hrk, hxer⟩
  · intro hx
    exact sumLe_mono_subset (fun y hy => Finset.mem_insert_of_mem hy) hx

/-- The paper's description of the exact-length strata: elements of `X_j`
(or `X_5 \ P`) lying in `r X₁` and in no `t X₁` with `t < r`. -/
lemma stratum_mem_iff_paper {S : NS} (hq : S.q = 5) {j r x : ℕ}
    (hxap : x ∈ S.apery) :
    x ∈ stratum S j r ↔
      x ∈ aperyLevel S j ∧ x ∈ sumExact (S.Xlevel 1) r ∧
        (r = 0 ∨ x ∉ sumLe (S.Xlevel 1) (r - 1)) := by
  rw [mem_stratum]
  constructor
  · rintro ⟨ha, hex, h0 | hnot⟩
    · exact ⟨ha, hex, Or.inl h0⟩
    · refine ⟨ha, hex, Or.inr ?_⟩
      intro hle
      exact hnot (sumLe_mono_subset (fun y hy => Finset.mem_insert_of_mem hy) hle)
  · rintro ⟨ha, hex, h0 | hnot⟩
    · exact ⟨ha, hex, Or.inl h0⟩
    · refine ⟨ha, hex, Or.inr ?_⟩
      intro hle
      have hxX := aperyLevel_subset_Xlevel S j ha
      have hxS : x ∈ S := Xlevel_mem_S hxX
      have hxcase : x = 0 ∨ S.mult ≤ x := by
        by_cases hzero : x = 0
        · exact Or.inl hzero
        · exact Or.inr (S.mult_le hxS (Nat.pos_of_ne_zero hzero))
      exact hnot ((sumLe_firstLevelPrims_apery_iff hxap hxcase).mp hle)

/-- The equality condition of Theorem `thm:depth5equality`. -/
def EqCond (S : NS) : Prop :=
  let X1 := S.Xlevel 1
  let n := S.Pleft.card
  (∀ x ∈ sumExact X1 2, x ∈ S.Xlevel 3 ∧ x ∉ sumLe X1 1) ∧
  (∀ x ∈ sumExact X1 3, x ∈ S.Xlevel 4 ∧ x ∉ sumLe X1 2) ∧
  (∀ x ∈ sumExact X1 4, x ∈ S.XqMinusP ∧ x ∉ sumLe X1 3) ∧
  (sumExact X1 2).card = n.choose 2 ∧
  (sumExact X1 3).card = (n + 1).choose 3 ∧
  (sumExact X1 4).card = (n + 2).choose 4

/-- `X₁` has `n - 1` elements for a concentrated depth-five semigroup. -/
lemma X1_card_eq {S : NS} (hconc : S.Pleft = firstLevelPrims S) :
    (S.Xlevel 1).card = S.Pleft.card - 1 := by
  have h := Pleft_card_eq hconc
  have hpos : 1 ≤ S.Pleft.card := by
    have : (S.Xlevel 1).card = (S.Xlevel 1).card := rfl
    omega
  omega

/-- Exact `W₀ - ρ` formula in terms of the eight depth-five strata. -/
lemma concentrated_Fform_eq {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    (S.W0 : ℚ) - (S.rho : ℚ) =
      Depth5Phi.Fform (S.Pleft.card : ℚ)
        (a S : ℚ) (b S : ℚ) (c S : ℚ) (d S : ℚ)
        (e S : ℚ) (f S : ℚ) (g S : ℚ) (h S : ℚ) := by
  have hW := Depth5Gen.q5_W0_sub_rho (S := S) hq
  obtain ⟨hα2, hα3, hα4, hα5⟩ :=
    Depth5Bands.alpha_beta_identities (S := S) hq hconc
  have hα1 : S.alpha 1 = S.Pleft.card - 1 :=
    N2Assembly.alpha_one_eq S hconc (by omega)
  have hn1 : 1 ≤ S.Pleft.card := by
    have h := Depth5Bands.Pleft_card_eq hconc
    omega
  have hα1Q : (S.alpha 1 : ℚ) = (S.Pleft.card : ℚ) - 1 := by
    rw [hα1, Nat.cast_sub hn1, Nat.cast_one]
  have hWQ := congrArg (fun z : ℤ => (z : ℚ)) hW
  push_cast at hWQ
  rw [hα1Q] at hWQ
  have hα2Q : (S.alpha 2 : ℚ) = (a S : ℚ) := by rw [hα2]
  have hα3Q : (S.alpha 3 : ℚ) = ((b S : ℚ) + (c S : ℚ)) := by
    rw [hα3]; push_cast; ring
  have hα4Q : (S.alpha 4 : ℚ) = ((d S : ℚ) + (f S : ℚ)) := by
    rw [hα4]; push_cast; ring
  have hα5Q : (S.alpha 5 : ℚ) = ((e S : ℚ) + (g S : ℚ) + (h S : ℚ)) := by
    rw [hα5]; push_cast; ring
  rw [hα2Q, hα3Q, hα4Q, hα5Q] at hWQ
  rw [hWQ]
  unfold Depth5Phi.Fform
  ring

/-- The paper's equality condition is equivalent to the rigid vector
`(a,b,c,d,e,f,g,h) = (0,C(n,2),0,C(n+1,3),0,0,C(n+2,4),0)`. -/
lemma eqCond_iff_beta {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    EqCond S ↔
      a S = 0 ∧ b S = S.Pleft.card.choose 2 ∧ c S = 0 ∧
        d S = (S.Pleft.card + 1).choose 3 ∧ e S = 0 ∧ f S = 0 ∧
        g S = (S.Pleft.card + 2).choose 4 ∧ h S = 0 := by
  classical
  have hX1 : (S.Xlevel 1).card = S.Pleft.card - 1 := X1_card_eq hconc
  have hnpos : 1 ≤ S.Pleft.card := by
    have h := Depth5Bands.Pleft_card_eq hconc
    omega
  have hcard_le2 : (sumExact (S.Xlevel 1) 2).card ≤ S.Pleft.card.choose 2 := by
    calc (sumExact (S.Xlevel 1) 2).card
        ≤ ((S.Xlevel 1).card + 2 - 1).choose 2 :=
          Depth5Bands.card_sumExact_le (S.Xlevel 1) 2
      _ = S.Pleft.card.choose 2 := by
          rw [hX1]
          congr 1
          omega
  have hcard_le3 : (sumExact (S.Xlevel 1) 3).card ≤ (S.Pleft.card + 1).choose 3 := by
    calc (sumExact (S.Xlevel 1) 3).card
        ≤ ((S.Xlevel 1).card + 3 - 1).choose 3 :=
          Depth5Bands.card_sumExact_le (S.Xlevel 1) 3
      _ = (S.Pleft.card + 1).choose 3 := by
          rw [hX1]
          congr 1
          omega
  have hcard_le4 : (sumExact (S.Xlevel 1) 4).card ≤ (S.Pleft.card + 2).choose 4 := by
    calc (sumExact (S.Xlevel 1) 4).card
        ≤ ((S.Xlevel 1).card + 4 - 1).choose 4 :=
          Depth5Bands.card_sumExact_le (S.Xlevel 1) 4
      _ = (S.Pleft.card + 2).choose 4 := by
          rw [hX1]
          congr 1
          omega
  constructor
  · intro hEq
    obtain ⟨h2, h3, h4, hc2, hc3, hc4⟩ := hEq
    have hstr2 : stratum S 3 2 = sumExact (S.Xlevel 1) 2 := by
      ext x
      constructor
      · intro hx
        exact (mem_stratum.mp hx).2.1
      · intro hx
        have hX := (h2 x hx).1
        have hnot := (h2 x hx).2
        have hxa : x ∈ aperyLevel S 3 :=
          (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 3) (x := x) (by omega)).2 hX
        have hxap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hX)
        refine (stratum_mem_iff_paper hq (j := 3) (r := 2) hxap).2 ⟨hxa, hx, Or.inr ?_⟩
        simpa using hnot
    have ha0 : a S = 0 := by
      unfold Depth5Bands.a Depth5Bands.beta
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_stratum.mp hx with ⟨hxa, hx2, -⟩
      have hX2 : x ∈ S.Xlevel 2 :=
        (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 2) (x := x) (by omega)).1 hxa
      have hX3 : x ∈ S.Xlevel 3 := (h2 x hx2).1
      exact absurd (inLevel_unique ((S.mem_Xlevel).1 hX2).2
        ((S.mem_Xlevel).1 hX3).2) (by norm_num)
    have hb : b S = S.Pleft.card.choose 2 := by
      unfold Depth5Bands.b Depth5Bands.beta
      rw [hstr2, hc2]
    have hc0 : c S = 0 := by
      unfold Depth5Bands.c Depth5Bands.beta
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_stratum.mp hx with ⟨hxa, hx3, -⟩
      have hX3 : x ∈ S.Xlevel 3 :=
        (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 3) (x := x) (by omega)).1 hxa
      have hX4 : x ∈ S.Xlevel 4 := (h3 x hx3).1
      exact absurd (inLevel_unique ((S.mem_Xlevel).1 hX3).2
        ((S.mem_Xlevel).1 hX4).2) (by norm_num)
    have hstr3 : stratum S 4 3 = sumExact (S.Xlevel 1) 3 := by
      ext x
      constructor
      · intro hx
        exact (mem_stratum.mp hx).2.1
      · intro hx
        have hX := (h3 x hx).1
        have hnot := (h3 x hx).2
        have hxa : x ∈ aperyLevel S 4 :=
          (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 4) (x := x) (by omega)).2 hX
        have hxap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hX)
        refine (stratum_mem_iff_paper hq (j := 4) (r := 3) hxap).2 ⟨hxa, hx, Or.inr ?_⟩
        simpa using hnot
    have hd : d S = (S.Pleft.card + 1).choose 3 := by
      unfold Depth5Bands.d Depth5Bands.beta
      rw [hstr3, hc3]
    have he0 : e S = 0 := by
      unfold Depth5Bands.e Depth5Bands.beta
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_stratum.mp hx with ⟨hxa, hx3, -⟩
      have hX5 : x ∈ S.Xlevel 5 := aperyLevel_subset_Xlevel S 5 hxa
      have hX4 : x ∈ S.Xlevel 4 := (h3 x hx3).1
      exact absurd (inLevel_unique ((S.mem_Xlevel).1 hX5).2
        ((S.mem_Xlevel).1 hX4).2) (by norm_num)
    have hf0 : f S = 0 := by
      unfold Depth5Bands.f Depth5Bands.beta
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_stratum.mp hx with ⟨hxa, hx4, -⟩
      have hX4 : x ∈ S.Xlevel 4 :=
        (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 4) (x := x) (by omega)).1 hxa
      have hxq : x ∈ S.XqMinusP := (h4 x hx4).1
      have hXq : x ∈ S.Xlevel S.q := (Finset.mem_filter.mp hxq).1
      have hX5 : x ∈ S.Xlevel 5 := by simpa [hq] using hXq
      exact absurd (inLevel_unique ((S.mem_Xlevel).1 hX4).2
        ((S.mem_Xlevel).1 hX5).2) (by norm_num)
    have hstr4 : stratum S 5 4 = sumExact (S.Xlevel 1) 4 := by
      ext x
      constructor
      · intro hx
        exact (mem_stratum.mp hx).2.1
      · intro hx
        have hxq := (h4 x hx).1
        have hnot := (h4 x hx).2
        have hxa : x ∈ aperyLevel S 5 := by
          have hq5 : (5 : ℕ) = S.q := hq.symm
          rw [hq5]
          exact Depth5Bands.mem_aperyLevel_q.mpr hxq
        have hX5 : x ∈ S.Xlevel 5 := aperyLevel_subset_Xlevel S 5 hxa
        have hxap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hX5)
        refine (stratum_mem_iff_paper hq (j := 5) (r := 4) hxap).2 ⟨hxa, hx, Or.inr ?_⟩
        simpa using hnot
    have hg : g S = (S.Pleft.card + 2).choose 4 := by
      unfold Depth5Bands.g Depth5Bands.beta
      rw [hstr4, hc4]
    have hh0 : h S = 0 := by
      unfold Depth5Bands.h Depth5Bands.beta
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_stratum.mp hx with ⟨hxa, hx5, -⟩
      have hX5 : x ∈ S.Xlevel 5 := aperyLevel_subset_Xlevel S 5 hxa
      have hup := ((S.mem_Xlevel).1 hX5).2.2
      rw [show (5 : ℕ) = 4 + 1 by norm_num, mem_sumExact_succ] at hx5
      rcases hx5 with ⟨y, hy4, z, hzX1, rfl⟩
      have hyq : y ∈ S.XqMinusP := (h4 y hy4).1
      have hya : y ∈ aperyLevel S 5 := by
        have hq5 : (5 : ℕ) = S.q := hq.symm
        rw [hq5]
        exact Depth5Bands.mem_aperyLevel_q.mpr hyq
      have hylev : S.inLevel 5 y :=
        ((S.mem_Xlevel).1 (aperyLevel_subset_Xlevel S 5 hya)).2
      have hyc : S.conductor ≤ y := by
        have hlow := hylev.1
        rw [S.conductor_eq_q_mul_sub_rho, hq]
        exact hlow
      have hzge : S.mult ≤ z := Xlevel_ge_mult (by norm_num) hzX1
      have hcadd : S.conductor + S.mult = (5 + 1) * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
        have := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      have hge : S.conductor + S.mult ≤ y + z := Nat.add_le_add hyc hzge
      rw [← hcadd] at hup
      omega
    exact ⟨ha0, hb, hc0, hd, he0, hf0, hg, hh0⟩
  · intro hvec
    obtain ⟨ha0, hb, hc0, hd, he0, hf0, hg, hh0⟩ := hvec
    have hstr2 : stratum S 3 2 = sumExact (S.Xlevel 1) 2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact (mem_stratum.mp hx).2.1
      · have hcs : (stratum S 3 2).card = S.Pleft.card.choose 2 := hb
        rw [hcs]
        exact hcard_le2
    have hstr3 : stratum S 4 3 = sumExact (S.Xlevel 1) 3 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact (mem_stratum.mp hx).2.1
      · have hcs : (stratum S 4 3).card = (S.Pleft.card + 1).choose 3 := hd
        rw [hcs]
        exact hcard_le3
    have hstr4 : stratum S 5 4 = sumExact (S.Xlevel 1) 4 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact (mem_stratum.mp hx).2.1
      · have hcs : (stratum S 5 4).card = (S.Pleft.card + 2).choose 4 := hg
        rw [hcs]
        exact hcard_le4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hxs : x ∈ stratum S 3 2 := by rw [hstr2]; exact hx
      have hX3 : x ∈ S.Xlevel 3 :=
        (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 3) (x := x) (by omega)).1
          (mem_stratum.mp hxs).1
      have hxap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hX3)
      have hnot := ((stratum_mem_iff_paper hq (j := 3) (r := 2) hxap).mp hxs).2.2
      have hnot1 : x ∉ sumLe (S.Xlevel 1) (2 - 1) := hnot.resolve_left (by norm_num)
      exact ⟨hX3, by simpa using hnot1⟩
    · intro x hx
      have hxs : x ∈ stratum S 4 3 := by rw [hstr3]; exact hx
      have hX4 : x ∈ S.Xlevel 4 :=
        (Depth5Bands.mem_aperyLevel_of_lt (S := S) (j := 4) (x := x) (by omega)).1
          (mem_stratum.mp hxs).1
      have hxap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hX4)
      have hnot := ((stratum_mem_iff_paper hq (j := 4) (r := 3) hxap).mp hxs).2.2
      have hnot2 : x ∉ sumLe (S.Xlevel 1) (3 - 1) := hnot.resolve_left (by norm_num)
      exact ⟨hX4, by simpa using hnot2⟩
    · intro x hx
      have hxs : x ∈ stratum S 5 4 := by rw [hstr4]; exact hx
      have hxa := (mem_stratum.mp hxs).1
      have hxq : x ∈ S.XqMinusP := by
        have hq5 : (5 : ℕ) = S.q := hq.symm
        rw [hq5] at hxa
        exact Depth5Bands.mem_aperyLevel_q.mp hxa
      have hX5 : x ∈ S.Xlevel 5 := aperyLevel_subset_Xlevel S 5 hxa
      have hxap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hX5)
      have hnot := ((stratum_mem_iff_paper hq (j := 5) (r := 4) hxap).mp hxs).2.2
      have hnot3 : x ∉ sumLe (S.Xlevel 1) (4 - 1) := hnot.resolve_left (by norm_num)
      exact ⟨hxq, by simpa using hnot3⟩
    · have hcs : (stratum S 3 2).card = S.Pleft.card.choose 2 := hb
      rw [← hstr2]
      exact hcs
    · have hcs : (stratum S 4 3).card = (S.Pleft.card + 1).choose 3 := hd
      rw [← hstr3]
      exact hcs
    · have hcs : (stratum S 5 4).card = (S.Pleft.card + 2).choose 4 := hg
      rw [← hstr4]
      exact hcs

/-- **Theorem `thm:depth5equality`** (equivalent `EqCond` form): equality
`W₀ - ρ = Φ₅(n)` is equivalent to the paper's sumset condition. -/
theorem depth5_equality (S : NS) (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    (S.W0 : ℚ) - (S.rho : ℚ) = Depth5P4.phi S.Pleft.card ↔ EqCond S := by
  classical
  have hnpos : 1 ≤ S.Pleft.card := by
    have h := Depth5Bands.Pleft_card_eq hconc
    omega
  have hM : Depth5Bands.BandMacaulayFor S := Q5Bands.bandMacaulayFor_all S hq
  obtain ⟨hcap2, hcap3⟩ := Depth5Bands.depth5_sumset_bounds (S := S) hconc
  obtain ⟨h13, h14, h15, h24, h33⟩ :=
    Depth5Bands.depth5_macaulay_inequalities (S := S) hq hconc hM
  have hphi_eq : Depth5P4.phi S.Pleft.card = Depth5Phi.Phi (S.Pleft.card : ℚ) :=
    Depth5Bands.phi_eq_Phi S.Pleft.card
  constructor
  · intro heq
    have hF : Depth5Phi.Fform (S.Pleft.card : ℚ) (a S : ℚ) (b S : ℚ)
        (c S : ℚ) (d S : ℚ) (e S : ℚ) (f S : ℚ) (g S : ℚ) (h S : ℚ) =
        Depth5Phi.Phi (S.Pleft.card : ℚ) := by
      rw [← hphi_eq, ← concentrated_Fform_eq hq hconc]
      exact heq
    have hvec := Depth5Equality.eq_vector_of_Fform_eq_Phi
      S.Pleft.card (a S) (b S) (c S) (d S) (e S) (f S) (g S) (h S)
      hnpos hcap2 hcap3 h13 h14 h15 h24 h33 hF
    rw [eqCond_iff_beta hq hconc]
    exact hvec
  · intro hEq
    have hvec := (eqCond_iff_beta hq hconc).mp hEq
    obtain ⟨ha0, hb, hc0, hd, he0, hf0, hg, hh0⟩ := hvec
    have hF : Depth5Phi.Fform (S.Pleft.card : ℚ) (a S : ℚ) (b S : ℚ)
        (c S : ℚ) (d S : ℚ) (e S : ℚ) (f S : ℚ) (g S : ℚ) (h S : ℚ) =
        Depth5Phi.Phi (S.Pleft.card : ℚ) := by
      rw [ha0, hb, hc0, hd, he0, hf0, hg, hh0]
      have := Depth5Equality.Fform_vector_eq_Phi S.Pleft.card hnpos
      simpa using this
    rw [concentrated_Fform_eq hq hconc, hF, hphi_eq]

end Depth5Formal
end NumericalSemigroup

/-!
# Equality case of the concentrated depth-five bound

This file formalizes `thm:depth5equality` of `papers/wilf-depth5.tex` on the
project `NS` definitions.  The rational arithmetic forcing the stratum vector
is isolated in `EqualityArithmetic`; here we connect the stratum vector to the
set-theoretic statement about the sumsets `r X₁`.
-/

open scoped BigOperators
set_option maxHeartbeats 1200000

namespace NumericalSemigroup
namespace Depth5Equality

open Section5
open Depth5Bands

/-- The equality configuration of `thm:depth5equality`: every `r`-fold sum of
`X₁` (`r = 2,3,4`) is Apéry in level `r+1`, has shortest representation of
length `r`, and the sumsets have the full multiset cardinalities.  For
`r = 4` the values are also non-primitive (decomposable). -/
noncomputable def EqualityConfig (S : NS) : Prop :=
  (∀ x ∈ sumExact (S.Xlevel 1) 2,
      x ∈ S.Xlevel 3 ∧ x ∉ sumLe (S.Xlevel 1) 1) ∧
  (∀ x ∈ sumExact (S.Xlevel 1) 3,
      x ∈ S.Xlevel 4 ∧ x ∉ sumLe (S.Xlevel 1) 2) ∧
  (∀ x ∈ sumExact (S.Xlevel 1) 4,
      x ∈ S.Xlevel 5 ∧ x ∉ S.primitives ∧ x ∉ sumLe (S.Xlevel 1) 3) ∧
  (sumExact (S.Xlevel 1) 2).card = S.Pleft.card.choose 2 ∧
  (sumExact (S.Xlevel 1) 3).card = (S.Pleft.card + 1).choose 3 ∧
  (sumExact (S.Xlevel 1) 4).card = (S.Pleft.card + 2).choose 4

lemma sumLe_firstLevelPrims_subset_X1 {S : NS} {k x : ℕ}
    (hxAp : S.IsApery x) (hmx : S.mult ≤ x)
    (h : x ∈ sumLe (firstLevelPrims S) k) :
    x ∈ sumLe (S.Xlevel 1) k := by
  rw [mem_sumLe] at h ⊢
  rcases h with ⟨r, hr, hxr⟩
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hb
    rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot hb.2
  have h' := sumExact_erase_mult (firstLevelPrims_subset_S S) hxr hnot
  rw [erase_mult_firstLevelPrims] at h'
  exact ⟨r, hr, h'⟩

lemma not_mem_sumLe_X1_of_mem_stratum {S : NS} {j r x : ℕ} (hr : r ≠ 0)
    (hx : x ∈ stratum S j r) :
    x ∉ sumLe (S.Xlevel 1) (r - 1) := by
  rcases mem_stratum.mp hx with ⟨-, -, h0 | hshort⟩
  · exact False.elim (hr h0)
  · intro h
    exact hshort (sumLe_mono_subset (X1_subset_firstLevelPrims S) h)

/-- A stratum whose elements all lie in `sumExact X₁ r` and whose cardinality
is maximal equals the full sumset `sumExact X₁ r`. -/
lemma stratum_eq_sumExact_of_card {S : NS} {j r n : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r)
    (hsub : stratum S j r ⊆ sumExact (S.Xlevel 1) r)
    (hcardX1 : (S.Xlevel 1).card = n - 1)
    (hβ : (stratum S j r).card = (n + r - 2).choose r) :
    stratum S j r = sumExact (S.Xlevel 1) r := by
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hbound := Depth5Bands.card_sumExact_le (S.Xlevel 1) r
  rw [hcardX1] at hbound
  have heq : n - 1 + r - 1 = n + r - 2 := by omega
  rw [heq] at hbound
  rw [hβ]
  exact hbound

/-- `P ⇒` stratum vector: if `EqualityConfig S` holds, then the eight
non-zero depth-five strata reduce to `β_{3,2}=C(n,2)`,
`β_{4,3}=C(n+1,3)`, `β_{5,4}=C(n+2,4)`. -/
theorem beta_vec_of_equalityConfig {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) (hP : EqualityConfig S) :
    a S = 0 ∧ b S = S.Pleft.card.choose 2 ∧ c S = 0 ∧
      d S = (S.Pleft.card + 1).choose 3 ∧ e S = 0 ∧ f S = 0 ∧
      g S = (S.Pleft.card + 2).choose 4 ∧ h S = 0 := by
  obtain ⟨hP2, hP3, hP4, hc2, hc3, hc4⟩ := hP
  set n := S.Pleft.card
  have hcardP : S.Pleft.card = (S.Xlevel 1).card + 1 := Pleft_card_eq hconc
  -- r = 2
  have hsubP2 : sumExact (S.Xlevel 1) 2 ⊆ stratum S 3 2 := by
    intro x hx
    rcases hP2 x hx with ⟨hxX3, hxnot⟩
    have hmem3 : x ∈ aperyLevel S 3 :=
      (mem_aperyLevel_of_lt (S := S) (j := 3) (x := x) (by omega)).2 hxX3
    have hshort : x ∉ sumLe (firstLevelPrims S) 1 := by
      intro hle
      apply hxnot
      have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX3).1
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num : 1 ≤ 3) hxX3
      exact sumLe_firstLevelPrims_subset_X1 hxAp hxge hle
    exact mem_stratum.mpr ⟨hmem3, hx, Or.inr hshort⟩
  have hsub2 : stratum S 3 2 ⊆ sumExact (S.Xlevel 1) 2 := by
    intro x hx; exact (mem_stratum.mp hx).2.1
  have hstr2 : stratum S 3 2 = sumExact (S.Xlevel 1) 2 :=
    Finset.Subset.antisymm hsub2 hsubP2
  have hb : b S = n.choose 2 := by
    unfold b beta
    rw [hstr2, hc2]
  have ha : a S = 0 := by
    have hdisj : Disjoint (stratum S 2 2) (stratum S 3 2) :=
      stratum_disjoint_level (by norm_num : (2 : ℕ) ≠ 3)
    have hempty : stratum S 2 2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx3 : x ∈ stratum S 3 2 := by
        rw [hstr2]; exact (mem_stratum.mp hx).2.1
      exact Finset.disjoint_left.mp hdisj hx hx3
    unfold a beta
    rw [hempty]
    simp
  -- r = 3
  have hsubP3 : sumExact (S.Xlevel 1) 3 ⊆ stratum S 4 3 := by
    intro x hx
    rcases hP3 x hx with ⟨hxX4, hxnot⟩
    have hmem4 : x ∈ aperyLevel S 4 :=
      (mem_aperyLevel_of_lt (S := S) (j := 4) (x := x) (by omega)).2 hxX4
    have hshort : x ∉ sumLe (firstLevelPrims S) 2 := by
      intro hle
      apply hxnot
      have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX4).1
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num : 1 ≤ 4) hxX4
      exact sumLe_firstLevelPrims_subset_X1 hxAp hxge hle
    exact mem_stratum.mpr ⟨hmem4, hx, Or.inr hshort⟩
  have hsub3 : stratum S 4 3 ⊆ sumExact (S.Xlevel 1) 3 := by
    intro x hx; exact (mem_stratum.mp hx).2.1
  have hstr3 : stratum S 4 3 = sumExact (S.Xlevel 1) 3 :=
    Finset.Subset.antisymm hsub3 hsubP3
  have hd : d S = (n + 1).choose 3 := by
    unfold d beta
    rw [hstr3, hc3]
  have hc : c S = 0 := by
    have hdisj : Disjoint (stratum S 3 3) (stratum S 4 3) :=
      stratum_disjoint_level (by norm_num : (3 : ℕ) ≠ 4)
    have hempty : stratum S 3 3 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx4 : x ∈ stratum S 4 3 := by
        rw [hstr3]; exact (mem_stratum.mp hx).2.1
      exact Finset.disjoint_left.mp hdisj hx hx4
    unfold c beta
    rw [hempty]
    simp
  have he : e S = 0 := by
    have hdisj : Disjoint (stratum S 5 3) (stratum S 4 3) :=
      stratum_disjoint_level (by norm_num : (5 : ℕ) ≠ 4)
    have hempty : stratum S 5 3 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx4 : x ∈ stratum S 4 3 := by
        rw [hstr3]; exact (mem_stratum.mp hx).2.1
      exact Finset.disjoint_left.mp hdisj hx hx4
    unfold e beta
    rw [hempty]
    simp
  -- r = 4
  have hsubP4 : sumExact (S.Xlevel 1) 4 ⊆ stratum S 5 4 := by
    intro x hx
    rcases hP4 x hx with ⟨hxX5, hxnp, hxnot⟩
    have hxXq : x ∈ S.XqMinusP := by
      unfold NS.XqMinusP
      rw [show S.q = 5 from hq]
      exact Finset.mem_filter.mpr ⟨hxX5, hxnp⟩
    have hmem5 : x ∈ aperyLevel S 5 := by
      rw [show (5 : ℕ) = S.q by omega]
      exact mem_aperyLevel_q.mpr hxXq
    have hshort : x ∉ sumLe (firstLevelPrims S) 3 := by
      intro hle
      apply hxnot
      have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX5).1
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num : 1 ≤ 5) hxX5
      exact sumLe_firstLevelPrims_subset_X1 hxAp hxge hle
    exact mem_stratum.mpr ⟨hmem5, hx, Or.inr hshort⟩
  have hsub4 : stratum S 5 4 ⊆ sumExact (S.Xlevel 1) 4 := by
    intro x hx; exact (mem_stratum.mp hx).2.1
  have hstr4 : stratum S 5 4 = sumExact (S.Xlevel 1) 4 :=
    Finset.Subset.antisymm hsub4 hsubP4
  have hg : g S = (n + 2).choose 4 := by
    unfold g beta
    rw [hstr4, hc4]
  have hf : f S = 0 := by
    have hdisj : Disjoint (stratum S 4 4) (stratum S 5 4) :=
      stratum_disjoint_level (by norm_num : (4 : ℕ) ≠ 5)
    have hempty : stratum S 4 4 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx5 : x ∈ stratum S 5 4 := by
        rw [hstr4]; exact (mem_stratum.mp hx).2.1
      exact Finset.disjoint_left.mp hdisj hx hx5
    unfold f beta
    rw [hempty]
    simp
  have hh : h S = 0 := by
    have hempty : stratum S 5 5 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases mem_stratum.mp hx with ⟨hxa5, hx5, -⟩
      have hxX5 : x ∈ S.Xlevel 5 :=
        Depth5Bands.aperyLevel_subset_Xlevel S 5 hxa5
      have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX5).1
      have hxlt : x < S.conductor + S.mult :=
        S.apery_lt_conductor_add_mult hxAp
      rw [show (5 : ℕ) = 4 + 1 by norm_num, mem_sumExact_succ] at hx5
      rcases hx5 with ⟨y, hy, a, ha, hxa⟩
      have hy_str : y ∈ stratum S 5 4 := by
        rw [hstr4]; exact hy
      have hyX5 : y ∈ S.Xlevel 5 :=
        Depth5Bands.aperyLevel_subset_Xlevel S 5 (mem_stratum.mp hy_str).1
      have hy_level : S.inLevel 5 y := ((S.mem_Xlevel).1 hyX5).2
      have hy_ge_c : S.conductor ≤ y := by
        have hqlevel : S.inLevel S.q y := by simpa [hq] using hy_level
        exact ((S.inLevel_q_iff).1 hqlevel).1
      have haX1 : a ∈ S.Xlevel 1 := ha
      have hamult : S.mult ≤ a :=
        Xlevel_ge_mult (by norm_num : 1 ≤ 1) haX1
      have hane : a ≠ S.mult := by
        intro h
        exact mult_not_mem_Xlevel_one S (h ▸ haX1)
      have hagt : S.mult < a := lt_of_le_of_ne hamult (Ne.symm hane)
      have : S.conductor + S.mult < x := by omega
      omega
    unfold h beta
    rw [hempty]
    simp
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh⟩

/-- Stratum vector `⇒ P`: the maximal stratum counts force every multiple sum
of `X₁` into the displayed level with shortest length and Apéry. -/
theorem equalityConfig_of_beta_vec {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S)
    (hvec : a S = 0 ∧ b S = S.Pleft.card.choose 2 ∧ c S = 0 ∧
      d S = (S.Pleft.card + 1).choose 3 ∧ e S = 0 ∧ f S = 0 ∧
      g S = (S.Pleft.card + 2).choose 4 ∧ h S = 0) :
    EqualityConfig S := by
  obtain ⟨_ha, hb, _hc, hd, _he, _hf, hg, _hh⟩ := hvec
  set n := S.Pleft.card
  have hcardP : S.Pleft.card = (S.Xlevel 1).card + 1 := Pleft_card_eq hconc
  have hcardX1 : (S.Xlevel 1).card = n - 1 := by omega
  have hn : 1 ≤ n := by omega
  have hb' : (stratum S 3 2).card = n.choose 2 := by
    unfold b beta at hb
    simpa using hb
  have hd' : (stratum S 4 3).card = (n + 1).choose 3 := by
    unfold d beta at hd
    simpa using hd
  have hg' : (stratum S 5 4).card = (n + 2).choose 4 := by
    unfold g beta at hg
    simpa using hg
  have hsub2 : stratum S 3 2 ⊆ sumExact (S.Xlevel 1) 2 := by
    intro x hx; exact (mem_stratum.mp hx).2.1
  have hstr2 : stratum S 3 2 = sumExact (S.Xlevel 1) 2 :=
    stratum_eq_sumExact_of_card (S := S) (j := 3) (r := 2) (n := n) hn
      (by norm_num) hsub2 hcardX1 (by simpa using hb')
  have hP2 : ∀ x ∈ sumExact (S.Xlevel 1) 2,
      x ∈ S.Xlevel 3 ∧ x ∉ sumLe (S.Xlevel 1) 1 := by
    intro x hx
    have hxstr : x ∈ stratum S 3 2 := by rw [hstr2]; exact hx
    rcases mem_stratum.mp hxstr with ⟨hxa, -, h0 | hshort⟩
    · omega
    have hxX3 : x ∈ S.Xlevel 3 :=
      Depth5Bands.aperyLevel_subset_Xlevel S 3 hxa
    have hnot : x ∉ sumLe (S.Xlevel 1) 1 := by
      intro h
      exact hshort (sumLe_mono_subset (X1_subset_firstLevelPrims S) h)
    exact ⟨hxX3, hnot⟩
  have hsub3 : stratum S 4 3 ⊆ sumExact (S.Xlevel 1) 3 := by
    intro x hx; exact (mem_stratum.mp hx).2.1
  have hstr3 : stratum S 4 3 = sumExact (S.Xlevel 1) 3 :=
    stratum_eq_sumExact_of_card (S := S) (j := 4) (r := 3) (n := n) hn
      (by norm_num) hsub3 hcardX1 (by simpa using hd')
  have hP3 : ∀ x ∈ sumExact (S.Xlevel 1) 3,
      x ∈ S.Xlevel 4 ∧ x ∉ sumLe (S.Xlevel 1) 2 := by
    intro x hx
    have hxstr : x ∈ stratum S 4 3 := by rw [hstr3]; exact hx
    rcases mem_stratum.mp hxstr with ⟨hxa, -, h0 | hshort⟩
    · omega
    have hxX4 : x ∈ S.Xlevel 4 :=
      Depth5Bands.aperyLevel_subset_Xlevel S 4 hxa
    have hnot : x ∉ sumLe (S.Xlevel 1) 2 := by
      intro h
      exact hshort (sumLe_mono_subset (X1_subset_firstLevelPrims S) h)
    exact ⟨hxX4, hnot⟩
  have hsub4 : stratum S 5 4 ⊆ sumExact (S.Xlevel 1) 4 := by
    intro x hx; exact (mem_stratum.mp hx).2.1
  have hstr4 : stratum S 5 4 = sumExact (S.Xlevel 1) 4 :=
    stratum_eq_sumExact_of_card (S := S) (j := 5) (r := 4) (n := n) hn
      (by norm_num) hsub4 hcardX1 (by simpa using hg')
  have hP4 : ∀ x ∈ sumExact (S.Xlevel 1) 4,
      x ∈ S.Xlevel 5 ∧ x ∉ S.primitives ∧ x ∉ sumLe (S.Xlevel 1) 3 := by
    intro x hx
    have hxstr : x ∈ stratum S 5 4 := by rw [hstr4]; exact hx
    rcases mem_stratum.mp hxstr with ⟨hxa, -, h0 | hshort⟩
    · omega
    have hxX5 : x ∈ S.Xlevel 5 :=
      Depth5Bands.aperyLevel_subset_Xlevel S 5 hxa
    have hxq : x ∈ S.XqMinusP := by
      have hxa' := hxa
      rw [show (5 : ℕ) = S.q by omega] at hxa'
      exact mem_aperyLevel_q.mp hxa'
    have hxnp : x ∉ S.primitives := by
      unfold NS.XqMinusP at hxq
      exact (Finset.mem_filter.mp hxq).2
    have hnot : x ∉ sumLe (S.Xlevel 1) 3 := by
      intro h
      exact hshort (sumLe_mono_subset (X1_subset_firstLevelPrims S) h)
    exact ⟨hxX5, hxnp, hnot⟩
  have hcard2 : (sumExact (S.Xlevel 1) 2).card = n.choose 2 := by
    rw [← hstr2]; exact hb'
  have hcard3 : (sumExact (S.Xlevel 1) 3).card = (n + 1).choose 3 := by
    rw [← hstr3]; exact hd'
  have hcard4 : (sumExact (S.Xlevel 1) 4).card = (n + 2).choose 4 := by
    rw [← hstr4]; exact hg'
  exact ⟨hP2, hP3, hP4, hcard2, hcard3, hcard4⟩

/-- The exact `Fform` identity on the project `NS` definitions. -/
theorem W0_sub_rho_eq_Fform {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    (S.W0 : ℚ) - (S.rho : ℚ) =
      Depth5Phi.Fform (S.Pleft.card : ℚ) (a S : ℚ) (b S : ℚ)
        (c S : ℚ) (d S : ℚ) (e S : ℚ) (f S : ℚ) (g S : ℚ) (h S : ℚ) := by
  have hW := Depth5Gen.q5_W0_sub_rho S hq
  have hWq := congrArg (fun z : ℤ => (z : ℚ)) hW
  push_cast at hWq
  have hcardP : S.Pleft.card = (S.Xlevel 1).card + 1 := Pleft_card_eq hconc
  have hn : 1 ≤ S.Pleft.card := by omega
  have hα1 : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [ite_eq_left (by omega : 1 < S.q)]
  have hα1q : (S.alpha 1 : ℚ) = (S.Pleft.card : ℚ) - 1 := by
    rw [hα1]
    have h := hcardP
    have hsub : (S.Xlevel 1).card = S.Pleft.card - 1 := by omega
    rw [hsub]
    rw [Nat.cast_sub hn]
    norm_num
  obtain ⟨hα2, hα3, hα4, hα5⟩ := Depth5Bands.alpha_beta_identities hq hconc
  rw [hα1q, hα2, hα3, hα4, hα5] at hWq
  push_cast at hWq
  unfold Depth5Phi.Fform
  linarith [hWq]

/-- **Theorem `thm:depth5equality`**: for a depth-five numerical semigroup
with concentrated profile `(n,0,0,0)`, equality in the `Φ₅` bound holds iff
`EqualityConfig S` holds. -/
theorem depth5_equality_iff {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    ((S.W0 : ℚ) - (S.rho : ℚ) = Depth5P4.phi S.Pleft.card) ↔
      EqualityConfig S := by
  have hFform := W0_sub_rho_eq_Fform hq hconc
  constructor
  · intro hEq
    have hFPhi : Depth5Phi.Fform (S.Pleft.card : ℚ) (a S : ℚ) (b S : ℚ)
        (c S : ℚ) (d S : ℚ) (e S : ℚ) (f S : ℚ) (g S : ℚ) (h S : ℚ) =
        Depth5Phi.Phi (S.Pleft.card : ℚ) := by
      rw [← hFform, hEq, Depth5Bands.phi_eq_Phi]
    have hcardP : S.Pleft.card = (S.Xlevel 1).card + 1 := Pleft_card_eq hconc
    have hn : 1 ≤ S.Pleft.card := by omega
    obtain ⟨hcap2, hcap3⟩ := Depth5Bands.depth5_sumset_bounds hconc
    have hM := Q5Bands.bandMacaulayFor_all S hq
    obtain ⟨h13, h14, h15, h24, h33⟩ :=
      Depth5Bands.depth5_macaulay_inequalities hq hconc hM
    have hvec := eq_vector_of_Fform_eq_Phi S.Pleft.card
      (a S) (b S) (c S) (d S) (e S) (f S) (g S) (h S) hn
      hcap2 hcap3 h13 h14 h15 h24 h33 hFPhi
    exact equalityConfig_of_beta_vec hq hconc hvec
  · intro hP
    have hvec := beta_vec_of_equalityConfig hq hconc hP
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := hvec
    rw [hFform, Depth5Bands.phi_eq_Phi]
    rw [ha, hb, hc, hd, he, hf, hg, hh]
    have hcardP : S.Pleft.card = (S.Xlevel 1).card + 1 := Pleft_card_eq hconc
    have hn : 1 ≤ S.Pleft.card := by omega
    exact Fform_vector_eq_Phi S.Pleft.card hn

/-- Paper-facing form of `thm:depth5equality` with `Φ₅ = Depth5Phi.Phi`. -/
theorem depth5_equality_iff_Phi {S : NS} (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    ((S.W0 : ℚ) - (S.rho : ℚ) = Depth5Phi.Phi (S.Pleft.card : ℚ)) ↔
      EqualityConfig S := by
  rw [← Depth5Bands.phi_eq_Phi]
  exact depth5_equality_iff hq hconc

end Depth5Equality
end NumericalSemigroup

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-!
# The depth-five family `S_m = <m, x, x+1> ∪ [5m-5, ∞)`

For odd `m ≥ 19`, `x = (3m-5)/2`, and
`S_m = <m, x, x+1> ∪ [5m-5, ∞)`.

This file proves Proposition `prop:depth5family` and Corollary `cor:depth5false`
of `papers/wilf-depth5.tex` (v2).
-/

namespace NumericalSemigroup
namespace Depth5Family

/-- `x = (3m-5)/2`. -/
abbrev famX (m : ℕ) : ℕ := (3 * m - 5) / 2

/-- `c = 5m-5`. -/
abbrev famC (m : ℕ) : ℕ := 5 * m - 5

lemma famX_spec {m : ℕ} (hodd : m % 2 = 1) : 2 * famX m = 3 * m - 5 := by
  unfold famX
  omega

/-- The 23 elements of `⟨m,x,x+1⟩` below `5m-5` (for `m ≥ 19`, `2x = 3m-5`). -/
def famBelow (m x n : ℕ) : Prop :=
  n = 0 ∨ n = m ∨ n = x ∨ n = x + 1 ∨
  n = 2 * m ∨ n = m + x ∨ n = m + x + 1 ∨
  n = 2 * x ∨ n = 2 * x + 1 ∨ n = 2 * x + 2 ∨
  n = 3 * m ∨ n = 2 * m + x ∨ n = 2 * m + x + 1 ∨
  n = m + 2 * x ∨ n = m + 2 * x + 1 ∨ n = m + 2 * x + 2 ∨
  n = 4 * m ∨ n = 3 * x ∨ n = 3 * x + 1 ∨ n = 3 * x + 2 ∨ n = 3 * x + 3 ∨
  n = 3 * m + x ∨ n = 3 * m + x + 1

/-- The same 23 elements as a finset. -/
def famL (m x : ℕ) : Finset ℕ :=
  {0, m, x, x + 1, 2 * m, m + x, m + x + 1, 2 * x, 2 * x + 1, 2 * x + 2,
   3 * m, 2 * m + x, 2 * m + x + 1, m + 2 * x, m + 2 * x + 1, m + 2 * x + 2,
   4 * m, 3 * x, 3 * x + 1, 3 * x + 2, 3 * x + 3, 3 * m + x, 3 * m + x + 1}

/-- Carrier of `S_m`. -/
def famCarrier (m x : ℕ) : Set ℕ :=
  {n | famBelow m x n ∨ famC m ≤ n}

/-- `n` is a nonnegative combination of `m, x, x+1`. -/
def famGen (m x n : ℕ) : Prop :=
  ∃ a b e : ℕ, n = a * m + b * x + e * (x + 1)

lemma fam_mem_famL (m x n : ℕ) : n ∈ famL m x ↔ famBelow m x n := by
  simp only [famL, famBelow, Finset.mem_insert, Finset.mem_singleton]

lemma fam_below_lt {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (h : famBelow m x n) : n < famC m := by
  unfold famC at *
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma fam_below_ge {m x n : ℕ} (hx : 2 * x = 3 * m - 5) (hm : 19 ≤ m)
    (h : famBelow m x n) : n = 0 ∨ m ≤ n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma fam_below_to_gen {m x n : ℕ} (h : famBelow m x n) : famGen m x n := by
  unfold famBelow at h
  unfold famGen
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, by ring⟩
  · exact ⟨1, 0, 0, by ring⟩
  · exact ⟨0, 1, 0, by ring⟩
  · exact ⟨0, 0, 1, by ring⟩
  · exact ⟨2, 0, 0, by ring⟩
  · exact ⟨1, 1, 0, by ring⟩
  · exact ⟨1, 0, 1, by ring⟩
  · exact ⟨0, 2, 0, by ring⟩
  · exact ⟨0, 1, 1, by ring⟩
  · exact ⟨0, 0, 2, by ring⟩
  · exact ⟨3, 0, 0, by ring⟩
  · exact ⟨2, 1, 0, by ring⟩
  · exact ⟨2, 0, 1, by ring⟩
  · exact ⟨1, 2, 0, by ring⟩
  · exact ⟨1, 1, 1, by ring⟩
  · exact ⟨1, 0, 2, by ring⟩
  · exact ⟨4, 0, 0, by ring⟩
  · exact ⟨0, 3, 0, by ring⟩
  · exact ⟨0, 2, 1, by ring⟩
  · exact ⟨0, 1, 2, by ring⟩
  · exact ⟨0, 0, 3, by ring⟩
  · exact ⟨3, 1, 0, by ring⟩
  · exact ⟨3, 0, 1, by ring⟩

lemma fam_gen_to_below {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hgen : famGen m x n) (hlt : n < famC m) : famBelow m x n := by
  rcases hgen with ⟨a, b, e, rfl⟩
  unfold famC at hlt
  have hs : a + b + e ≤ 4 := by
    by_contra hge
    have h5 : 5 ≤ a + b + e := by omega
    have hxZ : (2 : ℤ) * (x : ℤ) + 5 = 3 * (m : ℤ) := by
      have hx' : 2 * x + 5 = 3 * m := by omega
      exact_mod_cast hx'
    have hltZ : ((a * m + b * x + e * (x + 1) : ℕ) : ℤ) + 5 < 5 * (m : ℤ) := by
      have hlt' : a * m + b * x + e * (x + 1) + 5 < 5 * m := by omega
      exact_mod_cast hlt'
    have h2Z : 2 * ((a * m + b * x + e * (x + 1) : ℕ) : ℤ) =
        (2 * (a : ℤ) + 3 * (b : ℤ) + 3 * (e : ℤ)) * (m : ℤ) - 5 * (b : ℤ) - 3 * (e : ℤ) := by
      push_cast
      nlinarith [hxZ]
    have hsZ : (5 : ℤ) ≤ (a : ℤ) + (b : ℤ) + (e : ℤ) := by exact_mod_cast h5
    have hmZ : (19 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have haZ : (0 : ℤ) ≤ (a : ℤ) := by positivity
    have hbZ : (0 : ℤ) ≤ (b : ℤ) := by positivity
    have heZ : (0 : ℤ) ≤ (e : ℤ) := by positivity
    nlinarith
  have hxge : m ≤ x := by omega
  set h := x - m with hh_def
  have hx' : x = m + h := by omega
  have hh2 : 2 * h = m - 5 := by omega
  set s := a + b + e with hs_def
  set t := b + e with ht_def
  have hval : a * m + b * x + e * (x + 1) = s * m + t * h + e := by
    rw [hx']
    dsimp [s, t]
    ring
  rw [hval]
  have hs4 : s ≤ 4 := by omega
  have hts : t ≤ s := by dsimp [s, t]; omega
  have het : e ≤ t := by dsimp [t]; omega
  interval_cases s <;> interval_cases t <;> interval_cases e <;>
    (rw [hx']; simp [famBelow] <;> omega)

/-! ### The numerical semigroup `S_m` -/

lemma famGen_add {m x a b : ℕ} (ha : famGen m x a) (hb : famGen m x b) :
    famGen m x (a + b) := by
  rcases ha with ⟨a1, b1, e1, rfl⟩
  rcases hb with ⟨a2, b2, e2, rfl⟩
  exact ⟨a1 + a2, b1 + b2, e1 + e2, by ring⟩

lemma fam_not_below_cminus1 {m x : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    ¬ famBelow m x (famC m - 1) := by
  unfold famBelow famC
  omega

/-- The numerical semigroup `S_m = ⟨m, x, x+1⟩ ∪ [5m-5, ∞)`. -/
def famS (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) : NS where
  carrier := famCarrier m x
  zero_mem := by
    simp only [famCarrier, Set.mem_ofPred_eq]
    exact Or.inl (by unfold famBelow; exact Or.inl rfl)
  add_mem := by
    intro a b ha hb
    simp only [famCarrier, Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · have hgen := famGen_add (fam_below_to_gen ha) (fam_below_to_gen hb)
        by_cases hlt : a + b < famC m
        · exact Or.inl (fam_gen_to_below hm hx hgen hlt)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio (famC m))
    intro n hn
    simp only [Set.mem_ofPred_eq, famCarrier] at hn ⊢
    exact Nat.lt_of_not_ge (fun hge => hn (Or.inr hge))
  exists_gap := ⟨famC m - 1, by
    have hC : famC m = 5 * m - 5 := rfl
    simp only [Set.mem_ofPred_eq, famCarrier]
    rintro (h | h)
    · exact fam_not_below_cminus1 hm hx h
    · omega⟩

lemma fam_mem_iff (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) {n : ℕ} :
    n ∈ famS m x hm hx ↔ famBelow m x n ∨ famC m ≤ n := Iff.rfl

lemma fam_mem_iff_generated (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) {n : ℕ} :
    n ∈ famS m x hm hx ↔ famGen m x n ∨ famC m ≤ n := by
  rw [fam_mem_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (fam_below_to_gen h)
    · exact Or.inr h
  · rintro (h | h)
    · by_cases hlt : n < famC m
      · exact Or.inl (fam_gen_to_below hm hx h hlt)
      · exact Or.inr (by omega)
    · exact Or.inr h

theorem fam_carrier_eq_generated (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).carrier = {n : ℕ | famGen m x n ∨ famC m ≤ n} := by
  ext n
  change n ∈ famS m x hm hx ↔ (famGen m x n ∨ famC m ≤ n)
  exact fam_mem_iff_generated m x hm hx

lemma fam_mem_ge_mult {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hn : n ∈ famS m x hm hx) (hpos : 0 < n) : m ≤ n := by
  have hC : famC m = 5 * m - 5 := rfl
  rcases (fam_mem_iff m x hm hx).1 hn with h | h
  · rcases fam_below_ge hx hm h with h0 | hge
    · omega
    · exact hge
  · omega

lemma fam_eq_zero_of_mem_lt_mult {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hn : n ∈ famS m x hm hx) (hlt : n < m) : n = 0 := by
  have hC : famC m = 5 * m - 5 := rfl
  rcases (fam_mem_iff m x hm hx).1 hn with h | h
  · rcases fam_below_ge hx hm h with h0 | hge
    · exact h0
    · omega
  · omega

lemma fam_mult_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).mult = m := by
  apply le_antisymm
  · exact NS.mult_le (S := famS m x hm hx) (x := m)
      (Or.inl (by unfold famBelow; exact Or.inr (Or.inl rfl))) (by omega)
  · have hC : famC m = 5 * m - 5 := rfl
    have hmem := NS.mult_mem (famS m x hm hx)
    have hpos := NS.mult_pos (famS m x hm hx)
    rcases (fam_mem_iff m x hm hx).1 hmem with h | h
    · rcases fam_below_ge hx hm h with h0 | hge
      · omega
      · exact hge
    · omega

lemma fam_frob_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).frob = famC m - 1 := by
  apply le_antisymm
  · by_contra h
    have hge : famC m ≤ (famS m x hm hx).frob := by omega
    exact absurd (Or.inr hge) (NS.frob_not_mem (famS m x hm hx))
  · exact NS.le_frob (S := famS m x hm hx) (by
      have hC : famC m = 5 * m - 5 := rfl
      rw [fam_mem_iff]
      rintro (h | h)
      · exact fam_not_below_cminus1 hm hx h
      · omega)

lemma fam_conductor_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).conductor = famC m := by
  rw [NS.conductor, fam_frob_eq m x hm hx]
  unfold famC
  omega

lemma fam_q_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).q = 5 := by
  unfold NS.q
  rw [fam_conductor_eq m x hm hx, fam_mult_eq m x hm hx]
  have h : famC m + m - 1 = 6 * m - 6 := by unfold famC; omega
  rw [h]
  exact Nat.div_eq_of_lt_le (k := 5) (n := m) (m := 6 * m - 6) (by omega) (by omega)

lemma fam_rho_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).rho = 5 := by
  unfold NS.rho
  rw [fam_q_eq m x hm hx, fam_mult_eq m x hm hx, fam_conductor_eq m x hm hx]
  unfold famC
  omega

/-! ### The left part `L` and its cardinality -/

lemma fam_L_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).L = famL m x := by
  ext n
  rw [NS.mem_L, fam_conductor_eq m x hm hx, fam_mem_iff, fam_mem_famL]
  constructor
  · rintro ⟨h | h, hlt⟩
    · exact h
    · omega
  · intro h
    exact ⟨Or.inl h, fam_below_lt hm hx h⟩

lemma famL_card (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famL m x).card = 23 := by
  unfold famL
  repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

lemma fam_L_card (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).L.card = 23 := by
  rw [fam_L_eq m x hm hx, famL_card m x hm hx]

/-! ### Primitive elements below the conductor -/

lemma fam_isPrimitive_of_lt {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hn : n ∈ famS m x hm hx) (hpos : 0 < n) (hlt : n < 2 * m) :
    (famS m x hm hx).IsPrimitive n := by
  refine ⟨hn, hpos, ?_⟩
  intro y z hy hz hy0 hz0 hxyz
  have hym := fam_mem_ge_mult hm hx hy hy0
  have hzm := fam_mem_ge_mult hm hx hz hz0
  omega

lemma fam_mem_of_famBelow {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (h : famBelow m x n) : n ∈ famS m x hm hx := Or.inl h

lemma fam_not_primitive_of_sum {m x y z n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hy : y ∈ famS m x hm hx) (hz : z ∈ famS m x hm hx) (hy0 : 0 < y) (hz0 : 0 < z)
    (hsum : n = y + z) : ¬ (famS m x hm hx).IsPrimitive n := by
  rintro ⟨-, -, hprim⟩
  exact hprim y z hy hz hy0 hz0 hsum

lemma fam_below_not_primitive {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (h : famBelow m x n) (hne : n ≠ m ∧ n ≠ x ∧ n ≠ x + 1) :
    ¬ (famS m x hm hx).IsPrimitive n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rintro ⟨-, hpos, -⟩; omega
  · exact absurd rfl hne.1
  · exact absurd rfl hne.2.1
  · exact absurd rfl hne.2.2
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 2 * m) (y := m) (z := m) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := m + x) (y := m) (z := x) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := m + x + 1) (y := m) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 2 * x) (y := x) (z := x) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 2 * x + 1) (y := x) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 2 * x + 2) (y := x + 1) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * m) (y := 2 * m) (z := m) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 2 * m + x) (y := 2 * m) (z := x) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 2 * m + x + 1) (y := 2 * m) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := m + 2 * x) (y := m) (z := 2 * x) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := m + 2 * x + 1) (y := m) (z := 2 * x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := m + 2 * x + 2) (y := m) (z := 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 4 * m) (y := 3 * m) (z := m) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * x) (y := 2 * x) (z := x) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * x + 1) (y := 2 * x) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * x + 2) (y := 2 * x + 1) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * x + 3) (y := 2 * x + 2) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * m + x) (y := 3 * m) (z := x) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
  · refine fam_not_primitive_of_sum (m := m) (x := x) (n := 3 * m + x + 1) (y := 3 * m) (z := x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring)
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)

lemma fam_mem_Pleft (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) {n : ℕ} :
    n ∈ (famS m x hm hx).Pleft ↔ n = m ∨ n = x ∨ n = x + 1 := by
  rw [NS.mem_Pleft, NS.mem_primitives]
  constructor
  · rintro ⟨hprim, hlt⟩
    have hC : famC m = 5 * m - 5 := rfl
    have hmem : n ∈ famS m x hm hx := hprim.1
    have hlt' : n < famC m := by
      rw [fam_conductor_eq m x hm hx] at hlt; exact hlt
    have hbelow : famBelow m x n := by
      rcases (fam_mem_iff m x hm hx).1 hmem with h | h
      · exact h
      · omega
    by_contra hnot
    push Not at hnot
    exact fam_below_not_primitive hm hx hbelow hnot hprim
  · rintro (hn | hn | hn)
    · subst n
      have hmS : m ∈ famS m x hm hx := Or.inl (by unfold famBelow; exact Or.inr (Or.inl rfl))
      refine ⟨fam_isPrimitive_of_lt hm hx hmS (by omega) (by omega), ?_⟩
      rw [fam_conductor_eq]; unfold famC; omega
    · subst n
      have hxS : x ∈ famS m x hm hx := Or.inl (by unfold famBelow; exact Or.inr (Or.inr (Or.inl rfl)))
      refine ⟨fam_isPrimitive_of_lt hm hx hxS (by omega) (by omega), ?_⟩
      rw [fam_conductor_eq]; unfold famC; omega
    · subst n
      have hx1S : x + 1 ∈ famS m x hm hx :=
        Or.inl (by unfold famBelow; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      refine ⟨fam_isPrimitive_of_lt hm hx hx1S (by omega) (by omega), ?_⟩
      rw [fam_conductor_eq]; unfold famC; omega

lemma fam_Pleft_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).Pleft = {m, x, x + 1} := by
  ext n
  rw [fam_mem_Pleft m x hm hx]
  simp [Finset.mem_insert, Finset.mem_singleton]

lemma fam_Pleft_card (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).Pleft.card = 3 := by
  rw [fam_Pleft_eq m x hm hx]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega)]
  simp


/-! ### The decomposable elements in the top level -/

/-- The 15 decomposable elements of `I_5` (pairwise sums of `L \ {0}` in `I_5`). -/
def famDqSet (m x : ℕ) : Finset ℕ :=
  {5 * m, x + 4 * m, x + 4 * m + 1, 2 * x + 2 * m, 2 * x + 2 * m + 1,
   2 * x + 2 * m + 2, 3 * x + m, 3 * x + m + 1, 3 * x + m + 2,
   3 * x + m + 3, 4 * x, 4 * x + 1, 4 * x + 2, 4 * x + 3, 4 * x + 4}

lemma famDqSet_card (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famDqSet m x).card = 15 := by
  unfold famDqSet
  repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_singleton]

/-- A sum of two positive elements of `L` which lies in `I_5 = [5m-5, 6m-5)` is one of
the fifteen explicit elements. -/
lemma famL_sum_mem_I5 {m x y z : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hy : y ∈ famL m x) (hz : z ∈ famL m x) (hy0 : 0 < y) (hz0 : 0 < z)
    (hlo : famC m ≤ y + z) (hhi : y + z < famC m + m) :
    y + z ∈ famDqSet m x := by
  have hC : famC m = 5 * m - 5 := rfl
  have hxadd : 2 * x + 5 = 3 * m := by omega
  have hCadd : famC m + 5 = 5 * m := by omega
  simp only [famL, Finset.mem_insert, Finset.mem_singleton] at hy hz
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> subst y <;>
  rcases hz with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> subst z <;>
  simp only [famDqSet, Finset.mem_insert, Finset.mem_singleton, true_or, or_true] <;>
  omega

lemma fam_mem_I5_of_bounds {m x n : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hlo : famC m ≤ n) (hhi : n < famC m + m) :
    n ∈ (famS m x hm hx).levelFinset 5 := by
  have hC : famC m = 5 * m - 5 := rfl
  rw [NS.mem_levelFinset]
  constructor
  · exact Or.inr hlo
  · unfold NS.inLevel
    rw [fam_mult_eq m x hm hx, fam_rho_eq m x hm hx]
    constructor <;> omega

lemma fam_Dq_of_decomp {m x n y z : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    (hy : y ∈ famS m x hm hx) (hz : z ∈ famS m x hm hx) (hy0 : 0 < y) (hz0 : 0 < z)
    (hsum : n = y + z) (hlo : famC m ≤ n) (hhi : n < famC m + m) :
    n ∈ (famS m x hm hx).Dq := by
  rw [NS.mem_Dq]
  have hmemS : n ∈ famS m x hm hx := (fam_mem_iff m x hm hx).2 (Or.inr hlo)
  have hlevq : (famS m x hm hx).inLevel (famS m x hm hx).q n := by
    unfold NS.inLevel
    rw [fam_q_eq m x hm hx, fam_mult_eq m x hm hx, fam_rho_eq m x hm hx]
    have hC : famC m = 5 * m - 5 := rfl
    have hxadd : 2 * x + 5 = 3 * m := by omega
    constructor <;> omega
  refine ⟨hmemS, hlevq, ?_⟩
  intro hp
  exact fam_not_primitive_of_sum (m := m) (x := x) (n := n) (y := y) (z := z)
    hm hx hy hz hy0 hz0 hsum (NS.mem_primitives.1 hp)

lemma famDqSet_subset_Dq {m x : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    famDqSet m x ⊆ (famS m x hm hx).Dq := by
  intro n hn
  have hC : famC m = 5 * m - 5 := rfl
  simp only [famDqSet, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 5 * m) (y := m) (z := 4 * m) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := x + 4 * m) (y := m) (z := 3 * m + x) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := x + 4 * m + 1) (y := m) (z := 3 * m + x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 2 * x + 2 * m) (y := 2 * m) (z := 2 * x) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 2 * x + 2 * m + 1) (y := 2 * m) (z := 2 * x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 2 * x + 2 * m + 2) (y := 2 * m) (z := 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 3 * x + m) (y := x) (z := m + 2 * x) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 3 * x + m + 1) (y := x) (z := m + 2 * x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 3 * x + m + 2) (y := x) (z := m + 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 3 * x + m + 3) (y := x + 1) (z := m + 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 4 * x) (y := 2 * x) (z := 2 * x) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 4 * x + 1) (y := 2 * x) (z := 2 * x + 1) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 4 * x + 2) (y := 2 * x) (z := 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 4 * x + 3) (y := 2 * x + 1) (z := 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega
  · refine fam_Dq_of_decomp (m := m) (x := x) (n := 4 * x + 4) (y := 2 * x + 2) (z := 2 * x + 2) hm hx ?_ ?_ (by omega) (by omega) (by ring) ?_ ?_
    · exact Or.inl (by unfold famBelow; omega)
    · exact Or.inl (by unfold famBelow; omega)
    · omega
    · omega

lemma fam_Dq_subset_famDqSet {m x : ℕ} (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    {n : ℕ} (hn : n ∈ (famS m x hm hx).Dq) : n ∈ famDqSet m x := by
  have hC : famC m = 5 * m - 5 := rfl
  rw [NS.mem_Dq] at hn
  rcases hn with ⟨hmem, hlev, hnonprim⟩
  have hbounds : famC m ≤ n ∧ n < famC m + m := by
    unfold NS.inLevel at hlev
    rw [fam_q_eq m x hm hx, fam_mult_eq m x hm hx, fam_rho_eq m x hm hx] at hlev
    constructor <;> omega
  have hpos : 0 < n := by omega
  have hnonprim' : ¬ (famS m x hm hx).IsPrimitive n := by
    intro hprim
    exact hnonprim (NS.mem_primitives.2 hprim)
  have hdecomp : ∃ y z, y ∈ famS m x hm hx ∧ z ∈ famS m x hm hx ∧
      0 < y ∧ 0 < z ∧ n = y + z := by
    by_contra hno
    apply hnonprim'
    refine ⟨hmem, hpos, ?_⟩
    intro y z hy hz hy0 hz0 hsum
    exact hno ⟨y, z, hy, hz, hy0, hz0, hsum⟩
  rcases hdecomp with ⟨y, z, hy, hz, hy0, hz0, hsum⟩
  have hyc : y < famC m := by
    by_contra hnot
    have hyge : famC m ≤ y := by omega
    have hzlt : z < m := by omega
    have hzm := fam_mem_ge_mult hm hx hz hz0
    omega
  have hzc : z < famC m := by
    by_contra hnot
    have hzge : famC m ≤ z := by omega
    have hylt : y < m := by omega
    have hym := fam_mem_ge_mult hm hx hy hy0
    omega
  have hyL : y ∈ famL m x := by
    rw [← fam_L_eq m x hm hx, NS.mem_L, fam_conductor_eq]
    exact ⟨hy, hyc⟩
  have hzL : z ∈ famL m x := by
    rw [← fam_L_eq m x hm hx, NS.mem_L, fam_conductor_eq]
    exact ⟨hz, hzc⟩
  rw [hsum]
  exact famL_sum_mem_I5 hm hx hyL hzL hy0 hz0 (by omega) (by omega)

lemma fam_Dq_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).Dq = famDqSet m x := by
  ext n
  constructor
  · exact fam_Dq_subset_famDqSet hm hx
  · exact fun h => famDqSet_subset_Dq hm hx h

lemma fam_dq_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).dq = 15 := by
  unfold NS.dq
  rw [fam_Dq_eq m x hm hx, famDqSet_card m x hm hx]

/-! ### The profile `(3,0,0,0)` -/

lemma fam_Plevel_one_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).Plevel 1 = {m, x, x + 1} := by
  ext n
  rw [NS.mem_Plevel]
  constructor
  · rintro ⟨hnS, hlev, hprim⟩
    have hpl : n ∈ (famS m x hm hx).Pleft := by
      rw [NS.mem_Pleft]
      refine ⟨hprim, ?_⟩
      rw [fam_conductor_eq]
      unfold NS.inLevel at hlev
      rw [fam_mult_eq m x hm hx, fam_rho_eq m x hm hx] at hlev
      have hC : famC m = 5 * m - 5 := rfl
      omega
    rw [fam_Pleft_eq m x hm hx] at hpl
    simpa [Finset.mem_insert, Finset.mem_singleton] using hpl
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with hn | hn | hn
    · subst n
      have hS : m ∈ famS m x hm hx := Or.inl (by unfold famBelow; exact Or.inr (Or.inl rfl))
      have hprim : (famS m x hm hx).IsPrimitive m :=
        fam_isPrimitive_of_lt hm hx hS (by omega) (by omega)
      refine ⟨hS, ?_, NS.mem_primitives.2 hprim⟩
      unfold NS.inLevel
      rw [fam_mult_eq m x hm hx, fam_rho_eq m x hm hx]
      constructor <;> omega
    · subst n
      have hS : x ∈ famS m x hm hx := Or.inl (by unfold famBelow; exact Or.inr (Or.inr (Or.inl rfl)))
      have hprim : (famS m x hm hx).IsPrimitive x :=
        fam_isPrimitive_of_lt hm hx hS (by omega) (by omega)
      refine ⟨hS, ?_, NS.mem_primitives.2 hprim⟩
      unfold NS.inLevel
      rw [fam_mult_eq m x hm hx, fam_rho_eq m x hm hx]
      constructor <;> omega
    · subst n
      have hS : x + 1 ∈ famS m x hm hx :=
        Or.inl (by unfold famBelow; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hprim : (famS m x hm hx).IsPrimitive (x + 1) :=
        fam_isPrimitive_of_lt hm hx hS (by omega) (by omega)
      refine ⟨hS, ?_, NS.mem_primitives.2 hprim⟩
      unfold NS.inLevel
      rw [fam_mult_eq m x hm hx, fam_rho_eq m x hm hx]
      constructor <;> omega

lemma fam_Plevel_eq_empty (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5)
    {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (famS m x hm hx).Plevel j = ∅ := by
  ext n
  simp only [Finset.notMem_empty, iff_false]
  intro hn
  rw [NS.mem_Plevel] at hn
  rcases hn with ⟨hnS, hlev, hprim⟩
  unfold NS.inLevel at hlev
  rw [fam_mult_eq m x hm hx, fam_rho_eq m x hm hx] at hlev
  have hC : famC m = 5 * m - 5 := rfl
  have hmul : (j + 1) * m ≤ 5 * m := Nat.mul_le_mul_right m (by omega)
  have hsub : (j + 1) * m - 5 ≤ 5 * m - 5 := Nat.sub_le_sub_right hmul 5
  have hltc : n < famC m := by omega
  have hpl : n ∈ (famS m x hm hx).Pleft :=
    (NS.mem_Pleft).2 ⟨hprim, by rw [fam_conductor_eq]; exact hltc⟩
  rw [fam_Pleft_eq m x hm hx] at hpl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpl
  have hmul2 : 2 * m ≤ j * m := Nat.mul_le_mul_right m hj2
  have hsub2 : 2 * m - 5 ≤ j * m - 5 := Nat.sub_le_sub_right hmul2 5
  have hlow : 2 * m - 5 ≤ n := le_trans hsub2 hlev.1
  rcases hpl with rfl | rfl | rfl <;> omega

lemma fam_p_one (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).p 1 = 3 := by
  unfold NS.p
  rw [fam_Plevel_one_eq m x hm hx]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega)]
  simp

lemma fam_p_two (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).p 2 = 0 := by
  unfold NS.p
  rw [fam_Plevel_eq_empty m x hm hx (by omega) (by omega)]
  simp

lemma fam_p_three (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).p 3 = 0 := by
  unfold NS.p
  rw [fam_Plevel_eq_empty m x hm hx (by omega) (by omega)]
  simp

lemma fam_p_four (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).p 4 = 0 := by
  unfold NS.p
  rw [fam_Plevel_eq_empty m x hm hx (by omega) (by omega)]
  simp

lemma fam_profile_values (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).p 1 = 3 ∧ (famS m x hm hx).p 2 = 0 ∧
      (famS m x hm hx).p 3 = 0 ∧ (famS m x hm hx).p 4 = 0 :=
  ⟨fam_p_one m x hm hx, fam_p_two m x hm hx, fam_p_three m x hm hx, fam_p_four m x hm hx⟩

lemma fam_profile_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    ∀ i : Fin ((famS m x hm hx).q - 1),
      (famS m x hm hx).profile i = if (i : ℕ) = 0 then 3 else 0 := by
  intro i
  have hi : (i : ℕ) < 4 := by
    have h := i.2
    have hq := fam_q_eq m x hm hx
    omega
  have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
  rcases hcases with h0 | h0 | h0 | h0 <;>
    simp [NS.profile, h0, fam_p_one m x hm hx, fam_p_two m x hm hx,
      fam_p_three m x hm hx, fam_p_four m x hm hx]

/-! ### `W_0` and `W` -/

lemma fam_W0_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).W0 = -1 := by
  unfold NS.W0
  rw [fam_Pleft_card m x hm hx, fam_L_card m x hm hx, fam_q_eq m x hm hx,
    fam_dq_eq m x hm hx, fam_rho_eq m x hm hx]
  norm_num

lemma fam_embeddingDim_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).embeddingDim = m - 12 := by
  have h := NS.embeddingDim_eq_Pleft_add_pq (famS m x hm hx)
  have hpq := NS.p_q_add_dq (famS m x hm hx)
  rw [fam_Pleft_card m x hm hx, fam_q_eq m x hm hx] at h
  rw [fam_q_eq m x hm hx, fam_mult_eq m x hm hx, fam_dq_eq m x hm hx] at hpq
  omega

lemma fam_W_eq (m x : ℕ) (hm : 19 ≤ m) (hx : 2 * x = 3 * m - 5) :
    (famS m x hm hx).W = 18 * (m : ℤ) - 271 := by
  unfold NS.W
  rw [fam_embeddingDim_eq m x hm hx, fam_L_card m x hm hx, fam_conductor_eq m x hm hx]
  unfold famC
  have h1 : ((m - 12 : ℕ) : ℤ) = (m : ℤ) - 12 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h2 : ((5 * m - 5 : ℕ) : ℤ) = 5 * (m : ℤ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    norm_num
  rw [h1, h2]
  push_cast
  ring

/-! ### The paper's statements for odd `m ≥ 19` -/

/-- The numerical semigroup `S_m = ⟨m, x, x+1⟩ ∪ [5m-5, ∞)` for odd `m ≥ 19`,
with `x = (3m-5)/2`. -/
def familyS (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) : NS :=
  famS m (famX m) hm (famX_spec hodd)

lemma familyS_carrier_eq_generated (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).carrier =
      {n : ℕ | famGen m (famX m) n ∨ 5 * m - 5 ≤ n} := by
  change (famS m (famX m) hm (famX_spec hodd)).carrier = _
  rw [fam_carrier_eq_generated m (famX m) hm (famX_spec hodd)]

theorem familyS_mult (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).mult = m := by
  exact fam_mult_eq m (famX m) hm (famX_spec hodd)

theorem familyS_conductor (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).conductor = 5 * m - 5 := by
  have h := fam_conductor_eq m (famX m) hm (famX_spec hodd)
  unfold famC at h
  exact h

theorem familyS_q (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).q = 5 :=
  fam_q_eq m (famX m) hm (famX_spec hodd)

theorem familyS_rho (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).rho = 5 :=
  fam_rho_eq m (famX m) hm (famX_spec hodd)

theorem familyS_p_one (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).p 1 = 3 :=
  fam_p_one m (famX m) hm (famX_spec hodd)

theorem familyS_p_two (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).p 2 = 0 :=
  fam_p_two m (famX m) hm (famX_spec hodd)

theorem familyS_p_three (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).p 3 = 0 :=
  fam_p_three m (famX m) hm (famX_spec hodd)

theorem familyS_p_four (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).p 4 = 0 :=
  fam_p_four m (famX m) hm (famX_spec hodd)

theorem familyS_profile_values (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).profile =
      fun i : Fin ((familyS m hm hodd).q - 1) =>
        if (i : ℕ) = 0 then 3 else 0 := by
  show (famS m (famX m) hm (famX_spec hodd)).profile = _
  funext i
  exact fam_profile_eq m (famX m) hm (famX_spec hodd) i

/-- Literally `profile = (3,0,0,0)` on `Fin 4` (using `q = 5`). -/
theorem familyS_profile_3000 (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    ∀ i : Fin 4,
      (familyS m hm hodd).profile
        ⟨i.1, by have hq := familyS_q m hm hodd; omega⟩ =
      (![(3 : ℕ), 0, 0, 0] : Fin 4 → ℕ) i := by
  intro i
  have h := congrFun (familyS_profile_values m hm hodd)
    ⟨i.1, by have hq := familyS_q m hm hodd; omega⟩
  fin_cases i <;> simpa using h

theorem familyS_L_card (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).L.card = 23 :=
  fam_L_card m (famX m) hm (famX_spec hodd)

theorem familyS_dq (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).dq = 15 :=
  fam_dq_eq m (famX m) hm (famX_spec hodd)

theorem familyS_W0 (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).W0 = -1 :=
  fam_W0_eq m (famX m) hm (famX_spec hodd)

theorem familyS_W (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).W = 18 * (m : ℤ) - 271 :=
  fam_W_eq m (famX m) hm (famX_spec hodd)

/-- Proposition `prop:depth5family`: the explicit formulae for `S_m`. -/
theorem prop_depth5family (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    let S := familyS m hm hodd
    S.conductor = 5 * m - 5 ∧ S.q = 5 ∧ S.rho = 5 ∧
      S.p 1 = 3 ∧ S.p 2 = 0 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
      S.L.card = 23 ∧ S.dq = 15 ∧ S.W0 = -1 ∧ S.W = 18 * (m : ℤ) - 271 := by
  dsimp only
  exact ⟨familyS_conductor m hm hodd, familyS_q m hm hodd, familyS_rho m hm hodd,
    familyS_p_one m hm hodd, familyS_p_two m hm hodd, familyS_p_three m hm hodd,
    familyS_p_four m hm hodd, familyS_L_card m hm hodd, familyS_dq m hm hodd,
    familyS_W0 m hm hodd, familyS_W m hm hodd⟩

/-- Corollary `cor:depth5false`: for every odd `m ≥ 19`, `n = 3` and
`W_0(S_m) = -1 < 0 = -C(3,4)`. -/
theorem cor_depth5false (m : ℕ) (hm : 19 ≤ m) (hodd : m % 2 = 1) :
    (familyS m hm hodd).Pleft.card = 3 ∧
      (familyS m hm hodd).W0 = -1 ∧
      (familyS m hm hodd).W0 <
        -((Nat.choose (familyS m hm hodd).Pleft.card 4 : ℕ) : ℤ) := by
  have hp : (familyS m hm hodd).Pleft.card = 3 :=
    fam_Pleft_card m (famX m) hm (famX_spec hodd)
  have hw : (familyS m hm hodd).W0 = -1 :=
    fam_W0_eq m (famX m) hm (famX_spec hodd)
  refine ⟨hp, hw, ?_⟩
  rw [hp, hw]
  norm_num

/-- The naive depth-five analogue `W_0(S) ≥ -C(n,4)` is false, with a witness at
every odd `m ≥ 19` (and hence in particular at `m = 19`). -/
theorem naive_depth5_bound_false :
    ∃ S : NS, S.q = 5 ∧ S.Pleft.card = 3 ∧ S.W0 = -1 ∧
      S.W0 < -((Nat.choose S.Pleft.card 4 : ℕ) : ℤ) := by
  refine ⟨familyS 19 (by omega) (by omega), ?_⟩
  have h := cor_depth5false 19 (by omega) (by omega)
  exact ⟨familyS_q 19 (by omega) (by omega), h.1, h.2.1, h.2.2⟩

end Depth5Family
end NumericalSemigroup

