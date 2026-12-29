import NumericalSemigroup.Paper15Golomb
import NumericalSemigroup.Paper15K4Witness
import NumericalSemigroup.Paper10K4

/-!
# Paper 15: analytic components of the K4 non-near-miss argument

The finite Macaulay-feasibility arithmetic and the final offset argument are
proved separately.  No semigroup-level transport is hidden in either lemma.
-/

namespace Paper15.Concentrated

open NumericalSemigroup
open NumericalSemigroup.Paper10
open NumericalSemigroup.Paper10.K4
open NumericalSemigroup.Section5

/-- The K4 feasible tuple for `(1,10,20)` has the forced auxiliary values
`U=9`, `V=1`, `W=19`, `o=0`, and `z-q=1`. -/
theorem forced_aux_of_feasible_one {U V W z o q : ℕ}
    (hoU : o ≤ U) (hoV : o ≤ V) (hqW : q ≤ W) (hqz : q ≤ z)
    (hf : Feasible 1 U V W z o q)
    (h3 : U + (V - o) = 10) (h4 : W + (z - q) = 20) :
    U = 9 ∧ V = 1 ∧ W = 19 ∧ o = 0 ∧ z - q = 1 := by
  have hRle : V - o ≤ 1 := by simpa [r2] using hf.2.2.2.1
  have hQle : z - q ≤ 1 := le_trans hf.2.2.2.2.1 (r3_le_one hRle)
  have hU : U ≤ 9 := by have := hf.1; omega
  have hR : V - o = 1 := by omega
  have hUeq : U = 9 := by omega
  have hVpos : 1 ≤ V := by omega
  have hVW := hf.2.1
  rw [hUeq] at hVW
  norm_num [r2] at hVW
  have hW : W ≤ 19 := by omega
  have hQ : z - q = 1 := by omega
  have hWeq : W = 19 := by omega
  have hVle : V ≤ 1 := by omega
  have hVeq : V = 1 := by omega
  have ho : o = 0 := by omega
  exact ⟨hUeq, hVeq, hWeq, ho, hQ⟩

/-- Construct the K4 feasible tuple for a near-miss with signature
`(1,10,20)` and read off its forced auxiliary values. -/
theorem forced_aux_of_semigroup (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : S.Pleft.card = 5)
    (hneg : S.W0 < 0) (h2 : S.alpha 2 = 1)
    (h3 : S.alpha 3 = 10) (h4 : S.alpha 4 = 20) :
    u S = 9 ∧ v S = 1 ∧ w S = 19 ∧ ov3 S = 0 ∧ z S - ov4 S = 1 := by
  have hAU := alpha_two_add_u_le_ten S hq hconc hk
  have hAp := apery_macaulay_bounds S hq hconc
  have hCum := cumulative_macaulay_bounds S hq hconc
  have ha3 : S.alpha 3 = u S + (v S - ov3 S) := by
    rw [alpha_three_eq hq hconc]
    have := Depth4Concentrated.ov3_le_v S
    omega
  have ha4 : S.alpha 4 = w S + (z S - ov4 S) := by
    rw [alpha_four_eq hq hconc]
    have := Depth4Concentrated.ov4_le_z S
    omega
  have hd0 := defect_nonneg S hq hconc hk
  have hW := W0_formula S hq hconc hk
  have hd9 : 70 + 6 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) -
      4 * (S.alpha 4 : ℤ) ≤ 9 := by
    have hrho : (0 : ℤ) ≤ S.rho := by positivity
    linarith
  have hov3u := Section5.ov3_le_u S
  have hov3v := Depth4Concentrated.ov3_le_v S
  have hov4w := Section5.ov4_le_w S
  have hov4z := Depth4Concentrated.ov4_le_z S
  have ha10 : S.alpha 2 ≤ 10 := by omega
  have hVWr2 : v S + w S ≤ r2 (S.alpha 2 + u S) := by
    rw [r2_eq hAU, Depth4Concentrated.macRaise2_eq_macaulayRaise]
    exact hAp.1
  have hVW20 : v S + w S ≤ 20 := le_trans hVWr2 (r2_le_twenty hAU)
  have hr20 : v S - ov3 S ≤ 20 := by omega
  have hf : Feasible (S.alpha 2) (u S) (v S) (w S) (z S) (ov3 S) (ov4 S) := by
    rw [ha3, ha4] at hd0 hd9
    refine ⟨hAU, hVWr2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r3_eq hVW20, Depth4Concentrated.macRaise3_eq_macaulayRaise]
      exact hAp.2
    · rw [r2_eq ha10, Depth4Concentrated.macRaise2_eq_macaulayRaise]
      exact hCum.1
    · rw [r3_eq hr20, Depth4Concentrated.macRaise3_eq_macaulayRaise]
      exact hCum.2
    · simpa [defect, add_assoc] using hd0
    · simpa [defect, add_assoc] using hd9
  rw [h2] at hf
  exact forced_aux_of_feasible_one hov3u hov3v hov4w hov4z hf
    (by rw [← h3, ha3]) (by rw [← h4, ha4])

/-- If all pair sums are distinct and every triple sum is below `2τ+ρ`,
then `ρ ≥ 4`.  This is the exact offset half of the K4 non-near-miss proof. -/
theorem four_le_rho_of_pair_distinct_and_window_of_max_close {Δ : Finset ℕ}
    (hcard : Δ.card = 4) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hpair : DistinctPairSums Δ)
    (hwindow : ∀ z ∈ Δ.sym 3, GeneralK.tripleSum z < 2 * τ + ρ)
    (hclose : τ - 1 ≤ maxOf Δ) : 4 ≤ ρ := by
  classical
  have hne : Δ.Nonempty := Finset.card_pos.mp (by omega)
  let d := Δ.max' hne
  have hdmem : d ∈ Δ := Finset.max'_mem Δ hne
  have hdle : ∀ x ∈ Δ, x ≤ d := fun x hx => Finset.le_max' Δ x hx
  have hz : Sym.replicate 3 d ∈ Δ.sym 3 := Finset.replicate_mem_sym hdmem 3
  have hsum : GeneralK.tripleSum (Sym.replicate 3 d) = 3 * d := by
    simp [GeneralK.tripleSum, Sym.coe_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    ring
  have htop := hwindow (Sym.replicate 3 d) hz
  rw [hsum] at htop
  have hdτ : d ≤ τ - 1 := by have := hlt d hdmem; omega
  have hτ4 : 5 ≤ τ := by
    have hsub : Δ ⊆ Finset.Icc 1 (τ - 1) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hpos x hx, by have := hlt x hx; omega⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, hcard] at hc
    omega
  by_contra hρ
  have hρle : ρ ≤ 3 := by omega
  have hd_lower : τ - 1 ≤ d := by
    simpa [d, maxOf, hne] using hclose
  have hτρ : τ ≤ ρ + 2 := by omega
  have hτ5 : τ = 5 := le_antisymm (by omega) (by omega)
  have hsub4 : Δ ⊆ Finset.Icc 1 4 := by
    intro x hx
    have hxτ : x < 5 := by have := hlt x hx; omega
    exact Finset.mem_Icc.mpr ⟨hpos x hx, by omega⟩
  have hΔ : Δ = Finset.Icc 1 4 := by
    apply Finset.eq_of_subset_of_card_le hsub4
    rw [Nat.card_Icc, hcard]
  have hp14 : Sym2.mk 1 4 ∈ Δ.sym2 := by
    rw [Finset.mk_mem_sym2_iff, hΔ]
    decide
  have hp23 : Sym2.mk 2 3 ∈ Δ.sym2 := by
    rw [Finset.mk_mem_sym2_iff, hΔ]
    decide
  have hne : Sym2.mk 1 4 ≠ Sym2.mk 2 3 := by decide
  apply hne
  apply hpair hp14 hp23
  norm_num [GeneralK.pairSum]

/-- The final `W₀ ≥ 0` conclusion in the same offset form. -/
theorem W0_nonneg_of_pair_distinct_and_window_of_max_close {Δ : Finset ℕ}
    (hcard : Δ.card = 4) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hpair : DistinctPairSums Δ)
    (hwindow : ∀ z ∈ Δ.sym 3, GeneralK.tripleSum z < 2 * τ + ρ)
    (hclose : τ - 1 ≤ maxOf Δ) :
    0 ≤ (ρ : ℤ) - 4 := by
  have h := four_le_rho_of_pair_distinct_and_window_of_max_close hcard hpos hlt hpair hwindow hclose
  have hZ : (4 : ℤ) ≤ (ρ : ℤ) := by exact_mod_cast h
  linarith

end Paper15.Concentrated

#print axioms Paper15.Concentrated.forced_aux_of_feasible_one
#print axioms Paper15.Concentrated.forced_aux_of_semigroup
#print axioms Paper15.Concentrated.four_le_rho_of_pair_distinct_and_window_of_max_close
#print axioms Paper15.Concentrated.W0_nonneg_of_pair_distinct_and_window_of_max_close
