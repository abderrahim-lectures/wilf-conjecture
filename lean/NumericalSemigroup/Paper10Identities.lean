import NumericalSemigroup.Paper10Bridge

/-!
# Paper 10: concentrated depth-four identities in terms of `K = |Δ|`

This module rewrites the `q4_slack` identity and Theorem C in the paper's
concentrated notation `K = α₁ = n - 1 = |Δ|`, giving
`W₀ - ρ = 3K(K+1) + (2K-2)α₂ + (K-3)α₃ - 4α₄`
(equation `eq:conc_W0`) and the cleaned forms used for `K = 3, 4, 5`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5

/-- For a concentrated depth-four semigroup, `α₁ = |Δ| = K`. -/
lemma alpha_one_eq_Delta_card (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.alpha 1 = (Delta S).card := by
  have hq2 : 2 ≤ S.q := by omega
  have hα := Paper7.lem_alpha S hq2
  have hP : S.Plevel 1 = insert S.mult (S.Xlevel 1) := Paper9.Plevel_one_eq_union S
  have hcard : S.p 1 = 1 + (S.Xlevel 1).card := by
    unfold NS.p
    rw [hP, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S), Nat.add_comm]
  have hα1 : S.alpha 1 = S.p 1 - 1 := hα.2.1
  rw [hα1, hcard]
  have hsub : 1 + (S.Xlevel 1).card - 1 = (S.Xlevel 1).card := by omega
  rw [hsub, ← card_Delta_eq_card_Xlevel S]

/-- `n = |P ∩ L| = K + 1` with `K = |Δ|`. -/
lemma Pleft_card_eq_Delta_card_add_one (S : NS)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.Pleft.card = (Delta S).card + 1 := by
  rw [Pleft_card_eq_one_add_Delta S hconc]
  omega

/-- **Equation `eq:conc_W0`**: for a depth-four concentrated semigroup with
`K = |Δ| = α₁`, `W₀ - ρ = 3K(K+1) + (2K-2)α₂ + (K-3)α₃ - 4α₄`. -/
theorem concentrated_W0_sub_rho (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.W0 - (S.rho : ℤ) =
      3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
        (2 * ((Delta S).card : ℤ) - 2) * (S.alpha 2 : ℤ) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) := by
  have hslack := Paper9.q4_slack S hq
  have hn : (S.Pleft.card : ℤ) = ((Delta S).card : ℤ) + 1 := by
    exact_mod_cast Pleft_card_eq_Delta_card_add_one S hconc
  have hα1 : (S.alpha 1 : ℤ) = ((Delta S).card : ℤ) := by
    exact_mod_cast alpha_one_eq_Delta_card S hq hconc
  rw [hn, hα1] at hslack
  linarith

/-- **Equation `eq:conc_W0` in `W₀` form**. -/
theorem concentrated_W0_formula (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.W0 = (S.rho : ℤ) +
      3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
        (2 * ((Delta S).card : ℤ) - 2) * (S.alpha 2 : ℤ) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) := by
  have h := concentrated_W0_sub_rho S hq hconc
  linarith

/-- **Theorem C in `K = α₁` form**: for a concentrated depth-four semigroup
and `K = |Δ|`,
`4α₄ ≤ R(K+1) + (2K-2)α₂ + (K-3)α₃`, where
`R(k) = 3k(k-1) + C(k,3)`. -/
theorem four_alpha_four_le_R_K (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hK3 : 3 ≤ (Delta S).card) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤
      (Section5.R ((Delta S).card + 1) : ℤ) +
        (2 * ((Delta S).card : ℤ) - 2) * (S.alpha 2 : ℤ) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) := by
  have hcard : S.Pleft.card = (Delta S).card + 1 :=
    Pleft_card_eq_Delta_card_add_one S hconc
  have hk : 4 ≤ S.Pleft.card := by
    rw [hcard]
    omega
  have hC := (thm_C S hq hconc hk).1
  rw [hcard] at hC
  have hcast : (((Delta S).card + 1 : ℕ) : ℤ) = ((Delta S).card : ℤ) + 1 := by
    push_cast; ring
  rw [hcast] at hC
  linarith

/-- **Theorem C `W₀ - ρ ≥ -C(K+1,3)` form** for concentrated depth four. -/
theorem concentrated_W0_sub_rho_ge (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hK3 : 3 ≤ (Delta S).card) :
    -(Nat.choose ((Delta S).card + 1) 3 : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  have hcard : S.Pleft.card = (Delta S).card + 1 :=
    Pleft_card_eq_Delta_card_add_one S hconc
  have hk : 4 ≤ S.Pleft.card := by
    rw [hcard]
    omega
  have hC := (thm_C S hq hconc hk).2
  rw [hcard] at hC
  exact hC

/-- `R(4) = 40`, the value for `K = 3`. -/
lemma R_four : Section5.R 4 = 40 := by
  decide

/-- `R(5) = 70`, the value for `K = 4`. -/
lemma R_five : Section5.R 5 = 70 := by
  decide

/-- `R(6) = 110`, the value for `K = 5`. -/
lemma R_six : Section5.R 6 = 110 := by
  decide

/-- **`K = 3` defect identity**: `def = 40 + 4α₂ - 4α₄ ≥ 0` and
`W₀ = ρ - 4 + def`. -/
theorem K3_defect (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hK : (Delta S).card = 3) :
    0 ≤ 40 + 4 * (S.alpha 2 : ℤ) - 4 * (S.alpha 4 : ℤ) ∧
      S.W0 - (S.rho : ℤ) =
        -4 + (40 + 4 * (S.alpha 2 : ℤ) - 4 * (S.alpha 4 : ℤ)) := by
  have hC := four_alpha_four_le_R_K S hq hconc (by omega)
  rw [hK, R_four] at hC
  norm_num at hC
  constructor
  · linarith
  · have h := concentrated_W0_sub_rho S hq hconc
    rw [hK] at h
    norm_num at h
    linarith

/-- **`K = 4` defect identity**: `def = 70 + 6α₂ + α₃ - 4α₄ ≥ 0` and
`W₀ = ρ - 10 + def`. -/
theorem K4_defect (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hK : (Delta S).card = 4) :
    0 ≤ 70 + 6 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) ∧
      S.W0 - (S.rho : ℤ) =
        -10 + (70 + 6 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ)) := by
  have hC := four_alpha_four_le_R_K S hq hconc (by omega)
  rw [hK, R_five] at hC
  norm_num at hC
  constructor
  · linarith
  · have h := concentrated_W0_sub_rho S hq hconc
    rw [hK] at h
    norm_num at h
    linarith

/-- **`K = 5` defect identity**: `def = 110 + 8α₂ + 2α₃ - 4α₄ ≥ 0` and
`W₀ = ρ - 20 + def`. -/
theorem K5_defect (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hK : (Delta S).card = 5) :
    0 ≤ 110 + 8 * (S.alpha 2 : ℤ) + 2 * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) ∧
      S.W0 - (S.rho : ℤ) =
        -20 + (110 + 8 * (S.alpha 2 : ℤ) + 2 * (S.alpha 3 : ℤ) -
          4 * (S.alpha 4 : ℤ)) := by
  have hC := four_alpha_four_le_R_K S hq hconc (by omega)
  rw [hK, R_six] at hC
  norm_num at hC
  constructor
  · linarith
  · have h := concentrated_W0_sub_rho S hq hconc
    rw [hK] at h
    norm_num at h
    linarith

end Paper10
end NumericalSemigroup
