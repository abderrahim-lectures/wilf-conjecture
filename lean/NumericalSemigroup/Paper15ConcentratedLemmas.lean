import NumericalSemigroup.Paper15K9Reduction
import NumericalSemigroup.Paper15GeneralKReduction
import NumericalSemigroup.Paper10Theorems

/-!
# Paper 15: concentrated depth-four reduction lemmas

This module exposes the Paper 15 labels for the K9 reduction and the
General-K pair/range bounds.  The middle General-K `D₃` table bound is kept
separate from the weaker interval-minimum estimate; the latter is never
used as a substitute for `lem:k10bound2`.
-/

open scoped BigOperators

namespace Paper15.Concentrated

open NumericalSemigroup
open NumericalSemigroup.Paper10

/-! ## `lem:k9lp`, `lem:k9d3`, and `lem:k9range` -/

/-- **Paper 15, `lem:k9lp`.** For a realized K9 tuple, the low-pair
multiplicity is bounded by `α₂` and `α₂ + loss`. -/
theorem lem_k9lp (Δ : Finset ℕ) (hcard : Δ.card = 9) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ) :
    K9.alpha2 Δ τ ≤ K9.LP Δ τ ∧
      K9.LP Δ τ ≤ K9.alpha2 Δ τ + K9.loss Δ τ ρ :=
  K9.lemma1 Δ hcard hpos hlt

/-- The subtraction-free form of **`lem:k9d3`** supplied by the original
K9 development. -/
theorem lem_k9d3_additive (Δ : Finset ℕ) (hcard : Δ.card = 9) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hV : 1 ≤ K9.Vcount Δ τ) :
    K9.Waux Δ τ ρ +
        Nat.choose (9 - (K9.alpha2 Δ τ + K9.loss Δ τ ρ) + 2) 3 +
        K9.Vcount Δ τ ≤
      165 + min (Nat.choose (9 - (K9.alpha2 Δ τ + K9.loss Δ τ ρ) + 2) 3)
        ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)) :=
  K9.lemma2 Δ hcard hpos hlt hV

/-- **Paper 15, `lem:k9d3`**, with the paper's subtraction written over the
integers.  Natural subtraction occurs only in the interval length. -/
theorem lem_k9d3 (Δ : Finset ℕ) (hcard : Δ.card = 9) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hV : 1 ≤ K9.Vcount Δ τ) :
    (K9.Waux Δ τ ρ : ℤ) ≤
      165 - (Nat.choose (9 - (K9.alpha2 Δ τ + K9.loss Δ τ ρ) + 2) 3 : ℤ) -
        (K9.Vcount Δ τ : ℤ) +
      ((min (Nat.choose (9 - (K9.alpha2 Δ τ + K9.loss Δ τ ρ) + 2) 3)
        ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)) : ℕ) : ℤ) := by
  let C := Nat.choose (9 - (K9.alpha2 Δ τ + K9.loss Δ τ ρ) + 2) 3
  let D := (2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)
  change (K9.Waux Δ τ ρ : ℤ) ≤
    165 - (C : ℤ) - (K9.Vcount Δ τ : ℤ) + ((min C D : ℕ) : ℤ)
  have h := lem_k9d3_additive Δ hcard (ρ := ρ) hpos hlt hV
  change K9.Waux Δ τ ρ + C + K9.Vcount Δ τ ≤ 165 + min C D at h
  by_cases hCD : C ≤ D
  · rw [min_eq_left hCD] at h ⊢
    have hZ : (K9.Waux Δ τ ρ : ℤ) + (C : ℤ) + (K9.Vcount Δ τ : ℤ) ≤
        165 + (C : ℤ) := by
      exact_mod_cast h
    linarith
  · have hDC : D ≤ C := by omega
    rw [min_eq_right hDC] at h ⊢
    have hZ : (K9.Waux Δ τ ρ : ℤ) + (C : ℤ) + (K9.Vcount Δ τ : ℤ) ≤
        165 + (D : ℤ) := by
      exact_mod_cast h
    linarith

/-- **Paper 15, `lem:k9range`.** This packages the raw range bound, both
lower bounds for the least offset, and the combined range bound under the
full conductor condition. -/
theorem lem_k9range (Δ : Finset ℕ) (hne : Δ.Nonempty) (hcard : Δ.card = 9)
    {τ ρ : ℕ} (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ ∪ K9.D2 Δ ∪ K9.D3 Δ) :
    let A := K9.alpha2 Δ τ + K9.loss Δ τ ρ
    let e1min := if A = 0 then (τ + 1) / 2 else max 1 (10 - A)
    (K9.Waux Δ τ ρ ≤
        (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * Δ.min' hne)) ∧
      ((A = 0 → (τ + 1) / 2 ≤ Δ.min' hne) ∧ max 1 (10 - A) ≤ Δ.min' hne) ∧
      K9.Waux Δ τ ρ ≤
        (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * e1min) := by
  dsimp only
  exact ⟨K9.lemma3_range_full Δ hne hcard hpos hlt hcond,
    K9.lemma3_e1_bounds_full Δ hne hcard hpos hlt hcond,
    K9.lemma3_full Δ hne hcard hpos hlt hcond⟩

/-! ## General-K bounds (`lem:k10bound1` and `lem:k10bound3`) -/

/-- **Paper 15, `lem:k10bound1`** for arbitrary `K`, with
`MAXA = C(K+1,2)`. -/
theorem lem_k10bound1 (Δ : Finset ℕ) (K : ℕ) (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ) :
    GeneralK.alpha2 Δ τ ≤ GeneralK.LP Δ τ ∧
      GeneralK.LP Δ τ ≤ GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ :=
  GeneralK.lemma1 Δ K hcard hpos hlt

/-- The interval-minimum General-K `D₃` estimate.  This is a supporting
lemma, **not** the stronger exact-table statement `lem:k10bound2`. -/
theorem generalized_D3_interval_bound (Δ : Finset ℕ) (K : ℕ)
    (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hV : 1 ≤ GeneralK.Vcount Δ τ) :
    GeneralK.Waux Δ τ ρ +
        Nat.choose (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ) + 2) 3 +
        GeneralK.Vcount Δ τ ≤
      Nat.choose (K + 2) 3 +
        min (Nat.choose (K - (GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ) + 2) 3)
          ((2 * τ + ρ) - 3 * ((2 * τ) / 3 + 1)) :=
  GeneralK.lemma2 Δ K hcard hpos hlt hV

/-- **Paper 15, `lem:k10bound3`** for arbitrary `K`, in the full
conductor-condition form. -/
theorem lem_k10bound3 (Δ : Finset ℕ) (hne : Δ.Nonempty) (K : ℕ)
    (hcard : Δ.card = K) {τ ρ : ℕ}
    (hpos : ∀ x ∈ Δ, 1 ≤ x) (hlt : ∀ x ∈ Δ, x < τ)
    (hcond : τ - 1 ∉ Δ ∪ GeneralK.D2 Δ ∪ GeneralK.D3 Δ) :
    let A := GeneralK.alpha2 Δ τ + GeneralK.loss Δ K τ ρ
    let e1min := if A = 0 then (τ + 1) / 2 else max 1 (K + 1 - A)
    GeneralK.Waux Δ τ ρ ≤
      (min (2 * τ + ρ - 1) (3 * τ - 6) + 1) - max τ (3 * e1min) :=
  GeneralK.lemma3_full Δ hne K hcard hpos hlt hcond

/-! ## General concentrated-K identities on numerical semigroups -/

/-- The constant `R = 3K(K+1) + C(K+1,3)` in the paper. -/
def Rconst (K : ℕ) : ℤ :=
  3 * (K : ℤ) * ((K : ℤ) + 1) + (Nat.choose (K + 1) 3 : ℤ)

/-- The concentrated-K defect. -/
def defect (K a2 a3 a4 : ℕ) : ℤ :=
  Rconst K + (2 * (K : ℤ) - 2) * (a2 : ℤ) +
    ((K : ℤ) - 3) * (a3 : ℤ) - 4 * (a4 : ℤ)

/-- The exact `W₀ = defect - C(K+1,3) + ρ` identity. -/
theorem concentrated_W0_eq_defect (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = Section5.firstLevelPrims S) :
    S.W0 = defect (Delta S).card (S.alpha 2) (S.alpha 3) (S.alpha 4) -
      (Nat.choose ((Delta S).card + 1) 3 : ℤ) + (S.rho : ℤ) := by
  have h := concentrated_W0_formula S hq hconc
  unfold defect Rconst
  linarith

/-- The exact left-part formula `|L| = 4 + 3K + 2α₂ + α₃`. -/
theorem concentrated_L_card (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = Section5.firstLevelPrims S) :
    S.L.card = 4 + 3 * (Delta S).card + 2 * S.alpha 2 + S.alpha 3 := by
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have ha0 := GeneralQ4Reductions.alpha_zero_ns S (by omega)
  have ha1 := alpha_one_eq_Delta_card S hq hconc
  rw [h45.2.1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq]
  rw [ha0, ha1]
  omega

/-- The exact multiplicity formula
`m = K+1 + α₂ + α₃ + α₄ + p₄`. -/
theorem concentrated_mult (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = Section5.firstLevelPrims S) :
    S.mult = (Delta S).card + 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 + S.p 4 := by
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have ha0 := GeneralQ4Reductions.alpha_zero_ns S (by omega)
  have ha1 := alpha_one_eq_Delta_card S hq hconc
  have hd : S.dq = (Delta S).card + 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 := by
    rw [h45.1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq]
    rw [ha0, ha1]
    omega
  have hp := S.p_q_add_dq
  rw [hq, hd] at hp
  omega

/-- The exact Wilf formula
`W = W₀ + p₄(3K + 2α₂ + α₃)`. -/
theorem concentrated_W (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = Section5.firstLevelPrims S) :
    S.W = S.W0 + (S.p 4 : ℤ) *
      (3 * ((Delta S).card : ℤ) + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ)) := by
  have h := S.wilf_eq_pq_add_W0
  have hL := concentrated_L_card S hq hconc
  rw [hq] at h
  have hLZ : (S.L.card : ℤ) =
      4 + 3 * ((Delta S).card : ℤ) + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) := by
    exact_mod_cast hL
  rw [hLZ] at h
  rw [h]
  ring

/-- The fully expanded concentrated-K Wilf formula. -/
theorem concentrated_W_expanded (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = Section5.firstLevelPrims S) :
    S.W = defect (Delta S).card (S.alpha 2) (S.alpha 3) (S.alpha 4) -
      (Nat.choose ((Delta S).card + 1) 3 : ℤ) + (S.rho : ℤ) +
      (S.p 4 : ℤ) *
        (3 * ((Delta S).card : ℤ) + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ)) := by
  rw [concentrated_W S hq hconc, concentrated_W0_eq_defect S hq hconc]

/-- A nonnegative `W₀` forces Wilf's inequality in the concentrated
 depth-four case. -/
theorem W_nonneg_of_W0_nonneg (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = Section5.firstLevelPrims S) (h0 : 0 ≤ S.W0) : 0 ≤ S.W := by
  rw [concentrated_W S hq hconc]
  have hfactor : (0 : ℤ) ≤
      3 * ((Delta S).card : ℤ) + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) := by
    positivity
  exact add_nonneg h0 (mul_nonneg (by positivity) hfactor)

end Paper15.Concentrated

#print axioms Paper15.Concentrated.lem_k9lp
#print axioms Paper15.Concentrated.lem_k9d3
#print axioms Paper15.Concentrated.lem_k9range
#print axioms Paper15.Concentrated.lem_k10bound1
#print axioms Paper15.Concentrated.lem_k10bound3
#print axioms Paper15.Concentrated.concentrated_W_expanded
