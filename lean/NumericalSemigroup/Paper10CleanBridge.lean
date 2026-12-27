import NumericalSemigroup.Paper10CleanRegion
import NumericalSemigroup.Paper10K4

/-!
# Paper 10: bridge from the clean-region module to the root notation

`Paper10CleanRegion` was developed in the subnamespace
`NumericalSemigroup.Paper10.CleanRegion` with its own copy of the clean
notation.  This module identifies that copy with the coordinator's root
`Paper10` notation and records the clean-region consequences for the
`K = 4` reduction.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5

/-- The clean-region predicate of `Paper10CleanRegion` is exactly the root
`CleanQ4`. -/
lemma cleanRegion_CleanQ4_iff {S : NS} :
    CleanRegion.CleanQ4 S ↔ CleanQ4 S := by
  unfold CleanRegion.CleanQ4 CleanRegion.ConcentratedQ4
    CleanRegion.alphaDelta CleanRegion.betaDelta CleanRegion.tau
    CleanRegion.Delta CleanRegion.minOf CleanRegion.maxOf
    CleanQ4 ConcentratedQ4 alphaDelta betaDelta tau Delta minOf maxOf
  rfl

/-- In the clean region, `α₂ = v = z = ov₃ = ov₄ = 0`. -/
theorem clean_vanishing_root {S : NS} (hC : CleanQ4 S) :
    S.alpha 2 = 0 ∧ v S = 0 ∧ z S = 0 ∧ ov3 S = 0 ∧ ov4 S = 0 :=
  CleanRegion.clean_vanishing (cleanRegion_CleanQ4_iff.mpr hC)

/-- In the clean region, `α₃ = u` and `α₄ = w`. -/
theorem clean_alpha_three_four_root {S : NS} (hC : CleanQ4 S) :
    S.alpha 3 = u S ∧ S.alpha 4 = w S :=
  CleanRegion.clean_alpha_three_four (cleanRegion_CleanQ4_iff.mpr hC)

/-- The sharp Macaulay bounds in the clean region. -/
theorem clean_macaulay_bounds_root {S : NS} (hC : CleanQ4 S) :
    S.alpha 3 ≤ Nat.choose ((Delta S).card + 1) 2 ∧
      S.alpha 4 ≤ Macaulay.macaulayRaise 2 (S.alpha 3) := by
  have h := CleanRegion.clean_macaulay_bounds (cleanRegion_CleanQ4_iff.mpr hC)
  have hD : CleanRegion.Delta S = Delta S := rfl
  rw [hD] at h
  exact h

/-- The `K = 4` numerical input of `Paper10K4` is discharged by the clean
region proposition. -/
theorem cleanNumerics_of_cleanQ4_K4 {S : NS} (hC : CleanQ4 S)
    (hK : (Delta S).card = 4) : K4.CleanNumerics S := by
  have hvan := clean_vanishing_root hC
  have hu := clean_alpha_three_four_root hC
  have hM := clean_macaulay_bounds_root hC
  have hK4 : (Delta S).card + 1 = 5 := by omega
  have hU : u S ≤ 10 := by
    rw [← hu.1]
    have := hM.1
    rw [hK4] at this
    norm_num [Nat.choose] at this
    exact this
  have hW : w S ≤ K4.r2 (u S) := by
    rw [K4.r2_eq hU, Depth4Concentrated.macRaise2_eq_macaulayRaise, ← hu.2, ← hu.1]
    exact hM.2
  exact ⟨hvan.1, hu.1, hu.2, hU, hW⟩

/-! ## Equality of the two symmetric-sumset models

`Paper9.sumSetN A r` (multisets of cardinality `r`) and `Section5.sumExact A r`
(iterated pairwise sums) are the same finite set.  This identifies the root
notation `sumMod`, `twoDeltaMod`, `threeDeltaMod` with the clean-region module's
residue sets. -/

lemma mem_sumSetN_iff_mem_sumExact {A : Finset ℕ} {r x : ℕ} :
    x ∈ Paper9.sumSetN A r ↔ x ∈ Section5.sumExact A r := by
  induction r generalizing x with
  | zero =>
      rw [Paper9.mem_sumSetN_iff, Section5.mem_sumExact_zero]
      constructor
      · rintro ⟨u, -, hc, hs⟩
        have hu : u = 0 := Multiset.card_eq_zero.mp hc
        subst hu
        simp at hs
        exact hs.symm
      · intro hx
        subst hx
        exact ⟨0, by simp, rfl, rfl⟩
  | succ r ih =>
      rw [Section5.mem_sumExact_succ]
      constructor
      · intro hx
        rw [Paper9.mem_sumSetN_iff] at hx
        obtain ⟨u, hu, hc, hs⟩ := hx
        obtain ⟨a, v, rfl, hvcard⟩ := Multiset.card_eq_succ_iff.mp hc
        have hvA : ∀ b ∈ v, b ∈ A :=
          fun b hb => hu b (Multiset.mem_cons_of_mem hb)
        have haA : a ∈ A := hu a (Multiset.mem_cons_self a v)
        refine ⟨v.sum, ?_, a, haA, ?_⟩
        · exact ih.mp (by
            rw [Paper9.mem_sumSetN_iff]
            exact ⟨v, hvA, hvcard, rfl⟩)
        · simp only [Multiset.sum_cons] at hs
          omega
      · rintro ⟨y, hy, a, ha, rfl⟩
        have hyS : y ∈ Paper9.sumSetN A r := ih.mpr hy
        rw [Paper9.mem_sumSetN_iff] at hyS
        obtain ⟨v, hvA, hvcard, rfl⟩ := hyS
        rw [Paper9.mem_sumSetN_iff]
        refine ⟨a ::ₘ v, ?_, ?_, ?_⟩
        · intro b hb
          rcases Multiset.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact hvA b hb
        · simp [hvcard]
        · simp [Multiset.sum_cons, Nat.add_comm]

lemma sumSetN_eq_sumExact (A : Finset ℕ) (r : ℕ) :
    Paper9.sumSetN A r = Section5.sumExact A r := by
  ext x
  exact mem_sumSetN_iff_mem_sumExact

lemma sumMod_root_eq_cleanRegion (m : ℕ) (A : Finset ℕ) (r : ℕ) :
    sumMod m A r = CleanRegion.sumMod m A r := by
  unfold sumMod CleanRegion.sumMod
  rw [sumSetN_eq_sumExact]

/-- The clean third-layer residue set `A₃ = (2Δ mod m) \ ({0} ∪ Δ)`. -/
noncomputable def A3 (S : NS) : Finset ℕ :=
  twoDeltaMod S \ insert 0 (Delta S)

/-- The clean decomposable fourth-layer residue set
`A₄ = (3Δ mod m) \ ({0} ∪ Δ ∪ A₃)`. -/
noncomputable def A4 (S : NS) : Finset ℕ :=
  threeDeltaMod S \ (insert 0 (Delta S) ∪ A3 S)

lemma cleanRegion_A3_eq (S : NS) : CleanRegion.A3 S = A3 S := by
  unfold CleanRegion.A3 CleanRegion.twoDeltaMod CleanRegion.Delta
    A3 twoDeltaMod Delta
  rw [sumMod_root_eq_cleanRegion]

lemma cleanRegion_A4_eq (S : NS) : CleanRegion.A4 S = A4 S := by
  unfold CleanRegion.A4 CleanRegion.threeDeltaMod CleanRegion.Delta
    A4 threeDeltaMod Delta
  rw [cleanRegion_A3_eq, sumMod_root_eq_cleanRegion]

/-- **Paper 10, `prop:cleanregion`** in the root notation: in the clean region
with `K = |Δ| ≥ 2`, `α₂ = 0`, `α₃ = |A₃|`, `α₄ = |A₄|`, and the two sharp
Macaulay bounds hold. -/
theorem prop_cleanregion (S : NS) (hC : CleanQ4 S)
    (hK : 2 ≤ (Delta S).card) :
    S.alpha 2 = 0 ∧
      S.alpha 3 = (A3 S).card ∧
      S.alpha 4 = (A4 S).card ∧
      S.alpha 3 ≤ Nat.choose ((Delta S).card + 1) 2 ∧
      S.alpha 4 ≤ Macaulay.macaulayRaise 2 (S.alpha 3) := by
  have hCR : CleanRegion.CleanQ4 S := cleanRegion_CleanQ4_iff.mpr hC
  have hK' : 2 ≤ (CleanRegion.Delta S).card := hK
  have h := CleanRegion.prop_cleanregion hCR hK'
  refine ⟨h.1, ?_, ?_, h.2.2.2.1, h.2.2.2.2⟩
  · rw [← cleanRegion_A3_eq S]
    exact h.2.1
  · rw [← cleanRegion_A4_eq S]
    exact h.2.2.1

/-- **Paper 10, `cor:cleandefect`** in the root notation. -/
theorem cor_cleandefect (S : NS) (hC : CleanQ4 S)
    (hK : 2 ≤ (Delta S).card) :
    0 ≤ 3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
        (Nat.choose ((Delta S).card + 1) 3 : ℤ) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) ∧
      S.W0 = 3 * ((Delta S).card : ℤ) * (((Delta S).card : ℤ) + 1) +
        (((Delta S).card : ℤ) - 3) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) := by
  have hCR : CleanRegion.CleanQ4 S := cleanRegion_CleanQ4_iff.mpr hC
  have hK' : 2 ≤ (CleanRegion.Delta S).card := hK
  exact CleanRegion.cor_cleandefect hCR hK'

end Paper10
end NumericalSemigroup
