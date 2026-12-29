import NumericalSemigroup.Paper16DepthTwoGeneral
import NumericalSemigroup.Paper16M4DepthTwoW0
import NumericalSemigroup.Paper16M4Witnesses

open scoped BigOperators
open Finset
open _root_.Paper16

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- **Paper 16, `prop:depth2W0`** for the explicit family `S_{m,b}`. -/
theorem prop_depth2W0 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (_root_.Paper16.familyNS a b ha).W0 =
      if b ≤ a then (a : ℤ) ^ 2 + a - 2 * b else (a : ℤ) * (a - 1) := by
  let S := _root_.Paper16.familyNS a b ha
  change S.W0 = _
  have hS : S = depthTwoNS (a + b) 0 (familyU a) (family_hm (b := b) ha) := rfl
  have hN : 0 < a + b := by omega
  have hNU : a + b ∉ familyU a := by
    simp [familyU]; omega
  have hU : familyU a ⊆ Finset.Icc 1 ((a + b) - 1) := by
    intro u hu
    simp only [familyU, Finset.mem_Icc] at hu ⊢
    omega
  have hw := depthTwo_W0 (a + b) 0 (familyU a) (family_hm (b := b) ha) hN hNU hU
  rw [hS]
  calc
    (depthTwoNS (a + b) 0 (familyU a) (family_hm (b := b) ha)).W0
        = w0Formula (a + b) 0 (familyU a) := hw
    _ = if b ≤ a then (a : ℤ) ^ 2 + a - 2 * b else (a : ℤ) * (a - 1) :=
      _root_.Paper16.family_w0Formula (b := b) ha

/-- **Paper 16, `thm:depth2formulas`** for dictionary semigroups. -/
theorem thm_depth2formulas (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    let S := depthTwoNS N ρ U hm
    muHat (P := QType S) = ((N + ρ + 1 : ℕ) : ℤ) - 2 - (orderedReps N U : ℤ) ∧
    S.W0 = w0Formula N ρ U := by
  intro S
  constructor
  · have h := depthTwo_muHat_QType N ρ U hm hN hNU hU
    simpa [S, muFormula] using h
  · exact depthTwo_W0 N ρ U hm hN hNU hU

/-- **Paper 16, `cor:depth2sum`** for dictionary semigroups. -/
theorem cor_depth2sum (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    let S := depthTwoNS N ρ U hm
    S.W0 + muHat (P := QType S) = 2 * (ρ : ℤ) - defectG N U := by
  intro S
  have hmu := depthTwo_muHat_QType N ρ U hm hN hNU hU
  have hw := depthTwo_W0 N ρ U hm hN hNU hU
  rw [hmu, hw]
  change w0Formula N ρ U + muFormula (N + ρ + 1) N U = _
  exact depthTwo_sum N ρ U

/-- **Paper 16, `cor:depth2nonneg`** for dictionary semigroups. -/
theorem cor_depth2nonneg (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    let S := depthTwoNS N ρ U hm
    (ρ : ℤ) ≤ S.W0 ∧ 0 ≤ S.W0 := by
  intro S
  have hw := depthTwo_W0 N ρ U hm hN hNU hU
  have hge := depthTwo_w0_ge_rho N ρ U
  have hnon := depthTwo_w0_nonneg N ρ U
  rw [hw]
  exact ⟨hge, hnon⟩

/-- **Paper 16, `prop:c1false`**: the depth-two `m=33` witness has
`W_0=4` and `muhat=-5`. -/
theorem prop_c1false :
    ∃ S : NS, S.mult = 33 ∧ S.q = 2 ∧ S.rho = 0 ∧
      S.W0 = 4 ∧ muHat (P := QType S) = -5 ∧ S.W0 + muHat (P := QType S) = -1 := by
  have hUsub : c1U ⊆ Finset.Icc 1 (32 - 1) := by
    intro u hu; simp only [c1U, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hmuMain := depthTwo_muHat_QType 32 0 c1U c1_hm (by norm_num)
    (by decide) hUsub
  have hW0 : c1NS.W0 = 4 := c1NS_spec.2.2.2.2.2.2.2.2.2.2
  have hmu : muHat (P := QType c1NS) = -5 := by
    change muHat (P := QType (depthTwoNS 32 0 c1U c1_hm)) = -5
    rw [hmuMain]
    exact c1false_arithmetic.2.1
  refine ⟨c1NS, c1NS_spec.1, c1NS_spec.2.2.1, c1NS_spec.2.2.2.1,
    hW0, hmu, ?_⟩
  rw [hW0, hmu]; norm_num

/-- **Paper 16, `prop:c4strongfalse`**: the depth-two `m=31` witness has
`W_0=14` and `muhat=-14`, so `W_0+muhat=0` with `W_0 != 0`. -/
theorem prop_c4strongfalse :
    ∃ S : NS, S.mult = 31 ∧ S.q = 2 ∧ S.rho = 0 ∧
      S.W0 = 14 ∧ muHat (P := QType S) = -14 ∧
      S.W0 + muHat (P := QType S) = 0 ∧ S.W0 ≠ 0 := by
  have hUsub : c4U ⊆ Finset.Icc 1 (30 - 1) := by
    intro u hu; simp only [c4U, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hmuMain := depthTwo_muHat_QType 30 0 c4U c4_hm (by norm_num)
    (by decide) hUsub
  have hW0 : c4NS.W0 = 14 := c4NS_spec.2.2.2.2.2.2.2.2.2.2
  have hmu : muHat (P := QType c4NS) = -14 := by
    change muHat (P := QType (depthTwoNS 30 0 c4U c4_hm)) = -14
    rw [hmuMain]
    exact c4strongfalse_arithmetic.2.1
  refine ⟨c4NS, c4NS_spec.1, c4NS_spec.2.2.1, c4NS_spec.2.2.2.1,
    hW0, hmu, ?_, by norm_num [hW0]⟩
  rw [hW0, hmu]; norm_num

end

end Paper16
end NumericalSemigroup
