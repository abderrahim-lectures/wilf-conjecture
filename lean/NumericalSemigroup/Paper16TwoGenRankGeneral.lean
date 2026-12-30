import NumericalSemigroup.Paper16TwoGenRank
import NumericalSemigroup.Paper16TwoGen

/-!
# `thm:twogenrank` and the two-generated linear-bound counterexamples

The geometric-Apéry transfer is applied to the unrestricted two-generated
constructor from `Paper16TwoGen`.  Every graph quantity below is evaluated on
the actual numerical semigroup.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The W3 two-generated constructor has the geometric Apéry interface. -/
theorem hasGeometricApery_twoGenNS (a b : ℕ) (ha : 2 ≤ a)
    (hab : a < b) (hcop : Nat.Coprime a b) :
    HasGeometricApery (twoGenNS a b ha hab hcop) a b := by
  -- Convert between the two equivalent existential equation orientations.
  refine ⟨twoGenNS_mult a b ha hab hcop, ?_⟩
  intro x
  rw [mem_twoGenNS_apery_iff a b ha hab hcop]
  constructor
  · rintro ⟨i, hi, hix⟩
    exact ⟨i, hi, hix.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- **Paper 16, `thm:twogenrank`**, for every two-generated semigroup. -/
theorem thm_twogenrank (m b : ℕ) (hm : 3 ≤ m) (hb : m < b)
    (hcop : Nat.Coprime m b) :
    let S := twoGenNS m b (by omega) hb hcop
    S.embeddingDim = 2 ∧ type S = 1 ∧
    S.eliahouEdges.card = (m - 1) ^ 2 / 4 ∧
    S.eliahouVertices.card = m - 2 ∧ S.eliahouComponents = 1 ∧
    graphCycleRank S = ((m - 1) ^ 2 / 4 : ℕ) - (m : ℤ) + 3 := by
  -- Apply the actual-graph transfer to the proved geometric Apéry table.
  intro S
  exact thm_twogenrank_of_geometric_auto
    (hasGeometricApery_twoGenNS m b (by omega) hb hcop) hm (by omega)

/-- Exact loop count for every two-generated semigroup. -/
theorem twoGenNS_eliahouLambda (m b : ℕ) (hm : 3 ≤ m) (hb : m < b)
    (hcop : Nat.Coprime m b) :
    (twoGenNS m b (by omega) hb hcop).eliahouLambda = (m - 1) / 2 := by
  -- Reuse the diagonal-index computation in the transfer module.
  exact eliahouLambda_of_geometric
    (hasGeometricApery_twoGenNS m b (by omega) hb hcop) hm (by omega)

/-- The first three counterexamples in `prop:linearbounds`, using the actual
semigroups `⟨8,9⟩`, `⟨10,11⟩`, and `⟨9,10⟩`. -/
theorem prop_linearbounds_twoGen :
    (8 : ℤ) - (twoGenNS 8 9 (by norm_num) (by norm_num) (by norm_num)).embeddingDim <
      graphCycleRank (twoGenNS 8 9 (by norm_num) (by norm_num) (by norm_num)) ∧
    (10 : ℤ) - (twoGenNS 10 11 (by norm_num) (by norm_num) (by norm_num)).embeddingDim +
      (twoGenNS 10 11 (by norm_num) (by norm_num) (by norm_num)).eliahouLambda <
      graphCycleRank (twoGenNS 10 11 (by norm_num) (by norm_num) (by norm_num)) ∧
    (9 : ℤ) - (twoGenNS 9 10 (by norm_num) (by norm_num) (by norm_num)).embeddingDim +
      type (twoGenNS 9 10 (by norm_num) (by norm_num) (by norm_num)) <
      graphCycleRank (twoGenNS 9 10 (by norm_num) (by norm_num) (by norm_num)) := by
  -- Extract the exact rank, embedding dimension, type, and loop formulas.
  rcases thm_twogenrank 8 9 (by norm_num) (by norm_num) (by norm_num) with
    ⟨he8, ht8, hE8, hV8, hc8, hβ8⟩
  rcases thm_twogenrank 10 11 (by norm_num) (by norm_num) (by norm_num) with
    ⟨he10, ht10, hE10, hV10, hc10, hβ10⟩
  rcases thm_twogenrank 9 10 (by norm_num) (by norm_num) (by norm_num) with
    ⟨he9, ht9, hE9, hV9, hc9, hβ9⟩
  have hlam10 := twoGenNS_eliahouLambda 10 11 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · -- The `m=8` rank is `7`, strictly above `8-2=6`.
    rw [he8, hβ8]
    norm_num
  · -- The `m=10` rank is `13`, strictly above `10-2+4=12`.
    rw [he10, hlam10, hβ10]
    norm_num
  · -- The `m=9` rank is `10`, strictly above `9-2+1=8`.
    rw [he9, ht9, hβ9]
    norm_num

end
end Paper16
end NumericalSemigroup
