import NumericalSemigroup.Paper10Naive
import NumericalSemigroup.Paper10RegionB
import NumericalSemigroup.Paper9BlockMoments

/-!
# Paper 10: unconditional `prop:naive`

The `K = 4` and `K = 5` refutations are certified in `Paper10Naive`.  The
`K ≥ 7` cases are obtained from the Region-B family (`thm:regionb`) using the
explicit `B₃` multiset moment sets `A_mom (K - 1)` of `Paper9BlockMoments`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

/-- The Region-B family supplies a concentrated near-miss outside the naive
pattern for every `K ≥ 7`. -/
theorem regionBNaiveInput : RegionBNaiveInput := by
  intro K hK
  let k := K - 1
  have hk6 : 6 ≤ k := by omega
  let D := Paper9.A_mom_max k
  let w := 3 * D + 1
  let I : RegionB.Input :=
    { A := Paper9.A_mom k
      D := D
      k := k
      w := w
      hk := hk6
      card_A := Paper9.A_mom_card k
      zero_mem := Paper9.A_mom_zero (by omega : 0 < k)
      max_le := fun a ha => Paper9.A_mom_le_max (r := k) ha
      B3 := Paper9.A_mom_isB3 (by omega : 1 ≤ k)
      hw := by unfold w; omega }
  have hK_eq : I.K = K := by
    unfold RegionB.Input.K
    dsimp [I, k]
    omega
  obtain ⟨_, _, _, _, hconc, h1, h2, h3, h4, _, _, _, _, _⟩ := I.thm_regionb
  refine ⟨I.semigroup, hconc, ?_, ?_, ?_, ?_, I.W0_negative⟩
  · rw [h1, hK_eq]
  · exact h2
  · rw [h3, hK_eq]
  · rw [h4, hK_eq]
/-- **Paper 10, `prop:naive`**: the concentrated depth-four near-misses are
not confined to the naive pattern, for every `K = 4`, `K = 5` and `K ≥ 7`. -/
theorem prop_naive :
    NaiveRefutationAt 4 ∧ NaiveRefutationAt 5 ∧
      ∀ K : ℕ, 7 ≤ K → NaiveRefutationAt K :=
  prop_naive_of_regionB regionBNaiveInput

end Paper10
end NumericalSemigroup
