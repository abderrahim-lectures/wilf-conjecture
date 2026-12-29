import NumericalSemigroup.Paper15Golomb
/-!
# A counterexample to the K4 offset inequality as printed in Paper 15

This is a finite check of the set reported in `REPORT.md`: the argument in
`thm:k4realized` cannot use `d ≤ τ-1` to obtain `3τ-3 ≤ 3d`.
-/

namespace Paper15.Concentrated

/-- The four-element B3 set used in the counterexample. -/
def offsetCounterDelta : Finset ℕ := {1, 2, 5, 14}

/-- All unordered triple sums are distinct on a finite set. -/
def DistinctTripleSums (Δ : Finset ℕ) : Prop :=
  Set.InjOn GeneralK.tripleSum (Δ.sym 3 : Set (Sym ℕ 3))

/-- At `τ=56`, `ρ=0`, the set has distinct pair and triple sums and every
triple sum is below `2τ+ρ=112`, but `3τ-3 > 3 max Δ`. -/
theorem k4_offset_counterexample :
    DistinctPairSums offsetCounterDelta ∧ DistinctTripleSums offsetCounterDelta ∧
      (∀ z ∈ offsetCounterDelta.sym 3, GeneralK.tripleSum z < 2 * 56 + 0) ∧
      ¬ 3 * 56 - 3 ≤ 3 * 14 := by
  refine ⟨?_, ?_, by decide, by norm_num⟩
  · unfold DistinctPairSums
    apply Finset.injOn_of_card_image_eq
    decide
  · unfold DistinctTripleSums
    apply Finset.injOn_of_card_image_eq
    decide

/-- Scaling the counterexample preserves all pair/triple distinctness and the
window, while making the claimed inequality fail by an arbitrary amount. -/
theorem k4_offset_counterexample_scaled (a : ℕ) (ha : 0 < a) :
    let Δ := offsetCounterDelta.image (fun x => a * x)
    let τ := 4 * (14 * a)
    (∀ z ∈ Δ.sym 3, GeneralK.tripleSum z < 2 * τ) ∧
      ¬ 3 * τ - 3 ≤ 3 * (14 * a) := by
  dsimp only
  constructor
  · intro z hz
    rw [Finset.mem_sym_iff] at hz
    have hmax : ∀ x ∈ z, x ≤ 14 * a := by
      intro x hx
      have hx' := hz x hx
      rw [offsetCounterDelta, Finset.mem_image] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      have hyx : y ≤ 14 := by
        have hy' : y = 1 ∨ y = 2 ∨ y = 5 ∨ y = 14 := by
          simpa [offsetCounterDelta] using hy
        omega
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hyx
    have hsum := GeneralK.multiset_sum_le_card_mul (14 * a) (z : Multiset ℕ) hmax
    have hcard : (z : Multiset ℕ).card = 3 := z.2
    rw [hcard] at hsum
    change (z : Multiset ℕ).sum < 2 * (4 * (14 * a))
    change (z : Multiset ℕ).sum ≤ 3 * (14 * a) at hsum
    omega
  · have ha14 : 0 < 14 * a := by positivity
    omega

end Paper15.Concentrated

#print axioms Paper15.Concentrated.k4_offset_counterexample
#print axioms Paper15.Concentrated.k4_offset_counterexample_scaled
