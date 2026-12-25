import NumericalSemigroup.Q7SmallModel

/-!
# Weak duality and support-tree leaf extraction for the `q = 7` model
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-- Finite-sum weak duality for a minimisation LP `A x ≤ b`, `x ≥ 0`,
`min cᵀx`, with dual vector `y ≤ 0`, `Aᵀ y ≤ c`. -/
theorem weak_dual_finset {α β : Type*} (V : Finset α) (R : Finset β)
    (A : β → α → ℚ) (b : β → ℚ) (c : α → ℚ) (x : α → ℚ) (y : β → ℚ)
    (hx : ∀ k ∈ V, 0 ≤ x k)
    (hAx : ∀ i ∈ R, ∑ k ∈ V, A i k * x k ≤ b i)
    (hy : ∀ i ∈ R, y i ≤ 0)
    (hAty : ∀ k ∈ V, ∑ i ∈ R, y i * A i k ≤ c k) :
    ∑ i ∈ R, y i * b i ≤ ∑ k ∈ V, c k * x k := by
  calc
    ∑ i ∈ R, y i * b i
        ≤ ∑ i ∈ R, y i * (∑ k ∈ V, A i k * x k) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := mul_le_mul_of_nonpos_left (hAx i hi) (hy i hi)
          simpa [mul_comm, mul_left_comm, mul_assoc] using h
    _ = ∑ k ∈ V, (∑ i ∈ R, y i * A i k) * x k := by
          calc
            ∑ i ∈ R, y i * (∑ k ∈ V, A i k * x k)
                = ∑ i ∈ R, ∑ k ∈ V, (y i * A i k) * x k := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro k hk
                  ring
            _ = ∑ k ∈ V, ∑ i ∈ R, (y i * A i k) * x k := Finset.sum_comm
            _ = ∑ k ∈ V, (∑ i ∈ R, y i * A i k) * x k := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [Finset.sum_mul]
    _ ≤ ∑ k ∈ V, c k * x k := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_right (hAty k hk) (hx k hk)

/-- Compatibility of a binary support assignment with a partial fixed map. -/
def FixedCompatible {p : List Nat} {c : Cell}
    (z : Fin (numPairs p c) → Bool) (f : Fixed p c) : Prop :=
  ∀ k b, f k = some b → z k = b

/-- Following any binary support assignment through a valid branch tree
reaches a valid leaf compatible with that assignment. -/
lemma TreeValid.exists_leaf_compatible {p : List Nat} {c : Cell}
    {f : Fixed p c} {t : CertTree p c} (ht : TreeValid p c f t)
    (z : Fin (numPairs p c) → Bool) (hf : FixedCompatible z f) :
    ∃ (f' : Fixed p c) (y : RowC p c → ℚ),
      LeafValid p c f' y ∧ FixedCompatible z f' := by
  induction t generalizing f with
  | leaf y =>
      exact ⟨f, y, ht, hf⟩
  | branch k t0 t1 =>
      rename_i ih0 ih1
      rcases ht with ⟨hfk, ht0, ht1⟩
      cases hzk : z k
      · have hcomp0 : FixedCompatible z (Function.update f k (some false)) := by
          intro j b hj
          by_cases hjk : j = k
          · subst j
            have hb : b = false := by
              simpa [Function.update_self] using hj
            subst hb
            exact hzk
          · have hfj : f j = some b := by
              simpa [Function.update_of_ne hjk] using hj
            exact hf j b hfj
        exact ih0 ht0 hcomp0
      · have hcomp1 : FixedCompatible z (Function.update f k (some true)) := by
          intro j b hj
          by_cases hjk : j = k
          · subst j
            have hb : b = true := by
              simpa [Function.update_self] using hj
            subst hb
            exact hzk
          · have hfj : f j = some b := by
              simpa [Function.update_of_ne hjk] using hj
            exact hf j b hfj
        exact ih1 ht1 hcomp1

end

end Q7Small
end GeneralProfilesD7
