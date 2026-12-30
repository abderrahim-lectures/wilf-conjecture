import NumericalSemigroup.Paper19Basic

/-!
# The ordered identity (Theorem 10.1 of `results/graph-type.md`)

For any split `A ⊔ B` of the lower pseudo-Frobenius set
`{f ∈ PF(S) : f < max L}` with `|A| = min d s`, `d = t + 1 - e`, `s = t - K`,
we prove the split (ordered) identity
`W = Θ - Σ_{f∈A} λ_S(f) - (d - |A|)|L| + Σ_{f∈B} (|L| - λ_S(f))`.
This is the order-free content of Theorem 10.1; the ordered statement is the
specialisation where `A` consists of the `d` smallest lower pseudo-Frobenius
numbers.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

variable {S : NS}

/-- The lower pseudo-Frobenius set `{f ∈ PF(S) : f < max L}`. -/
noncomputable def lowerPF (S : NS) : Finset ℕ :=
  S.PF.filter (fun f => f < S.maxL)

lemma mem_lowerPF {f : ℕ} : f ∈ S.lowerPF ↔ f ∈ S.PF ∧ f < S.maxL := by
  classical
  unfold lowerPF
  exact Finset.mem_filter

lemma card_lowerPF : S.lowerPF.card = S.slow := rfl

/-- The split/ordered identity of Theorem 10.1. -/
theorem split_identity (d : ℕ) (A : Finset ℕ) (hAsub : A ⊆ S.lowerPF)
    (hAcard : A.card = min d S.slow)
    (hd : S.type + 1 = S.embeddingDim + d) :
    S.W = S.Theta - (∑ f ∈ A, (S.lam f : ℤ))
      - ((d - A.card : ℕ) : ℤ) * (S.L.card : ℤ)
      + ∑ f ∈ S.lowerPF \ A, ((S.L.card : ℤ) - (S.lam f : ℤ)) := by
  classical
  let B := S.lowerPF \ A
  have hBcard : B.card = S.slow - A.card := by
    rw [show B = S.lowerPF \ A from rfl, Finset.card_sdiff_of_subset hAsub, card_lowerPF]
  have hsumB : ∑ f ∈ B, (S.lam f : ℤ) = (∑ f ∈ S.lowerPF, (S.lam f : ℤ)) - ∑ f ∈ A, (S.lam f : ℤ) := by
    have h := Finset.sum_sdiff (s₁ := A) (s₂ := S.lowerPF) (f := fun f => (S.lam f : ℤ)) hAsub
    rw [eq_sub_iff_add_eq]
    simpa [B] using h
  have hsumTail : ∑ f ∈ B, ((S.L.card : ℤ) - (S.lam f : ℤ))
      = (B.card : ℤ) * (S.L.card : ℤ) - ∑ f ∈ B, (S.lam f : ℤ) := by
    rw [Finset.sum_sub_distrib]
    have hconst : ∑ f ∈ B, (S.L.card : ℤ) = (B.card : ℤ) * (S.L.card : ℤ) := by
      rw [Finset.sum_const]
      simp
    rw [hconst]
  have hcoef : ((S.embeddingDim : ℤ) - 1)
      = (S.Ktop : ℤ) + (B.card : ℤ) - ((d - A.card : ℕ) : ℤ) := by
    have hslowZ : (S.type : ℤ) = (S.slow : ℤ) + (S.Ktop : ℤ) := by exact_mod_cast (S.type_eq_slow_add_Ktop)
    have hdZ : (S.type : ℤ) + 1 = (S.embeddingDim : ℤ) + (d : ℤ) := by exact_mod_cast hd
    by_cases hds : d ≤ S.slow
    · have hAeq : A.card = d := by rw [hAcard, min_eq_left hds]
      have hBZ : (B.card : ℤ) = (S.slow : ℤ) - (A.card : ℤ) := by
        rw [hBcard]
        have hAle : A.card ≤ S.slow := by rw [hAeq]; exact hds
        omega
      have hdA : ((d - A.card : ℕ) : ℤ) = 0 := by rw [hAeq]; simp
      rw [hBZ, hdA, hAeq]
      linarith
    · have hsd : S.slow ≤ d := by omega
      have hAeq : A.card = S.slow := by rw [hAcard, min_eq_right hsd]
      have hBZ : (B.card : ℤ) = 0 := by
        rw [hBcard, hAeq]
        exact_mod_cast (Nat.sub_self S.slow)
      have hdA : ((d - A.card : ℕ) : ℤ) = (d : ℤ) - (S.slow : ℤ) := by
        rw [hAeq]
        omega
      rw [hBZ, hdA]
      linarith
  rw [S.W_eq_mul_sub, S.Theta_eq_top]
  rw [show S.PF.filter (fun f => f < S.maxL) = S.lowerPF from rfl]
  rw [show S.lowerPF \ A = B from rfl]
  rw [hsumTail, hsumB]
  rw [hcoef]
  ring


end NS
end NumericalSemigroup
