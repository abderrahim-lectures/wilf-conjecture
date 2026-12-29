import NumericalSemigroup.Paper13DP
import NumericalSemigroup.Paper11Sparse2
import NumericalSemigroup.Paper7Truncation

/-!
# Paper 13: recalled labels and the sparse range up to depth forty

This module wraps the nine recalled labels of `papers/wilf-sparse-q40.tex`
(`prop:45`, `prop:22`, `thm:depth3`, `lem:deficit`, `lem:B3`, `lem:match`,
`thm:sparse`, `thm:sparse2`, `prop:kliem`) from the existing Paper 7/9/11/31
declarations, and proves `thm:sparse40` and `cor:consequence` conditional on
the explicit finite predicates `FailureTableFiniteCheck` and
`CycleDPFiniteCheck` (and the existing Paper 9 finite check and Kliem input).
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Recalled labels -/

/-- Recalled `prop:45` (Eliahou 2018, Proposition 4.5): the two Apéry-count
identities and `α₀ = 1` (project range `q ≥ 2`). -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 :=
  Paper11.prop_45 S hq

/-- Recalled `prop:22` (Eliahou--Fromentin 2019, Proposition 2.2):
`W = W₀ + p_q(|L| - q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper11.prop_22 S

/-- Recalled `thm:depth3` (Eliahou--Fromentin 2019, Theorem 1.3): `W₀ ≥ 0`
at depth at most three. -/
theorem thm_depth3 (h3 : Paper7.RecQ3W0Nonneg) (S : NS) (hq : S.q ≤ 3) :
    0 ≤ S.W0 :=
  Paper11.prop_depth3 h3 S hq

/-- Recalled `lem:deficit` (Paper 9, Lemma 6.1): the deficit identity and the
two order implications for `w_i + w_j = w_r`. -/
theorem lem_deficit (S : NS) {i j r : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hj1 : 1 ≤ j) (hjm : j < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hwij : Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S r) :
    let eps : ℕ := if S.mult ≤ i + j then 1 else 0
    (0 < Paper9.deficit S i ∧ 0 < Paper9.deficit S j) ∧
    ((Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
        (Paper9.deficit S r : ℤ) =
        (S.q : ℤ) + (eps : ℤ) + (Paper9.deltaBit S r : ℤ) -
          (Paper9.deltaBit S i : ℤ) - (Paper9.deltaBit S j : ℤ) ∧
      ((Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
          (Paper9.deficit S r : ℤ) = (S.q : ℤ) - 1 ∨
        (Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
          (Paper9.deficit S r : ℤ) = (S.q : ℤ) ∨
        (Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
          (Paper9.deficit S r : ℤ) = (S.q : ℤ) + 1)) ∧
    ((eps = 0 → 1 ≤ Paper9.deltaBit S i + Paper9.deltaBit S j →
        Paper9.deltaBit S r = 1) ∧
     (eps = 1 → ¬(Paper9.deltaBit S i = 1 ∧ Paper9.deltaBit S j = 1) →
        Paper9.deltaBit S r = 0)) :=
  Paper11.lem_deficit S hi1 him hj1 hjm hr1 hrm hwij

/-- Recalled `lem:B3` (Paper 9, Lemma 6.2): the uniform elementary deficit
bound and its Wilf lower estimate. -/
theorem lem_B3 (S : NS) (hq : 2 ≤ S.q) :
    sparseDecomposableCard S ≤ B3Value S.q (sparseDelta S) S.mult ∧
      S.W ≥ (S.mult : ℤ) * (sparseDelta S : ℤ) -
        (B3Value S.q (sparseDelta S) S.mult : ℤ) *
          ((S.q : ℤ) + (sparseDelta S : ℤ)) :=
  Paper9.lem_B3 S hq (B3Le_B3Value S.q (sparseDelta S) S.mult)

/-- Recalled `lem:match` (Paper 9, §6): the matching bound and its Wilf
lower estimate. -/
theorem lem_match (S : NS) (hq : 2 ≤ S.q) :
    sparseDecomposableCard S ≤ BmatchValue S.q (sparseDelta S) S.mult ∧
      S.W ≥ (S.mult : ℤ) * (sparseDelta S : ℤ) -
        (BmatchValue S.q (sparseDelta S) S.mult : ℤ) *
          ((S.q : ℤ) + (sparseDelta S : ℤ)) := by
  have hpart : Paper9.IsDeficitPartition S.q (sparseDelta S)
      (Paper9.semigroupDeficitPartition S) :=
    Paper9.semigroupDeficitPartition_isDeficitPartition S hq
  have hlen : (Paper9.semigroupDeficitPartition S).length ≤ S.mult - 2 :=
    Paper9.semigroupDeficitPartition_length_le S
  have hmatch : Paper9.SparseMatchingLe S.q S.mult
      (Paper9.semigroupDeficitPartition S)
      (BmatchValue S.q (sparseDelta S) S.mult) :=
    BmatchLe_BmatchValue S.q (sparseDelta S) S.mult _ hpart hlen
  have hs : sparseDecomposableCard S ≤
      BmatchValue S.q (sparseDelta S) S.mult :=
    Paper9.sparseDecomposableCard_le_matching S hq _ hmatch
  exact ⟨hs, Paper9.W_lower_of_sparseDecomposableCard_le S hs⟩

/-- Recalled `thm:sparse` (Paper 9, Theorem 6.3): `4 ≤ q ≤ 25` and
`|L| ≤ 3q - 1` imply `W ≥ 0`. -/
theorem thm_sparse (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (S : NS) (hq4 : 4 ≤ S.q) (hq25 : S.q ≤ 25)
    (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  Paper9.thm_sparse hcert hK S hq4 hq25 hL

/-- Recalled `thm:sparse2` (Paper 11, Theorem 5.3): `q ≥ 12` and
`|L| ≤ 2q + 11` imply `W ≥ 0` (the project theorem proves `≤ 2q + 12`). -/
theorem thm_sparse2 (hcert9 : Paper9.SparseFiniteCheck)
    (hcert11 : Paper11.Sparse2FiniteCheck) (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) (S : NS) (hq : 12 ≤ S.q)
    (hL : S.L.card ≤ 2 * S.q + 11) : 0 ≤ S.W :=
  Paper11.thm_sparse2 hcert9 hcert11 hK hE S hq (by omega)

/-- Recalled `prop:kliem` (Paper 9, Proposition 2.11): multiplicity at most
`19` implies `W ≥ 0`. -/
theorem prop_kliem (hK : Paper31.RecKliem) (S : NS) (hm : S.mult ≤ 19) :
    0 ≤ S.W :=
  Paper9.prop_kliem hK S hm

/-! ## The sparse range up to depth forty -/

/-- **Theorem `thm:sparse40`.**  Every numerical semigroup with
`4 ≤ q ≤ 40` and `|L| ≤ 3q - 1` satisfies `W ≥ 0`, conditional on the finite
failure-table check, the cycle DP check, the Paper 9 finite check and the
recalled Kliem input. -/
theorem thm_sparse40 (hfailtable : FailureTableFiniteCheck)
    (hdp : CycleDPFiniteCheck) (hcert9 : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem)
    (S : NS) (hq4 : 4 ≤ S.q) (hq40 : S.q ≤ 40)
    (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W := by
  classical
  by_cases hq25 : S.q ≤ 25
  · exact Paper9.thm_sparse hcert9 hK S hq4 hq25 hL
  have hq26 : 26 ≤ S.q := by omega
  by_cases hm19 : S.mult ≤ 19
  · exact Paper9.prop_kliem hK S hm19
  have hm20 : 20 ≤ S.mult := by omega
  by_cases hs0 : sparseDecomposableCard S = 0
  · have hs0' : Paper9.sparseDecomposableCard S = 0 := by
      simpa [sparseDecomposableCard] using hs0
    rw [Paper9.W_eq_sparse_deficit, hs0']
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    positivity
  have hs : 0 < sparseDecomposableCard S := Nat.pos_of_ne_zero hs0
  have hq2 : 2 ≤ S.q := by omega
  have hDeltaPos : 1 ≤ sparseDelta S :=
    Paper9.sparseDelta_pos_of_decomposable S hq2 hs
  have hDeltaUpper : sparseDelta S ≤ 2 * S.q - 1 := by
    have hqL := Paper9.q_le_L_card S
    change S.L.card - S.q ≤ 2 * S.q - 1
    omega
  let lam := Paper9.semigroupDeficitPartition S
  have hpart : Paper9.IsDeficitPartition S.q (sparseDelta S) lam :=
    Paper9.semigroupDeficitPartition_isDeficitPartition S hq2
  have hlen : lam.length ≤ S.mult - 2 :=
    Paper9.semigroupDeficitPartition_length_le S
  have hs_bound : sparseDecomposableCard S ≤
      S.mult * sparseDelta S / (S.q + sparseDelta S) := by
    by_cases hfail : IsFailurePartition S.q S.mult (sparseDelta S) lam
    · exact prop_dp hfailtable.1 hdp S hq26 hq40 hm20 hDeltaPos hDeltaUpper hfail
    · apply Paper9.sparseDecomposableCard_le_matching S hq2
      by_contra hmatch
      apply hfail
      exact ⟨hpart, hlen, hmatch⟩
  exact Paper9.sparseWilf_nonnegative_of_bound S hs_bound
    (Nat.div_mul_le_self (S.mult * sparseDelta S) (S.q + sparseDelta S))

/-- **Corollary `cor:consequence`.**  Every counterexample satisfies `q ≥ 4`
and either `q ≤ 40` with `|L| ≥ 3q`, or `q ≥ 41`. -/
theorem cor_consequence (hfailtable : FailureTableFiniteCheck)
    (hdp : CycleDPFiniteCheck) (hcert9 : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hW : S.W < 0) :
    4 ≤ S.q ∧ ((S.q ≤ 40 ∧ 3 * S.q ≤ S.L.card) ∨ 41 ≤ S.q) := by
  have hq4 : 4 ≤ S.q := Paper7.depth_ge_four_of_W_neg h3 S hW
  refine ⟨hq4, ?_⟩
  by_cases hq40 : S.q ≤ 40
  · left
    refine ⟨hq40, ?_⟩
    by_contra hnot
    have hnonneg : 0 ≤ S.W :=
      thm_sparse40 hfailtable hdp hcert9 hK S hq4 hq40 (by omega)
    omega
  · right
    omega

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

/-- Remark `rem:compare` arithmetic (stated as a lemma, not part of the
coverage contract): for `26 ≤ q ≤ 40` the Paper 11 range `2q+11` lies inside
the new sparse range `3q-1`. -/
lemma rem_compare_arith (q : ℕ) (hq : 26 ≤ q) : 2 * q + 11 ≤ 3 * q - 1 := by
  omega

end Paper13
end NumericalSemigroup
