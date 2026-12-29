import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-! # Möbius functions of chains (Paper 16, `prop:twogen`) -/

open scoped BigOperators
open Finset

namespace Paper16

/-- On the chain `ℕ`, Möbius values are `1` on the diagonal, `-1` on
covers, and zero elsewhere.  This is the incidence-algebra content of
`prop:twogen`; transport along the Apéry-chain order isomorphism is separate. -/
theorem mu_nat (i j : ℕ) :
    (IncidenceAlgebra.mu ℤ) i j =
      if i = j then 1 else if j = i + 1 then -1 else 0 := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    by_cases hji : j < i
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le (by omega : ¬i ≤ j)]
      simp [show i ≠ j by omega, show j ≠ i + 1 by omega]
    by_cases hij : i = j
    · subst j; simp
    by_cases hj1 : j = i + 1
    · subst j
      rw [if_neg hij, if_pos rfl, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hij]
      have hIco : Finset.Ico i (i + 1) = {i} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hIco]
      simp
    have hgap : i + 2 ≤ j := by omega
    rw [if_neg hij, if_neg hj1, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hij]
    have hdecomp : Finset.Ico i j =
        insert i (insert (i + 1) (Finset.Ico (i + 2) j)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hi_not : i ∉ insert (i + 1) (Finset.Ico (i + 2) j) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hi1_not : i + 1 ∉ Finset.Ico (i + 2) j := by
      simp only [Finset.mem_Ico]
      omega
    have htail : ∑ x ∈ Finset.Ico (i + 2) j, (IncidenceAlgebra.mu ℤ) i x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxj : x < j := (Finset.mem_Ico.mp hx).2
      have hxi : i + 2 ≤ x := (Finset.mem_Ico.mp hx).1
      rw [ih x hxj i]
      simp [show i ≠ x by omega, show x ≠ i + 1 by omega]
    rw [hdecomp, Finset.sum_insert hi_not, Finset.sum_insert hi1_not, htail]
    have hnext := ih (i + 1) (by omega) i
    simp only [if_neg hij, if_pos rfl] at hnext
    rw [hnext]
    simp

/-- A cover in any locally finite partial order has Möbius value `-1`. -/
theorem mu_of_cover {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {a b : α} (hab : a ⋖ b) :
    (IncidenceAlgebra.mu ℤ) a b = -1 := by
  have hne : a ≠ b := ne_of_lt hab.lt
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne]
  have hIco : Finset.Ico a b = {a} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨hax, hxb⟩
      by_contra hxa
      exact hab.2 (lt_of_le_of_ne hax (Ne.symm hxa)) hxb
    · rintro rfl
      exact ⟨le_rfl, hab.lt⟩
  rw [hIco]
  simp

/-- A two-element interval has the expected Möbius sum. -/
example (a b : ℕ) (hab : a < b) (hcover : a ⋖ b) :
    ∑ x ∈ Finset.Icc a b, (IncidenceAlgebra.mu ℤ) a x = 0 := by
  rw [IncidenceAlgebra.sum_Icc_mu_right]
  simp [ne_of_lt hab]

end Paper16
