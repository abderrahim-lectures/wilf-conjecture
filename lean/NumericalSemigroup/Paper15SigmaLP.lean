import NumericalSemigroup.Paper15Formal
/-!
# Paper 15: the concentrated level-profile Hilbert--Macaulay LP

For a concentrated profile, a type of length `r` is necessarily the multiset
of `r` ones.  Thus the type-indexed LP from Section 7 has exactly one type per
length.  The predicate below retains its support, type and degree capacities,
level equations, and all-width Macaulay inequalities.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The condensed Hilbert band for the concentrated LP. -/
def concBand (q A : ℕ) (x : ℕ → ℕ → ℚ) (r w : ℕ) : ℚ :=
  if r = 1 then (A : ℚ) else
    ∑ j ∈ Finset.Icc r (min q (r + w - 1)), x r j

/-- Feasibility of the level-profile Hilbert--Macaulay LP for a concentrated
signature.  Here `b j` is `αⱼ-pⱼ` for `2≤j<q` and `α_q` for `j=q`.
The degree cap is written with `n=A+1`, exactly as in the paper. -/
def ConcentratedLPFeasible (q A : ℕ) (b : ℕ → ℚ) : Prop :=
  ∃ x : ℕ → ℕ → ℚ,
    (∀ r j, 0 ≤ x r j) ∧
    (∀ r j, ¬ (2 ≤ r ∧ r ≤ q ∧ r ≤ j ∧ j ≤ min q (2 * r - 1)) → x r j = 0) ∧
    (∀ r ∈ Finset.Icc 2 q,
      (∑ j ∈ Finset.range (q + 1), x r j) ≤ (Nat.choose (A + r - 1) r : ℚ)) ∧
    (∀ r ∈ Finset.Icc 2 q,
      (∑ j ∈ Finset.range (q + 1), x r j) ≤
        (Nat.choose ((A + 1) + r - 2) r : ℚ)) ∧
    (∀ j ∈ Finset.Icc 2 q, (∑ r ∈ Finset.Icc 2 q, x r j) = b j) ∧
    (∀ r ∈ Finset.Icc 2 q, ∀ w ∈ Finset.Icc 1 q,
      (r : ℚ) * concBand q A x r w ≤
        ((A : ℚ) + (r : ℚ) - 1) * concBand q A x (r - 1) w)

lemma sum_level_two {q : ℕ} (hq : 3 ≤ q) (x : ℕ → ℕ → ℚ)
    (hsupp : ∀ r j, ¬ (2 ≤ r ∧ r ≤ q ∧ r ≤ j ∧ j ≤ min q (2 * r - 1)) →
      x r j = 0) :
    (∑ r ∈ Finset.Icc 2 q, x r 2) = x 2 2 := by
  apply Finset.sum_eq_single 2
  · intro r hr hne
    apply hsupp
    intro hs
    have hr' := Finset.mem_Icc.mp hr
    have hrle := hs.2.2.1
    omega
  · intro h
    have : (2 : ℕ) ∈ Finset.Icc 2 q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (h this).elim

lemma sum_level_three {q : ℕ} (hq : 3 ≤ q) (x : ℕ → ℕ → ℚ)
    (hsupp : ∀ r j, ¬ (2 ≤ r ∧ r ≤ q ∧ r ≤ j ∧ j ≤ min q (2 * r - 1)) →
      x r j = 0) :
    (∑ r ∈ Finset.Icc 2 q, x r 3) = x 2 3 + x 3 3 := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 2 q := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_Icc]
    rcases hr with rfl | rfl <;> omega
  have hz : ∀ r ∈ Finset.Icc 2 q, r ∉ ({2, 3} : Finset ℕ) → x r 3 = 0 := by
    intro r hr hrnot
    apply hsupp
    intro hs
    have hr' := Finset.mem_Icc.mp hr
    have hrle := hs.2.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    omega
  rw [← Finset.sum_subset hsub hz]
  simp

lemma degree_two_cap {q A : ℕ} (hq : 3 ≤ q) (x : ℕ → ℕ → ℚ)
    (hsupp : ∀ r j, ¬ (2 ≤ r ∧ r ≤ q ∧ r ≤ j ∧ j ≤ min q (2 * r - 1)) →
      x r j = 0)
    (hcap : (∑ j ∈ Finset.range (q + 1), x 2 j) ≤
      (Nat.choose (A + 2 - 1) 2 : ℚ)) :
    x 2 2 + x 2 3 ≤ (Nat.choose (A + 1) 2 : ℚ) := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.range (q + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl <;> omega
  have hz : ∀ j ∈ Finset.range (q + 1), j ∉ ({2, 3} : Finset ℕ) → x 2 j = 0 := by
    intro j hj hjnot
    apply hsupp
    intro hs
    have hj' := Finset.mem_range.mp hj
    have hjlo := hs.2.2.1
    have hjhi := hs.2.2.2
    have hmin : min q (2 * 2 - 1) = 3 := by omega
    rw [hmin] at hjhi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
    omega
  have hsum : (∑ j ∈ ({2, 3} : Finset ℕ), x 2 j) =
      ∑ j ∈ Finset.range (q + 1), x 2 j := Finset.sum_subset hsub hz
  simp only [Finset.sum_insert (by norm_num : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton] at hsum
  norm_num at hcap ⊢
  rw [hsum]
  exact hcap

/-- General form of Proposition `prop:sigmalp`. -/
theorem sigmalp_of_feasible {q A : ℕ} (hq : 3 ≤ q) (hA : 1 ≤ A)
    (b : ℕ → ℚ) (hfeas : ConcentratedLPFeasible q A b) :
    b 3 ≤ (Nat.choose (A + 1) 2 : ℚ) + (((A : ℚ) + 2) / 3 - 1) * b 2 := by
  rcases hfeas with ⟨x, hnonneg, hsupp, hcap, hdeg, hlevel, hmac⟩
  have h22 := hlevel 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [sum_level_two hq x hsupp] at h22
  have h3 := hlevel 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [sum_level_three hq x hsupp] at h3
  have hc := degree_two_cap hq x hsupp (hcap 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hm := hmac 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmin3 : min q (3 + 1 - 1) = 3 := by omega
  have hmin2 : min q (2 + 1 - 1) = 2 := by omega
  simp [concBand, hmin3, hmin2] at hm
  rw [h22] at hc hm
  rw [← h3]
  nlinarith

/-- Proposition `prop:sigmalp`.  The paper also displays a polynomial
right-hand side; that equality needs the formal-family value `B=A²/4`,
which is made explicit in `sigmalp_rhs_of_B` below. -/
theorem prop_sigmalp {q A B C : ℕ} (hq : q = 5 ∨ q = 6) (hA : 1 ≤ A)
    (b : ℕ → ℚ) (hb2 : b 2 = (B : ℚ)) (hb3 : b 3 = (C : ℚ))
    (hfeas : ConcentratedLPFeasible q A b) :
    (C : ℚ) ≤ (Nat.choose (A + 1) 2 : ℚ) + (((A : ℚ) + 2) / 3 - 1) * (B : ℚ) := by
  have hq3 : 3 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  rw [← hb2, ← hb3]
  exact sigmalp_of_feasible hq3 hA b hfeas

/-- The displayed polynomial right-hand side of `prop:sigmalp`, with the
necessary formal-family substitution `B=A²/4` recorded explicitly. -/
theorem sigmalp_rhs_of_B (A B : ℕ) (hB : (B : ℚ) = (A : ℚ) ^ 2 / 4) :
    (Nat.choose (A + 1) 2 : ℚ) + (((A : ℚ) + 2) / 3 - 1) * (B : ℚ) =
      ((A : ℚ) ^ 3 + 5 * (A : ℚ) ^ 2 + 6 * (A : ℚ)) / 12 := by
  rw [ConcentratedAudit.cast_choose_two, hB]
  push_cast
  ring


/-- The level-count vector of `σ₅(t)` used by the LP. -/
def b5 (t : ℕ) : ℕ → ℚ := fun j =>
  if j = 2 then (B5 t : ℚ) else if j = 3 then (C5 t : ℚ) else
    if j = 4 then (D5 t : ℚ) else if j = 5 then (E5 t : ℚ) else 0

/-- The level-count vector of `σ₆(t)` used by the LP. -/
def b6 (t : ℕ) : ℕ → ℚ := fun j =>
  if j = 2 then (B6 t : ℚ) else if j = 3 then (C6 t : ℚ) else
    if j = 4 then (D6 t : ℚ) else if j = 5 then (F6 t : ℚ) else
    if j = 6 then (E6 t : ℚ) else 0

lemma B5_value (t : ℕ) : (B5 t : ℚ) = (A5 t : ℚ) ^ 2 / 4 := by
  unfold A5 B5
  push_cast
  ring

lemma B6_value (t : ℕ) : (B6 t : ℚ) = (A6 t : ℚ) ^ 2 / 4 := by
  unfold A6 B6
  push_cast
  ring

lemma sigma5_lp_violation (t : ℕ) (ht : 1 ≤ t) :
    ¬ (C5 t : ℚ) ≤
      (Nat.choose (A5 t + 1) 2 : ℚ) + (((A5 t : ℚ) + 2) / 3 - 1) * (B5 t : ℚ) := by
  have hA : (600 : ℚ) ≤ (A5 t : ℚ) := by
    have htQ : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    unfold A5
    push_cast
    linarith
  have hdiff : (C5 t : ℚ) -
      ((Nat.choose (A5 t + 1) 2 : ℚ) + (((A5 t : ℚ) + 2) / 3 - 1) * (B5 t : ℚ)) =
      (A5 t : ℚ) * ((A5 t : ℚ) - 6) * ((A5 t : ℚ) + 1) / 12 := by
    rw [sigmalp_rhs_of_B (A5 t) (B5 t) (B5_value t)]
    unfold C5 A5
    push_cast
    ring
  have hpos : 0 < (C5 t : ℚ) -
      ((Nat.choose (A5 t + 1) 2 : ℚ) + (((A5 t : ℚ) + 2) / 3 - 1) * (B5 t : ℚ)) := by
    rw [hdiff]
    have hA0 : (0 : ℚ) < (A5 t : ℚ) := by linarith
    have hA6 : (0 : ℚ) < (A5 t : ℚ) - 6 := by linarith
    positivity
  linarith

lemma sigma6_lp_violation (t : ℕ) (ht : 1 ≤ t) :
    ¬ (C6 t : ℚ) ≤
      (Nat.choose (A6 t + 1) 2 : ℚ) + (((A6 t : ℚ) + 2) / 3 - 1) * (B6 t : ℚ) := by
  have hA : (3600 : ℚ) ≤ (A6 t : ℚ) := by
    have htQ : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    unfold A6
    push_cast
    linarith
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hdiff : (C6 t : ℚ) -
      ((Nat.choose (A6 t + 1) 2 : ℚ) + (((A6 t : ℚ) + 2) / 3 - 1) * (B6 t : ℚ)) =
      (A6 t : ℚ) * ((A6 t : ℚ) ^ 2 / 12 - 32 * (A6 t : ℚ) / 75 - 1 / 2) := by
    rw [sigmalp_rhs_of_B (A6 t) (B6 t) (B6_value t), hC]
    unfold A6
    push_cast
    ring
  have hpos : 0 < (C6 t : ℚ) -
      ((Nat.choose (A6 t + 1) 2 : ℚ) + (((A6 t : ℚ) + 2) / 3 - 1) * (B6 t : ℚ)) := by
    rw [hdiff]
    have hA0 : (0 : ℚ) < (A6 t : ℚ) := by linarith
    have hquad : 0 < (A6 t : ℚ) ^ 2 / 12 - 32 * (A6 t : ℚ) / 75 - 1 / 2 := by
      nlinarith [sq_nonneg ((A6 t : ℚ) - 6)]
    exact mul_pos hA0 hquad
  linarith

lemma sigma5_not_lp_feasible (t : ℕ) (ht : 1 ≤ t) :
    ¬ ConcentratedLPFeasible 5 (A5 t) (b5 t) := by
  intro hf
  have h := sigmalp_of_feasible (q := 5) (A := A5 t) (by norm_num)
    (by unfold A5; omega) (b5 t) hf
  change (C5 t : ℚ) ≤
    (Nat.choose (A5 t + 1) 2 : ℚ) + (((A5 t : ℚ) + 2) / 3 - 1) * (B5 t : ℚ) at h
  exact sigma5_lp_violation t ht h

lemma sigma6_not_lp_feasible (t : ℕ) (ht : 1 ≤ t) :
    ¬ ConcentratedLPFeasible 6 (A6 t) (b6 t) := by
  intro hf
  have h := sigmalp_of_feasible (q := 6) (A := A6 t) (by norm_num)
    (by unfold A6; omega) (b6 t) hf
  change (C6 t : ℚ) ≤
    (Nat.choose (A6 t + 1) 2 : ℚ) + (((A6 t : ℚ) + 2) / 3 - 1) * (B6 t : ℚ) at h
  exact sigma6_lp_violation t ht h

/-- Proposition `prop:sigmalpexclude`: neither formal family is feasible for
its level-profile Hilbert--Macaulay linear program. -/
theorem prop_sigmalpexclude (t : ℕ) (ht : 1 ≤ t) :
    ¬ ConcentratedLPFeasible 5 (A5 t) (b5 t) ∧
    ¬ ConcentratedLPFeasible 6 (A6 t) (b6 t) :=
  ⟨sigma5_not_lp_feasible t ht, sigma6_not_lp_feasible t ht⟩

end
end Paper15
end NumericalSemigroup
