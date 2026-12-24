import NumericalSemigroup.Basic
import NumericalSemigroup.N2General
import NumericalSemigroup.GeneralQ4Reductions

/-!
# Unconditional Wilf and completion for `|L| ≤ q + 1`

If `2 ≤ q(S)` and `|L(S)| ≤ q(S) + 1`, then `|Pleft| ≤ 2` (because
`|Pleft| ≤ |L| - q + 1`).  If `|Pleft| ≤ 1` the shared
`NumericalSemigroup.N2General.n_le_one_W0_nonneg` gives `W₀ ≥ 0`; if
`|Pleft| = 2` the shared general `n = 2` theorem
`NumericalSemigroup.N2General.n2_general_W0_nonneg` gives `W₀ ≥ 0`
(and `n1_W0_eq_rho` gives `W₀ = ρ` for `|Pleft| = 1`).  Hence `W ≥ 0`
and the pointwise completion inequality hold.
-/

namespace NumericalSemigroup
namespace FinalPackage

open Section5

variable {S : NS}

lemma mult_mem_Pleft_of_two_le_q (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft := by
  rw [S.mem_Pleft]
  refine ⟨(S.mem_primitives).2 (GeneralQ4Reductions.mult_isPrimitive S), ?_⟩
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hmul : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right _ hq
  omega

/-- `Pleft` is the disjoint union of `Plevel j`, `1 ≤ j ≤ q-1`. -/
lemma Pleft_eq_biUnion_Plevel (hq : 2 ≤ S.q) :
    S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion (fun j => S.Plevel j) := by
  classical
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprim, hxc⟩
    rcases (S.mem_primitives).1 hxprim with ⟨hxS, hxpos, _⟩
    have hge : S.mult ≤ x := S.mult_le hxS hxpos
    let j := (x + S.rho) / S.mult
    have hjlev : S.inLevel j x := by
      unfold NS.inLevel
      have hdiv := Nat.div_add_mod (x + S.rho) S.mult
      have hmod := Nat.mod_lt (x + S.rho) S.mult_pos
      have h1 : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
        simpa [j, Nat.mul_comm] using hdiv
      have h2 : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      rw [h2]
      constructor <;> omega
    have hj1 : 1 ≤ j := by
      rw [show j = (x + S.rho) / S.mult from rfl, Nat.le_div_iff_mul_le S.mult_pos]
      simp only [one_mul]
      omega
    have hjq : j ≤ S.q - 1 := by
      have hlt : j < S.q := by
        rw [show j = (x + S.rho) / S.mult from rfl, Nat.div_lt_iff_lt_mul S.mult_pos]
        have hc := S.conductor_eq_q_mul_sub_rho
        omega
      omega
    refine ⟨j, Finset.mem_Icc.2 ⟨hj1, hjq⟩, ?_⟩
    rw [S.mem_Plevel]
    exact ⟨hxS, hjlev, hxprim⟩
  · intro hx
    rcases hx with ⟨j, hj, hxP⟩
    rw [Finset.mem_Icc] at hj
    rcases (S.mem_Plevel).1 hxP with ⟨hxS, hxlev, hxprim⟩
    refine (S.mem_Pleft).2 ⟨hxprim, ?_⟩
    unfold NS.inLevel at hxlev
    have hc := S.conductor_eq_q_mul_sub_rho
    have hle : (j + 1) * S.mult ≤ S.q * S.mult :=
      Nat.mul_le_mul_right _ (by omega)
    have hsub : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
      Nat.sub_le_sub_right hle S.rho
    omega

lemma Pleft_card_le_one_add_sum_alpha (hq : 2 ≤ S.q) :
    S.Pleft.card ≤ 1 + ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i := by
  classical
  have hP := Pleft_eq_biUnion_Plevel (S := S) hq
  have hcard_le : S.Pleft.card ≤
      ∑ j ∈ Finset.Icc 1 (S.q - 1), (S.Plevel j).card := by
    rw [hP]
    exact Finset.card_biUnion_le
  have hterm : ∀ j ∈ Finset.Icc 1 (S.q - 1),
      (S.Plevel j).card ≤ (if j = 1 then 1 else 0) + S.alpha j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hj1 : j = 1
    · subst hj1
      rw [if_pos rfl]
      have hp := GeneralQ4Reductions.Plevel_one_card_eq_Xlevel_one_add_one S
      have hα : S.alpha 1 = (S.Xlevel 1).card := by
        unfold NS.alpha
        rw [if_pos (by omega)]
      omega
    · rw [if_neg hj1]
      have hj2 : 2 ≤ j := by omega
      have hα : S.alpha j = (S.Xlevel j).card := by
        unfold NS.alpha
        rw [if_pos (by omega)]
      rw [hα]
      simpa using Finset.card_le_card (GeneralQ4Reductions.Plevel_subset_Xlevel_of_two_le S hj2)
  have hsum_le := Finset.sum_le_sum hterm
  have hsingle : ∑ j ∈ Finset.Icc 1 (S.q - 1), (if j = 1 then (1 : ℕ) else 0) = 1 := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 (S.q - 1) := Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j hj hjne
      simp [hjne]
    · intro hnot
      exact absurd hmem hnot
  have hsum_rhs : ∑ j ∈ Finset.Icc 1 (S.q - 1),
      ((if j = 1 then (1 : ℕ) else 0) + S.alpha j) =
      1 + ∑ j ∈ Finset.Icc 1 (S.q - 1), S.alpha j := by
    rw [Finset.sum_add_distrib, hsingle]
  omega

/-- `|Pleft| - 1 ≤ |L| - q`. -/
lemma Pleft_card_le_L_sub_q_add_one (hq : 2 ≤ S.q) :
    S.Pleft.card ≤ S.L.card - S.q + 1 := by
  have hP := Pleft_card_le_one_add_sum_alpha (S := S) hq
  have hL := N2Assembly.L_card_eq_sum_alpha S hq
  have hα0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have hsplit : Finset.range S.q = insert 0 (Finset.Icc 1 (S.q - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 1) := by simp
  rw [hsplit, Finset.sum_insert hnotmem] at hL
  have hterm0 : (S.q - 0) * S.alpha 0 = S.q := by simp [hα0]
  rw [hterm0] at hL
  have hsum_le : ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i ≤
      ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : 1 ≤ S.q - i := by omega
    calc S.alpha i = 1 * S.alpha i := (one_mul _).symm
      _ ≤ (S.q - i) * S.alpha i := Nat.mul_le_mul_right _ h1
  omega

/-- **Unconditional `|L| ≤ q + 1` theorem**: `W0 ≥ 0`. -/
theorem W0_nonneg_of_L_card_le_q_add_one (hq : 2 ≤ S.q) (hL : S.L.card ≤ S.q + 1) :
    0 ≤ S.W0 := by
  have hP := Pleft_card_le_L_sub_q_add_one (S := S) hq
  have hPpos : 1 ≤ S.Pleft.card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft_of_two_le_q hq⟩
  have hPle : S.Pleft.card ≤ 2 := by omega
  rcases lt_or_eq_of_le hPle with hlt | heq
  · exact N2General.n_le_one_W0_nonneg S (by omega)
  · exact N2General.n2_general_W0_nonneg S heq

theorem W_nonneg_of_L_card_le_q_add_one (hq : 2 ≤ S.q) (hL : S.L.card ≤ S.q + 1) :
    0 ≤ S.W := by
  have hP := Pleft_card_le_L_sub_q_add_one (S := S) hq
  have hPpos : 1 ≤ S.Pleft.card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft_of_two_le_q hq⟩
  have hPle : S.Pleft.card ≤ 2 := by omega
  rcases lt_or_eq_of_le hPle with hlt | heq
  · exact N2General.n_le_one_W_nonneg S (by omega)
  · exact N2General.n2_general_W_nonneg S heq

theorem completion_of_L_card_le_q_add_one (hq : 2 ≤ S.q) (hL : S.L.card ≤ S.q + 1) :
    S.W0 < 0 → -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  intro hneg
  have h := W0_nonneg_of_L_card_le_q_add_one hq hL
  exact absurd h (not_le.mpr hneg)

#print axioms mult_mem_Pleft_of_two_le_q
#print axioms Pleft_eq_biUnion_Plevel
#print axioms Pleft_card_le_one_add_sum_alpha
#print axioms Pleft_card_le_L_sub_q_add_one
#print axioms W0_nonneg_of_L_card_le_q_add_one
#print axioms W_nonneg_of_L_card_le_q_add_one
#print axioms completion_of_L_card_le_q_add_one

end FinalPackage
end NumericalSemigroup
