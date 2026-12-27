import NumericalSemigroup.Paper10Core
import NumericalSemigroup.Depth4Concentrated

set_option maxHeartbeats 4000000

/-!
# Paper 10, K=5: exact arithmetic after the clean-region reduction

This file isolates the general arithmetic in `thm:K5clean`, `cor:K5near`,
and `cor:K5cleanWilf`.  The geometric clean-region consequences are inputs to
`CleanInvariants`; no finite semigroup enumeration is assumed here.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10
namespace K5

open Section5
open Depth4Concentrated

/-- The six exceptional pairs in `cor:K5near`. -/
def NearPair (u w : ℕ) : Prop :=
  (u = 14 ∧ w = 30) ∨
  (u = 15 ∧ w = 31) ∨ (u = 15 ∧ w = 32) ∨
  (u = 15 ∧ w = 33) ∨ (u = 15 ∧ w = 34) ∨
  (u = 15 ∧ w = 35)

/-- The invariants supplied by `prop:cleanregion`, specialized to K=5. -/
def CleanInvariants (S : NS) : Prop :=
  S.q = 4 ∧ S.Pleft.card = 6 ∧ S.alpha 1 = 5 ∧ S.alpha 2 = 0 ∧
    S.alpha 3 = u S ∧ S.alpha 4 = w S

/-- The K=5 conclusion of the general clean-region proposition. -/
def CleanRegionReduction : Prop :=
  ∀ S : NS, CleanQ4 S → S.Pleft.card = 6 →
    CleanInvariants S ∧ u S ≤ 15 ∧
      w S ≤ Macaulay.macaulayRaise 2 (u S)

/-- On u≤15 the second Macaulay raise is at most 35. -/
lemma raise2_le_35 {a : ℕ} (ha : a ≤ 15) : raise2 a ≤ 35 := by
  interval_cases a <;> decide

/-- Exact finite Macaulay-table classification of negative constant terms. -/
lemma nearPair_iff_negative_of_bounds {a b : ℕ}
    (ha : a ≤ 15) (hb : b ≤ raise2 a) :
    (90 + 2 * (a : ℤ) - 4 * (b : ℤ) < 0) ↔ NearPair a b := by
  have hb35 : b ≤ 35 := hb.trans (raise2_le_35 ha)
  interval_cases a <;> interval_cases b <;>
    simp_all [NearPair, raise2, largestC2, largestC2Aux, bc2, bc3]

/-- The six pairs are also exactly the sign classification with rho≥0. -/
theorem near_classification {a b : ℕ} {rho : ℤ}
    (hrho : 0 ≤ rho) (ha : a ≤ 15) (hb : b ≤ raise2 a) :
    90 + 2 * (a : ℤ) - 4 * (b : ℤ) + rho < 0 ↔
      NearPair a b ∧ rho < 4 * (b : ℤ) - 90 - 2 * (a : ℤ) := by
  constructor
  · intro hneg
    have hbase : 90 + 2 * (a : ℤ) - 4 * (b : ℤ) < 0 := by linarith
    have hp := (nearPair_iff_negative_of_bounds ha hb).1 hbase
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hr⟩
    have hbase := (nearPair_iff_negative_of_bounds ha hb).2 hp
    linarith

/-- `thm:K5clean`: the exact clean W0 formula at K=5. -/
theorem W0_eq_clean (S : NS) (h : CleanInvariants S) :
    S.W0 = 90 + 2 * (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) := by
  rcases h with ⟨hq, hn, ha1, ha2, ha3, ha4⟩
  have hs := Paper9.q4_slack S hq
  rw [hn, ha1, ha2, ha3, ha4] at hs
  norm_num at hs
  linarith

/-- The clean K=5 near-miss characterization `cor:K5near`, apart from realization. -/
theorem W0_lt_zero_iff (S : NS) (h : CleanInvariants S)
    (hu : u S ≤ 15) (hw : w S ≤ raise2 (u S)) :
    S.W0 < 0 ↔ NearPair (u S) (w S) ∧
      (S.rho : ℤ) < 4 * (w S : ℤ) - 90 - 2 * (u S : ℤ) := by
  rw [W0_eq_clean S h]
  exact near_classification (by positivity) hu hw

/-- Clean K=5 gives |L|=19+u. -/
lemma L_card_eq (S : NS) (h : CleanInvariants S) :
    S.L.card = 19 + u S := by
  rcases h with ⟨hq, hn, ha1, ha2, ha3, ha4⟩
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have hL := h45.2.1
  rw [hq] at hL
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hL
  rw [h45.2.2, ha1, ha2, ha3] at hL
  omega

/-- Clean K=5 gives d4=6+u+w. -/
lemma dq_eq (S : NS) (h : CleanInvariants S) :
    S.dq = 6 + u S + w S := by
  rcases h with ⟨hq, hn, ha1, ha2, ha3, ha4⟩
  have h45 := Paper9.prop_45 S (by omega : 2 ≤ S.q)
  have hd := h45.1
  rw [hq] at hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hd
  rw [h45.2.2, ha1, ha2, ha3, ha4] at hd
  omega

/-- The expanded Wilf formula W=W0+p4(15+u) in the clean K=5 case. -/
theorem W_eq_expanded (S : NS) (h : CleanInvariants S) :
    S.W = 90 + 2 * (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) +
      (S.p 4 : ℤ) * (15 + (u S : ℤ)) := by
  have hq : S.q = 4 := h.1
  have hW := S.wilf_eq_pq_add_W0
  rw [hq, W0_eq_clean S h] at hW
  have hL := L_card_eq S h
  have hLZ : (S.L.card : ℤ) = 19 + (u S : ℤ) := by exact_mod_cast hL
  rw [hLZ] at hW
  linear_combination hW

/-- For every clean K=5 near-miss with m≥57, Wilf's inequality is strict. -/
theorem W_pos_of_near_of_57_le (S : NS) (h : CleanInvariants S)
    (hp : NearPair (u S) (w S)) (hm : 57 ≤ S.mult) : 0 < S.W := by
  have hq : S.q = 4 := h.1
  have hpq := S.p_q_add_dq
  rw [hq, dq_eq S h] at hpq
  have hpqZ : (S.p 4 : ℤ) + (6 + (u S : ℤ) + (w S : ℤ)) = (S.mult : ℤ) := by
    exact_mod_cast hpq
  have hmZ : (57 : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast hm
  have hrhoZ : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hW := W_eq_expanded S h
  rcases hp with h | h | h | h | h | h
  · rcases h with ⟨hu14, hw30⟩
    norm_num [hu14, hw30] at hW hpqZ ⊢
    omega
  · rcases h with ⟨hu15, hw31⟩
    norm_num [hu15, hw31] at hW hpqZ ⊢
    omega
  · rcases h with ⟨hu15, hw32⟩
    norm_num [hu15, hw32] at hW hpqZ ⊢
    omega
  · rcases h with ⟨hu15, hw33⟩
    norm_num [hu15, hw33] at hW hpqZ ⊢
    omega
  · rcases h with ⟨hu15, hw34⟩
    norm_num [hu15, hw34] at hW hpqZ ⊢
    omega
  · rcases h with ⟨hu15, hw35⟩
    norm_num [hu15, hw35] at hW hpqZ ⊢
    omega

/-- Every clean K=5 semigroup with m≥57 has W>0. -/
theorem W_pos_of_57_le (S : NS) (h : CleanInvariants S)
    (hu : u S ≤ 15) (hw : w S ≤ raise2 (u S))
    (hm : 57 ≤ S.mult) : 0 < S.W := by
  by_cases hneg : S.W0 < 0
  · exact W_pos_of_near_of_57_le S h ((W0_lt_zero_iff S h hu hw).1 hneg).1 hm
  · have hW0 : 0 ≤ S.W0 := le_of_not_gt hneg
    have hW := W_eq_expanded S h
    rw [W0_eq_clean S h] at hW0
    have hpq := S.p_q_add_dq
    rw [h.1, dq_eq S h] at hpq
    have hpqZ : (S.p 4 : ℤ) + (6 + (u S : ℤ) + (w S : ℤ)) =
        (S.mult : ℤ) := by exact_mod_cast hpq
    have hmZ : (57 : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast hm
    have huZ : (u S : ℤ) ≤ 15 := by exact_mod_cast hu
    have hw35 : w S ≤ 35 := hw.trans (raise2_le_35 hu)
    have hwZ : (w S : ℤ) ≤ 35 := by exact_mod_cast hw35
    have hp4 : 0 < (S.p 4 : ℤ) := by omega
    have hprod : 0 < (S.p 4 : ℤ) * (15 + (u S : ℤ)) := by positivity
    linarith

/-- The exact finite small-m input used by the paper's `cor:K5cleanWilf`. -/
def SmallCleanCheck : Prop :=
  ∀ S : NS, CleanQ4 S → CleanInvariants S → S.mult ≤ 56 → 0 ≤ S.W

/-- `cor:K5cleanWilf`, with the finite clean box kept explicit. -/
theorem W_nonneg_of_smallCheck (S : NS) (hclean : CleanQ4 S)
    (h : CleanInvariants S) (hu : u S ≤ 15) (hw : w S ≤ raise2 (u S))
    (hsmall : SmallCleanCheck) : 0 ≤ S.W := by
  by_cases hm : 57 ≤ S.mult
  · exact le_of_lt (W_pos_of_57_le S h hu hw hm)
  · exact hsmall S hclean h (by omega)

end K5
end Paper10
end NumericalSemigroup
