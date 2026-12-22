import NumericalSemigroup.N2Assembly
import FamilyAlgebra

/-!
# General structural formula for depth-7 support-{1,2} level data

Uses the formalized Eliahou identities
`N2Assembly.L_card_eq_sum_alpha` and `N2Assembly.dq_eq_sum_alpha` to derive
the exact `W0` formula for any depth-7 numerical semigroup whose level
counts are the support-{1,2} pattern
`alpha_0=1, alpha_1=0, alpha_2=b, alpha_3=alpha_4=0,
alpha_5=C(b+1,2), alpha_6=0, alpha_7=C(b+2,3)`.
-/

namespace Support12Cert

open NumericalSemigroup
open scoped BigOperators

lemma L_card_q7_sum (S : NS) (hq : S.q = 7) :
    S.L.card = 7 * S.alpha 0 + 6 * S.alpha 1 + 5 * S.alpha 2 +
      4 * S.alpha 3 + 3 * S.alpha 4 + 2 * S.alpha 5 + 1 * S.alpha 6 := by
  have h := N2Assembly.L_card_eq_sum_alpha S (by omega)
  rw [hq] at h
  rw [h]
  simp [Finset.sum_range_succ]

lemma dq_q7_sum (S : NS) (hq : S.q = 7) :
    S.dq = S.alpha 0 + S.alpha 1 + S.alpha 2 + S.alpha 3 +
      S.alpha 4 + S.alpha 5 + S.alpha 6 + S.alpha 7 := by
  have h := N2Assembly.dq_eq_sum_alpha S (by omega)
  rw [hq] at h
  rw [h]
  simp [Finset.sum_range_succ]

/-- General depth-7 support-{1,2} formula for `W0` in terms of `b`, from
the level counts alone. -/
theorem q7_support12_W0_from_alpha (S : NS) (b : ℕ)
    (hq : S.q = 7) (hrho : S.rho = 0)
    (ha1 : S.alpha 1 = 0) (ha2 : S.alpha 2 = b)
    (ha3 : S.alpha 3 = 0) (ha4 : S.alpha 4 = 0)
    (ha5 : S.alpha 5 = Nat.choose (b + 1) 2)
    (ha6 : S.alpha 6 = 0)
    (ha7 : S.alpha 7 = Nat.choose (b + 2) 3)
    (hn : S.Pleft.card = b + 1) :
    S.W0 = - (Nat.choose (b + 1) 3 : ℤ) := by
  have h0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have hL : S.L.card = b ^ 2 + 6 * b + 7 := by
    rw [L_card_q7_sum S hq, h0, ha1, ha2, ha3, ha4, ha5, ha6]
    have h2 : 2 * Nat.choose (b + 1) 2 = b * (b + 1) := by
      have hsub : b + 1 - 1 = b := by omega
      rw [Nat.choose_two_right, hsub]
      have heven : 2 ∣ (b + 1) * b := by
        rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩; rw [hk]; ring
        · refine ⟨(k + 1) * (2 * k + 1), ?_⟩
          rw [hk]; ring
      rcases heven with ⟨c, hc⟩
      rw [Nat.mul_comm b (b + 1), hc]
      omega
    nlinarith
  have hdq : S.dq = 1 + b + Nat.choose (b + 1) 2 + Nat.choose (b + 2) 3 := by
    rw [dq_q7_sum S hq, h0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    ring
  unfold NS.W0
  rw [hq, hrho, hn, hL, hdq]
  simpa using family_W0_formula b

end Support12Cert
