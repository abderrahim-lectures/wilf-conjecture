import NumericalSemigroup.GeneralQ4Reductions

/-!
# Final conditional Wilf theorem

This file states and proves the final conditional form of Wilf's inequality on
the axioms-first `AddSubmonoid ℕ` / TauCeti base.  The only hypothesis is the
explicit completion inequality: whenever `W₀(S) < 0`,
`-(W₀(S)) ≤ p_q(S) * (|L(S)| - q)`, where `p_q(S) = |Plevel S (q S)|`.
It also records the exact decomposition `W = p_q (|L| - q) + W₀` and the
elementary bound `|L| ≥ q`.

The still-open analytic input in the project is precisely this completion
inequality (equivalently, the top-layer bound needed after the Key Lemma).
-/

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-- On the project `NS` base, `|L| ≥ q`. -/
lemma L_card_ge_q_NS (S : NS) : S.q ≤ S.L.card := by
  classical
  let f : ℕ → ℕ := fun j => j * S.mult
  have hm : 0 < S.mult := S.mult_pos
  have hf : Set.MapsTo f (↑(Finset.range S.q) : Set ℕ) (↑S.L : Set ℕ) := by
    intro j hj
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    simp only [Finset.mem_coe]
    rw [S.mem_L]
    change j * S.mult ∈ S ∧ j * S.mult < S.conductor
    constructor
    · exact S.mul_mult_mem j
    · have hc := S.conductor_eq_q_mul_sub_rho
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      have hle : (j + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult hj
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
  have hinj : Set.InjOn f (↑(Finset.range S.q) : Set ℕ) := by
    intro a ha b hb hab
    dsimp [f] at hab
    exact Nat.eq_of_mul_eq_mul_right hm hab
  have hcard := Finset.card_le_card_of_injOn f hf hinj
  simpa using hcard

/-- On the TauCeti base (for proper numerical semigroups), `|L| ≥ q`. -/
lemma L_card_ge_q_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    TauCetiPath.q S ≤ (TauCetiPath.L S).card := by
  let S' := TauCetiPath.toNS S hS hproper
  have hq : S'.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hL : S'.L = TauCetiPath.L S := by
    rw [← NS.L_toAddSubmonoid S', TauCetiPath.toAddSubmonoid_toNS]
  rw [← hq, ← hL]
  exact L_card_ge_q_NS S'

/-- Exact Wilf decomposition on the TauCeti base:
`W(S) = p_q(S) * (|L(S)| - q) + W₀(S)`. -/
lemma wilf_eq_pq_add_W0_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    TauCetiPath.W S =
      ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) *
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) +
      TauCetiPath.W0 S := by
  let S' := TauCetiPath.toNS S hS hproper
  have h := S'.wilf_eq_pq_add_W0
  have hq : S'.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hp' : S'.p (TauCetiPath.q S) =
      (TauCetiPath.Plevel S (TauCetiPath.q S)).card := by
    unfold NS.p
    rw [← NS.Plevel_toAddSubmonoid S' (TauCetiPath.q S),
      TauCetiPath.toAddSubmonoid_toNS]
  have hL : S'.L = TauCetiPath.L S := by
    rw [← NS.L_toAddSubmonoid S', TauCetiPath.toAddSubmonoid_toNS]
  have hW : S'.W = TauCetiPath.W S := by
    rw [← NS.W_toAddSubmonoid S', TauCetiPath.toAddSubmonoid_toNS]
  have hW0 : S'.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  rw [hq] at h
  rw [hp', hL, hW, hW0] at h
  exact h

/-- The explicit completion inequality. -/
def CompletionInequality : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → TauCetiPath.W0 S < 0 →
    -(TauCetiPath.W0 S) ≤
      ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) *
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ))

/-- **Final conditional theorem.**  Assuming the explicit completion
inequality `CompletionInequality`, Wilf's inequality `W(S) ≥ 0` holds for every
numerical semigroup `S : AddSubmonoid ℕ`. -/
theorem wilf_nonneg_of_completion (hcomp : CompletionInequality) :
    ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ TauCetiPath.W S := by
  intro S hS
  by_cases htop : S = ⊤
  · subst S
    have hmul : (⊤ : AddSubmonoid ℕ) = (⊤ : AddSubmonoid ℕ) := rfl
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · have hW := wilf_eq_pq_add_W0_tauCeti S hS htop
    have hL := L_card_ge_q_tauCeti S hS htop
    have hLZ : (TauCetiPath.q S : ℤ) ≤ ((TauCetiPath.L S).card : ℤ) := by
      exact_mod_cast hL
    by_cases hW0 : 0 ≤ TauCetiPath.W0 S
    · have hpq : (0 : ℤ) ≤
          ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) := by positivity
      have hdiff : (0 : ℤ) ≤
          ((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ) := by linarith
      have hprod : (0 : ℤ) ≤
          ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) *
            (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) :=
        mul_nonneg hpq hdiff
      linarith
    · have hW0neg : TauCetiPath.W0 S < 0 := lt_of_not_ge hW0
      have hc := hcomp S hS hW0neg
      linarith

/-- The same theorem with the completion hypothesis written as an explicit
top-layer bound. -/
theorem wilf_nonneg_conditional :
    CompletionInequality →
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ TauCetiPath.W S :=
  wilf_nonneg_of_completion

end GeneralQ4Reductions
end NumericalSemigroup
