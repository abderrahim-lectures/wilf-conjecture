import NumericalSemigroup.Basic
import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.FinalConditional
import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.Q5Bands
import NumericalSemigroup.GeneralQ4Assembly

/-!
# Final theorem package: exact forms of the remaining completion hypothesis

This file assembles the final conditional form of Wilf's inequality on the
axioms-first `AddSubmonoid ℕ` / TauCeti base and audits the hypothesis.

Main points:

* `completionInequality_iff_wilf` shows that the remaining hypothesis
  `GeneralQ4Reductions.CompletionInequality` is *equivalent* to Wilf's
  conjecture `∀ S, IsNumericalSemigroup S → 0 ≤ W S`: the reduction is
  lossless, no true hypothesis is hidden.
* `wilf_nonneg_iff_completion_NS`, `wilf_nonneg_iff_deficit_NS`,
  `wilf_nonneg_iff_ellW0_NS` give intrinsic, pointwise equivalent forms of
  the completion inequality on the project `NS` base:
  - `W₀ < 0 → -W₀ ≤ p_q (|L| - q)` (completion/top-layer form),
  - `n |L| < c → |L| p_q ≥ c - n |L|` (deficit form),
  - `|L| W₀ ≥ (|L| - q)(n |L| - c)` (the `|L| W₀` form of `wilf-completion.md`).
* `final_wilf_conditional` and `final_wilf_conditional_explicit` restate the
  single final theorem with the hypothesis either named or displayed.
* `completionInequality_of_key_lemma_and_threshold` records the logical
  relation to the `Phi_q(n)` Key Lemma: the Key Lemma + threshold implies
  completion pointwise; since the Key Lemma is false in the range
  `q ≥ 8, 3 ≤ n < q` (`KeyLemmaRangeWitness`), the completion hypothesis is
  the honest residual input.
-/

namespace NumericalSemigroup
namespace FinalPackage

open Section5

/-! ## The trivial semigroup `⊤` -/

lemma q_top : TauCetiPath.q (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.q TauCetiPath.conductor TauCetiPath.mult
  rw [AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalMultiplicity_top]

lemma rho_top : TauCetiPath.rho (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.rho
  rw [q_top]
  simp

lemma L_top : TauCetiPath.L (⊤ : AddSubmonoid ℕ) = ∅ := by
  unfold TauCetiPath.L TauCetiPath.conductor
  rw [AddSubmonoid.numericalConductor_top]
  simp

lemma Pleft_top : TauCetiPath.Pleft (⊤ : AddSubmonoid ℕ) = ∅ := by
  unfold TauCetiPath.Pleft TauCetiPath.primitives TauCetiPath.conductor TauCetiPath.mult
  rw [AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalMultiplicity_top]
  simp

lemma W0_top : TauCetiPath.W0 (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.W0
  rw [Pleft_top, L_top, q_top, rho_top]
  simp

lemma W_top : TauCetiPath.W (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.W
  rw [L_top]
  unfold TauCetiPath.conductor
  rw [AddSubmonoid.numericalConductor_top]
  simp

/-! ## Algebraic identities on the project `NS` base -/

/-- `W₀ = n |L| - c + q p_q`. -/
lemma W0_eq_nL_sub_c_add_qp (S : NS) :
    S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) +
      (S.q : ℤ) * (S.p S.q : ℤ) := by
  have hmZ : (S.mult : ℤ) = (S.p S.q : ℤ) + (S.dq : ℤ) := by
    exact_mod_cast (S.p_q_add_dq).symm
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  unfold NS.W0
  have hd : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by linarith
  have hr : (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.conductor : ℤ) := by linarith
  rw [hd, hr]
  ring

/-- `W = p_q |L| - (c - n |L|)`. -/
lemma W_eq_pqL_sub_deficit (S : NS) :
    S.W = (S.p S.q : ℤ) * (S.L.card : ℤ) -
      ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) := by
  have h := S.wilf_eq_pq_add_W0
  have h0 := W0_eq_nL_sub_c_add_qp S
  rw [h, h0]
  ring

/-- `q W = |L| W₀ - (|L| - q)(n |L| - c)`. -/
lemma q_mul_W_eq (S : NS) :
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  rw [W_eq_pqL_sub_deficit, W0_eq_nL_sub_c_add_qp]
  ring

/-! ## Pointwise equivalent forms of the completion inequality -/

/-- Pointwise completion form: `W ≥ 0` iff `W₀ < 0` forces
`-W₀ ≤ p_q (|L| - q)`. -/
theorem wilf_nonneg_iff_completion_NS (S : NS) :
    0 ≤ S.W ↔
      (S.W0 < 0 →
        -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ))) := by
  constructor
  · intro hW hneg
    have h := S.wilf_eq_pq_add_W0
    linarith
  · intro h
    by_cases hneg : S.W0 < 0
    · have h1 := h hneg
      have h2 := S.wilf_eq_pq_add_W0
      linarith
    · have hW0 : 0 ≤ S.W0 := le_of_not_gt hneg
      have hL : S.q ≤ S.L.card := FinalConditional.L_card_ge_q S
      have hd : (0 : ℤ) ≤ (S.L.card : ℤ) - (S.q : ℤ) := by
        have : (S.q : ℤ) ≤ (S.L.card : ℤ) := by exact_mod_cast hL
        linarith
      have hp : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
      have hprod : (0 : ℤ) ≤
          (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
        mul_nonneg hp hd
      have h2 := S.wilf_eq_pq_add_W0
      linarith

/-- Pointwise deficit form: `W ≥ 0` iff `n |L| < c` forces
`|L| p_q ≥ c - n |L|`. -/
theorem wilf_nonneg_iff_deficit_NS (S : NS) :
    0 ≤ S.W ↔
      ((S.Pleft.card : ℤ) * (S.L.card : ℤ) < (S.conductor : ℤ) →
        (S.L.card : ℤ) * (S.p S.q : ℤ) ≥
          (S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) := by
  rw [W_eq_pqL_sub_deficit]
  constructor
  · intro hW hlt
    linarith
  · intro h
    by_cases hlt : (S.Pleft.card : ℤ) * (S.L.card : ℤ) < (S.conductor : ℤ)
    · have := h hlt
      linarith
    · have hge : (S.conductor : ℤ) ≤ (S.Pleft.card : ℤ) * (S.L.card : ℤ) :=
        le_of_not_gt hlt
      have hp : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
      have hLnonneg : (0 : ℤ) ≤ (S.L.card : ℤ) := by positivity
      have hprod : (0 : ℤ) ≤ (S.p S.q : ℤ) * (S.L.card : ℤ) :=
        mul_nonneg hp hLnonneg
      linarith

/-- Pointwise `|L| W₀` form: `W ≥ 0` iff
`|L| W₀ ≥ (|L| - q)(n |L| - c)`. -/
theorem wilf_nonneg_iff_ellW0_NS (S : NS) :
    0 ≤ S.W ↔
      (S.L.card : ℤ) * S.W0 ≥
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have hqpos : (0 : ℤ) < (S.q : ℤ) := by
    exact_mod_cast S.q_pos
  have hmult : (0 : ℤ) ≤ (S.q : ℤ) * S.W ↔ 0 ≤ S.W := by
    constructor
    · intro h
      by_contra hneg
      have hlt : S.W < 0 := lt_of_not_ge hneg
      nlinarith
    · intro h
      exact mul_nonneg (le_of_lt hqpos) h
  rw [← hmult, q_mul_W_eq S]
  constructor <;> intro h <;> linarith

/-! ## Global equivalences on the TauCeti base -/

/-- **Losslessness of the reduction**: the completion inequality is
equivalent to Wilf's conjecture. -/
theorem completionInequality_iff_wilf :
    GeneralQ4Reductions.CompletionInequality ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ TauCetiPath.W S := by
  constructor
  · exact GeneralQ4Reductions.wilf_nonneg_of_completion
  · intro hwall S hS hW0lt
    by_cases htop : S = ⊤
    · subst htop
      rw [W0_top] at hW0lt
      exact absurd hW0lt (lt_irrefl 0)
    · have hW := hwall S hS
      have hdecomp := GeneralQ4Reductions.wilf_eq_pq_add_W0_tauCeti S hS htop
      rw [hdecomp] at hW
      linarith

/-- Pointwise deficit form on the TauCeti base. -/
theorem tauCeti_wilf_iff_deficit (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ TauCetiPath.W S ↔
      (((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ) <
          (TauCetiPath.conductor S : ℤ) →
        ((TauCetiPath.L S).card : ℤ) *
            ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) ≥
          (TauCetiPath.conductor S : ℤ) -
            ((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ)) := by
  by_cases htop : S = ⊤
  · subst htop
    have hc : TauCetiPath.conductor (⊤ : AddSubmonoid ℕ) = 0 :=
      AddSubmonoid.numericalConductor_top
    constructor
    · intro _ hlt
      rw [hc] at hlt
      exact absurd hlt (not_lt.mpr (by positivity))
    · intro _
      rw [W_top]
  · let T := TauCetiPath.toNS S hS htop
    have hW : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hP : T.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS htop
    have hL : T.L = TauCetiPath.L S := by
      rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hC : T.conductor = TauCetiPath.conductor S := by
      rw [← NS.conductor_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hq : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
    have hp : T.p T.q = (TauCetiPath.Plevel S (TauCetiPath.q S)).card := by
      rw [hq]
      unfold NS.p
      rw [← NS.Plevel_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rw [← hW, wilf_nonneg_iff_deficit_NS T]
    rw [hP, hL, hC, hp]

/-- Pointwise `|L| W₀` form on the TauCeti base. -/
theorem tauCeti_wilf_iff_ellW0 (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ TauCetiPath.W S ↔
      ((TauCetiPath.L S).card : ℤ) * TauCetiPath.W0 S ≥
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) *
          (((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ) -
            (TauCetiPath.conductor S : ℤ)) := by
  by_cases htop : S = ⊤
  · subst htop
    constructor
    · intro _
      rw [L_top, W0_top, q_top]
      norm_num
    · intro _
      rw [W_top]
  · let T := TauCetiPath.toNS S hS htop
    have hW : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hP : T.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS htop
    have hL : T.L = TauCetiPath.L S := by
      rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hC : T.conductor = TauCetiPath.conductor S := by
      rw [← NS.conductor_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hq : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
    have hW0 : T.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS htop
    rw [← hW, wilf_nonneg_iff_ellW0_NS T]
    rw [hP, hL, hC, hq, hW0]

/-- The final theorem with the completion hypothesis displayed explicitly
(no auxiliary definition). -/
theorem final_wilf_conditional_explicit
    (hcomp : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
      TauCetiPath.W0 S < 0 →
      -(TauCetiPath.W0 S) ≤
        ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) *
          (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)))
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ TauCetiPath.W S :=
  GeneralQ4Reductions.wilf_nonneg_of_completion hcomp S hS

/-- The final theorem from the named completion inequality. -/
theorem final_wilf_conditional
    (hcomp : GeneralQ4Reductions.CompletionInequality)
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ TauCetiPath.W S :=
  GeneralQ4Reductions.wilf_nonneg_of_completion hcomp S hS

/-- The final theorem as a `∀`-statement. -/
theorem final_wilf_conditional_forall
    (hcomp : GeneralQ4Reductions.CompletionInequality) :
    ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ TauCetiPath.W S :=
  GeneralQ4Reductions.wilf_nonneg_of_completion hcomp

/-- Deficit form of the completion inequality on the TauCeti base. -/
def CompletionInequalityDeficit : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    ((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ) <
        (TauCetiPath.conductor S : ℤ) →
      ((TauCetiPath.L S).card : ℤ) *
          ((TauCetiPath.Plevel S (TauCetiPath.q S)).card : ℤ) ≥
        (TauCetiPath.conductor S : ℤ) -
          ((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ)

/-- Completion in deficit form is also equivalent to Wilf. -/
theorem completionInequalityDeficit_iff_wilf :
    CompletionInequalityDeficit ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ TauCetiPath.W S := by
  constructor
  · intro hdef S hS
    exact (tauCeti_wilf_iff_deficit S hS).2 (hdef S hS)
  · intro hwall S hS hlt
    exact (tauCeti_wilf_iff_deficit S hS).1 (hwall S hS) hlt

/-- `|L| W₀` form of the completion inequality on the TauCeti base. -/
def CompletionInequalityEllW0 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    ((TauCetiPath.L S).card : ℤ) * TauCetiPath.W0 S ≥
      (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) *
        (((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ) -
          (TauCetiPath.conductor S : ℤ))

/-- Completion in `|L| W₀` form is also equivalent to Wilf. -/
theorem completionInequalityEllW0_iff_wilf :
    CompletionInequalityEllW0 ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ TauCetiPath.W S := by
  constructor
  · intro hdef S hS
    exact (tauCeti_wilf_iff_ellW0 S hS).2 (hdef S hS)
  · intro hwall S hS
    exact (tauCeti_wilf_iff_ellW0 S hS).1 (hwall S hS)

/-- The completion inequality is equivalent to its `NS`-base pointwise form. -/
theorem completionInequality_iff_NS :
    GeneralQ4Reductions.CompletionInequality ↔
      ∀ S : NS, S.W0 < 0 →
        -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  constructor
  · intro h S hneg
    have hS := S.isNumericalSemigroup_toAddSubmonoid
    have hW0 : TauCetiPath.W0 S.toAddSubmonoid = S.W0 := NS.W0_toAddSubmonoid S
    have hres := h S.toAddSubmonoid hS (by rwa [hW0])
    rw [hW0, NS.q_toAddSubmonoid, NS.Plevel_toAddSubmonoid S (S.q),
      NS.L_toAddSubmonoid S] at hres
    exact hres
  · intro h S hS hneg
    by_cases htop : S = ⊤
    · subst htop
      rw [W0_top] at hneg
      exact absurd hneg (lt_irrefl 0)
    · let T := TauCetiPath.toNS S hS htop
      have hW0 : T.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS htop
      have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
      have hLT : T.L = TauCetiPath.L S := by
        rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      have hpT : T.p T.q = (TauCetiPath.Plevel S (TauCetiPath.q S)).card := by
        rw [hqT]
        unfold NS.p
        rw [← NS.Plevel_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      have hnegT : T.W0 < 0 := by rwa [hW0]
      have hres := h T hnegT
      rw [hW0, hpT, hLT, hqT] at hres
      exact hres

/-- The completion inequality is equivalent to its `NS`-base deficit form. -/
theorem completionInequality_iff_NS_deficit :
    GeneralQ4Reductions.CompletionInequality ↔
      ∀ S : NS, ((S.Pleft.card : ℤ) * (S.L.card : ℤ) < (S.conductor : ℤ) →
        (S.L.card : ℤ) * (S.p S.q : ℤ) ≥
          (S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) := by
  rw [completionInequality_iff_NS]
  constructor
  · intro h S
    exact (wilf_nonneg_iff_deficit_NS S).1 ((wilf_nonneg_iff_completion_NS S).2 (h S))
  · intro h S hneg
    exact (wilf_nonneg_iff_completion_NS S).1 ((wilf_nonneg_iff_deficit_NS S).2 (h S)) hneg

/-! ## Relation to the `Phi_q(n)` Key Lemma and threshold -/

/-- The concentrated Key Lemma + threshold at a single `NS` implies the
pointwise completion inequality there. -/
theorem completion_NS_of_key_lemma_and_threshold (S : NS)
    (hkey : FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ))
    (hthresh : (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≥
      -FinalConditional.Phi S.q S.Pleft.card) :
    S.W0 < 0 →
      -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  intro _
  have hW : 0 ≤ S.W := by
    have h := S.wilf_eq_pq_add_W0
    have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    linarith
  have hdecomp := S.wilf_eq_pq_add_W0
  linarith

/-- Pointwise Key Lemma + threshold implies the pointwise completion
inequality on `NS`. -/
theorem completionInequality_of_key_lemma_and_threshold_NS
    (h : ∀ S : NS,
      FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) ∧
      (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≥
        -FinalConditional.Phi S.q S.Pleft.card) :
    ∀ S : NS, S.W0 < 0 →
      -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  intro S hneg
  exact completion_NS_of_key_lemma_and_threshold S (h S).1 (h S).2 hneg

/-- **Global `Phi_q` Key Lemma + threshold implies the completion
inequality** on the TauCeti base.  (The hypothesis is false in the range
`q ≥ 8, 3 ≤ n < q`, see `KeyLemmaRangeWitness`; it is recorded here only to
exhibit the logical decomposition of the final theorem.) -/
theorem completionInequality_of_key_lemma_and_threshold
    (hkey : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
      FinalConditional.Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card ≤
        TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ))
    (hthresh : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
      (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
          ((TauCetiPath.L S).card - TauCetiPath.q S : ℤ) ≥
        -FinalConditional.Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card) :
    GeneralQ4Reductions.CompletionInequality := by
  intro S hS hneg
  by_cases htop : S = ⊤
  · subst htop
    rw [W0_top] at hneg
    exact absurd hneg (lt_irrefl 0)
  · let T := TauCetiPath.toNS S hS htop
    have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
    have hP : T.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS htop
    have hW0 : T.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS htop
    have hrho : T.rho = TauCetiPath.rho S := TauCetiPath.rho_toNS S hS htop
    have hL : T.L = TauCetiPath.L S := by
      rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    have hpT : T.p T.q = TauCetiPath.p S (TauCetiPath.q S) := by
      rw [hqT]
      unfold NS.p
      rw [← NS.Plevel_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      rfl
    have hkeyT : FinalConditional.Phi T.q T.Pleft.card ≤ T.W0 - (T.rho : ℤ) := by
      rw [hqT, hP, hW0, hrho]
      exact hkey S hS
    have hthreshT : (T.p T.q : ℤ) * ((T.L.card : ℤ) - (T.q : ℤ)) ≥
        -FinalConditional.Phi T.q T.Pleft.card := by
      rw [hpT, hL, hqT, hP]
      exact hthresh S hS
    have hpT' : T.p T.q = (TauCetiPath.Plevel S (TauCetiPath.q S)).card := hpT
    have hT := completion_NS_of_key_lemma_and_threshold T hkeyT hthreshT
    have hnegT : T.W0 < 0 := by rw [hW0]; exact hneg
    have hres := hT hnegT
    rw [← hW0, ← hpT', ← hL, ← hqT]
    exact hres

/-! ## Restatements of the unconditional verified ranges (for the report) -/

/-- Verified range 1: depth four, all profiles (`W₀ ≥ -C(n,3)`). -/
theorem verified_q4_all_profiles (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 4) :
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S :=
  GeneralQ4Assembly.generalQ4_tauCeti S hS hq

/-- Verified range 2: depth five, concentrated profiles. -/
theorem verified_q5_concentrated (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    TauCetiPath.Depth5ConcentratedStatement S :=
  Q5Bands.depth5_concentrated_statement_tauCeti S hS

/-- Verified range 3: concentrated `n = 2` at all depths `q ≥ 4`. -/
theorem verified_n2_concentrated (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 4 ≤ TauCetiPath.q S)
    (hconc : TauCetiPath.Pleft S = insert (TauCetiPath.mult S) (TauCetiPath.Xlevel S 1))
    (hn : (TauCetiPath.Pleft S).card = 2) :
    (4 : ℤ) - (TauCetiPath.q S : ℤ) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) :=
  N2Assembly.key_lemma_concentrated_n_two_tauCeti S hS hq hconc hn

/-! ## A new unconditional completion class: concentrated `n = 2` with `p_q ≥ 1` -/

/-- For a concentrated `n = 2` semigroup of depth `q ≥ 4`, `|L| ≥ 2q - 1`. -/
theorem concentrated_n_two_L_card_ge (S : NS) (hq : 4 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) (hn : S.Pleft.card = 2) :
    2 * S.q - 1 ≤ S.L.card := by
  have hq2 : 2 ≤ S.q := by omega
  have hL := N2Assembly.L_card_eq_sum_alpha S hq2
  have ha0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have ha1 : S.alpha 1 = 1 := by
    have h1 := N2Assembly.alpha_one_eq S hconc hq2
    rw [h1]
    have hp := Depth5Bands.Pleft_card_eq hconc
    omega
  rw [hL]
  let f : ℕ → ℕ := fun i => (S.q - i) * S.alpha i
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range S.q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  have hnonneg : ∀ x ∈ Finset.range S.q, x ∉ ({0, 1} : Finset ℕ) → 0 ≤ f x := by
    intro x _ _
    exact Nat.zero_le _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub hnonneg
  have h01 : ∑ x ∈ ({0, 1} : Finset ℕ), f x = 2 * S.q - 1 := by
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp [f, ha0, ha1]
    omega
  calc 2 * S.q - 1 = ∑ x ∈ ({0, 1} : Finset ℕ), f x := h01.symm
    _ ≤ ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := hle

/-- **New unconditional class**: a concentrated `n = 2` semigroup with `p_q ≥ 1`
satisfies Wilf's inequality `W ≥ 0` at every depth `q ≥ 4`. -/
theorem concentrated_n_two_pq_pos_W_nonneg (S : NS) (hq : 4 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) (hn : S.Pleft.card = 2)
    (hpq : 1 ≤ S.p S.q) : 0 ≤ S.W := by
  have hkey := N2Assembly.key_lemma_concentrated_n_two S hq hconc hn
  have hL := concentrated_n_two_L_card_ge S hq hconc hn
  have hd : (S.q : ℤ) - 1 ≤ (S.L.card : ℤ) - (S.q : ℤ) := by
    have hL' : (2 * S.q - 1 : ℕ) ≤ S.L.card := hL
    have hq1 : 1 ≤ S.q := by omega
    omega
  have hp : (1 : ℤ) ≤ (S.p S.q : ℤ) := by exact_mod_cast hpq
  have hpnn : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
  have hprod : (S.q : ℤ) - 1 ≤
      (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
    calc (S.q : ℤ) - 1 = 1 * ((S.q : ℤ) - 1) := by ring
      _ ≤ (S.p S.q : ℤ) * ((S.q : ℤ) - 1) := by
          exact mul_le_mul_of_nonneg_right hp (by omega)
      _ ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
          exact mul_le_mul_of_nonneg_left hd hpnn
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have h := S.wilf_eq_pq_add_W0
  linarith

/-- The same class satisfies the pointwise completion inequality. -/
theorem concentrated_n_two_pq_pos_completion_NS (S : NS) (hq : 4 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) (hn : S.Pleft.card = 2)
    (hpq : 1 ≤ S.p S.q) :
    S.W0 < 0 → -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  (wilf_nonneg_iff_completion_NS S).1
    (concentrated_n_two_pq_pos_W_nonneg S hq hconc hn hpq)

/-- TauCeti form of the new unconditional class. -/
theorem concentrated_n_two_pq_pos_W_nonneg_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 4 ≤ TauCetiPath.q S)
    (hconc : TauCetiPath.Pleft S = insert (TauCetiPath.mult S) (TauCetiPath.Xlevel S 1))
    (hn : (TauCetiPath.Pleft S).card = 2) (hpq : 1 ≤ TauCetiPath.p S (TauCetiPath.q S)) :
    0 ≤ TauCetiPath.W S := by
  have hq2 : 2 ≤ TauCetiPath.q S := by omega
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hconcT : T.Pleft = firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hnT : T.Pleft.card = 2 := by
    rw [TauCetiPath.Pleft_toNS, hn]
  have hpqT : 1 ≤ T.p T.q := by
    rw [hqT]
    unfold NS.p
    rw [← NS.Plevel_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    exact hpq
  have hW := concentrated_n_two_pq_pos_W_nonneg T (by rw [hqT]; exact hq) hconcT hnT hpqT
  rwa [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS] at hW

#print axioms concentrated_n_two_L_card_ge
#print axioms concentrated_n_two_pq_pos_W_nonneg
#print axioms concentrated_n_two_pq_pos_completion_NS
#print axioms concentrated_n_two_pq_pos_W_nonneg_tauCeti

#print axioms q_top
#print axioms W0_top
#print axioms W_top
#print axioms W0_eq_nL_sub_c_add_qp
#print axioms W_eq_pqL_sub_deficit
#print axioms q_mul_W_eq
#print axioms wilf_nonneg_iff_completion_NS
#print axioms wilf_nonneg_iff_deficit_NS
#print axioms wilf_nonneg_iff_ellW0_NS
#print axioms completionInequality_iff_wilf
#print axioms completionInequality_iff_NS
#print axioms completionInequality_iff_NS_deficit
#print axioms tauCeti_wilf_iff_deficit
#print axioms tauCeti_wilf_iff_ellW0
#print axioms final_wilf_conditional_explicit
#print axioms final_wilf_conditional
#print axioms final_wilf_conditional_forall
#print axioms completionInequalityDeficit_iff_wilf
#print axioms completionInequalityEllW0_iff_wilf
#print axioms completion_NS_of_key_lemma_and_threshold
#print axioms completionInequality_of_key_lemma_and_threshold_NS
#print axioms completionInequality_of_key_lemma_and_threshold
#print axioms verified_q4_all_profiles
#print axioms verified_q5_concentrated
#print axioms verified_n2_concentrated

end FinalPackage
end NumericalSemigroup
