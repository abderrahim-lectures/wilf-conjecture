import NumericalSemigroup.Paper9Core

/-!
# Paper 9, Section `sec:topheavy`: `thm:criterion`

This module packages the exact `p_q`-interval criterion of Paper 9 at the
level of the reduced parameters of a numerical semigroup `S`, together with
the actual-`ρ` characterization and the implication `W(S) < 0 ≤ W(T) →
p_min ≤ p_q ≤ p_max`.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralTruncation

namespace NumericalSemigroup
namespace Paper9

/-- The identities `W(S) = ρ - A(p_q)` and `W(T) = ρ - B(p_q)` in terms of
the reduced parameters `Aparam`, `Bparam`. -/
lemma W_eq_rho_sub_Aparam (S : NS) (hq : 4 ≤ S.q) :
    S.W = (S.rho : ℤ) - Aparam S hq (S.p S.q : ℤ) := by
  rw [W_eq_rho_sub_wilfA S, wilfA_S_eq_Aparam S hq]

/-- The truncated Wilf identity in terms of `Bparam`. -/
lemma W_trunc_eq_rho_sub_Bparam (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).W = (S.rho : ℤ) - Bparam S hq (S.p S.q : ℤ) := by
  rw [W_trunc_eq_rho_sub_truncB S hq, truncB_S_eq_Bparam S hq]

/-- **Theorem `thm:criterion`** (Paper 9, Section `sec:topheavy`): for a
numerical semigroup `S` with `4 ≤ q` and `n = |P ∩ L| ≥ 2`:

1. there exist integers `p_q, ρ` satisfying the admissibility conditions
   `p_min ≤ p_q ≤ p_max`, `0 ≤ ρ ≤ m-1`, `B ≤ ρ ≤ A-1` if and only if the
   integer interval `[p_min, p_max]` is nonempty;
2. for every integer `p_q` in this interval, `ρ = max(0, B)` is admissible;
3. the identities `W(S) = ρ - A`, `W(T) = ρ - B` hold for the actual
   parameters, with the corresponding sign equivalences. -/
theorem thm_criterion (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (pMin S hq ≤ pMax S hq ↔
      ∃ pq rho : ℤ,
        pMin S hq ≤ pq ∧ pq ≤ pMax S hq ∧
        0 ≤ rho ∧ rho ≤ (m0S S : ℤ) + pq - 1 ∧
        Bparam S hq pq ≤ rho ∧ rho ≤ Aparam S hq pq - 1) ∧
    (∀ pq : ℤ, pMin S hq ≤ pq → pq ≤ pMax S hq →
      0 ≤ max 0 (Bparam S hq pq) ∧
      max 0 (Bparam S hq pq) ≤ Aparam S hq pq - 1 ∧
      max 0 (Bparam S hq pq) ≤ (m0S S : ℤ) + pq - 1) ∧
    (S.W = (S.rho : ℤ) - Aparam S hq (S.p S.q : ℤ) ∧
      (truncNS S hq).W = (S.rho : ℤ) - Bparam S hq (S.p S.q : ℤ) ∧
      (S.W < 0 ↔ (S.rho : ℤ) < Aparam S hq (S.p S.q : ℤ)) ∧
      (0 ≤ (truncNS S hq).W ↔ Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ))) := by
  have hcrit := criterion_S_iff S hq hn
  have hW := W_eq_rho_sub_Aparam S hq
  have hWT := W_trunc_eq_rho_sub_Bparam S hq
  have hq2 : 2 ≤ S.q := by omega
  have hHn : n S ≤ H S := Paper7.H_ge_n S hq2
  have hH2 : 2 ≤ H S := le_trans hn hHn
  have hH2Z : (2 : ℤ) ≤ (H S : ℤ) := by exact_mod_cast hH2
  have hδ0 : (0 : ℤ) ≤ (delta S hq : ℤ) := by positivity
  have hα0 : (0 : ℤ) ≤ (S.alpha S.q : ℤ) := by positivity
  have hδ1 : 0 < (delta S hq : ℤ) + 1 := by linarith
  have hH1 : 0 < (H S : ℤ) - 1 := by linarith
  have hHδ : 0 < (H S : ℤ) + (delta S hq : ℤ) - 1 := by linarith
  have hm0S_cast : (m0S S : ℤ) = (H S : ℤ) + (S.alpha S.q : ℤ) := by
    unfold m0S
    push_cast
    ring
  refine ⟨hcrit.symm, ?_, hW, hWT, ?_, ?_⟩
  · -- Every `p_q` in the interval admits `ρ = max(0, B)`.
    intro pq hpmin hpmax
    have hmin := (pMinGen_le_iff (S.q : ℤ) (n S : ℤ) (H S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) pq hδ1).1 (by
        unfold pMin at hpmin
        exact hpmin)
    have hmax := (le_pMaxGen_iff (S.q : ℤ) (n S : ℤ) (H S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) pq hHδ hH1).1 (by
        unfold pMax at hpmax
        exact hpmax)
    obtain ⟨hpq0, hBm⟩ := hmin
    obtain ⟨hA1, hAB⟩ := hmax
    have hBm' : Bparam S hq pq ≤ (m0S S : ℤ) + pq - 1 := by
      unfold Bparam B0S
      have hcomm : ((delta S hq : ℤ) + 1) * pq =
          (delta S hq : ℤ) * pq + pq := by ring
      rw [hcomm] at hBm
      rw [show (delta S hq : ℤ) * pq = pq * (delta S hq : ℤ) by ring] at hBm
      rw [hm0S_cast]
      unfold m0 at hBm
      linarith
    have hA1' : 1 ≤ Aparam S hq pq := by
      unfold Aparam A0S
      have hcomm : pq * ((H S : ℤ) + (delta S hq : ℤ) - 1) =
          ((H S : ℤ) + (delta S hq : ℤ) - 1) * pq := by ring
      rw [hcomm]
      linarith
    have hAB' : Bparam S hq pq + 1 ≤ Aparam S hq pq := by
      unfold Aparam Bparam A0S B0S
      have hring : pq * ((H S : ℤ) + (delta S hq : ℤ) - 1) -
          pq * (delta S hq : ℤ) = ((H S : ℤ) - 1) * pq := by ring
      linarith
    refine ⟨le_max_left 0 (Bparam S hq pq), ?_, ?_⟩
    · apply max_le
      · linarith
      · linarith
    · apply max_le
      · rw [hm0S_cast]
        linarith
      · exact hBm'
  · -- `S.W < 0 ↔ ρ < A(p_q)`.
    rw [hW]
    constructor <;> intro h <;> linarith
  · -- `0 ≤ W(T) ↔ B(p_q) ≤ ρ`.
    rw [hWT]
    constructor <;> intro h <;> linarith

/-- The actual admissibility criterion for the fixed `ρ = ρ(S)`:
`W(S) < 0 ≤ W(T)` is equivalent to
`B(p_q) ≤ ρ(S) ≤ A(p_q) - 1`. -/
theorem criterion_actual_rho (S : NS) (hq : 4 ≤ S.q) :
    (S.W < 0 ∧ 0 ≤ (truncNS S hq).W ↔
      Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ) ∧
      (S.rho : ℤ) ≤ Aparam S hq (S.p S.q : ℤ) - 1) := by
  have hW := W_eq_rho_sub_Aparam S hq
  have hWT := W_trunc_eq_rho_sub_Bparam S hq
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [hWT] at h2; linarith
    · rw [hW] at h1; linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [hW]; linarith
    · rw [hWT]; linarith

/-- If `S` is a counterexample with nonnegative truncation, then the actual
`p_q` lies in `[p_min, p_max]`. -/
theorem criterion_interval_of_W_neg (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (hWneg : S.W < 0)
    (hWTnn : 0 ≤ (truncNS S hq).W) :
    pMin S hq ≤ (S.p S.q : ℤ) ∧ (S.p S.q : ℤ) ≤ pMax S hq := by
  have hq2 : 2 ≤ S.q := by omega
  have hHn : n S ≤ H S := Paper7.H_ge_n S hq2
  have hH2 : 2 ≤ H S := le_trans hn hHn
  have hH2Z : (2 : ℤ) ≤ (H S : ℤ) := by exact_mod_cast hH2
  have hδ0 : (0 : ℤ) ≤ (delta S hq : ℤ) := by positivity
  have hα0 : (0 : ℤ) ≤ (S.alpha S.q : ℤ) := by positivity
  have hδ1 : 0 < (delta S hq : ℤ) + 1 := by linarith
  have hH1 : 0 < (H S : ℤ) - 1 := by linarith
  have hHδ : 0 < (H S : ℤ) + (delta S hq : ℤ) - 1 := by linarith
  have hm0S_cast : (m0S S : ℤ) = (H S : ℤ) + (S.alpha S.q : ℤ) := by
    unfold m0S
    push_cast
    ring
  have hWid := W_eq_rho_sub_Aparam S hq
  have hWTid := W_trunc_eq_rho_sub_Bparam S hq
  have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hrhom : (S.rho : ℤ) ≤ (S.mult : ℤ) - 1 := by
    have hlt := S.rho_lt_mult
    have hle : S.rho + 1 ≤ S.mult := by omega
    have hcast : (S.rho : ℤ) + 1 ≤ (S.mult : ℤ) := by exact_mod_cast hle
    linarith
  have hm : (S.mult : ℤ) = (m0S S : ℤ) + (S.p S.q : ℤ) := by
    have := mult_eq_m0S_add_pq S hq2
    exact_mod_cast this
  have hA_gt : (S.rho : ℤ) < Aparam S hq (S.p S.q : ℤ) := by
    rw [hWid] at hWneg
    linarith
  have hB_le : Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ) := by
    rw [hWTid] at hWTnn
    linarith
  have hpq0 : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
  have hA1 : 1 ≤ Aparam S hq (S.p S.q : ℤ) := by linarith
  have hAB : Bparam S hq (S.p S.q : ℤ) + 1 ≤ Aparam S hq (S.p S.q : ℤ) := by
    linarith
  have hBm : Bparam S hq (S.p S.q : ℤ) ≤
      (m0S S : ℤ) + (S.p S.q : ℤ) - 1 := by
    rw [← hm]
    exact le_trans hB_le hrhom
  have hmin_cond : B0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) -
      m0 (H S : ℤ) (S.alpha S.q : ℤ) + 1 ≤
      ((delta S hq : ℤ) + 1) * (S.p S.q : ℤ) := by
    unfold Bparam B0S at hBm
    unfold m0
    have hcomm : ((delta S hq : ℤ) + 1) * (S.p S.q : ℤ) =
        (delta S hq : ℤ) * (S.p S.q : ℤ) + (S.p S.q : ℤ) := by ring
    rw [hcomm]
    rw [hm0S_cast] at hBm
    rw [mul_comm (S.p S.q : ℤ) (delta S hq : ℤ)] at hBm
    linarith
  have hmax1 : ((H S : ℤ) + (delta S hq : ℤ) - 1) * (S.p S.q : ℤ) ≤
      A0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ)
        (S.alpha S.q : ℤ) - 1 := by
    unfold Aparam A0S at hA1
    have hcomm : (S.p S.q : ℤ) * ((H S : ℤ) + (delta S hq : ℤ) - 1) =
        ((H S : ℤ) + (delta S hq : ℤ) - 1) * (S.p S.q : ℤ) := by ring
    rw [hcomm] at hA1
    linarith
  have hmax2 : ((H S : ℤ) - 1) * (S.p S.q : ℤ) ≤
      A0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ)
        (S.alpha S.q : ℤ) -
      B0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ)
        (S.alpha S.q : ℤ) - 1 := by
    unfold Aparam Bparam A0S B0S at hAB
    have hring : (S.p S.q : ℤ) * ((H S : ℤ) + (delta S hq : ℤ) - 1) -
        (S.p S.q : ℤ) * (delta S hq : ℤ) = ((H S : ℤ) - 1) * (S.p S.q : ℤ) := by
      ring
    have hcomb : (S.p S.q : ℤ) * ((H S : ℤ) + (delta S hq : ℤ) - 1) -
        (S.p S.q : ℤ) * (delta S hq : ℤ) ≤
        A0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ)
          (S.alpha S.q : ℤ) -
        B0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ)
          (S.alpha S.q : ℤ) - 1 := by linarith
    rw [hring] at hcomb
    exact hcomb
  constructor
  · unfold pMin
    exact (pMinGen_le_iff (S.q : ℤ) (n S : ℤ) (H S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) (S.p S.q : ℤ) hδ1).2
      ⟨hpq0, hmin_cond⟩
  · unfold pMax
    exact (le_pMaxGen_iff (S.q : ℤ) (n S : ℤ) (H S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) (S.p S.q : ℤ) hHδ hH1).2
      ⟨hmax1, hmax2⟩

end Paper9
end NumericalSemigroup
