import NumericalSemigroup.Paper9Criterion

/-!
# Paper 9, Section `sec:topheavy`: `cor:ineq`

This module formalizes the four necessary inequalities of `cor:ineq` for a
numerical semigroup `S` with `4 ≤ q`, `n = |P ∩ L| ≥ 2`, `W(S) < 0` and
`0 ≤ W(T)`, where `T` is the conductor truncation.  It also proves the two
auxiliary bounds from `W(S) < 0 ≤ W(T)` and the truncation-difference
identity `W(S) - W(T) = e H - m - α_q |L(T)|`.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralTruncation

namespace NumericalSemigroup
namespace Paper9

/-- The integer identity behind the third inequality:
`2 |L(T)| - (q-2) H = q + ∑_{i=1}^{q-2}(q-2i) α_i - (q-2) α_{q-1}`. -/
lemma two_LT_sub_eq (S : NS) (hq : 4 ≤ S.q) :
    (2 * (Ltrunc S hq : ℤ) - ((S.q : ℤ) - 2) * (H S : ℤ)) =
      (S.q : ℤ) +
        (∑ i ∈ Finset.Icc 1 (S.q - 2),
          ((S.q : ℤ) - 2 * (i : ℤ)) * (S.alpha i : ℤ)) -
        ((S.q : ℤ) - 2) * (S.alpha (S.q - 1) : ℤ) := by
  -- Express `H` as `1 + ∑_{i=1}^{q-2} α_i + α_{q-1}` and `|L(T)|` as
  -- `(q-1) + ∑_{i=1}^{q-2} (q-1-i) α_i`.
  have hH := Paper7.H_eq_one_add_sum_alpha S (by omega : 2 ≤ S.q)
  have hIcc : Finset.Icc 1 (S.q - 1) =
      insert (S.q - 1) (Finset.Icc 1 (S.q - 2)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (S.q - 1) ∉ Finset.Icc 1 (S.q - 2) := by
    simp only [Finset.mem_Icc]
    omega
  have hHZ : (H S : ℤ) =
      1 + (∑ i ∈ Finset.Icc 1 (S.q - 2), (S.alpha i : ℤ)) +
        (S.alpha (S.q - 1) : ℤ) := by
    unfold H
    rw [hH, hIcc, Finset.sum_insert hnot]
    push_cast
    ring
  have hL := Paper7.truncNS_L_card_eq_sum S hq
  have hsplit : Finset.range (S.q - 1) =
      insert 0 (Finset.Icc 1 (S.q - 2)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 2) := by simp
  have hLZ : (Ltrunc S hq : ℤ) =
      ((S.q : ℤ) - 1) +
        (∑ i ∈ Finset.Icc 1 (S.q - 2),
          (((S.q : ℤ) - 1 - (i : ℤ)) * (S.alpha i : ℤ))) := by
    have hα0 : S.alpha 0 = 1 := (Paper7.lem_alpha S (by omega)).1
    have hsumcast : (Ltrunc S hq : ℤ) =
        ∑ i ∈ Finset.range (S.q - 1),
          (((S.q - 1 - i : ℕ) : ℤ) * (S.alpha i : ℤ)) := by
      unfold Ltrunc
      rw [hL, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.cast_mul]
    rw [hsumcast, hsplit, Finset.sum_insert h0not]
    have h0term : ((S.q - 1 - 0 : ℕ) : ℤ) * (S.alpha 0 : ℤ) =
        (S.q : ℤ) - 1 := by
      rw [hα0, Nat.sub_zero, Nat.cast_one, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
      norm_num
    rw [h0term]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hcast : ((S.q - 1 - i : ℕ) : ℤ) = (S.q : ℤ) - 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega : i ≤ S.q - 1)]
      rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
      norm_num
    rw [hcast]
  -- Substitute and simplify.
  rw [hHZ, hLZ]
  -- Rewrite the sum of linear expressions.
  have hsum : (∑ i ∈ Finset.Icc 1 (S.q - 2),
      (((S.q : ℤ) - 1 - (i : ℤ)) * (S.alpha i : ℤ))) =
      ((S.q : ℤ) - 1) * (∑ i ∈ Finset.Icc 1 (S.q - 2), (S.alpha i : ℤ)) -
        (∑ i ∈ Finset.Icc 1 (S.q - 2),
          (i : ℤ) * (S.alpha i : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum2 : (∑ i ∈ Finset.Icc 1 (S.q - 2),
      ((S.q : ℤ) - 2 * (i : ℤ)) * (S.alpha i : ℤ)) =
      (S.q : ℤ) * (∑ i ∈ Finset.Icc 1 (S.q - 2), (S.alpha i : ℤ)) -
        2 * (∑ i ∈ Finset.Icc 1 (S.q - 2),
          (i : ℤ) * (S.alpha i : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, hsum2]
  ring

/-- Bounds from `W(S) < 0`: `e |L| ≤ q m - 1`. -/
lemma W_neg_upper (S : NS) (hW : S.W < 0) :
    (S.embeddingDim : ℤ) * (S.L.card : ℤ) ≤
      (S.q : ℤ) * (S.mult : ℤ) - 1 := by
  have hc : (S.conductor : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    have h := S.conductor_add_rho
    have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hZ
    linarith
  have hWZ : (S.embeddingDim : ℤ) * (S.L.card : ℤ) -
      (S.conductor : ℤ) < 0 := by
    simpa [NS.W] using hW
  have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  omega

/-- Bounds from `0 ≤ W(T)`: `(e+α_q)|L(T)| ≥ (q-2)m + 1`. -/
lemma W_trunc_lower (S : NS) (hq : 4 ≤ S.q)
    (hWT : 0 ≤ (truncNS S hq).W) :
    ((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) * (Ltrunc S hq : ℤ) ≥
      ((S.q : ℤ) - 2) * (S.mult : ℤ) + 1 := by
  let T := truncNS S hq
  have hTe : T.embeddingDim = S.embeddingDim + S.alpha S.q :=
    Paper7.truncNS_embeddingDim S hq
  have hTeZ : (T.embeddingDim : ℤ) =
      (S.embeddingDim : ℤ) + (S.alpha S.q : ℤ) := by exact_mod_cast hTe
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have hTm : T.mult = S.mult := truncNS_mult S hq
  have hTrho : T.rho = S.rho := truncNS_rho S hq
  have hqsub : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
    norm_num
  have hsumT : (T.conductor : ℤ) + (T.rho : ℤ) =
      (T.q : ℤ) * (T.mult : ℤ) := by exact_mod_cast T.conductor_add_rho
  rw [hTrho, hTq, hTm, hqsub] at hsumT
  have hTc : (T.conductor : ℤ) =
      ((S.q : ℤ) - 1) * (S.mult : ℤ) - (S.rho : ℤ) := by linarith
  have hWZ : 0 ≤ (T.embeddingDim : ℤ) * (Ltrunc S hq : ℤ) -
      (T.conductor : ℤ) := by
    simpa [NS.W, Ltrunc] using hWT
  have hrho_le : (S.rho : ℤ) ≤ (S.mult : ℤ) - 1 := by
    have hlt := S.rho_lt_mult
    have hle : S.rho + 1 ≤ S.mult := by omega
    have hcast : (S.rho : ℤ) + 1 ≤ (S.mult : ℤ) := by exact_mod_cast hle
    linarith
  rw [hTeZ, hTc] at hWZ
  linarith

/-- The truncation difference gives `m ≥ e H - α_q |L(T)| + 1`. -/
lemma mult_lower_of_W_lt (S : NS) (hq : 4 ≤ S.q) (hW : S.W < 0)
    (hWT : 0 ≤ (truncNS S hq).W) :
    (S.mult : ℤ) ≥ (S.embeddingDim : ℤ) * (H S : ℤ) -
      (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) + 1 := by
  have hdiff := (Paper7.lem_truncW S hq).2
  have hlt : S.W - (truncNS S hq).W < 0 := by linarith
  rw [hdiff] at hlt
  unfold H Ltrunc
  omega

/-- **Corollary `cor:ineq`** (Paper 9, Section `sec:topheavy`): the four
necessary inequalities for a numerical semigroup with `4 ≤ q`, `n ≥ 2`,
`W(S) < 0` and `0 ≤ W(T)`. -/
theorem cor_ineq (S : NS) (hq : 4 ≤ S.q)
    (hW : S.W < 0) (hWT : 0 ≤ (truncNS S hq).W) :
    (((S.q : ℤ) - (S.Pleft.card : ℤ)) * (Dred S : ℤ) +
        (S.q : ℤ) * (S.alpha S.q : ℤ) ≥
      (S.Pleft.card : ℤ) *
          ((S.Pleft.card : ℤ) - 1 + (delta S hq : ℤ)) + 1) ∧
    ((S.alpha S.q : ℤ) * ((S.q : ℤ) + (delta S hq : ℤ)) >
      ((S.Pleft.card : ℤ) - 1) *
        ((S.Pleft.card : ℤ) + (Dred S : ℤ))) ∧
    ((S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) +
        (S.embeddingDim : ℤ) *
          ((S.q : ℤ) +
            (∑ i ∈ Finset.Icc 1 (S.q - 2),
              ((S.q : ℤ) - 2 * (i : ℤ)) * (S.alpha i : ℤ)) -
            ((S.q : ℤ) - 2) * (S.alpha (S.q - 1) : ℤ)) ≥
      2 * (S.q : ℤ) - 2) ∧
    (((S.embeddingDim : ℤ) + ((S.q : ℤ) - 1) * (S.alpha S.q : ℤ)) *
        (Ltrunc S hq : ℤ) ≥
      ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (H S : ℤ) +
        ((S.q : ℤ) - 1)) := by
  -- Basic positivity facts.
  have hq2 : 2 ≤ S.q := by omega
  have hδ0 : (0 : ℤ) ≤ (delta S hq : ℤ) := by positivity
  have hα0 : (0 : ℤ) ≤ (S.alpha S.q : ℤ) := by positivity
  have hpq0 : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
  have hq2Z : (0 : ℤ) ≤ (S.q : ℤ) - 2 := by
    have : (4 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hq
    linarith
  have hqposZ : (0 : ℤ) ≤ (S.q : ℤ) := by positivity
  have hH1 : 1 ≤ Paper7.H S := Paper7.H_ge_one S (by omega : 2 ≤ S.q)
  have hH1Z : (1 : ℤ) ≤ (Paper7.H S : ℤ) := by exact_mod_cast hH1
  -- The reduced sign inequalities.
  have hWid := W_eq_rho_sub_Aparam S hq
  have hWTid := W_trunc_eq_rho_sub_Bparam S hq
  have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hA_gt : (S.rho : ℤ) < Aparam S hq (S.p S.q : ℤ) := by
    rw [hWid] at hW; linarith
  have hB_le : Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ) := by
    rw [hWTid] at hWT; linarith
  have hA1 : 1 ≤ Aparam S hq (S.p S.q : ℤ) := by linarith
  have hAB : Bparam S hq (S.p S.q : ℤ) + 1 ≤ Aparam S hq (S.p S.q : ℤ) := by
    linarith
  -- Inequality 1: `A₀ ≥ 1`.
  have hineq1 : 1 ≤ A0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) := by
    have hA := hA1
    unfold Aparam A0S at hA
    have hterm : 0 ≤ (S.p S.q : ℤ) *
        ((H S : ℤ) + (delta S hq : ℤ) - 1) := by
      apply mul_nonneg hpq0
      have hH1Z' : (1 : ℤ) ≤ (H S : ℤ) := by
        have := Paper7.H_ge_one S (by omega : 2 ≤ S.q)
        exact_mod_cast this
      linarith
    linarith
  have h1 : ((S.q : ℤ) - (S.Pleft.card : ℤ)) * (Dred S : ℤ) +
      (S.q : ℤ) * (S.alpha S.q : ℤ) ≥
      (S.Pleft.card : ℤ) *
        ((S.Pleft.card : ℤ) - 1 + (delta S hq : ℤ)) + 1 := by
    have h := hineq1
    unfold A0 n at h
    linarith
  -- Inequality 2: `α_q(q+δ) > (n-1)(n+D)`.
  have hAB0 : 1 ≤ A0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ) -
      B0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ)
        (delta S hq : ℤ) (S.alpha S.q : ℤ) := by
    have h := hAB
    unfold Aparam Bparam A0S B0S at h
    have hring : (S.p S.q : ℤ) * ((H S : ℤ) + (delta S hq : ℤ) - 1) -
        (S.p S.q : ℤ) * (delta S hq : ℤ) =
        ((H S : ℤ) - 1) * (S.p S.q : ℤ) := by ring
    have hnonneg : 0 ≤ ((H S : ℤ) - 1) * (S.p S.q : ℤ) := by
      apply mul_nonneg
      · have hH1Z' : (1 : ℤ) ≤ (H S : ℤ) := by
          have := Paper7.H_ge_one S (by omega : 2 ≤ S.q)
          exact_mod_cast this
        linarith
      · exact hpq0
    linarith
  have h2 : (S.alpha S.q : ℤ) * ((S.q : ℤ) + (delta S hq : ℤ)) >
      ((S.Pleft.card : ℤ) - 1) *
        ((S.Pleft.card : ℤ) + (Dred S : ℤ)) := by
    have hid := A0_sub_B0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ)
      (delta S hq : ℤ) (S.alpha S.q : ℤ)
    have h := hAB0
    rw [hid] at h
    simpa [n] using (show ((S.alpha S.q : ℤ) * ((S.q : ℤ) + (delta S hq : ℤ)) >
      ((S.Pleft.card : ℤ) - 1) *
        ((S.Pleft.card : ℤ) + (Dred S : ℤ))) by
      have hn' : (n S : ℤ) = (S.Pleft.card : ℤ) := rfl
      rw [hn'] at h
      linarith)
  -- Bounds from `W(S) < 0` and `0 ≤ W(T)`.
  have hWneg := W_neg_upper S hW
  have hTbound := W_trunc_lower S hq hWT
  have hmlower := mult_lower_of_W_lt S hq hW hWT
  -- Inequality 4.
  have h4 : ((S.embeddingDim : ℤ) + ((S.q : ℤ) - 1) * (S.alpha S.q : ℤ)) *
      (Ltrunc S hq : ℤ) ≥
      ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (H S : ℤ) +
        ((S.q : ℤ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hmlower hq2Z
    have hcomb : ((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) *
        (Ltrunc S hq : ℤ) ≥
        ((S.q : ℤ) - 2) * ((S.embeddingDim : ℤ) * (H S : ℤ) -
          (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) + 1) + 1 := by
      linarith
    have hstep : ((S.embeddingDim : ℤ) + ((S.q : ℤ) - 1) * (S.alpha S.q : ℤ)) *
        (Ltrunc S hq : ℤ) =
        ((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) * (Ltrunc S hq : ℤ) +
          ((S.q : ℤ) - 2) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) := by ring
    have hcalc : ((S.q : ℤ) - 2) * ((S.embeddingDim : ℤ) * (H S : ℤ) -
          (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) + 1) + 1 +
        ((S.q : ℤ) - 2) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) =
        ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (H S : ℤ) +
          ((S.q : ℤ) - 1) := by ring
    rw [hstep, ← hcalc]
    linarith
  -- Inequality 3.
  have h3 : (S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) +
      (S.embeddingDim : ℤ) *
        ((S.q : ℤ) +
          (∑ i ∈ Finset.Icc 1 (S.q - 2),
            ((S.q : ℤ) - 2 * (i : ℤ)) * (S.alpha i : ℤ)) -
          ((S.q : ℤ) - 2) * (S.alpha (S.q - 1) : ℤ)) ≥
      2 * (S.q : ℤ) - 2 := by
    have hEq := two_LT_sub_eq S hq
    have hqT := mul_le_mul_of_nonneg_left hTbound hqposZ
    have hq2m := mul_le_mul_of_nonneg_left hWneg hq2Z
    have hA : (S.q : ℤ) * (((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) *
        (Ltrunc S hq : ℤ)) =
        (S.q : ℤ) * (S.embeddingDim : ℤ) * (Ltrunc S hq : ℤ) +
          (S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) := by ring
    have hB : ((S.q : ℤ) - 2) * ((S.embeddingDim : ℤ) * (S.L.card : ℤ)) =
        ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (S.L.card : ℤ) := by ring
    have hqT' : (S.q : ℤ) * (((S.q : ℤ) - 2) * (S.mult : ℤ) + 1) ≤
        (S.q : ℤ) * (S.embeddingDim : ℤ) * (Ltrunc S hq : ℤ) +
          (S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) := by
      rw [← hA]; exact hqT
    have hq2m' : ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (S.L.card : ℤ) ≤
        ((S.q : ℤ) - 2) * ((S.q : ℤ) * (S.mult : ℤ) - 1) := by
      rw [← hB]; exact hq2m
    have h3a : (S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) +
        (S.embeddingDim : ℤ) * ((S.q : ℤ) * (Ltrunc S hq : ℤ) -
          ((S.q : ℤ) - 2) * (S.L.card : ℤ)) ≥ 2 * (S.q : ℤ) - 2 := by
      have hring : (S.q : ℤ) * (S.embeddingDim : ℤ) * (Ltrunc S hq : ℤ) +
          (S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) -
          ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (S.L.card : ℤ) =
          (S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) +
          (S.embeddingDim : ℤ) * ((S.q : ℤ) * (Ltrunc S hq : ℤ) -
            ((S.q : ℤ) - 2) * (S.L.card : ℤ)) := by ring
      have hcalc : (S.q : ℤ) * (((S.q : ℤ) - 2) * (S.mult : ℤ) + 1) -
          ((S.q : ℤ) - 2) * ((S.q : ℤ) * (S.mult : ℤ) - 1) =
          2 * (S.q : ℤ) - 2 := by ring
      linarith
    have hLeq : (S.q : ℤ) * (Ltrunc S hq : ℤ) -
        ((S.q : ℤ) - 2) * (S.L.card : ℤ) =
        (S.q : ℤ) +
          (∑ i ∈ Finset.Icc 1 (S.q - 2),
            ((S.q : ℤ) - 2 * (i : ℤ)) * (S.alpha i : ℤ)) -
          ((S.q : ℤ) - 2) * (S.alpha (S.q - 1) : ℤ) := by
      have hL := L_card_eq_H_add_Ltrunc S hq
      have hLZ : (S.L.card : ℤ) = (H S : ℤ) + (Ltrunc S hq : ℤ) := by
        exact_mod_cast hL
      rw [hLZ]
      calc (S.q : ℤ) * (Ltrunc S hq : ℤ) -
            ((S.q : ℤ) - 2) * ((H S : ℤ) + (Ltrunc S hq : ℤ)) =
            2 * (Ltrunc S hq : ℤ) - ((S.q : ℤ) - 2) * (H S : ℤ) := by ring
        _ = _ := hEq
    rw [hLeq] at h3a
    exact h3a
  exact ⟨h1, h2, h3, h4⟩


/-- **Corollary `cor:ineq`**, minimal-counterexample form: a minimal-depth
counterexample satisfies `q ≥ 4` and the four necessary inequalities. -/
theorem cor_ineq_of_minimal (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    ∃ hq : 4 ≤ S.q,
      (((S.q : ℤ) - (S.Pleft.card : ℤ)) * (Dred S : ℤ) +
          (S.q : ℤ) * (S.alpha S.q : ℤ) ≥
        (S.Pleft.card : ℤ) *
            ((S.Pleft.card : ℤ) - 1 + (delta S hq : ℤ)) + 1) ∧
      ((S.alpha S.q : ℤ) * ((S.q : ℤ) + (delta S hq : ℤ)) >
        ((S.Pleft.card : ℤ) - 1) *
          ((S.Pleft.card : ℤ) + (Dred S : ℤ))) ∧
      ((S.q : ℤ) * (S.alpha S.q : ℤ) * (Ltrunc S hq : ℤ) +
          (S.embeddingDim : ℤ) *
            ((S.q : ℤ) +
              (∑ i ∈ Finset.Icc 1 (S.q - 2),
                ((S.q : ℤ) - 2 * (i : ℤ)) * (S.alpha i : ℤ)) -
              ((S.q : ℤ) - 2) * (S.alpha (S.q - 1) : ℤ)) ≥
        2 * (S.q : ℤ) - 2) ∧
      (((S.embeddingDim : ℤ) + ((S.q : ℤ) - 1) * (S.alpha S.q : ℤ)) *
          (Ltrunc S hq : ℤ) ≥
        ((S.q : ℤ) - 2) * (S.embeddingDim : ℤ) * (H S : ℤ) +
          ((S.q : ℤ) - 1)) := by
  have hqα := Paper7.thm_topheavy h3 S hmin
  have hq : 4 ≤ S.q := hqα.1
  have hWT : 0 ≤ (truncNS S hq).W := by
    by_contra hnot
    have hneg : (truncNS S hq).W < 0 := lt_of_not_ge hnot
    have hle := hmin.2 (truncNS S hq) hneg
    have hTq := truncNS_q S hq
    omega
  exact ⟨hq, cor_ineq S hq hmin.1 hWT⟩

end Paper9
end NumericalSemigroup
