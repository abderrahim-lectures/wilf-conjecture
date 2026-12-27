import NumericalSemigroup.Paper6Corrected
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.N2General

/-!
# Paper 8 (`wilf-corrected-general-profiles`, v2): the band expansion and
general-profile band bound

This module formalizes Section `sec:band` of Paper 8:

* `lem:bandexp`: the expansion of `W_0(S) - rho(S) + n L_p(S)` in the
  normalized band numbers `h_r^(w) = gBand S w r` and totals
  `T_r = gT S r`;
* `thm:band`: for every numerical semigroup of depth `q ≥ 4` and
  `n = |P ∩ L| ≥ 1`, one has
  `W_0(S) - rho(S) + n L_p(S) ≥ B_q(n)`.

The proof of `thm:band` reuses the real staircase-table inequality
`Paper6Corrected.Fval_ge_Bq` and the normalized band table `gLam S` from the
existing project API; `lem:bandexp` is obtained from the general-profile
expansion `GeneralProfileBands.expansion_beta` by the triangular exchange of
sums already used for the concentrated identity of Paper 6.

No `sorry`, `admit`, `native_decide`, or new axiom is used.  Every proof step
is written with explicit tactics and line-by-line comments.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.Depth5Gen

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper8

/-! ## Lemma `lem:bandexp`: expansion in the band numbers -/

/-- **Lemma `lem:bandexp`** (Paper 8): for `q ≥ 4`,
`W_0(S) - rho(S) + n L_p(S) = n(n-1)(q-1)
  + ∑_{r=2}^q (-q T_r + n ∑_{w=1}^{q-r} h_r^{(w)})`,
where `n = |P ∩ L|`, `T_r = gT S r` and `h_r^{(w)} = gBand S w r`. -/
theorem lem_bandexp (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (Lp S : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℤ) * (gT S r : ℤ) +
            (S.Pleft.card : ℤ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) := by
  -- Start from `expansion_beta`: `W0 - rho = n(n-1)(q-1) - n Lp + ∑_j c_j b_j`.
  have hbeta := GeneralProfileBands.expansion_beta S hq
  -- Rewrite the level sum `∑_j c_j b_j` as a double sum over `r ≤ j`.
  have hstep1 :
      (∑ j ∈ Finset.Icc 2 S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (bLevel S j : ℤ))) =
      ∑ j ∈ Finset.Icc 2 S.q,
        ∑ r ∈ Finset.Icc 2 j,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (gbeta S S.Pleft j r : ℤ)) := by
    -- Unfold `bLevel` and push the coefficient into the finite sum.
    apply Finset.sum_congr rfl
    intro j _hj
    unfold bLevel
    push_cast
    rw [Finset.mul_sum]
  -- Swap the order of summation using the general triangular exchange lemma.
  have hswap :
      (∑ j ∈ Finset.Icc 2 S.q,
        ∑ r ∈ Finset.Icc 2 j,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (gbeta S S.Pleft j r : ℤ))) =
      ∑ r ∈ Finset.Icc 2 S.q,
        ∑ j ∈ Finset.Icc r S.q,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (gbeta S S.Pleft j r : ℤ)) := by
    exact GeneralProfileBands.sum_triangular_gen
      (fun j r => (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
        (gbeta S S.Pleft j r : ℤ))) S.q
  -- Evaluate the inner sum for each fixed `r`.
  have hinner : ∀ r ∈ Finset.Icc 2 S.q,
      (∑ j ∈ Finset.Icc r S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (gbeta S S.Pleft j r : ℤ))) =
      -(S.q : ℤ) * (gT S r : ℤ) +
        (S.Pleft.card : ℤ) *
          ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    -- Split the coefficient `n(q-j) - q` into its `n`-part and `-q`-part.
    have hsplit_r :
        (∑ j ∈ Finset.Icc r S.q,
          (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (gbeta S S.Pleft j r : ℤ))) =
        (S.Pleft.card : ℤ) *
            (∑ j ∈ Finset.Icc r S.q,
              ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) -
          (S.q : ℤ) *
            (∑ j ∈ Finset.Icc r S.q, (gbeta S S.Pleft j r : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    rw [hsplit_r]
    -- The unweighted sum is `T_r`.
    have hT : (∑ j ∈ Finset.Icc r S.q, (gbeta S S.Pleft j r : ℤ)) =
        (gT S r : ℤ) := by
      unfold gT
      push_cast
      rfl
    -- The weighted sum is the sum of band values over widths.
    have hG :
        (∑ j ∈ Finset.Icc r S.q,
          ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) =
        ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ) := by
      -- `sum_gBand_eq_widths` gives the weighted sum over `j ≤ q-1`.
      have hr1 : 1 ≤ r := by omega
      have hw := GeneralProfileBands.sum_gBand_eq_widths S hr1 hr.2
      have hwZ : (∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) =
          ∑ j ∈ Finset.Icc r (S.q - 1),
            ((S.q - j : ℕ) : ℤ) * (gbeta S S.Pleft j r : ℤ) := by
        have hcast := congrArg (fun x : ℕ => (x : ℤ)) hw
        push_cast at hcast
        exact hcast
      -- Add the `j = q` term, which vanishes.
      have hI : Finset.Icc r S.q =
          Finset.Icc r (S.q - 1) ∪ ({S.q} : Finset ℕ) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisjI : Disjoint (Finset.Icc r (S.q - 1)) ({S.q} : Finset ℕ) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        rw [Finset.mem_Icc] at hj
        simp only [Finset.mem_singleton] at hj'
        omega
      have hqterm : ((S.q : ℤ) - (S.q : ℤ)) *
          (gbeta S S.Pleft S.q r : ℤ) = 0 := by ring
      have hdrop :
          (∑ j ∈ Finset.Icc r S.q,
            ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) =
          ∑ j ∈ Finset.Icc r (S.q - 1),
            ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ) := by
        rw [hI, Finset.sum_union hdisjI, Finset.sum_singleton, hqterm, add_zero]
      -- Rewrite `(q : ℤ) - j` as the cast of the natural difference `q - j`.
      have hcastj :
          (∑ j ∈ Finset.Icc r (S.q - 1),
            ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ)) =
          ∑ j ∈ Finset.Icc r (S.q - 1),
            ((S.q - j : ℕ) : ℤ) * (gbeta S S.Pleft j r : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Nat.cast_sub (by omega : j ≤ S.q)]
      calc
        (∑ j ∈ Finset.Icc r S.q,
          ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ))
            = ∑ j ∈ Finset.Icc r (S.q - 1),
                ((S.q : ℤ) - (j : ℤ)) * (gbeta S S.Pleft j r : ℤ) := hdrop
        _ = ∑ j ∈ Finset.Icc r (S.q - 1),
                ((S.q - j : ℕ) : ℤ) * (gbeta S S.Pleft j r : ℤ) := hcastj
        _ = ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ) := hwZ.symm
    rw [hT, hG]
    ring
  -- Combine everything: add `n Lp` to `expansion_beta` and rewrite the sum.
  rw [hbeta]
  have hsumrew :
      (∑ j ∈ Finset.Icc 2 S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (bLevel S j : ℤ))) =
      ∑ r ∈ Finset.Icc 2 S.q,
        (-(S.q : ℤ) * (gT S r : ℤ) +
          (S.Pleft.card : ℤ) *
            ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) := by
    rw [hstep1, hswap]
    exact Finset.sum_congr rfl hinner
  rw [hsumrew]
  -- Cancel the profile term `- n Lp` against `+ n Lp`.
  ring

/-! ## Rational form of the band expansion -/

/-- Rational form of the band expansion: for `n ≥ 2`,
`Fval q n (gLam S) = W_0(S) - rho(S) + n L_p(S)` cast to `ℚ`. -/
lemma cast_bandexp_eq_Fval (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    ((S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (Lp S : ℤ) : ℤ) : ℚ) =
      Fval S.q S.Pleft.card (gLam S) := by
  -- Evaluate `Fval` in terms of `gT` and `gBand` using `B_r * gLam = gBand`.
  have hFval_eq : Fval S.q S.Pleft.card (gLam S) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * ((S.q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℚ) * (gT S r : ℚ) +
            (S.Pleft.card : ℚ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℚ)) := by
    unfold Fval
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    -- Identify the rational binomial coefficient with `gB`.
    have hBcast : EnvelopeBoolean.B S.Pleft.card r =
        (gB S.Pleft.card r : ℚ) :=
      (GeneralProfileBands.gB_cast_eq_B S.Pleft.card r).symm
    rw [hBcast]
    -- The maximal width row of the staircase is `W_r = q + 1 - r`.
    have hrow1 : 1 ≤ rowW S.q r := by unfold rowW; omega
    have hwave : rowW S.q r = S.q - r + 1 := by unfold rowW; omega
    -- `B_r λ_{r,W_r} = T_r`.
    have htopmul : (gB S.Pleft.card r : ℚ) * gLam S r (rowW S.q r) =
        (gT S r : ℚ) := by
      rw [GeneralProfileBands.gB_mul_gLam (S := S) hn hrow1, hwave,
        GeneralProfileBands.gBand_max_width S hr.2 (by omega : 1 ≤ r)]
    -- `B_r ∑_w λ_{r,w} = ∑_w h_r^(w)`.
    have hsummul : (gB S.Pleft.card r : ℚ) *
          (∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w) =
        ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_Icc] at hw
      exact GeneralProfileBands.gB_mul_gLam (S := S) hn hw.1
    calc
      (gB S.Pleft.card r : ℚ) *
          (-(S.q : ℚ) * gLam S r (rowW S.q r) +
            (S.Pleft.card : ℚ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w)
          = -(S.q : ℚ) * ((gB S.Pleft.card r : ℚ) *
                gLam S r (rowW S.q r)) +
              (S.Pleft.card : ℚ) *
                ((gB S.Pleft.card r : ℚ) *
                  ∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w) := by ring
      _ = -(S.q : ℚ) * (gT S r : ℚ) +
            (S.Pleft.card : ℚ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℚ) := by
            rw [htopmul, hsummul]
  rw [hFval_eq]
  -- Cast the integer band expansion to `ℚ`.
  have hband := lem_bandexp S hq
  rw [hband]
  push_cast
  rfl

/-! ## `L_p = 0` when `|P ∩ L| = 1` -/

/-- If `|P ∩ L| = 1`, then `L_p = 0`: `p_1 = 1` (coefficient `0`) and every
other profile entry vanishes. -/
lemma Lp_eq_zero_of_Pleft_card_one (S : NS) (hq : 2 ≤ S.q)
    (hn : S.Pleft.card = 1) : Lp S = 0 := by
  -- Express `|P ∩ L|` as the profile sum `∑_{j=1}^{q-1} p_j`.
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S hq
  -- `p_1 ≥ 1` always.
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  -- Thus the profile sum of size one forces `p_1 = 1` and `p_j = 0` for `j≥2`.
  have hsplit := GeneralProfileBands.sum_Icc_one_split (fun j => S.p j) (by omega : 1 ≤ S.q - 1)
  rw [hsplit] at hcard
  -- The tail `∑_{j=2}^{q-1} p_j` is zero.
  have htail : (∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j) = 0 := by
    have hsum1 : S.p 1 + (∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j) = 1 := by
      rw [← hcard, hn]
    omega
  -- Evaluate `L_p`: the `j = 1` coefficient is zero and the remaining terms vanish.
  unfold Lp
  have hsplitL := GeneralProfileBands.sum_Icc_one_split
    (fun j => (j - 1) * S.p j) (by omega : 1 ≤ S.q - 1)
  rw [hsplitL]
  have hzero1 : ((1 : ℕ) - 1) * S.p 1 = 0 := by norm_num
  rw [hzero1, zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  -- Every `p_j` on the tail is zero, because the tail sum is zero.
  have hpj : S.p j = 0 := by
    have hle : S.p j ≤ ∑ k ∈ Finset.Icc 2 (S.q - 1), S.p k := by
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (S.p k)) hj
    rw [htail] at hle
    omega
  rw [hpj, mul_zero]

/-! ## Theorem `thm:band`: the general-profile band bound -/

/-- **Theorem `thm:band`** (general-profile band bound): for every numerical
semigroup `S` of depth `q ≥ 4` and every `n = |P ∩ L| ≥ 1`,
`W_0(S) - rho(S) + n L_p(S) ≥ B_q(n)`. -/
theorem thm_band (S : NS) (hq : 4 ≤ S.q) (hn : 1 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤
      S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (Lp S : ℤ) := by
  -- Split on `n = 1` versus `n ≥ 2` (the normalized table needs `n ≥ 2`).
  by_cases hn1 : S.Pleft.card = 1
  · -- Case `n = 1`: `W_0 = rho`, `L_p = 0`, and `B_q(1) = 0`.
    have hW0 : S.W0 = (S.rho : ℤ) := N2General.n1_W0_eq_rho S hn1
    have hLp : Lp S = 0 := Lp_eq_zero_of_Pleft_card_one S (by omega) hn1
    have hB : Bq S.q S.Pleft.card = 0 := by
      rw [hn1]
      exact Bq_one S.q (by omega)
    rw [hW0, hLp, hB]
    simp
  · -- Case `n ≥ 2`: use the rational normalized band table `gLam S`.
    have hn2 : 2 ≤ S.Pleft.card := by omega
    -- The table `gLam S` satisfies the staircase constraints.
    have hlam : IsStairTable S.q (gLam S) := by
      obtain ⟨hnonneg, hle1, hwmono, hrmono, _hzero⟩ :=
        GeneralProfileBands.lambda_inequalities S hq hn2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- Dummy entry `λ_{r,0} = 0`.
        intro r
        exact GeneralProfileBands.gLam_zero S r
      · -- Nonnegativity on the staircase.
        intro r w hr2 hrq hw1 _hwW
        exact hnonneg r w hr2 hrq
      · -- Upper bound `λ ≤ 1` on the staircase.
        intro r w hr2 hrq hw1 _hwW
        exact hle1 r w hr2 hrq
      · -- Monotonicity in the width variable.
        intro r w hr2 hrq hw1 _hw2
        exact hwmono r w hr2 hrq
      · -- Inter-row monotonicity.
        intro r w hr3 hrq hw1 _hwW
        exact hrmono r w hr3 hrq
    -- Apply the real staircase-table bound.
    have hboundQ : (Bq S.q S.Pleft.card : ℚ) ≤
        Fval S.q S.Pleft.card (gLam S) :=
      Fval_ge_Bq S.q S.Pleft.card hq hn2 (gLam S) hlam
    -- Identify `Fval` with the cast of the integer left-hand side.
    have hcast := cast_bandexp_eq_Fval S hq hn2
    have hQ : (Bq S.q S.Pleft.card : ℚ) ≤
        ((S.W0 - (S.rho : ℤ) +
          (S.Pleft.card : ℤ) * (Lp S : ℤ) : ℤ) : ℚ) := by
      rw [hcast]
      exact hboundQ
    -- Transport the rational inequality back to `ℤ`.
    exact_mod_cast hQ

#print axioms lem_bandexp
#print axioms cast_bandexp_eq_Fval
#print axioms Lp_eq_zero_of_Pleft_card_one
#print axioms thm_band

end Paper8
end NumericalSemigroup
