import NumericalSemigroup.Paper9Sparse

/-!
# Paper 9, Section `sec:sparse`: the deficit identity and order constraints

This module formalizes `lem:deficit`: if `w_i + w_j = w_r` for nonzero
Apéry residues, then `d_i, d_j > 0`, the deficit identity
`d_i + d_j - d_r = q + ε + δ_r - δ_i - δ_j ∈ {q-1, q, q+1}` holds, and the
order implications on the `δ`-bits follow.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- A residue below `m` whose deficit is zero has Apéry value at least the
conductor. -/
lemma aperyW_ge_conductor_of_deficit_zero {S : NS} {x : ℕ}
    (hx1 : 1 ≤ x) (hxm : x < S.mult) (hd : deficit S x = 0) :
    S.conductor ≤ aperyW S x := by
  -- `kunzK ≤ bcoef`, so `deficit = 0` forces `kunzK = bcoef`.
  have hk_le : kunzK S x ≤ bcoef S x := kunzK_le_bcoef hx1 hxm
  have hkb : kunzK S x = bcoef S x := by
    unfold deficit at hd
    omega
  -- The Apéry value is `x + m * kunzK`.
  have hw := aperyW_eq_residue_add_mul_kunzK hxm
  rw [hkb] at hw
  -- The conductor is `q * m - rho`.
  have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
  have hq1 : 1 ≤ S.q := S.q_pos
  have hm := S.mult_pos
  have hrho_lt : S.rho < S.mult := S.rho_lt_mult
  by_cases hle : x ≤ rstar S
  · -- Below the threshold: `b_x = q`, so `w_x = x + m * q ≥ q * m ≥ c`.
    have hb : bcoef S x = S.q := by simp [bcoef, hle]
    have hm_le : S.mult ≤ S.q * S.mult :=
      (by simpa using Nat.mul_le_mul_right S.mult hq1)
    rw [hw, hb, hc]
    have hcomm : S.mult * S.q = S.q * S.mult := Nat.mul_comm _ _
    omega
  · -- Above the threshold: `b_x = q - 1` and `x ≥ m - rho`, so
    -- `w_x = x + m * (q-1) ≥ (m - rho) + m * (q-1) = q * m - rho = c`.
    have hgt : rstar S < x := Nat.lt_of_not_ge hle
    have hb : bcoef S x = S.q - 1 := by
      unfold bcoef
      rw [if_neg hle]
    have hge : S.mult - S.rho ≤ x := (rstar_lt_iff hxm).1 hgt
    -- `m * (q - 1) + m = m * q`.
    have hsplit : S.mult * (S.q - 1) + S.mult = S.mult * S.q := by
      calc S.mult * (S.q - 1) + S.mult
          = S.mult * (S.q - 1) + S.mult * 1 := by rw [Nat.mul_one]
        _ = S.mult * ((S.q - 1) + 1) := by rw [Nat.mul_add]
        _ = S.mult * S.q := by rw [Nat.sub_add_cancel hq1]
    have hcomm : S.mult * S.q = S.q * S.mult := Nat.mul_comm _ _
    have hsum : S.mult * (S.q - 1) + (S.mult - S.rho) =
        S.q * S.mult - S.rho := by omega
    rw [hw, hb, hc]
    omega

/-- Unordered pairs of nonzero residues with Apéry sum `w_r`: the elemen-
tary relation between `i + j` and `r`. -/
lemma add_eq_r_add_eps_mul {S : NS} {i j r : ℕ}
    (hi : i < S.mult) (hj : j < S.mult) (hr : r < S.mult)
    (hwij : aperyW S i + aperyW S j = aperyW S r) :
    (i + j) % S.mult = r ∧
      i + j = r + (if S.mult ≤ i + j then 1 else 0) * S.mult := by
  -- Reduce the Apéry identity modulo `m`.
  have hmod : (i + j) % S.mult = r := by
    have h1 := congrArg (fun x : ℕ => x % S.mult) hwij
    rw [Nat.add_mod, aperyW_mod hi, aperyW_mod hj, aperyW_mod hr] at h1
    -- Now `h1 : (i + j) % m = r`.
    exact h1
  refine ⟨hmod, ?_⟩
  -- Write `i + j = m * q + r`; since `i, j < m`, the quotient is `0` or `1`.
  have hdm := Nat.div_add_mod (i + j) S.mult
  rw [hmod] at hdm
  have hlt2 : (i + j) / S.mult < 2 := by
    rw [Nat.div_lt_iff_lt_mul S.mult_pos]
    -- `i + j < 2 * m`.
    have hi' : i + 1 ≤ S.mult := Nat.succ_le_of_lt hi
    have hj' : j + 1 ≤ S.mult := Nat.succ_le_of_lt hj
    omega
  have hquot : (i + j) / S.mult = if S.mult ≤ i + j then 1 else 0 := by
    split_ifs with h
    · -- If `m ≤ i + j`, the quotient is at least `1`, hence exactly `1`.
      have hge : 1 ≤ (i + j) / S.mult :=
        (Nat.le_div_iff_mul_le S.mult_pos).2 (by simpa using h)
      omega
    · -- Otherwise `i + j < m` and the quotient is `0`.
      have hlt : i + j < S.mult := by omega
      exact Nat.div_eq_of_lt hlt
  rw [hquot] at hdm
  rw [Nat.mul_comm S.mult (if S.mult ≤ i + j then 1 else 0)] at hdm
  omega

/-- Core form of `lem:deficit` with the carry `eps` named explicitly and
related to `i + j` by `heps`.  This keeps the arithmetic in a form where
`omega` and `ring` see a plain natural-number variable. -/
lemma lem_deficit_aux (S : NS) {i j r eps : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hj1 : 1 ≤ j) (hjm : j < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hwij : aperyW S i + aperyW S j = aperyW S r)
    (heps : eps = if S.mult ≤ i + j then 1 else 0) :
    (0 < deficit S i ∧ 0 < deficit S j) ∧
    ((deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
        (S.q : ℤ) + (eps : ℤ) + (deltaBit S r : ℤ) -
          (deltaBit S i : ℤ) - (deltaBit S j : ℤ) ∧
      ((deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
          (S.q : ℤ) - 1 ∨
        (deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
          (S.q : ℤ) ∨
        (deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
          (S.q : ℤ) + 1)) ∧
    ((eps = 0 → 1 ≤ deltaBit S i + deltaBit S j → deltaBit S r = 1) ∧
     (eps = 1 → ¬(deltaBit S i = 1 ∧ deltaBit S j = 1) → deltaBit S r = 0)) := by
  -- The residue relation and its two cases.
  obtain ⟨hmod, hijNat⟩ := add_eq_r_add_eps_mul him hjm hrm hwij
  have hq1 : 1 ≤ S.q := S.q_pos
  have hrho_le : S.rho ≤ S.mult - 2 := rho_le_mult_sub_two S
  have heps_le : eps ≤ 1 := by
    rw [heps]
    split_ifs <;> omega
  have heps_zero_iff : eps = 0 ↔ i + j < S.mult := by
    by_cases h : S.mult ≤ i + j
    · -- In this branch `eps = 1`, so both sides are false.
      have he1 : eps = 1 := by rw [heps, if_pos h]
      have hlt : ¬ (i + j < S.mult) := by omega
      simp [he1, hlt]
    · -- In this branch `eps = 0` and `i + j < m`.
      have he0 : eps = 0 := by rw [heps, if_neg h]
      have hlt : i + j < S.mult := by omega
      simp [he0, hlt]
  have heps_one_iff : eps = 1 ↔ S.mult ≤ i + j := by
    by_cases h : S.mult ≤ i + j
    · have he1 : eps = 1 := by rw [heps, if_pos h]
      simp [he1, h]
    · have he0 : eps = 0 := by rw [heps, if_neg h]
      have hlt : ¬ (S.mult ≤ i + j) := h
      simp [he0, hlt]
  -- The integer form `i + j = r + eps * m`.
  have hijEps : i + j = r + eps * S.mult := by
    rw [hijNat, ← heps]
  -- The Kunz relation `k_r = k_i + k_j + eps`.
  have hk_eq : kunzK S r = kunzK S i + kunzK S j + eps := by
    have hwEq := hwij
    rw [aperyW_eq_residue_add_mul_kunzK him,
      aperyW_eq_residue_add_mul_kunzK hjm,
      aperyW_eq_residue_add_mul_kunzK hrm] at hwEq
    -- Rewrite the left side as `(i + j) + m * (k_i + k_j)`.
    have hL : i + S.mult * kunzK S i + (j + S.mult * kunzK S j) =
        (i + j) + S.mult * (kunzK S i + kunzK S j) := by
      rw [Nat.mul_add]
      ring
    rw [hL, hijEps] at hwEq
    -- Substitute `i + j = r + eps * m` and collect.
    have hEq2 : r + S.mult * (kunzK S i + kunzK S j + eps) =
        r + S.mult * kunzK S r := by
      have hstep : r + eps * S.mult + S.mult * (kunzK S i + kunzK S j) =
          r + S.mult * (kunzK S i + kunzK S j + eps) := by
        rw [Nat.mul_comm eps S.mult, Nat.mul_add]
        ring
      rw [← hstep]
      ring_nf at hwEq ⊢
      linarith
    have hcancel : S.mult * (kunzK S i + kunzK S j + eps) =
        S.mult * kunzK S r := Nat.add_left_cancel hEq2
    exact (Nat.eq_of_mul_eq_mul_left S.mult_pos hcancel).symm
  -- The deficit identity in `ℤ`.
  have hdi_cast : (deficit S i : ℤ) =
      (bcoef S i : ℤ) - (kunzK S i : ℤ) := by
    unfold deficit
    exact Nat.cast_sub (kunzK_le_bcoef hi1 him)
  have hdj_cast : (deficit S j : ℤ) =
      (bcoef S j : ℤ) - (kunzK S j : ℤ) := by
    unfold deficit
    exact Nat.cast_sub (kunzK_le_bcoef hj1 hjm)
  have hdr_cast : (deficit S r : ℤ) =
      (bcoef S r : ℤ) - (kunzK S r : ℤ) := by
    unfold deficit
    exact Nat.cast_sub (kunzK_le_bcoef hr1 hrm)
  have hbZ : ∀ x : ℕ, (bcoef S x : ℤ) =
      (S.q : ℤ) - (deltaBit S x : ℤ) := by
    intro x
    rw [bcoef_eq_q_sub_deltaBit]
    have hle : deltaBit S x ≤ S.q := le_trans (deltaBit_le_one S x) S.q_pos
    exact Nat.cast_sub hle
  have hkZ : (kunzK S r : ℤ) =
      (kunzK S i : ℤ) + (kunzK S j : ℤ) + (eps : ℤ) := by
    exact_mod_cast hk_eq
  have hmain : (deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
      (S.q : ℤ) + (eps : ℤ) + (deltaBit S r : ℤ) -
        (deltaBit S i : ℤ) - (deltaBit S j : ℤ) := by
    rw [hdi_cast, hdj_cast, hdr_cast, hbZ i, hbZ j, hbZ r]
    linarith
  -- `δ_x = 1 → r* < x`, and `δ_x = 0 → x ≤ r*`.
  have hδ_one : ∀ x : ℕ, deltaBit S x = 1 → rstar S < x := by
    intro x hx
    by_contra hnot
    have hle : x ≤ rstar S := by omega
    have hzero := deltaBit_zero_of_le_rstar hle
    omega
  have hδ_zero : ∀ x : ℕ, deltaBit S x = 0 → x ≤ rstar S := by
    intro x hx
    by_contra hnot
    have hgt : rstar S < x := by omega
    have hone := deltaBit_one_of_gt_rstar hgt
    omega
  -- Order implications.
  have himp1 : eps = 0 → 1 ≤ deltaBit S i + deltaBit S j → deltaBit S r = 1 := by
    intro heps0 hsum
    have hsmall : i + j < S.mult := heps_zero_iff.mp heps0
    have hif0 : (if S.mult ≤ i + j then 1 else 0) = 0 := by
      rw [if_neg (by omega)]
    have hr_eq : r = i + j := by
      rw [hijNat, hif0]
      omega
    have hδi := deltaBit_le_one S i
    have hδj := deltaBit_le_one S j
    have hcase : deltaBit S i = 1 ∨ deltaBit S j = 1 := by omega
    have hr_gt : rstar S < r := by
      rcases hcase with hiδ | hjδ
      · have hgt := hδ_one i hiδ
        omega
      · have hgt := hδ_one j hjδ
        omega
    exact deltaBit_one_of_gt_rstar hr_gt
  have himp2 : eps = 1 → ¬(deltaBit S i = 1 ∧ deltaBit S j = 1) →
      deltaBit S r = 0 := by
    intro heps1 hnotboth
    have hbig : S.mult ≤ i + j := heps_one_iff.mp heps1
    have hif1 : (if S.mult ≤ i + j then 1 else 0) = 1 := by
      rw [if_pos hbig]
    have hr_add : i + j = r + S.mult := by
      rw [hijNat, hif1, Nat.one_mul]
    have hδi := deltaBit_le_one S i
    have hδj := deltaBit_le_one S j
    have hcase : deltaBit S i = 0 ∨ deltaBit S j = 0 := by omega
    have hr_le : r ≤ rstar S := by
      rcases hcase with hiδ | hjδ
      · have hle := hδ_zero i hiδ
        unfold rstar at hle ⊢
        omega
      · have hle := hδ_zero j hjδ
        unfold rstar at hle ⊢
        omega
    exact deltaBit_zero_of_le_rstar hr_le
  -- Positivity of `d_i` and `d_j`.
  have hdi_pos : 0 < deficit S i := by
    by_contra hzero
    have hd0 : deficit S i = 0 := by omega
    have hwi_ge : S.conductor ≤ aperyW S i :=
      aperyW_ge_conductor_of_deficit_zero hi1 him hd0
    have hwj_pos : 0 < aperyW S j := by
      have hw := aperyW_eq_residue_add_mul_kunzK hjm
      have hkpos := kunzK_pos_of_pos hj1 hjm
      have hmul : S.mult ≤ S.mult * kunzK S j := by
        simpa using Nat.mul_le_mul_left S.mult hkpos
      omega
    have hwj_ge : S.mult ≤ aperyW S j :=
      S.mult_le (aperyW_mem hjm) hwj_pos
    have hwr_lt : aperyW S r < S.conductor + S.mult := by
      have hle := S.apery_le_frob_add_mult (aperyW_apery hrm)
      have hc : S.frob + S.mult = S.conductor + S.mult - 1 :=
        S.conductor_add_mult_sub_one.symm
      have hcpos := S.conductor_pos
      omega
    omega
  have hdj_pos : 0 < deficit S j := by
    by_contra hzero
    have hd0 : deficit S j = 0 := by omega
    have hwj_ge : S.conductor ≤ aperyW S j :=
      aperyW_ge_conductor_of_deficit_zero hj1 hjm hd0
    have hwi_pos : 0 < aperyW S i := by
      have hw := aperyW_eq_residue_add_mul_kunzK him
      have hkpos := kunzK_pos_of_pos hi1 him
      have hmul : S.mult ≤ S.mult * kunzK S i := by
        simpa using Nat.mul_le_mul_left S.mult hkpos
      omega
    have hwi_ge : S.mult ≤ aperyW S i :=
      S.mult_le (aperyW_mem him) hwi_pos
    have hwr_lt : aperyW S r < S.conductor + S.mult := by
      have hle := S.apery_le_frob_add_mult (aperyW_apery hrm)
      have hc : S.frob + S.mult = S.conductor + S.mult - 1 :=
        S.conductor_add_mult_sub_one.symm
      have hcpos := S.conductor_pos
      omega
    omega
  -- The `η` expression and its range.
  let η : ℤ := (eps : ℤ) + (deltaBit S r : ℤ) -
    (deltaBit S i : ℤ) - (deltaBit S j : ℤ)
  have hη_val : (deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
      (S.q : ℤ) + η := by
    unfold η; linarith [hmain]
  have hη_range : η = -1 ∨ η = 0 ∨ η = 1 := by
    have hε : eps = 0 ∨ eps = 1 := by omega
    have hδi : deltaBit S i = 0 ∨ deltaBit S i = 1 := by
      have := deltaBit_le_one S i; omega
    have hδj : deltaBit S j = 0 ∨ deltaBit S j = 1 := by
      have := deltaBit_le_one S j; omega
    have hδr : deltaBit S r = 0 ∨ deltaBit S r = 1 := by
      have := deltaBit_le_one S r; omega
    rcases hε with h0 | h1
    · -- `eps = 0`.
      rcases hδi with hi0 | hi1 <;> rcases hδj with hj0 | hj1
      · rcases hδr with hr0 | hr1
        · right; left; simp [η, h0, hi0, hj0, hr0]
        · right; right; simp [η, h0, hi0, hj0, hr1]
      · rcases hδr with hr0 | hr1
        · left; simp [η, h0, hi0, hj1, hr0]
        · right; left; simp [η, h0, hi0, hj1, hr1]
      · rcases hδr with hr0 | hr1
        · left; simp [η, h0, hi1, hj0, hr0]
        · right; left; simp [η, h0, hi1, hj0, hr1]
      · have hr1 : deltaBit S r = 1 := himp1 h0 (by omega)
        left; simp [η, h0, hi1, hj1, hr1]
    · -- `eps = 1`.
      by_cases hboth : deltaBit S i = 1 ∧ deltaBit S j = 1
      · rcases hboth with ⟨hi1', hj1'⟩
        rcases hδr with hr0 | hr1
        · left; simp [η, h1, hi1', hj1', hr0]
        · right; left; simp [η, h1, hi1', hj1', hr1]
      · have hr0 : deltaBit S r = 0 := himp2 h1 hboth
        rcases hδi with hi0 | hi1' <;> rcases hδj with hj0 | hj1'
        · right; right; simp [η, h1, hi0, hj0, hr0]
        · right; left; simp [η, h1, hi0, hj1', hr0]
        · right; left; simp [η, h1, hi1', hj0, hr0]
        · exact absurd ⟨hi1', hj1'⟩ hboth
  refine ⟨⟨hdi_pos, hdj_pos⟩, ⟨hmain, ?_⟩, himp1, himp2⟩
  -- The value lies in `{q-1, q, q+1}`.
  rcases hη_range with h | h | h
  · left; rw [hη_val, h]; try linarith
  · right; left; rw [hη_val, h]; try linarith
  · right; right; rw [hη_val, h]; try linarith

/-- **Lemma `lem:deficit`** (Paper 9, Section `sec:sparse`): if
`w_i + w_j = w_r` for `1 ≤ i, j, r ≤ m-1`, with `ε = 1` when `i+j ≥ m` and
`ε = 0` otherwise, then `d_i, d_j > 0`, the deficit identity holds and its
value lies in `{q-1, q, q+1}`, together with the order implications. -/
theorem lem_deficit (S : NS) {i j r : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hj1 : 1 ≤ j) (hjm : j < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hwij : aperyW S i + aperyW S j = aperyW S r) :
    let eps : ℕ := if S.mult ≤ i + j then 1 else 0
    (0 < deficit S i ∧ 0 < deficit S j) ∧
    ((deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
        (S.q : ℤ) + (eps : ℤ) + (deltaBit S r : ℤ) -
          (deltaBit S i : ℤ) - (deltaBit S j : ℤ) ∧
      ((deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
          (S.q : ℤ) - 1 ∨
        (deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
          (S.q : ℤ) ∨
        (deficit S i : ℤ) + (deficit S j : ℤ) - (deficit S r : ℤ) =
          (S.q : ℤ) + 1)) ∧
    ((eps = 0 → 1 ≤ deltaBit S i + deltaBit S j → deltaBit S r = 1) ∧
     (eps = 1 → ¬(deltaBit S i = 1 ∧ deltaBit S j = 1) → deltaBit S r = 0)) := by
  dsimp only
  exact lem_deficit_aux S hi1 him hj1 hjm hr1 hrm hwij rfl

end Paper9
end NumericalSemigroup
