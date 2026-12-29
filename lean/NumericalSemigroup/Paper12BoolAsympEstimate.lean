import NumericalSemigroup.Paper12BoolPackage
import NumericalSemigroup.Paper12BoolBridge

/-!
# Paper 12: the two leading asymptotic equivalences of `thm:boolasymp`

This module proves `thm:boolasymp` unconditionally for every fixed `n ≥ 3`.
The key ingredient is the exact maximizer formula for the continuous weight
maximum `M_r(q) = max_{1 ≤ k ≤ q} (q-k) C(k+r,r)`:
the ratio `weightTerm r q (k+1) / weightTerm r q k` shows that the unique
maximizer is `k = floor (r(q-1)/(r+1))`.  From the exact formula we obtain the
difference `M_r(q) - M_r(q-1)` up to `o(q^r)`; this is what allows the
consecutive subtraction in `Slack_q(n) = Delta_q(n) - Delta_{q-1}(n)`.

Outline:
* `asymWeightMax_eq`: exact maximizer formula for `M_r(q)`.
* `asymWeightMax_diff`: two-case formula for `M_r(q) - M_r(q-1)`.
* `asymWeightMax_diff_tendsto`: its normalized limit `c_r (r+1)` as `q → ∞`.
* `slack_isEquivalent`: the `Slack` estimate, controlling the error between
  `max_k ((q-k)(C(k+r,r) - n^2))` and `M_r(q)` by `O(q)`.
* `maxF_isEquivalent_proved`: the `maxF` estimate from the same weight maximum
  with `r = n-2`.
* `thm_boolasymp_unconditional`: assembly of `BoolAsympStatement`.
-/

open scoped BigOperators
open Finset Filter Asymptotics Topology
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace Paper12Boolean

noncomputable section

/-- The real weight summand `(q-k) * C(k+r,r)`. -/
def asymWeightTerm (r q k : ℕ) : ℝ :=
  ((q : ℝ) - (k : ℝ)) * (Nat.choose (k + r) r : ℝ)

/-- The real weight maximum over `1 ≤ k ≤ q`. -/
noncomputable def asymWeightMax (r q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
      (fun k => asymWeightTerm r q k)
  else 0

/-- The exact maximizer `floor (r*q/(r+1))`. -/
def asymWeightIndex (r q : ℕ) : ℕ :=
  (r * q) / (r + 1)

/-- Binomial ratio `C(k+1+r,r) * (k+1) = C(k+r,r) * (k+r+1)` in `ℝ`. -/
lemma asym_choose_succ_ratio (k r : ℕ) :
    (Nat.choose (k + 1 + r) r : ℝ) * ((k : ℝ) + 1) =
      (Nat.choose (k + r) r : ℝ) * ((k : ℝ) + (r : ℝ) + 1) := by
  have h := Nat.choose_mul_succ_eq (k + r) r
  have hsub : k + r + 1 - r = k + 1 := by omega
  rw [hsub] at h
  have hR : (Nat.choose (k + r) r : ℝ) * ((k : ℝ) + (r : ℝ) + 1) =
      (Nat.choose (k + r + 1) r : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast h
  have hidx : k + 1 + r = k + r + 1 := by omega
  rw [hidx]
  exact hR.symm

/-- One-step identity for the weight summand. -/
lemma asymWeightTerm_step {r q k : ℕ} (hk : 1 ≤ k) :
    asymWeightTerm r q (k + 1) - asymWeightTerm r q k =
      (Nat.choose (k + r) r : ℝ) *
        (((r : ℝ) * (q : ℝ) - ((r : ℝ) + 1) * ((k : ℝ) + 1)) /
          ((k : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hkpos
  have hratio := asym_choose_succ_ratio k r
  have hB : (Nat.choose (k + 1 + r) r : ℝ) =
      (Nat.choose (k + r) r : ℝ) *
        (((k : ℝ) + (r : ℝ) + 1) / ((k : ℝ) + 1)) := by
    field_simp [hkne]
    linarith [hratio]
  unfold asymWeightTerm
  have hcast : ((q : ℝ) - ((k + 1 : ℕ) : ℝ)) = (q : ℝ) - (k : ℝ) - 1 := by
    push_cast
    ring
  rw [hcast, hB]
  field_simp [hkne]
  ring

/-- Nonnegative step when `(r+1)(k+1) ≤ r(q-1)`. -/
lemma asymWeightTerm_step_nonneg {r q k : ℕ} (hk : 1 ≤ k)
    (hle : ((r : ℝ) + 1) * ((k : ℝ) + 1) ≤ (r : ℝ) * (q : ℝ)) :
    0 ≤ asymWeightTerm r q (k + 1) - asymWeightTerm r q k := by
  rw [asymWeightTerm_step hk]
  apply mul_nonneg (Nat.cast_nonneg _)
  exact div_nonneg (by linarith) (by positivity)

/-- Negative step when `r(q-1) < (r+1)(k+1)`. -/
lemma asymWeightTerm_step_neg {r q k : ℕ} (hk : 1 ≤ k)
    (hlt : (r : ℝ) * (q : ℝ) < ((r : ℝ) + 1) * ((k : ℝ) + 1)) :
    asymWeightTerm r q (k + 1) - asymWeightTerm r q k < 0 := by
  rw [asymWeightTerm_step hk]
  have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  apply mul_neg_of_pos_of_neg (by exact_mod_cast Nat.choose_pos (by omega : r ≤ k + r))
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- Membership of the candidate maximizer for `q ≥ 2`, `r ≥ 1`. -/
lemma asymWeightIndex_mem {r q : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    1 ≤ asymWeightIndex r q ∧ asymWeightIndex r q ≤ q - 1 := by
  unfold asymWeightIndex
  have hb : 0 < r + 1 := by omega
  constructor
  · apply Nat.div_pos
    · -- `r + 1 ≤ r * q`
      have hq2 : 2 ≤ q := hq
      calc
        r + 1 ≤ 2 * r := by omega
        _ = r * 2 := by ring
        _ ≤ r * q := Nat.mul_le_mul_left r hq2
    · exact hb
  · have hlt : r * q < q * (r + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q r]
      exact Nat.lt_add_of_pos_right (by omega)
    have hKlt : r * q / (r + 1) < q :=
      (Nat.div_lt_iff_lt_mul hb).2 hlt
    omega

/-- If `k ≤ K = floor(rq/(r+1))`, then the weight increases from `k` to `K`. -/
lemma asymWeightTerm_le_index_left {r q k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ asymWeightIndex r q) :
    asymWeightTerm r q k ≤ asymWeightTerm r q (asymWeightIndex r q) := by
  set K := asymWeightIndex r q
  have hmul : (r + 1) * K ≤ r * q := by
    dsimp [K, asymWeightIndex]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (r * q) (r + 1)
  refine Nat.le_induction (m := k)
    (motive := fun j _ => j ≤ K → asymWeightTerm r q k ≤ asymWeightTerm r q j)
    (fun _ => le_rfl) ?_ K hkK le_rfl
  intro j hj ih hjK
  apply le_trans (ih (by omega))
  have hnat : (r + 1) * (j + 1) ≤ r * q := by
    exact le_trans (Nat.mul_le_mul_left (r + 1) (by omega)) hmul
  have hle : ((r : ℝ) + 1) * ((j : ℝ) + 1) ≤ (r : ℝ) * (q : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at hcast
    exact hcast
  have hnonneg := asymWeightTerm_step_nonneg (r := r) (q := q) (k := j) (by omega) hle
  linarith

/-- If `K = floor(rq/(r+1)) ≤ k ≤ q`, then the weight decreases from `K` to `k`. -/
lemma asymWeightTerm_le_index_right {r q k : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hkq : k ≤ q) (hKk : asymWeightIndex r q ≤ k) :
    asymWeightTerm r q k ≤ asymWeightTerm r q (asymWeightIndex r q) := by
  set K := asymWeightIndex r q
  have hK1 : 1 ≤ K := (asymWeightIndex_mem hr hq).1
  have hstrict : r * q < (r + 1) * (K + 1) := by
    dsimp [K, asymWeightIndex]
    have hmod := Nat.mod_lt (r * q) (by omega : 0 < r + 1)
    have hdiv := Nat.div_add_mod (r * q) (r + 1)
    calc
      r * q = (r + 1) * (r * q / (r + 1)) + r * q % (r + 1) := hdiv.symm
      _ < (r + 1) * (r * q / (r + 1)) + (r + 1) := Nat.add_lt_add_left hmod _
      _ = (r + 1) * (r * q / (r + 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
  refine Nat.le_induction (m := K)
    (motive := fun j _ => j ≤ k → asymWeightTerm r q j ≤ asymWeightTerm r q K)
    (fun _ => le_rfl) ?_ k hKk le_rfl
  intro j hj ih hjk
  have hjltq : j < q := by omega
  have hltR : (r : ℝ) * (q : ℝ) < ((r : ℝ) + 1) * ((j : ℝ) + 1) := by
    have hnat : (r + 1) * (K + 1) ≤ (r + 1) * (j + 1) :=
      Nat.mul_le_mul_left (r + 1) (by omega)
    have hnat2 : r * q < (r + 1) * (j + 1) := lt_of_lt_of_le hstrict hnat
    have hcast := (Nat.cast_lt (α := ℝ)).2 hnat2
    push_cast at hcast
    exact hcast
  have hneg := asymWeightTerm_step_neg (r := r) (q := q) (k := j) (by omega) hltR
  have hdec : asymWeightTerm r q (j + 1) ≤ asymWeightTerm r q j := by linarith
  exact le_trans hdec (ih (by omega))

/-- Exact maximizer formula for the weight maximum: for `r ≥ 1` and `q ≥ 2`,
`weightMax r q` is attained at `floor(rq/(r+1))`. -/
theorem asymWeightMax_eq {r q : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    asymWeightMax r q = asymWeightTerm r q (asymWeightIndex r q) := by
  set K := asymWeightIndex r q
  have hKmem : K ∈ Finset.Icc 1 q := by
    have h := asymWeightIndex_mem hr hq
    rw [Finset.mem_Icc]
    omega
  unfold asymWeightMax
  rw [dite_eq_left (by omega : 1 ≤ q)]
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
    by_cases hkK : k ≤ K
    · exact asymWeightTerm_le_index_left hk1 hkK
    · have hKk : K ≤ k := by omega
      exact asymWeightTerm_le_index_right hr hq hkq hKk
  · exact Finset.le_sup' (fun k => asymWeightTerm r q k) hKmem


/-- The floor index increases by zero or one when `q` increases by one. -/
lemma asymWeightIndex_step_cases {r q : ℕ} (hq : 2 ≤ q) :
    asymWeightIndex r q = asymWeightIndex r (q - 1) ∨
      asymWeightIndex r q = asymWeightIndex r (q - 1) + 1 := by
  unfold asymWeightIndex
  set K := r * q / (r + 1)
  set Kp := r * (q - 1) / (r + 1)
  have hb : 0 < r + 1 := by omega
  have hA : r * q = r * (q - 1) + r := by
    have hq1 : q - 1 + 1 = q := by omega
    calc
      r * q = r * (q - 1 + 1) := by rw [hq1]
      _ = r * (q - 1) + r := by rw [Nat.mul_add, Nat.mul_one]
  have hdivA := Nat.div_add_mod (r * q) (r + 1)
  have hdivB := Nat.div_add_mod (r * (q - 1)) (r + 1)
  have hmodB := Nat.mod_lt (r * (q - 1)) hb
  have hAlt : r * q < (r + 1) * (Kp + 2) := by
    -- `r(q-1) < (r+1)(Kp+1)` and add `r`.
    have hBlt : r * (q - 1) < (r + 1) * (Kp + 1) := by
      have hdivB' := Nat.div_add_mod (r * (q - 1)) (r + 1)
      change (r + 1) * (r * (q - 1) / (r + 1)) + r * (q - 1) % (r + 1) =
        r * (q - 1) at hdivB'
      calc
        r * (q - 1) = (r + 1) * Kp + r * (q - 1) % (r + 1) := hdivB'.symm
        _ < (r + 1) * Kp + (r + 1) := Nat.add_lt_add_left hmodB _
        _ = (r + 1) * (Kp + 1) := by rw [Nat.mul_add, Nat.mul_one]
    calc
      r * q = r * (q - 1) + r := hA
      _ < (r + 1) * (Kp + 1) + r := Nat.add_lt_add_right hBlt r
      _ < (r + 1) * (Kp + 1) + (r + 1) := by omega
      _ = (r + 1) * (Kp + 2) := by ring
  have hKlt : K < Kp + 2 := by
    rw [Nat.div_lt_iff_lt_mul hb]
    rw [Nat.mul_comm (Kp + 2) (r + 1)]
    exact hAlt
  have hKle : Kp ≤ K := by
    apply Nat.div_le_div_right
    omega
  omega

/-- Same-index case of the weight-max difference. -/
lemma asymWeightMax_diff_same {r q : ℕ} (hr : 1 ≤ r) (hq : 3 ≤ q)
    (h : asymWeightIndex r q = asymWeightIndex r (q - 1)) :
    asymWeightMax r q - asymWeightMax r (q - 1) =
      (Nat.choose (asymWeightIndex r q + r) r : ℝ) := by
  rw [asymWeightMax_eq hr (by omega), asymWeightMax_eq hr (by omega)]
  unfold asymWeightTerm
  rw [← h]
  have hqeq : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
    have hcast : ((q : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  rw [hqeq]
  ring

/-- Jump case of the weight-max difference. -/
lemma asymWeightMax_diff_jump {r q : ℕ} (hr : 1 ≤ r) (hq : 3 ≤ q)
    (h : asymWeightIndex r q = asymWeightIndex r (q - 1) + 1) :
    asymWeightMax r q - asymWeightMax r (q - 1) =
      ((q : ℝ) - (asymWeightIndex r q : ℝ)) *
        (Nat.choose (asymWeightIndex r q - 1 + r) (r - 1) : ℝ) := by
  set K := asymWeightIndex r q
  have hK1 : 1 ≤ K := (asymWeightIndex_mem hr (by omega)).1
  have hqcast : ((q : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hqp : (q - 1 : ℕ) - (asymWeightIndex r (q - 1)) = q - K := by omega
  rw [asymWeightMax_eq hr (by omega), asymWeightMax_eq hr (by omega)]
  unfold asymWeightTerm
  have hKp : asymWeightIndex r (q - 1) = K - 1 := by omega
  rw [hKp]
  -- Rewrite the subtraction `(q-1) - (K-1) = q-K` in ℕ and casts.
  have hq1cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hK1cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub hK1]; norm_num
  rw [hq1cast, hK1cast]
  -- Pascal difference of binomials.
  have hpascal : (Nat.choose (K + r) r : ℝ) =
      (Nat.choose (K - 1 + r) r : ℝ) + (Nat.choose (K - 1 + r) (r - 1) : ℝ) := by
    have hps := Nat.choose_succ_succ (K - 1 + r) (r - 1)
    have hidx : (K - 1 + r).succ = K + r := by omega
    have hk : (r - 1).succ = r := by omega
    rw [hidx, hk] at hps
    have hpsR : (Nat.choose (K + r) r : ℝ) =
        (Nat.choose (K - 1 + r) (r - 1) : ℝ) +
          (Nat.choose (K - 1 + r) r : ℝ) := by exact_mod_cast hps
    linarith
  rw [hpascal]
  ring



/-- Bounds for the normalized floor index: `K/q` lies between
`r(q-1)/((r+1)q)` and `r/(r+1)`. -/
lemma asymWeightIndex_div_bounds {r q : ℕ} (hq : 1 ≤ q) :
    (r : ℝ) * ((q : ℝ) - 1) / (((r : ℝ) + 1) * (q : ℝ)) ≤
        (asymWeightIndex r q : ℝ) / (q : ℝ) ∧
      (asymWeightIndex r q : ℝ) / (q : ℝ) ≤ (r : ℝ) / ((r : ℝ) + 1) := by
  set K := asymWeightIndex r q
  have hb : 0 < r + 1 := by omega
  have hdiv := Nat.div_add_mod (r * q) (r + 1)
  have hmod := Nat.mod_lt (r * q) hb
  have hKle : (r + 1) * K ≤ r * q := by
    dsimp [K, asymWeightIndex]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (r * q) (r + 1)
  have hKge : r * q ≤ (r + 1) * K + r := by
    dsimp [K, asymWeightIndex]
    have : (r * q) % (r + 1) ≤ r := by omega
    omega
  constructor
  · -- Lower bound.
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hbpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hgeR : (r : ℝ) * (q : ℝ) ≤ ((r : ℝ) + 1) * (K : ℝ) + (r : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hKge
      push_cast at this
      exact this
    rw [div_le_div_iff₀ (mul_pos hbpos hqpos) hqpos]
    -- Cross-multiply and use `hgeR`.
    nlinarith [hgeR, hqpos, hbpos]
  · -- Upper bound.
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hbpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hleR : ((r : ℝ) + 1) * (K : ℝ) ≤ (r : ℝ) * (q : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 hKle
      push_cast at this
      exact this
    rw [div_le_div_iff₀ hqpos hbpos]
    nlinarith [hleR]

/-- The normalized floor index tends to `r/(r+1)`. -/
lemma tendsto_asymWeightIndex_div (r : ℕ) :
    Tendsto (fun q : ℕ => (asymWeightIndex r q : ℝ) / (q : ℝ)) atTop
      (𝓝 ((r : ℝ) / ((r : ℝ) + 1))) := by
  set L : ℝ := (r : ℝ) / ((r : ℝ) + 1)
  have hL : Tendsto (fun q : ℕ => L - L * ((q : ℝ)⁻¹)) atTop (𝓝 L) := by
    have hinv : Tendsto (fun q : ℕ => ((q : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun q : ℕ => L * ((q : ℝ)⁻¹)) atTop (𝓝 (L * 0)) :=
      tendsto_const_nhds.mul hinv
    have hsub : Tendsto (fun q : ℕ => L - L * ((q : ℝ)⁻¹)) atTop (𝓝 (L - L * 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).sub hmul
    simpa using hsub
  have hU : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hb := asymWeightIndex_div_bounds (r := r) hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hLexpr : (r : ℝ) / ((r : ℝ) + 1) -
        (r : ℝ) / ((r : ℝ) + 1) * ((q : ℝ)⁻¹) =
        (r : ℝ) * ((q : ℝ) - 1) / (((r : ℝ) + 1) * (q : ℝ)) := by
      field_simp [hq0]
    rw [hLexpr]
    exact hb.1
  · filter_upwards [eventually_ge_atTop 1] with q hq
    exact (asymWeightIndex_div_bounds (r := r) hq).2

/-- A shifted normalized ratio keeps the same limit. -/
lemma tendsto_shift_div {f : ℕ → ℕ} {c : ℝ}
    (hf : Tendsto (fun q : ℕ => (f q : ℝ) / (q : ℝ)) atTop (𝓝 c)) (K : ℝ) :
    Tendsto (fun q : ℕ => ((f q : ℝ) + K) / (q : ℝ)) atTop (𝓝 c) := by
  have hinv : Tendsto (fun q : ℕ => K / (q : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun q : ℕ => K * ((q : ℝ)⁻¹)) atTop (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h
  have hsum : Tendsto (fun q : ℕ => (f q : ℝ) / (q : ℝ) + K / (q : ℝ))
      atTop (𝓝 (c + 0)) := hf.add hinv
  have hsum' : Tendsto (fun q : ℕ => (f q : ℝ) / (q : ℝ) + K / (q : ℝ))
      atTop (𝓝 c) := by simpa using hsum
  simpa [add_div] using hsum'

/-- Asymptotics of a binomial with linearly growing upper index:
if `f q / q → c > 0`, then `C(f q + a, r) / q^r → c^r / r!`. -/
lemma choose_linear_div_pow_tendsto {f : ℕ → ℕ} {c : ℝ} {a r : ℕ}
    (hr : 1 ≤ r)
    (hf : Tendsto (fun q : ℕ => (f q : ℝ) / (q : ℝ)) atTop (𝓝 c))
    (hc : 0 < c) :
    Tendsto (fun q : ℕ => (Nat.choose (f q + a) r : ℝ) / (q : ℝ) ^ r) atTop
      (𝓝 (c ^ r / (Nat.factorial r : ℝ))) := by
  -- Eventual lower bound on `f q`: `(c/2) q ≤ f q`.
  have hpos : 0 < c / 2 := half_pos hc
  have hfbig : ∀ᶠ q : ℕ in atTop, c / 2 < (f q : ℝ) / (q : ℝ) := by
    rw [Metric.tendsto_atTop] at hf
    obtain ⟨N, hN⟩ := hf (c / 2) hpos
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with q hNq hq1
    have hd := hN q hNq
    rw [Real.dist_eq] at hd
    have := (abs_lt.mp hd).1
    linarith
  -- Eventual `r ≤ f q + a + 1`, ensuring the lower binomial bound has no truncation.
  have hqbig : ∀ᶠ q : ℕ in atTop, (2 * ((r : ℝ) + (a : ℝ) + 1)) / c ≤ (q : ℝ) := by
    have htop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    exact htop.eventually (eventually_ge_atTop ((2 * ((r : ℝ) + (a : ℝ) + 1)) / c))
  have hge : ∀ᶠ q : ℕ in atTop, (r : ℕ) ≤ f q + a + 1 := by
    filter_upwards [hfbig, hqbig, eventually_ge_atTop 1] with q hbig hq hq1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hmul : (f q : ℝ) > (c / 2) * (q : ℝ) := by
      have := mul_lt_mul_of_pos_right hbig hqpos
      field_simp [ne_of_gt hqpos] at this
      linarith
    have hlow : (r : ℝ) + (a : ℝ) + 1 ≤ (c / 2) * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq (le_of_lt hpos)
      have hc' : c / 2 * ((2 * ((r : ℝ) + (a : ℝ) + 1)) / c) = (r : ℝ) + (a : ℝ) + 1 := by
        field_simp [ne_of_gt hc]
      linarith
    have hrle : (r : ℝ) ≤ (f q : ℝ) + (a : ℝ) + 1 := by linarith
    exact_mod_cast hrle
  -- Squeeze between lower and upper binomial bounds.
  have hlow_lim : Tendsto (fun q : ℕ =>
      (((f q : ℝ) + ((a : ℝ) + 1 - (r : ℝ))) / (q : ℝ)) ^ r /
        (Nat.factorial r : ℝ)) atTop
      (𝓝 (c ^ r / (Nat.factorial r : ℝ))) := by
    have hs := tendsto_shift_div hf ((a : ℝ) + 1 - (r : ℝ))
    exact (hs.pow r).div_const _
  have hupp_lim : Tendsto (fun q : ℕ =>
      (((f q : ℝ) + (a : ℝ)) / (q : ℝ)) ^ r /
        (Nat.factorial r : ℝ)) atTop
      (𝓝 (c ^ r / (Nat.factorial r : ℝ))) := by
    have hs := tendsto_shift_div hf (a : ℝ)
    exact (hs.pow r).div_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [hge, eventually_ge_atTop 1] with q hg hq1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqr : (0 : ℝ) < (q : ℝ) ^ r := pow_pos hqpos r
    have hnatcast : (((f q + a + 1 - r : ℕ) : ℝ)) =
        (f q : ℝ) + ((a : ℝ) + 1 - (r : ℝ)) := by
      rw [Nat.cast_sub hg]
      push_cast
      ring
    have hchoose := Nat.pow_le_choose (α := ℝ) r (f q + a)
    rw [hnatcast] at hchoose
    calc
      (((f q : ℝ) + ((a : ℝ) + 1 - (r : ℝ))) / (q : ℝ)) ^ r /
          (Nat.factorial r : ℝ)
          = (((f q : ℝ) + ((a : ℝ) + 1 - (r : ℝ))) ^ r /
              (Nat.factorial r : ℝ)) / (q : ℝ) ^ r := by
            rw [div_pow]
            ring
      _ ≤ (Nat.choose (f q + a) r : ℝ) / (q : ℝ) ^ r :=
            div_le_div_of_nonneg_right hchoose hqr.le
  · filter_upwards [eventually_ge_atTop 1] with q hq1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqr : (0 : ℝ) < (q : ℝ) ^ r := pow_pos hqpos r
    have hchoose := Nat.choose_le_pow_div (α := ℝ) r (f q + a)
    have hupper : (Nat.choose (f q + a) r : ℝ) ≤
        ((f q : ℝ) + (a : ℝ)) ^ r / (Nat.factorial r : ℝ) := by
      have hcast : (((f q + a : ℕ) : ℝ)) = (f q : ℝ) + (a : ℝ) := by push_cast; rfl
      simpa [hcast] using hchoose
    calc
      (Nat.choose (f q + a) r : ℝ) / (q : ℝ) ^ r
          ≤ (((f q : ℝ) + (a : ℝ)) ^ r / (Nat.factorial r : ℝ)) /
              (q : ℝ) ^ r :=
            div_le_div_of_nonneg_right hupper hqr.le
      _ = (((f q : ℝ) + (a : ℝ)) / (q : ℝ)) ^ r /
            (Nat.factorial r : ℝ) := by
            rw [div_pow]
            ring

/-- A binomial with linearly growing upper index is little-`o` of every
strictly higher power. -/
lemma choose_linear_div_pow_tendsto_zero {f : ℕ → ℕ} {c : ℝ} {a r s : ℕ}
    (hrs : r < s)
    (hf : Tendsto (fun q : ℕ => (f q : ℝ) / (q : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun q : ℕ => (Nat.choose (f q + a) r : ℝ) / (q : ℝ) ^ s) atTop
      (𝓝 0) := by
  have hshift := tendsto_shift_div hf (a : ℝ)
  have hpowlim : Tendsto (fun q : ℕ => (((f q : ℝ) + (a : ℝ)) / (q : ℝ)) ^ r) atTop
      (𝓝 (c ^ r)) := hshift.pow r
  have hk : s - r ≠ 0 := by omega
  have hinvpow : Tendsto (fun q : ℕ => (((q : ℝ) ^ (s - r))⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (x ^ (s - r))⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop hk).inv_tendsto_atTop
    exact h1.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun q : ℕ =>
      ((((f q : ℝ) + (a : ℝ)) / (q : ℝ)) ^ r / (Nat.factorial r : ℝ)) *
        (((q : ℝ) ^ (s - r))⁻¹)) atTop (𝓝 0) := by
    have := (hpowlim.div_const (Nat.factorial r : ℝ)).mul hinvpow
    simpa using this
  refine squeeze_zero' ?_ ?_ hprod
  · filter_upwards [eventually_ge_atTop 1] with q hq
    positivity
  · filter_upwards [eventually_ge_atTop 1] with q hq1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hchoose := Nat.choose_le_pow_div (α := ℝ) r (f q + a)
    have hcast : (((f q + a : ℕ) : ℝ)) = (f q : ℝ) + (a : ℝ) := by push_cast; rfl
    rw [hcast] at hchoose
    have hpow : (q : ℝ) ^ s = (q : ℝ) ^ r * (q : ℝ) ^ (s - r) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hrs)]
    have hfact : (0 : ℝ) < (Nat.factorial r : ℝ) := by positivity
    have hqr : (0 : ℝ) < (q : ℝ) ^ r := pow_pos hqpos r
    calc
      (Nat.choose (f q + a) r : ℝ) / (q : ℝ) ^ s
          ≤ (((f q : ℝ) + (a : ℝ)) ^ r / (Nat.factorial r : ℝ)) / (q : ℝ) ^ s :=
            div_le_div_of_nonneg_right hchoose (pow_nonneg hqpos.le s)
      _ = ((((f q : ℝ) + (a : ℝ)) / (q : ℝ)) ^ r / (Nat.factorial r : ℝ)) *
            (((q : ℝ) ^ (s - r))⁻¹) := by
            rw [hpow, div_pow]
            have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
            have hpowne : (q : ℝ) ^ (s - r) ≠ 0 := pow_ne_zero _ hqne
            have hfr : (Nat.factorial r : ℝ) ≠ 0 := ne_of_gt hfact
            field_simp [hqne, hpowne, hfr]



/-- The normalized `(K-1)` also tends to `r/(r+1)`. -/
lemma tendsto_asymWeightIndex_sub_one_div {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun q : ℕ => (((asymWeightIndex r q - 1 : ℕ) : ℝ) / (q : ℝ)))
      atTop (𝓝 ((r : ℝ) / ((r : ℝ) + 1))) := by
  have hinv : Tendsto (fun q : ℕ => (1 : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have h := (tendsto_asymWeightIndex_div r).sub hinv
  have hlim : Tendsto (fun q : ℕ =>
      (asymWeightIndex r q : ℝ) / (q : ℝ) - 1 / (q : ℝ))
      atTop (𝓝 ((r : ℝ) / ((r : ℝ) + 1))) := by
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hK := (asymWeightIndex_mem hr (by omega : 2 ≤ q)).1
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hcast : (((asymWeightIndex r q - 1 : ℕ) : ℝ)) =
      (asymWeightIndex r q : ℝ) - 1 := by
    rw [Nat.cast_sub hK]
    norm_num
  rw [hcast]
  field_simp [hq0]

/-- Normalized increments of the weight maximum converge to the paper's
coefficient `r^r / ((r+1)^r r!)`. -/
lemma asymWeightMax_diff_tendsto {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun q : ℕ =>
        (asymWeightMax r q - asymWeightMax r (q - 1)) / (q : ℝ) ^ r)
      atTop (𝓝 (((r : ℝ) ^ r) /
        (((r : ℝ) + 1) ^ r * (Nat.factorial r : ℝ)))) := by
  classical
  set L : ℝ := ((r : ℝ) ^ r) /
    (((r : ℝ) + 1) ^ r * (Nat.factorial r : ℝ))
  let p : ℕ → Prop := fun q => asymWeightIndex r q = asymWeightIndex r (q - 1)
  let f : ℕ → ℝ := fun q =>
    (Nat.choose (asymWeightIndex r q + r) r : ℝ) / (q : ℝ) ^ r
  let g : ℕ → ℝ := fun q =>
    (((q : ℝ) - (asymWeightIndex r q : ℝ)) / (q : ℝ)) *
      ((Nat.choose (asymWeightIndex r q - 1 + r) (r - 1) : ℝ) /
        (q : ℝ) ^ (r - 1))
  have hc : 0 < (r : ℝ) / ((r : ℝ) + 1) := by positivity
  have hfL : Tendsto f atTop (𝓝 L) := by
    have h := choose_linear_div_pow_tendsto
      (f := fun q : ℕ => asymWeightIndex r q) (c := (r : ℝ) / ((r : ℝ) + 1))
      (a := r) (r := r) (by omega) (tendsto_asymWeightIndex_div r) hc
    have hlim : ((r : ℝ) / ((r : ℝ) + 1)) ^ r / (Nat.factorial r : ℝ) = L := by
      unfold L
      have h1r : ((r : ℝ) + 1) ≠ 0 := by positivity
      have h1rp : ((r : ℝ) + 1) ^ r ≠ 0 := pow_ne_zero r h1r
      have hfr : (Nat.factorial r : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp [h1r, h1rp, hfr]
    simpa [f, hlim] using h
  have hfac1 : Tendsto (fun q : ℕ =>
      ((q : ℝ) - (asymWeightIndex r q : ℝ)) / (q : ℝ))
      atTop (𝓝 (1 / ((r : ℝ) + 1))) := by
    have hsub : Tendsto (fun q : ℕ =>
        (1 : ℝ) - (asymWeightIndex r q : ℝ) / (q : ℝ))
        atTop (𝓝 (1 - (r : ℝ) / ((r : ℝ) + 1))) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
        (tendsto_asymWeightIndex_div r)
    have hlim : (1 : ℝ) - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by
      field_simp
      ring
    rw [← hlim]
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp [hq0]
  have hfac2 : Tendsto (fun q : ℕ =>
      (Nat.choose (asymWeightIndex r q - 1 + r) (r - 1) : ℝ) /
        (q : ℝ) ^ (r - 1))
      atTop (𝓝 (((r : ℝ) / ((r : ℝ) + 1)) ^ (r - 1) /
        (Nat.factorial (r - 1) : ℝ))) :=
    choose_linear_div_pow_tendsto
      (f := fun q : ℕ => asymWeightIndex r q - 1)
      (c := (r : ℝ) / ((r : ℝ) + 1)) (a := r) (r := r - 1)
      (by omega) (tendsto_asymWeightIndex_sub_one_div (by omega)) hc
  have hgL : Tendsto g atTop (𝓝 L) := by
    have hprod := hfac1.mul hfac2
    have hlim : (1 / ((r : ℝ) + 1)) *
        (((r : ℝ) / ((r : ℝ) + 1)) ^ (r - 1) / (Nat.factorial (r - 1) : ℝ)) = L := by
      unfold L
      have hfact : (Nat.factorial r : ℝ) =
          (r : ℝ) * (Nat.factorial (r - 1) : ℝ) := by
        have hf := Nat.factorial_succ (r - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hf
        exact_mod_cast hf
      have hpow : ((r : ℝ) + 1) ^ r =
          ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ (r - 1) := by
        have hp := pow_succ' ((r : ℝ) + 1) (r - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hp
        exact hp
      have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      have hp1 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hfpow : ((r : ℝ) + 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ hp1
      have hfact0 : (Nat.factorial (r - 1) : ℝ) ≠ 0 := by positivity
      rw [hfact, hpow, div_pow]
      field_simp [hrpos, hp1, hfpow, hfact0]
      have hpown : (r : ℝ) ^ r = (r : ℝ) * (r : ℝ) ^ (r - 1) := by
        have hp := pow_succ' (r : ℝ) (r - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hp
      rw [hpown]
    have hprod' : Tendsto g atTop (𝓝 ((1 / ((r : ℝ) + 1)) *
        (((r : ℝ) / ((r : ℝ) + 1)) ^ (r - 1) / (Nat.factorial (r - 1) : ℝ)))) := by
      simpa [g] using hprod
    rw [hlim] at hprod'
    exact hprod'
  have hf_restrict : Tendsto f (atTop ⊓ 𝓟 {q | p q}) (𝓝 L) :=
    hfL.mono_left inf_le_left
  have hg_restrict : Tendsto g (atTop ⊓ 𝓟 {q | ¬ p q}) (𝓝 L) :=
    hgL.mono_left inf_le_left
  have hpiece := Tendsto.if hf_restrict hg_restrict
  refine hpiece.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with q hq
  by_cases hp : p q
  · have hp' : asymWeightIndex r q = asymWeightIndex r (q - 1) := hp
    rw [ite_eq_left hp', asymWeightMax_diff_same (by omega) (by omega) hp']
  · have hstep := asymWeightIndex_step_cases (r := r) (q := q) (by omega)
    have hjump : asymWeightIndex r q = asymWeightIndex r (q - 1) + 1 := by
      rcases hstep with h | h
      · exact absurd h hp
      · exact h
    rw [ite_eq_right hp, asymWeightMax_diff_jump (by omega) (by omega) hjump]
    dsimp [g]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hqr : (q : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hq0
    have hpowr : (q : ℝ) ^ r = (q : ℝ) * (q : ℝ) ^ (r - 1) := by
      have hp := pow_succ' (q : ℝ) (r - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hp
      exact hp
    rw [hpowr]
    field_simp [hq0, hqr]



/-- Cast of an integer finite supremum is the real finite supremum. -/
lemma int_cast_sup'_eq {s : Finset ℕ} (H : s.Nonempty) (f : ℕ → ℤ) :
    ((s.sup' H f : ℤ) : ℝ) = s.sup' H (fun k => (f k : ℝ)) := by
  apply le_antisymm
  · obtain ⟨k0, hk0, hval⟩ := Finset.exists_mem_eq_sup' H f
    rw [hval]
    exact Finset.le_sup' (fun k => (f k : ℝ)) hk0
  · apply Finset.sup'_le
    intro k hk
    have hle : f k ≤ s.sup' H f := Finset.le_sup' f hk
    exact_mod_cast hle

/-- Subtracting a constant from a real finite supremum. -/
lemma sup'_sub_const {s : Finset ℕ} (H : s.Nonempty) (g : ℕ → ℝ) (c : ℝ) :
    s.sup' H (fun k => g k - c) = s.sup' H g - c := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    have := Finset.le_sup' g hk
    linarith
  · obtain ⟨k0, hk0, hval⟩ := Finset.exists_mem_eq_sup' H g
    rw [hval]
    have := Finset.le_sup' (fun k => g k - c) hk0
    linarith

/-- The real weight maximum with the linear perturbation `+ k n^2`. -/
noncomputable def asymWeightG (n q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
      (fun k => asymWeightTerm (n - 1) q k + (k : ℝ) * (n : ℝ) ^ 2)
  else 0

/-- `boolC n k` in the paper's binomial coordinates. -/
lemma boolC_eq_choose_add {n k : ℕ} (hn : 1 ≤ n) :
    NumericalSemigroup.Paper12.boolC n k =
      (Nat.choose (k + (n - 1)) (n - 1) : ℤ) := by
  unfold NumericalSemigroup.Paper12.boolC
  have htop : n + k - 1 = k + (n - 1) := by omega
  rw [htop]
  congr 1
  exact Nat.choose_symm_of_eq_add (n := k + (n - 1)) (a := k) (b := n - 1) rfl

/-- Cast of `boolW` to `ℝ` in terms of the weight maximum `asymWeightG`. -/
lemma boolW_cast_eq_weightG {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) :
    (NumericalSemigroup.Paper12.boolW q n : ℝ) =
      asymWeightG n q - (q : ℝ) * (n : ℝ) ^ 2 := by
  let H : (Finset.Icc 1 q).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
  have hterm : ∀ k : ℕ,
      ((NumericalSemigroup.Paper12.boolWTerm q n k : ℤ) : ℝ) =
        asymWeightTerm (n - 1) q k + (k : ℝ) * (n : ℝ) ^ 2 -
          (q : ℝ) * (n : ℝ) ^ 2 := by
    intro k
    unfold NumericalSemigroup.Paper12.boolWTerm asymWeightTerm
    rw [boolC_eq_choose_add (by omega : 1 ≤ n)]
    push_cast
    ring
  unfold NumericalSemigroup.Paper12.boolW asymWeightG
  rw [dite_eq_left hq, dite_eq_left hq]
  rw [int_cast_sup'_eq H (fun k => NumericalSemigroup.Paper12.boolWTerm q n k)]
  have hcongr : (fun k => ((NumericalSemigroup.Paper12.boolWTerm q n k : ℤ) : ℝ)) =
      (fun k => (asymWeightTerm (n - 1) q k + (k : ℝ) * (n : ℝ) ^ 2) -
        (q : ℝ) * (n : ℝ) ^ 2) := by
    funext k
    exact hterm k
  rw [hcongr, sup'_sub_const H]

/-- The perturbation error between `asymWeightG` and `asymWeightMax` is
nonnegative and at most `q n^2`. -/
lemma asymWeightG_sub_weightMax_bounds {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q) :
    0 ≤ asymWeightG n q - asymWeightMax (n - 1) q ∧
      asymWeightG n q - asymWeightMax (n - 1) q ≤ (q : ℝ) * (n : ℝ) ^ 2 := by
  unfold asymWeightG asymWeightMax
  rw [dite_eq_left hq, dite_eq_left hq]
  constructor
  · rw [sub_nonneg]
    apply Finset.sup'_le
    intro k hk
    have h1 := Finset.le_sup'
      (fun k => asymWeightTerm (n - 1) q k + (k : ℝ) * (n : ℝ) ^ 2) hk
    have hnonneg : 0 ≤ (k : ℝ) * (n : ℝ) ^ 2 := by positivity
    linarith
  · have hGW : (Finset.Icc 1 q).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
        (fun k => asymWeightTerm (n - 1) q k + (k : ℝ) * (n : ℝ) ^ 2) ≤
        (Finset.Icc 1 q).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
        (fun k => asymWeightTerm (n - 1) q k) + (q : ℝ) * (n : ℝ) ^ 2 := by
      apply Finset.sup'_le
      intro k hk
      obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
      have h1 := Finset.le_sup' (fun k => asymWeightTerm (n - 1) q k) hk
      have hkqR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
      have h2 : (k : ℝ) * (n : ℝ) ^ 2 ≤ (q : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hkqR (by positivity)
      linarith
    linarith



/-- `q/q → 1` along the natural numbers. -/
lemma tendsto_natCast_div_self :
    Tendsto (fun q : ℕ => (q : ℝ) / (q : ℝ)) atTop (𝓝 1) := by
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine hconst.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  field_simp [hq0]

/-- `(q - K_q)/q → 1/(r+1)`. -/
lemma tendsto_q_sub_asymWeightIndex_div (r : ℕ) :
    Tendsto (fun q : ℕ => ((q : ℝ) - (asymWeightIndex r q : ℝ)) / (q : ℝ))
      atTop (𝓝 (1 / ((r : ℝ) + 1))) := by
  have hsub : Tendsto (fun q : ℕ =>
      (1 : ℝ) - (asymWeightIndex r q : ℝ) / (q : ℝ))
      atTop (𝓝 (1 - (r : ℝ) / ((r : ℝ) + 1))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_asymWeightIndex_div r)
  have hlim : (1 : ℝ) - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by
    field_simp
    ring
  rw [← hlim]
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  field_simp [hq0]

/-- `C / q^k → 0` for `k ≥ 1`. -/
lemma tendsto_const_div_pow_zero (C : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun q : ℕ => C / (q : ℝ) ^ k) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => (x ^ k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).inv_tendsto_atTop
  have hcomp : Tendsto (fun q : ℕ => ((q : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    hp.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun q : ℕ => C * ((q : ℝ) ^ k)⁻¹) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul hcomp
  simpa [div_eq_mul_inv] using hmul

/-- Symmetrized form of `boolD n (q-1)`. -/
lemma boolD_eq_choose_add {n q : ℕ} (hn : 3 ≤ n) (hq : 1 ≤ q) :
    NumericalSemigroup.Paper12.boolD n (q - 1) =
      (Nat.choose (q + (n - 3)) (n - 2) : ℤ) := by
  unfold NumericalSemigroup.Paper12.boolD
  have harg : n + (q - 1) - 2 = (q - 1) + (n - 2) := by omega
  rw [harg]
  have hN : (q - 1) + (n - 2) = q + (n - 3) := by omega
  rw [hN]
  congr 1
  exact Nat.choose_symm_of_eq_add (n := q + (n - 3)) (a := q - 1) (b := n - 2) (by omega)

/-- Cast form of the slack in terms of `asymWeightMax` and the perturbation
error `asymWeightG - asymWeightMax`. -/
lemma slack_cast_eq_weight {n q : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ q) :
    (Slack q n : ℝ) =
      (asymWeightMax (n - 1) q - asymWeightMax (n - 1) (q - 1)) -
        (n : ℝ) ^ 2 -
        (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) +
        (asymWeightG n q - asymWeightMax (n - 1) q) -
        (asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1)) := by
  have hsl : Slack q n =
      NumericalSemigroup.Paper12.boolW q n -
        NumericalSemigroup.Paper12.boolW (q - 1) n -
          NumericalSemigroup.Paper12.boolD n (q - 1) := by
    have h1 : NumericalSemigroup.Paper12.slack q n = Slack q n :=
      project_slack_eq_Slack (by omega : 2 ≤ q)
    have h2 := NumericalSemigroup.Paper12.slack_eq_boolW_sub
      (q := q) (n := n) (by omega : 4 ≤ q) (by omega : 2 ≤ n)
    exact h1.symm.trans h2
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hsl
  push_cast at hcast
  rw [boolW_cast_eq_weightG (n := n) (q := q) (by omega) (by omega),
      boolW_cast_eq_weightG (n := n) (q := q - 1) (by omega) (by omega)] at hcast
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  rw [hqsub] at hcast
  rw [hcast]
  ring

/-- The normalized slack converges to `boolSlackCoefficient n`. -/
lemma slack_div_pow_tendsto {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun q : ℕ => (Slack q n : ℝ) / (q : ℝ) ^ (n - 1)) atTop
      (𝓝 (boolSlackCoefficient n)) := by
  have hr2 : 2 ≤ n - 1 := by omega
  have hM := asymWeightMax_diff_tendsto (r := n - 1) hr2
  have hcoef : (((n - 1 : ℕ) : ℝ) ^ (n - 1)) /
      (((((n - 1 : ℕ) : ℝ) + 1) ^ (n - 1)) * (Nat.factorial (n - 1) : ℝ)) =
      boolSlackCoefficient n := by
    unfold boolSlackCoefficient
    have hrc : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rw [hrc]
  rw [hcoef] at hM
  have hN : Tendsto (fun q : ℕ => (n : ℝ) ^ 2 / (q : ℝ) ^ (n - 1))
      atTop (𝓝 0) :=
    tendsto_const_div_pow_zero ((n : ℝ) ^ 2) (by omega : 1 ≤ n - 1)
  have hD : Tendsto (fun q : ℕ =>
      (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) / (q : ℝ) ^ (n - 1))
      atTop (𝓝 0) := by
    have hchoose := choose_linear_div_pow_tendsto_zero
      (f := fun q : ℕ => q) (c := 1) (a := n - 3) (r := n - 2) (s := n - 1)
      (by omega) tendsto_natCast_div_self
    refine Tendsto.congr' ?_ hchoose
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hz := boolD_eq_choose_add hn hq
    have hzR : (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) =
        (Nat.choose (q + (n - 3)) (n - 2) : ℝ) := by
      rw [hz]
      push_cast
      rfl
    rw [hzR]
  have hE : Tendsto (fun q : ℕ =>
      (asymWeightG n q - asymWeightMax (n - 1) q -
        (asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1))) /
        (q : ℝ) ^ (n - 1)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun q : ℕ => (n : ℝ) ^ 2 / (q : ℝ) ^ (n - 2))
        atTop (𝓝 0) :=
      tendsto_const_div_pow_zero ((n : ℝ) ^ 2) (by omega : 1 ≤ n - 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound.neg hbound ?_ ?_
    · filter_upwards [eventually_ge_atTop 4] with q hq
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqr : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hqpos _
      have hR : (0 : ℝ) < (q : ℝ) ^ (n - 2) := pow_pos hqpos _
      have hqpow : (q : ℝ) ^ (n - 1) = (q : ℝ) * (q : ℝ) ^ (n - 2) := by
        have hp := pow_succ' (q : ℝ) (n - 2)
        rw [show n - 2 + 1 = n - 1 by omega] at hp
        exact hp
      have h1 := asymWeightG_sub_weightMax_bounds (n := n) (q := q) (by omega) (by omega)
      have h0 := asymWeightG_sub_weightMax_bounds (n := n) (q := q - 1)
        (by omega) (by omega)
      have h0' : asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1) ≤
          (q : ℝ) * (n : ℝ) ^ 2 := by
        have hqle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (show q - 1 ≤ q by omega)
        have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have hle := mul_le_mul_of_nonneg_right hqle (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
        linarith [h0.2]
      have hlow : -((q : ℝ) * (n : ℝ) ^ 2) ≤
          (asymWeightG n q - asymWeightMax (n - 1) q) -
            (asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1)) := by
        linarith [h1.1, h1.2, h0.1, h0']
      have hupp : (asymWeightG n q - asymWeightMax (n - 1) q) -
            (asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1)) ≤
          (q : ℝ) * (n : ℝ) ^ 2 := by
        linarith [h1.1, h1.2, h0.1, h0']
      rw [le_div_iff₀ hqr]
      have hcalc : -((n : ℝ) ^ 2 / (q : ℝ) ^ (n - 2)) * (q : ℝ) ^ (n - 1) =
          -((q : ℝ) * (n : ℝ) ^ 2) := by
        rw [hqpow]
        field_simp [ne_of_gt hqpos, ne_of_gt hR]
      rw [hcalc]
      exact hlow
    · filter_upwards [eventually_ge_atTop 4] with q hq
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqr : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hqpos _
      have hR : (0 : ℝ) < (q : ℝ) ^ (n - 2) := pow_pos hqpos _
      have hqpow : (q : ℝ) ^ (n - 1) = (q : ℝ) * (q : ℝ) ^ (n - 2) := by
        have hp := pow_succ' (q : ℝ) (n - 2)
        rwa [show n - 2 + 1 = n - 1 by omega] at hp
      have h1 := asymWeightG_sub_weightMax_bounds (n := n) (q := q) (by omega) (by omega)
      have h0 := asymWeightG_sub_weightMax_bounds (n := n) (q := q - 1)
        (by omega) (by omega)
      have h0' : asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1) ≤
          (q : ℝ) * (n : ℝ) ^ 2 := by
        have hqle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (show q - 1 ≤ q by omega)
        have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have hle := mul_le_mul_of_nonneg_right hqle (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
        linarith [h0.2]
      have hupp : (asymWeightG n q - asymWeightMax (n - 1) q) -
            (asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1)) ≤
          (q : ℝ) * (n : ℝ) ^ 2 := by
        linarith [h1.1, h1.2, h0.1, h0']
      rw [div_le_iff₀ hqr]
      have hcalc : ((n : ℝ) ^ 2 / (q : ℝ) ^ (n - 2)) * (q : ℝ) ^ (n - 1) =
          (q : ℝ) * (n : ℝ) ^ 2 := by
        rw [hqpow]
        field_simp [ne_of_gt hqpos, ne_of_gt hR]
      rw [hcalc]
      exact hupp
  have htotal : Tendsto (fun q : ℕ =>
      (asymWeightMax (n - 1) q - asymWeightMax (n - 1) (q - 1)) /
          (q : ℝ) ^ (n - 1) -
        (n : ℝ) ^ 2 / (q : ℝ) ^ (n - 1) -
        (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) / (q : ℝ) ^ (n - 1) +
        (asymWeightG n q - asymWeightMax (n - 1) q -
          (asymWeightG n (q - 1) - asymWeightMax (n - 1) (q - 1))) /
            (q : ℝ) ^ (n - 1)) atTop (𝓝 (boolSlackCoefficient n)) := by
    have h := ((hM.sub hN).sub hD).add hE
    simpa using h
  refine Tendsto.congr' ?_ htotal
  filter_upwards [eventually_ge_atTop 4] with q hq
  have hcast := slack_cast_eq_weight hn hq
  rw [hcast]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqr : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hqpos _
  field_simp [ne_of_gt hqpos, ne_of_gt hqr]
  ring

/-- The `Slack` asymptotic equivalence of `thm:boolasymp`. -/
lemma slack_isEquivalent {n : ℕ} (hn : 3 ≤ n) :
    (fun q : ℕ => (Slack q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolSlackCoefficient n * (q : ℝ) ^ (n - 1)) := by
  have hpos : 0 < boolSlackCoefficient n := by
    unfold boolSlackCoefficient
    have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    positivity
  have hden : ∀ᶠ q : ℕ in atTop,
      boolSlackCoefficient n * (q : ℝ) ^ (n - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    exact mul_ne_zero (ne_of_gt hpos) (pow_ne_zero _ (ne_of_gt hqpos))
  rw [isEquivalent_iff_tendsto_one hden]
  have hdiv := slack_div_pow_tendsto hn
  have hlim : Tendsto (fun q : ℕ =>
      ((Slack q n : ℝ) / (q : ℝ) ^ (n - 1)) / boolSlackCoefficient n)
      atTop (𝓝 (boolSlackCoefficient n / boolSlackCoefficient n)) :=
    hdiv.div_const (boolSlackCoefficient n)
  rw [div_self (ne_of_gt hpos)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqr : (q : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hqpos)
  have hc : boolSlackCoefficient n ≠ 0 := ne_of_gt hpos
  change ((Slack q n : ℝ) / (q : ℝ) ^ (n - 1)) / boolSlackCoefficient n =
    (Slack q n : ℝ) / (boolSlackCoefficient n * (q : ℝ) ^ (n - 1))
  field_simp [hqr, hc]



/-- The diagonal binomial divided by `q^(n-1)` tends to zero. -/
lemma boolD_div_pow_tendsto_zero {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun q : ℕ =>
      (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) / (q : ℝ) ^ (n - 1))
      atTop (𝓝 0) := by
  have hchoose := choose_linear_div_pow_tendsto_zero
    (f := fun q : ℕ => q) (c := 1) (a := n - 3) (r := n - 2) (s := n - 1)
    (by omega) tendsto_natCast_div_self
  refine Tendsto.congr' ?_ hchoose
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hz := boolD_eq_choose_add hn hq
  have hzR : (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) =
      (Nat.choose (q + (n - 3)) (n - 2) : ℝ) := by
    rw [hz]
    push_cast
    rfl
  rw [hzR]

/-- Normalized weight maximum tends to `r^r / ((r+1)^(r+1) r!)`. -/
lemma asymWeightMax_div_pow_tendsto {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun q : ℕ => asymWeightMax r q / (q : ℝ) ^ (r + 1)) atTop
      (𝓝 ((r : ℝ) ^ r /
        (((r : ℝ) + 1) ^ (r + 1) * (Nat.factorial r : ℝ)))) := by
  have hc : 0 < (r : ℝ) / ((r : ℝ) + 1) := by positivity
  have hfac1 := tendsto_q_sub_asymWeightIndex_div r
  have hfac2 := choose_linear_div_pow_tendsto
    (f := fun q : ℕ => asymWeightIndex r q)
    (c := (r : ℝ) / ((r : ℝ) + 1)) (a := r) (r := r)
    hr (tendsto_asymWeightIndex_div r) hc
  have hprod := hfac1.mul hfac2
  have hlim : (1 / ((r : ℝ) + 1)) *
      (((r : ℝ) / ((r : ℝ) + 1)) ^ r / (Nat.factorial r : ℝ)) =
      (r : ℝ) ^ r /
        (((r : ℝ) + 1) ^ (r + 1) * (Nat.factorial r : ℝ)) := by
    have hpow : ((r : ℝ) + 1) ^ (r + 1) = ((r : ℝ) + 1) ^ r * ((r : ℝ) + 1) := by
      rw [pow_succ]
    have hp1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hp : ((r : ℝ) + 1) ^ r ≠ 0 := pow_ne_zero r hp1
    have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    rw [hpow, div_pow]
    field_simp [hp1, hp, hf]
  have hprod' : Tendsto (fun q : ℕ =>
      ((q : ℝ) - (asymWeightIndex r q : ℝ)) / (q : ℝ) *
        ((Nat.choose (asymWeightIndex r q + r) r : ℝ) / (q : ℝ) ^ r))
      atTop (𝓝 ((r : ℝ) ^ r /
        (((r : ℝ) + 1) ^ (r + 1) * (Nat.factorial r : ℝ)))) := by
    have hp := hfac1.mul hfac2
    rw [hlim] at hp
    -- `hp` uses `1 / ((r:ℝ)+1)`, hfac1 already has that form
    simpa using hp
  refine hprod'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  rw [asymWeightMax_eq hr hq]
  unfold asymWeightTerm
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hpow : (q : ℝ) ^ (r + 1) = (q : ℝ) * (q : ℝ) ^ r := by
    exact pow_succ' (q : ℝ) r
  rw [hpow]
  field_simp [hq0]

/-- Symmetrized `boolD n k` in weight coordinates. -/
lemma boolD_eq_choose_weight {n k : ℕ} (hn : 2 ≤ n) :
    NumericalSemigroup.Paper12.boolD n k =
      (Nat.choose (k + (n - 2)) (n - 2) : ℤ) := by
  unfold NumericalSemigroup.Paper12.boolD
  have harg : n + k - 2 = k + (n - 2) := by omega
  rw [harg]
  congr 1
  exact Nat.choose_symm_of_eq_add (n := k + (n - 2)) (a := k) (b := n - 2) rfl

/-- Cast of `boolM` to the real weight supremum. -/
lemma boolM_cast_eq_weightSup {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    (NumericalSemigroup.Paper12.boolM q n : ℝ) =
      (Finset.Icc 2 q).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
        (fun k => asymWeightTerm (n - 2) q k) := by
  let H : (Finset.Icc 2 q).Nonempty :=
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
  unfold NumericalSemigroup.Paper12.boolM
  rw [dite_eq_left hq]
  rw [int_cast_sup'_eq H (fun k => NumericalSemigroup.Paper12.boolMTerm q n k)]
  have hterm : ∀ k : ℕ,
      ((NumericalSemigroup.Paper12.boolMTerm q n k : ℤ) : ℝ) =
        asymWeightTerm (n - 2) q k := by
    intro k
    unfold NumericalSemigroup.Paper12.boolMTerm asymWeightTerm
    rw [boolD_eq_choose_weight hn]
    push_cast
    ring
  have hcongr : (fun k =>
      ((NumericalSemigroup.Paper12.boolMTerm q n k : ℤ) : ℝ)) =
      (fun k => asymWeightTerm (n - 2) q k) := by
    funext k
    exact hterm k
  rw [hcongr]

/-- The index `floor(rq/(r+1))` is at least `2` for `q ≥ 4`. -/
lemma asymWeightIndex_ge_two {r q : ℕ} (hr : 1 ≤ r) (hq : 4 ≤ q) :
    2 ≤ asymWeightIndex r q := by
  unfold asymWeightIndex
  rw [Nat.le_div_iff_mul_le (by omega : 0 < r + 1)]
  have : 2 * (r + 1) ≤ r * q := by
    have h1 : 2 * (r + 1) = 2 * r + 2 := by ring
    have h2 : 2 * r + 2 ≤ 4 * r := by omega
    have h3 : 4 * r ≤ r * q := by
      rw [Nat.mul_comm 4 r]
      exact Nat.mul_le_mul_left r hq
    omega
  exact this

/-- For `q ≥ 4`, the supremum from index `2` equals the full weight
maximum (attained at an index `≥ 2`). -/
lemma icc_two_sup'_eq_asymWeightMax {r q : ℕ} (hr : 1 ≤ r) (hq : 4 ≤ q) :
    (Finset.Icc 2 q).sup' ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => asymWeightTerm r q k) = asymWeightMax r q := by
  have hK2 : 2 ≤ asymWeightIndex r q := asymWeightIndex_ge_two hr hq
  have hKq : asymWeightIndex r q ≤ q := by
    have h := (asymWeightIndex_mem hr (by omega : 2 ≤ q)).2
    omega
  have hKmem : asymWeightIndex r q ∈ Finset.Icc 2 q :=
    Finset.mem_Icc.mpr ⟨hK2, hKq⟩
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    have hk1 : k ∈ Finset.Icc 1 q := by
      obtain ⟨hk2, hkq⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, hkq⟩
    unfold asymWeightMax
    rw [dite_eq_left (by omega : 1 ≤ q)]
    exact Finset.le_sup' (fun k => asymWeightTerm r q k) hk1
  · rw [asymWeightMax_eq hr (by omega : 2 ≤ q)]
    exact Finset.le_sup' (fun k => asymWeightTerm r q k) hKmem

/-- Cast of the `maxF` archive maximum in terms of `asymWeightMax`. -/
lemma maxF_cast_eq_weight {n q : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ q) :
    (maxF q n : ℝ) =
      asymWeightMax (n - 2) q -
        (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) := by
  have h1 : NumericalSemigroup.Paper12.maxBoolF q n = maxF q n :=
    project_maxBoolF_eq_maxF (by omega : 2 ≤ q)
  have h2 : NumericalSemigroup.Paper12.maxBoolF q n =
      NumericalSemigroup.Paper12.boolM q n -
        NumericalSemigroup.Paper12.boolD n (q - 1) :=
    NumericalSemigroup.Paper12.maxBoolF_eq_boolM_sub (by omega : 4 ≤ q) (by omega : 2 ≤ n)
  have hcast : (maxF q n : ℝ) =
      (NumericalSemigroup.Paper12.boolM q n : ℝ) -
        (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) := by
    rw [← h1, h2]
    push_cast
    ring
  rw [hcast, boolM_cast_eq_weightSup (n := n) (q := q) (by omega) (by omega),
    icc_two_sup'_eq_asymWeightMax (r := n - 2) (by omega : 1 ≤ n - 2) hq]

/-- The normalized `maxF` converges to `boolMaxFCoefficient n`. -/
lemma maxF_div_pow_tendsto {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun q : ℕ => (maxF q n : ℝ) / (q : ℝ) ^ (n - 1)) atTop
      (𝓝 (boolMaxFCoefficient n)) := by
  have hW := asymWeightMax_div_pow_tendsto (r := n - 2) (by omega : 1 ≤ n - 2)
  have hcoef : ((n - 2 : ℕ) : ℝ) ^ (n - 2) /
      ((((n - 2 : ℕ) : ℝ) + 1) ^ (n - 2 + 1) * (Nat.factorial (n - 2) : ℝ)) =
      boolMaxFCoefficient n := by
    unfold boolMaxFCoefficient
    have hrc : (((n - 2 : ℕ) : ℝ) + 1) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    have hexp : n - 2 + 1 = n - 1 := by omega
    rw [hrc, hexp]
  rw [hcoef] at hW
  have hW' : Tendsto (fun q : ℕ =>
      asymWeightMax (n - 2) q / (q : ℝ) ^ (n - 1))
      atTop (𝓝 (boolMaxFCoefficient n)) := by
    simpa [show n - 2 + 1 = n - 1 by omega] using hW
  have hD := boolD_div_pow_tendsto_zero hn
  have hsub := hW'.sub hD
  have hlim : Tendsto (fun q : ℕ =>
      asymWeightMax (n - 2) q / (q : ℝ) ^ (n - 1) -
        (NumericalSemigroup.Paper12.boolD n (q - 1) : ℝ) / (q : ℝ) ^ (n - 1))
      atTop (𝓝 (boolMaxFCoefficient n)) := by
    simpa using hsub
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with q hq
  rw [maxF_cast_eq_weight hn hq]
  ring

/-- The `maxF` asymptotic equivalence of `thm:boolasymp`. -/
lemma maxF_isEquivalent_proved {n : ℕ} (hn : 3 ≤ n) :
    (fun q : ℕ => (maxF q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolMaxFCoefficient n * (q : ℝ) ^ (n - 1)) := by
  have hpos : 0 < boolMaxFCoefficient n := by
    unfold boolMaxFCoefficient
    have h1 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 2 by omega)
    have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    exact div_pos (pow_pos h1 _) (mul_pos (pow_pos h2 _) (by positivity))
  have hden : ∀ᶠ q : ℕ in atTop,
      boolMaxFCoefficient n * (q : ℝ) ^ (n - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    exact mul_ne_zero (ne_of_gt hpos) (pow_ne_zero _ (ne_of_gt hqpos))
  rw [isEquivalent_iff_tendsto_one hden]
  have hdiv := maxF_div_pow_tendsto hn
  have hlim : Tendsto (fun q : ℕ =>
      ((maxF q n : ℝ) / (q : ℝ) ^ (n - 1)) / boolMaxFCoefficient n)
      atTop (𝓝 (boolMaxFCoefficient n / boolMaxFCoefficient n)) :=
    hdiv.div_const (boolMaxFCoefficient n)
  rw [div_self (ne_of_gt hpos)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqr : (q : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hqpos)
  have hc : boolMaxFCoefficient n ≠ 0 := ne_of_gt hpos
  change ((maxF q n : ℝ) / (q : ℝ) ^ (n - 1)) / boolMaxFCoefficient n =
    (maxF q n : ℝ) / (boolMaxFCoefficient n * (q : ℝ) ^ (n - 1))
  field_simp [hqr, hc]

/-- **`thm:boolasymp`**, unconditional for every fixed `n ≥ 3`. -/
theorem thm_boolasymp_unconditional {n : ℕ} (hn : 3 ≤ n) :
    BoolAsympStatement n :=
  thm_boolasymp_of_two_estimates hn (slack_isEquivalent hn) (maxF_isEquivalent_proved hn)

/-- Quantified unconditional form of `thm:boolasymp`. -/
theorem boolAsympTheorem_unconditional : BoolAsympTheoremStatement :=
  fun n hn => @thm_boolasymp_unconditional n hn

#check @thm_boolasymp_unconditional
#print axioms thm_boolasymp_unconditional
#check @boolAsympTheorem_unconditional
#print axioms boolAsympTheorem_unconditional


end

end Paper12Boolean
