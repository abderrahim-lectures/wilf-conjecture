import NumericalSemigroup.Paper8Sharp

/-!
# Paper 8 (`wilf-corrected-general-profiles`, v2): equality in the
concentrated corrected bound

This module formalizes Theorem `thm:equality` and its corollaries
`cor:nonattain` and `cor:noattain`.

The main analytic ingredient is the equality analysis of a Boolean staircase
table: if a Boolean table satisfies `F(b) = B_q(n)`, then its suffix lengths
are exactly those of the extremal array `E_k` for a minimizing index `k`, and
in particular row `2` drops from `0` to `1` at width `q-k+1`.

For a general real staircase table `λ` with `F(λ) = B_q(n)`, one peeling step
at the minimum positive value expresses `λ = v b + (1-v) λ'` with `b` Boolean
and `λ'` a staircase table, both satisfying `F ≥ B_q`; equality forces
`F(b) = B_q`.  Since `λ'` is monotone in `w`, the row-`2` increment of `λ` at
the start of `E_k` is positive.

For a concentrated semigroup, `β_{j,2} = 0` for `j ≥ 4` (a sum of two
elements of `B = P ∩ L \ {m}` lies in level `2` or `3`).  Combining this with
the row-`2` increment forces the minimizing index `k` to equal `q-1` (or
`q`), hence `B_q(n) = Φ_q(n)`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper8

/-! ## Equality extraction for Boolean staircase tables -/

/-- **Equality structure of a Boolean staircase table**: if
`Fval q n b = B_q(n)`, then its suffix cutoffs are `t_r = k+1-r` on
`2 ≤ r ≤ k`, zero afterwards, for a minimizing index `k`. -/
lemma bool_eq_extract (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair q b)
    (heq : Fval q n b = (Bq q n : ℚ)) :
    ∃ k : ℕ, ∃ t : ℕ → ℕ, 1 ≤ k ∧ k ≤ q ∧ bTerm q n k = Bq q n ∧
      (∀ r, 2 ≤ r → r ≤ q →
        t r ≤ rowW q r ∧
          ∀ w, 1 ≤ w → w ≤ rowW q r →
            (b r w = 1 ↔ rowW q r - t r < w)) ∧
      (∀ r, 2 ≤ r → r ≤ q → (1 ≤ t r ↔ r ≤ k)) ∧
      (∀ r, 2 ≤ r → r ≤ k → t r = k + 1 - r) := by
  classical
  -- Row suffix lengths and the initial-segment parameter.
  obtain ⟨t, ht⟩ := Paper6Corrected.exists_bool_cutoffs hb
  have hstep : ∀ r, 3 ≤ r → r ≤ q → 1 ≤ t r → t r + 1 ≤ t (r - 1) := by
    intro r hr3 hrq htr
    exact Paper6Corrected.bool_cutoff_step hb ht hr3 hrq htr
  obtain ⟨k, hk1, hkq, hk_pos, hk_low⟩ :=
    Paper6Corrected.cutoff_class q (by omega : 2 ≤ q) t hstep
  -- Top entries of the rows.
  have htop_eq : ∀ r, 2 ≤ r → r ≤ q →
      b r (rowW q r) = (if r ≤ k then (1 : ℚ) else 0) := by
    intro r hr2 hrq
    have hW1 : 1 ≤ rowW q r := by unfold rowW; omega
    by_cases hrk : r ≤ k
    · simp only [hrk, ite_true]
      have htr : 1 ≤ t r := (hk_pos r hr2 hrq).mpr hrk
      have h := ht r hr2 hrq
      exact (h.2 (rowW q r) hW1 le_rfl).mpr (by omega)
    · simp only [hrk, ite_false]
      have htr0 : t r = 0 := by
        have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
        omega
      have h := ht r hr2 hrq
      rcases hb.bool r (rowW q r) hr2 hrq hW1 le_rfl with h0 | h1
      · exact h0
      · have hlt := (h.2 (rowW q r) hW1 le_rfl).mp h1
        rw [htr0] at hlt
        omega
  -- Rows above `k` vanish.
  have hzero_row : ∀ r, 2 ≤ r → r ≤ q → ¬ r ≤ k →
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
    intro r hr2 hrq hrk
    have htr0 : t r = 0 := by
      have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
      omega
    have hrowzero : ∀ w, 1 ≤ w → w ≤ rowW q r → b r w = 0 := by
      intro w hw1 hwW
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · have hlt := (ht r hr2 hrq).2 w hw1 hwW |>.mp h1
        rw [htr0] at hlt
        omega
    have htop0 : b r (rowW q r) = 0 := hrowzero _ (by unfold rowW; omega) le_rfl
    have hsum0 : (∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [Finset.mem_Icc] at hw
      exact hrowzero w hw.1 (by unfold rowW; omega)
    rw [htop0, hsum0]
    ring
  -- Positive rows: evaluate the top entry and the sum of the first
  -- `q-r` entries.
  have hpos_term : ∀ r ∈ Finset.Icc 2 k,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) =
      EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrq : r ≤ q := le_trans hr.2 hkq
    have htr : 1 ≤ t r := (hk_pos r hr.1 hrq).mpr hr.2
    have hspec := (ht r hr.1 hrq).2
    have htle := (ht r hr.1 hrq).1
    have htop1 : b r (rowW q r) = 1 := by
      rw [htop_eq r hr.1 hrq]
      simp only [hr.2, ite_true]
    have hsum := Paper6Corrected.bool_row_sum hb hr.1 hrq htle hspec htr
    rw [htop1, hsum]
    ring
  -- Split the `r`-sum at `k`.
  have hsum_split : (∑ r ∈ Finset.Icc 2 q,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w)) =
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * b r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) := by
    symm
    apply Finset.sum_subset
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1, le_trans hr.2 hkq⟩
    · intro r hrq hrnot
      rw [Finset.mem_Icc] at hrq
      have hrk : ¬ r ≤ k := by
        intro hle
        exact hrnot (Finset.mem_Icc.mpr ⟨hrq.1, hle⟩)
      exact hzero_row r hrq.1 hrq.2 hrk
  -- Expression of `Fval` at the cutoffs.
  have hFval_eq : Fval q n b =
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    unfold Fval
    rw [hsum_split]
    congr 1
    exact Finset.sum_congr rfl hpos_term
  -- Compare with the lower expression where `t r - 1` is replaced by `k - r`.
  let E : ℚ := (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ))
  have hE_le : E ≤ Fval q n b := by
    rw [hFval_eq]
    dsimp [E]
    have hsum_le : (∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ))) ≤
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hlow := hk_low r hr.1 hr.2
      have htr1 : 1 ≤ t r := by omega
      have hnat : k - r ≤ t r - 1 := by omega
      have hcast : ((k - r : ℕ) : ℚ) ≤ (t r : ℚ) - 1 := by
        exact_mod_cast hnat
      have hBpos := EnvelopeBoolean.B_pos (n := n) (r := r) hn
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 0 ≤ n)
      have hmul := mul_le_mul_of_nonneg_left hcast hn0
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hBpos)
      linarith
    linarith
  -- `E` equals the `k`-th summand `bTerm q n k`.
  have hE_eq_bt : E = (bTerm q n k : ℚ) := by
    have hexp := Paper6Corrected.boolean_explicit q n k hn hk1 hkq
    have hbt : (bTerm q n k : ℚ) =
        ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - U n k) := by
      unfold bTerm U
      push_cast
      ring
    rw [hbt, ← hexp]
    dsimp [E]
    apply congrArg (fun z => (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) + z)
    apply Finset.sum_congr rfl
    intro r _hr
    ring
  -- The minimum is at most the `k`-th summand.
  have hB_le_bt : (Bq q n : ℚ) ≤ (bTerm q n k : ℚ) := by
    have h := Bq_le_bTerm (q := q) (n := n) (k := k) (by omega) hk1 hkq
    exact_mod_cast h
  -- Combine: every inequality in the chain is an equality.
  have hE_eq_F : E = Fval q n b := by
    rw [heq]
    have h1 := hB_le_bt
    have h2 := hE_le
    rw [hE_eq_bt] at h2
    linarith
  have hbt_eq : bTerm q n k = Bq q n := by
    have hQ : (bTerm q n k : ℚ) = (Bq q n : ℚ) := by
      have h := hE_le
      rw [hE_eq_bt, heq] at h
      linarith
    exact_mod_cast hQ
  -- Equality of the sums forces each cutoff to be extremal.
  have ht_eq : ∀ r, 2 ≤ r → r ≤ k → t r = k + 1 - r := by
    intro r hr2 hrk
    -- The slack in Fval - E is a sum of nonnegative terms and is zero.
    have hsum0 : (∑ s ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n s *
          ((n : ℚ) * (((t s : ℚ) - 1) - ((k - s : ℕ) : ℚ)))) = 0 := by
      have hdiff : Fval q n b - E =
          ∑ s ∈ Finset.Icc 2 k,
            EnvelopeBoolean.B n s *
              ((n : ℚ) * (((t s : ℚ) - 1) - ((k - s : ℕ) : ℚ))) := by
        rw [hFval_eq]
        dsimp [E]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _hs
        ring
      rw [← hdiff, hE_eq_F]
      ring
    have hnonneg : ∀ s ∈ Finset.Icc 2 k,
        0 ≤ EnvelopeBoolean.B n s *
          ((n : ℚ) * (((t s : ℚ) - 1) - ((k - s : ℕ) : ℚ))) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hlow := hk_low s hs.1 hs.2
      have hts1 : 1 ≤ t s := by omega
      have hnat : k - s ≤ t s - 1 := by omega
      have hcast : ((k - s : ℕ) : ℚ) ≤ (t s : ℚ) - 1 := by exact_mod_cast hnat
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 0 ≤ n)
      have hBpos := EnvelopeBoolean.B_pos (n := n) (r := s) hn
      exact mul_nonneg (le_of_lt hBpos) (mul_nonneg hn0 (sub_nonneg.mpr hcast))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 r
      (Finset.mem_Icc.mpr ⟨hr2, hrk⟩)
    have hBpos := EnvelopeBoolean.B_pos (n := n) (r := r) hn
    have hBne : EnvelopeBoolean.B n r ≠ 0 := ne_of_gt hBpos
    have hnne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hinner : ((t r : ℚ) - 1) - ((k - r : ℕ) : ℚ) = 0 := by
      rcases mul_eq_zero.mp hterm with h0 | h0
      · exact absurd h0 hBne
      · rcases mul_eq_zero.mp h0 with h1 | h2
        · exact absurd h1 hnne
        · linarith
    have htr1 : 1 ≤ t r := by have := hk_low r hr2 hrk; omega
    have hcast : ((t r - 1 : ℕ) : ℚ) = ((k - r : ℕ) : ℚ) := by
      rw [Nat.cast_sub htr1]
      norm_num
      linarith
    have hnat : t r - 1 = k - r := by exact_mod_cast hcast
    omega
  -- Assemble the extracted data.
  refine ⟨k, t, hk1, hkq, hbt_eq, ?_, hk_pos, ?_⟩
  · intro r hr2 hrq
    exact ht r hr2 hrq
  · intro r hr2 hrk
    exact ht_eq r hr2 hrk

/-! ## Equality in `B_q` for real staircase tables -/

/-- If a real staircase table satisfies `F(λ) = B_q(n)` with `B_q(n) < Φ_q(n)`,
then row `2` has a positive increment at some width `w ∈ [3, q-1]`. -/
lemma stair_eq_row2_increment (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam)
    (heq : Fval q n lam = (Bq q n : ℚ))
    (hbad : Bq q n < FinalConditional.Phi q n) :
    ∃ w : ℕ, 3 ≤ w ∧ w ≤ q - 1 ∧ 0 < lam 2 w - lam 2 (w - 1) := by
  classical
  -- `B_q(n) < 0` because `Φ_q(n) ≤ 0` for `n ≥ 2`.
  have hli := bTerm_last_eq_Phi_le_zero q n hq hn
  have hPhi_nonpos : FinalConditional.Phi q n ≤ 0 := by
    rw [← hli.1]
    exact hli.2
  have hBneg : Bq q n < 0 := by linarith
  have hBnegQ : (Bq q n : ℚ) < 0 := by exact_mod_cast hBneg
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hqQ : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hconstpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
    have h1 : (0 : ℚ) < (n : ℚ) := by linarith
    have h2 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have h3 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    exact mul_pos (mul_pos h1 h2) h3
  -- The finite set of positive values on the staircase.
  let Sset : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 q ×ˢ Finset.Icc 1 q).filter
      (fun p => p.2 ≤ rowW q p.1 ∧ 0 < lam p.1 p.2)
  let T : Finset ℚ := Sset.image (fun p => lam p.1 p.2)
  have hmem : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      0 < lam r w → lam r w ∈ T := by
    intro r w hr2 hrq hw1 hwW hpos
    apply Finset.mem_image.mpr
    refine ⟨(r, w), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hwW, hpos⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_Icc.mpr ⟨hr2, hrq⟩,
      Finset.mem_Icc.mpr ⟨hw1, by
        have hrowq : rowW q r ≤ q := by unfold rowW; omega
        exact le_trans hwW hrowq⟩⟩
  have hTpos : ∀ u ∈ T, 0 < u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpair, hwle, hpos⟩ := hp
    rw [Finset.mem_product] at hpair
    obtain ⟨hrI, hwI⟩ := hpair
    rw [Finset.mem_Icc] at hrI hwI
    exact ⟨hpos, hlam.le_one p.1 p.2 hrI.1 hrI.2 hwI.1 hwle⟩
  -- `T` is nonempty: the empty table has constant `F > 0`, while `B_q < 0`.
  have hTne : T.Nonempty := by
    by_contra hTempty
    have hTzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTempty
    have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        lam r w = 0 := by
      intro r w hr2 hrq hw1 hwW
      have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
      by_contra hne
      have hpos : 0 < lam r w := lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hmemT := hmem r w hr2 hrq hw1 hwW hpos
      rw [hTzero] at hmemT
      exact (Finset.notMem_empty _) hmemT
    have hFzero : Fval q n lam =
        (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
      rw [Fval_congr hzero, Fval_zero]
    rw [hFzero] at heq
    linarith
  -- Peel at the minimum positive value `v`.
  let v : ℚ := T.min' hTne
  have hv_mem : v ∈ T := Finset.min'_mem T hTne
  have hv_pos : 0 < v := (hTpos v hv_mem).1
  have hv_le1 : v ≤ 1 := (hTpos v hv_mem).2
  have hv_min : ∀ t ∈ T, v ≤ t := fun t ht => Finset.min'_le T t ht
  let b : ℕ → ℕ → ℚ := thresh lam v
  have hb : IsBoolStair q b := thresh_isBoolStair hlam hv_pos
  have hbbound : (Bq q n : ℚ) ≤ Fval q n b :=
    Fval_ge_Bq_of_bool q n hq hn b hb
  -- A Boolean equality table has a row-2 drop `1 → 0` at some
  -- `w ∈ [3, q-1]`.
  have bool_eq_row2 : ∀ (b' : ℕ → ℕ → ℚ), IsBoolStair q b' →
      Fval q n b' = (Bq q n : ℚ) →
      ∃ w : ℕ, 3 ≤ w ∧ w ≤ q - 1 ∧ b' 2 w = 1 ∧ b' 2 (w - 1) = 0 := by
    intro b' hb' hFb'
    obtain ⟨k, t, hk1, hkq, hbtk, htspec, hkpos, hkeq⟩ :=
      bool_eq_extract q n hq hn b' hb' hFb'
    -- Rule out `k = 1`: then `b'` vanishes and `F = const > 0`.
    have hk2 : 2 ≤ k := by
      by_contra hnot
      have hk1eq : k = 1 := by omega
      have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          b' r w = 0 := by
        intro r w hr2 hrq hw1 hwW
        have hnotpos : ¬ 1 ≤ t r := by
          rw [hkpos r hr2 hrq, hk1eq]
          omega
        have ht0 : t r = 0 := by omega
        rcases hb'.bool r w hr2 hrq hw1 hwW with h0 | h1
        · exact h0
        · exfalso
          have hlt := (htspec r hr2 hrq).2 w hw1 hwW |>.mp h1
          rw [ht0] at hlt
          omega
      have hFzero : Fval q n b' =
          (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
        rw [Fval_congr hzero, Fval_zero]
      rw [hFzero] at hFb'
      linarith [hBnegQ]
    -- Rule out `k ≥ q - 1`.
    have hkq2 : k ≤ q - 2 := by
      have hlast : bTerm q n (q - 1) = FinalConditional.Phi q n :=
        (bTerm_last_eq_Phi_le_zero q n hq hn).1
      have hqterm : bTerm q n q = 0 := by unfold bTerm; simp
      by_contra hnot
      have hkcases : k = q - 1 ∨ k = q := by omega
      rcases hkcases with h | h
      · subst k; rw [hlast] at hbtk; linarith
      · subst k; rw [hqterm] at hbtk; linarith
    -- Set `w = q - k + 1`.
    refine ⟨q - k + 1, by omega, by omega, ?_, ?_⟩
    · -- Row 2 is `1` at `w`.
      have ht2 : t 2 = k - 1 := by
        have h := hkeq 2 (by omega) (by omega)
        omega
      have hrow2W : rowW q 2 = q - 1 := by unfold rowW; omega
      have hspec2 := (htspec 2 (by omega) (by omega)).2
      apply (hspec2 (q - k + 1) (by omega) (by omega)).mpr
      rw [hrow2W, ht2]
      omega
    · -- Row 2 is `0` at `w - 1`.
      have ht2 : t 2 = k - 1 := by
        have h := hkeq 2 (by omega) (by omega)
        omega
      have hrow2W : rowW q 2 = q - 1 := by unfold rowW; omega
      have hspec2 := (htspec 2 (by omega) (by omega)).2
      rcases hb'.bool 2 (q - k) (by omega) (by omega) (by omega) (by omega) with h0 | h1
      · exact h0
      · exfalso
        have hlt := (hspec2 (q - k) (by omega) (by omega)).mp h1
        rw [hrow2W, ht2] at hlt
        omega
  -- Split on whether the minimum value equals `1`.
  by_cases hv1 : v = 1
  · -- `v = 1`: `lam` is already Boolean on the staircase.
    have hlam_b : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        lam r w = b r w := by
      intro r w hr2 hrq hw1 hwW
      dsimp [b, thresh]
      have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
      have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
      by_cases hpos : 0 < lam r w
      · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        have hvle := hv_min (lam r w) hmemT
        have hlam1 : lam r w = 1 := by
          have hge : (1 : ℚ) ≤ lam r w := by rwa [hv1] at hvle
          exact le_antisymm hle1 hge
        rw [hlam1]
        simp only [hv1, le_refl, ite_true]
      · have hlam0 : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
        rw [hlam0]
        have hnot : ¬ v ≤ (0 : ℚ) := not_le.mpr hv_pos
        simp only [hnot, ite_false]
    have hFb : Fval q n b = (Bq q n : ℚ) := by
      rw [← Fval_congr hlam_b]
      exact heq
    obtain ⟨w, hw3, hwq1, hbw, hbprev⟩ := bool_eq_row2 b hb hFb
    refine ⟨w, hw3, hwq1, ?_⟩
    have hrow2W : rowW q 2 = q - 1 := by unfold rowW; omega
    have h1 : lam 2 w = b 2 w := hlam_b 2 w (by omega) (by omega) (by omega) (by omega)
    have h2 : lam 2 (w - 1) = b 2 (w - 1) :=
      hlam_b 2 (w - 1) (by omega) (by omega) (by omega) (by omega)
    rw [h1, h2, hbw, hbprev]
    norm_num
  · -- `v < 1`: peel below the threshold.
    have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
    let den : ℚ := 1 - v
    have hden_pos : 0 < den := by dsimp [den]; linarith
    let phi : ℚ → ℚ := fun t => (t - v) / den
    let lam' : ℕ → ℕ → ℚ :=
      fun r w => if 0 < lam r w then (lam r w - v) / den else 0
    -- `lam'` is again a staircase table.
    have hlam' : IsStairTable q lam' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r
        dsimp [lam']
        rw [hlam.zero r]
        norm_num
      · intro r w hr2 hrq hw1 hwW
        have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
        dsimp [lam']
        by_cases hpos : 0 < lam r w
        · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
          have hvle := hv_min (lam r w) hmemT
          have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
              (lam r w - v) / den := by simp only [hpos, ite_true]
          rw [hval]
          exact div_nonneg (by linarith) (le_of_lt hden_pos)
        · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
          simp [hz]
      · intro r w hr2 hrq hw1 hwW
        have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
        dsimp [lam']
        by_cases hpos : 0 < lam r w
        · have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
              (lam r w - v) / den := by simp only [hpos, ite_true]
          rw [hval, div_le_one hden_pos]
          linarith
        · have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
          have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
          simp [hz]
      · intro r w hr2 hrq hw1 hw2
        have hmono := hlam.wmono r w hr2 hrq hw1 hw2
        have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 (by omega)
        have hnonneg_w1 := hlam.nonneg r (w + 1) hr2 hrq (by omega) hw2
        have hxv : 0 < lam r w → v ≤ lam r w := by
          intro hpos
          exact hv_min (lam r w) (hmem r w hr2 hrq hw1 (by omega) hpos)
        have hyv : 0 < lam r (w + 1) → v ≤ lam r (w + 1) := by
          intro hpos
          exact hv_min (lam r (w + 1)) (hmem r (w + 1) hr2 hrq (by omega) hw2 hpos)
        dsimp [lam']
        exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
      · intro r w hr3 hrq hw1 hwW
        have hr2 : 2 ≤ r := by omega
        have hmono := hlam.rmono r w hr3 hrq hw1 hwW
        have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 hwW
        have hnonneg_prev := hlam.nonneg (r - 1) w (by omega) (by omega) hw1
          (by unfold rowW at hwW ⊢; omega)
        have hxv : 0 < lam r w → v ≤ lam r w := by
          intro hpos
          exact hv_min (lam r w) (hmem r w hr2 hrq hw1 hwW hpos)
        have hyv : 0 < lam (r - 1) w → v ≤ lam (r - 1) w := by
          intro hpos
          exact hv_min (lam (r - 1) w)
            (hmem (r - 1) w (by omega) (by omega) hw1
              (by unfold rowW at hwW ⊢; omega) hpos)
        dsimp [lam']
        exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
    -- Convex decomposition `lam = v b + (1-v) lam'`.
    have hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        lam r w = v * b r w + (1 - v) * lam' r w := by
      intro r w hr2 hrq hw1 hwW
      have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
      by_cases hpos : 0 < lam r w
      · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        have hvle := hv_min (lam r w) hmemT
        dsimp [b, thresh, lam', den]
        have hb1 : (if v ≤ lam r w then (1 : ℚ) else 0) = 1 := by
          simp only [hvle, ite_true]
        have hl1 : (if 0 < lam r w then (lam r w - v) / (1 - v) else 0) =
            (lam r w - v) / (1 - v) := by simp only [hpos, ite_true]
        rw [hb1, hl1]
        have hden_ne : (1 : ℚ) - v ≠ 0 := by linarith
        field_simp [hden_ne]
        ring
      · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
        dsimp [b, thresh, lam', den]
        have hnot : ¬ v ≤ lam r w := by rw [hz]; exact not_le.mpr hv_pos
        have hnotpos : ¬ 0 < lam r w := hpos
        simp only [hnot, hnotpos, ite_false]
        rw [hz]
        ring
    -- Affine decomposition and equality split.
    have haffine : Fval q n lam = v * Fval q n b + (1 - v) * Fval q n lam' :=
      Fval_affine v (1 - v) (by ring) b lam' lam hrel
    have hlam'_bound : (Bq q n : ℚ) ≤ Fval q n lam' :=
      Fval_ge_Bq q n hq hn lam' hlam'
    have hFb : Fval q n b = (Bq q n : ℚ) := by
      have hv0 : (0 : ℚ) ≤ v := le_of_lt hv_pos
      have h1v0 : (0 : ℚ) ≤ 1 - v := by linarith
      by_contra hne
      have hgt : (Bq q n : ℚ) < Fval q n b := lt_of_le_of_ne hbbound (Ne.symm hne)
      have hmul := mul_lt_mul_of_pos_left hgt hv_pos
      have hother := mul_le_mul_of_nonneg_left hlam'_bound h1v0
      have hlt : v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) <
          v * Fval q n b + (1 - v) * Fval q n lam' :=
        add_lt_add_of_lt_of_le hmul hother
      have hleft : v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) =
          (Bq q n : ℚ) := by ring
      rw [hleft] at hlt
      rw [← haffine, heq] at hlt
      linarith
    obtain ⟨w, hw3, hwq1, hbw, hbprev⟩ := bool_eq_row2 b hb hFb
    refine ⟨w, hw3, hwq1, ?_⟩
    -- The row-2 increment of `lam` is `v` plus a nonnegative contribution.
    have hrow2W : rowW q 2 = q - 1 := by unfold rowW; omega
    have hrel_w := hrel 2 w (by omega) (by omega) (by omega) (by omega)
    have hrel_w1 := hrel 2 (w - 1) (by omega) (by omega) (by omega) (by omega)
    have hlam'_wmono := hlam'.wmono
    have hrow2W' : w - 1 + 1 ≤ rowW q 2 := by rw [hrow2W]; omega
    have hstep := hlam'_wmono 2 (w - 1) (by omega) (by omega) (by omega) hrow2W'
    have hwsub : w - 1 + 1 = w := by omega
    have hmono' : lam' 2 (w - 1) ≤ lam' 2 w := by
      rwa [hwsub] at hstep

    have hdiff : lam 2 w - lam 2 (w - 1) =
        v * (b 2 w - b 2 (w - 1)) +
          (1 - v) * (lam' 2 w - lam' 2 (w - 1)) := by
      linarith
    have hb_diff : b 2 w - b 2 (w - 1) = 1 := by rw [hbw, hbprev]; norm_num
    have hlam'_diff_nonneg : 0 ≤ lam' 2 w - lam' 2 (w - 1) := by linarith
    rw [hdiff, hb_diff]
    have h1v0 : (0 : ℚ) ≤ 1 - v := by linarith
    have hprod : 0 ≤ (1 - v) * (lam' 2 w - lam' 2 (w - 1)) :=
      mul_nonneg h1v0 hlam'_diff_nonneg
    linarith


/-! ## Concentrated profiles have no length-two stratum above level three -/

/-- In a concentrated numerical semigroup, every sum of two elements of
`P ∩ L` is below `4m - rho`, so it cannot lie in level `j ≥ 4`.  Hence
`β_{j,2} = 0` for `j ≥ 4`. -/
lemma gbeta_two_eq_zero_of_concentrated (S : NS) (hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) {j : ℕ} (hj4 : 4 ≤ j) :
    Depth5Gen.gbeta S S.Pleft j 2 = 0 := by
  classical
  -- It suffices to show the exact-length-two stratum at level `j` is empty.
  unfold Depth5Gen.gbeta
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases Depth5Gen.mem_gStratum.mp hx with ⟨hxa, hxsum, -⟩
  -- `x` lies in level `j`.
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxlev : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  -- Extract `a, b ∈ Pleft` with `x = a + b`.
  have hsum1 : x ∈ Section5.sumExact S.Pleft (1 + 1) := by simpa using hxsum
  rw [Section5.mem_sumExact_succ] at hsum1
  rcases hsum1 with ⟨y, hy, a, haP, rfl⟩
  have hy1 : y ∈ Section5.sumExact S.Pleft (0 + 1) := by simpa using hy
  rw [Section5.mem_sumExact_succ] at hy1
  rcases hy1 with ⟨z, hz, b, hbP, rfl⟩
  have hz0 : z = 0 := Section5.mem_sumExact_zero.mp hz
  subst hz0
  -- Every element of `Pleft` lies in level `1`, hence is `< 2m - rho`.
  have hlevel1_of_Pleft : ∀ p ∈ S.Pleft, S.inLevel 1 p := by
    intro p hp
    rw [hconc] at hp
    rw [Section5.firstLevelPrims, Finset.mem_insert] at hp
    rcases hp with rfl | hpX
    · -- The multiplicity lies in level `1`.
      constructor
      · have hm := S.mult_pos
        omega
      · have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
    · exact ((S.mem_Xlevel).1 hpX).2
  have ha_lt : a < 2 * S.mult - S.rho := (hlevel1_of_Pleft a haP).2
  have hb_lt : b < 2 * S.mult - S.rho := (hlevel1_of_Pleft b hbP).2
  have hx_lt : b + a < 4 * S.mult - S.rho := by
    have hsum_lt : b + a < (2 * S.mult - S.rho) + (2 * S.mult - S.rho) :=
      add_lt_add hb_lt ha_lt
    have hr : S.rho < S.mult := S.rho_lt_mult
    omega
  -- But level `j ≥ 4` forces `x ≥ 4m - rho`.
  have h4m : 4 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj4
  have h4sub : 4 * S.mult - S.rho ≤ j * S.mult - S.rho :=
    Nat.sub_le_sub_right h4m S.rho
  have hlowx : 4 * S.mult - S.rho ≤ 0 + b + a :=
    le_trans h4sub hxlev.1
  have hlowx' : 4 * S.mult - S.rho ≤ b + a := by simpa using hlowx
  exact (lt_irrefl (b + a) (lt_of_lt_of_le hx_lt hlowx'))

/-- Row-2 band difference equals the length-two stratum at the next level:
for `3 ≤ w` and `w + 1 ≤ q`,
`h_2^(w) - h_2^(w-1) = β_{w+1,2}`. -/
lemma gBand_two_sub_eq_gbeta (S : NS) (hq : 4 ≤ S.q) {w : ℕ}
    (hw3 : 3 ≤ w) (hwq : w + 1 ≤ S.q) :
    (GeneralProfileBands.gBand S w 2 : ℚ) -
        (GeneralProfileBands.gBand S (w - 1) 2 : ℚ) =
      (Depth5Gen.gbeta S S.Pleft (w + 1) 2 : ℚ) := by
  -- Use the sum formula for `gBand`.
  have h1 : 1 ≤ w := by omega
  have h2 : 1 ≤ w - 1 := by omega
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ 2) h1,
    GeneralProfileBands.gBand_eq_sum_gbeta S (by omega : 1 ≤ 2) h2]
  have hmin1 : min S.q (2 + w - 1) = w + 1 := by omega
  have hmin2 : min S.q (2 + (w - 1) - 1) = w := by omega
  rw [hmin1, hmin2]
  -- Split the last term from the sum over `Icc 2 (w+1)`.
  have hI : Finset.Icc 2 (w + 1) = Finset.Icc 2 w ∪ ({w + 1} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 w) ({w + 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_singleton] at hj'
    omega
  rw [hI, Finset.sum_union hdisj, Finset.sum_singleton, Nat.cast_add]
  ring

/-! ## Theorem `thm:equality` and the sharpness corollaries -/

/-- The `IsStairTable` property of the normalized band table `gLam S`. -/
lemma isStairTable_gLam (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    IsStairTable S.q (GeneralProfileBands.gLam S) := by
  obtain ⟨hnonneg, hle1, hwmono, hrmono, _hzero⟩ :=
    GeneralProfileBands.lambda_inequalities S hq hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact GeneralProfileBands.gLam_zero S r
  · intro r w hr2 hrq hw1 _hwW
    exact hnonneg r w hr2 hrq
  · intro r w hr2 hrq hw1 _hwW
    exact hle1 r w hr2 hrq
  · intro r w hr2 hrq hw1 _hw2
    exact hwmono r w hr2 hrq
  · intro r w hr3 hrq hw1 _hwW
    exact hrmono r w hr3 hrq

/-- **Theorem `thm:equality`** (equality characterization): for a concentrated
semigroup `S` of depth `q ≥ 4` with `n ≥ 2`,
`W_0(S) - rho(S) ≥ B_q(n)`, and equality forces
`B_q(n) = Phi_q(n)`. -/
theorem thm_equality (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 2 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) ∧
      (S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card →
        Bq S.q S.Pleft.card = FinalConditional.Phi S.q S.Pleft.card) := by
  constructor
  · -- The inequality: `thm:band` and `L_p = 0` for concentrated profiles.
    have hband := thm_band S hq (by omega : 1 ≤ S.Pleft.card)
    have hLp : GeneralProfileBands.Lp S = 0 :=
      Paper6Corrected.Lp_eq_zero_of_concentrated (S := S) hconc
    rw [hLp] at hband
    push_cast at hband
    linarith
  · -- Equality forces `B_q(n) = Phi_q(n)`.
    intro heqInt
    by_contra hneq
    -- Then `B_q(n) < Phi_q(n)`.
    have hPhi_le : Bq S.q S.Pleft.card ≤ FinalConditional.Phi S.q S.Pleft.card := by
      have hlast := (bTerm_last_eq_Phi_le_zero S.q S.Pleft.card hq hn).1
      have h := Bq_le_bTerm (q := S.q) (n := S.Pleft.card) (k := S.q - 1)
        (by omega) (by omega) (by omega)
      rwa [hlast] at h
    have hlt : Bq S.q S.Pleft.card < FinalConditional.Phi S.q S.Pleft.card :=
      lt_of_le_of_ne hPhi_le hneq
    -- Convert the integer equality into the rational staircase equality.
    have hF := Paper6Corrected.W0_cast_eq_Fval_of_concentrated S hq hconc hn
    have hFval : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
        (Bq S.q S.Pleft.card : ℚ) := by
      rw [← hF]
      exact_mod_cast heqInt
    have hlam : IsStairTable S.q (GeneralProfileBands.gLam S) :=
      isStairTable_gLam S hq hn
    obtain ⟨w, hw3, hwq1, hdiff⟩ :=
      stair_eq_row2_increment S.q S.Pleft.card hq hn
        (GeneralProfileBands.gLam S) hlam hFval hlt
    -- Convert the `gLam` increment into a positive `h_2` increment.
    have hBpos : (0 : ℚ) < (GeneralProfileBands.gB S.Pleft.card 2 : ℚ) :=
      GeneralProfileBands.gB_cast_pos hn
    have hg1 : (GeneralProfileBands.gBand S w 2 : ℚ) =
        (GeneralProfileBands.gB S.Pleft.card 2 : ℚ) *
          GeneralProfileBands.gLam S 2 w := by
      exact (GeneralProfileBands.gB_mul_gLam (S := S) hn (r := 2) (w := w)
        (by omega : 1 ≤ w)).symm
    have hg2 : (GeneralProfileBands.gBand S (w - 1) 2 : ℚ) =
        (GeneralProfileBands.gB S.Pleft.card 2 : ℚ) *
          GeneralProfileBands.gLam S 2 (w - 1) := by
      exact (GeneralProfileBands.gB_mul_gLam (S := S) hn (r := 2) (w := w - 1)
        (by omega : 1 ≤ w - 1)).symm
    have hgBpos : (0 : ℚ) <
        (GeneralProfileBands.gBand S w 2 : ℚ) -
          (GeneralProfileBands.gBand S (w - 1) 2 : ℚ) := by
      rw [hg1, hg2]
      have := mul_pos hBpos hdiff
      linarith
    -- The band difference is the length-two stratum at level `w + 1`.
    have hgb := gBand_two_sub_eq_gbeta S hq hw3 (by omega : w + 1 ≤ S.q)
    have hgbpos : 0 < Depth5Gen.gbeta S S.Pleft (w + 1) 2 := by
      have hQ : (0 : ℚ) <
          (Depth5Gen.gbeta S S.Pleft (w + 1) 2 : ℚ) := by
        rw [← hgb]
        exact hgBpos
      exact_mod_cast hQ
    -- But concentrated semigroups have `β_{w+1,2} = 0` for `w + 1 ≥ 4`.
    have hgbzero := gbeta_two_eq_zero_of_concentrated S hq hconc (j := w + 1)
      (by omega : 4 ≤ w + 1)
    omega

/-- **Corollary `cor:nonattain`**: for a concentrated semigroup with
`q ≥ 7` and `2 ≤ n ≤ q - 1`, `W_0 - rho ≥ B_q(n) + 1`. -/
theorem cor_nonattain (S : NS) (hq : 7 ≤ S.q) (hconc : IsConcentrated S)
    (hn2 : 2 ≤ S.Pleft.card) (hnq : S.Pleft.card ≤ S.q - 1) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 - (S.rho : ℤ) := by
  have hq4 : 4 ≤ S.q := by omega
  have hge := (thm_equality S hq4 hconc hn2).1
  by_contra hnot
  push_neg at hnot
  have heq : S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card := by omega
  have hBPhi := (thm_equality S hq4 hconc hn2).2 heq
  have hcond := (lem_criterion S.q S.Pleft.card hq4 (by omega)).1 hBPhi
  omega

/-- **Corollary `cor:noattain`**: for `q ≥ 7` and `2 ≤ n ≤ q - 1`,
`B_q(n) < Phi_q(n)`, and no concentrated semigroup attains `B_q(n)`. -/
theorem cor_noattain (q n : ℕ) (hq : 7 ≤ q) (hn2 : 2 ≤ n) (hnq : n ≤ q - 1) :
    Bq q n < FinalConditional.Phi q n ∧
      ∀ S : NS, S.q = q → IsConcentrated S → S.Pleft.card = n →
        S.W0 - (S.rho : ℤ) ≠ Bq q n := by
  have hq4 : 4 ≤ q := by omega
  -- First claim: strict inequality.
  have hle : Bq q n ≤ FinalConditional.Phi q n := by
    have hlast := (bTerm_last_eq_Phi_le_zero q n hq4 hn2).1
    have h := Bq_le_bTerm (q := q) (n := n) (k := q - 1)
      (by omega) (by omega) (by omega)
    rwa [hlast] at h
  have hne : Bq q n ≠ FinalConditional.Phi q n := by
    intro h
    have hcond := (lem_criterion q n hq4 (by omega)).1 h
    omega
  have hlt : Bq q n < FinalConditional.Phi q n :=
    lt_of_le_of_ne hle hne
  refine ⟨hlt, ?_⟩
  intro S hSq hconc hSn heq
  have heq' : S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card := by
    rw [hSq, hSn]
    exact heq
  have hBPhi := (thm_equality S (by omega : 4 ≤ S.q) hconc (by omega : 2 ≤ S.Pleft.card)).2 heq'
  rw [hSq, hSn] at hBPhi
  exact hne hBPhi

#print axioms bool_eq_extract
#print axioms stair_eq_row2_increment

end Paper8
end NumericalSemigroup
