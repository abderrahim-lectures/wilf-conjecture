import Mathlib

/-!
# Boolean truncation defect for every depth (paper `prop:boolallq`)

This file formalizes Proposition `prop:boolallq` of
`papers/wilf-general-profiles.tex` (v3), together with the exact equality
classification of the Boolean extremisers.

For `q ≥ 4` and `n ≥ q + 1` we consider normalized band tables
`λ_{r,w}` on the staircase `2 ≤ r ≤ q`, `1 ≤ w ≤ W_r := q + 1 - r`.
A *Boolean* table takes values in `{0,1}` and satisfies
`λ_{r,w} ≤ λ_{r,w+1}` and `λ_{r,w} ≤ λ_{r-1,w}`.  We put `λ_{r,0} = 0` and

* `α_q(λ) = ∑_{r=2}^q B_r (λ_{r,W_r} - λ_{r,W_r-1})`,
* `C(λ)   = n + ∑_{r=2}^{q-1} B_r λ_{r,W_r-1}`,
* `F_q(n;λ) = q α_q(λ) - (n-1) C(λ) - binom(n+q-3, q-1)`,

where `B_r = binom(n+r-2, r)`.  The theorem is `F_q(n;λ) ≤ 0`.

The proof follows the paper: each row has a cutoff `s_r ∈ [0,W_r]` with
`λ_{r,w} = 1 ↔ s_r < w`; the inter-row monotonicity forces
`s_{r+1} ≥ min(s_r, W_{r+1})`.  Hence there is at most one *B-row*
(`s_r + 1 = W_r`); rows before it are *A-rows* (`s_r + 2 ≤ W_r`) and rows
after it are *C-rows* (`s_r = W_r`).  This reduces `F_q` to the explicit
binomial expression `F_q^{(k)}`, and a ratio-monotonicity argument proves it
is nonpositive.

No `native_decide`, no new axioms: everything is ordinary kernel-checked
arithmetic.
-/

open scoped BigOperators
open Finset

namespace BooleanAllQ

/-! ## Basic definitions -/

/-- Row width `W_r = q + 1 - r`. -/
def W (q r : ℕ) : ℕ := q + 1 - r

/-- Binomial coefficient `B_r = binom(n + r - 2, r)`, as an integer. -/
def B (n r : ℕ) : ℤ := (Nat.choose (n + r - 2) r : ℤ)

/-- Boolean normalized band table on the staircase `2 ≤ r ≤ q`,
`1 ≤ w ≤ W q r`. -/
structure IsBoolTable (q : ℕ) (lam : ℕ → ℕ → ℤ) : Prop where
  /-- The dummy entry `λ_{r,0}` is declared to be `0`. -/
  zero : ∀ r, lam r 0 = 0
  /-- Boolean entries on the staircase. -/
  bool : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ W q r →
    lam r w = 0 ∨ lam r w = 1
  /-- Monotonicity in the width variable `w`. -/
  wmono : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ W q r →
    lam r w ≤ lam r (w + 1)
  /-- Inter-row monotonicity `λ_{r,w} ≤ λ_{r-1,w}`. -/
  rmono : ∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ W q r →
    lam r w ≤ lam (r - 1) w

/-- `α_q(λ) = ∑_{r=2}^q B_r (λ_{r,W_r} - λ_{r,W_r-1})`. -/
def alphaQ (n q : ℕ) (lam : ℕ → ℕ → ℤ) : ℤ :=
  ∑ r ∈ Finset.Icc 2 q,
    B n r * (lam r (W q r) - lam r (W q r - 1))

/-- `C(λ) = n + ∑_{r=2}^{q-1} B_r λ_{r,W_r-1}`. -/
def Cval (n q : ℕ) (lam : ℕ → ℕ → ℤ) : ℤ :=
  (n : ℤ) + ∑ r ∈ Finset.Icc 2 (q - 1),
    B n r * lam r (W q r - 1)

/-- The truncation defect functional `F_q(n;λ)`. -/
def Fval (n q : ℕ) (lam : ℕ → ℕ → ℤ) : ℤ :=
  (q : ℤ) * alphaQ n q lam - ((n : ℤ) - 1) * Cval n q lam -
    (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-! ## Single-row cutoffs -/

/-- A monotone Boolean row on `1..W` has a unique cutoff `s ∈ [0,W]`:
`f w = 1 ↔ s < w`. -/
lemma row_cutoff {W : ℕ} (f : ℕ → ℤ) (h0 : f 0 = 0)
    (hb : ∀ w, 1 ≤ w → w ≤ W → f w = 0 ∨ f w = 1)
    (hm : ∀ w, 1 ≤ w → w + 1 ≤ W → f w ≤ f (w + 1)) :
    ∃ s ≤ W, ∀ w, 1 ≤ w → w ≤ W → (f w = 1 ↔ s < w) := by
  classical
  -- Monotonicity extends to arbitrary comparable indices.
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ W → f a ≤ f b := by
    intro a b ha hab hbW
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
        exact le_trans (ih (by omega))
          (hm b (by omega) (by omega))
  by_cases h : ∃ w, 1 ≤ w ∧ w ≤ W ∧ f w = 1
  · set w0 := Nat.find h with hw0def
    have hspec := Nat.find_spec h
    refine ⟨w0 - 1, by omega, ?_⟩
    intro w hw1 hwW
    constructor
    · intro hfw
      by_contra hlt
      have hwlt : w < w0 := by omega
      exact Nat.find_min h hwlt ⟨hw1, hwW, hfw⟩
    · intro hs
      have hw0le : w0 ≤ w := by omega
      have hw0val : f w0 = 1 := hspec.2.2
      have hle := hmono w0 w (by omega) hw0le hwW
      rw [hw0val] at hle
      rcases hb w hw1 hwW with hzero | hone
      · omega
      · exact hone
  · push_neg at h
    refine ⟨W, le_rfl, ?_⟩
    intro w hw1 hwW
    constructor
    · intro hfw
      exact absurd hfw (h w hw1 hwW)
    · intro hWlt
      omega

/-! ## Cutoff characterization of top-row differences -/

section CutoffProps

variable {q : ℕ} {lam : ℕ → ℕ → ℤ}

/-- Choose cutoffs for all rows of a Boolean table. -/
lemma exists_cutoffs (h : IsBoolTable q lam) :
    ∃ s : ℕ → ℕ, ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w) := by
  have hcut : ∀ r, ∃ s : ℕ, 2 ≤ r → r ≤ q →
      s ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s < w) := by
    intro r
    by_cases hr : 2 ≤ r ∧ r ≤ q
    · obtain ⟨s, hs, hspec⟩ := row_cutoff (W := W q r) (lam r) (h.zero r)
        (fun w hw1 hwW => h.bool r w hr.1 hr.2 hw1 hwW)
        (fun w hw1 hw2 => h.wmono r w hr.1 hr.2 hw1 hw2)
      exact ⟨s, fun _ _ => ⟨hs, hspec⟩⟩
    · exact ⟨0, fun h2 hq => absurd ⟨h2, hq⟩ hr⟩
  choose s hs using hcut
  exact ⟨s, fun r hr2 hrq => hs r hr2 hrq⟩

/-- For a valid row, the top entry is `1` exactly when `s r < W q r`. -/
lemma lam_top_eq (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    lam r (W q r) = if s r < W q r then 1 else 0 := by
  have hW1 : 1 ≤ W q r := by unfold W; omega
  have hspec := (hs r hr2 hrq).2 (W q r) hW1 le_rfl
  by_cases hlt : s r < W q r
  · rw [if_pos hlt]
    exact hspec.mpr hlt
  · rw [if_neg hlt]
    rcases h.bool r (W q r) hr2 hrq hW1 le_rfl with h0 | h1
    · exact h0
    · exact absurd (hspec.mp h1) hlt

/-- For a valid row, the entry at `W q r - 1` is `1` exactly when
`s r + 1 < W q r`. -/
lemma lam_top_pred_eq (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    lam r (W q r - 1) = if s r + 1 < W q r then 1 else 0 := by
  have hW1 : 1 ≤ W q r := by unfold W; omega
  by_cases hW : W q r = 1
  · have hzero : lam r (W q r - 1) = 0 := by
      rw [hW]; simpa using h.zero r
    have hnot : ¬ (s r + 1 < W q r) := by omega
    rw [if_neg hnot, hzero]
  · have hw1 : 1 ≤ W q r - 1 := by omega
    have hspec := (hs r hr2 hrq).2 (W q r - 1) hw1 (by omega)
    by_cases hlt : s r + 1 < W q r
    · rw [if_pos hlt]
      have hlt' : s r < W q r - 1 := by omega
      exact hspec.mpr hlt'
    · rw [if_neg hlt]
      rcases h.bool r (W q r - 1) hr2 hrq hw1 (by omega) with h0 | h1
      · exact h0
      · exfalso
        have hlt' : s r < W q r - 1 := hspec.mp h1
        omega

/-- A row's type is determined by its cutoff. -/
lemma top_diff_eq (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    lam r (W q r) - lam r (W q r - 1) =
      if s r + 1 = W q r then 1 else 0 := by
  rw [lam_top_eq h hs hr2 hrq, lam_top_pred_eq h hs hr2 hrq]
  have hle := (hs r hr2 hrq).1
  have hW1 : 1 ≤ W q r := by unfold W; omega
  by_cases hB : s r + 1 = W q r
  · have ht : s r < W q r := by omega
    have hp : ¬ (s r + 1 < W q r) := by omega
    rw [if_pos ht, if_neg hp, if_pos hB]
    norm_num
  · rw [if_neg hB]
    by_cases hA : s r + 1 < W q r
    · have ht : s r < W q r := by omega
      rw [if_pos ht, if_pos hA]
      norm_num
    · have ht : ¬ (s r < W q r) := by omega
      have hp : ¬ (s r + 1 < W q r) := hA
      rw [if_neg ht, if_neg hp]
      norm_num

/-- `λ_{r,W_r-1} = 1` exactly for an A-row (`s r + 2 ≤ W_r`). -/
lemma top_pred_eq_one_iff (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    lam r (W q r - 1) = 1 ↔ s r + 2 ≤ W q r := by
  rw [lam_top_pred_eq h hs hr2 hrq]
  by_cases h : s r + 1 < W q r
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    constructor
    · norm_num
    · omega

end CutoffProps

/-! ## Monotonicity relation between consecutive cutoffs -/

section CutoffRelation

variable {q : ℕ} {lam : ℕ → ℕ → ℤ}

/-- Inter-row monotonicity is equivalent to
`s_{r+1} ≥ min(s_r, W_{r+1})`. -/
lemma cutoff_step (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r + 1 ≤ q) :
    min (s r) (W q (r + 1)) ≤ s (r + 1) := by
  have hr2' : 2 ≤ r + 1 := by omega
  have hrq' : r + 1 ≤ q := hrq
  have hs_le0 : s r ≤ W q r := (hs r hr2 (by omega)).1
  have hs_le1 : s (r + 1) ≤ W q (r + 1) := (hs (r + 1) hr2' hrq').1
  -- If the next row is completely zero, the inequality is trivial.
  by_cases hfull : s (r + 1) = W q (r + 1)
  · rw [hfull]
    exact min_le_right _ _
  -- Otherwise `w = s_{r+1}+1` is an active entry in row `r+1`.
  have hlt : s (r + 1) < W q (r + 1) :=
    lt_of_le_of_ne hs_le1 hfull
  let w := s (r + 1) + 1
  have hw1 : 1 ≤ w := by omega
  have hwW1 : w ≤ W q (r + 1) := by omega
  have hspec1 := (hs (r + 1) hr2' hrq').2 w hw1 hwW1
  have hlam1 : lam (r + 1) w = 1 := hspec1.mpr (by omega)
  have hWle : W q (r + 1) ≤ W q r := by unfold W; omega
  have hwW0 : w ≤ W q r := le_trans hwW1 hWle
  have hle : lam (r + 1) w ≤ lam r w := by
    simpa using h.rmono (r + 1) w (by omega) hrq' hw1 hwW1
  have hlam0 : lam r w = 1 := by
    rw [hlam1] at hle
    rcases h.bool r w hr2 (by omega) hw1 hwW0 with h0 | h1
    · omega
    · exact h1
  have hspec0 := (hs r hr2 (by omega)).2 w hw1 hwW0
  have hsr : s r < w := hspec0.mp hlam0
  exact le_trans (min_le_left _ _) (by omega)

/-- Once a row is of type B or C (`s_r + 1 ≥ W_r`), every later row is
of type C (`s_{r'} = W_{r'}`). -/
lemma cutoff_later_C (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q)
    (hge : W q r - 1 ≤ s r) :
    ∀ r', r < r' → r' ≤ q → s r' = W q r' := by
  intro r'
  induction r' with
  | zero => intro hlt; omega
  | succ r' ih =>
      intro hlt hle
      by_cases heq : r' = r
      · subst r'
        -- Base step: row `r+1`.
        have hstep := cutoff_step h hs hr2 (by omega)
        have hW : W q (r + 1) = W q r - 1 := by unfold W; omega
        have hmin : min (s r) (W q (r + 1)) = W q (r + 1) := by
          apply le_antisymm
          · exact min_le_right _ _
          · rw [hW]
            exact le_min hge le_rfl
        have hge_next : W q (r + 1) ≤ s (r + 1) := by
          have := hstep
          rwa [hmin] at this
        have hle_next : s (r + 1) ≤ W q (r + 1) :=
          (hs (r + 1) (by omega) (by omega)).1
        omega
      · -- Inductive step: rows after `r+1` continue to be C.
        have hrr' : r < r' := by omega
        have hr'q : r' ≤ q := by omega
        have hs' : s r' = W q r' := ih hrr' hr'q
        have hstep := cutoff_step h hs (by omega : 2 ≤ r') (by omega : r' + 1 ≤ q)
        have hW : W q (r' + 1) = W q r' - 1 := by unfold W; omega
        have hge' : W q r' - 1 ≤ s r' := by omega
        have hmin : min (s r') (W q (r' + 1)) = W q (r' + 1) := by
          apply le_antisymm
          · exact min_le_right _ _
          · rw [hW]
            exact le_min hge' le_rfl
        have hge_next : W q (r' + 1) ≤ s (r' + 1) := by
          have := hstep
          rwa [hmin] at this
        have hle_next : s (r' + 1) ≤ W q (r' + 1) :=
          (hs (r' + 1) (by omega) (by omega)).1
        omega

/-- A B-row is unique: two rows cannot both satisfy `s_r + 1 = W_r`. -/
lemma unique_B_row (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {r1 r2 : ℕ} (h1a : 2 ≤ r1) (h1b : r1 ≤ q)
    (h2a : 2 ≤ r2) (h2b : r2 ≤ q)
    (hB1 : s r1 + 1 = W q r1) (hB2 : s r2 + 1 = W q r2) :
    r1 = r2 := by
  by_contra hne
  have hge1 : W q r1 - 1 ≤ s r1 := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hCr2 := cutoff_later_C h hs h1a h1b hge1 r2 hlt h2b
    omega
  · have hCr1 := cutoff_later_C h hs h2a h2b (by omega) r1 hgt h1b
    omega

/-- Rows strictly before a B-row are A-rows: `s_r + 2 ≤ W_r`. -/
lemma before_B_is_A (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {k r : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ q) (hBk : s k + 1 = W q k)
    (hr2 : 2 ≤ r) (hrk : r < k) :
    s r + 2 ≤ W q r := by
  have hrq : r ≤ q := by omega
  have hle := (hs r hr2 hrq).1
  by_contra hnot
  -- Since `s_r ≤ W_r`, failure of A means row `r` is B or C.
  have hge : W q r - 1 ≤ s r := by omega
  have hCk := cutoff_later_C h hs hr2 hrq hge k hrk hkq
  omega

/-- Rows strictly after a B-row are C-rows: `s_r = W_r`. -/
lemma after_B_is_C (h : IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (lam r w = 1 ↔ s r < w))
    {k r : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ q) (hBk : s k + 1 = W q k)
    (hrk : k < r) (hrq : r ≤ q) :
    s r = W q r := by
  exact cutoff_later_C h hs hk2 hkq (by omega) r hrk hrq

end CutoffRelation

/-! ## Hockey-stick and binomial identities -/

section BinomialAlgebra

/-- Hockey-stick in integer form:
`n + ∑_{r=2}^{k-1} binom(n+r-2,r) = binom(n+k-2,k-1)`. -/
lemma hockey (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 2 ≤ k) :
    (n : ℤ) + ∑ r ∈ Finset.Icc 2 (k - 1), B n r =
      (Nat.choose (n + k - 2) (k - 1) : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
      have hIcc : Finset.Icc 2 (2 - 1) = ∅ := by
        ext r
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hIcc, Finset.sum_empty]
      have harg : n + 2 - 2 = n := by omega
      rw [harg, Nat.choose_one_right]
      simp
  | succ k hk ih =>
      have hset : Finset.Icc 2 k =
          insert k (Finset.Icc 2 (k - 1)) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hknot : k ∉ Finset.Icc 2 (k - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [show k + 1 - 1 = k by omega, hset, Finset.sum_insert hknot]
      have hBk : B n k = (Nat.choose (n + k - 2) k : ℤ) := rfl
      have harg1 : n + k - 2 + 1 = n + k - 1 := by omega
      have harg2 : k - 1 + 1 = k := by omega
      have hpascal' : Nat.choose (n + k - 2 + 1) k =
          Nat.choose (n + k - 2) (k - 1) + Nat.choose (n + k - 2) k := by
        have hpascal := Nat.choose_succ_succ' (n + k - 2) (k - 1)
        rwa [harg2] at hpascal
      -- `n + (B n k + sum) = (C(n+k-2,k-1) + C(n+k-2,k))`
      calc
        (n : ℤ) + (B n k + ∑ r ∈ Finset.Icc 2 (k - 1), B n r)
            = ((n : ℤ) + ∑ r ∈ Finset.Icc 2 (k - 1), B n r) + B n k := by ring
        _ = (Nat.choose (n + k - 2) (k - 1) : ℤ) +
              (Nat.choose (n + k - 2) k : ℤ) := by rw [ih, hBk]
        _ = (((Nat.choose (n + k - 2) (k - 1) +
                Nat.choose (n + k - 2) k) : ℕ) : ℤ) := by push_cast; ring
        _ = ((Nat.choose (n + k - 2 + 1) k : ℕ) : ℤ) := by
              rw [hpascal']
        _ = (Nat.choose (n + (k + 1) - 2) (k + 1 - 1) : ℤ) := by
              have hEq : Nat.choose (n + k - 2 + 1) k =
                  Nat.choose (n + (k + 1) - 2) (k + 1 - 1) := by
                rw [show n + k - 2 + 1 = n + (k + 1) - 2 by omega]
                congr 1 <;> omega
              rw [hEq]

/-- Identity `k * C(n+k-2,k) = (n-1) * C(n+k-2,k-1)`. -/
lemma choose_mul_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℤ) * (Nat.choose (n + k - 2) k : ℤ) =
      ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) := by
  have h := Nat.choose_succ_right_eq (n + k - 2) (k - 1)
  have hk' : k - 1 + 1 = k := by omega
  have hsub : n + k - 2 - (k - 1) = n - 1 := by omega
  rw [hk', hsub] at h
  have hZ : ((Nat.choose (n + k - 2) k : ℕ) : ℤ) * (k : ℤ) =
      ((Nat.choose (n + k - 2) (k - 1) : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn1] at hZ
  linarith

/-- Identity `(k-1) * C(n+k-2,k-1) = (n+k-2) * C(n+k-3,k-2)`. -/
lemma choose_pred_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((k : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) =
      ((n + k - 2 : ℕ) : ℤ) * (Nat.choose (n + k - 3) (k - 2) : ℤ) := by
  have h1 : n + k - 3 + 1 = n + k - 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  have h := Nat.add_one_mul_choose_eq (n + k - 3) (k - 2)
  rw [h1, h2] at h
  have hk1 : 1 ≤ k := by omega
  have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [← hkcast]
  rw [mul_comm]
  exact_mod_cast h.symm

/-- Ratio step: for `2 ≤ k ≤ q-2` and `n ≥ q+1`,
`(k+1) L_k ≤ k L_{k+1}` where
`L_k = (n-1)(q-k) binom(n+k-2,k-1)`. -/
lemma L_step {n q k : ℕ} (hn : q + 1 ≤ n) (hk2 : 2 ≤ k) (hkq : k ≤ q - 2) :
    ((k : ℤ) + 1) *
        (((n : ℤ) - 1) * ((q : ℤ) - (k : ℤ)) *
          (Nat.choose (n + k - 2) (k - 1) : ℤ)) ≤
      (k : ℤ) *
        (((n : ℤ) - 1) * ((q : ℤ) - ((k : ℤ) + 1)) *
          (Nat.choose (n + k - 1) k : ℤ)) := by
  -- Binomial identity `k * C(n+k-1,k) = (n+k-1) * C(n+k-2,k-1)`.
  have hchoose' : (k : ℤ) * (Nat.choose (n + k - 1) k : ℤ) =
      ((n : ℤ) + (k : ℤ) - 1) *
        (Nat.choose (n + k - 2) (k - 1) : ℤ) := by
    have h := choose_pred_mul (n := n) (k := k + 1)
      (by omega : 1 ≤ n) (by omega : 2 ≤ k + 1)
    have h1 : n + (k + 1) - 2 = n + k - 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    have h3 : n + (k + 1) - 3 = n + k - 2 := by omega
    have h4 : k + 1 - 2 = k - 1 := by omega
    rw [h1, h2, h3, h4] at h
    have hkcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    have hnk1 : 1 ≤ n + k := by omega
    have hncast : ((n + k - 1 : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) - 1 := by
      rw [Nat.cast_sub hnk1, Nat.cast_add, Nat.cast_one]
    rw [hkcast, hncast] at h
    exact h
  -- Scalar inequality coming from `n ≥ q+1` and `k ≤ q-2`.
  have hpoly : ((k : ℤ) + 1) * ((q : ℤ) - (k : ℤ)) ≤
      ((q : ℤ) - ((k : ℤ) + 1)) * ((n : ℤ) + (k : ℤ) - 1) := by
    have hnZ : (q : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
    have hq2cast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
    have hkqZ : (k : ℤ) ≤ (q : ℤ) - 2 := by
      have hkqN : (k : ℤ) ≤ ((q - 2 : ℕ) : ℤ) := by exact_mod_cast hkq
      rwa [hq2cast] at hkqN
    have hd : (0 : ℤ) ≤ (n : ℤ) - ((q : ℤ) + 1) := by linarith
    have h1 : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - (k : ℤ) - 2) :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : (0 : ℤ) ≤ ((n : ℤ) - ((q : ℤ) + 1)) *
        ((q : ℤ) - (k : ℤ) - 1) :=
      mul_nonneg hd (by linarith)
    nlinarith
  set C0 : ℤ := (Nat.choose (n + k - 2) (k - 1) : ℤ)
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  have hnZ1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hA : 0 ≤ ((n : ℤ) - 1) * C0 := mul_nonneg (by linarith) hC0
  -- Rewrite the two sides as a common nonnegative factor times the scalar inequality.
  have hlhs : ((k : ℤ) + 1) *
        (((n : ℤ) - 1) * ((q : ℤ) - (k : ℤ)) * C0) =
      (((n : ℤ) - 1) * C0) *
        (((k : ℤ) + 1) * ((q : ℤ) - (k : ℤ))) := by ring
  have hrhs : (k : ℤ) *
        (((n : ℤ) - 1) * ((q : ℤ) - ((k : ℤ) + 1)) *
          (Nat.choose (n + k - 1) k : ℤ)) =
      (((n : ℤ) - 1) * C0) *
        (((q : ℤ) - ((k : ℤ) + 1)) * ((n : ℤ) + (k : ℤ) - 1)) := by
    have h' : (k : ℤ) *
        (((n : ℤ) - 1) * ((q : ℤ) - ((k : ℤ) + 1)) *
          (Nat.choose (n + k - 1) k : ℤ)) =
        ((n : ℤ) - 1) * ((q : ℤ) - ((k : ℤ) + 1)) *
          ((k : ℤ) * (Nat.choose (n + k - 1) k : ℤ)) := by ring
    rw [h', hchoose']
    dsimp [C0]
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hpoly hA

/-- Final arithmetic bound
`L_k ≤ k * binom(n+q-3,q-1)` for `2 ≤ k ≤ q-1` and `n ≥ q+1`. -/
lemma L_le_k_Ctop {n q k : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 1) :
    ((n : ℤ) - 1) * ((q : ℤ) - (k : ℤ)) *
        (Nat.choose (n + k - 2) (k - 1) : ℤ) ≤
      (k : ℤ) * (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  set Ctop : ℤ := (Nat.choose (n + q - 3) (q - 1) : ℤ)
  let L : ℕ → ℤ := fun j =>
    ((n : ℤ) - 1) * ((q : ℤ) - (j : ℤ)) *
      (Nat.choose (n + j - 2) (j - 1) : ℤ)
  -- Decreasing induction from `q-1` down to `2`.
  have hdec : ∀ m ≤ q - 1, (2 ≤ m → L m ≤ (m : ℤ) * Ctop) := by
    intro m hm
    refine Nat.decreasingInduction (n := q - 1)
      (motive := fun m _ => (2 ≤ m → L m ≤ (m : ℤ) * Ctop)) ?_ ?_ hm
    · intro k hklt ih hk2
      have hkq2 : k ≤ q - 2 := by omega
      have hstep := L_step (n := n) (q := q) (k := k) hn hk2 hkq2
      have hih : L (k + 1) ≤ ((k + 1 : ℕ) : ℤ) * Ctop := by
        apply ih (by omega)
      -- Combine the ratio step with the induction hypothesis.
      have hLkp1 : L (k + 1) =
          ((n : ℤ) - 1) * ((q : ℤ) - ((k : ℤ) + 1)) *
            (Nat.choose (n + k - 1) k : ℤ) := by
        dsimp [L]
        rw [show n + (k + 1) - 2 = n + k - 1 by omega]
      have hstep' : ((k : ℤ) + 1) * L k ≤ (k : ℤ) * L (k + 1) := by
        rw [hLkp1]
        simpa [L] using hstep
      have h1 : ((k : ℤ) + 1) * L k ≤ ((k : ℤ) + 1) * ((k : ℤ) * Ctop) := by
        calc
          ((k : ℤ) + 1) * L k
              ≤ (k : ℤ) * L (k + 1) := hstep'
          _ ≤ (k : ℤ) * (((k : ℤ) + 1) * Ctop) := by
                apply mul_le_mul_of_nonneg_left
                · simpa [Nat.cast_add, Nat.cast_one] using hih
                · positivity
          _ = ((k : ℤ) + 1) * ((k : ℤ) * Ctop) := by ring
      exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < (k : ℤ) + 1)).mp h1
    · intro hk2
      -- Base case `k = q-1`.
      have hbase := choose_mul_eq (n := n) (k := q - 1)
        (by omega : 1 ≤ n) (by omega : 1 ≤ q - 1)
      have harith : n + (q - 1) - 2 = n + q - 3 := by omega
      have hkarg : (q - 1) - 1 = q - 2 := by omega
      rw [harith, hkarg] at hbase
      -- `L (q-1) = (n-1) * C(n+q-3,q-2)` and `(q-1)*Ctop` equal the same
      dsimp [L, Ctop]
      rw [harith, hkarg]
      have hqsub : (q : ℤ) - ((q - 1 : ℕ) : ℤ) = 1 := by
        have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        linarith
      rw [hqsub]
      -- hbase : (q-1) * C(n+q-3,q-1) = (n-1) * C(n+q-3,q-2)
      rw [hbase]
      simp
  exact hdec k (by omega) hk2

/-- The explicit `k`-th B-row value `F_q^{(k)}(n)` is nonpositive. -/
theorem F_explicit_nonpos {n q k : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q) :
    (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
      ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
      (Nat.choose (n + q - 3) (q - 1) : ℤ) ≤ 0 := by
  set Ctop : ℤ := (Nat.choose (n + q - 3) (q - 1) : ℤ)
  have hCtop : 0 ≤ Ctop := by
    dsimp [Ctop]
    positivity
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
  -- The key binomial difference multiplied by `k`.
  have hkmul : (k : ℤ) *
      ((q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
        ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ)) =
      ((n : ℤ) - 1) * ((q : ℤ) - (k : ℤ)) *
        (Nat.choose (n + k - 2) (k - 1) : ℤ) := by
    have hc := choose_mul_eq (n := n) (k := k) hn1 hk1
    calc
      (k : ℤ) * ((q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
          ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ))
          = (q : ℤ) * ((k : ℤ) * (Nat.choose (n + k - 2) k : ℤ)) -
              ((n : ℤ) - 1) * ((k : ℤ) *
                (Nat.choose (n + k - 2) (k - 1) : ℤ)) := by ring
      _ = (q : ℤ) * (((n : ℤ) - 1) *
              (Nat.choose (n + k - 2) (k - 1) : ℤ)) -
            ((n : ℤ) - 1) * ((k : ℤ) *
              (Nat.choose (n + k - 2) (k - 1) : ℤ)) := by rw [hc]
      _ = ((n : ℤ) - 1) * ((q : ℤ) - (k : ℤ)) *
              (Nat.choose (n + k - 2) (k - 1) : ℤ) := by ring
  by_cases hkq' : k = q
  · -- `k = q`: the first two terms cancel exactly.
    subst k
    have hc := choose_mul_eq (n := n) (k := q) hn1 (by omega : 1 ≤ q)
    have harg : n + q - 2 = n + q - 2 := rfl
    -- combine
    have hzero : (q : ℤ) * (Nat.choose (n + q - 2) q : ℤ) -
        ((n : ℤ) - 1) * (Nat.choose (n + q - 2) (q - 1) : ℤ) = 0 := by
      linarith
    rw [hzero]
    dsimp [Ctop]
    have : (0 : ℤ) ≤ (Nat.choose (n + q - 3) (q - 1) : ℤ) := by positivity
    linarith
  · by_cases hkq'' : k = q - 1
    · -- `k = q-1`: `F_q^{(q-1)} = 0`.
      subst k
      have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      have hc := choose_mul_eq (n := n) (k := q - 1)
        hn1 (by omega : 1 ≤ q - 1)
      rw [show n + (q - 1) - 2 = n + q - 3 by omega,
          show (q - 1) - 1 = q - 2 by omega, hqcast] at hc
      rw [show n + (q - 1) - 2 = n + q - 3 by omega,
          show (q - 1) - 1 = q - 2 by omega]
      dsimp [Ctop]
      linarith
    · -- `k ≤ q-2`: use the ratio bound.
      have hkq2 : k ≤ q - 2 := by omega
      have hL := L_le_k_Ctop (n := n) (q := q) (k := k) hq hn hk2
        (by omega : k ≤ q - 1)
      have hkdiff : (k : ℤ) *
          ((q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
            ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
            Ctop) ≤ 0 := by
        have hkexpr : (k : ℤ) *
            ((q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
              ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
              Ctop) =
            (((n : ℤ) - 1) * ((q : ℤ) - (k : ℤ)) *
              (Nat.choose (n + k - 2) (k - 1) : ℤ)) - (k : ℤ) * Ctop := by
          rw [mul_sub, ← hkmul]
        rw [hkexpr]
        linarith
      have hnonpos : (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
            ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
            Ctop ≤ 0 := by
        have hmul : (k : ℤ) *
            ((q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
              ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
              Ctop) ≤ (k : ℤ) * 0 := by
          simpa using hkdiff
        exact (mul_le_mul_iff_right₀ hkpos).mp hmul
      dsimp [Ctop] at hnonpos
      exact hnonpos

end BinomialAlgebra

/-! ## Assembling the Boolean truncation defect -/

section MainBoolean

variable {n q : ℕ} {lam : ℕ → ℕ → ℤ}

/-- **Boolean truncation defect for every depth** (paper
Proposition `prop:boolallq`): for every Boolean normalized band table on the
staircase `2 ≤ r ≤ q`, `1 ≤ w ≤ W_r`, and every `n ≥ q+1`, the defect
functional `F_q(n;λ)` is nonpositive. -/
theorem Fval_nonpos (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (h : IsBoolTable q lam) :
    Fval n q lam ≤ 0 := by
  obtain ⟨s, hs⟩ := exists_cutoffs h
  have hn2 : 2 ≤ n := by omega
  have halpha : ∀ r ∈ Finset.Icc 2 q,
      lam r (W q r) - lam r (W q r - 1) =
        if s r + 1 = W q r then 1 else 0 := by
    intro r hr
    exact top_diff_eq h hs (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
  by_cases hex : ∃ k, 2 ≤ k ∧ k ≤ q ∧ s k + 1 = W q k
  · -- There is a (unique) B-row `k`.
    obtain ⟨k, hk2, hkq, hBk⟩ := hex
    have huniq : ∀ r, 2 ≤ r → r ≤ q → s r + 1 = W q r → r = k := by
      intro r hr2 hrq hBr
      exact unique_B_row h hs hr2 hrq hk2 hkq hBr hBk
    -- The top differences vanish except at row `k`.
    have halpha_eq : alphaQ n q lam = B n k := by
      unfold alphaQ
      have hstep : ∀ r ∈ Finset.Icc 2 q,
          B n r * (lam r (W q r) - lam r (W q r - 1)) =
            if r = k then B n r else 0 := by
        intro r hr
        obtain ⟨hr2, hrq⟩ := Finset.mem_Icc.mp hr
        rw [halpha r hr]
        by_cases hrk : r = k
        · subst r
          simp [hBk]
        · have hnot : ¬ (s r + 1 = W q r) := by
            intro hBr
            exact hrk (huniq r hr2 hrq hBr)
          simp [hrk, hnot]
      calc
        ∑ r ∈ Finset.Icc 2 q,
              B n r * (lam r (W q r) - lam r (W q r - 1))
            = ∑ r ∈ Finset.Icc 2 q, (if r = k then B n r else 0) :=
                Finset.sum_congr rfl hstep
        _ = B n k := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro r _ hrne
                simp [hrne]
              · intro hknot
                exact absurd (Finset.mem_Icc.mpr ⟨hk2, hkq⟩) hknot
    -- The entries at `W_r - 1` are `1` exactly for rows before `k`.
    have hCrow : ∀ r ∈ Finset.Icc 2 (q - 1),
        lam r (W q r - 1) = if r < k then 1 else 0 := by
      intro r hr
      obtain ⟨hr2, hrq1⟩ := Finset.mem_Icc.mp hr
      have hrq : r ≤ q := by omega
      by_cases hrk : r < k
      · rw [if_pos hrk]
        have hA := before_B_is_A h hs hk2 hkq hBk hr2 hrk
        exact (top_pred_eq_one_iff h hs hr2 hrq).mpr hA
      · rw [if_neg hrk]
        rw [lam_top_pred_eq h hs hr2 hrq]
        have hnotlt : ¬ (s r + 1 < W q r) := by
          by_cases hreq : r = k
          · subst r
            omega
          · have hgt : k < r := by omega
            have hC := after_B_is_C h hs hk2 hkq hBk hgt hrq
            omega
        rw [if_neg hnotlt]
    have hCval_eq : Cval n q lam =
        (n : ℤ) + ∑ r ∈ Finset.Icc 2 (k - 1), B n r := by
      unfold Cval
      congr 1
      have hsum1 : (∑ r ∈ Finset.Icc 2 (q - 1),
          B n r * lam r (W q r - 1)) =
          ∑ r ∈ Finset.Icc 2 (q - 1), B n r * (if r < k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hCrow r hr]
      rw [hsum1]
      have hsum2 : (∑ r ∈ Finset.Icc 2 (q - 1),
          B n r * (if r < k then (1 : ℤ) else 0)) =
          ∑ r ∈ Finset.Icc 2 (q - 1), (if r < k then B n r else 0) := by
        apply Finset.sum_congr rfl
        intro r _
        split_ifs <;> simp
      rw [hsum2]
      have hfilter : (Finset.Icc 2 (q - 1)).filter (fun r => r < k) =
          Finset.Icc 2 (k - 1) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, hfilter]
    have hFexpr : Fval n q lam =
        (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
          ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
          (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
      unfold Fval
      rw [halpha_eq, hCval_eq]
      have hBk' : B n k = (Nat.choose (n + k - 2) k : ℤ) := rfl
      rw [hBk', hockey n hn2 k hk2]
    rw [hFexpr]
    exact F_explicit_nonpos hq hn hk2 hkq
  · -- No B-row: then `α_q(λ) = 0` and `C(λ) ≥ n`.
    have htop0 : ∀ r ∈ Finset.Icc 2 q,
        lam r (W q r) - lam r (W q r - 1) = 0 := by
      intro r hr
      rw [halpha r hr]
      have hnot : ¬ (s r + 1 = W q r) := by
        intro hBr
        exact hex ⟨r, (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2, hBr⟩
      simp [hnot]
    have hα0 : alphaQ n q lam = 0 := by
      unfold alphaQ
      apply Finset.sum_eq_zero
      intro r hr
      rw [htop0 r hr]
      ring
    have hCge : (n : ℤ) ≤ Cval n q lam := by
      unfold Cval
      have hsum_nonneg : (0 : ℤ) ≤
          ∑ r ∈ Finset.Icc 2 (q - 1), B n r * lam r (W q r - 1) := by
        apply Finset.sum_nonneg
        intro r hr
        obtain ⟨hr2, hrq1⟩ := Finset.mem_Icc.mp hr
        have hrq : r ≤ q := by omega
        have hW2 : 2 ≤ W q r := by unfold W; omega
        have hw1 : 1 ≤ W q r - 1 := by omega
        have hwW : W q r - 1 ≤ W q r := by omega
        have hBr : (0 : ℤ) ≤ B n r := by
          dsimp [B]
          positivity
        have hlam : (0 : ℤ) ≤ lam r (W q r - 1) := by
          rcases h.bool r (W q r - 1) hr2 hrq hw1 hwW with h0 | h1
          · rw [h0]
          · rw [h1]; norm_num
        exact mul_nonneg hBr hlam
      linarith
    have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    have hCpos : (0 : ℤ) < Cval n q lam := by linarith
    have hn1pos : (0 : ℤ) < (n : ℤ) - 1 := by
      have : (2 : ℤ) ≤ n := by exact_mod_cast hn2
      linarith
    have hfirst : (0 : ℤ) < ((n : ℤ) - 1) * Cval n q lam :=
      mul_pos hn1pos hCpos
    have hchoose_nonneg : (0 : ℤ) ≤ (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
      positivity
    have hFneg : Fval n q lam < 0 := by
      unfold Fval
      rw [hα0]
      have hneg : -((n : ℤ) - 1) * Cval n q lam -
          (Nat.choose (n + q - 3) (q - 1) : ℤ) < 0 := by
        nlinarith [hfirst, hchoose_nonneg]
      linarith
    exact le_of_lt hFneg

/-- The truncation defect inequality in the form of the paper:
`q α_q(λ) ≤ (n-1) C(λ) + binom(n+q-3,q-1)`. -/
theorem bool_truncation_defect (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (h : IsBoolTable q lam) :
    (q : ℤ) * alphaQ n q lam ≤
      ((n : ℤ) - 1) * Cval n q lam +
        (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  have hF := Fval_nonpos hq hn h
  unfold Fval at hF
  linarith

end MainBoolean

end BooleanAllQ
