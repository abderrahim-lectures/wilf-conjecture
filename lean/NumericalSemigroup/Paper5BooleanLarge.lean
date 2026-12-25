import Mathlib
import NumericalSemigroup.BooleanAllQ
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.Paper5RealBoolean

/-!
# Boolean truncation defect: equality table and large-`n` corollaries

This module formalizes the remaining parts of Paper 5
(`papers/wilf-general-profiles.tex`, v3) that concern:

* the equality-table clause of Proposition `prop:boolallq`: the explicit
  Boolean table `starLam q` (all rows `1...1`, except row `q-1` equal to
  `(0,1)` and row `q` equal to `(0)`) satisfies `F_q(n; starLam q) = 0`
  for every `q >= 4` and `n >= q+1`;
* the paper-named wrapper `prop_boolallq` combining the Boolean defect
  inequality of `BooleanAllQ.Fval_nonpos` with the equality table;
* Corollary `cor:d7large` (conditional on the depth-six bound `thm:depth6`),
  proved via conductor truncation (`GeneralTruncation.lem_gaprec`), the
  depth-seven Boolean defect (`Paper5RealBoolean.lem_d7bool`) and the
  depth-six hypothesis;
* the single truncation/Boolean-defect induction step for Corollary
  `cor:largen`, and the fully assembled conditional statement.  We keep
  the induction hypothesis explicit: the proof of `cor:largen` in the
  paper applies the depth-`q-1` large-`n` bound to the truncation `T`,
  whose last primitive profile entry is `p_{q-2}(T) = p_{q-2}(S)` and is
  therefore not controlled by the hypothesis `p_{q-1}(S) = 0`.  The
  hypothesis `hprev` below is exactly the all-profile large-`n` statement
  at depth `q-1` that the truncation step consumes.

All arithmetic is exact (`ℕ` / `ℤ`), with no `native_decide`, no `sorry`,
no `admit`, and no new axioms.
-/

open scoped BigOperators
open Finset

namespace Paper5BooleanLarge

open NumericalSemigroup
open BooleanAllQ

/-! ## The equality table of `prop:boolallq` -/

/-- The cutoff sequence of the equality table:
* rows `r <= q-2` have cutoff `0` (all entries are `1`);
* row `r = q-1` has cutoff `1`, i.e. the row `(0,1)` of width `2`;
* row `r = q` has cutoff `W q q = 1`, i.e. the row `(0)` of width `1`.
For rows outside `2 <= r <= q` the formula is immaterial. -/
def starCut (q r : ℕ) : ℕ :=
  if r ≤ q - 2 then 0 else if r = q - 1 then 1 else W q r

/-- The equality table `λ^{⋆}` in cutoff form:
`starLam q r w = 1` iff `starCut q r < w`, with `λ_{r,0} = 0` automatic. -/
def starLam (q : ℕ) (r w : ℕ) : ℤ :=
  if starCut q r < w then 1 else 0

/-- The cutoff of the equality table never exceeds the row width `W q r`. -/
lemma starCut_le_W {q r : ℕ} (_hr2 : 2 ≤ r) (hrq : r ≤ q) :
    starCut q r ≤ W q r := by
  unfold starCut W
  split_ifs <;> omega

/-- The dummy entry `λ_{r,0}` of the equality table is zero. -/
lemma starLam_zero (q r : ℕ) : starLam q r 0 = 0 := by
  -- `starCut q r < 0` is impossible in `ℕ`.
  simp [starLam]

/-- Every entry of the equality table is `0` or `1`. -/
lemma starLam_bool (q r w : ℕ) : starLam q r w = 0 ∨ starLam q r w = 1 := by
  unfold starLam
  split_ifs <;> simp

/-- Rows of the equality table are monotone in the width variable `w`. -/
lemma starLam_wmono (q r w : ℕ) : starLam q r w ≤ starLam q r (w + 1) := by
  unfold starLam
  -- All four cases of the two `if`s are numeric inequalities.
  split_ifs <;> omega

/-- Consecutive cutoffs of the equality table are nondecreasing:
`starCut q (r-1) <= starCut q r` for `3 <= r <= q`. -/
lemma starCut_rmono {q r : ℕ} (hr3 : 3 ≤ r) (hrq : r ≤ q) :
    starCut q (r - 1) ≤ starCut q r := by
  -- Expanding `starCut` and `W` leaves a finite case split closed by `omega`.
  unfold starCut W
  split_ifs <;> omega

/-- Inter-row monotonicity `λ_{r,w} <= λ_{r-1,w}` of the equality table. -/
lemma starLam_rmono (q r w : ℕ) (hr3 : 3 ≤ r) (hrq : r ≤ q) :
    starLam q r w ≤ starLam q (r - 1) w := by
  have hcut := starCut_rmono (q := q) hr3 hrq
  unfold starLam
  -- Both sides are `0/1`; the only nontrivial case is `1 <= ...`.
  by_cases hw : starCut q r < w
  · have hw' : starCut q (r - 1) < w := lt_of_le_of_lt hcut hw
    simp [hw, hw']
  · split_ifs <;> omega

/-- The equality table is a valid Boolean table in the sense of
`BooleanAllQ.IsBoolTable`. -/
theorem starLam_isBoolTable (q : ℕ) : IsBoolTable q (starLam q) := by
  refine ⟨starLam_zero q, ?_, ?_, ?_⟩
  · -- Boolean entries on the staircase.
    intro r w _ _ _ _
    exact starLam_bool q r w
  · -- Monotonicity in `w`.
    intro r w _ _ _ _
    exact starLam_wmono q r w
  · -- Inter-row monotonicity.
    intro r w hr3 hrq _ _
    exact starLam_rmono q r w hr3 hrq

/-- On the staircase, rows `2 <= r <= q-2` of `starLam` are all `1`. -/
lemma starLam_row_early {q r w : ℕ} (hr2 : 2 ≤ r) (hrle : r ≤ q - 2)
    (hw : 1 ≤ w) : starLam q r w = 1 := by
  unfold starLam starCut
  have h : r ≤ q - 2 := hrle
  simp [h]
  omega

/-- Row `q-1` of `starLam` starts with `0` at `w = 1` (the row `(0,1)`). -/
lemma starLam_row_qminus1_one {q : ℕ} (hq : 4 ≤ q) :
    starLam q (q - 1) 1 = 0 := by
  unfold starLam starCut W
  have h1 : ¬ (q - 1 ≤ q - 2) := by omega
  simp [h1]

/-- Row `q-1` of `starLam` ends with `1` at `w = 2` (the row `(0,1)`). -/
lemma starLam_row_qminus1_two {q : ℕ} (hq : 4 ≤ q) :
    starLam q (q - 1) 2 = 1 := by
  unfold starLam starCut W
  have h1 : ¬ (q - 1 ≤ q - 2) := by omega
  simp [h1]

/-- Row `q` of `starLam` has width `1` and value `0` (the row `(0)`). -/
lemma starLam_row_q_one {q : ℕ} (hq : 4 ≤ q) :
    starLam q q 1 = 0 := by
  unfold starLam starCut W
  have h1 : ¬ (q ≤ q - 2) := by omega
  have h2 : ¬ (q = q - 1) := by omega
  simp [h1, h2]

/-- The cutoff property for `starLam`: on the staircase,
`starLam q r w = 1` iff `starCut q r < w`. -/
lemma starCut_spec (q r : ℕ) (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    starCut q r ≤ W q r ∧
      ∀ w, 1 ≤ w → w ≤ W q r → (starLam q r w = 1 ↔ starCut q r < w) := by
  refine ⟨starCut_le_W hr2 hrq, ?_⟩
  intro w _ _
  unfold starLam
  by_cases h : starCut q r < w <;> simp [h]

/-- Function form of the cutoff property, matching `BooleanAllQ.top_diff_eq`. -/
lemma starCut_spec_all (q : ℕ) :
    ∀ r, 2 ≤ r → r ≤ q →
      starCut q r ≤ W q r ∧
        ∀ w, 1 ≤ w → w ≤ W q r → (starLam q r w = 1 ↔ starCut q r < w) :=
  fun r hr2 hrq => starCut_spec q r hr2 hrq

/-- `alphaQ` of the equality table is the single binomial term `B n (q-1)`. -/
lemma starLam_alphaQ (n q : ℕ) (hq : 4 ≤ q) :
    alphaQ n q (starLam q) = B n (q - 1) := by
  unfold alphaQ
  -- Only the row `r = q-1` has a nonzero top difference.
  have hterm : ∀ r ∈ Finset.Icc 2 q,
      B n r * (starLam q r (W q r) - starLam q r (W q r - 1)) =
        if r = q - 1 then B n r else 0 := by
    intro r hr
    obtain ⟨hr2, hrq⟩ := Finset.mem_Icc.mp hr
    by_cases hrk : r = q - 1
    · -- Row `q-1` has top difference `1 - 0 = 1`.
      subst r
      have hW : W q (q - 1) = 2 := by unfold W; omega
      have hcut : starCut q (q - 1) = 1 := by
        unfold starCut
        have h1 : ¬ (q - 1 ≤ q - 2) := by omega
        simp [h1]
      have htop : starLam q (q - 1) (W q (q - 1)) = 1 := by
        rw [hW]; unfold starLam; rw [hcut]; simp
      have hpred : starLam q (q - 1) (W q (q - 1) - 1) = 0 := by
        rw [hW]; unfold starLam; rw [hcut]; simp
      rw [if_pos (rfl : q - 1 = q - 1), htop, hpred]
      ring
    · -- Every other row has zero top difference.
      rw [if_neg hrk]
      -- Apply the general cutoff characterization of top differences.
      have hdiff := top_diff_eq (starLam_isBoolTable q) (starCut_spec_all q) hr2 hrq
      -- Show `starCut q r + 1 != W q r`.
      have hnot : starCut q r + 1 ≠ W q r := by
        by_cases hle : r ≤ q - 2
        · have hcut : starCut q r = 0 := by unfold starCut; simp [hle]
          have hW : 3 ≤ W q r := by unfold W; omega
          omega
        · have hrq' : r = q := by omega
          subst r
          have hcut : starCut q q = W q q := by
            unfold starCut
            have h1 : ¬ (q ≤ q - 2) := by omega
            have h2 : ¬ (q = q - 1) := by omega
            simp [h1, h2]
          omega
      rw [hdiff, if_neg hnot]
      ring
  rw [Finset.sum_congr rfl hterm]
  -- Extract the singleton term at `q - 1`.
  rw [Finset.sum_ite_eq' (Finset.Icc 2 q) (q - 1) (fun r => B n r)]
  have hmem : q - 1 ∈ Finset.Icc 2 q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp [hmem]

/-- `Cval` of the equality table is `n + sum_{r=2}^{q-2} B n r`:
rows `2,...,q-2` contribute `B n r`, while row `q-1` contributes `0`. -/
lemma starLam_Cval (n q : ℕ) (hq : 4 ≤ q) :
    Cval n q (starLam q) = (n : ℤ) + ∑ r ∈ Finset.Icc 2 (q - 2), B n r := by
  unfold Cval
  congr 1
  -- On `2 <= r <= q-1`, `starLam q r (W q r - 1)` is `1` for `r <= q-2`
  -- and `0` for `r = q-1`.
  have hrow : ∀ r ∈ Finset.Icc 2 (q - 1),
      starLam q r (W q r - 1) = if r ≤ q - 2 then 1 else 0 := by
    intro r hr
    obtain ⟨hr2, hrq1⟩ := Finset.mem_Icc.mp hr
    by_cases hle : r ≤ q - 2
    · -- `W q r - 1 >= 2` and the cutoff is `0`.
      rw [if_pos hle]
      have hcut : starCut q r = 0 := by unfold starCut; simp [hle]
      have hW : 2 ≤ W q r - 1 := by unfold W; omega
      unfold starLam
      rw [hcut]
      have hlt : 0 < W q r - 1 := by omega
      simp [hlt]
    · -- Then `r = q-1`; the entry at `W-1 = 1` equals the cutoff `1`, so `0`.
      rw [if_neg hle]
      have hrq : r = q - 1 := by omega
      subst r
      have hW : W q (q - 1) = 2 := by unfold W; omega
      have hcut : starCut q (q - 1) = 1 := by
        unfold starCut
        have h1 : ¬ (q - 1 ≤ q - 2) := by omega
        simp [h1]
      unfold starLam
      rw [hW, hcut]
      norm_num
  have hsum1 : (∑ r ∈ Finset.Icc 2 (q - 1),
        B n r * starLam q r (W q r - 1)) =
      ∑ r ∈ Finset.Icc 2 (q - 1), B n r * (if r ≤ q - 2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [hrow r hr]
  rw [hsum1]
  have hsum2 : (∑ r ∈ Finset.Icc 2 (q - 1),
        B n r * (if r ≤ q - 2 then (1 : ℤ) else 0)) =
      ∑ r ∈ Finset.Icc 2 (q - 1), (if r ≤ q - 2 then B n r else 0) := by
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [hsum2]
  -- Replace the filtered sum by the interval `Icc 2 (q-2)`.
  have hfilter : (Finset.Icc 2 (q - 1)).filter (fun r => r ≤ q - 2) =
      Finset.Icc 2 (q - 2) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilter]

/-- The equality table attains the maximum `0` of `F_q(n; λ)`:
`Fval n q (starLam q) = 0` for every `q >= 4` and `n >= q+1`. -/
theorem starLam_Fval_eq_zero {q n : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n) :
    Fval n q (starLam q) = 0 := by
  unfold Fval
  rw [starLam_alphaQ n q hq, starLam_Cval n q hq]
  -- Rewrite `B n (q-1)` as `C(n+q-3, q-1)`.
  have hB : B n (q - 1) = (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
    unfold B
    congr 2 <;> omega
  rw [hB]
  -- Hockey-stick identity for the `C` value.
  have hh := hockey n (by omega : 2 ≤ n) (q - 1) (by omega : 2 ≤ q - 1)
  have hsum : (n : ℤ) + ∑ r ∈ Finset.Icc 2 (q - 2), B n r =
      (Nat.choose (n + q - 3) (q - 2) : ℤ) := by
    have hsub1 : (q - 1) - 1 = q - 2 := by omega
    have harg : n + (q - 1) - 2 = n + q - 3 := by omega
    simpa [hsub1, harg] using hh
  rw [hsum]
  -- Binomial identity `(q-1) C(n+q-3,q-1) = (n-1) C(n+q-3,q-2)`.
  have hm := choose_mul_eq (n := n) (k := q - 1) (by omega : 1 ≤ n) (by omega : 1 ≤ q - 1)
  have harg : n + (q - 1) - 2 = n + q - 3 := by omega
  have hk : (q - 1) - 1 = q - 2 := by omega
  rw [harg, hk] at hm
  have hqcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [hqcast] at hm
  -- Now the expression is `q Ctop - ((n-1) C) - Ctop = (q-1) Ctop - (n-1) C = 0`.
  linarith

/-- The equality-table clause of `prop:boolallq`: the explicit table
`starLam q` is a Boolean table and attains `Fval n q = 0`. -/
theorem boolallq_equality_table {q n : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n) :
    IsBoolTable q (starLam q) ∧ Fval n q (starLam q) = 0 :=
  ⟨starLam_isBoolTable q, starLam_Fval_eq_zero hq hn⟩

/-- **Proposition `prop:boolallq`** (Boolean truncation defect, with the
equality table).  For `q >= 4` and `n >= q+1`, every Boolean staircase
table satisfies `F_q(n; λ) <= 0`, and equality holds at `starLam q`. -/
theorem prop_boolallq {q n : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n) :
    (∀ lam : ℕ → ℕ → ℤ, IsBoolTable q lam → Fval n q lam ≤ 0) ∧
      IsBoolTable q (starLam q) ∧ Fval n q (starLam q) = 0 := by
  refine ⟨?_, boolallq_equality_table hq hn⟩
  intro lam hlam
  exact BooleanAllQ.Fval_nonpos hq hn hlam

/-- Paper-named inequality wrapper for `prop:boolallq` (single Boolean
table form). -/
theorem prop_boolallq_defect {q n : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    (lam : ℕ → ℕ → ℤ) (hlam : IsBoolTable q lam) :
    Fval n q lam ≤ 0 :=
  BooleanAllQ.Fval_nonpos hq hn hlam

/-! ## Conditional depth-six base and the all-profile large-`n` predicate -/

/-- The depth-six all-profile bound `thm:depth6` as an explicit hypothesis:
`Φ_6(n) <= W_0(S)` for every numerical semigroup `S` of depth `6`. -/
def Depth6Bound : Prop :=
  ∀ S : NS, S.q = 6 → FinalConditional.Phi 6 S.Pleft.card ≤ S.W0

/-- The all-profile large-`n` bound at a fixed depth `q` (without a
`p_{q-1}=0` hypothesis).  This is the statement consumed as the induction
hypothesis at depth `q` by conductor truncation. -/
def LargeNAt (q : ℕ) : Prop :=
  ∀ S : NS, S.q = q → q + 1 ≤ S.Pleft.card →
    FinalConditional.Phi q S.Pleft.card ≤ S.W0

/-! ## Corollary `cor:d7large` conditional on `thm:depth6` -/

/-- **Corollary `cor:d7large`** (depth-seven large-`n` bound, conditional on
`thm:depth6`).  Let `S` have depth `7`, `p_6 = 0` and `n = |P ∩ L| >= 8`.
Then `W_0(S) >= Φ_7(n)`.

The proof truncates `S` to a depth-six semigroup `T` with the same `n`
(`GeneralTruncation.lem_truncate`), uses the exact gap recurrence
`G_7(S) = G_6(T) + R_7` (`GeneralTruncation.lem_gaprec`), shows
`R_7 >= 0` from the Boolean defect `lem:d7bool`
(`Paper5RealBoolean.lem_d7bool`), and applies `thm:depth6` to `T`. -/
theorem cor_d7large (h6 : Depth6Bound) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 := by
  classical
  intro S hq hp6 hn8
  -- `S` has depth at least 4, so conductor truncation is available.
  have hq4 : 4 ≤ S.q := by omega
  let T := GeneralTruncation.truncNS S hq4
  -- Translate `p_6 = 0` to the truncation hypothesis `p_{q-1} = 0`.
  have hp : S.p (S.q - 1) = 0 := by rw [hq]; exact hp6
  -- Exact gap recurrence `G_7(S) = G_6(T) + R_7`.
  have hrec := GeneralTruncation.lem_gaprec S (by omega : 5 ≤ S.q) hp
  have hgap : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := hrec.2.1
  -- `T` has depth 6 and the same `n`.
  have hTq : T.q = 6 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hq]
  have hTcard : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hp]
  -- Apply `thm:depth6` to `T`.
  have hTbound : FinalConditional.Phi 6 T.Pleft.card ≤ T.W0 := h6 T hTq
  have hTgap : 0 ≤ GeneralTruncation.gapG T := by
    unfold GeneralTruncation.gapG
    rw [hTq, Paper5RealBoolean.GeneralTruncation_Phi_eq 6 T.Pleft.card]
    have h := hTbound
    rw [hTcard] at h
    linarith
  -- The truncation defect `R_7` is nonnegative by `lem:d7bool`.
  have hdef : 0 ≤ GeneralTruncation.truncDefect S := by
    unfold GeneralTruncation.truncDefect
    rw [hq]
    have hchoose : (S.Pleft.card + 7 - 3).choose (7 - 1) =
        (S.Pleft.card + 4).choose 6 := rfl
    rw [hchoose]
    have hbool := Paper5RealBoolean.lem_d7bool S hq hn8
    push_cast
    linarith
  -- Combine the two nonnegative summands in the gap recurrence.
  have hSgap : 0 ≤ GeneralTruncation.gapG S := by
    rw [hgap]
    linarith
  unfold GeneralTruncation.gapG at hSgap
  rw [hq, Paper5RealBoolean.GeneralTruncation_Phi_eq 7 S.Pleft.card] at hSgap
  linarith

/-! ## The `cor:largen` truncation step and conditional assembly -/

/-- Single induction step for `cor:largen`: if all semigroups of depth
`q-1` satisfy the all-profile large-`n` bound at the **same** `n >= q+1`,
then every depth-`q` semigroup with `p_{q-1}=0` and `n >= q+1` satisfies
`W_0(S) >= Φ_q(n)`.

This is the argument used in the paper proof of `cor:largen`.  Note that
conductor truncation `T` has `T.p (q-2) = S.p (q-2)`, so the hypothesis
`p_{q-1}(S) = 0` alone does not give `p_{q-2}(T) = 0`; hence the induction
hypothesis must be the all-profile (no `p` restriction) large-`n` statement
at depth `q-1`, which is what `hprev` below records. -/
theorem cor_largen_step (q : ℕ) (hq : 7 ≤ q)
    (hprev : ∀ T : NS, T.q = q - 1 → q + 1 ≤ T.Pleft.card →
      FinalConditional.Phi (q - 1) T.Pleft.card ≤ T.W0) :
    ∀ S : NS, S.q = q → S.p (q - 1) = 0 → q + 1 ≤ S.Pleft.card →
      FinalConditional.Phi q S.Pleft.card ≤ S.W0 := by
  classical
  intro S hSq hp hn
  have hq4 : 4 ≤ S.q := by omega
  let T := GeneralTruncation.truncNS S hq4
  have hplast : S.p (S.q - 1) = 0 := by rw [hSq]; exact hp
  -- Exact gap recurrence at depth `q`.
  have hrec := GeneralTruncation.lem_gaprec S (by omega : 5 ≤ S.q) hplast
  have hgap : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := hrec.2.1
  have hTq : T.q = q - 1 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hSq]
  have hTcard : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hplast]
  -- Apply the depth-`q-1` hypothesis to the truncation `T`.
  have hTbound : FinalConditional.Phi (q - 1) T.Pleft.card ≤ T.W0 :=
    hprev T hTq (by omega)
  have hTgap : 0 ≤ GeneralTruncation.gapG T := by
    unfold GeneralTruncation.gapG
    rw [hTq, Paper5RealBoolean.GeneralTruncation_Phi_eq (q - 1) T.Pleft.card]
    have h := hTbound
    rw [hTcard] at h
    linarith
  -- The truncation defect is nonnegative by the Boolean defect inequality.
  have hdef : 0 ≤ GeneralTruncation.truncDefect S := by
    unfold GeneralTruncation.truncDefect
    rw [hSq]
    have hnq : S.q + 1 ≤ S.Pleft.card := by omega
    have hbool := Paper5RealBoolean.semigroup_defect_int S hq4 hnq
    rw [hSq] at hbool
    linarith
  have hSgap : 0 ≤ GeneralTruncation.gapG S := by
    rw [hgap]
    linarith
  unfold GeneralTruncation.gapG at hSgap
  rw [hSq, Paper5RealBoolean.GeneralTruncation_Phi_eq q S.Pleft.card] at hSgap
  linarith

/-- **Corollary `cor:largen`** (conditional form).  Assume the depth-six
bound `thm:depth6` and, for every smaller depth `q' < q` with `q' >= 6`,
the all-profile large-`n` bound at depth `q'`.  Then every numerical
semigroup `S` of depth `q`, with `p_{q-1}=0` and `n >= q+1`, satisfies
`W_0(S) >= Φ_q(n)`.

For `q = 6` this is `thm:depth6` directly; for `q = 7` the only required
hypothesis is `thm:depth6` (giving `cor:d7large`); for larger `q` the
truncation step consumes the all-profile bound at depth `q-1`. -/
theorem cor_largen (h6 : Depth6Bound)
    (q : ℕ) (hq : 6 ≤ q)
    (hprev : ∀ q', 6 ≤ q' → q' < q →
      ∀ T : NS, T.q = q' → q' + 1 ≤ T.Pleft.card →
        FinalConditional.Phi q' T.Pleft.card ≤ T.W0)
    (S : NS) (hSq : S.q = q) (hp : S.p (q - 1) = 0)
    (hn : q + 1 ≤ S.Pleft.card) :
    FinalConditional.Phi q S.Pleft.card ≤ S.W0 := by
  by_cases hq6 : q = 6
  · -- Base depth `q = 6`: directly `thm:depth6` (which has no `n` bound).
    have hSq6 : S.q = 6 := by rw [hSq, hq6]
    rw [hq6]
    exact h6 S hSq6
  · -- Higher depth: apply the truncation step with the `(q-1)` hypothesis.
    have hq7 : 7 ≤ q := by omega
    refine cor_largen_step q hq7 ?_ S hSq hp hn
    intro T hTq hcard
    -- Convert `(q-1)+1 <= n` to `q+1 <= n`?  Actually `hcard : q+1 <= n`
    -- from `cor_largen_step`; the hypothesis at `q-1` reads `(q-1)+1 <= n`.
    have hcard' : (q - 1) + 1 ≤ T.Pleft.card := by omega
    exact hprev (q - 1) (by omega) (by omega) T hTq hcard'

/-- Specialization of `cor:largen` to depth `6`, using only `thm:depth6`.
Since `thm:depth6` is the all-profile bound, the `p_5=0` and `n>=7`
hypotheses of `cor:largen` are not needed here. -/
theorem cor_largen_at_six (h6 : Depth6Bound) :
    ∀ S : NS, S.q = 6 → S.p 5 = 0 → 7 ≤ S.Pleft.card →
      FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 := by
  intro S hSq _hp _hn
  exact h6 S hSq

/-- Specialization of `cor:largen` to depth `7`, using only `thm:depth6`.
This is exactly `cor:d7large`. -/
theorem cor_largen_at_seven (h6 : Depth6Bound) :
    ∀ S : NS, S.q = 7 → S.p 6 = 0 → 8 ≤ S.Pleft.card →
      FinalConditional.Phi 7 S.Pleft.card ≤ S.W0 :=
  cor_d7large h6

/-- Conditional form of `cor:largen` where the hypotheses below depth `7`
are supplied by `thm:depth6` (`q' = 6`) and the user only supplies the
all-profile large-`n` bounds for `7 <= q' < q`. -/
theorem cor_largen_of_depth6_and_prev (h6 : Depth6Bound)
    (q : ℕ) (hq : 7 ≤ q)
    (hprev : ∀ q', 7 ≤ q' → q' < q →
      ∀ T : NS, T.q = q' → q' + 1 ≤ T.Pleft.card →
        FinalConditional.Phi q' T.Pleft.card ≤ T.W0)
    (S : NS) (hSq : S.q = q) (hp : S.p (q - 1) = 0)
    (hn : q + 1 ≤ S.Pleft.card) :
    FinalConditional.Phi q S.Pleft.card ≤ S.W0 := by
  refine cor_largen h6 q (by omega) ?_ S hSq hp hn
  intro q' hq'6 hlt T hTq hcard
  by_cases hq'7 : q' = 6
  · -- Depth `6` is exactly `thm:depth6`; the `n` threshold is irrelevant.
    have hTq6 : T.q = 6 := by rw [hTq, hq'7]
    have h := h6 T hTq6
    rwa [hq'7]
  · exact hprev q' (by omega) hlt T hTq hcard

#print axioms Paper5BooleanLarge.starLam_row_early
#print axioms Paper5BooleanLarge.starLam_row_qminus1_one
#print axioms Paper5BooleanLarge.starLam_row_qminus1_two
#print axioms Paper5BooleanLarge.starLam_row_q_one
#print axioms Paper5BooleanLarge.starLam_Fval_eq_zero
#print axioms Paper5BooleanLarge.boolallq_equality_table
#print axioms Paper5BooleanLarge.prop_boolallq
#print axioms Paper5BooleanLarge.cor_d7large
#print axioms Paper5BooleanLarge.cor_largen_step
#print axioms Paper5BooleanLarge.cor_largen
#print axioms Paper5BooleanLarge.cor_largen_of_depth6_and_prev
#print axioms Paper5BooleanLarge.cor_largen_at_six
#print axioms Paper5BooleanLarge.cor_largen_at_seven

end Paper5BooleanLarge
