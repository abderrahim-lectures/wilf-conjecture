import NumericalSemigroup.Paper11Restriction
import NumericalSemigroup.Paper7Truncation
import NumericalSemigroup.Paper20Core

/-!
# Paper 20, Section 10: truncation and the `p_q = 1` branch

The three truncation declarations are direct exports of the general, fully
proved Paper 7 API.  The restriction result is the corresponding Paper 11
export.  The only recalled input is `Paper7.RecQ3W0Nonneg`, used to identify a
globally minimal-depth counterexample as having depth at least four.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20PQ1

noncomputable section

/-- Paper 20 `lem:trunc`: the general conductor truncation and its preserved
levels, exactly as already established in `Paper7.lem_truncation`. -/
theorem lem_trunc (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) :=
  Paper7.lem_truncation S hq

/-- Paper 20 `lem:truncinv`: all five printed invariant changes, with the
integer length difference and two equivalent cardinality forms retained. -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.q = S.q - 1 ∧
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - Paper7.H S ∧
    (S.L.card : ℤ) - (T.L.card : ℤ) = (Paper7.H S : ℤ) ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    Paper7.n T = Paper7.n S - S.p (S.q - 1) ∧
    T.Pleft.card = S.Pleft.card - S.p (S.q - 1) :=
  Paper7.lem_truncinv S hq

/-- Paper 20 `lem:truncW`: the exact `W₀` and `W` truncation differences. -/
theorem lem_truncW (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    S.W0 - T.W0 =
      (S.p (S.q - 1) : ℤ) * (S.L.card : ℤ) +
        ((S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) - 1) * (Paper7.H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (S.p (S.q - 1) : ℤ) ∧
    S.W - T.W =
      (S.embeddingDim : ℤ) * (Paper7.H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * (T.L.card : ℤ) :=
  Paper7.lem_truncW S hq

/-- Paper 20 `prop:pq1a`.  A global minimal-depth counterexample with `p_q=1`
has the three displayed identities and the integer-strengthened truncation
inequality.  `h3` is the explicit recalled depth-three input; no other
external statement is assumed. -/
theorem prop_pq1a (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) (hpq : S.p S.q = 1) :
    S.embeddingDim = S.Pleft.card + 1 ∧
    S.mult = Paper7.H S + S.alpha S.q + 1 ∧
    Paper7.H S = S.mult - 1 - S.alpha S.q ∧
    S.Pleft.card * Paper7.H S ≤
      S.alpha S.q * (S.L.card - Paper7.H S + 1) := by
  -- Minimality and the recalled depth-three theorem give `q ≥ 4`.
  have hq : 4 ≤ S.q := Paper7.depth_ge_four_of_W_neg h3 S hmin.1
  let T := GeneralTruncation.truncNS S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  -- The preceding depth cannot itself be a counterexample.
  have hTW : 0 ≤ T.W := by
    by_contra hnot
    have hneg : T.W < 0 := lt_of_not_ge hnot
    have hle := hmin.2 T hneg
    rw [hTq] at hle
    omega
  have hrewrite := Paper7.lem_rewrite S (by omega : 2 ≤ S.q)
  have he : S.embeddingDim = S.Pleft.card + 1 := by
    rw [hpq] at hrewrite
    exact hrewrite.2.2.2
  have hm : S.mult = Paper7.H S + S.alpha S.q + 1 := by
    rw [hpq] at hrewrite
    exact hrewrite.1
  have hH : Paper7.H S = S.mult - 1 - S.alpha S.q := by omega
  refine ⟨he, hm, hH, ?_⟩
  -- The exact truncation formula is strictly negative since `W(S)<0≤W(T)`.
  have hdiff := Paper7.truncNS_W_sub S hq
  have hdiffneg :
      (S.embeddingDim : ℤ) * (Paper7.H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * (T.L.card : ℤ) < 0 := by
    dsimp [T] at hdiff ⊢
    linarith [hmin.1]
  -- Replace `|L(T)|` by `|L(S)|-H` over the integers.
  have hL := Paper7.truncNS_L_card_diff S hq
  have hTell : (T.L.card : ℤ) = (S.L.card : ℤ) - (Paper7.H S : ℤ) := by
    dsimp [T] at hL ⊢
    linarith
  rw [hTell] at hdiffneg
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + 1 := by
    exact_mod_cast he
  have hmZ : (S.mult : ℤ) = (Paper7.H S : ℤ) + (S.alpha S.q : ℤ) + 1 := by
    exact_mod_cast hm
  rw [heZ, hmZ] at hdiffneg
  have hHleZ : (Paper7.H S : ℤ) ≤ (S.L.card : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ (T.L.card : ℤ) := by positivity
    linarith
  have hHle : Paper7.H S ≤ S.L.card := by exact_mod_cast hHleZ
  -- Cast the target natural inequality and use integrality to remove the
  -- strict `-1` margin in the truncation inequality.
  have hgoalZ :
      ((S.Pleft.card * Paper7.H S : ℕ) : ℤ) ≤
        ((S.alpha S.q * (S.L.card - Paper7.H S + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hHle, Nat.cast_one]
    push_cast at hdiffneg ⊢
    nlinarith [hdiffneg]
  exact_mod_cast hgoalZ

/-- Paper 20 `prop:restriction`, exported from its fully proved Paper 11
formulation.  The finite set `positiveDeficitResidues` is exactly the printed
set `{r : d_r > 0}`. -/
theorem prop_restriction (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    (Paper9.positiveDeficitResidues S).card =
        S.mult - 1 - S.p S.q - S.alpha S.q ∧
      Paper7.H S = (Paper9.positiveDeficitResidues S).card + 1 ∧
      (S.embeddingDim < S.q →
        (S.q : ℤ) * (S.alpha S.q : ℤ) >
          (S.embeddingDim : ℤ) * ((S.Pleft.card : ℤ) - 1)) :=
  Paper11.prop_restriction h3 S hmin

/-- The general algebraic part of Paper 20 `rem:pq1formal`: when `p_q=1`,
`e=n+1` and `e(n-1)=n²-1`. -/
theorem rem_pq1formal_identities (S : NS) (hq : 2 ≤ S.q)
    (hpq : S.p S.q = 1) :
    S.embeddingDim = S.Pleft.card + 1 ∧
      (S.embeddingDim : ℤ) * ((S.Pleft.card : ℤ) - 1) =
        (S.Pleft.card : ℤ) ^ 2 - 1 := by
  have he : S.embeddingDim = S.Pleft.card + 1 := by
    have h := (Paper7.lem_rewrite S hq).2.2.2
    rw [hpq] at h
    exact h
  refine ⟨he, ?_⟩
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + 1 := by
    exact_mod_cast he
  rw [heZ]
  ring

/-- The numerical signature in `rem:pq1formal` really satisfies the two
inequalities which are stated not to exclude it. -/
theorem rem_pq1formal_signature_arithmetic :
    2 * (88 - 18 + 1) ≥ 5 * 18 ∧ 26 * 2 > 5 ^ 2 - 1 ∧
      26 * 2 > (5 + 1) * (5 - 1) := by
  norm_num

/-- Zero-deficit decomposable residues map onto exactly `X_q \ P`. -/
lemma image_aperyW_zero_decomposable (S : NS) :
    ((Paper9.decomposableResidues S).filter
      (fun r => Paper9.deficit S r = 0)).image (Paper9.aperyW S) = S.XqMinusP := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hrdec, hd0⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrm, hrD⟩ := Paper9.mem_decomposableResidues.mp hrdec
    apply (Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset).2
    refine ⟨(S.mem_Xlevel).2 ⟨Paper9.aperyW_apery hrm, ?_⟩, hrD⟩
    apply (S.inLevel_q_iff).2
    exact ⟨Paper9.aperyW_ge_conductor_of_deficit_zero hr1 hrm hd0,
      S.apery_lt_conductor_add_mult ((S.mem_apery).1 (Paper9.aperyW_apery hrm))⟩
  · intro hx
    obtain ⟨hxX, hxD⟩ := Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset.mp hx
    have hxX' := (S.mem_Xlevel).1 hxX
    have hxc : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxX'.2).1
    have hrep : Paper9.aperyW S (x % S.mult) = x :=
      Paper9.aperyW_mod_eq_of_mem_apery hxX'.1
    have hrm : x % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
    have hr1 : 1 ≤ x % S.mult := by
      by_contra hnot
      have hr0 : x % S.mult = 0 := by omega
      rw [hr0, Paper9.aperyW_zero] at hrep
      have hcpos := S.conductor_pos
      omega
    have hd0 : Paper9.deficit S (x % S.mult) = 0 := by
      have hnotpos : ¬ 0 < Paper9.deficit S (x % S.mult) := by
        intro hd
        have hlt := (Paper11.deficit_pos_iff_aperyW_lt_conductor hr1 hrm).1 hd
        rw [hrep] at hlt
        omega
      omega
    have hrdec : x % S.mult ∈ Paper9.decomposableResidues S := by
      apply Paper9.mem_decomposableResidues.mpr
      refine ⟨hr1, hrm, ?_⟩
      rwa [hrep]
    exact Finset.mem_image.mpr ⟨x % S.mult,
      Finset.mem_filter.mpr ⟨hrdec, hd0⟩, hrep⟩

/-- The zero-deficit decomposable count is exactly `α_q`. -/
lemma zero_decomposable_card_eq_alpha (S : NS) :
    ((Paper9.decomposableResidues S).filter
      (fun r => Paper9.deficit S r = 0)).card = S.alpha S.q := by
  classical
  rw [Paper7.alpha_q_eq_XqMinusP_card S, ← image_aperyW_zero_decomposable]
  symm
  apply Finset.card_image_of_injOn
  intro r hr t ht heq
  apply Paper9.aperyW_injOn_nonzeroResidues S
  · apply Paper9.mem_nonzeroResidues.mpr
    have hr' := Paper9.mem_decomposableResidues.mp (Finset.mem_filter.mp hr).1
    exact ⟨hr'.1, hr'.2.1⟩
  · apply Paper9.mem_nonzeroResidues.mpr
    have ht' := Paper9.mem_decomposableResidues.mp (Finset.mem_filter.mp ht).1
    exact ⟨ht'.1, ht'.2.1⟩
  · exact heq

/-- Paper 20 `lem:sharper`.  Splitting decomposable residues by whether the
deficit is positive gives `D = D₊ + α_q`.  The positive part injects into the
`P_pos` occurrences, which proves both displayed forms without any external
hypothesis. -/
theorem lem_sharper (S : NS) (hq : 2 ≤ S.q) :
    S.mult - S.embeddingDim ≤
        Paper9.Ppos S.q (Paper9.semigroupDeficitPartition S) + S.alpha S.q ∧
      (Paper9.positiveDeficitResidues S).card + 1 - S.Pleft.card ≤
        Paper9.Ppos S.q (Paper9.semigroupDeficitPartition S) := by
  constructor
  · have h := Paper20.D_le_Ppos_add_alpha_q S hq
    rw [Paper20.D_eq_mult_sub_e S] at h
    simpa [Paper20.D, Paper20.n, Paper20.Ppos, Paper20.lam] using h
  · have h := Paper20.Ppos_ge_h_sub_n_add_one S hq
    simpa [Paper20.h, Paper20.n, Paper20.Ppos, Paper20.lam] using h

end
end Paper20PQ1
end NumericalSemigroup
