import NumericalSemigroup.Paper10Core
import NumericalSemigroup.Paper8Band
import NumericalSemigroup.Paper8Equality
import NumericalSemigroup.Paper8Sharp
import NumericalSemigroup.Paper9Deficit
import NumericalSemigroup.Paper9SparseBridge
import NumericalSemigroup.Paper9LevelPair2

/-!
# Paper 11: recalled results and shared profile-band notation

This candidate packages the 29 recalled labels of
`papers/wilf-strict-band-sparse.tex`. External theorems remain explicit
`Prop` inputs. The top-layer deletion and transfer results are direct
consequences of `TopLayerGeneral`; no Paper-12 statement is assumed.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper11

open GeneralProfileBands
open Paper6Corrected

noncomputable section

/-! ## Shared definitions from Section 3 -/

/-- The row width `W_r = q + 1 - r`, reused from Paper 6. -/
abbrev rowW (q r : ℕ) : ℕ := Paper6Corrected.rowW q r

/-- The summand `B_q^(k)(n)`, reused from Paper 6. -/
abbrev bTerm (q n k : ℕ) : ℤ := Paper6Corrected.bTerm q n k

/-- The integer minimum `B_q(n)`, reused from Paper 6. -/
noncomputable abbrev Bq (q n : ℕ) : ℤ := Paper6Corrected.Bq q n

/-- The profile prefix `P_w = ∑_{j≤min(w,q-1)} p_j`. -/
def P_w (S : NS) (w : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j

/-- The Macaulay ratio `η_{r,w} = C(P_w+r-2,r) / C(n+r-2,r)`. -/
def eta (S : NS) (r w : ℕ) : ℚ :=
  (Nat.choose (P_w S w + r - 2) r : ℚ) /
    (Nat.choose (S.Pleft.card + r - 2) r : ℚ)

/-- The degree-one band is the profile prefix minus one. -/
lemma P_w_eq_gBand_one_add_one (S : NS) (hq : 2 ≤ S.q) {w : ℕ} (hw : 1 ≤ w) :
    P_w S w = GeneralProfileBands.gBand S w 1 + 1 := by
  have hmin : 1 ≤ min w (S.q - 1) := by omega
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 (min w (S.q - 1)) := by
    simp only [Finset.mem_Icc]
    omega
  have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
  have hP : 1 ≤ P_w S w := by
    have hle : S.p 1 ≤ P_w S w := by
      unfold P_w
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (S.p j)) hmem
    omega
  unfold P_w at hP ⊢
  rw [min_comm] at hP ⊢
  rw [GeneralProfileBands.gBand_one_eq S hq hw]
  omega

/-- The least width at which `η_{r,w}` reaches `θ`, with the paper's
sentinel `q+2-r` when no such width exists. -/
noncomputable def thresholdWidth (S : NS) (r : ℕ) (θ : ℚ) : ℕ :=
  if h : ∃ w : ℕ, w ∈ Finset.Icc 1 (rowW S.q r) ∧ θ ≤ eta S r w then
    Nat.find h
  else
    S.q + 2 - r

/-- When the threshold set is nonempty, `thresholdWidth` is an admissible
width reaching `θ`. -/
lemma thresholdWidth_spec (S : NS) (r : ℕ) (θ : ℚ)
    (h : ∃ w : ℕ, w ∈ Finset.Icc 1 (rowW S.q r) ∧ θ ≤ eta S r w) :
    thresholdWidth S r θ ∈ Finset.Icc 1 (rowW S.q r) ∧
      θ ≤ eta S r (thresholdWidth S r θ) := by
  rw [thresholdWidth, dif_pos h]
  exact Nat.find_spec h

/-- The sentinel value when no row width reaches `θ`. -/
lemma thresholdWidth_eq_default (S : NS) (r : ℕ) (θ : ℚ)
    (h : ¬ ∃ w : ℕ, w ∈ Finset.Icc 1 (rowW S.q r) ∧ θ ≤ eta S r w) :
    thresholdWidth S r θ = S.q + 2 - r := by
  rw [thresholdWidth, dif_neg h]

/-- Every admissible width is above the least threshold width. -/
lemma thresholdWidth_le (S : NS) (r : ℕ) (θ : ℚ)
    (h : ∃ w : ℕ, w ∈ Finset.Icc 1 (rowW S.q r) ∧ θ ≤ eta S r w)
    {w : ℕ} (hw : w ∈ Finset.Icc 1 (rowW S.q r) ∧ θ ≤ eta S r w) :
    thresholdWidth S r θ ≤ w := by
  rw [thresholdWidth, dif_pos h]
  exact Nat.find_le hw

/-- The threshold cap `cap_r(θ) = q+2-r-w_r(θ)`. -/
noncomputable def cap (S : NS) (r : ℕ) (θ : ℚ) : ℕ :=
  S.q + 2 - r - thresholdWidth S r θ

/-- Feasibility of a row count `k` at threshold `θ`. -/
def KpFeasible (S : NS) (θ : ℚ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ r : ℕ, 2 ≤ r → r ≤ k → k - r + 1 ≤ cap S r θ

/-- The largest feasible row count, represented by `Nat.findGreatest`;
its value is zero only outside the paper's nonempty range `q ≥ 1`. -/
noncomputable def Kp (S : NS) (θ : ℚ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => KpFeasible S θ k) S.q

/-- The minimum band summand over the feasible initial segment. -/
noncomputable def thresholdMin (S : NS) (θ : ℚ) : ℤ :=
  if h : 1 ≤ Kp S θ then
    (Finset.Icc 1 (Kp S θ)).inf'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun k => bTerm S.q S.Pleft.card k)
  else
    0

/-! ## Recalled results from the main text -/

/-- Recalled `prop:45`: the two Apéry-count identities and `α₀ = 1`. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 :=
  Paper10.prop_45 S hq

/-- Recalled `prop:22`: `W = W₀ + p_q(|L|-q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper10.prop_22 S

/-- Recalled `thm:eliahou`, conditional on the explicit external predicate. -/
theorem thm_eliahou (hE : Paper31.RecEliahou) (S : NS)
    (he : 3 * S.embeddingDim ≥ S.mult) : 0 ≤ S.W :=
  hE S he

/-- Recalled `prop:depth3`: `W₀ ≥ 0` at depth at most three. -/
theorem prop_depth3 (h3 : Paper7.RecQ3W0Nonneg) (S : NS) (hq : S.q ≤ 3) :
    0 ≤ S.W0 := by
  by_cases hq2 : S.q ≤ 2
  · have hqpos := S.q_pos
    by_cases hq1 : S.q = 1
    · rw [BoundedWilf.W0_eq_zero_q1 (S := S) hq1]
    · have hq2' : S.q = 2 := by omega
      exact (by positivity : (0 : ℤ) ≤ (S.rho : ℤ)).trans
        (BoundedWilf.W0_ge_rho_q2 (S := S) hq2')
  · have hq3 : S.q = 3 := by omega
    exact h3 S hq3

/-- Recalled `lem:expansion`: both forms of the profile expansion. -/
theorem lem_expansion (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ))) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) +
        ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) *
          (GeneralProfileBands.Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Jtotal S : ℤ) :=
  Paper9.lem_expansion S hq

/-- Recalled `lem:bandmac`: the condensed Macaulay band inequalities. -/
theorem lem_bandmac (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 1 ≤ S.Pleft.card - 1 ∧
    (∀ r : ℕ, 2 ≤ r →
      r * GeneralProfileBands.gBand S w r ≤
        (GeneralProfileBands.gBand S w 1 + r - 1) *
          GeneralProfileBands.gBand S w (r - 1)) :=
  Paper8.lem_bandmac S hq w hw

/-- Recalled `lem:lambda`: normalized-band inequalities and mass identities. -/
theorem lem_lambda (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      0 ≤ GeneralProfileBands.gLam S r w ∧
        GeneralProfileBands.gLam S r w ≤ 1) ∧
    (∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gLam S r w ≤ GeneralProfileBands.gLam S r (w + 1)) ∧
    (∀ r w : ℕ, 3 ≤ r → r ≤ S.q →
      GeneralProfileBands.gLam S r w ≤ GeneralProfileBands.gLam S (r - 1) w) ∧
    (∀ r : ℕ, GeneralProfileBands.gLam S r 0 = 0) ∧
    (S.alpha S.q : ℚ) =
      ∑ r ∈ Finset.Icc 2 S.q,
        (GeneralProfileBands.gB S.Pleft.card r : ℚ) *
          (GeneralProfileBands.gLam S r (S.q + 1 - r) -
            GeneralProfileBands.gLam S r (S.q - r)) ∧
    ((∑ i ∈ Finset.range S.q, S.alpha i : ℕ) : ℚ) =
      (S.Pleft.card : ℚ) +
        ∑ r ∈ Finset.Icc 2 (S.q - 1),
          (GeneralProfileBands.gB S.Pleft.card r : ℚ) *
            GeneralProfileBands.gLam S r (S.q - r) :=
  Paper8.lem_lambda S hq hn

/-- Recalled `lem:bandexp`: the expansion in band numbers. -/
theorem lem_bandexp (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (Lp S : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℤ) * (gT S r : ℤ) +
            (S.Pleft.card : ℤ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) :=
  Paper8.lem_bandexp S hq

/-- The strict `(q-2)`-summand clause of recalled `lem:criterion`. -/
theorem bTerm_q_sub_two_lt_Phi (q n : ℕ) (hq : 7 ≤ q)
    (hn2 : 2 ≤ n) (hnq : n ≤ q - 1) :
    bTerm q n (q - 2) < FinalConditional.Phi q n := by
  have hlast : Paper6Corrected.bTerm q n (q - 1) = FinalConditional.Phi q n :=
    (Paper8.bTerm_last_eq_Phi_le_zero q n (by omega) hn2).1
  have hdiff := Paper8.bTerm_sub_succ_mul q n (q - 2) (by omega) (by omega)
  have hidx1 : q - (q - 2) - 1 = 1 := by omega
  rw [hidx1] at hdiff
  have hq1 : q - 2 + 1 = q - 1 := by omega
  rw [hq1] at hdiff
  have hineq := Paper8.choose_ineq_q_ge_7 q n hq hn2 hnq
  have hdiff' : ((q - 1 : ℕ) : ℤ) *
        (Paper6Corrected.bTerm q n (q - 2) - Paper6Corrected.bTerm q n (q - 1)) =
      ((q - 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 -
        (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((q - n : ℕ) : ℤ) := by
    rw [hdiff]
    have hchoose_idx : n + (q - 2) - 1 = n + q - 3 := by omega
    rw [hchoose_idx]
    norm_num only [Nat.cast_one]
    have hsub : (q : ℤ) - (n : ℤ) = ((q - n : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : n ≤ q)]
    have hterm : (1 : ℤ) * (n : ℤ) - (q : ℤ) = -((q - n : ℕ) : ℤ) := by
      rw [← hsub]
      ring
    rw [hterm]
    ring
  have hneg : ((q - 1 : ℕ) : ℤ) *
      (Paper6Corrected.bTerm q n (q - 2) - Paper6Corrected.bTerm q n (q - 1)) < 0 := by
    rw [hdiff']
    nlinarith
  have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 0 < q - 1)
  have hlt : Paper6Corrected.bTerm q n (q - 2) <
      Paper6Corrected.bTerm q n (q - 1) := by
    by_contra hge
    push_neg at hge
    have hnonneg := mul_nonneg (le_of_lt hqpos) (sub_nonneg.mpr hge)
    linarith
  rwa [← hlast]

/-- Recalled `lem:criterion`: the equality criterion for `B_q` and `Φ_q`. -/
theorem lem_criterion (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    Bq q n = FinalConditional.Phi q n ↔
      (q = 4 ∨ q = 5 ∨ q = 6 ∨ n = 1 ∨ q ≤ n) :=
  Paper8.lem_criterion q n hq hn

/-- Recalled `thm:band`: the general-profile band bound. -/
theorem thm_band (S : NS) (hq : 4 ≤ S.q) (hn : 1 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤
      S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (Lp S : ℤ) :=
  Paper8.thm_band S hq hn

/-- Recalled `lem:rewrite`: the primitive-count and Wilf-number identities. -/
theorem lem_rewrite (S : NS) (hq : 2 ≤ S.q) :
    S.mult = Paper7.H S + S.alpha S.q + S.p S.q ∧
    S.dq = Paper7.H S + S.alpha S.q ∧
    S.dq = S.mult - S.p S.q ∧
    S.embeddingDim = S.Pleft.card + S.p S.q ∧
    S.W0 = (S.q : ℤ) * (S.p S.q : ℤ) -
      ((S.conductor : ℤ) - (S.Pleft.card : ℤ) * (S.L.card : ℤ)) ∧
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have h := Paper7.lem_rewrite S hq
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
    (Paper7.lem_rewriteW S).2.1, (Paper7.lem_rewriteW S).2.2⟩

/-- Recalled `lem:trunc`: conductor-truncation invariants. -/
theorem lem_trunc (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧ T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) :=
  Paper10.lem_trunc S hq

/-- Recalled `lem:truncinv`: the five truncation count identities. -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - Paper7.H S ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    Paper7.n T = Paper7.n S - S.p (S.q - 1) :=
  Paper10.lem_truncinv S hq

/-- Recalled `lem:truncW`: both Wilf-number differences under truncation. -/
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
  Paper10.lem_truncW S hq

/-- Recalled `thm:topheavy`, conditional on the depth-three input. -/
theorem thm_topheavy (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    4 ≤ S.q ∧ 1 ≤ S.alpha S.q :=
  Paper10.thm_topheavy h3 S hmin

/-- Recalled pair-identity part of `lem:deficit`. -/
theorem lem_deficit (S : NS) {i j r : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hj1 : 1 ≤ j) (hjm : j < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hwij : Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S r) :
    let eps : ℕ := if S.mult ≤ i + j then 1 else 0
    (0 < Paper9.deficit S i ∧ 0 < Paper9.deficit S j) ∧
    ((Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
        (Paper9.deficit S r : ℤ) =
        (S.q : ℤ) + (eps : ℤ) + (Paper9.deltaBit S r : ℤ) -
          (Paper9.deltaBit S i : ℤ) - (Paper9.deltaBit S j : ℤ) ∧
      ((Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
          (Paper9.deficit S r : ℤ) = (S.q : ℤ) - 1 ∨
        (Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
          (Paper9.deficit S r : ℤ) = (S.q : ℤ) ∨
        (Paper9.deficit S i : ℤ) + (Paper9.deficit S j : ℤ) -
          (Paper9.deficit S r : ℤ) = (S.q : ℤ) + 1)) ∧
    ((eps = 0 → 1 ≤ Paper9.deltaBit S i + Paper9.deltaBit S j →
        Paper9.deltaBit S r = 1) ∧
     (eps = 1 → ¬(Paper9.deltaBit S i = 1 ∧ Paper9.deltaBit S j = 1) →
        Paper9.deltaBit S r = 0)) :=
  Paper9.lem_deficit S hi1 him hj1 hjm hr1 hrm hwij

/-- Recalled pair-count/Wilf-bound part of `lem:deficit`, in the established
uniform `B₃` form. -/
theorem lem_deficit_B3 (S : NS) (hq : 2 ≤ S.q) {B : ℕ}
    (hB : Paper9.B3Le S.q (Paper9.sparseDelta S) S.mult B) :
    Paper9.sparseDecomposableCard S ≤ B ∧
      S.W ≥ (S.mult : ℤ) * (Paper9.sparseDelta S : ℤ) -
        (B : ℤ) * ((S.q : ℤ) + (Paper9.sparseDelta S : ℤ)) :=
  Paper9.lem_B3 S hq hB

/-- Unconditional semigroup pair-count bound from `lem:deficit`, together
with its immediate Wilf lower estimate. -/
theorem lem_deficit_pair_count (S : NS) (hq : 2 ≤ S.q) :
    Paper9.sparseDecomposableCard S ≤
      min (Paper9.Pany S.q (Paper9.semigroupDeficitPartition S))
        (Paper9.Ppos S.q (Paper9.semigroupDeficitPartition S) +
          (S.mult - 1 - (Paper9.semigroupDeficitPartition S).length)) ∧
    S.W ≥ (S.mult : ℤ) * (Paper9.sparseDelta S : ℤ) -
      ((min (Paper9.Pany S.q (Paper9.semigroupDeficitPartition S))
        (Paper9.Ppos S.q (Paper9.semigroupDeficitPartition S) +
          (S.mult - 1 - (Paper9.semigroupDeficitPartition S).length)) : ℕ) : ℤ) *
        ((S.q : ℤ) + (Paper9.sparseDelta S : ℤ)) := by
  have hs := Paper9.lem_B3_semigroup S hq
  exact ⟨hs, Paper9.W_lower_of_sparseDecomposableCard_le S hs⟩

/-- Recalled `thm:sparse`, conditional on its finite certificate and Kliem. -/
theorem thm_sparse (hcert : Paper9.SparseFiniteCheck) (hK : Paper31.RecKliem)
    (S : NS) (hq4 : 4 ≤ S.q) (hq25 : S.q ≤ 25)
    (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  Paper9.thm_sparse hcert hK S hq4 hq25 hL

/-- Recalled `prop:kliem`, conditional on the explicit external predicate. -/
theorem prop_kliem (hK : Paper31.RecKliem) (S : NS) (hm : S.mult ≤ 19) :
    0 ≤ S.W :=
  Paper9.prop_kliem hK S hm

/-! ## Appendix recalls -/

/-- Recalled `lem:bandsrecall`: Hilbert functions of the band quotients. -/
theorem lem_bandsrecall (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :
    GeneralProfileBands.gBand S w 0 = 1 ∧
    GeneralProfileBands.gBand S w 1 =
      (∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j) - 1 ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ S.q →
      GeneralProfileBands.gBand S w r =
        ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
          Depth5Gen.gbeta S S.Pleft j r) :=
  Paper8.lem_bands S hq w hw

/-- Recalled `lem:bandmacrecall`. -/
abbrev lem_bandmacrecall (S : NS) (hq : 2 ≤ S.q) (w : ℕ) (hw : 1 ≤ w) :=
  lem_bandmac S hq w hw

/-- Recalled `lem:lambdarecall`. -/
abbrev lem_lambdarecall (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :=
  lem_lambda S hq hn

/-- Recalled `lem:bandexprecall`. -/
abbrev lem_bandexprecall (S : NS) (hq : 4 ≤ S.q) :=
  lem_bandexp S hq

/-- Recalled `thm:bandrecall`. -/
abbrev thm_bandrecall (S : NS) (hq : 4 ≤ S.q) (hn : 1 ≤ S.Pleft.card) :=
  thm_band S hq hn

/-- Recalled `thm:equalityrecall`: the concentrated equality criterion. -/
theorem thm_equalityrecall (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) (hn : 2 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) ∧
      (S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card →
        Bq S.q S.Pleft.card = FinalConditional.Phi S.q S.Pleft.card) :=
  Paper8.thm_equality S hq hconc hn

/-- Recalled `lem:criterionrecall`. -/
abbrev lem_criterionrecall (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :=
  lem_criterion q n hq hn

/-- Recalled `lem:gaprecall`. The recurrence is stated in the existing API
for `q ≥ 5`, since it refers to `Φ_{q-1}`. -/
theorem lem_gaprecall (S : NS) (hq : 5 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
    let C : ℤ := ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)
    S.W0 - T.W0 = ((S.Pleft.card : ℤ) - 1) * C -
      (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
    GeneralTruncation.gapG S = GeneralTruncation.gapG T +
      GeneralTruncation.truncDefect S ∧
    GeneralTruncation.truncDefect S = ((S.Pleft.card : ℤ) - 1) * C -
      (S.q : ℤ) * (S.alpha S.q : ℤ) +
      (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) :=
  GeneralTruncation.lem_gaprec S hq hplast

/-- The first identity of `lem:gaprecall` remains available at `q = 4`. -/
theorem lem_gaprecall_W0_sub (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    S.W0 - (GeneralTruncation.truncNS S hq).W0 =
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) -
      (S.q : ℤ) * (S.alpha S.q : ℤ) :=
  GeneralTruncation.truncNS_W0_sub S hq hplast

/-- Recalled `lem:deletionrecall`, proved directly from `TopLayerGeneral`. -/
theorem lem_deletionrecall (S : NS) (hq : 4 ≤ S.q) :
    let U := TopLayerGeneral.topNS S hq
    let s := S.p (S.q - 1)
    let k := (TopLayerGeneral.lowPrims S).card
    U.mult = S.mult ∧ U.conductor = S.conductor ∧ U.q = S.q ∧
    U.rho = S.rho ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → U.p j = S.p j) ∧
    U.p (S.q - 1) = 0 ∧
    S.Pleft.card = k + s ∧ U.Pleft.card = k ∧
    S.L = U.L ∪ TopLayerGeneral.topPrims S ∧
    Disjoint U.L (TopLayerGeneral.topPrims S) ∧
    S.L.card = U.L.card + s ∧
    S.W0 - U.W0 = (s : ℤ) * ((U.L.card : ℤ) + (S.Pleft.card : ℤ)) -
      (S.q : ℤ) * ((S.dq : ℤ) - (U.dq : ℤ)) := by
  dsimp only
  have hns := TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims S hq
  have hL := TopLayerGeneral.topNS_L_card S hq
  have hW := TopLayerGeneral.topNS_W0_sub S hq
  have hsum : ((S.L.card : ℤ) + ((TopLayerGeneral.lowPrims S).card : ℤ)) =
      (((TopLayerGeneral.topNS S hq).L.card : ℤ) + (S.Pleft.card : ℤ)) := by
    rw [hL, hns]
    push_cast
    ring
  rw [hsum] at hW
  exact ⟨TopLayerGeneral.topNS_mult S hq,
    TopLayerGeneral.topNS_conductor S hq,
    TopLayerGeneral.topNS_q S hq,
    TopLayerGeneral.topNS_rho S hq,
    fun j hj1 hj2 => TopLayerGeneral.topNS_p_eq S hq hj1 hj2,
    TopLayerGeneral.topNS_p_last S hq, hns,
    by rw [TopLayerGeneral.topNS_Pleft S hq],
    (TopLayerGeneral.topNS_L_eq S hq).1,
    (TopLayerGeneral.topNS_L_eq S hq).2, hL, hW⟩

/-- Exact reconstruction of `|L|` from the profile and higher strata. -/
lemma L_card_eq_profile_add_bLevels (T : NS) (hq : 4 ≤ T.q) :
    T.L.card = 1 + ∑ j ∈ Finset.Icc 1 (T.q - 1), (T.q - j) * T.p j +
      ∑ j ∈ Finset.Icc 2 (T.q - 1), (T.q - j) * GeneralProfileBands.bLevel T j := by
  have hq2 : 2 ≤ T.q := by omega
  have h45 := Paper7.prop_45 T hq2
  have hL := h45.2
  have hα0 := (Paper7.lem_alpha T hq2).1
  have hα1 := (Paper7.lem_alpha T hq2).2.1
  have hr : Finset.range T.q = insert 0 (insert 1 (Finset.Icc 2 (T.q - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (T.q - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (T.q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert h0not, Finset.sum_insert h1not, hα0, hα1] at hL
  have hαsplit : ∀ j ∈ Finset.Icc 2 (T.q - 1),
      T.alpha j = T.p j + GeneralProfileBands.bLevel T j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact GeneralProfileBands.alpha_eq_p_add_bLevel (S := T) hq2 hj.1 (by omega)
  have hsumα : (∑ j ∈ Finset.Icc 2 (T.q - 1), (T.q - j) * T.alpha j) =
      (∑ j ∈ Finset.Icc 2 (T.q - 1), (T.q - j) * T.p j) +
        ∑ j ∈ Finset.Icc 2 (T.q - 1), (T.q - j) * GeneralProfileBands.bLevel T j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hαsplit j hj]
    ring
  rw [hsumα] at hL
  have hpsum : (∑ j ∈ Finset.Icc 1 (T.q - 1), (T.q - j) * T.p j) =
      (T.q - 1) * T.p 1 + ∑ j ∈ Finset.Icc 2 (T.q - 1), (T.q - j) * T.p j := by
    have hI : Finset.Icc 1 (T.q - 1) = insert 1 (Finset.Icc 2 (T.q - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert h1not]
  have hp1 : 1 ≤ T.p 1 := by
    have := GeneralProfileBands.p_one_eq_alpha_one_add_one T hq2
    omega
  have hmul : (T.q - 1) * T.p 1 =
      (T.q - 1) * (T.p 1 - 1) + (T.q - 1) := by
    rw [← Nat.mul_succ]
    congr 2
    omega
  rw [hpsum, hmul]
  have hqsub : T.q = 1 + (T.q - 1) := by omega
  omega

/-- Profile-chain lower bound for `|L|` when the last profile entry is zero. -/
lemma L_card_ge_profile_chains (T : NS) (hq : 4 ≤ T.q)
    (hp : T.p (T.q - 1) = 0) :
    1 + ∑ j ∈ Finset.Icc 1 (T.q - 2), (T.q - j) * T.p j ≤ T.L.card := by
  have hrec := L_card_eq_profile_add_bLevels T hq
  have hsub : Finset.Icc 1 (T.q - 2) ⊆ Finset.Icc 1 (T.q - 1) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  have hsum : (∑ j ∈ Finset.Icc 1 (T.q - 1), (T.q - j) * T.p j) =
      ∑ j ∈ Finset.Icc 1 (T.q - 2), (T.q - j) * T.p j := by
    symm
    apply Finset.sum_subset hsub
    intro j hjlarge hjsmall
    simp only [Finset.mem_Icc] at hjlarge hjsmall
    have hj : j = T.q - 1 := by omega
    subst j
    simp [hp]
  rw [hsum] at hrec
  omega

/-- Recalled `lem:transferrecall`: both `δ` bounds and the full profile-chain
lower bound `ℓ_U ≥ 1 + ∑_{j=1}^{q-2}(q-j)p_j`. -/
theorem lem_transferrecall (S : NS) (hq : 4 ≤ S.q) :
    let U := TopLayerGeneral.topNS S hq
    (0 : ℤ) ≤ (S.dq : ℤ) - (U.dq : ℤ) ∧
    (S.dq : ℤ) - (U.dq : ℤ) ≤
      (S.p (S.q - 1) : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) ∧
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j ≤ U.L.card := by
  dsimp only
  let U := TopLayerGeneral.topNS S hq
  have hmono := TopLayerGeneral.topNS_dq_mono S hq
  have hmonoZ : ((U.dq : ℕ) : ℤ) ≤ (S.dq : ℤ) := by exact_mod_cast hmono
  have hle := TopLayerGeneral.topNS_dq_le S hq
  have hleZ : (S.dq : ℤ) ≤ (U.dq : ℤ) +
      (S.p (S.q - 1) : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) := by
    exact_mod_cast hle
  have hUq : U.q = S.q := TopLayerGeneral.topNS_q S hq
  have hUp : U.p (U.q - 1) = 0 := by
    rw [hUq]
    exact TopLayerGeneral.topNS_p_last S hq
  have hchain := L_card_ge_profile_chains U (by omega) hUp
  rw [hUq] at hchain
  have hsum : (∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * U.p j) =
      ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [TopLayerGeneral.topNS_p_eq S hq hj.1 hj.2]
  rw [hsum] at hchain
  exact ⟨sub_nonneg.mpr hmonoZ, by linarith, hchain⟩

/-! ## The Paper-12 multiset level window -/

/-- Number of level-one entries in a multiset of left primitives. -/
def levelOneCount (S : NS) (m : Multiset ℕ) : ℕ :=
  Multiset.countP (fun p => Paper28Section2.levelOf S p = 1) m

/-- Sum of the primitive levels of a multiset, as an integer. -/
def levelSum (S : NS) (m : Multiset ℕ) : ℤ :=
  (m.map (fun p => (Paper28Section2.levelOf S p : ℤ))).sum

/-- A sum of at least two left primitives is decomposable. -/
lemma mem_Dset_of_left_multiset {S : NS} {x : ℕ} {m : Multiset ℕ}
    (hmP : ∀ p ∈ m, p ∈ S.Pleft) (hmcard : 2 ≤ m.card)
    (hmsum : m.sum = x) : x ∈ Paper7.Dset S := by
  classical
  have hmS : ∀ p ∈ m, p ∈ S := by
    intro p hp
    exact ((S.mem_primitives).mp ((S.mem_Pleft).mp (hmP p hp)).1).1
  have hxS : x ∈ S := by
    rw [← hmsum]
    exact Paper9.multiset_sum_mem_S hmS
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < m.card)
  have harest : m = a ::ₘ m.erase a := (Multiset.cons_erase ha).symm
  have hcard : (m.erase a).card + 1 = m.card := Multiset.card_erase_add_one ha
  have hrestS : (m.erase a).sum ∈ S := by
    apply Paper9.multiset_sum_mem_S
    intro p hp
    exact hmS p (Multiset.mem_of_mem_erase hp)
  have hapos : 0 < a := ((S.mem_primitives).mp ((S.mem_Pleft).mp (hmP a ha)).1).2.1
  have hrestpos : 0 < (m.erase a).sum := by
    have hcardpos : 0 < (m.erase a).card := by omega
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hcardpos
    have hbpos : 0 < b :=
      ((S.mem_primitives).mp
        ((S.mem_Pleft).mp (hmP b (Multiset.mem_of_mem_erase hb))).1).2.1
    exact lt_of_lt_of_le hbpos (Multiset.le_sum_of_mem hb)
  have hxsplit : x = a + (m.erase a).sum := by
    calc
      x = m.sum := hmsum.symm
      _ = (a ::ₘ m.erase a).sum := by rw [← harest]
      _ = a + (m.erase a).sum := by rw [Multiset.sum_cons]
  have hxpos : 0 < x := by omega
  apply (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mpr
  intro hxprim
  exact hxprim.2.2 a (m.erase a).sum (hmS a ha) hrestS hapos hrestpos hxsplit

/-- The shifted sum is bounded below using zero for each level-one term and
`-ρ` for every other term. -/
lemma shifted_sum_lower (S : NS) (m : Multiset ℕ)
    (hmP : ∀ p ∈ m, p ∈ S.Pleft) :
    -(((m.card : ℤ) - (levelOneCount S m : ℤ)) * (S.rho : ℤ)) ≤
      (m.map (fun p : ℕ => (p : ℤ) -
        (Paper28Section2.levelOf S p : ℤ) * (S.mult : ℤ))).sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [levelOneCount]
  | cons a s ih =>
      have haP : a ∈ S.Pleft := hmP a (Multiset.mem_cons_self a s)
      have hsP : ∀ p ∈ s, p ∈ S.Pleft :=
        fun p hp => hmP p (Multiset.mem_cons_of_mem hp)
      have hi := ih hsP
      have haPrim := (S.mem_primitives).mp ((S.mem_Pleft).mp haP).1
      have hlevel : S.inLevel (Paper28Section2.levelOf S a) a :=
        (Paper28Section2.inLevel_iff_levelOf S _ a).mpr rfl
      have hbox := Paper7.shift_mem_W0box_of_inLevel hlevel rfl
      by_cases ha1 : Paper28Section2.levelOf S a = 1
      · have haShift : (0 : ℤ) ≤ (a : ℤ) -
            (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ) := by
          rw [ha1]
          simp only [Nat.cast_one, one_mul, sub_nonneg]
          exact_mod_cast S.mult_le haPrim.1 haPrim.2.1
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          levelOneCount, Multiset.countP_cons, ha1, if_true, Nat.cast_add,
          Nat.cast_one] at hi haShift ⊢
        nlinarith [hi, haShift]
      · have haShift : -(S.rho : ℤ) ≤ (a : ℤ) -
            (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ) := hbox.1
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          levelOneCount, Multiset.countP_cons, ha1, if_false, Nat.cast_add,
          Nat.cast_one, add_zero] at hi haShift ⊢
        nlinarith [hi, haShift]

/-- Refined multiset level window. The lower term is exactly
`Sτ + min(0,n₁+1-r)`; the other two bounds are inherited from the existing
coarse window. -/
theorem window_multiset_refined {S : NS} {j x : ℕ} (hjq : j ≤ S.q)
    {m : Multiset ℕ} (hx : x ∈ S.Xlevel j)
    (hm : ∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult) (hmcard : 2 ≤ m.card)
    (hmsum : m.sum = x) :
    max (max (m.card : ℤ)
      (levelSum S m + min 0 ((levelOneCount S m : ℤ) + 1 - (m.card : ℤ)))) 2 ≤
        (j : ℤ) ∧
    (j : ℤ) ≤ min (S.q : ℤ) (levelSum S m + (m.card : ℤ) - 1) := by
  classical
  have hmP : ∀ p ∈ m, p ∈ S.Pleft := fun p hp => (hm p hp).1
  have hxD : x ∈ Paper7.Dset S := mem_Dset_of_left_multiset hmP hmcard hmsum
  have hcoarse := Paper9.window_multiset hjq hx hxD hmP hmcard hmsum
  let mI : ℤ := S.mult
  let rhoI : ℤ := S.rho
  let I : ℤ := levelSum S m
  let N : ℤ := levelOneCount S m
  let r : ℤ := m.card
  let c1 : ℤ := N + 1 - r
  let A : ℤ := (m.map (fun p : ℕ => (p : ℤ) -
    (Paper28Section2.levelOf S p : ℤ) * mI)).sum
  have hmI : 0 < mI := Paper9.mult_pos_int S
  have hrho0 : 0 ≤ rhoI := by dsimp [rhoI]; positivity
  have hrho_lt : rhoI < mI := by
    dsimp [rhoI, mI]
    exact_mod_cast S.rho_lt_mult
  have hA_lower : -((r - N) * rhoI) ≤ A := by
    simpa [A, r, N, rhoI, mI] using shifted_sum_lower S m hmP
  have hAshift := Paper9.sum_shift_decomp m
    (fun p => (Paper28Section2.levelOf S p : ℤ)) mI
  have hpCast := Paper9.sum_map_natCast m
  have hx_eq : (x : ℤ) = I * mI + A := by
    have hmsumZ : (m.sum : ℤ) = (x : ℤ) := by exact_mod_cast hmsum
    have h1 : A = (m.map (fun p : ℕ => (p : ℤ))).sum - I * mI := by
      simpa [A, I, levelSum] using hAshift
    rw [hpCast, hmsumZ] at h1
    linarith
  have hlev := Paper9.inLevel_int_bounds (S.mem_Xlevel.mp hx).2
  have hx_hi : (x : ℤ) + rhoI < ((j : ℤ) + 1) * mI := by
    dsimp [rhoI, mI]
    linarith [hlev.2]
  have hkey : I * mI + c1 * rhoI < ((j : ℤ) + 1) * mI := by
    have hcombine : I * mI + (-((r - N) * rhoI)) + rhoI =
        I * mI + c1 * rhoI := by
      dsimp [c1]
      ring
    linarith
  have hrefined : I + min 0 c1 ≤ (j : ℤ) := by
    by_cases hc1 : 0 ≤ c1
    · have hc1rho : 0 ≤ c1 * rhoI := mul_nonneg hc1 hrho0
      have hIm : I * mI < ((j : ℤ) + 1) * mI := by linarith
      have hIlt : I < (j : ℤ) + 1 := lt_of_mul_lt_mul_right hIm hmI.le
      rw [min_eq_left hc1]
      omega
    · have hc1neg : c1 < 0 := lt_of_not_ge hc1
      have hmul : c1 * mI < c1 * rhoI := by
        have h := mul_lt_mul_of_neg_left hrho_lt hc1neg
        simpa [mul_comm] using h
      have hIm : (I + c1) * mI < ((j : ℤ) + 1) * mI := by
        calc
          (I + c1) * mI = I * mI + c1 * mI := by ring
          _ < I * mI + c1 * rhoI := by linarith
          _ < ((j : ℤ) + 1) * mI := hkey
      have hIlt : I + c1 < (j : ℤ) + 1 := lt_of_mul_lt_mul_right hIm hmI.le
      rw [min_eq_right (le_of_lt hc1neg)]
      omega
  have hrj : (r : ℤ) ≤ (j : ℤ) := by
    dsimp [r]
    exact_mod_cast hcoarse.2.2
  have h2r : (2 : ℤ) ≤ r := by
    dsimp [r]
    exact_mod_cast hmcard
  have h2j : (2 : ℤ) ≤ (j : ℤ) := le_trans h2r hrj
  have hcoarse1 : (j : ℤ) + 1 - r ≤ I := by
    simpa [I, r, levelSum] using hcoarse.1
  have hju : (j : ℤ) ≤ I + r - 1 := by linarith
  refine ⟨?_, le_min (by exact_mod_cast hjq) (by simpa [I, r] using hju)⟩
  exact max_le (max_le (by simpa [r] using hrj) (by simpa [I, c1, N, r] using hrefined)) h2j

/-- Level sum `Sτ` of a multiset of level labels. -/
def typeLevelSum (τ : Multiset ℕ) : ℤ :=
  (τ.map (fun u : ℕ => (u : ℤ))).sum

/-- The integer correction `c₁ = n₁+1-r` of a level type. -/
def typeC1 (τ : Multiset ℕ) (r : ℕ) : ℤ :=
  (τ.count 1 : ℤ) + 1 - (r : ℤ)

/-- The level-one count commutes with mapping a primitive multiset to its
level multiset. -/
lemma levelOneCount_eq_count_map (S : NS) (m : Multiset ℕ) :
    levelOneCount S m = (m.map (fun p => Paper28Section2.levelOf S p)).count 1 := by
  classical
  simp [levelOneCount, Multiset.countP_eq_card_filter, Multiset.count_map, eq_comm]

/-- Recalled `lem:windowrecall` in the paper's level-multiset form. The
existence premise is the content of `x_{τ,j}>0`: an actual level-`j` element
and a representing multiset of `r ≥ 2` left primitives other than `m`. -/
theorem lem_windowrecall {S : NS} {j x r : ℕ} {τ : Multiset ℕ}
    (_hq : S.q = 11 ∨ S.q = 12) (hjq : j ≤ S.q) (hr : 2 ≤ r)
    (hx : x ∈ S.Xlevel j)
    (hrep : ∃ m : Multiset ℕ, m.card = r ∧ m.sum = x ∧
      τ = m.map (fun p => Paper28Section2.levelOf S p) ∧
      ∀ p ∈ m, p ∈ S.Pleft ∧ p ≠ S.mult) :
    max (max (r : ℤ) (typeLevelSum τ + min 0 (typeC1 τ r))) 2 ≤ (j : ℤ) ∧
    (j : ℤ) ≤ min (S.q : ℤ) (typeLevelSum τ + (r : ℤ) - 1) := by
  classical
  obtain ⟨m, hcard, hmsum, rfl, hm⟩ := hrep
  subst r
  have hw := window_multiset_refined hjq hx hm hr hmsum
  simpa [typeLevelSum, typeC1, levelSum, levelOneCount_eq_count_map,
    Multiset.map_map, Function.comp_def] using hw

/-- Unrestricted-depth multiset form of `lem:windowrecall`. -/
abbrev lem_windowrecall_multiset := @window_multiset_refined


end
end Paper11
end NumericalSemigroup

/-! ## Axiom audit -/

