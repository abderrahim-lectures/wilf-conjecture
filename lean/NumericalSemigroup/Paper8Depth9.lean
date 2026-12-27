import NumericalSemigroup.Paper6Corrected
import NumericalSemigroup.N2Paper4
import NumericalSemigroup.TopLayerGeneral
import NumericalSemigroup.Paper8Q9LP

/-!
# Paper 8, Section `sec:depth9`: assembly of the depth-nine bound

This file isolates the assembly of `lem:q9lp` and `thm:depth9`.  The finite
LP model and the semigroup-to-LP construction are parameterized by an arbitrary
type of feasible points.  Thus the semantic reduction and the exact finite
certificate are explicit inputs, rather than axioms, and can be instantiated by
the q=9 LP modules without changing the induction below.

The induction uses the stronger certified margins at a cutoff with `p_8 = 0`.
All 28 top-layer propagation cases are checked in exact rational arithmetic.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup
namespace Paper8Depth9

/-- The exact certified margins, extended by zero outside `1 ≤ n ≤ 8`. -/
def mu (n : ℕ) : ℚ :=
  match n with
  | 1 => 0
  | 2 => 9
  | 3 => 27 / 5
  | 4 => 1264 / 63
  | 5 => 673 / 14
  | 6 => 90
  | 7 => 147
  | 8 => 224
  | _ => 0

/-- The values of `Bq 9 n` for `1 ≤ n ≤ 8`, with value zero outside. -/
def q9B (n : ℕ) : ℤ :=
  match n with
  | 1 => 0
  | 2 => -9
  | 3 => -57
  | 4 => -208
  | 5 => -610
  | 6 => -1512
  | 7 => -3334
  | 8 => -6736
  | _ => 0

/-- Evaluation of a finite minimum from one minimizing term and a proof that
all nine terms are bounded below by its value. -/
private lemma Bq9_eq_of_min (n k : ℕ) (v : ℤ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hterm : bTerm 9 n k = v)
    (hmin : ∀ j ∈ Finset.Icc 1 9, v ≤ bTerm 9 n j) :
    Bq 9 n = v := by
  apply le_antisymm
  · rw [← hterm]
    exact Bq_le_bTerm (by omega) hk1 hk9
  · rw [Bq_eq_inf (by omega : 1 ≤ 9)]
    exact Finset.le_inf' _ _ hmin

/-- Exact values of the corrected bound at depth nine. -/
lemma Bq9_eq_q9B {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    Bq 9 n = q9B n := by
  interval_cases n
  · simpa [q9B] using Bq_one 9 (by omega : 1 ≤ 9)
  · apply Bq9_eq_of_min 2 6 (-9) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]
  · apply Bq9_eq_of_min 3 6 (-57) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]
  · apply Bq9_eq_of_min 4 7 (-208) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]
  · apply Bq9_eq_of_min 5 7 (-610) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]
  · apply Bq9_eq_of_min 6 7 (-1512) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]
  · apply Bq9_eq_of_min 7 7 (-3334) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]
  · apply Bq9_eq_of_min 8 7 (-6736) (by omega) (by omega)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hj9⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose]

/-- The required margin in Paper 8, equation `eq:propagate`. -/
noncomputable def requiredMargin (k p : ℕ) : ℚ :=
  (Bq 9 (k + p) : ℚ) - (Bq 9 k : ℚ) -
    (FinalConditional.Phi 9 (k + p) : ℚ) +
    (FinalConditional.Phi 9 k : ℚ) - (p : ℚ) * (3 * (p : ℚ) + 1) / 2

/-- The exact finite set of top-layer propagation pairs `(n_U,p)`. -/
def propagationPairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 7) ×ˢ (Finset.Icc 1 7)).filter (fun z => z.1 + z.2 ≤ 8)

lemma propagationPairs_card : propagationPairs.card = 28 := by
  decide

lemma mem_propagationPairs {k p : ℕ} :
    (k, p) ∈ propagationPairs ↔
      1 ≤ k ∧ k ≤ 7 ∧ 1 ≤ p ∧ p ≤ 7 ∧ k + p ≤ 8 := by
  simp [propagationPairs, and_assoc]

/-- Every one of the 28 propagation pairs has sufficient certified margin.
The largest required margin is `13`, at `(k,p)=(7,1)`; all others are at most
`-6`. -/
lemma requiredMargin_le_mu {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hkp : k + p ≤ 8) :
    requiredMargin k p ≤ mu k := by
  have hk7 : k ≤ 7 := by omega
  have hp7 : p ≤ 7 := by omega
  unfold requiredMargin
  rw [Bq9_eq_q9B (n := k + p) (by omega) hkp,
    Bq9_eq_q9B (n := k) hk (by omega)]
  interval_cases k <;> interval_cases p <;>
    norm_num [q9B, mu, FinalConditional.Phi, Finset.sum_Ico_eq_sum_range,
      Finset.sum_range_succ, Nat.choose] at *

lemma requiredMargin_le_mu_of_mem {k p : ℕ}
    (h : (k, p) ∈ propagationPairs) : requiredMargin k p ≤ mu k := by
  have h' := mem_propagationPairs.mp h
  exact requiredMargin_le_mu h'.1 h'.2.2.1 h'.2.2.2.2

lemma mu_nonneg {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) : 0 ≤ mu n := by
  interval_cases n <;> norm_num [mu]


/-! ## Semantic reduction and exact finite certificate -/

/-- The strengthened form of Lemma `lem:q9lp`: at depth nine, with `p_8 = 0`
and `3 ≤ n ≤ 8`, the gap `W₀(S) - Bq 9 n` is at least `mu n`. -/
def Q9LP : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    (Bq 9 S.Pleft.card : ℚ) + mu S.Pleft.card ≤ (S.W0 : ℚ)

/-- A semantic reduction into an arbitrary type `ι` of LP points.  `Valid`
packages profile/cell membership and feasibility; `nOf` is the profile sum.
The objective `Lin` bounds the integer gap `W₀(S) - Phi 9 n` from below. -/
def Q9SemanticReduction {ι : Type*} (Lin : ι → ℚ) (nOf : ι → ℕ)
    (Valid : ι → Prop) : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    ∃ a : ι, Valid a ∧ nOf a = S.Pleft.card ∧
      Lin a ≤ (((S.W0 - FinalConditional.Phi 9 S.Pleft.card : ℤ)) : ℚ)

/-- The exact per-profile-cell certificate needed for the strengthened lemma.
It says precisely `mu n ≤ Lin + Phi 9 n - Bq 9 n` for every feasible point. -/
def Q9MarginCertificate {ι : Type*} (Lin : ι → ℚ) (nOf : ι → ℕ)
    (Valid : ι → Prop) : Prop :=
  ∀ a : ι, Valid a →
    mu (nOf a) + (Bq 9 (nOf a) : ℚ) -
      (FinalConditional.Phi 9 (nOf a) : ℚ) ≤ Lin a

/-- **Lemma `lem:q9lp`**, assembled from a semantic reduction and the exact
finite margin certificate.  No property of `ι` is used beyond the two explicit
interfaces, so the concrete q=9 LP development can instantiate this theorem. -/
theorem lem_q9lp {ι : Type*} (Lin : ι → ℚ) (nOf : ι → ℕ) (Valid : ι → Prop)
    (hsem : Q9SemanticReduction Lin nOf Valid)
    (hcert : Q9MarginCertificate Lin nOf Valid) : Q9LP := by
  intro S hq hp8 hn3 hn8
  obtain ⟨a, ha, hn, hlin⟩ := hsem S hq hp8 hn3 hn8
  have hcerta := hcert a ha
  rw [hn] at hcerta
  push_cast at hlin
  linarith

/-- The unshifted corrected-bound consequence of `Q9LP`. -/
def Q9LPBound : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    Bq 9 S.Pleft.card ≤ S.W0

/-- A nonnegative margin turns the rational strengthened bound into the
integer corrected bound. -/
lemma Bq_le_W0_of_margin (S : NS) (hn1 : 1 ≤ S.Pleft.card)
    (hn8 : S.Pleft.card ≤ 8)
    (h : (Bq 9 S.Pleft.card : ℚ) + mu S.Pleft.card ≤ (S.W0 : ℚ)) :
    Bq 9 S.Pleft.card ≤ S.W0 := by
  have hmu := mu_nonneg hn1 hn8
  have hQ : (Bq 9 S.Pleft.card : ℚ) ≤ (S.W0 : ℚ) := by linarith
  exact_mod_cast hQ

lemma lem_q9lp_bound (hq9lp : Q9LP) : Q9LPBound := by
  intro S hq hp8 hn3 hn8
  exact Bq_le_W0_of_margin S (by omega) hn8 (hq9lp S hq hp8 hn3 hn8)

/-! ## Exact top-layer propagation -/

/-- Algebra for one top-layer step.  The transfer inequality and the cutoff
margin imply the corrected bound after adding `p` top-layer primitives. -/
lemma toplayer_propagate {k p : ℕ} {W U : ℤ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hkp : k + p ≤ 8)
    (hgap : (p : ℚ) * (3 * (p : ℚ) + 1) / 2 ≤
      ((W - U : ℤ) : ℚ) + (FinalConditional.Phi 9 k : ℚ) -
        (FinalConditional.Phi 9 (k + p) : ℚ))
    (hU : (Bq 9 k : ℚ) + mu k ≤ (U : ℚ)) :
    (Bq 9 (k + p) : ℚ) ≤ (W : ℚ) := by
  have hreq := requiredMargin_le_mu hk hp hkp
  unfold requiredMargin at hreq
  push_cast at hgap
  linarith

/-! ## Base cases -/

/-- At `n = 1`, `W₀ = ρ`, `Bq 9 1 = 0`, and `mu 1 = 0`. -/
theorem depth9_n1_margin (S : NS) (hn : S.Pleft.card = 1) :
    (Bq 9 S.Pleft.card : ℚ) + mu S.Pleft.card ≤ (S.W0 : ℚ) := by
  have hwZ := N2General.n1_W0_eq_rho S hn
  have hwQ : (S.W0 : ℚ) = (S.rho : ℚ) := by exact_mod_cast hwZ
  rw [hn, Bq9_eq_q9B (by omega) (by omega), hwQ]
  norm_num [q9B, mu]

/-- At `n = 2`, Theorem `thm:n2` gives `W₀ ≥ 0`, while
`Bq 9 2 + mu 2 = -9 + 9 = 0`. -/
theorem depth9_n2_margin (S : NS) (hq : S.q = 9) (hn : S.Pleft.card = 2) :
    (Bq 9 S.Pleft.card : ℚ) + mu S.Pleft.card ≤ (S.W0 : ℚ) := by
  have hwZ : 0 ≤ S.W0 := N2Paper4.theorem_n2 S (by omega) hn
  have hwQ : (0 : ℚ) ≤ (S.W0 : ℚ) := by exact_mod_cast hwZ
  rw [hn, Bq9_eq_q9B (by omega) (by omega)]
  norm_num [q9B, mu]
  exact hwZ


/-! ## Strong induction and `thm:depth9` -/

/-- The depth-nine bound, assuming the strengthened `lem:q9lp` interface. -/
theorem thm_depth9_of_q9lp (hq9lp : Q9LP) :
    ∀ S : NS, S.q = 9 → 1 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      Bq 9 S.Pleft.card ≤ S.W0 := by
  have hmain : ∀ n : ℕ, ∀ S : NS, S.q = 9 → S.Pleft.card = n →
      1 ≤ n → n ≤ 8 →
      (Bq 9 S.Pleft.card ≤ S.W0) ∧
        (S.p 8 = 0 →
          (Bq 9 S.Pleft.card : ℚ) + mu S.Pleft.card ≤ (S.W0 : ℚ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hq hn hn1 hn8
      have hq4 : 4 ≤ S.q := by omega
      by_cases hs : 0 < S.p (S.q - 1)
      · let T : NS := TopLayerGeneral.topNS S hq4
        let k : ℕ := (TopLayerGeneral.lowPrims S).card
        let p : ℕ := S.p (S.q - 1)
        have hns : n = k + p := by
          dsimp [k, p]
          rw [← hn]
          exact TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims S hq4
        have hTq : T.q = 9 := by
          dsimp [T]
          rw [TopLayerGeneral.topNS_q S hq4, hq]
        have hTk : T.Pleft.card = k := by
          dsimp [T, k]
          rw [TopLayerGeneral.topNS_Pleft S hq4]
        have hTp : T.p 8 = 0 := by
          have hlast := TopLayerGeneral.topNS_p_last S hq4
          dsimp [T]
          simpa [hq] using hlast
        have hkpos : 1 ≤ k := by
          dsimp [k]
          exact Finset.card_pos.mpr
            ⟨S.mult, TopLayerGeneral.mult_mem_lowPrims hq4⟩
        have hp1 : 1 ≤ p := hs
        have hkp : k + p ≤ 8 := by omega
        have hklt : k < n := by omega
        have ihT := ih k hklt T hTq hTk hkpos (by omega)
        have hU := ihT.2 hTp
        rw [hTk] at hU
        have hgap : (p : ℚ) * (3 * (p : ℚ) + 1) / 2 ≤
            ((S.W0 - T.W0 : ℤ) : ℚ) + (FinalConditional.Phi 9 k : ℚ) -
              (FinalConditional.Phi 9 (k + p) : ℚ) := by
          simpa [T, k, p, hq, hn, hns] using
            (TopLayerGeneral.toplayer_gap_ge S hq4 hs).1
        have hboundQ := toplayer_propagate hkpos hp1 hkp hgap hU
        constructor
        · have hcard : S.Pleft.card = k + p := by omega
          rw [hcard]
          exact_mod_cast hboundQ
        · intro hp8
          have hs8 : 0 < S.p 8 := by simpa [hq] using hs
          omega
      · have hp8 : S.p 8 = 0 := by
          have hzero : S.p (S.q - 1) = 0 := by omega
          simpa [hq] using hzero
        have hmargin :
            (Bq 9 S.Pleft.card : ℚ) + mu S.Pleft.card ≤ (S.W0 : ℚ) := by
          by_cases h1 : S.Pleft.card = 1
          · exact depth9_n1_margin S h1
          by_cases h2 : S.Pleft.card = 2
          · exact depth9_n2_margin S hq h2
          · exact hq9lp S hq hp8 (by omega) (by omega)
        constructor
        · exact Bq_le_W0_of_margin S (by omega) (by omega) hmargin
        · intro _hp8
          exact hmargin
  intro S hq hn1 hn8
  exact (hmain S.Pleft.card S hq rfl hn1 hn8).1

/-- **Theorem `thm:depth9`** in the paper's explicitly numbered form. -/
theorem thm_depth9 (hq9lp : Q9LP) :
    ∀ S : NS, ∀ n : ℕ, S.q = 9 → S.Pleft.card = n → 1 ≤ n → n ≤ 8 →
      Bq 9 n ≤ S.W0 := by
  intro S n hq hn hn1 hn8
  subst n
  exact thm_depth9_of_q9lp hq9lp S hq hn1 hn8

/-- Final assembly directly from the semantic reduction and the exact finite
certificate, with no separate manual application of `lem:q9lp`. -/
theorem thm_depth9_of_semantic_certificate {ι : Type*}
    (Lin : ι → ℚ) (nOf : ι → ℕ) (Valid : ι → Prop)
    (hsem : Q9SemanticReduction Lin nOf Valid)
    (hcert : Q9MarginCertificate Lin nOf Valid) :
    ∀ S : NS, ∀ n : ℕ, S.q = 9 → S.Pleft.card = n → 1 ≤ n → n ≤ 8 →
      Bq 9 n ≤ S.W0 :=
  thm_depth9 (lem_q9lp Lin nOf Valid hsem hcert)


/-! ## Concrete adapter to the q=9 finite LP model -/

/-- One raw point of Package D's finite model. -/
structure Q9LPPoint where
  p : Fin 7 → ℕ
  c : Paper8Q9.Cell
  x : Paper8Q9.Tau → ℕ → ℕ

/-- Profile validity, cell membership, and integer feasibility. -/
def q9Valid (a : Q9LPPoint) : Prop :=
  Paper8Q9.IsQ9Profile a.p ∧ a.c ∈ Paper8Q9.cells44 ∧
    Paper8Q9.Q9Feasible a.p a.c a.x

/-- The concrete linear objective. -/
def q9Lin (a : Q9LPPoint) : ℚ := Paper8Q9.Lin a.p a.c a.x

/-- The number of left primitives encoded by a concrete profile. -/
def q9NOf (a : Q9LPPoint) : ℕ := Paper8Q9.profileSum a.p

/-- The two margin tables are definitionally the same finite table. -/
lemma margin_eq_mu (n : ℕ) : Paper8Q9.margin n = mu n := by
  by_cases h1 : n = 1
  · subst n; rfl
  by_cases h2 : n = 2
  · subst n; rfl
  by_cases h3 : n = 3
  · subst n; rfl
  by_cases h4 : n = 4
  · subst n; rfl
  by_cases h5 : n = 5
  · subst n; rfl
  by_cases h6 : n = 6
  · subst n; rfl
  by_cases h7 : n = 7
  · subst n; rfl
  by_cases h8 : n = 8
  · subst n; rfl
  simp [Paper8Q9.margin, mu, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The concrete semantic interface expected from Package E.  Besides
feasibility and the objective bound, it records that the profile sum is the
semigroup's number of left primitives. -/
def ConcreteQ9SemanticReduction : Prop :=
  ∀ S : NS, S.q = 9 → S.p 8 = 0 → 3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
    ∃ (p : Fin 7 → ℕ) (c : Paper8Q9.Cell) (x : Paper8Q9.Tau → ℕ → ℕ),
      Paper8Q9.IsQ9Profile p ∧ c ∈ Paper8Q9.cells44 ∧
      Paper8Q9.Q9Feasible p c x ∧ Paper8Q9.profileSum p = S.Pleft.card ∧
      Paper8Q9.Lin p c x ≤
        (((S.W0 - FinalConditional.Phi 9 S.Pleft.card : ℤ)) : ℚ)

/-- Concrete form of **Lemma `lem:q9lp`**, using Package D's exact finite
margin certificate and Package E's semantic reduction. -/
theorem lem_q9lp_concrete (hsem : ConcreteQ9SemanticReduction)
    (hcert : Paper8Q9.Q9MarginCertificate) : Q9LP := by
  apply lem_q9lp q9Lin q9NOf q9Valid
  · intro S hq hp8 hn3 hn8
    obtain ⟨p, c, x, hp, hc, hfeas, hn, hlin⟩ := hsem S hq hp8 hn3 hn8
    exact ⟨⟨p, c, x⟩, ⟨hp, hc, hfeas⟩, hn, hlin⟩
  · intro a ha
    have h := hcert a.p ha.1 a.c ha.2.1 a.x ha.2.2
    rw [margin_eq_mu] at h
    unfold Paper8Q9.LinB at h
    dsimp [q9Lin, q9NOf]
    linarith

/-- Concrete final assembly of **Theorem `thm:depth9`**. -/
theorem thm_depth9_concrete (hsem : ConcreteQ9SemanticReduction)
    (hcert : Paper8Q9.Q9MarginCertificate) :
    ∀ S : NS, ∀ n : ℕ, S.q = 9 → S.Pleft.card = n → 1 ≤ n → n ≤ 8 →
      Bq 9 n ≤ S.W0 :=
  thm_depth9 (lem_q9lp_concrete hsem hcert)

end Paper8Depth9
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper8Depth9.Bq9_eq_q9B
#print axioms NumericalSemigroup.Paper8Depth9.propagationPairs_card
#print axioms NumericalSemigroup.Paper8Depth9.requiredMargin_le_mu
#print axioms NumericalSemigroup.Paper8Depth9.requiredMargin_le_mu_of_mem
#print axioms NumericalSemigroup.Paper8Depth9.lem_q9lp
#print axioms NumericalSemigroup.Paper8Depth9.lem_q9lp_bound
#print axioms NumericalSemigroup.Paper8Depth9.depth9_n1_margin
#print axioms NumericalSemigroup.Paper8Depth9.depth9_n2_margin
#print axioms NumericalSemigroup.Paper8Depth9.toplayer_propagate
#print axioms NumericalSemigroup.Paper8Depth9.thm_depth9_of_q9lp
#print axioms NumericalSemigroup.Paper8Depth9.thm_depth9
#print axioms NumericalSemigroup.Paper8Depth9.thm_depth9_of_semantic_certificate
#print axioms NumericalSemigroup.Paper8Depth9.margin_eq_mu
#print axioms NumericalSemigroup.Paper8Depth9.lem_q9lp_concrete
#print axioms NumericalSemigroup.Paper8Depth9.thm_depth9_concrete
