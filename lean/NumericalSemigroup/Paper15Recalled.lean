import NumericalSemigroup.Paper15Core
import NumericalSemigroup.Paper9SparseBridge

/-!
# Paper 15: recalled results (20 labels)

This module wraps the recalled results of `papers/wilf-topheavy-boundary.tex`
from the existing project API where a declaration exists (Paper 7, Paper 9,
Paper 14, Paper 5, Paper 31, Depth4Concentrated), and records explicit
`Prop` hypotheses where the source has no project declaration (Paper 18
Kneser screen and counterexample).  No recalled result is claimed as own work
and no new axiom is introduced.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## Recalled theorems -/

/-- Recalled `thm:topheavy` (Paper 7 Theorem 4.1): a minimal-depth
counterexample has `q ≥ 4` and `α_q ≥ 1`. -/
theorem thm_topheavy (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : IsMinimalCounterexample S) :
    4 ≤ S.q ∧ 1 ≤ S.alpha S.q := by
  have hq : 4 ≤ S.q := Paper7.depth_ge_four_of_W_neg h3 S hmin.1
  obtain ⟨hq', hTW'⟩ := hmin.2
  have hTW : 0 ≤ (GeneralTruncation.truncNS S hq).W := by
    -- `truncNS` does not depend computationally on its depth proof
    simpa using hTW'
  refine ⟨hq, ?_⟩
  by_contra hnot
  have ha : S.alpha S.q = 0 := by omega
  have hnonneg := Paper7.W_nonneg_of_trunc_of_alpha_top_zero S hq ha hTW
    (Paper7.truncNS_W_sub S hq)
  exact (not_le_of_gt hmin.1) hnonneg

/-- Recalled `thm:criterion` (Paper 9 Theorem 3.1): the exact `p_q` interval
criterion and the identities `W(S) = ρ - A`, `W(T) = ρ - B`. -/
theorem thm_criterion (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    (Paper9.pMin S hq ≤ Paper9.pMax S hq ↔
      ∃ pq rho : ℤ,
        Paper9.pMin S hq ≤ pq ∧ pq ≤ Paper9.pMax S hq ∧
        0 ≤ rho ∧ rho ≤ (Paper9.m0S S : ℤ) + pq - 1 ∧
        Paper9.Bparam S hq pq ≤ rho ∧ rho ≤ Paper9.Aparam S hq pq - 1) ∧
    (∀ pq : ℤ, Paper9.pMin S hq ≤ pq → pq ≤ Paper9.pMax S hq →
      0 ≤ max 0 (Paper9.Bparam S hq pq) ∧
      max 0 (Paper9.Bparam S hq pq) ≤ Paper9.Aparam S hq pq - 1 ∧
      max 0 (Paper9.Bparam S hq pq) ≤ (Paper9.m0S S : ℤ) + pq - 1) ∧
    (S.W = (S.rho : ℤ) - Paper9.Aparam S hq (S.p S.q : ℤ) ∧
      (GeneralTruncation.truncNS S hq).W =
        (S.rho : ℤ) - Paper9.Bparam S hq (S.p S.q : ℤ) ∧
      (S.W < 0 ↔ (S.rho : ℤ) < Paper9.Aparam S hq (S.p S.q : ℤ)) ∧
      (0 ≤ (GeneralTruncation.truncNS S hq).W ↔
        Paper9.Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ))) :=
  Paper9.thm_criterion S hq hn

/-- Recalled `thm:eliahou` (Eliahou 2020 Theorem 1): if `e ≥ m/3` then
`W(S) ≥ 0`.  Stated in integer form `m ≤ 3 e` on the explicit recalled
predicate `Paper31.RecEliahou`. -/
theorem thm_eliahou (h : Paper31.RecEliahou) (S : NS)
    (he : S.mult ≤ 3 * S.embeddingDim) : 0 ≤ S.W :=
  h S he

/-- Recalled `thm:svoray` (Svoray 2026 Theorem A(3)): at most four primitives
below the conductor imply `W(S) ≥ 0`. -/
theorem thm_svoray (h : Paper31.RecSvoray) (S : NS)
    (hn : S.Pleft.card ≤ 4) : 0 ≤ S.W :=
  h S hn

/-- Recalled `thm:depth4` (Paper 14 Theorem 1.1): every depth-four semigroup
satisfies `W₀(S) ≥ Φ₄(n) = -C(n,3)`. -/
theorem thm_depth4 (S : NS) (hq : S.q = 4) :
    -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) ≤ S.W0 := by
  have h := Paper14.thm_q4all S hq
  simpa [Paper14.nLeft_eq_Pleft_card S] using h

/-- Equivalent `Φ₄` form of the recalled depth-four theorem. -/
theorem thm_depth4_Phi (S : NS) (hq : S.q = 4) :
    Phi 4 S.Pleft.card ≤ S.W0 := by
  have h := thm_depth4 S hq
  have hphi : Phi 4 S.Pleft.card =
      -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
    rw [Phi_eq_final 4 S.Pleft.card (by omega)]
    simp [FinalConditional.Phi]
  rw [hphi]
  exact h

/-- Recalled `thm:depth5` (Paper 5 Theorem 3.10): every depth-five semigroup
satisfies `W₀(S) ≥ Φ₅(n)`. -/
theorem thm_depth5 (S : NS) (hq : S.q = 5) :
    Phi 5 S.Pleft.card ≤ S.W0 := by
  have h := Paper5Audit.thm_depth5 S hq
  have heq := Phi_eq_final 5 S.Pleft.card (by omega)
  rw [heq]
  exact h

/-- Recalled `thm:depth6` (Paper 5 Theorem 4.4): every depth-six semigroup
satisfies `W₀(S) ≥ Φ₆(n)`. -/
theorem thm_depth6 (S : NS) (hq : S.q = 6) :
    Phi 6 S.Pleft.card ≤ S.W0 := by
  have h := Paper5Done.thm_depth6 S hq
  have heq := Phi_eq_final 6 S.Pleft.card (by omega)
  rw [heq]
  exact h

/-- Recalled `thm:recsparse` (Paper 9 Theorem 6.3), with its explicit finite
predicate and Kliem--Stump input. -/
theorem thm_recsparse (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) (S : NS) (hq4 : 4 ≤ S.q) (hq25 : S.q ≤ 25)
    (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  Paper9.thm_sparse hcert hK S hq4 hq25 hL

/-- Recalled `thm:macaulay` (Eliahou 2018 Theorem 5.10): for a standard
graded Hilbert function `h`, `r h_r ≤ (h_1 + r - 1) h_{r-1}` for every
`r ≥ 2`.  Wrapped from the project's integer-Macaulay development. -/
theorem thm_macaulay {h : ℕ → ℕ}
    (hh : Paper14.StandardGradedHilbertFunction h) {r : ℕ} (hr : 2 ≤ r) :
    r * h r ≤ (h 1 + (r - 1)) * h (r - 1) := by
  have hM := NumericalSemigroup.Macaulay.integerMacaulay_of_standardGraded hh
  exact MacaulayReal.band_inequality hM r (by omega)

/-! ## Recalled propositions and corollary -/

/-- Recalled `prop:45` (Eliahou 2018 Proposition 4.5). -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 :=
  ⟨(Paper9.prop_45 S hq).1, (Paper9.prop_45 S hq).2.1,
    (Paper9.prop_45 S hq).2.2⟩

/-- Recalled `prop:22` (Eliahou--Fromentin 2019 Proposition 2.2). -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper9.prop_22 S

/-- Recalled `prop:delta` (Paper 9 Proposition 3.3). -/
theorem prop_delta (S : NS) (hq : 4 ≤ S.q) (hα : 1 ≤ S.alpha S.q) :
    (∃ i j : ℕ, 1 ≤ i ∧ i ≤ S.q - 1 ∧ 1 ≤ j ∧ j ≤ S.q - 1 ∧
      1 ≤ S.alpha i ∧ 1 ≤ S.alpha j ∧
      i + j ≤ S.q + 1 ∧ S.q ≤ i + j + 1) ∧
    S.q + S.q / 2 - 2 ≤ (GeneralTruncation.truncNS S hq).L.card ∧
    S.q / 2 - 1 ≤ delta S hq :=
  Paper9.prop_delta S hq hα

/-- Recalled `prop:kliem` (Paper 9 Proposition 2.11): multiplicity at most 19
implies `W(S) ≥ 0`. -/
theorem prop_kliem (hK : Paper31.RecKliem) (S : NS) (hm : S.mult ≤ 19) :
    0 ≤ S.W :=
  Paper9.prop_kliem hK S hm

/-- Recalled `cor:depth4allk` (Paper 1 Corollary 5.5) in the paper's profile
form: depth four and profile `(k,0,0)` imply
`W₀(S) - ρ(S) ≥ -C(k,3)`. -/
theorem cor_depth4allk (S : NS) (hq : S.q = 4) (k : ℕ)
    (hp1 : S.p 1 = k) (hp2 : S.p 2 = 0) (hp3 : S.p 3 = 0) :
    -((Nat.choose k 3 : ℕ) : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  have hconc : S.Pleft = Section5.firstLevelPrims S := by
    have hPleft : S.Pleft = S.Plevel 1 := by
      rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq]
      have h2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp hp2
      have h3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
      rw [h2, h3]
      simp
    rw [hPleft, Section5.firstLevelPrims,
      ← GeneralQ4Reductions.Plevel_one_eq_insert_mult_Xlevel_one S]
  have h := Depth4Concentrated.corollary_allk S hq hconc
  have hP : S.Pleft = S.Plevel 1 := by
    rw [GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq]
    have h2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp hp2
    have h3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
    rw [h2, h3]
    simp
  have hcard : S.Pleft.card = k := by
    rw [hP]
    exact hp1
  rw [← hcard]
  exact h

/-! ## Recalled lemmas -/

/-- Recalled `lem:truncation` (Paper 7 Lemma 3.1). -/
theorem lem_truncation (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) :=
  Paper7.lem_truncation S hq

/-- Recalled `lem:truncinv` (Paper 7 Lemma 3.2). -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.q = S.q - 1 ∧
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - Htot S ∧
    (S.L.card : ℤ) - (T.L.card : ℤ) = (Htot S : ℤ) ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    nLeft T = nLeft S - S.p (S.q - 1) ∧
    T.Pleft.card = S.Pleft.card - S.p (S.q - 1) :=
  Paper7.lem_truncinv S hq

/-- Recalled `lem:carry` (Paper 9 Lemma 3.4). -/
theorem lem_carry (S : NS) {i j x y : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hx : x ∈ S.Xlevel i) (hy : y ∈ S.Xlevel j) :
    Paper9.carry S i j x y ∈ ({-1, 0, 1} : Set ℤ) ∧
    (Paper28Section2.levelOf S (x + y) : ℤ) =
      (i : ℤ) + (j : ℤ) + Paper9.carry S i j x y ∧
    (i = 1 ∨ j = 1 → 0 ≤ Paper9.carry S i j x y) :=
  Paper9.lem_carry S hi hj hx hy

/-- Recalled `lem:recapersum` (Paper 9 Lemma 2.4): summands of a decomposable
Apéry element are Apéry. -/
theorem lem_recapersum {S : NS} {x a b : ℕ}
    (hx : x ∈ S.apery) (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : 0 < a) (hb0 : 0 < b) (hxab : x = a + b) :
    a ∈ S.apery ∧ b ∈ S.apery :=
  Paper9.lem_apersum hx ha hb ha0 hb0 hxab

/-! ## Recalled Paper 18 results (explicit Prop hypotheses) -/

/-- The level-set cardinality `|L_r| = 1 + ∑_{j=1}^r α_j`. -/
def levelSetCard (S : NS) (r : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.Icc 1 r, S.alpha j

/-- The explicit recalled statement of Paper 18 Corollary 3.3 (the valid
minimum form of the Kneser divisor screen). -/
def RecKneserScreen : Prop :=
  ∀ (q m rho k : ℕ) (a : Fin k → ℕ) (alpha : ℕ → ℕ),
    4 ≤ q → 1 ≤ k → (∀ t, 1 ≤ a t) →
    (∑ t : Fin k, a t) + k - 1 ≤ q - 1 →
    let r : ℕ := (∑ t : Fin k, a t) + k - 1
    let rstar : ℕ := m - 1 - rho
    let Lr : ℕ := 1 + ∑ j ∈ Finset.Icc 1 r, alpha j
    let La : Fin k → ℕ := fun t => 1 + ∑ j ∈ Finset.Icc 1 (a t), alpha j
    (∀ d : ℕ, d ∣ m → d < m → ¬ (m / d) ∣ rstar →
      Lr < d * ((∑ t : Fin k, (La t + d - 1) / d) - (k - 1))) →
    ¬ ∃ S : NS, S.q = q ∧ S.mult = m ∧ S.rho = rho ∧
      ∀ j, j ≤ r → S.alpha j = alpha j

/-- The explicit recalled statement of Paper 18 Lemma 3.4: the concrete
semigroup `〈4,6,17,19〉` shows the all-divisor form of the Kneser screen is
not necessary. -/
def RecKneserFalse : Prop :=
  ∃ S : NS, S.q = 4 ∧ S.mult = 4 ∧ S.rho = 0 ∧
    S.apery = ({0, 6, 17, 19} : Finset ℕ) ∧
    levelSetCard S 1 = 2 ∧ levelSetCard S 3 = 2 ∧
    (4 - 1 - S.rho = 3) ∧
    -- the admissible divisor `d = 1` fails the all-divisor inequality
    (levelSetCard S 3 <
      1 * (((levelSetCard S 1 + 1 - 1) / 1) +
           ((levelSetCard S 1 + 1 - 1) / 1) - (2 - 1))) ∧
    -- the divisor `d = 2` (order of the stabilizer) satisfies the inequality
    (¬ (4 / 2) ∣ (4 - 1 - S.rho)) ∧
    (¬ levelSetCard S 3 <
      2 * (((levelSetCard S 1 + 2 - 1) / 2) +
           ((levelSetCard S 1 + 2 - 1) / 2) - (2 - 1)))

/-- Recalled `lem:kneserscreen` (Paper 18 Corollary 3.3), from the explicit
recalled predicate `RecKneserScreen`. -/
theorem lem_kneserscreen (h : RecKneserScreen)
    (q m rho k : ℕ) (a : Fin k → ℕ) (alpha : ℕ → ℕ)
    (hq : 4 ≤ q) (hk : 1 ≤ k) (ha : ∀ t, 1 ≤ a t)
    (hr : (∑ t : Fin k, a t) + k - 1 ≤ q - 1)
    (hineq : ∀ d : ℕ, d ∣ m → d < m → ¬ (m / d) ∣ (m - 1 - rho) →
      (1 + ∑ j ∈ Finset.Icc 1 ((∑ t : Fin k, a t) + k - 1), alpha j) <
        d * ((∑ t : Fin k,
          ((1 + ∑ j ∈ Finset.Icc 1 (a t), alpha j) + d - 1) / d) - (k - 1))) :
    ¬ ∃ S : NS, S.q = q ∧ S.mult = m ∧ S.rho = rho ∧
      ∀ j, j ≤ (∑ t : Fin k, a t) + k - 1 → S.alpha j = alpha j :=
  h q m rho k a alpha hq hk ha hr hineq

/-- Recalled `lem:kneserfalse` (Paper 18 Lemma 3.4) from the explicit
recalled predicate `RecKneserFalse`. -/
theorem lem_kneserfalse (h : RecKneserFalse) : RecKneserFalse := h

end

end Paper15
end NumericalSemigroup
