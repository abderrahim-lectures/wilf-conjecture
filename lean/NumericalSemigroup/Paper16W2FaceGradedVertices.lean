import NumericalSemigroup.Paper16Sec6
import NumericalSemigroup.Paper16HeightLabel
import NumericalSemigroup.Paper16Vertices

/-!
# Paper 16, W2: face quality, graded Möbius polynomial, and vertex count

This member module leaves the project modules unchanged.  It first proves the
finite-poset equality criteria needed by `lem:facequality`.
-/

open scoped BigOperators
open Finset

namespace Paper16.FinitePoset

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

variable {α : Type*} [Fintype α] [PartialOrder α]

/-- If there is only one cover relation, every strict comparability is that
cover.  Otherwise a strict interval contains two different cover relations. -/
lemma strictComparable_covBy_of_cov_eq_one (hcov : cov α = 1)
    {a b : α} (hab : a < b) : a ⋖ b := by
  classical
  -- Write the singleton cover relation as `{p}`.
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcov
  -- A non-cover strict interval has an intermediate element `c`.
  by_contra hnot
  obtain ⟨c, hac, hcb⟩ := hab.exists_lt_lt hnot
  -- Choose a cover in each of the two nonempty halves.
  obtain ⟨u, hau, huc⟩ := exists_covBy_le_of_lt hac
  obtain ⟨v, hcv, hvb⟩ := exists_le_covBy_of_lt hcb
  -- Both covers must equal the unique cover pair.
  have hau_mem : (a, u) ∈ coverRelations α := (mem_coverRelations _).2 hau
  have hvb_mem : (v, b) ∈ coverRelations α := (mem_coverRelations _).2 hvb
  rw [hp, Finset.mem_singleton] at hau_mem hvb_mem
  have heq : (a, u) = (v, b) := hau_mem.trans hvb_mem.symm
  -- Their positions on opposite sides of `c` make this impossible.
  have hav : a = v := congrArg Prod.fst heq
  have hca : c ≤ a := by simpa [← hav] using hcv
  exact (not_le_of_gt hau.lt) (huc.trans hca)

/-- With one cover relation there is at most one strict comparable pair. -/
lemma facequality_cov_one (hcov : cov α = 1) : c2 α ≤ 1 := by
  classical
  -- Every strict pair is a cover by the preceding structural lemma.
  have hsub : strictComparablePairs α ⊆ coverRelations α := by
    intro p hp
    exact (mem_coverRelations _).2
      (strictComparable_covBy_of_cov_eq_one hcov ((mem_strictComparablePairs _).1 hp))
  -- Compare cardinalities and rewrite the unique-cover hypothesis.
  have hcard := Finset.card_le_card hsub
  change c2 α ≤ cov α at hcard
  omega

/-- The next equality case after the antichain case: exactly one cover is
equivalent to exactly one off-diagonal Möbius-support interval. -/
lemma Nμ_eq_card_add_one_iff_cov_eq_one :
    Nμ α = Fintype.card α + 1 ↔ cov α = 1 := by
  classical
  constructor
  · intro hN
    -- The diagonal-plus-cover lower bound gives `cov ≤ 1`.
    have hlower := card_add_cov_le_Nμ (α := α)
    have hcov_le : cov α ≤ 1 := by omega
    -- If there were no cover, the poset would be an antichain.
    have hcov_pos : 0 < cov α := by
      by_contra hnot
      have hcov_zero : cov α = 0 := by omega
      have hno : ∀ a b : α, ¬ a < b := by
        intro a b hab
        obtain ⟨c, hac, _⟩ := exists_covBy_le_of_lt hab
        have hmem : (a, c) ∈ coverRelations α := (mem_coverRelations _).2 hac
        have hempty : coverRelations α = ∅ := Finset.card_eq_zero.mp hcov_zero
        rw [hempty] at hmem
        simp at hmem
      have hdiag := Nμ_eq_card_iff_no_lt.mpr hno
      omega
    omega
  · intro hcov
    -- The lower bound uses diagonals and the unique cover.
    have hlower := card_add_cov_le_Nμ (α := α)
    -- The strict-pair upper bound collapses by `facequality_cov_one`.
    have hupper := Nμ_le_card_add_c2 (α := α)
    have hc2 := facequality_cov_one (α := α) hcov
    omega

end

end Paper16.FinitePoset

namespace NumericalSemigroup.Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- **Paper 16, `lem:facequality`**, with both cases of the paper statement. -/
theorem lem_facequality (S : NS) :
    (1 ≤ S.p S.q →
      (S.dq = _root_.Paper16.FinitePoset.Nμ (QType S) ↔
        S.p S.q = 1 ∧ S.embeddingDim = S.mult)) ∧
    (S.p S.q = 0 →
      (S.dq = _root_.Paper16.FinitePoset.Nμ (QType S) ↔
        _root_.Paper16.FinitePoset.cov (QType S) = 1)) := by
  classical
  constructor
  · intro hp
    -- Record the profile identity, the cardinality of `Q`, and its lower bound.
    have hsum := S.p_q_add_dq
    have hcard := Q_card S
    have hbase := _root_.Paper16.FinitePoset.card_add_cov_le_Nμ (α := QType S)
    constructor
    · intro heq
      -- Equality forces both ends of `m-1 ≤ Nμ = dq ≤ m-1` to agree.
      have hdq : S.dq = S.mult - 1 := by omega
      have hp_one : S.p S.q = 1 := by omega
      have hNcard : _root_.Paper16.FinitePoset.Nμ (QType S) =
          Fintype.card (QType S) := by omega
      -- The antichain equality criterion gives `e = m`.
      have hem := (prop_equality S).mp hNcard |>.2
      exact ⟨hp_one, hem⟩
    · rintro ⟨hp_one, hem⟩
      -- Convert `e = m` to the antichain form of the Möbius equality.
      have hno := (prop_chain_antichain S).2 hem
      have hNcard := (prop_equality S).mpr ⟨hno, hem⟩
      -- Now `p_q = 1` gives `dq = m-1 = |Q|`.
      omega
  · intro hp_zero
    have hsum := S.p_q_add_dq
    have hcard := Q_card S
    have hm := S.mult_ge_two
    -- Here `dq = m = |Q|+1`, so the general one-cover criterion applies.
    have hdq : S.dq = S.mult := by omega
    have hmul : Fintype.card (QType S) + 1 = S.mult := by omega
    rw [hdq, ← hmul]
    exact Iff.trans eq_comm
      (_root_.Paper16.FinitePoset.Nμ_eq_card_add_one_iff_cov_eq_one (α := QType S))

end

end NumericalSemigroup.Paper16

namespace NumericalSemigroup.Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- The graded Möbius polynomial `P_Q(t)` from `lem:gradedmobius`. -/
def gradedMobiusPolynomial (S : NS) : Polynomial ℤ :=
  ∑ x : QType S, Polynomial.monomial (Qlevel S x)
    (muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S)) (Adjoined.mid x))

/-- The Apéry elements of `Q(S)` lying at level one. -/
def qLevelOne (S : NS) : Finset (QType S) := by
  classical
  exact Finset.univ.filter (fun x => Qlevel S x = 1)

@[simp] lemma mem_qLevelOne (S : NS) (x : QType S) :
    x ∈ qLevelOne S ↔ Qlevel S x = 1 := by
  classical simp [qLevelOne]

/-- Level-one elements are minimal, since strict order raises the level. -/
lemma isMin_of_Qlevel_eq_one (S : NS) {x : QType S}
    (hx : Qlevel S x = 1) : IsMin x := by
  rw [isMin_iff_forall_not_lt]
  intro y hyx
  have hraise := prop_level S hyx
  have hy_level := Qlevel_ge_one S y
  omega

/-- The Möbius value from the adjoined bottom to a level-one element is `-1`. -/
lemma adjoinedMu_eq_neg_one_of_Qlevel_eq_one (S : NS) {x : QType S}
    (hx : Qlevel S x = 1) :
    muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S)) (Adjoined.mid x) = -1 := by
  classical
  -- Minimality makes the lower interval consist only of `x` itself.
  have hmin := isMin_of_Qlevel_eq_one S hx
  rw [MobiusCore.muP_adjoined_bot_mid]
  have hcone : (Finset.univ.filter (fun y : QType S => y ≤ x)) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact fun hy => hmin.eq_of_le hy
    · rintro rfl
      exact le_rfl
  rw [hcone]
  simp only [Finset.sum_singleton, muP_self]

/-- Evaluation at one is the ungraded Möbius sum. -/
lemma gradedMobiusPolynomial_eval_one (S : NS) :
    (gradedMobiusPolynomial S).eval 1 = -1 - muHat (P := QType S) := by
  classical
  -- Evaluation turns each monomial into its coefficient.
  rw [gradedMobiusPolynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]
  -- Identify those coefficients with `muS`, then apply `thm:adjoined`.
  rw [Finset.sum_congr rfl (fun x _ => (thm_adjoined S).1 x)]
  have h := (thm_adjoined S).2
  linarith

/-- The linear coefficient is minus the number of level-one elements. -/
lemma gradedMobiusPolynomial_coeff_one (S : NS) :
    (gradedMobiusPolynomial S).coeff 1 = -((qLevelOne S).card : ℤ) := by
  classical
  -- Expand coefficients of the finite sum of monomials.
  rw [gradedMobiusPolynomial, Polynomial.finsetSum_coeff]
  calc
    (∑ x : QType S,
        (Polynomial.monomial (Qlevel S x)
          (muP (P := Adjoined (QType S)) (⊥ : Adjoined (QType S))
            (Adjoined.mid x))).coeff 1) =
        ∑ x : QType S, if Qlevel S x = 1 then (-1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Qlevel S x = 1
      · rw [if_pos hx]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, hx, if_true]
        exact adjoinedMu_eq_neg_one_of_Qlevel_eq_one S hx
      · have hx' : 1 ≠ Qlevel S x := Ne.symm hx
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply, hx', hx, if_false]
    _ = ∑ x ∈ qLevelOne S, (-1 : ℤ) := by
      rw [qLevelOne, Finset.sum_filter]
    _ = -((qLevelOne S).card : ℤ) := by simp

/-- At depth at least two, level one is counted by `alpha 1`. -/
lemma card_qLevelOne_of_two_le_q (S : NS) (hq : 2 ≤ S.q) :
    (qLevelOne S).card = S.alpha 1 := by
  classical
  rw [S.alpha_eq_card_Xlevel (by omega : 1 < S.q)]
  -- Use the underlying integer as the bijection to `Xlevel 1`.
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    have hxlev := (mem_qLevelOne S x).1 hx
    exact (S.mem_Xlevel).2
      ⟨x.2.1, (Paper28Section2.inLevel_iff_levelOf S 1 x.1).2 hxlev⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro n hn
    have hnX := (S.mem_Xlevel).1 hn
    -- A level-one Apéry element is nonzero, using uniqueness of level zero.
    have hn0 : n ≠ 0 := by
      intro hn0
      subst n
      have hzero : (0 : ℕ) ∈ S.Xlevel 0 := (S.mem_Xlevel_zero_iff).2 rfl
      have hzerolev := ((S.mem_Xlevel).1 hzero).2
      have hbad := S.inLevel_unique hzerolev hnX.2
      omega
    let x : QType S := ⟨n, hnX.1, hn0⟩
    have hxlev : Qlevel S x = 1 :=
      (Paper28Section2.inLevel_iff_levelOf S 1 n).1 hnX.2
    exact ⟨x, (mem_qLevelOne S x).2 hxlev, rfl⟩

/-- At depth one, every element of `Q(S)` has level one. -/
lemma card_qLevelOne_of_q_eq_one (S : NS) (hq : S.q = 1) :
    (qLevelOne S).card = S.mult - 1 := by
  classical
  have hall : qLevelOne S = Finset.univ := by
    ext x
    simp only [mem_qLevelOne, Finset.mem_univ, iff_true]
    exact Nat.le_antisymm (by simpa [hq] using Qlevel_le_q S x) (Qlevel_ge_one S x)
  rw [hall, Finset.card_univ, Q_card]

/-- **Paper 16, `lem:gradedmobius`**: evaluation at one and the linear
coefficient, including the separate depth-one case. -/
theorem lem_gradedmobius (S : NS) :
    (gradedMobiusPolynomial S).eval 1 = -1 - muHat (P := QType S) ∧
    (2 ≤ S.q →
      (gradedMobiusPolynomial S).coeff 1 = -(S.alpha 1 : ℤ)) ∧
    (S.q = 1 →
      (gradedMobiusPolynomial S).coeff 1 = -((S.mult - 1 : ℕ) : ℤ)) := by
  refine ⟨gradedMobiusPolynomial_eval_one S, ?_, ?_⟩
  · intro hq
    rw [gradedMobiusPolynomial_coeff_one, card_qLevelOne_of_two_le_q S hq]
  · intro hq
    rw [gradedMobiusPolynomial_coeff_one, card_qLevelOne_of_q_eq_one S hq]

end

end NumericalSemigroup.Paper16

namespace Paper16.Moments

noncomputable section

/-- The finite type of candidate vertex sequences of length `g`. -/
def VertexSequenceType (g : ℕ) := {v : Fin g → ℝ // IsVertexSequence v}

/-- Construct a vertex sequence from its independent successor choices. -/
def vertexSequenceOfChoices (n : ℕ) (b : Fin n → Bool) : Fin (n + 1) → ℝ :=
  fun i => Fin.induction (motive := fun _ => ℝ) 1
    (fun j v => if b j then 2 * (j.succ.val : ℝ) + 1 else v + 1) i

@[simp] lemma vertexSequenceOfChoices_zero (n : ℕ) (b : Fin n → Bool) :
    vertexSequenceOfChoices n b 0 = 1 := rfl

@[simp] lemma vertexSequenceOfChoices_succ (n : ℕ) (b : Fin n → Bool) (i : Fin n) :
    vertexSequenceOfChoices n b i.succ =
      if b i then 2 * (i.succ.val : ℝ) + 1
      else vertexSequenceOfChoices n b i.castSucc + 1 := rfl

/-- Every binary choice vector produces a vertex sequence. -/
lemma vertexSequenceOfChoices_isVertex (n : ℕ) (b : Fin n → Bool) :
    IsVertexSequence (vertexSequenceOfChoices n b) := by
  constructor
  · intro i hi
    have hi0 : i = 0 := Fin.ext hi
    subst i
    exact vertexSequenceOfChoices_zero n b
  · intro i j hij
    -- A positive predecessor in `Fin (n+1)` determines an index in `Fin n`.
    let i' : Fin n := ⟨i.val, by omega⟩
    have hi : i = i'.castSucc := Fin.ext rfl
    have hj : j = i'.succ := Fin.ext hij
    rw [hi, hj, vertexSequenceOfChoices_succ]
    by_cases hb : b i' = true
    · rw [if_pos hb]
      exact Or.inr rfl
    · rw [if_neg hb]
      exact Or.inl rfl

/-- Read off whether each successor coordinate chooses the upper bound. -/
def choicesOfVertex {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin n → Bool := by
  classical
  exact fun i => decide (v i.succ = 2 * (i.succ.val : ℝ) + 1)

/-- Reconstructing a vertex sequence from its displayed choices is the identity. -/
lemma vertexSequenceOfChoices_choicesOfVertex {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : IsVertexSequence v) : vertexSequenceOfChoices n (choicesOfVertex v) = v := by
  funext i
  induction i using Fin.induction with
  | zero =>
      simpa using (hv.1 0 rfl).symm
  | succ i ih =>
      rw [vertexSequenceOfChoices_succ]
      by_cases hup : v i.succ = 2 * (i.succ.val : ℝ) + 1
      · have hb : choicesOfVertex v i = true := by simp [choicesOfVertex, hup]
        rw [if_pos hb]
        exact hup.symm
      · have hb : choicesOfVertex v i = false := by
          rw [choicesOfVertex, decide_eq_false_iff_not]
          simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hup
        have hb' : ¬ choicesOfVertex v i = true := by rw [hb]; decide
        rw [if_neg hb', ih]
        have hstep := hv.2 i.castSucc i.succ rfl
        rcases hstep with hstep | hupper
        · exact hstep.symm
        · exact (hup hupper).elim

/-- Reading the choices of a constructed sequence returns the original vector. -/
lemma choicesOfVertex_vertexSequenceOfChoices (n : ℕ) (b : Fin n → Bool) :
    choicesOfVertex (vertexSequenceOfChoices n b) = b := by
  funext i
  by_cases hb : b i = true
  · have hup : vertexSequenceOfChoices n b i.succ = 2 * (i.succ.val : ℝ) + 1 := by
      rw [vertexSequenceOfChoices_succ, if_pos hb]
    simp [choicesOfVertex, hup, hb]
  · have hbound := (vertexSequenceOfChoices_isVertex n b).mem_gapPolytope.2.2 i.castSucc
    have hne : vertexSequenceOfChoices n b i.succ ≠ 2 * (i.succ.val : ℝ) + 1 := by
      rw [vertexSequenceOfChoices_succ, if_neg hb]
      intro heq
      simp only [Fin.val_castSucc] at hbound
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at heq
      linarith
    have hb0 : b i = false := Bool.eq_false_iff.mpr hb
    rw [hb0, choicesOfVertex, decide_eq_false_iff_not]
    intro hbad
    exact hne (by simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hbad)

/-- The explicit bijection between vertex sequences and binary choice vectors. -/
def vertexSequenceEquiv (n : ℕ) : VertexSequenceType (n + 1) ≃ (Fin n → Bool) where
  toFun v := choicesOfVertex v.1
  invFun b := ⟨vertexSequenceOfChoices n b, vertexSequenceOfChoices_isVertex n b⟩
  left_inv v := Subtype.ext (vertexSequenceOfChoices_choicesOfVertex v.1 v.2)
  right_inv b := choicesOfVertex_vertexSequenceOfChoices n b

/-- Transport finiteness from the binary choice vectors. -/
noncomputable def vertexSequenceFintype (n : ℕ) : Fintype (VertexSequenceType (n + 1)) :=
  Fintype.ofEquiv (Fin n → Bool) (vertexSequenceEquiv n).symm

/-- The cardinality formula in successor form. -/
lemma lem_vertices_card_succ (n : ℕ) : Nat.card (VertexSequenceType (n + 1)) = 2 ^ n := by
  letI := vertexSequenceFintype n
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card (VertexSequenceType (n + 1)) = Fintype.card (Fin n → Bool) :=
      Fintype.card_congr (vertexSequenceEquiv n)
    _ = 2 ^ n := by simp

/-- **Paper 16, `lem:vertices` (count)**: there are exactly `2^(g-1)`
vertex sequences for every positive `g`. -/
theorem lem_vertices_card (g : ℕ) (hg : 1 ≤ g) :
    Nat.card (VertexSequenceType g) = 2 ^ (g - 1) := by
  cases g with
  | zero => omega
  | succ n => simpa using lem_vertices_card_succ n

end

end Paper16.Moments

namespace NumericalSemigroup.Paper16

/-- **Paper 16, `lem:vertices` (cardinality)** in the project namespace. -/
theorem lem_vertices_card (g : ℕ) (hg : 1 ≤ g) :
    Nat.card (_root_.Paper16.Moments.VertexSequenceType g) = 2 ^ (g - 1) :=
  _root_.Paper16.Moments.lem_vertices_card g hg

end NumericalSemigroup.Paper16
