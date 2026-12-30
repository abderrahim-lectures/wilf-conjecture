import NumericalSemigroup.Paper30Cover
import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper30Compressed
import NumericalSemigroup.Paper14Hilbert

/-!
# Paper 17: the Eliahou--Fromentin extremal family

This module keeps the numerical-semigroup counting arguments separate from the
graded-algebra inputs.  The EF level data are explicit hypotheses.  Betti
numbers are not defined to be their own advertised formulas: the
Eliahou--Kervaire input is isolated as a predicate on a resolution-dependent
Betti function.
-/

namespace NumericalSemigroup
namespace Paper17EF

open scoped BigOperators
open Section5
open Depth5Bands

/-- A top-level Apéry element is maximal in the nonzero Apéry poset. -/
lemma mem_maximalQ_of_mem_Xlevel_q {S : NS} {x : ℕ}
    (hx : x ∈ S.Xlevel S.q) : x ∈ S.maximalQ := by
  -- The finiteness filters use classical decidability.
  classical
  -- Unpack maximality into membership in `Q` and absence of a larger successor.
  rw [NS.maximalQ, Finset.mem_filter]
  -- The level is positive, so the top-level element is nonzero.
  have hxpos : 0 < x := Xlevel_pos S.q_pos hx
  -- Establish the `Q`-membership half of the goal.
  refine ⟨(NS.mem_Q).2 ⟨((S.mem_Xlevel).1 hx).1, Nat.ne_of_gt hxpos⟩, ?_⟩
  -- Suppose, for contradiction, that `z` is a strictly larger Apéry successor.
  rintro ⟨z, hzQ, hxz, hzxS⟩
  -- Every Apéry element belongs to some level at most `q`.
  obtain ⟨j, hjq, hzlevel⟩ := exists_level_of_apery ((NS.mem_Q).1 hzQ).1
  -- Package that level statement as membership in `Xlevel j`.
  have hzX : z ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨((NS.mem_Q).1 hzQ).1, hzlevel⟩
  -- A top-level element lies at or above the conductor.
  have hcx : S.conductor ≤ x := (S.inLevel_q_iff).1 ((S.mem_Xlevel).1 hx).2 |>.1
  -- The successor cannot lie in a strictly lower level, since `z > x ≥ c`.
  have hjeq : j = S.q := by
    -- Prove equality by excluding `j < q`.
    by_contra hne
    -- The upper endpoint of level `j` is at most the conductor when `j < q`.
    have hupper : (j + 1) * S.mult - S.rho ≤ S.conductor := by
      -- Compare the untruncated products first.
      have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult (by omega)
      -- Subtract `rho` from both sides and identify `q*m-rho` with `c`.
      rw [S.conductor_eq_q_mul_sub_rho]
      -- This is monotonicity of natural subtraction.
      exact Nat.sub_le_sub_right hmul S.rho
    -- The strict upper bound for `z` now contradicts `c ≤ x < z`.
    have hzlt := Xlevel_lt_upper hzX
    omega
  -- Rewrite the successor's level as the top level.
  subst j
  -- Both elements lie in the conductor interval of width `m`.
  have hzcm : z < S.conductor + S.mult := ((S.inLevel_q_iff).1 hzlevel).2
  -- The positive difference is a semigroup element and hence at least `m`.
  have hmle : S.mult ≤ z - x := S.mult_le hzxS (by omega)
  -- But the same difference is strictly smaller than `m`.
  omega

/-- An explicit larger Apéry successor witnesses nonmaximality. -/
lemma isNonMaximalQ_of_add {S : NS} {x a : ℕ} (_hxQ : x ∈ S.Q)
    (haS : a ∈ S) (hapos : 0 < a) (hxaAp : S.IsApery (x + a)) :
    S.IsNonMaximalQ x := by
  -- Use `x+a` itself as the larger element of `Q`.
  refine ⟨x + a, (NS.mem_Q).2 ⟨(S.mem_apery).2 hxaAp, by omega⟩, by omega, ?_⟩
  -- The difference is exactly `a`, which belongs to `S`.
  simpa using haS

/-- A nonmaximal `Q`-element cannot pass the maximality filter. -/
lemma not_mem_maximalQ_of_nonmaximal {S : NS} {x : ℕ}
    (hx : S.IsNonMaximalQ x) : x ∉ S.maximalQ := by
  -- The maximality filter is decidable classically.
  classical
  -- Simplifying the filter leaves exactly the negation to be contradicted.
  simp [NS.maximalQ, hx]

/-- The structural level facts for the EF family used in `prop:eftype`.
The last two fields are the printed steps `X₁+X₁ ⊆ X₃` and `X₃+X₁ ⊆ X₄`. -/
structure EFTypeData (S : NS) (A : Finset ℕ) (n : ℕ) : Prop where
  /-- The family parameter is at least three. -/
  hn : 3 ≤ n
  /-- The depth of the family is four. -/
  hq : S.q = 4
  /-- `A` has `n-1` elements. -/
  card_A : A.card = n - 1
  /-- The nonzero elements of `A` lie in the semigroup. -/
  A_mem_S : ∀ a ∈ A, a ∈ S
  /-- Every element of `A` is positive. -/
  A_pos : ∀ a ∈ A, 0 < a
  /-- The first Apéry level is `A`. -/
  X1 : S.Xlevel 1 = A
  /-- The second Apéry level is empty. -/
  X2 : S.Xlevel 2 = ∅
  /-- The third Apéry level is the exact two-fold sumset. -/
  X3 : S.Xlevel 3 = sumExact A 2
  /-- Distinct two-sums give the stars-and-bars cardinality. -/
  card_sum2 : (sumExact A 2).card = n.choose 2
  /-- Every first-level element has a successor in the third level. -/
  step13 : ∀ x ∈ S.Xlevel 1, ∃ a ∈ A, x + a ∈ S.Xlevel 3
  /-- Every third-level element has a successor in the fourth level. -/
  step34 : ∀ x ∈ S.Xlevel 3, ∃ a ∈ A, x + a ∈ S.Xlevel 4

/-- In the EF level model, the maximal Apéry elements are exactly level four. -/
lemma maximalQ_eq_Xlevel_four {S : NS} {A : Finset ℕ} {n : ℕ}
    (h : EFTypeData S A n) : S.maximalQ = S.Xlevel 4 := by
  -- The maximality filter is decidable classically.
  classical
  -- Prove the two inclusions pointwise.
  ext x
  constructor
  · -- Start with a maximal element and locate its Apéry level.
    intro hxmax
    have hxQ : x ∈ S.Q := (Finset.mem_filter.1 hxmax).1
    obtain ⟨j, hjq, hxlevel⟩ := exists_level_of_apery ((NS.mem_Q).1 hxQ).1
    rw [h.hq] at hjq
    have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨((NS.mem_Q).1 hxQ).1, hxlevel⟩
    -- The level is one of `0,1,2,3,4`; only `4` is compatible with maximality.
    interval_cases j
    · -- Level zero is `{0}`, whereas `Q` excludes zero.
      rw [Paper28Section2.Xlevel_zero_eq_singleton] at hxX
      have hx0 : x = 0 := Finset.mem_singleton.1 hxX
      exact False.elim (((NS.mem_Q).1 hxQ).2 hx0)
    · -- The level-one successor supplied by `step13` contradicts maximality.
      obtain ⟨a, haA, hxa⟩ := h.step13 x hxX
      have hnon : S.IsNonMaximalQ x := isNonMaximalQ_of_add hxQ
        (h.A_mem_S a haA) (h.A_pos a haA) (Xlevel_isApery hxa)
      exact False.elim ((not_mem_maximalQ_of_nonmaximal hnon) hxmax)
    · -- Level two is empty.
      rw [h.X2] at hxX
      exact False.elim (Finset.notMem_empty x hxX)
    · -- The level-three successor supplied by `step34` contradicts maximality.
      obtain ⟨a, haA, hxa⟩ := h.step34 x hxX
      have hnon : S.IsNonMaximalQ x := isNonMaximalQ_of_add hxQ
        (h.A_mem_S a haA) (h.A_pos a haA) (Xlevel_isApery hxa)
      exact False.elim ((not_mem_maximalQ_of_nonmaximal hnon) hxmax)
    · -- The remaining case is already the desired fourth level.
      exact hxX
  · -- Conversely, every fourth-level element is maximal by the general lemma.
    intro hx
    rw [← h.hq] at hx
    exact mem_maximalQ_of_mem_Xlevel_q hx

/-- The fourth-level cardinality forced by the EF level partition. -/
lemma card_Xlevel_four {S : NS} {A : Finset ℕ} {n : ℕ}
    (h : EFTypeData S A n) :
    (S.Xlevel 4).card = S.mult - (n + 1).choose 2 := by
  -- Make the lower bound on `n` available to arithmetic automation.
  have hn := h.hn
  -- Begin with the cardinality of the Apéry set as the sum of level cards.
  have hpart := Paper28Section2.card_apery_eq_sum_Xlevel S
  -- The Apéry set has `m` elements and the depth is four.
  rw [S.apery_card, h.hq] at hpart
  -- Expand the five-term finite sum.
  norm_num [Finset.sum_range_succ] at hpart
  -- Substitute all the EF level descriptions.
  rw [Paper28Section2.Xlevel_zero_eq_singleton, h.X1, h.X2, h.X3] at hpart
  -- Evaluate the singleton and empty cards and insert the two supplied cards.
  simp only [Finset.card_singleton, Finset.card_empty, h.card_A, h.card_sum2,
    Nat.add_zero] at hpart
  -- The elementary Pascal identity identifies the first three nonzero cards.
  have hchoose : 1 + (n - 1) + n.choose 2 = (n + 1).choose 2 := by
    -- Positivity of `n` makes `1+(n-1)=n`.
    calc
      -- First simplify the truncated predecessor.
      1 + (n - 1) + n.choose 2 = n + n.choose 2 := by omega
      -- Write `n` as `C(n,1)`.
      _ = n.choose 1 + n.choose 2 := by rw [Nat.choose_one_right]
      -- Pascal's rule is exactly the remaining equality.
      _ = (n + 1).choose 2 := (Nat.choose_succ_succ n 1).symm
  -- Natural subtraction is now justified by the displayed sum equality.
  omega


/-- Injectivity of unordered `r`-fold sums modulo `m` on the symmetric power. -/
def DistinctSumsMod (m : ℕ) (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ x ∈ A.sym r, ∀ y ∈ A.sym r, symSum x % m = symSum y % m → x = y

/-- Distinct sums modulo `m` give the exact stars-and-bars sumset cardinality. -/
lemma card_sumExact_of_distinctSumsMod {m : ℕ} {A : Finset ℕ} {r : ℕ}
    (h : DistinctSumsMod m A r) :
    (sumExact A r).card = (A.card + r - 1).choose r := by
  -- Exact sumsets are images of symmetric powers under multiset sum.
  rw [sumExact_eq_image_symSum]
  -- Congruent sums are equal by hypothesis, so ordinary sums are injective too.
  calc
    ((A.sym r).image symSum).card = (A.sym r).card := by
      -- Apply the finite-image cardinality criterion.
      apply Finset.card_image_of_injOn
      -- Introduce two multisets in the symmetric power.
      intro x hx y hy hxy
      -- Their sums have equal residues.
      apply h x hx y hy
      -- Reduce equality of natural sums to equality modulo `m`.
      exact congrArg (fun z : ℕ => z % m) hxy
    -- Mathlib's symmetric-power cardinality is the displayed binomial.
    _ = (A.card + r - 1).choose r := card_sym A r

/-- Under the concentrated-generator identification, the two band survivor APIs agree. -/
lemma bandSurv_eq_bandSurvivors {S : NS}
    (hconc : Paper30.A S = firstLevelPrims S) (w r : ℕ) :
    Depth5Gen.bandSurv S (Paper30.A S) w r = bandSurvivors S w r := by
  -- Both sets filter the same cumulative sums by the same badness predicate.
  classical
  unfold Depth5Gen.bandSurv bandSurvivors
  -- Only the generator-set argument differs, and `hconc` identifies it.
  rw [hconc]

/-- **Paper 17, `lem:depth5bands`**: a genuine monomial-quotient basis,
a surjective standard-polynomial presentation, and the exact band Hilbert count. -/
theorem lem_depth5bands (K : Type*) [Field K] {S : NS} (hq : S.q = 5)
    (hconc : Paper30.A S = firstLevelPrims S) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) :
    Nonempty (Module.Basis (Σ j : Fin (S.q + 1),
      {x : ℕ // x ∈ Depth5Gen.bandSurv S (Paper30.A S) w j.1}) K
      (Paper30.Qw K S w)) ∧
    Function.Surjective (Paper30.piBar K S w) ∧
    (Depth5Gen.bandSurv S (Paper30.A S) w r).card =
      ∑ j ∈ Finset.Icc r (min 5 (r + w - 1)), beta S j r := by
  -- The existing cover construction supplies the canonical finite band basis.
  refine ⟨⟨Paper30.qBasis K S w hw⟩, ?_, ?_⟩
  -- The standard polynomial cover surjects onto the band quotient.
  exact Paper30.piBar_surjective K S w
  -- Concentration identifies the general survivor set with `bandSurvivors`.
  rw [bandSurv_eq_bandSurvivors hconc]
  -- The disjoint level strata prove the displayed cardinality formula.
  exact card_bandSurvivors hq hr hw

/-- **Paper 17, `prop:eftype`**, conditional only on the explicit EF level data:
the type is `m - C(n+1,2)`. -/
theorem prop_eftype {S : NS} {A : Finset ℕ} {n : ℕ}
    (h : EFTypeData S A n) :
    Paper16.type S = S.mult - (n + 1).choose 2 := by
  -- Replace the type by the number of maximal nonzero Apéry elements.
  rw [← Paper16.card_maximalQ_eq_type S]
  -- Identify those maximal elements with level four and apply the count.
  rw [maximalQ_eq_Xlevel_four h]
  -- This is precisely the level-four cardinality lemma.
  exact card_Xlevel_four h


/-- The Hilbert function of `K[Y₁,…,Y_s]/(Y₁,…,Y_s)^4`. -/
def efHilbert (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => s
  | 2 => (s + 1).choose 2
  | 3 => (s + 2).choose 3
  | _ => 0

/-- **Paper 17, `thm:nobetti`**, in the general parameter `s = n-1`.
The three identities follow from the consecutive-binomial recurrence. -/
theorem thm_nobetti (s : ℕ) :
    2 * efHilbert s 2 = (efHilbert s 1 + 1) * efHilbert s 1 ∧
    3 * efHilbert s 3 = (efHilbert s 1 + 2) * efHilbert s 2 ∧
    efHilbert s 4 = 0 := by
  -- The recurrence at `k=1` proves `2*C(s+1,2)=(s+1)s`.
  have h2 := Nat.add_one_mul_choose_eq s 1
  rw [Nat.choose_one_right] at h2
  -- The recurrence at `k=2` proves `3*C(s+2,3)=(s+2)C(s+1,2)`.
  have h3 := Nat.add_one_mul_choose_eq (s + 1) 2
  -- Put the first recurrence in the exact displayed orientation.
  have h2' : 2 * (s + 1).choose 2 = (s + 1) * s := by
    -- Commutativity and normalization of numerals finish the rearrangement.
    simpa only [Nat.mul_comm] using h2.symm
  -- Put the second recurrence in the exact displayed orientation.
  have h3' : 3 * (s + 2).choose 3 = (s + 2) * (s + 1).choose 2 := by
    -- The indices `s+2` and `s+1+1` are normalized by `ring`.
    simpa only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3.symm
  -- Evaluate the Hilbert function and insert the two identities.
  exact ⟨by simpa [efHilbert] using h2', by simpa [efHilbert] using h3', rfl⟩

/-- The exponent vectors of degree `r` which survive truncation at degree `n`. -/
noncomputable def truncatedDegreeFinset (s n r : ℕ) :
    Finset {e : Fin s →₀ ℕ // e ∈ Paper30.goodDeg s n} := by
  -- All finiteness and subtype decisions are classical.
  classical
  -- Below the truncation degree, map the whole antidiagonal into the good subtype.
  exact if hr : r < n then
    ((Finset.univ : Finset (Fin s)).finsuppAntidiag r).attach.image (fun e =>
      ⟨e.1, by
        -- Membership in `goodDeg` is the degree bound.
        change Finsupp.degree e.1 < n
        -- The antidiagonal condition says that the degree is `r`.
        rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.1 e.2).1]
        exact hr⟩)
    -- At or above the truncation degree there are no survivors.
    else ∅

/-- The degree-`r` survivor count is the ordinary monomial count below `n`. -/
lemma card_truncatedDegreeFinset (s n r : ℕ) :
    (truncatedDegreeFinset s n r).card =
      if r < n then Paper30.monoDeg s r else 0 := by
  -- Subtype and image cardinality arguments are classical.
  classical
  -- Split according to whether degree `r` survives.
  unfold truncatedDegreeFinset
  split_ifs with hr
  · -- The subtype constructor is injective on the antidiagonal.
    rw [Finset.card_image_of_injective]
    -- Attached elements have the cardinality of the original antidiagonal.
    simp only [Finset.card_attach]
    -- This is exactly `monoDeg`.
    rfl
    -- Prove injectivity by taking the underlying exponent vector.
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : {e : Fin s →₀ ℕ // e ∈ Paper30.goodDeg s n} => z.1) hxy
  · -- The empty finset has cardinality zero.
    simp

/-- The canonical degree piece of the actual truncated polynomial quotient. -/
noncomputable def truncatedDegreePiece (K : Type*) [Field K] (s n r : ℕ) :
    Submodule K (AddMonoidAlgebra K (Fin s →₀ ℕ) ⧸
      MonomialQuotient.badIdeal (K := K) (Paper30.goodDeg s n)) :=
  -- Restrict the canonical survivor basis to the degree-`r` antidiagonal.
  Paper14.monomialDegreePiece K (Paper30.goodDeg s n)
    (fun {_ _} hab => Paper30.goodDeg_factor hab) (truncatedDegreeFinset s n r)

/-- Degreewise Hilbert function of the actual quotient by `(Y)^n`. -/
lemma finrank_truncatedDegreePiece (K : Type*) [Field K] (s n r : ℕ) :
    Module.finrank K (truncatedDegreePiece K s n r) =
      if r < n then Paper30.monoDeg s r else 0 := by
  -- Unfold the degree piece and apply the canonical basis dimension formula.
  rw [truncatedDegreePiece, Paper14.monomialDegreePiece_finrank]
  -- The survivor cardinality was computed above.
  exact card_truncatedDegreeFinset s n r

/-- The degree-`r` dimension of `(Y)^4`'s quotient is `efHilbert s r`. -/
theorem finrank_truncatedDegreePiece_four (K : Type*) [Field K] (s r : ℕ) :
    Module.finrank K (truncatedDegreePiece K s 4 r) = efHilbert s r := by
  -- Start with the general survivor count.
  rw [finrank_truncatedDegreePiece]
  -- The four exceptional degrees are evaluated separately.
  cases r with
  | zero => simp [efHilbert, Paper30.monoDeg_eq_choose]
  | succ r =>
    cases r with
    | zero => simp [efHilbert, Paper30.monoDeg_eq_choose]
    | succ r =>
      cases r with
      | zero => simp [efHilbert, Paper30.monoDeg_eq_choose]
      | succ r =>
        cases r with
        | zero => simp [efHilbert, Paper30.monoDeg_eq_choose]
        | succ r => simp [efHilbert]


/-- The power `(Y)^d` on an arbitrary finite variable type. -/
noncomputable def jpowOn (K : Type*) [Field K] (σ : Type) [Fintype σ] (d : ℕ) :
    Ideal (MvPolynomial σ K) := MvPolynomial.idealOfVars σ K ^ d

/-- The Hilbert function of the quotient by `(Y)^n`, before binomial simplification. -/
def truncatedHilbert (s n r : ℕ) : ℕ :=
  if r < n then Paper30.monoDeg s r else 0

/-- `jpowOn` is the monomial ideal of exponent vectors of degree at least `d`. -/
lemma jpowOn_eq_monoIdeal (K : Type*) [Field K] (σ : Type) [Fintype σ] (d : ℕ) :
    jpowOn K σ d = Paper30.monoIdeal K {e : σ →₀ ℕ | d ≤ Finsupp.degree e} := by
  -- Compare membership in the two ideals through monomial supports.
  ext p
  -- Expand the monomial span and the variable-ideal power membership criterion.
  rw [jpowOn, Paper30.monoIdeal, MvPolynomial.mem_ideal_span_monomial_image,
    MvPolynomial.mem_pow_idealOfVars_iff]
  constructor
  · -- Every exponent in the support has degree at least `d`.
    intro h x hx
    exact ⟨x, h x hx, le_rfl⟩
  · -- Conversely, a divisibility witness gives the same degree lower bound.
    rintro h x hx
    rcases h x hx with ⟨g, hg, hgx⟩
    -- Write the exponent as `g+c` and add degrees.
    obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hgx
    have hdeg : Finsupp.degree (g + c) = Finsupp.degree g + Finsupp.degree c := map_add _ _ _
    rw [hdeg]
    exact Nat.le_add_right_of_le hg

/-- Renaming variables preserves the ideal generated by all variables. -/
lemma map_idealOfVars_renameEquiv (K : Type*) [Field K]
    {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) :
    (MvPolynomial.idealOfVars σ K).map (MvPolynomial.renameEquiv K e).toRingHom =
      MvPolynomial.idealOfVars τ K := by
  -- Prove both inclusions at the level of variable generators.
  apply le_antisymm
  · -- It suffices to track the images of the generators of the source ideal.
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    intro x hx
    rcases hx with ⟨i, rfl⟩
    -- Renaming sends `X i` to `X (e i)`.
    change MvPolynomial.renameEquiv K e (MvPolynomial.X i) ∈ MvPolynomial.idealOfVars τ K
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact Ideal.subset_span ⟨e i, rfl⟩
  · -- Every target variable is the image of the source variable under `e.symm`.
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    intro x hx
    rcases hx with ⟨j, rfl⟩
    -- Start with membership of `X (e.symm j)` in the source ideal.
    have hmem : (MvPolynomial.X (e.symm j) : MvPolynomial σ K) ∈
        MvPolynomial.idealOfVars σ K := Ideal.subset_span ⟨e.symm j, rfl⟩
    -- Push that membership forward by the renaming map.
    have hmap := Ideal.mem_map_of_mem (MvPolynomial.renameEquiv K e).toRingHom hmem
    -- Simplify the image to exactly `X j`.
    simpa [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X] using hmap

/-- Renaming variables preserves every power of the variable ideal. -/
lemma map_jpowOn_renameEquiv (K : Type*) [Field K]
    {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (d : ℕ) :
    (jpowOn K σ d).map (MvPolynomial.renameEquiv K e).toRingHom = jpowOn K τ d := by
  -- Ideal maps commute with powers.
  rw [jpowOn, jpowOn, Ideal.map_pow]
  -- The base ideal is preserved by the preceding lemma.
  rw [map_idealOfVars_renameEquiv]

/-- Quotient algebras by variable-ideal powers are invariant under renaming. -/
noncomputable def renameJpowQuotient (K : Type*) [Field K]
    {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (d : ℕ) :
    (MvPolynomial σ K ⧸ jpowOn K σ d) ≃ₐ[K] (MvPolynomial τ K ⧸ jpowOn K τ d) :=
  -- Transport the quotient along `renameEquiv`, using the map formula in reverse orientation.
  Ideal.quotientEquivAlg (jpowOn K σ d) (jpowOn K τ d)
    (MvPolynomial.renameEquiv K e) (map_jpowOn_renameEquiv K e d).symm

/-- Total length of the arbitrary-variable truncated polynomial quotient. -/
lemma ellPoly_jpowOn (K : Type*) [Field K] (σ : Type) [Fintype σ] (d : ℕ)
    (hs : 1 ≤ Fintype.card σ) (hd : 1 ≤ d) :
    Paper30.ellPoly (jpowOn K σ d) = (Fintype.card σ + d - 1).choose (Fintype.card σ) := by
  -- Rename to the standard variable type `Fin (card σ)`.
  let e := renameJpowQuotient K (Fintype.equivFin σ) d
  -- Algebra equivalences preserve `K`-dimension.
  unfold Paper30.ellPoly
  rw [LinearEquiv.finrank_eq e.toLinearEquiv]
  -- Apply the already proved length formula on `Fin` variables.
  exact Paper30.ellPoly_Jpow K (Fintype.card σ) d hs hd

/-- If lifted bad exponents are exactly degrees at least `d`, then `Jw=(Y)^d`. -/
lemma Jw_eq_jpowOn_of_badExp (K : Type*) [Field K] (S : NS) (w d : ℕ)
    (h : ∀ e, Paper30.badExp S w e ↔ d ≤ Finsupp.degree e) :
    Paper30.Jw K S w = jpowOn K {b // b ∈ Paper30.B S} d := by
  -- Rewrite the power as a monomial ideal.
  rw [jpowOn_eq_monoIdeal]
  -- The two sides are spans of monomials indexed by the same exponent set.
  unfold Paper30.Jw Paper30.monoIdeal
  congr 1
  -- Prove equality of those generator images pointwise.
  ext x
  constructor
  · -- A generator from `Jw` has a bad exponent, hence degree at least `d`.
    rintro ⟨e, he, rfl⟩
    exact ⟨e, (h e).1 he, rfl⟩
  · -- A degree-`d` generator is bad by the reverse implication.
    rintro ⟨e, he, rfl⟩
    exact ⟨e, (h e).2 he, rfl⟩

/-- Five degrees suffice for the total Hilbert sum when `1 ≤ d ≤ 5`. -/
lemma sum_range_five_truncatedHilbert (s d : ℕ) (hs : 1 ≤ s)
    (hd : 1 ≤ d) (hd5 : d ≤ 5) :
    (∑ r ∈ Finset.range 5, truncatedHilbert s d r) = (s + d - 1).choose s := by
  -- The hockey-stick formula identifies the sum through degree `d-1`.
  have hmc := Paper30.monoCount_eq_choose s d hs hd
  -- Replace the binomial by the finite monomial count.
  rw [← hmc]
  -- Truncate the five-term sum at `d`, using vanishing above it.
  calc
    (∑ r ∈ Finset.range 5, truncatedHilbert s d r) =
        ∑ r ∈ Finset.range d, truncatedHilbert s d r := by
      -- `range d` is contained in `range 5`; all additional terms vanish.
      symm
      apply Finset.sum_subset (fun x hx => Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hx) hd5))
      intro x hx5 hxd
      -- Membership contradictions give `d ≤ x`.
      have hdx : d ≤ x := by simpa only [Finset.mem_range, not_lt] using hxd
      simp [truncatedHilbert, Nat.not_lt.mpr hdx]
    -- Every remaining term is the monomial count.
    _ = ∑ r ∈ Finset.range d, Paper30.monoDeg s r := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [truncatedHilbert, Finset.mem_range.1 hr]
    -- This is the definition of `monoCount`.
    _ = Paper30.monoCount s d := rfl

/-- Combinatorial data identifying one EF cover quotient with `(Y)^d`. -/
structure EFCoverModel (S : NS) (s d w : ℕ) : Prop where
  /-- The left primitives are the concentrated generators `{m} ∪ X₁`. -/
  concentrated : Paper30.A S = firstLevelPrims S
  /-- The semigroup has depth four, so degrees `0,…,4` cover all survivors. -/
  hq : S.q = 4
  /-- The cover variables have cardinality `s`. -/
  variable_card : Fintype.card {b // b ∈ Paper30.B S} = s
  /-- Lifted bad exponents are precisely monomials of degree at least `d`. -/
  badExp_iff : ∀ e, Paper30.badExp S w e ↔ d ≤ Finsupp.degree e
  /-- The band survivors have the truncated-polynomial Hilbert function. -/
  survivor_card : ∀ r,
    (Depth5Gen.bandSurv S (Paper30.A S) w r).card = truncatedHilbert s d r

/-- A collision-free EF cover gives an actual algebra isomorphism with `(Y)^d`. -/
theorem ef_cover_iso (K : Type*) [Field K] {S : NS} {s d w : ℕ}
    (h : EFCoverModel S s d w) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (hd : 1 ≤ d) (hd5 : d ≤ 5) :
    Nonempty ((Paper30.Qw K S w) ≃ₐ[K]
      (MvPolynomial (Fin s) K ⧸ Paper30.Jpow K s d)) := by
  -- Identify the lifted ideal with the variable-ideal power.
  have hJw : Paper30.Jw K S w = jpowOn K {b // b ∈ Paper30.B S} d :=
    Jw_eq_jpowOn_of_badExp K S w d h.badExp_iff
  -- Compute the cardinality of the variable type from the supplied equivalence.
  have hcard : Fintype.card {b // b ∈ Paper30.B S} = s := h.variable_card
  -- Positivity transfers to that cardinality.
  have hspos : 1 ≤ Fintype.card {b // b ∈ Paper30.B S} := by omega
  -- Compute the total length of the lifted polynomial quotient.
  have hell : Paper30.ellPoly (Paper30.Jw K S w) = (s + d - 1).choose s := by
    rw [hJw, ellPoly_jpowOn K _ d hspos hd, hcard]
  -- Compute the total dimension of the band quotient from its canonical basis.
  have hQ : Module.finrank K (Paper30.Qw K S w) = (s + d - 1).choose s := by
    -- First use the survivor-basis dimension formula.
    rw [Paper30.finrank_Qw_eq_sum_bandSurv K S w hw, h.hq]
    -- The depth-four range is exactly `range 5`.
    norm_num only [Nat.reduceAdd]
    -- Replace each survivor count by its truncated Hilbert value.
    simp_rw [h.survivor_card]
    -- Apply the finite total Hilbert sum.
    exact sum_range_five_truncatedHilbert s d hs hd hd5
  -- Equal dimensions make the collision defect zero.
  have hδ : Paper30.delta K S w = 0 := by
    unfold Paper30.delta
    rw [hell, hQ]
    simp
  -- The general cover theorem now supplies an algebra isomorphism.
  obtain ⟨eCover⟩ := Paper30.delta_eq_zero_iso K S w hw hδ
  -- Quotient by equal ideals, then rename the variables to `Fin s`.
  let eIdeal := Ideal.quotientEquivAlgOfEq K hJw
  let eVar := (Fintype.equivFin {b // b ∈ Paper30.B S}).trans (finCongr h.variable_card)
  let eRename := renameJpowQuotient K eVar d
  -- Compose the three algebra equivalences in the required direction.
  exact ⟨eCover.symm.trans (eIdeal.trans eRename)⟩

/-- **Paper 17, `prop:efquotients`**: `Q₁` is the degree-two truncation and
all `Q_w`, `w≥2`, are the degree-four truncation, given the explicit EF
bad-exponent and survivor-cardinality models. -/
theorem prop_efquotients (K : Type*) [Field K] {S : NS} {s : ℕ}
    (h1 : EFCoverModel S s 2 1)
    (hhigh : ∀ w, 2 ≤ w → EFCoverModel S s 4 w) (hs : 1 ≤ s) :
    Nonempty ((Paper30.Qw K S 1) ≃ₐ[K]
      (MvPolynomial (Fin s) K ⧸ Paper30.Jpow K s 2)) ∧
    ∀ w, 2 ≤ w → Nonempty ((Paper30.Qw K S w) ≃ₐ[K]
      (MvPolynomial (Fin s) K ⧸ Paper30.Jpow K s 4)) := by
  -- The `w=1,d=2` cover uses the general theorem with trivial bounds on `d`.
  refine ⟨ef_cover_iso K h1 (by norm_num) hs (by norm_num) (by norm_num), ?_⟩
  -- Each `w≥2,d=4` instance has the same general collision-free proof.
  intro w hw
  exact ef_cover_iso K (hhigh w hw) (by omega) hs (by norm_num) (by norm_num)


universe u

/-- A finite-rank minimal free resolution of `K[Y]/(Y)^d` over `K[Y]`.
The grading shifts are intentionally suppressed: `β p` records only the total
number of degree-one generators in homological degree `p`. -/
structure MinimalFreeResolution (K : Type u) [Field K] (s d : ℕ) (β : ℕ → ℕ) where
  /-- The free modules in each homological degree. -/
  module : ℕ → Type u
  /-- Additive structure on each free module. -/
  [addGroup : ∀ p, AddCommGroup (module p)]
  /-- Polynomial-module structure on each free module. -/
  [modulePoly : ∀ p, Module (MvPolynomial (Fin s) K) (module p)]
  /-- A basis of cardinality `β p` in each homological degree. -/
  basis : ∀ p, Module.Basis (Fin (β p)) (MvPolynomial (Fin s) K) (module p)
  /-- The differential `M_{p+1} → M_p`. -/
  differential : ∀ p, module (p + 1) →ₗ[MvPolynomial (Fin s) K] module p
  /-- The augmentation onto the truncated polynomial quotient. -/
  augmentation : module 0 →ₗ[MvPolynomial (Fin s) K]
    (MvPolynomial (Fin s) K ⧸ Paper30.Jpow K s d)
  /-- Composition of consecutive differentials is zero. -/
  chain : ∀ p, (differential p).comp (differential (p + 1)) = 0
  /-- Exactness at the augmentation. -/
  exact_zero : LinearMap.ker augmentation = LinearMap.range (differential 0)
  /-- Exactness in every positive homological degree. -/
  exact_succ : ∀ p, 1 ≤ p →
    LinearMap.ker (differential p) = LinearMap.range (differential (p + 1))
  /-- The augmentation is surjective. -/
  augmentation_surjective : Function.Surjective augmentation
  /-- Minimality: every differential lands in the span of variable multiples. -/
  minimal : ∀ p x, differential p x ∈ Submodule.span (MvPolynomial (Fin s) K)
    {y : module p | ∃ (i : Fin s) (z : module p),
      (MvPolynomial.X i : MvPolynomial (Fin s) K) • z = y}

/-- `β` is the rank sequence of an explicit minimal free resolution. -/
def HasMinimalFreeResolution (K : Type u) [Field K] (s d : ℕ) (β : ℕ → ℕ) : Prop :=
  Nonempty (MinimalFreeResolution K s d β)

/-- The total Eliahou--Kervaire rank formula for `(Y)^d`. -/
def EFBettiFormula (s d : ℕ) (β : ℕ → ℕ) : Prop :=
  β 0 = 1 ∧ ∀ p, 1 ≤ p → p ≤ s →
    β p = ∑ i ∈ Finset.Icc 1 s,
      (i + d - 2).choose (d - 1) * (i - 1).choose (p - 1)

/-- Explicit recalled Eliahou--Kervaire input for powers of the variable ideal.
It is a theorem hypothesis, never an axiom or a definition of Betti numbers. -/
def EliahouKervaireForPowers (K : Type u) [Field K] : Prop :=
  ∀ (s d : ℕ) (β : ℕ → ℕ), 1 ≤ d →
    HasMinimalFreeResolution K s d β → EFBettiFormula s d β

/-- General resolution-rank consequence of the Eliahou--Kervaire input. -/
theorem efbetti_of_eliahouKervaire (K : Type u) [Field K]
    (hEK : EliahouKervaireForPowers K) {s d : ℕ} {β : ℕ → ℕ}
    (hd : 1 ≤ d) (hres : HasMinimalFreeResolution K s d β) : EFBettiFormula s d β := by
  -- Instantiate the explicit recalled theorem at this positive truncation degree.
  exact hEK s d β hd hres

/-- **Paper 17, `prop:efbetti`**, with Betti ranks represented by explicit
minimal free resolutions and with the Eliahou--Kervaire theorem as an input. -/
theorem prop_efbetti (K : Type u) [Field K]
    (hEK : EliahouKervaireForPowers K) {s : ℕ} {β1 βhigh : ℕ → ℕ}
    (hres1 : HasMinimalFreeResolution K s 2 β1)
    (hreshigh : HasMinimalFreeResolution K s 4 βhigh) :
    (βhigh 0 = 1 ∧ ∀ p, 1 ≤ p → p ≤ s →
      βhigh p = ∑ i ∈ Finset.Icc 1 s, (i + 2).choose 3 * (i - 1).choose (p - 1)) ∧
    (β1 0 = 1 ∧ ∀ p, 1 ≤ p → p ≤ s →
      β1 p = ∑ i ∈ Finset.Icc 1 s, i * (i - 1).choose (p - 1)) := by
  -- Obtain the general degree-four formula from the resolution.
  have h4 := efbetti_of_eliahouKervaire K hEK (by norm_num) hreshigh
  -- Obtain the general degree-two formula from the other resolution.
  have h2 := efbetti_of_eliahouKervaire K hEK (by norm_num) hres1
  -- Split the general formulas into their initial conditions and recursions.
  rcases h4 with ⟨h40, h4p⟩
  rcases h2 with ⟨h20, h2p⟩
  refine ⟨⟨h40, ?_⟩, ⟨h20, ?_⟩⟩
  · -- Normalize the degree-four binomial indices.
    intro p hp hps
    rw [h4p p hp hps]
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
  · -- At degree two, `C(i,1)=i` gives the paper's simplified coefficient.
    intro p hp hps
    rw [h2p p hp hps]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.choose_one_right]


/-- An integer lower-bound rule is valid when every realized semigroup satisfies
`B h β ≤ W₀(S)`. -/
def BettiLowerBoundRule (R : NS → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (B : (ℕ → ℕ) → (ℕ → ℕ) → ℤ) : Prop :=
  ∀ S h β, R S h β → B h β ≤ S.W0

/-- The precise non-improvement conclusion for the EF extremal value. -/
def NoBettiImprovement (R : NS → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (B : (ℕ → ℕ) → (ℕ → ℕ) → ℤ) (n : ℕ) : Prop :=
  ∀ S h β, R S h β → S.W0 = -(n.choose 3 : ℤ) → B h β ≤ -(n.choose 3 : ℤ)

/-- **Paper 17, `cor:nobetti`**: a universally valid Betti lower-bound rule
cannot improve `W₀ ≥ -C(n,3)` on any realized EF extremal witness. -/
theorem cor_nobetti {R : NS → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    {B : (ℕ → ℕ) → (ℕ → ℕ) → ℤ} {n : ℕ}
    (hvalid : BettiLowerBoundRule R B) : NoBettiImprovement R B n := by
  -- Introduce an arbitrary realized semigroup with the EF extremal value.
  intro S h β hreal hW
  -- Validity specializes to the same Hilbert and Betti data.
  have hb := hvalid S h β hreal
  -- Compare the lower bound with `W₀=-C(n,3)`.
  rw [hW] at hb
  exact hb

/-- The strict-improvement formulation of `cor:nobetti`. -/
theorem not_strict_betti_improvement {R : NS → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    {B : (ℕ → ℕ) → (ℕ → ℕ) → ℤ} {n : ℕ} {S : NS} {h β : ℕ → ℕ}
    (hvalid : BettiLowerBoundRule R B) (hreal : R S h β)
    (hW : S.W0 = -(n.choose 3 : ℤ)) : ¬ (-(n.choose 3 : ℤ) < B h β) := by
  -- The non-improvement corollary gives the reverse inequality.
  have hb := cor_nobetti (R := R) (B := B) (n := n) hvalid S h β hreal hW
  -- A strict improvement would contradict it.
  exact not_lt_of_ge hb

#print axioms NumericalSemigroup.Paper17EF.prop_eftype
#print axioms NumericalSemigroup.Paper17EF.lem_depth5bands
#print axioms NumericalSemigroup.Paper17EF.prop_efquotients
#print axioms NumericalSemigroup.Paper17EF.prop_efbetti
#print axioms NumericalSemigroup.Paper17EF.thm_nobetti
#print axioms NumericalSemigroup.Paper17EF.cor_nobetti

end Paper17EF
end NumericalSemigroup
