import NumericalSemigroup.Paper16HeightLabel
import NumericalSemigroup.Paper16Sec6
import NumericalSemigroup.Paper16GraphLabels
import NumericalSemigroup.Paper16GraphBounds
import NumericalSemigroup.Paper16FamilyLabels2
import NumericalSemigroup.Paper16DepthTwoLabels
import NumericalSemigroup.Paper16MomentLabels
import NumericalSemigroup.Paper16Vertices
import NumericalSemigroup.Paper16MuBoundLabel
import NumericalSemigroup.Paper16M6Depth3
import NumericalSemigroup.Paper16M6Q3Counterexample
import NumericalSemigroup.Paper16M6Nonmonotone
import NumericalSemigroup.Paper16M7Realisability
import NumericalSemigroup.Paper16M7MobiusSequence
import NumericalSemigroup.Paper16M7Unbounded
import NumericalSemigroup.Paper16M7CycleRankRefuted

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Straightforward aliases and wrapper declarations -/

/-- **Paper 16, `lem:zeta0`** for a finite poset. -/
theorem lem_zeta0 (P : Type*) [Fintype P] [PartialOrder P] :
    (∑ x : P, ∑ y : P, if x ≤ y then muP (P := P) x y else 0) =
      1 + muHat (P := P) ∧
    (1 + muHat (P := P)) = zetaPolyZero (P := P) :=
  MobiusCore.lem_zeta0 (P := P)

/-- **Paper 16, `lem:gapmaj`**, zero-based form. -/
theorem lem_gapmaj (S : NS) (i : Fin S.genus) :
    S.gapAt i ≤ 2 * i.val + 1 :=
  S.gapAt_le_two_mul_add_one i

/-- **Paper 16, `cor:tau3sign`**. -/
theorem cor_tau3sign (S : NS) :
    _root_.Paper16.Moments.tau S.gapMomentSequence 3 ≤ 0 ∧
      ((S.mult - 1).choose 2 : ℤ) ≤
        -(_root_.Paper16.Moments.tau S.gapMomentSequence 3) :=
  S.tau_three_nonpos_and_choose_le

/-- **Paper 16, `lem:tau3zero`**. -/
theorem lem_tau3zero (S : NS) :
    _root_.Paper16.Moments.tau S.gapMomentSequence 3 = 0 ↔ S.mult = 2 :=
  S.tau_three_eq_zero_iff_mult_eq_two

/-- **Paper 16, `lem:convex4`**. -/
theorem lem_convex4 (g : ℕ) :
    StrictConvexOn ℝ Set.univ (@_root_.Paper16.Moments.T4 g) :=
  _root_.Paper16.Moments.strictConvexOn_T4

/-- **Paper 16, `lem:concave5`**. -/
theorem lem_concave5 (g : ℕ) :
    StrictConcaveOn ℝ (_root_.Paper16.Moments.gapPolytope g)
      (@_root_.Paper16.Moments.T5 g) :=
  _root_.Paper16.Moments.strictConcaveOn_T5

/-- **Paper 16, `lem:vertices`** (extreme points equal vertex sequences). -/
theorem lem_vertices (g : ℕ) :
    (_root_.Paper16.Moments.gapPolytope g).extremePoints ℝ =
      {v | _root_.Paper16.Moments.IsVertexSequence v} :=
  _root_.Paper16.Moments.gapPolytope_extremePoints_eq_vertexSequences g

/-- **Paper 16, `thm:q3param`**. -/
theorem thm_q3param {m ρ : ℕ} (hm : 3 ≤ m) (hρ : ρ ≤ m - 2) :
    (∀ S : NS, S.mult = m → S.q = 3 → S.rho = ρ →
      Depth3.Q3Conditions m ρ (Paper30Census.codeK S)) ∧
    (∀ k : List ℕ, ∀ hk : Depth3.Q3Conditions m ρ k,
      let hk' := Depth3.Q3Conditions.isKunzList hm hρ hk
      let T := Paper30Census.nsOfCode m k hk'
      T.mult = m ∧ T.q = 3 ∧ T.rho = ρ ∧ Paper30Census.codeK T = k) :=
  Depth3.thm_q3param hm hρ

/-- **Paper 16, `cor:q3suffix`**. -/
theorem cor_q3suffix {m ρ : ℕ} {k k' : List ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (h : Depth3.Q3Conditions m ρ k)
    (hlen : k'.length = m - 1)
    (hprefix : ∀ r, 1 ≤ r → r ≤ m - 1 - ρ →
      Depth3.Kfun k' r = Depth3.Kfun k r)
    (hsuffix : ∀ r, m - 1 - ρ < r → r < m →
      1 ≤ Depth3.Kfun k' r ∧ Depth3.Kfun k' r ≤ 2) :
    Depth3.Q3Conditions m ρ k' :=
  Depth3.cor_q3suffix hm hρ h hlen hprefix hsuffix

/-- **Paper 16, `cor:q3Lbound`** (proved inequalities; attainment noted
separately). -/
theorem cor_q3Lbound (S : NS) {m ρ : ℕ}
    (hm : 3 ≤ m) (hρ : ρ ≤ m - 2)
    (hmul : S.mult = m) (hq : S.q = 3) (hrho : S.rho = ρ) :
    3 ≤ S.L.card ∧
    S.L.card ≤ m + 1 + (m - 2 - ρ) / 2 ∧
    m + 1 + (m - 2 - ρ) / 2 ≤ (3 * m) / 2 :=
  Depth3.q3_Lbounds S hm hρ hmul hq hrho

/-- The depth-three profile predicate with `b_3 = |P_3|`. -/
def IsQ3Profile (m ρ a1 a2 b3 : ℕ) : Prop :=
  ∃ S : NS, S.mult = m ∧ S.q = 3 ∧ S.rho = ρ ∧
    (S.Xlevel 1).card = a1 ∧ (S.Xlevel 2).card = a2 ∧ S.p 3 = b3

/-- **Refutation of `thm:q3profile` and `cor:q3rho` as printed** using the
`m = 3, rho = 1` vector `(3,1)` (profile `(0,1,0)`, since the top Apéry
element `10` is decomposable as `5+5`). -/
theorem thm_q3profile_refuted :
    IsQ3Profile 3 1 0 1 0 ∧
      ¬ (0 + 1 + 0 = 3 - 1 ∧ 1 ≤ 0 ∧ 0 ≤ (3 - 2) / 2) := by
  refine ⟨?_, ?_⟩
  · refine ⟨Depth3.counterS, Depth3.counter_mult, Depth3.counter_q,
      Depth3.counter_rho, ?_, ?_, Depth3.counter_p_three⟩
    · rw [Depth3.counter_Xlevel_one]; simp
    · rw [Depth3.counter_Xlevel_two]; simp
  · norm_num

/-- **Paper 16, `prop:n2W0`** (recalled). -/
theorem prop_n2W0_alias (S : NS) (hq : 2 ≤ S.q) (hL : S.Pleft.card = 2) :
    0 ≤ S.W0 :=
  prop_n2W0 S hq hL

/-- **Paper 16, `conj:nearmisssign`** (stated as a proposition). -/
def conj_nearmisssign : Prop :=
  ∀ S : NS, S.W0 ≤ 0 → 0 ≤ muHat (P := QType S)

/-! ## Unitary-extension wrappers -/

theorem thm_constantterm (S : NS) :
    Unitary.reducedMu S = -∑ w ∈ S.apery, muS S w ∧
    (Unitary.reducedMu S : ℚ) =
      -Unitary.constantTerm
        (((Unitary.hilbertSeries S)⁻¹ : ℚ⟦X⟧) *
          Unitary.aperyInversePolynomial S) :=
  Unitary.thm_constantterm S

theorem thm_unitaryseries (S T : NS) (x : ℕ) (hx : x ∉ S)
    (hT : T.carrier = Unitary.adjoinCarrier S x) :
    Unitary.hilbertSeries T = Unitary.hilbertSeries S + PowerSeries.X ^ x ∧
    (Unitary.hilbertSeries T)⁻¹ =
      (Unitary.hilbertSeries S)⁻¹ *
        (1 + PowerSeries.X ^ x * (Unitary.hilbertSeries S)⁻¹)⁻¹ ∧
    (Unitary.hilbertSeries T)⁻¹ =
      ∑' k : ℕ, PowerSeries.C ((-1 : ℚ) ^ k) * PowerSeries.X ^ (k * x) *
        ((Unitary.hilbertSeries S)⁻¹) ^ (k + 1) :=
  Unitary.thm_unitaryseries S T x hx hT

theorem cor_unitarymobius_coeff (S T : NS) (x : ℕ) (hx : x ∉ S)
    (hT : T.carrier = Unitary.adjoinCarrier S x) (y : ℕ) :
    (muS T y : ℚ) =
      ∑' k : ℕ, (-1 : ℚ) ^ k *
        Unitary.shiftedCoeff (((Unitary.hilbertSeries S)⁻¹) ^ (k + 1))
          (k * x) y :=
  Unitary.cor_unitarymobius_coeff S T x hx hT y

theorem cor_unitarymobius_new_gap (S T : NS) (x : ℕ) (hx : x ∉ S)
    (hT : T.carrier = Unitary.adjoinCarrier S x) : muS T x = -1 :=
  Unitary.cor_unitarymobius_new_gap S T x hx hT

/-- **Paper 16, `prop:nonmonotone`**. -/
theorem prop_nonmonotone :
    ∃ S T : NS, ∃ x : ℕ, Unitary.IsUnitaryGap S x ∧
      T.carrier = Unitary.adjoinCarrier S x ∧
      S.W0 + (Unitary.reducedMu S : ℤ) = 1 ∧
      T.W0 + (Unitary.reducedMu T : ℤ) = 0 ∧
      T.W0 + (Unitary.reducedMu T : ℤ) < S.W0 + (Unitary.reducedMu S : ℤ) :=
  Unitary.prop_nonmonotone

/-- Partial form of `prop:momentfalse`: the sign claims `tau_4 <= 0` and
`tau_5 > 0` fail. -/
theorem prop_momentfalse_tau45 :
    ¬ (∀ S : NS, _root_.Paper16.Moments.tau S.gapMomentSequence 4 ≤ 0) ∧
    ¬ (∀ S : NS, 0 < _root_.Paper16.Moments.tau S.gapMomentSequence 5) := by
  constructor
  · intro h
    have hS := h NS.S6
    have hval := NS.tau_four_S6
    rw [hval] at hS
    norm_num at hS
  · intro h
    have hS := h NS.S25
    have hval := NS.tau_five_S25
    rw [hval] at hS
    norm_num at hS

/-- Partial form of `thm:unboundedmu`: the sequence `a` has the stated
generating identity, recurrence and is unbounded in both signs (the
identification with the semigroup Möbius series is not included here). -/
theorem thm_unboundedmu_sequence :
    (1 - PowerSeries.X + PowerSeries.X ^ 3) * _root_.Paper16.A =
        (1 - PowerSeries.X : PowerSeries ℤ) ∧
    (_root_.Paper16.a 0 = 1 ∧ _root_.Paper16.a 1 = 0 ∧
      _root_.Paper16.a 2 = 0 ∧ _root_.Paper16.a 3 = -1 ∧
      ∀ n ≥ 4, _root_.Paper16.a n = _root_.Paper16.a (n - 1) -
        _root_.Paper16.a (n - 3)) ∧
    (∀ B : ℤ, ∃ n, B < _root_.Paper16.a n) ∧
    (∀ B : ℤ, ∃ n, _root_.Paper16.a n < B) := by
  refine ⟨_root_.Paper16.generating_mobius, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro n hn
    exact _root_.Paper16.a_sub (by omega)
  · exact _root_.Paper16.unbounded_both_signs

end

end Paper16
end NumericalSemigroup
