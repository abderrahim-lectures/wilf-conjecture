import NumericalSemigroup.AperyCertificate
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Paper 18: reusable combinatorial lemmas

This module contains the generator normal form and the Cauchy--Davenport
wrappers used by the level-set arguments.  All generated-semigroup membership
uses `AperyCertificate.InMonoid`, hence agrees with the existing `NS` API.
-/

namespace NumericalSemigroup.Paper18Combinatorics

open NumericalSemigroup.AperyCertificate
open scoped Pointwise

/-- The normal form in Paper 18, `lem:normalform`. -/
def GeneratorNormalForm (m y x : ℕ) : Prop :=
  ∃ t b k : ℕ, b ≤ t ∧ x = t * y + 2 * b + k * m

lemma generatorNormalForm_zero (m y : ℕ) : GeneratorNormalForm m y 0 := by
  refine ⟨0, 0, 0, le_rfl, ?_⟩
  simp

lemma generatorNormalForm_add {m y x z : ℕ}
    (hx : GeneratorNormalForm m y x) (hz : GeneratorNormalForm m y z) :
    GeneratorNormalForm m y (x + z) := by
  rcases hx with ⟨t, b, k, hb, rfl⟩
  rcases hz with ⟨t', b', k', hb', rfl⟩
  refine ⟨t + t', b + b', k + k', Nat.add_le_add hb hb', ?_⟩
  ring

/-- Closure under the three generators, with `v = y + 2` kept as an explicit
identity so that natural-number subtraction does not enter the ring proof. -/
lemma inMonoid_generatorNormalForm_aux {m y v x : ℕ} (hv : v = y + 2)
    (hx : InMonoid [m, y, v] x) : GeneratorNormalForm m y x := by
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact generatorNormalForm_zero m y
  | cons g l ih =>
      have hg : g ∈ [m, y, v] := hl g (by simp)
      have hl' : ∀ a ∈ l, a ∈ [m, y, v] := by
        intro a ha
        exact hl a (by simp [ha])
      have hrec : GeneratorNormalForm m y l.sum := ih hl'
      rcases hrec with ⟨t, b, k, hb, hsum⟩
      simp at hg
      rcases hg with rfl | rfl | rfl
      · refine ⟨t, b, k + 1, hb, ?_⟩
        simp only [List.sum_cons, hsum]
        ring
      · refine ⟨t + 1, b, k, by omega, ?_⟩
        simp only [List.sum_cons, hsum]
        ring
      · refine ⟨t + 1, b + 1, k, by omega, ?_⟩
        simp only [List.sum_cons, hsum]
        rw [hv]
        ring

/-- **Lemma `lem:normalform`**, for the existing finite-list generated monoid. -/
lemma inMonoid_generatorNormalForm {m d x : ℕ} (hm : 2 ≤ m)
    (hx : InMonoid [m, m + d - 2, m + d] x) :
    GeneratorNormalForm m (m + d - 2) x := by
  exact inMonoid_generatorNormalForm_aux (by omega) hx

/-- **Lemma `lem:normalform`**, phrased with `AddSubmonoid.closure`. -/
lemma mem_closure_generatorNormalForm {m d x : ℕ} (hm : 2 ≤ m)
    (hx : x ∈ AddSubmonoid.closure ({m, m + d - 2, m + d} : Set ℕ)) :
    GeneratorNormalForm m (m + d - 2) x := by
  rcases AddSubmonoid.exists_list_of_mem_closure hx with ⟨l, hl, hsum⟩
  apply inMonoid_generatorNormalForm (m := m) (d := d) hm
  refine ⟨l, ?_, hsum⟩
  intro g hg
  have hg' := hl g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg'
  simpa using hg'

/-- Cauchy--Davenport in `ZMod m`, with the smallest prime divisor made explicit. -/
lemma cauchyDavenport_zmod_minFac {m : ℕ} (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    {A B : Finset (ZMod m)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min m.minFac (A.card + B.card - 1) ≤ (A + B).card := by
  have h := cauchy_davenport_minOrder_add (α := ZMod m) hA hB
  rw [ZMod.minOrder hm0 hm1] at h
  rw [min_le_iff]
  rcases min_le_iff.mp h with h' | h'
  · left
    exact_mod_cast h'
  · right
    exact_mod_cast h'

/-- The level-cut form of the prime Cauchy--Davenport bound. -/
lemma card_levelCut_of_prime {p : ℕ} (hp : p.Prime)
    {A B C : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hsub : A + B ⊆ C) (hC : C.card < p) :
    A.card + B.card - 1 ≤ C.card := by
  have hcd := ZMod.cauchy_davenport hp hA hB
  have hle : (A + B).card ≤ C.card := Finset.card_le_card hsub
  by_cases h : p ≤ A.card + B.card - 1
  · have hp' : p ≤ (A + B).card := by
      simpa [min_eq_left h] using hcd
    omega
  · have h' : A.card + B.card - 1 ≤ p := by omega
    have hsum : A.card + B.card - 1 ≤ (A + B).card := by
      simpa [min_eq_right h'] using hcd
    omega

/-- **Corollary `cor:dichotomy`**, once the level-sumset inclusion is supplied. -/
lemma card_levelCut_dichotomy {m : ℕ} (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    {A B C : Finset (ZMod m)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hsub : A + B ⊆ C) :
    min (A.card + B.card - 1) m.minFac ≤ C.card := by
  have h := cauchyDavenport_zmod_minFac hm0 hm1 hA hB
  have h' : min (A.card + B.card - 1) m.minFac ≤ (A + B).card := by
    simpa [min_comm] using h
  exact h'.trans (Finset.card_le_card hsub)

end NumericalSemigroup.Paper18Combinatorics

namespace NumericalSemigroup.Paper18Truncation

open NumericalSemigroup.AperyCertificate

/-- The data for Paper 18's generated-then-truncated semigroup.  The generator
list is the finite list underlying `P₁ ∪ P₂`; the interval hypotheses on `P₁`
and `P₂` are needed for later profile calculations, but not for these
realisation facts. -/
structure GeneratorTruncation where
  m : ℕ
  ρ : ℕ
  q : ℕ
  c : ℕ
  gs : List ℕ
  hm : 2 ≤ m
  hρ : ρ < m
  hq : 2 ≤ q
  hc : c = q * m - ρ
  hgs : ∀ g ∈ gs, m ≤ g
  hmgen : m ∈ gs
  hgap : ¬ InMonoid gs (c - 1)

namespace GeneratorTruncation

variable (D : GeneratorTruncation)

lemma rho_le_q_mul : D.ρ ≤ D.q * D.m := by
  have hρ := D.hρ
  have hm := D.hm
  have h₂m : 2 * D.m ≤ D.q * D.m := Nat.mul_le_mul_right D.m D.hq
  omega

lemma conductor_add_rho : D.c + D.ρ = D.q * D.m := by
  have hc := D.hc
  have h := D.rho_le_q_mul
  omega

lemma mult_le_conductor : D.m ≤ D.c := by
  have hρ := D.hρ
  have hm := D.hm
  have h := D.conductor_add_rho
  have h₂m : 2 * D.m ≤ D.q * D.m := Nat.mul_le_mul_right D.m D.hq
  omega

lemma two_le_conductor : 2 ≤ D.c := by
  have hm := D.hm
  have h := D.mult_le_conductor
  omega

lemma conductor_pos : 0 < D.c := by
  have h := D.two_le_conductor
  omega

lemma gap_genCarrier : D.c - 1 ∉ genCarrier D.gs D.c := by
  intro h
  rcases h with h | h
  · exact D.hgap h
  · have hc := D.conductor_pos
    omega

/-- The numerical semigroup `(⟨gs⟩ ∩ [0,c)) ∪ [c,∞)`, definitionally the
existing `AperyCertificate.ofGenerators` construction. -/
def toNS : NumericalSemigroup.NS :=
  ofGenerators D.m (by have := D.hm; omega) D.hm D.gs D.hgs D.hmgen D.c
    D.two_le_conductor D.mult_le_conductor

lemma mem_toNS_iff (n : ℕ) : n ∈ D.toNS ↔ InMonoid D.gs n ∨ D.c ≤ n := Iff.rfl

lemma mem_toNS_iff_of_lt {n : ℕ} (hn : n < D.c) :
    n ∈ D.toNS ↔ InMonoid D.gs n := by
  rw [D.mem_toNS_iff]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

lemma toNS_mult : D.toNS.mult = D.m := by
  exact mult_ofGenerators D.m (by have := D.hm; omega) D.hm D.gs D.hgs D.hmgen D.c
    D.two_le_conductor D.mult_le_conductor

lemma toNS_conductor : D.toNS.conductor = D.c := by
  exact conductor_ofGenerators D.m (by have := D.hm; omega) D.hm D.gs D.hgs D.hmgen D.c
    D.two_le_conductor D.mult_le_conductor D.gap_genCarrier

lemma toNS_q : D.toNS.q = D.q := by
  unfold toNS
  rw [q_ofGenerators D.m (by have := D.hm; omega) D.hm D.gs D.hgs D.hmgen D.c
    D.two_le_conductor D.mult_le_conductor D.gap_genCarrier]
  apply Nat.div_eq_of_lt_le
  · have h := D.conductor_add_rho
    have hρ := D.hρ
    omega
  · have h := D.conductor_add_rho
    have hρ := D.hρ
    have hmul : (D.q + 1) * D.m = D.q * D.m + D.m := by ring
    rw [hmul]
    omega

lemma toNS_rho : D.toNS.rho = D.ρ := by
  unfold NumericalSemigroup.NS.rho
  rw [D.toNS_q, D.toNS_mult, D.toNS_conductor]
  have hc := D.hc
  have h := D.rho_le_q_mul
  omega

/-- The left part is exactly the generated part below `c`. -/
lemma mem_toNS_L {n : ℕ} : n ∈ D.toNS.L ↔ InMonoid D.gs n ∧ n < D.c := by
  rw [NumericalSemigroup.NS.mem_L, D.toNS_conductor]
  constructor
  · intro h
    exact ⟨(D.mem_toNS_iff_of_lt h.2).mp h.1, h.2⟩
  · intro h
    exact ⟨(D.mem_toNS_iff_of_lt h.2).mpr h.1, h.2⟩

/-- Primitivity below `c` is unchanged by adjoining the tail. -/
lemma isPrimitive_toNS_iff_of_lt {x : ℕ} (hx : x < D.c) :
    D.toNS.IsPrimitive x ↔
      InMonoid D.gs x ∧ 0 < x ∧
        ∀ y z : ℕ, InMonoid D.gs y → InMonoid D.gs z →
          0 < y → 0 < z → x ≠ y + z := by
  constructor
  · intro h
    refine ⟨(D.mem_toNS_iff_of_lt hx).mp h.1, h.2.1, ?_⟩
    intro y z hy hz hypos hzpos heq
    apply h.2.2 y z (Or.inl hy) (Or.inl hz) hypos hzpos
    exact heq
  · intro h
    refine ⟨(D.mem_toNS_iff_of_lt hx).mpr h.1, h.2.1, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hy' : y < D.c := by omega
    have hz' : z < D.c := by omega
    apply h.2.2 y z ((D.mem_toNS_iff_of_lt hy').mp hy)
      ((D.mem_toNS_iff_of_lt hz').mp hz) hypos hzpos
    exact heq

/-- The primitive elements below the conductor are exactly those of the
generated monoid below `c` (`P(S) ∩ L = P(T) ∩ [0,c)`). -/
lemma mem_toNS_Pleft {x : ℕ} :
    x ∈ D.toNS.Pleft ↔ x < D.c ∧
      InMonoid D.gs x ∧ 0 < x ∧
        ∀ y z : ℕ, InMonoid D.gs y → InMonoid D.gs z →
          0 < y → 0 < z → x ≠ y + z := by
  rw [NumericalSemigroup.NS.mem_Pleft, NumericalSemigroup.NS.mem_primitives,
    D.toNS_conductor]
  constructor
  · intro h
    exact ⟨h.2, (D.isPrimitive_toNS_iff_of_lt h.2).mp h.1⟩
  · intro h
    exact ⟨(D.isPrimitive_toNS_iff_of_lt h.1).mpr h.2, h.1⟩

end GeneratorTruncation
end NumericalSemigroup.Paper18Truncation

#print axioms NumericalSemigroup.Paper18Combinatorics.inMonoid_generatorNormalForm
#print axioms NumericalSemigroup.Paper18Combinatorics.mem_closure_generatorNormalForm
#print axioms NumericalSemigroup.Paper18Combinatorics.card_levelCut_of_prime
#print axioms NumericalSemigroup.Paper18Combinatorics.card_levelCut_dichotomy
#print axioms NumericalSemigroup.Paper18Truncation.GeneratorTruncation.toNS_q
#print axioms NumericalSemigroup.Paper18Truncation.GeneratorTruncation.toNS_rho
#print axioms NumericalSemigroup.Paper18Truncation.GeneratorTruncation.mem_toNS_L
#print axioms NumericalSemigroup.Paper18Truncation.GeneratorTruncation.mem_toNS_Pleft
