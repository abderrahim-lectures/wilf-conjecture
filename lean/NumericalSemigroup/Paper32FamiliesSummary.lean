import NumericalSemigroup.Paper32FamiliesE3

namespace NumericalSemigroup
namespace Paper32Families

open Classical
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Semigroup form of `thm:loop-star`: for a numerical semigroup `S` whose Kunz
vector is the loop-star vector `kLoop m c` (with `m ≥ 4` even, `c ≥ 1`), the
Eliahou graph has the loop-star edge set, `e = |X ∩ D| = m/2`, `vm = 2` and
margin zero. -/
theorem thm_loop_star_semigroup (S : NS) (m c : ℕ)
    (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c)
    (hmult : S.mult = m) (hk : kw S = kLoop m c) :
    S.embeddingDim = m / 2 ∧ (XcapD S).card = m / 2 ∧
    vm S = 2 ∧ margin S = 0 ∧ KEdges S = loopStarEdges m := by
  have hE := kEdgeSet_kLoop m c hm heven hc
  have hEd : KEdges S = loopStarEdges m := by
    unfold KEdges
    rw [hmult, hk, hE]
  have hvmK : Kvm S = 2 := by
    unfold Kvm
    rw [hEd, ← hE]
    exact kMatchingNum_kLoop m c hm heven hc
  have hvm : vm S = 2 := by
    rw [← Kvm_eq_vm]
    exact hvmK
  have hTarg : KTargets S = loopStarTargets m := by
    unfold KTargets
    rw [hmult, hk, kTargets_kLoop m c hm heven hc]
  have hcard : (XcapD S).card = m / 2 := by
    rw [card_XcapD_eq_card_KTargets, hTarg, card_loopStarTargets m hm heven]
  have hm2 : m = 2 * (m / 2) := by omega
  have he : S.embeddingDim = m / 2 := by
    rw [embeddingDim_eq_mult_sub_card_XcapD, hmult, hcard]
    omega
  have hmarg : margin S = 0 := by
    unfold margin
    rw [he, hvm, hcard]
    ring
  exact ⟨he, hcard, hvm, hmarg, hEd⟩

end Paper32Families

namespace Paper32

/-- `lem:scalar-lift`: scalar lifting of a valid special Kunz vector with no
carry-tight pair preserves validity, the Kunz graph, the target set, `e`, the
matching number and the margin. -/
theorem lem_scalar_lift (m q c : ℕ) (k : ℕ → ℕ)
    (hk : Paper32Families.IsValidSpecialKunz m q k)
    (hno : Paper32Families.NoCarryTight m k) (hc : 1 ≤ c) :
    Paper32Families.IsValidSpecialKunz m (c * q) (fun i => c * k i) ∧
    Paper32Families.kEdgeSet m (fun i => c * k i) = Paper32Families.kEdgeSet m k ∧
    Paper32Families.kTargets m (fun i => c * k i) = Paper32Families.kTargets m k ∧
    Paper32Families.kE m (fun i => c * k i) = Paper32Families.kE m k ∧
    Paper32Families.kMatchingNum m (fun i => c * k i) =
      Paper32Families.kMatchingNum m k ∧
    Paper32Families.kMargin m (fun i => c * k i) = Paper32Families.kMargin m k :=
  Paper32Families.scalar_lift m q c k hk hno hc

/-- `thm:loop-star` alias in the `NumericalSemigroup.Paper32` namespace. -/
theorem thm_loop_star (m c : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) (hc : 1 ≤ c) :
    Paper32Families.IsValidSpecialKunz m (3 * c) (Paper32Families.kLoop m c) ∧
    Paper32Families.kEdgeSet m (Paper32Families.kLoop m c) =
      Paper32Families.loopStarEdges m ∧
    Paper32Families.kVertices m (Paper32Families.kLoop m c) =
      insert 1 (Paper32Families.evenLeaves m) ∧
    (Paper32Families.kTargets m (Paper32Families.kLoop m c)).card = m / 2 ∧
    Paper32Families.kE m (Paper32Families.kLoop m c) = m / 2 ∧
    Paper32Families.kMatchingNum m (Paper32Families.kLoop m c) = 2 ∧
    Paper32Families.kMargin m (Paper32Families.kLoop m c) = 0 :=
  Paper32Families.thm_loop_star m c hm heven hc

/-- `thm:e3-family` alias in the `NumericalSemigroup.Paper32` namespace. -/
theorem thm_e3_family (t : ℕ) (ht : 2 ≤ t) :
    let S := Paper32Families.e3NS t ht
    (∀ n, n ∈ S ↔ AperyCertificate.InMonoid (Paper32Families.e3Gens t) n) ∧
    S.rho = 0 ∧ S.q = 2 * t - 1 ∧ S.embeddingDim = 3 ∧
    (Paper32Families.XcapD S).card = 3 * t - 3 ∧
    Paper32Families.vm S = 2 * t - 2 ∧
    S.embeddingDim * Paper32Families.vm S =
      2 * (Paper32Families.XcapD S).card ∧
    S.W = ((3 * t * (t - 1) / 2 : ℕ) : ℤ) :=
  Paper32Families.thm_e3_family t ht

end Paper32
end NumericalSemigroup
