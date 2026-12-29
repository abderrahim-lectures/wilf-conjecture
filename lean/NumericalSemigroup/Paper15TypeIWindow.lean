import NumericalSemigroup.Paper15TypeIGreedy
/-!
# Paper 15: `lem:triplewindow` and `lem:assemble`

The three possible level-four triple types are bounded respectively by the
proved greedy `N_{Δ³}`, the `Δ²V` interval bound, and the `ΔV²` prefix bound.
A separate empty-set proof covers the remaining `V³` type.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper15.TypeI

/-- Data for the full triple-window bound. -/
structure TripleWindowModel (k τ ρ S : ℕ) where
  C : PrefixChoice k τ S
  packing : PackingModel ρ C
  Δ : Finset ℤ
  V : Finset ℤ
  small_budget : (smallPairsZ Δ (τ : ℤ)).card ≤ S
  positive : ∀ d ∈ Δ, 1 ≤ d
  V_lower : ∀ v ∈ V, -(ρ : ℤ) ≤ v
  rho_lt_T0 : (ρ : ℤ) < T0Z (τ : ℤ)

namespace TripleWindowModel

variable {k τ ρ S : ℕ} (M : TripleWindowModel k τ ρ S)

/-- Natural greedy values viewed injectively as integers. -/
def packingValuesZ : Finset ℤ :=
  M.packing.Z.image (fun z => (M.packing.value z : ℤ))

lemma packingValuesZ_card : M.packingValuesZ.card = (M.packing.Z.image M.packing.value).card := by
  unfold packingValuesZ
  change (M.packing.Z.image ((fun x : ℕ => (x : ℤ)) ∘ M.packing.value)).card = _
  rw [← Finset.image_image]
  apply Finset.card_image_of_injective
  intro a b hab
  change (a : ℤ) = (b : ℤ) at hab
  exact_mod_cast hab

/-- All candidate distinct level-four triple sums from `B = Δ ⊔ V`. -/
def N3set : Finset ℤ :=
  M.packingValuesZ ∪ deltaTwoV M.Δ M.V (τ : ℤ) ∪ deltaVV M.Δ M.V ρ

/-- `N₃`, the number of distinct level-four triple sums. -/
def N3 : ℕ := M.N3set.card

/-- `lem:triplewindow`. -/
theorem lem_triplewindow :
    M.N3 ≤ NDelta3 k τ ρ S + M.V.card * min M.Δ.sym2.card (S + ρ) +
      M.V.sym2.card * min (hmax S) (ρ - 1) := by
  have h1 : M.packingValuesZ.card ≤ NDelta3 k τ ρ S := by
    rw [packingValuesZ_card]
    exact M.packing.le_NDelta3
  have h2 := deltaTwoV_card_uniform M.small_budget M.V_lower
  have h3 := deltaVV_card_uniform M.positive M.V_lower M.rho_lt_T0 M.small_budget
  unfold N3 N3set
  calc
    (M.packingValuesZ ∪ deltaTwoV M.Δ M.V (τ : ℤ) ∪ deltaVV M.Δ M.V ρ).card ≤
        (M.packingValuesZ ∪ deltaTwoV M.Δ M.V (τ : ℤ)).card +
          (deltaVV M.Δ M.V ρ).card := Finset.card_union_le _ _
    _ ≤ M.packingValuesZ.card + (deltaTwoV M.Δ M.V (τ : ℤ)).card +
          (deltaVV M.Δ M.V ρ).card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ NDelta3 k τ ρ S + M.V.card * min M.Δ.sym2.card (S + ρ) +
          M.V.sym2.card * min (hmax S) (ρ - 1) := by omega

end TripleWindowModel

/-- Data for `lem:assemble`: the top decomposable count splits by minimal
representation length, and the length-three part is bounded by `N₃`. -/
structure AssemblyModel (k τ ρ S : ℕ) where
  window : TripleWindowModel k τ ρ S
  A4 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  partition : A4 = b2 + b3 + b4
  b3_le_N3 : b3 ≤ window.N3

namespace AssemblyModel

variable {k τ ρ S : ℕ} (M : AssemblyModel k τ ρ S)

/-- `lem:assemble`. -/
theorem lem_assemble :
    M.A4 ≤ NDelta3 k τ ρ S + M.window.V.card * min M.window.Δ.sym2.card (S + ρ) +
      M.window.V.sym2.card * min (hmax S) (ρ - 1) + M.b2 + M.b4 := by
  have ht := M.window.lem_triplewindow
  have hb := M.b3_le_N3
  rw [M.partition]
  omega

end AssemblyModel

/-! ### The excluded `V³` type -/

def tripleSumZ (z : Sym ℤ 3) : ℤ := (z : Multiset ℤ).sum

lemma multiset_card_mul_le_sum_int (a : ℤ) (m : Multiset ℤ)
    (h : ∀ x ∈ m, a ≤ x) : (m.card : ℤ) * a ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      have hx : a ≤ x := h x (by simp)
      have hs : ∀ y ∈ s, a ≤ y := by
        intro y hy
        exact h y (by simp [hy])
      have hi := ih hs
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      calc
        ((s.card : ℤ) + 1) * a = (s.card : ℤ) * a + a := by ring
        _ ≤ s.sum + x := add_le_add hi hx
        _ = x + s.sum := by ring

lemma tripleSumZ_lower {V : Finset ℤ} {a : ℤ} {z : Sym ℤ 3}
    (hz : z ∈ V.sym 3) (hV : ∀ v ∈ V, a ≤ v) : 3 * a ≤ tripleSumZ z := by
  have hzmem : ∀ x ∈ (z : Multiset ℤ), a ≤ x := by
    intro x hx
    exact hV x (Finset.mem_sym_iff.mp hz x hx)
  have hcard : (z : Multiset ℤ).card = 3 := z.2
  have h := multiset_card_mul_le_sum_int a (z : Multiset ℤ) hzmem
  rw [hcard] at h
  simpa [tripleSumZ] using h

/-- `V³` candidates below the top of level four. -/
def v3Values (V : Finset ℤ) (m : ℕ) (ρ : ℕ) : Finset ℤ :=
  ((V.sym 3).filter (fun z => 6 * (m : ℤ) + tripleSumZ z < 5 * (m : ℤ) - ρ)).image
    (fun z => 6 * (m : ℤ) + tripleSumZ z)

/-- If `2ρ < m`, no `V³` candidate is in level four. -/
lemma v3Values_empty {V : Finset ℤ} {m ρ : ℕ}
    (hV : ∀ v ∈ V, -(ρ : ℤ) ≤ v) (hbig : 2 * (ρ : ℤ) < m) :
    v3Values V m ρ = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hne
  obtain ⟨x, hx⟩ := hne
  rw [v3Values, Finset.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzlt := (Finset.mem_filter.mp hz).2
  have hlow := tripleSumZ_lower (Finset.mem_filter.mp hz).1 hV
  omega

end Paper15.TypeI
end NumericalSemigroup
