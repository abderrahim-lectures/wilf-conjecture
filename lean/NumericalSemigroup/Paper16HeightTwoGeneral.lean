import NumericalSemigroup.Paper16MobiusCore

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- Every strict predecessor of a nonminimal element is minimal. -/
def PredecessorsMinimal (P : Type*) [PartialOrder P] : Prop :=
  ∀ {a x : P}, a < x → ¬ IsMin x → IsMin a

section
variable {P : Type*} [PartialOrder P] [Fintype P]

lemma muP_cov_of_isCover {x y : P} (h : IsCover x y) : muP x y = -1 := by
  classical
  have hne : x ≠ y := ne_of_lt h.1
  rw [muP_eq_neg_sum_Ico hne]
  have hIco : Finset.Ico x y = {x} := by
    apply Finset.ext
    intro z
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨hxz, hzy⟩
      rcases eq_or_lt_of_le hxz with rfl | hxzlt
      · rfl
      · exfalso
        have hzley : z ≤ y := le_of_lt hzy
        rcases h.2 z (le_of_lt hxzlt) hzley with rfl | rfl
        · exact (lt_irrefl _ hxzlt).elim
        · exact (lt_irrefl _ hzy).elim
    · rintro rfl
      exact ⟨le_rfl, h.1⟩
  rw [hIco, Finset.sum_singleton, muP_self]

/-- In a finite height-two poset, the Möbius value from the adjoined bottom
at `x` is `#(strict predecessors of x) - 1`. -/
lemma muP_adjoined_bot_mid_heightTwo (hP : PredecessorsMinimal P) (x : P) :
    muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid x) =
      (((Finset.univ.filter (fun y : P => y < x)).card : ℤ) - 1) := by
  classical
  rw [MobiusCore.muP_adjoined_bot_mid]
  let A : Finset P := Finset.univ.filter (fun y : P => y < x)
  have hsplit : (Finset.univ.filter (fun y : P => y ≤ x)) = insert x A := by
    ext y
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hy
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact le_of_lt hlt
  have hxA : x ∉ A := by simp [A]
  have hterm : ∀ y ∈ A, muP y x = -1 := by
    intro y hy
    have hyx : y < x := (Finset.mem_filter.mp hy).2
    have hcover : IsCover y x := by
      refine ⟨hyx, ?_⟩
      intro z hyz hzx
      by_cases hz_eq : z = x
      · exact Or.inr hz_eq
      · left
        have hzlt : z < x := lt_of_le_of_ne hzx hz_eq
        have hxnot : ¬ IsMin x := by
          intro hxmin
          have hxley : x ≤ y := hxmin (le_of_lt hyx)
          exact (not_le_of_gt hyx) hxley
        have hzmin : IsMin z := hP hzlt hxnot
        have hzy : z ≤ y := hzmin hyz
        exact le_antisymm hzy hyz
    exact muP_cov_of_isCover hcover
  rw [hsplit, Finset.sum_insert hxA, muP_self]
  rw [Finset.sum_congr rfl hterm]
  simp
  ring

/-- **Height-two Möbius formula.** For a finite poset in which every strict
predecessor of a nonminimal element is minimal, `muHat(P) = |P| - 1 - E`,
where `E` is the number of strict comparable pairs. -/
theorem heightTwo_muHat (hP : PredecessorsMinimal P) :
    muHat (P := P) = (Fintype.card P : ℤ) - 1 -
      ((Finset.univ.filter (fun p : P × P => p.1 < p.2)).card : ℤ) := by
  classical
  let E : ℕ := (Finset.univ.filter (fun p : P × P => p.1 < p.2)).card
  have hpred : (∑ x : P, ((Finset.univ.filter (fun y : P => y < x)).card : ℤ)) =
      (E : ℤ) := by
    have hnat : (∑ x : P, (Finset.univ.filter (fun y : P => y < x)).card) = E := by
      unfold E
      rw [Finset.card_filter, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have hmid : (∑ x : P, muP (P := Adjoined P) (⊥ : Adjoined P) (Adjoined.mid x)) =
      (E : ℤ) - (Fintype.card P : ℤ) := by
    simp_rw [muP_adjoined_bot_mid_heightTwo hP]
    rw [Finset.sum_sub_distrib]
    have hconst : (∑ _x : P, (1 : ℤ)) = (Fintype.card P : ℤ) := by
      simp
    rw [hconst, hpred]
  have htot : (∑ z : Adjoined P, muP (P := Adjoined P) (⊥ : Adjoined P) z) = 0 := by
    have h := muP_sum_Icc_right (P := Adjoined P) (⊥ : Adjoined P) (⊤ : Adjoined P)
    rw [MobiusCore.adjoined_Icc_bot_top] at h
    have hne : (⊥ : Adjoined P) ≠ ⊤ := by intro hh; cases hh
    rw [if_neg hne] at h
    exact h
  have hsplit := MobiusCore.sum_adjoined
    (P := P) (fun z : Adjoined P => muP (P := Adjoined P) (⊥ : Adjoined P) z)
  rw [htot, muP_self, hmid] at hsplit
  change 0 = 1 + ((E : ℤ) - (Fintype.card P : ℤ)) + muHat (P := P) at hsplit
  linarith

end

end

end Paper16
end NumericalSemigroup
