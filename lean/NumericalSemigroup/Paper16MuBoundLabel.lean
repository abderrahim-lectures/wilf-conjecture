import NumericalSemigroup.Paper16FamilyLabels
import NumericalSemigroup.Paper16M5MuBound
import NumericalSemigroup.Paper16MomentLabels

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma strictComparable_card_le_quarter_of_q_le_two (S : NS) (hq : S.q ≤ 2) :
    (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)).card ≤
      (Fintype.card (QType S)) ^ 2 / 4 := by
  classical
  by_cases hq1 : S.q = 1
  · -- no strict comparability
    have hempty : (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hlev := prop_level S hlt
      have hle := Qlevel_le_q S p.2
      have hpos := Qlevel_ge_one S p.1
      omega
    rw [hempty, Finset.card_empty]
    positivity
  · have hq2 : S.q = 2 := by have := S.q_pos; omega
    let L1 : Finset (QType S) := Finset.univ.filter (fun x => Qlevel S x = 1)
    let L2 : Finset (QType S) := Finset.univ.filter (fun x => Qlevel S x = 2)
    let E := Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)
    have hsubset : E ⊆ L1 ×ˢ L2 := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hlev := prop_level S hlt
      have h1 := Qlevel_ge_one S p.1
      have h2 := Qlevel_le_q S p.2
      have h3 := Qlevel_le_q S p.1
      have h4 := Qlevel_ge_one S p.2
      have hpa : Qlevel S p.1 = 1 := by omega
      have hpb : Qlevel S p.2 = 2 := by omega
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩⟩
    have hEcard : E.card ≤ L1.card * L2.card := by
      calc E.card ≤ (L1 ×ˢ L2).card := Finset.card_le_card hsubset
        _ = L1.card * L2.card := Finset.card_product L1 L2
    have hdisj : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : L1 ∪ L2 = Finset.univ := by
      ext x
      simp only [L1, L2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 := Qlevel_ge_one S x
      have h2 := Qlevel_le_q S x
      omega
    have hcard : L1.card + L2.card = Fintype.card (QType S) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsqrt : 4 * (L1.card * L2.card) ≤ (Fintype.card (QType S)) ^ 2 := by
      have hdiff : L1.card + L2.card = Fintype.card (QType S) := hcard
      nlinarith [sq_nonneg ((L1.card : ℤ) - (L2.card : ℤ))]
    have hle : L1.card * L2.card ≤ (Fintype.card (QType S)) ^ 2 / 4 := by
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by omega)
    exact le_trans hEcard hle

/-- **Paper 16, `thm:mubound`**: at depth at most two,
`|muhat(Q(S))| ≤ D(S) = -tau_3(S)`. -/
theorem thm_mubound (S : NS) (hq : S.q ≤ 2) :
    |muHat (P := QType S)| ≤ S.D ∧
    S.D = -(_root_.Paper16.Moments.tau S.gapMomentSequence 3) := by
  classical
  have hD : S.D = -(_root_.Paper16.Moments.tau S.gapMomentSequence 3) := by
    have := S.tau_three_eq_neg_D
    linarith
  refine ⟨?_, hD⟩
  have hP : PredecessorsMinimal (QType S) := predecessorsMinimal_of_q_le_two S hq
  have hmu := heightTwo_muHat hP
  let E := (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)).card
  have hmu' : muHat (P := QType S) = (Fintype.card (QType S) : ℤ) - 1 - (E : ℤ) := by
    simpa [E] using hmu
  have hm := S.mult_ge_two
  by_cases hm2 : S.mult = 2
  · have hE0 : E = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hcard : Fintype.card (QType S) = 1 := by
        rw [Q_card, hm2]
      haveI : Subsingleton (QType S) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact (ne_of_lt hlt) (Subsingleton.elim _ _)
    rw [hmu', hE0]
    rw [Q_card, hm2]
    have hD0 : S.D = 0 := S.D_eq_zero_iff_mult_eq_two.mpr hm2
    rw [hD0]
    norm_num
  · have hm3 : 3 ≤ S.mult := by omega
    have hcard : Fintype.card (QType S) = S.mult - 1 := Q_card S
    have hE := strictComparable_card_le_quarter_of_q_le_two S hq
    rw [hcard] at hE
    have hE' : E ≤ (S.mult - 1) ^ 2 / 4 := by simpa [E] using hE
    rw [hmu', hcard]
    -- arithmetic
    have h := _root_.Paper16.Moments.NumericalSemigroup.NS.height_two_abs_sub_le_choose (by omega) hE'
    -- h : |(↑(S.mult -1) : ℤ) -1 - ↑E| ≤ choose (S.mult-1) 2
    have hleD := S.choose_mult_pred_le_D
    exact le_trans h hleD

end

end Paper16
end NumericalSemigroup
