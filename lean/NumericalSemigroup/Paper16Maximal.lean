import NumericalSemigroup.Paper16Structure
import NumericalSemigroup.Paper16Minimal

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

lemma maximalQ_iff_PF_add_mult (S : NS) (x : ℕ) :
    x ∈ S.maximalQ ↔ ∃ p ∈ PF S, x = p + S.mult := by
  classical
  constructor
  · intro hx
    rw [NS.maximalQ] at hx
    have hx' := Finset.mem_filter.mp hx
    have hxQ := (NS.mem_Q).mp hx'.1
    have hnot := hx'.2
    have hxpos : 0 < x := Nat.pos_of_ne_zero hxQ.2
    have hm := S.mult_pos
    let xq : QType S := ⟨x, hxQ.1, hxQ.2⟩
    have hxgt : S.mult < x := Q_val_gt_mult xq
    let p := x - S.mult
    have hxp : x = p + S.mult := by dsimp [p]; omega
    have hp_not_mem : p ∉ S := by
      intro hpS
      have hxap := (S.mem_apery).1 hxQ.1
      rcases hxap.2 with hlt | hnotm
      · omega
      · apply hnotm
        have : x - S.mult = p := rfl
        rw [this]; exact hpS
    have hp_pos : 0 < p := by dsimp [p]; omega
    refine ⟨p, (mem_PF (S := S)).mpr ⟨hp_not_mem, ?_⟩, hxp⟩
    intro s hs hspos
    by_contra hps
    have hzS : x + s ∈ S := S.add_mem ((S.mem_apery).1 hxQ.1).1 hs
    have hzsub : (x + s) - S.mult ∉ S := by
      have heq : (x + s) - S.mult = p + s := by dsimp [p]; omega
      rw [heq]; exact hps
    have hzap : x + s ∈ S.apery := by
      refine (S.mem_apery).mpr ⟨hzS, Or.inr hzsub⟩
    have hzQ : x + s ∈ S.Q := (NS.mem_Q).mpr ⟨hzap, by omega⟩
    apply hnot
    refine ⟨x + s, hzQ, by omega, ?_⟩
    have heq : x + s - x = s := by omega
    rw [heq]; exact hs
  · rintro ⟨p, hp, rfl⟩
    have hpPF := (mem_PF (S := S)).mp hp
    have hpS : p ∉ S := hpPF.1
    have hpu : ∀ q ∈ S, 0 < q → p + q ∈ S := hpPF.2
    have hm := S.mult_pos
    have hpmS : p + S.mult ∈ S := hpu S.mult S.mult_mem S.mult_pos
    have hpm_ap : p + S.mult ∈ S.apery := by
      refine (S.mem_apery).mpr ⟨hpmS, Or.inr ?_⟩
      have heq : p + S.mult - S.mult = p := by omega
      rw [heq]; exact hpS
    have hpm_pos : 0 < p + S.mult := by omega
    rw [NS.maximalQ]
    apply Finset.mem_filter.mpr
    refine ⟨(NS.mem_Q).mpr ⟨hpm_ap, Nat.ne_of_gt hpm_pos⟩, ?_⟩
    intro hnon
    rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
    have hzQ' := (NS.mem_Q).mp hzQ
    have hzap := (S.mem_apery).1 hzQ'.1
    have hdiffpos : 0 < z - (p + S.mult) := by omega
    have hadd := hpu (z - (p + S.mult)) hdiff hdiffpos
    have heq : z - S.mult = p + (z - (p + S.mult)) := by omega
    apply (S.mem_apery).1 hzQ'.1 |>.2.resolve_left ?_ |>.elim; swap
    · omega
    · rw [heq]; exact hadd

lemma maximalQ_eq_image_PF (S : NS) :
    S.maximalQ = (PF S).image (fun p => p + S.mult) := by
  ext x
  rw [maximalQ_iff_PF_add_mult]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- The maximal Apéry elements are in bijection with the pseudo-Frobenius
elements; in particular `|Max Q(S)| = t(S)`. -/
theorem card_maximalQ_eq_type (S : NS) : S.maximalQ.card = type S := by
  rw [maximalQ_eq_image_PF]
  rw [Finset.card_image_of_injective]
  · rfl
  · intro a b h
    exact Nat.add_right_cancel h

end

end Paper16
end NumericalSemigroup
