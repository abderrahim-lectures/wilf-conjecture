import NumericalSemigroup.Paper16General
import NumericalSemigroup.Paper16Maximal

open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

lemma minTypePred_iff_IsMinimalQ (S : NS) (x : QType S) :
    (∀ y : QType S, y ≤ x → y = x) ↔ S.IsMinimalQ x.1 := by
  constructor
  · intro h hnon
    rcases hnon with ⟨z, hzQ, hzx, hdiff⟩
    have hzQ' := (NS.mem_Q).mp hzQ
    let zq : QType S := ⟨z, hzQ'.1, hzQ'.2⟩
    have hzle : zq ≤ x := by
      change SLe S z x.1
      exact (SLe_iff_sub_mem (by omega)).mpr hdiff
    have heq := h zq hzle
    have hv : z = x.1 := congrArg Subtype.val heq
    omega
  · intro hmin y hy
    apply Subtype.ext
    by_contra hne
    have hle : y.1 ≤ x.1 := SLe_le hy
    have hlt : y.1 < x.1 := lt_of_le_of_ne hle hne
    have hdiff : x.1 - y.1 ∈ S :=
      (Qle_iff_sub_mem (S := S) (x := y) (y := x) hle).mp hy
    exact hmin ⟨y.1, (NS.mem_Q).mpr ⟨y.2.1, y.2.2⟩, hlt, hdiff⟩

lemma maxTypePred_iff_maximalQ (S : NS) (x : QType S) :
    (∀ y : QType S, x ≤ y → y = x) ↔ x.1 ∈ S.maximalQ := by
  constructor
  · intro hmax
    rw [NS.maximalQ]
    apply Finset.mem_filter.mpr
    refine ⟨(NS.mem_Q).mpr ⟨x.2.1, x.2.2⟩, ?_⟩
    intro hnon
    rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
    have hzQ' := (NS.mem_Q).mp hzQ
    let zq : QType S := ⟨z, hzQ'.1, hzQ'.2⟩
    have hxzle : x ≤ zq := by
      change SLe S x.1 z
      exact (SLe_iff_sub_mem (by omega)).mpr hdiff
    have heq := hmax zq hxzle
    have hv : z = x.1 := congrArg Subtype.val heq
    omega
  · intro hmem y hy
    by_contra hne
    have hle : x.1 ≤ y.1 := SLe_le hy
    have hlt : x.1 < y.1 := lt_of_le_of_ne hle (fun h => hne (Subtype.ext h.symm))
    have hdiff : y.1 - x.1 ∈ S :=
      (Qle_iff_sub_mem (S := S) (x := x) (y := y) hle).mp hy
    rw [NS.maximalQ] at hmem
    have hnon := (Finset.mem_filter.mp hmem).2
    exact hnon ⟨y.1, (NS.mem_Q).mpr ⟨y.2.1, y.2.2⟩, hlt, hdiff⟩

/-- Marashdeh's Lemma 4.1, proved unconditionally for the standard
pseudo-Frobenius set `PF S`. -/
theorem recMarashdeh (S : NS) : RecMarashdeh S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [minTypePred_iff_IsMinimalQ S x]
    have hmemQ : x.1 ∈ S.Q := (NS.mem_Q).mpr ⟨x.2.1, x.2.2⟩
    have hminMem : S.IsMinimalQ x.1 ↔ x.1 ∈ S.minimalQ := by
      constructor
      · intro h; exact Finset.mem_filter.mpr ⟨hmemQ, h⟩
      · intro h; exact (Finset.mem_filter.mp h).2
    rw [hminMem, S.minimalQ_eq_primitives_erase_mult]
    constructor
    · intro hx
      exact ⟨(Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
    · rintro ⟨hprim, hne⟩
      exact Finset.mem_erase.mpr ⟨hne, hprim⟩
  · intro x
    rw [maxTypePred_iff_maximalQ S x, maximalQ_iff_PF_add_mult S x.1]
  · rw [card_minType_QType]
  · rw [card_maxType_QType, card_maximalQ_eq_type]

/-- **Paper 16, `lem:marashdeh`**, unconditional form (the recalled statement
takes `RecMarashdeh S`; this theorem discharges it). -/
theorem lem_marashdeh_unconditional (S : NS) : RecMarashdeh S := recMarashdeh S

end

end Paper16
end NumericalSemigroup
