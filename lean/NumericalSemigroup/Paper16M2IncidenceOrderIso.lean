import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Invariance of Möbius functions

Two small additions to Mathlib's incidence-algebra API: restriction to an
order-convex subtype and transport along an order isomorphism.  The proofs use
uniqueness of the inverse of `zeta`, so no recursive induction is needed.
-/

open Finset
open IncidenceAlgebra

namespace IncidenceAlgebra

variable {𝕜 α β : Type*}

/-- On an order-convex subtype, the Möbius function is the restriction of the
Möbius function of the ambient poset. -/
theorem mu_subtype_of_ordConvex [Ring 𝕜]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p]
    (hp : ∀ ⦃a b x : α⦄, a ≤ x → x ≤ b → p a → p b → p x)
    (a b : Subtype p) :
    mu 𝕜 a b = mu 𝕜 (a : α) (b : α) := by
  classical
  let f : IncidenceAlgebra 𝕜 (Subtype p) :=
    ⟨fun u v => mu 𝕜 (u : α) (v : α), fun _u _v huv =>
      (mu 𝕜 : IncidenceAlgebra 𝕜 α).eq_zero_of_not_le' huv⟩
  have hf : f * zeta 𝕜 = 1 := by
    ext u v huv
    rw [mul_apply]
    calc
      ∑ x ∈ Icc u v, f u x * zeta 𝕜 x v =
          ∑ x ∈ Icc u v, mu 𝕜 (u : α) (x : α) := by
        apply sum_congr rfl
        intro x hx
        dsimp [f]
        simp [zeta_apply, (mem_Icc.1 hx).2]
      _ = ∑ x ∈ Icc (u : α) (v : α), mu 𝕜 (u : α) x := by
        rw [← Finset.map_subtype_embedding_Icc p u v hp, sum_map]
        rfl
      _ = if (u : α) = (v : α) then 1 else 0 := sum_Icc_mu_right _ _
      _ = (1 : IncidenceAlgebra 𝕜 (Subtype p)) u v := by
        by_cases h : u = v
        · subst v; simp
        · have h' : (u : α) ≠ (v : α) := fun he => h (Subtype.ext he)
          simp [h, h']
  have hfmu : f = mu 𝕜 := left_inv_eq_right_inv hf (zeta_mul_mu (𝕜 := 𝕜))
  exact (congrArg (fun g : IncidenceAlgebra 𝕜 (Subtype p) => g a b) hfmu).symm

/-- Möbius functions are invariant under order isomorphism. -/
theorem mu_orderIso [Ring 𝕜]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (a b : α) :
    mu 𝕜 (e a) (e b) = mu 𝕜 a b := by
  classical
  have hI (u v : α) :
      (Icc u v).map e.toEmbedding = Icc (e u) (e v) := by
    ext y
    simp only [mem_map, mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.monotone hx.1, e.monotone hx.2⟩
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      exact ⟨by simpa using e.symm.monotone hy.1,
        by simpa using e.symm.monotone hy.2⟩
  let f : IncidenceAlgebra 𝕜 α :=
    ⟨fun u v => mu 𝕜 (e u) (e v), fun _u _v huv =>
      (mu 𝕜 : IncidenceAlgebra 𝕜 β).eq_zero_of_not_le' (by simpa using huv)⟩
  have hf : f * zeta 𝕜 = 1 := by
    ext u v huv
    rw [mul_apply]
    calc
      ∑ x ∈ Icc u v, f u x * zeta 𝕜 x v =
          ∑ x ∈ Icc u v, mu 𝕜 (e u) (e x) := by
        apply sum_congr rfl
        intro x hx
        dsimp [f]
        simp [zeta_apply, (mem_Icc.1 hx).2]
      _ = ∑ y ∈ Icc (e u) (e v), mu 𝕜 (e u) y := by
        rw [← hI, sum_map]
        rfl
      _ = if e u = e v then 1 else 0 := sum_Icc_mu_right _ _
      _ = (1 : IncidenceAlgebra 𝕜 α) u v := by
        by_cases h : u = v
        · subst v; simp
        · have h' : e u ≠ e v := e.injective.ne h
          simp [h, h']
  have hfmu : f = mu 𝕜 := left_inv_eq_right_inv hf (zeta_mul_mu (𝕜 := 𝕜))
  change f a b = mu 𝕜 a b
  exact congrArg (fun g : IncidenceAlgebra 𝕜 α => g a b) hfmu

end IncidenceAlgebra
