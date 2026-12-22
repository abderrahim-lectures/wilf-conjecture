import NumericalSemigroup.MacaulayReal.ShadowMultiset
import NumericalSemigroup.LocalLYM

/-!
# Transfer of the multiset shadow bound to exponent vectors

We transfer `card_mshadow_ge_kmShadow` (families of multisets) to families of
degree-`d` exponent vectors in `Fin s → ℕ` with `LocalLYM.divShadow`.
-/

namespace NumericalSemigroup.Macaulay

open Multiset

section ToMS

variable {s : ℕ}

/-- Multiset of variable indices of a monomial exponent vector. -/
noncomputable def toMS (a : Fin s → ℕ) : Multiset (Fin s) :=
  ∑ j : Fin s, Multiset.replicate (a j) j

lemma card_sum_replicate {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ℕ) :
    Multiset.card (∑ j ∈ t, Multiset.replicate (f j) j) = ∑ j ∈ t, f j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.card_add,
      Multiset.card_replicate, ih]

lemma count_sum_replicate {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ℕ) (j : ι) :
    Multiset.count j (∑ i ∈ t, Multiset.replicate (f i) i) =
      ∑ i ∈ t, if i = j then f i else 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.count_add, ih,
      Multiset.count_replicate]

lemma card_toMS (a : Fin s → ℕ) : (toMS a).card = ∑ j : Fin s, a j := by
  unfold toMS
  rw [show (∑ j : Fin s, Multiset.replicate (a j) j)
      = ∑ j ∈ Finset.univ, Multiset.replicate (a j) j from rfl]
  rw [card_sum_replicate]

lemma card_toMS_eq_deg (a : Fin s → ℕ) : (toMS a).card = LocalLYM.deg a :=
  card_toMS a

lemma count_toMS (a : Fin s → ℕ) (j : Fin s) : (toMS a).count j = a j := by
  unfold toMS
  rw [show (∑ j : Fin s, Multiset.replicate (a j) j)
      = ∑ j ∈ Finset.univ, Multiset.replicate (a j) j from rfl]
  rw [count_sum_replicate]
  simp

lemma toMS_injective : Function.Injective (toMS (s := s)) := by
  intro a b h
  funext j
  have := congrArg (fun m : Multiset (Fin s) => Multiset.count j m) h
  simpa [count_toMS] using this

lemma toMS_decAt (a : Fin s → ℕ) (j : Fin s) (hj : 0 < a j) :
    toMS (LocalLYM.decAt a j) = (toMS a).erase j := by
  apply Multiset.ext.mpr
  intro i
  by_cases hij : i = j
  · subst hij
    rw [count_toMS, LocalLYM.decAt_self, Multiset.count_erase_self, count_toMS]
  · rw [count_toMS, LocalLYM.decAt_of_ne a hij, Multiset.count_erase_of_ne hij, count_toMS]

end ToMS

/-- Lower shadow bound for degree-`d` exponent vectors, in terms of
`LocalLYM.divShadow`. -/
theorem card_divShadow_ge_kmShadow {s d : ℕ} (A : Finset (Fin s → ℕ))
    (hA : ∀ a ∈ A, LocalLYM.deg a = d) :
    kmShadow d A.card ≤ (LocalLYM.divShadow A).card := by
  classical
  let F : Finset (Multiset (Fin s)) := A.image toMS
  have hFinj : Set.InjOn (toMS (s := s)) (A : Set (Fin s → ℕ)) := by
    intro a _ b _ h
    exact toMS_injective h
  have hFcard : F.card = A.card := by
    unfold F
    exact Finset.card_image_of_injOn hFinj
  have hFdeg : ∀ m ∈ F, Multiset.card m = d := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    rw [card_toMS_eq_deg]
    exact hA a ha
  have hmain := card_mshadow_ge_kmShadow F hFdeg
  have himg_eq : mshadow F = (LocalLYM.divShadow A).image toMS := by
    apply Finset.ext
    intro m
    rw [mem_mshadow, Finset.mem_image]
    constructor
    · rintro ⟨b, hbF, j, hjb, rfl⟩
      rcases Finset.mem_image.mp hbF with ⟨a, haA, rfl⟩
      have hcount : (toMS a).count j ≠ 0 := by
        intro h0
        exact (Multiset.count_eq_zero.mp h0) hjb
      have haj : a j ≠ 0 := by
        intro h0
        apply hcount
        rw [count_toMS, h0]
      have hpos : 0 < a j := Nat.pos_of_ne_zero haj
      refine ⟨LocalLYM.decAt a j, ?_, ?_⟩
      · rw [LocalLYM.mem_divShadow]
        exact ⟨a, haA, j, hpos, rfl⟩
      · rw [← toMS_decAt a j hpos]
    · rintro ⟨c, hc, rfl⟩
      rw [LocalLYM.mem_divShadow] at hc
      rcases hc with ⟨a, haA, j, hj, rfl⟩
      have hmem : j ∈ toMS a := by
        rw [← Multiset.count_pos, count_toMS]
        exact hj
      exact ⟨toMS a, Finset.mem_image.mpr ⟨a, haA, rfl⟩, j, hmem, by rw [toMS_decAt a j hj]⟩
  have hcard_eq : (mshadow F).card = (LocalLYM.divShadow A).card := by
    rw [himg_eq, Finset.card_image_of_injOn]
    intro a _ b _ h
    exact toMS_injective h
  rw [hFcard] at hmain
  rw [← hcard_eq]
  exact hmain

end NumericalSemigroup.Macaulay
