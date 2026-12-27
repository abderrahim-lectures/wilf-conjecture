import NumericalSemigroup.Paper9BlockInvariants

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-! ## Symmetric sums under translation and scaling -/

/-- The integer sum represented by an element of a symmetric power. -/
def symSum {A : Finset ℕ} {n : ℕ} (s : Sym {x // x ∈ A} n) : ℕ :=
  (s.toMultiset.map Subtype.val).sum

/-- Mapping a subtype-valued multiset through an affine map scales its sum. -/
lemma multiset_sum_map_subtype_affine {A B : Finset ℕ} {t K : ℕ}
    (e : {x // x ∈ A} → {y // y ∈ B})
    (he : ∀ x, (e x).1 = t + K * x.1) (u : Multiset {x // x ∈ A}) :
    (u.map (fun x => (e x).1)).sum =
      u.card * t + K * (u.map Subtype.val).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, he a]
      ring

/-- The same affine formula for a symmetric power. -/
lemma symSum_map_affine {A B : Finset ℕ} {t K n : ℕ}
    (e : {x // x ∈ A} → {y // y ∈ B})
    (he : ∀ x, (e x).1 = t + K * x.1) (s : Sym {x // x ∈ A} n) :
    symSum (Sym.map e s) = n * t + K * symSum s := by
  unfold symSum
  rw [Sym.coe_map, Multiset.map_map]
  change (s.toMultiset.map (fun x => (e x).1)).sum =
    n * t + K * (s.toMultiset.map Subtype.val).sum
  rw [multiset_sum_map_subtype_affine e he,
    (show s.toMultiset.card = n from s.property)]

/-- The canonical map from a finite set to its image, on subtypes. -/
noncomputable def imageSubtypeMap (A : Finset ℕ) (f : ℕ → ℕ) :
    {x // x ∈ A} → {y // y ∈ A.image f} := by
  classical
  intro x
  exact ⟨f x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩

/-- Injectivity of the subtype image map follows from injectivity of `f`. -/
lemma imageSubtypeMap_injective (A : Finset ℕ) (f : ℕ → ℕ)
    (hf : Function.Injective f) : Function.Injective (imageSubtypeMap A f) := by
  intro x y h
  apply Subtype.ext
  apply hf
  exact congrArg Subtype.val h

/-- The subtype image map is surjective. -/
lemma imageSubtypeMap_surjective (A : Finset ℕ) (f : ℕ → ℕ) :
    Function.Surjective (imageSubtypeMap A f) := by
  classical
  rintro ⟨y, hy⟩
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The equivalence between a finite-set subtype and its image subtype. -/
noncomputable def imageSubtypeEquiv (A : Finset ℕ) (f : ℕ → ℕ)
    (hf : Function.Injective f) : {x // x ∈ A} ≃ {y // y ∈ A.image f} :=
  Equiv.ofBijective (imageSubtypeMap A f)
    ⟨imageSubtypeMap_injective A f hf, imageSubtypeMap_surjective A f⟩

/-- Affine images preserve symmetric-sum injectivity in every fixed degree. -/
lemma symSum_injective_image {A : Finset ℕ} {n t K : ℕ} (f : ℕ → ℕ)
    (hf : Function.Injective f) (hK : 0 < K)
    (hf_val : ∀ x ∈ A, f x = t + K * x)
    (h : Function.Injective (@symSum A n)) :
    Function.Injective (@symSum (A.image f) n) := by
  classical
  let e := imageSubtypeEquiv A f hf
  let E := Sym.equivCongr (n := n) e
  intro s u hsu
  apply E.symm.injective
  apply h
  have he : ∀ x, (e x).1 = t + K * x.1 := by
    intro x
    exact hf_val x.1 x.2
  have hs := symSum_map_affine e he (E.symm s)
  have hu := symSum_map_affine e he (E.symm u)
  have hse : Sym.map e (E.symm s) = s := E.apply_symm_apply s
  have hue : Sym.map e (E.symm u) = u := E.apply_symm_apply u
  rw [hse] at hs
  rw [hue] at hu
  have hmul : K * symSum (E.symm s) = K * symSum (E.symm u) := by
    nlinarith [hsu, hs, hu]
  exact Nat.eq_of_mul_eq_mul_left hK hmul

/-- A `B_3` set is also a `B_2` set after adjoining a fixed element. -/
lemma IsB2_of_IsB3 {A : Finset ℕ} {z : ℕ} (hz : z ∈ A) (h3 : IsB3 A) : IsB2 A := by
  let z' : {x // x ∈ A} := ⟨z, hz⟩
  intro s t hst
  have hsum : symSum (z' ::ₛ s) = symSum (z' ::ₛ t) := by
    unfold symSum
    rw [Sym.coe_cons, Sym.coe_cons]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact congrArg (fun x : ℕ => z + x) hst
  have heq : z' ::ₛ s = z' ::ₛ t := h3 hsum
  exact (Sym.cons_inj_right z' s t).mp heq

/-! ## Base-`K` cross-sum injectivity -/

/-- If all entries of `A` are below `K`, then `(a,c) ↦ a+Kc` is injective. -/
lemma rawCross_injective {A C : Finset ℕ} {K : ℕ} (hK : 0 < K)
    (hA : ∀ a ∈ A, a < K) :
    Function.Injective
      (fun p : {x // x ∈ A} × {y // y ∈ C} => p.1.1 + K * p.2.1) := by
  intro p q hpq
  have hmod := congrArg (fun x : ℕ => x % K) hpq
  have hpK : p.1.1 < K := hA p.1.1 p.1.2
  have hqK : q.1.1 < K := hA q.1.1 q.1.2
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpK,
    Nat.mod_eq_of_lt hqK] at hmod
  have ha : p.1.1 = q.1.1 := hmod
  have hmul : K * p.2.1 = K * q.2.1 := by
    change p.1.1 + K * p.2.1 = q.1.1 + K * q.2.1 at hpq
    rw [ha] at hpq
    exact Nat.add_left_cancel hpq
  have hc : p.2.1 = q.2.1 := Nat.eq_of_mul_eq_mul_left hK hmul
  apply Prod.ext
  · exact Subtype.ext ha
  · exact Subtype.ext hc

/-- Translation is injective. -/
lemma shift_injective (t : ℕ) : Function.Injective (fun a : ℕ => t + a) := by
  intro a b h
  exact Nat.add_left_cancel h

/-- Translation followed by scaling is injective when the scale is positive. -/
lemma scaleShift_injective (t K : ℕ) (hK : 0 < K) :
    Function.Injective (fun a : ℕ => t + K * a) := by
  intro a b h
  have hmul : K * a = K * b := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hK hmul

/-- A translated `B_3` set remains `B_3`. -/
lemma isB3_shift {A : Finset ℕ} (t : ℕ) (h3 : IsB3 A) :
    IsB3 (A.image (fun a => t + a)) := by
  apply symSum_injective_image (fun a => t + a) (shift_injective t)
    (K := 1) (by omega) (t := t)
  · intro x hx
    simp
  · exact h3

/-- A translated `B_2` set remains `B_2`. -/
lemma isB2_shift {A : Finset ℕ} (t : ℕ) (h2 : IsB2 A) :
    IsB2 (A.image (fun a => t + a)) := by
  apply symSum_injective_image (fun a => t + a) (shift_injective t)
    (K := 1) (by omega) (t := t)
  · intro x hx
    simp
  · exact h2

/-- A translated/scaled `B_2` set remains `B_2`. -/
lemma isB2_scaleShift {C : Finset ℕ} (t K : ℕ) (hK : 0 < K) (h2 : IsB2 C) :
    IsB2 (C.image (fun c => t + K * c)) := by
  apply symSum_injective_image (fun c => t + K * c)
    (scaleShift_injective t K hK) hK (t := t)
  · intro x hx
    rfl
  · exact h2

end Paper9
end NumericalSemigroup
