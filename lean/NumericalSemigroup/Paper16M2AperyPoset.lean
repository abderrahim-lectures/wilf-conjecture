import NumericalSemigroup.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The Apéry poset of a numerical semigroup

This file is a standalone development of the semigroup order and of the
translation isomorphisms used in Paper 16. It imports only the supplied
`NumericalSemigroup.Basic` API and Mathlib.
-/

namespace NumericalSemigroup.NS

open Finset

/-- `x ≤ y` in the semigroup order: a semigroup element translates `x` to `y`. -/
def sLe (S : NS) (x y : ℕ) : Prop := ∃ d : ℕ, d ∈ S ∧ x + d = y

lemma sLe_refl (S : NS) (x : ℕ) : sLe S x x :=
  ⟨0, S.zero_mem, by simp⟩

lemma sLe_trans {S : NS} {x y z : ℕ} (hxy : sLe S x y) (hyz : sLe S y z) :
    sLe S x z := by
  obtain ⟨d, hd, rfl⟩ := hxy
  obtain ⟨e, he, rfl⟩ := hyz
  exact ⟨d + e, S.add_mem hd he, by rw [Nat.add_assoc]⟩

lemma sLe_nat_le {S : NS} {x y : ℕ} (h : sLe S x y) : x ≤ y := by
  obtain ⟨d, _, rfl⟩ := h
  exact Nat.le_add_right x d

lemma sLe_antisymm {S : NS} {x y : ℕ} (hxy : sLe S x y) (hyx : sLe S y x) : x = y :=
  Nat.le_antisymm (sLe_nat_le hxy) (sLe_nat_le hyx)

lemma sLe_iff {S : NS} {x y : ℕ} : sLe S x y ↔ x ≤ y ∧ y - x ∈ S := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨Nat.le_add_right x d, by simpa using hd⟩
  · rintro ⟨hxy, hdiff⟩
    exact ⟨y - x, hdiff, by omega⟩

lemma sLe_zero {S : NS} {x : ℕ} (hx : x ∈ S) : sLe S 0 x :=
  ⟨x, hx, by simp⟩

lemma sLe_add_left_iff (S : NS) (x a b : ℕ) :
    sLe S (x + a) (x + b) ↔ sLe S a b := by
  constructor
  · rintro ⟨d, hd, heq⟩
    exact ⟨d, hd, by omega⟩
  · rintro ⟨d, hd, heq⟩
    exact ⟨d, hd, by omega⟩

/-- The underlying type of the semigroup, with its divisibility order. -/
def Elem (S : NS) := {x : ℕ // x ∈ S}

namespace Elem

instance (S : NS) : PartialOrder (Elem S) where
  le x y := sLe S x.1 y.1
  le_refl x := sLe_refl S x.1
  le_trans _ _ _ := sLe_trans
  le_antisymm _ _ hxy hyx := Subtype.ext (sLe_antisymm hxy hyx)

instance (S : NS) : Zero (Elem S) := ⟨⟨0, S.zero_mem⟩⟩

noncomputable instance (S : NS) : DecidableEq (Elem S) := Classical.decEq _
noncomputable instance (S : NS) : DecidableLE (Elem S) := Classical.decRel _

@[simp] lemma zero_val (S : NS) : (0 : Elem S).1 = 0 := rfl

lemma le_iff {S : NS} {x y : Elem S} : x ≤ y ↔ sLe S x.1 y.1 := Iff.rfl

lemma nat_le_of_le {S : NS} {x y : Elem S} (h : x ≤ y) : x.1 ≤ y.1 := sLe_nat_le h

/-- Bounded intervals in the semigroup order are finite, since they are bounded
in the usual order on `ℕ`. -/
noncomputable instance (S : NS) : LocallyFiniteOrder (Elem S) :=
  LocallyFiniteOrder.ofFiniteIcc fun a b => by
    apply Set.Finite.subset ((Set.finite_Icc a.1 b.1).preimage Subtype.val_injective.injOn)
    intro x hx
    exact ⟨nat_le_of_le hx.1, nat_le_of_le hx.2⟩

end Elem

/-- The full Apéry set as a subtype of the semigroup order. -/
abbrev AperyPoint (S : NS) := {x : Elem S // x.1 ∈ S.apery}

/-- The Apéry poset `Q(S) = Ap(S,m) \ {0}`. -/
abbrev QPoint (S : NS) := {x : Elem S // x.1 ∈ S.apery ∧ x.1 ≠ 0}

lemma isApery_of_mem_aperyPoint {S : NS} (x : AperyPoint S) : S.IsApery x.1.1 :=
  (S.mem_apery).1 x.2

lemma isApery_of_mem_QPoint {S : NS} (x : QPoint S) : S.IsApery x.1.1 :=
  (S.mem_apery).1 x.2.1

lemma QPoint_ne_zero {S : NS} (x : QPoint S) : x.1.1 ≠ 0 := x.2.2

/-- **Paper 16, Proposition `prop:convex`.** The Apéry set is convex for the
semigroup order. The hypothesis on the lower endpoint is not needed. -/
theorem isApery_of_sLe_of_sLe {S : NS} {x y z : ℕ}
    (hy : S.IsApery y) (hz : z ∈ S) (hxz : sLe S x z) (hzy : sLe S z y) :
    S.IsApery z := by
  refine ⟨hz, ?_⟩
  by_cases hzm : z < S.mult
  · exact Or.inl hzm
  · apply Or.inr
    intro hsub
    obtain ⟨d, hd, heq⟩ := hzy
    have hmz : S.mult ≤ z := Nat.le_of_not_gt hzm
    have hym : S.mult ≤ y := by omega
    have hy' : y - S.mult ∉ S := by
      rcases hy.2 with hlt | hnot
      · exact False.elim ((Nat.not_lt_of_ge hym) hlt)
      · exact hnot
    apply hy'
    have hrewrite : y - S.mult = (z - S.mult) + d := by omega
    rw [hrewrite]
    exact S.add_mem hsub hd

/-- Convexity stated with finset membership, matching `Q(S)` directly. -/
theorem mem_apery_of_sLe_of_sLe {S : NS} {x y z : ℕ}
    (hy : y ∈ S.apery) (hz : z ∈ S) (hxz : sLe S x z) (hzy : sLe S z y) :
    z ∈ S.apery :=
  (S.mem_apery).2 (isApery_of_sLe_of_sLe ((S.mem_apery).1 hy) hz hxz hzy)

/-- Translation cannot leave the Apéry set when the final translate is Apéry. -/
lemma isApery_translation {S : NS} {x s d : ℕ}
    (hx : x ∈ S) (hs : s ∈ S) (hsd : sLe S s d) (hxd : S.IsApery (x + d)) :
    S.IsApery (x + s) := by
  refine ⟨S.add_mem hx hs, ?_⟩
  by_cases hlt : x + s < S.mult
  · exact Or.inl hlt
  · apply Or.inr
    intro hsub
    obtain ⟨t, ht, hst⟩ := hsd
    have hge : S.mult ≤ x + s := Nat.le_of_not_gt hlt
    have hupper : S.mult ≤ x + d := by omega
    have hnot : x + d - S.mult ∉ S := by
      rcases hxd.2 with h | h
      · exact False.elim ((Nat.not_lt_of_ge hupper) h)
      · exact h
    apply hnot
    have hrewrite : x + d - S.mult = (x + s - S.mult) + t := by omega
    rw [hrewrite]
    exact S.add_mem hsub ht

/-- A uniform translation isomorphism between a semigroup interval and an
interval in any subtype closed under the displayed translations. -/
def translationIccIso (S : NS) (p : ℕ → Prop) [DecidablePred p]
    {x d : ℕ} (hx : x ∈ S) (hd : d ∈ S) (hxd : x + d ∈ S)
    (hpx : p x) (hpxd : p (x + d))
    (hmap : ∀ s : ℕ, s ∈ S → sLe S s d → p (x + s)) :
    Set.Icc (0 : Elem S) ⟨d, hd⟩ ≃o
      Set.Icc (⟨⟨x, hx⟩, hpx⟩ : {z : Elem S // p z.1})
        ⟨⟨x + d, hxd⟩, hpxd⟩ where
  toFun s := by
    refine ⟨⟨⟨x + s.1.1, S.add_mem hx s.1.2⟩, hmap s.1.1 s.1.2 s.2.2⟩, ?_, ?_⟩
    · exact ⟨s.1.1, s.1.2, by simp⟩
    · obtain ⟨t, ht, hst⟩ := s.2.2
      refine ⟨t, ht, ?_⟩
      change s.1.1 + t = d at hst
      change x + s.1.1 + t = x + d
      omega
  invFun t := by
    have hlow := t.2.1
    have hlow' := sLe_iff.mp hlow
    have hsubmem : t.1.1.1 - x ∈ S := hlow'.2
    refine ⟨⟨t.1.1.1 - x, hsubmem⟩, ?_, ?_⟩
    · exact sLe_zero hsubmem
    · obtain ⟨v, hv, htv⟩ := t.2.2
      refine ⟨v, hv, ?_⟩
      have hxle : x ≤ t.1.1.1 := sLe_nat_le hlow
      dsimp at htv ⊢
      omega
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    change x + s.1.1 - x = s.1.1
    omega
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hxle : x ≤ t.1.1.1 := sLe_nat_le t.2.1
    change x + (t.1.1.1 - x) = t.1.1.1
    omega
  map_rel_iff' := by
    intro a b
    exact sLe_add_left_iff S x a.1.1 b.1.1

/-- **Paper 16, Proposition `prop:intervaliso`.** -/
noncomputable def translationAperyIccIso (S : NS) {x d : ℕ}
    (hx : x ∈ S.apery) (hd : d ∈ S) (hxd : x + d ∈ S.apery) :
    Set.Icc (0 : Elem S) ⟨d, hd⟩ ≃o
      Set.Icc (⟨⟨x, ((S.mem_apery).1 hx).1⟩, hx⟩ : AperyPoint S)
        ⟨⟨x + d, ((S.mem_apery).1 hxd).1⟩, hxd⟩ := by
  classical
  exact translationIccIso S (fun n => n ∈ S.apery)
    ((S.mem_apery).1 hx).1 hd ((S.mem_apery).1 hxd).1 hx hxd
    (fun s hs hsd => (S.mem_apery).2
      (isApery_translation ((S.mem_apery).1 hx).1 hs hsd ((S.mem_apery).1 hxd)))

/-- **Paper 16, Theorem `thm:interval`, in the parameters `x,d` with
`y = x + d`.** -/
noncomputable def translationQIccIso (S : NS) {x d : ℕ}
    (hx : x ∈ S.apery) (hx0 : x ≠ 0) (hd : d ∈ S) (hxd : x + d ∈ S.apery) :
    Set.Icc (0 : Elem S) ⟨d, hd⟩ ≃o
      Set.Icc (⟨⟨x, ((S.mem_apery).1 hx).1⟩, hx, hx0⟩ : QPoint S)
        ⟨⟨x + d, ((S.mem_apery).1 hxd).1⟩, hxd, by
          intro hzero
          have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
          change x + d = 0 at hzero
          omega⟩ := by
  classical
  exact translationIccIso S (fun n => n ∈ S.apery ∧ n ≠ 0)
    ((S.mem_apery).1 hx).1 hd ((S.mem_apery).1 hxd).1 ⟨hx, hx0⟩
    ⟨hxd, by
      intro hzero
      have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      change x + d = 0 at hzero
      omega⟩
    (fun s hs hsd => ⟨(S.mem_apery).2
      (isApery_translation ((S.mem_apery).1 hx).1 hs hsd ((S.mem_apery).1 hxd)), by
        have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        intro hzero
        change x + s = 0 at hzero
        omega⟩)

end NumericalSemigroup.NS
