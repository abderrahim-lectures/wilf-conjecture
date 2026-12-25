import Mathlib
import NumericalSemigroup.Basic

/-!
# Local good semigroups in ℕ²: core definitions

This file provides a finite-data definition of a local good semigroup S ⊆ ℕ²,
following Maugeri--Zito (arXiv:1907.01315, Definition 1.1 and Definition 1.3)
and the local convention.  A local good semigroup is determined by its small
elements `S ∩ ([0,c1] × [0,c2])`, where `(c1,c2)` is its conductor.
Membership of an arbitrary pair `(a,b)` is by clamping to the conductor box.

The paper statement calls the semigroup "closed under the minimum of two
comparable elements".  The standard axiom (G1) is stronger: the coordinatewise
minimum of *any* two elements belongs to S; see `min_closed` and the audit.
Axiom (G3) is also part of the standard definition and is included here.
-/

namespace Wilf28
open NumericalSemigroup

/-- A local good semigroup in `ℕ²` with conductor `(c1,c2)`, stored by its
finite set `small` of elements in `[0,c1] × [0,c2]`. -/
structure GoodSemigroup where
  c1 : ℕ
  c2 : ℕ
  hc1 : 1 ≤ c1
  hc2 : 1 ≤ c2
  small : Finset (ℕ × ℕ)
  small_bound : ∀ p ∈ small, p.1 ≤ c1 ∧ p.2 ≤ c2
  zero_mem : (0, 0) ∈ small
  cond_mem : (c1, c2) ∈ small
  /-- Closure under addition, clamped at the conductor box. -/
  add_closed : ∀ p ∈ small, ∀ q ∈ small,
      (min (p.1 + q.1) c1, min (p.2 + q.2) c2) ∈ small
  /-- (G1): closure under coordinatewise minimum. -/
  min_closed : ∀ p ∈ small, ∀ q ∈ small,
      (min p.1 q.1, min p.2 q.2) ∈ small
  /-- Local: only `(0,0)` may have a zero coordinate. -/
  loc_only : ∀ p ∈ small, (p.1 = 0 ∨ p.2 = 0) → p = (0, 0)
  /-- (G3), first-coordinate case. -/
  g3_first : ∀ p ∈ small, ∀ q ∈ small, p ≠ q → p.1 = q.1 → p.1 < c1 →
      ∃ x, p.1 < x ∧ x ≤ c1 ∧ (x, min p.2 q.2) ∈ small
  /-- (G3), second-coordinate case. -/
  g3_second : ∀ p ∈ small, ∀ q ∈ small, p ≠ q → p.2 = q.2 → p.2 < c2 →
      ∃ y, p.2 < y ∧ y ≤ c2 ∧ (min p.1 q.1, y) ∈ small
  /-- Minimality of the conductor `(c1,c2)`. -/
  cond_min : ∀ d1 d2, 1 ≤ d1 → d1 ≤ c1 → 1 ≤ d2 → d2 ≤ c2 → (d1, d2) ≠ (c1, c2) →
      ∃ x y, d1 ≤ x ∧ x ≤ c1 ∧ d2 ≤ y ∧ y ≤ c2 ∧ (x, y) ∉ small

namespace GoodSemigroup
variable (S : GoodSemigroup)

/-- Membership in the good semigroup, via clamping at the conductor box. -/
def mem (a b : ℕ) : Prop :=
  (min a S.c1, min b S.c2) ∈ S.small

/-- `min` distributes over adding two `min`s (`min (min a c + min b c) c = min (a+b) c`). -/
lemma min_add_min (a b c : ℕ) :
    min (min a c + min b c) c = min (a + b) c := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp [Nat.min_eq_left, Nat.min_eq_right, ha, hb] <;> omega

/-- `min` is associative-like for nested `min`s. -/
lemma min_min_min (a b c : ℕ) : min (min a c) (min b c) = min (min a b) c := by
  omega

lemma min_min_min_left (a b c : ℕ) : min (min a b) c = min a (min b c) := by
  omega

lemma mem_def {a b : ℕ} : S.mem a b ↔ (min a S.c1, min b S.c2) ∈ S.small := Iff.rfl

lemma mem_zero : S.mem 0 0 := by
  simp [mem, S.zero_mem]

lemma mem_of_ge {a b : ℕ} (ha : S.c1 ≤ a) (hb : S.c2 ≤ b) : S.mem a b := by
  unfold mem
  rw [Nat.min_eq_right ha, Nat.min_eq_right hb]
  exact S.cond_mem

lemma mem_add {a b c d : ℕ} (h1 : S.mem a b) (h2 : S.mem c d) :
    S.mem (a + c) (b + d) := by
  unfold mem at *
  have h := S.add_closed _ h1 _ h2
  rw [show min (min a S.c1 + min c S.c1) S.c1 = min (a + c) S.c1 from min_add_min _ _ _,
      show min (min b S.c2 + min d S.c2) S.c2 = min (b + d) S.c2 from min_add_min _ _ _] at h
  exact h

lemma mem_min {a b c d : ℕ} (h1 : S.mem a b) (h2 : S.mem c d) :
    S.mem (min a c) (min b d) := by
  unfold mem at *
  have h := S.min_closed _ h1 _ h2
  rwa [min_min_min a c S.c1, min_min_min b d S.c2] at h

/-- No nonzero element of a local good semigroup has a zero coordinate. -/
lemma mem_local {a b : ℕ} (h : S.mem a b) (hzero : a = 0 ∨ b = 0) :
    a = 0 ∧ b = 0 := by
  unfold mem at h
  have hmem := S.loc_only _ h (by
    rcases hzero with rfl | rfl
    · left; simp
    · right; simp)
  have h1 : min a S.c1 = 0 := congrArg Prod.fst hmem
  have h2 : min b S.c2 = 0 := congrArg Prod.snd hmem
  constructor
  · by_contra hne
    have hpos : 0 < a := Nat.pos_of_ne_zero hne
    have : 0 < min a S.c1 := lt_min hpos S.hc1
    omega
  · by_contra hne
    have hpos : 0 < b := Nat.pos_of_ne_zero hne
    have : 0 < min b S.c2 := lt_min hpos S.hc2
    omega

/-- All elements at or beyond the conductor are in `S`. -/
lemma mem_conductor_le {a b : ℕ} (ha : S.c1 ≤ a) (hb : S.c2 ≤ b) : S.mem a b :=
  S.mem_of_ge ha hb

/-- Every element of `S` is bounded by the conductor in the clamped sense. -/
lemma mem_clamped_iff {a b x y : ℕ} (ha : min a S.c1 = min x S.c1)
    (hb : min b S.c2 = min y S.c2) : S.mem a b ↔ S.mem x y := by
  simp [mem, ha, hb]

end GoodSemigroup

end Wilf28
