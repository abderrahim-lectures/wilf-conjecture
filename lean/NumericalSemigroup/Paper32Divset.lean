import Mathlib
import NumericalSemigroup.Paper32Core
import NumericalSemigroup.Paper32DivsetEasy
import NumericalSemigroup.Paper31Core

/-!
# Paper 32, Section `sec:embedding`: two-variable divsets, rotation-gap,
two-corner and matching bounds

This file develops the geometric part of Paper 32 (`wilf-etame-matching.tex`,
Section "Embedding dimension at most three"):

* finite divisor-closed monomial sets in `ℕ × ℕ`, row widths and the
  two-variable loopy graph `G(X)` with its vertex-matching number `vm2`;
* the circular rotation-gap lemma `rotation_gap`;
* the two-corner lemma `two_corner`;
* the matching lemma `matching_two_corner`;
* the residue-injection corollary `cor_rit_n2`;
* the reduction `full_model` from the recalled Eliahou 2024 propositions to a
  full divset model, and `thm_e_le3`.

All proofs are kernel checked; exact `Nat` / `Int` / `ZMod` arithmetic only.
-/

namespace NumericalSemigroup
namespace Paper32

open Classical
open scoped BigOperators

/-! ## Two-variable monomials and divisor-closed sets -/

/-- Exponent vectors of two-variable monomials, written as pairs `(i,j)`. -/
abbrev Mon2 := ℕ × ℕ

/-- Total degree of a two-variable monomial. -/
def deg2 (u : Mon2) : ℕ := u.1 + u.2

/-- The constant monomial `1`, i.e. exponent vector `(0,0)`. -/
def zero2 : Mon2 := (0, 0)

/-- Finite divisor-closed set of two-variable monomials. -/
def DivClosed2 (X : Finset Mon2) : Prop :=
  zero2 ∈ X ∧ ∀ u ∈ X, ∀ v : Mon2, v.1 ≤ u.1 → v.2 ≤ u.2 → v ∈ X

/-- The variables occurring in `X` (monomials of degree one). -/
def X1_2 (X : Finset Mon2) : Finset Mon2 :=
  X.filter (fun u => deg2 u = 1)

/-- `D(X)`: monomials of `X` of degree at least two. -/
def D2 (X : Finset Mon2) : Finset Mon2 :=
  X.filter (fun u => 2 ≤ deg2 u)

lemma mem_X1_2 {X : Finset Mon2} {u : Mon2} :
    u ∈ X1_2 X ↔ u ∈ X ∧ deg2 u = 1 := by
  simp [X1_2]

lemma mem_D2 {X : Finset Mon2} {u : Mon2} :
    u ∈ D2 X ↔ u ∈ X ∧ 2 ≤ deg2 u := by
  simp [D2]

lemma deg2_zero : deg2 zero2 = 0 := rfl

lemma eq_zero2_of_deg2_eq_zero {u : Mon2} (h : deg2 u = 0) : u = zero2 := by
  unfold deg2 at h
  have h1 : u.1 = 0 := by omega
  have h2 : u.2 = 0 := by omega
  ext <;> simp [h1, h2, zero2]

/-- Cardinal partition of a divisor-closed two-variable set into `1`, variables
and `D(X)`. -/
lemma card_partition2 (X : Finset Mon2) (hX : DivClosed2 X) :
    X.card = 1 + (X1_2 X).card + (D2 X).card := by
  have h0 : X.filter (fun u => deg2 u = 0) = {zero2} := by
    ext u
    constructor
    · intro hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_singleton]
      exact eq_zero2_of_deg2_eq_zero hu.2
    · intro hu
      rw [Finset.mem_singleton] at hu
      subst hu
      exact Finset.mem_filter.mpr ⟨hX.1, rfl⟩
  let P0 : Mon2 → Prop := fun u => deg2 u = 0
  let P1 : Mon2 → Prop := fun u => deg2 u = 1
  let P2 : Mon2 → Prop := fun u => 2 ≤ deg2 u
  have hdisj01 : Disjoint (X.filter P0) (X.filter P1) := by
    rw [Finset.disjoint_left]; intro u hu0 hu1
    rw [Finset.mem_filter] at hu0 hu1; simp [P0, P1] at hu0 hu1; omega
  have hdisj02 : Disjoint (X.filter P0) (X.filter P2) := by
    rw [Finset.disjoint_left]; intro u hu0 hu2
    rw [Finset.mem_filter] at hu0 hu2; simp [P0, P2] at hu0 hu2; omega
  have hdisj12 : Disjoint (X.filter P1) (X.filter P2) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    rw [Finset.mem_filter] at hu1 hu2; simp [P1, P2] at hu1 hu2; omega
  have hunion : X = X.filter P0 ∪ X.filter P1 ∪ X.filter P2 := by
    ext u; constructor
    · intro hu
      by_cases h : deg2 u = 0
      · simp [hu, P0, P1, P2, h]
      · by_cases h1 : deg2 u = 1
        · simp [hu, P0, P1, P2, h1]
        · have h2 : 2 ≤ deg2 u := by omega
          simp [hu, P0, P1, P2, h2]
    · intro hu
      simp only [Finset.mem_union, Finset.mem_filter] at hu
      rcases hu with (h | h) | h <;> exact h.1
  have hcard : X.card = (X.filter P0).card + (X.filter P1).card + (X.filter P2).card := by
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩)]
    rw [Finset.card_union_of_disjoint hdisj01]
  have hP0 : (X.filter P0).card = 1 := by rw [h0]; simp
  have hP1 : X.filter P1 = X1_2 X := rfl
  have hP2 : X.filter P2 = D2 X := rfl
  rw [hcard, hP0, hP1, hP2]

/-! ## Row widths and Ferrers structure -/

/-- Width of row `j` of a two-variable monomial set. -/
def rowWidth (X : Finset Mon2) (j : ℕ) : ℕ :=
  (X.filter (fun u => u.2 = j)).card

/-- The set of first coordinates in row `j`. -/
def rowSet (X : Finset Mon2) (j : ℕ) : Finset ℕ :=
  (X.filter (fun u => u.2 = j)).image (fun u => u.1)

lemma eq_range_card_of_downclosed (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ i' : ℕ, i' ≤ i → i' ∈ s) :
    s = Finset.range s.card := by
  ext i
  constructor
  · intro hi
    by_contra hnot
    rw [Finset.mem_range, not_lt] at hnot
    have hsub : Finset.range (i + 1) ⊆ s := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact h i hi k (Nat.le_of_lt_succ hk)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  · intro hi
    rw [Finset.mem_range] at hi
    by_contra hnot
    have hsub : s ⊆ Finset.range i := by
      intro x hx
      rw [Finset.mem_range]
      by_contra hge
      push_neg at hge
      exact hnot (h x hx i hge)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega

lemma rowSet_card (X : Finset Mon2) (j : ℕ) :
    (rowSet X j).card = rowWidth X j := by
  unfold rowSet rowWidth
  rw [Finset.card_image_of_injOn]
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  ext
  · exact hpq
  · rw [hp.2, hq.2]

lemma rowSet_eq_range (X : Finset Mon2) (hX : DivClosed2 X) (j : ℕ) :
    rowSet X j = Finset.range (rowWidth X j) := by
  rw [← rowSet_card X j]
  apply eq_range_card_of_downclosed
  intro i hi i' hi'
  rw [rowSet] at hi ⊢
  rcases Finset.mem_image.mp hi with ⟨u, hu, hui⟩
  rw [Finset.mem_filter] at hu
  refine Finset.mem_image.mpr ⟨(i', u.2), Finset.mem_filter.mpr ⟨?_, by simpa using hu.2⟩, rfl⟩
  exact hX.2 u hu.1 (i', u.2) (by rw [← hui] at hi'; exact hi') le_rfl

lemma mem_row_iff (X : Finset Mon2) (hX : DivClosed2 X) (i j : ℕ) :
    ((i, j) ∈ X) ↔ i < rowWidth X j := by
  constructor
  · intro h
    have hi : i ∈ rowSet X j := by
      rw [rowSet]
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
    rw [rowSet_eq_range X hX] at hi
    exact Finset.mem_range.mp hi
  · intro hi
    have hi' : i ∈ rowSet X j := by
      rw [rowSet_eq_range X hX]
      exact Finset.mem_range.mpr hi
    rcases Finset.mem_image.mp hi' with ⟨u, hu, hui⟩
    rw [Finset.mem_filter] at hu
    have hu_eq : u = (i, j) := by
      ext
      · exact hui
      · exact hu.2
    rw [hu_eq] at hu
    exact hu.1

lemma rowWidth_mono (X : Finset Mon2) (hX : DivClosed2 X) {j j' : ℕ} (hjj : j ≤ j') :
    rowWidth X j' ≤ rowWidth X j := by
  have hsub : rowSet X j' ⊆ rowSet X j := by
    intro i hi
    rw [rowSet] at hi ⊢
    rcases Finset.mem_image.mp hi with ⟨u, hu, hui⟩
    rw [Finset.mem_filter] at hu
    have hule : u = (i, j') := by
      ext
      · exact hui
      · exact hu.2
    rw [hule] at hu
    refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨hX.2 (i, j') hu.1 (i, j) le_rfl hjj, rfl⟩
  have hcardle := Finset.card_le_card hsub
  rwa [rowSet_card, rowSet_card] at hcardle

/-- Height of `X`: the number of nonempty rows (the largest second coordinate plus one). -/
noncomputable def height2 (X : Finset Mon2) : ℕ :=
  X.sup (fun u => u.2) + 1

lemma height2_spec (X : Finset Mon2) (hX : DivClosed2 X) :
    ∃ p ∈ X, p.2 + 1 = height2 X := by
  have hne : X.Nonempty := ⟨zero2, hX.1⟩
  rcases Finset.exists_max_image X (fun u => u.2) hne with ⟨p, hpX, hmax⟩
  refine ⟨p, hpX, ?_⟩
  have hsup : X.sup (fun u => u.2) = p.2 := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro b hb
      exact hmax b hb
    · exact Finset.le_sup (f := fun u : Mon2 => u.2) hpX
  unfold height2
  omega

lemma rowWidth_pos_iff_lt_height (X : Finset Mon2) (hX : DivClosed2 X) (j : ℕ) :
    0 < rowWidth X j ↔ j < height2 X := by
  constructor
  · intro hw
    rcases Finset.card_pos.mp hw with ⟨u, hu⟩
    rw [Finset.mem_filter] at hu
    have hle : u.2 ≤ X.sup (fun v : Mon2 => v.2) := Finset.le_sup (f := fun v : Mon2 => v.2) hu.1
    unfold height2
    omega
  · intro hj
    rcases height2_spec X hX with ⟨p, hpX, hpheight⟩
    have hjp : j ≤ p.2 := by omega
    have hmem : (0, j) ∈ X := hX.2 p hpX (0, j) (Nat.zero_le _) hjp
    have hpos : 0 < rowWidth X j := (mem_row_iff X hX 0 j).mp hmem
    exact hpos

lemma rowWidth_zero_of_ge_height (X : Finset Mon2) (hX : DivClosed2 X) {j : ℕ}
    (hj : height2 X ≤ j) : rowWidth X j = 0 := by
  have hnot : ¬ 0 < rowWidth X j := by
    rw [rowWidth_pos_iff_lt_height X hX]
    omega
  omega

/-- The row widths of `X` take at most two distinct positive values. -/
def RowWidthsAtMostTwo (X : Finset Mon2) : Prop :=
  ∃ a b : ℕ, ∀ j : ℕ, j < height2 X → rowWidth X j = a ∨ rowWidth X j = b

/-- A maximal monomial of `X` under coordinatewise divisibility. -/
def IsMaximal2 (X : Finset Mon2) (u : Mon2) : Prop :=
  u ∈ X ∧ ∀ v ∈ X, u.1 ≤ v.1 → u.2 ≤ v.2 → v = u

/-- `X` has at most two maximal monomials. -/
def AtMostTwoMaximal (X : Finset Mon2) : Prop :=
  ∃ m1 m2 : Mon2, ∀ u, IsMaximal2 X u → u = m1 ∨ u = m2

/-! ## Circular forward distance and the rotation-gap lemma -/

section RotationGap

variable {A : ℕ} [NeZero A]

/-- Forward circular distance from `x` to `y` in `ZMod A`. -/
def fwdDist (x y : ZMod A) : ℕ := (y - x).val

lemma fwdDist_eq_zero_iff {x y : ZMod A} : fwdDist x y = 0 ↔ x = y := by
  unfold fwdDist
  rw [ZMod.val_eq_zero, sub_eq_zero, eq_comm]

lemma fwdDist_pos_of_ne {x y : ZMod A} (h : x ≠ y) : 0 < fwdDist x y := by
  unfold fwdDist
  rw [ZMod.val_pos]
  intro hzero
  apply h
  have : y - x = 0 := hzero
  exact (sub_eq_zero.mp this).symm

lemma fwdDist_lt (x y : ZMod A) : fwdDist x y < A :=
  ZMod.val_lt _

lemma fwdDist_add_right (x y t : ZMod A) :
    fwdDist (x + t) (y + t) = fwdDist x y := by
  unfold fwdDist
  have h : (y + t) - (x + t) = y - x := by abel
  rw [h]

lemma fwdDist_add_left (x y t : ZMod A) :
    fwdDist (x + t) y = fwdDist x (y - t) := by
  unfold fwdDist
  have h : y - (x + t) = (y - t) - x := by abel
  rw [h]

/-- If `z` lies strictly before `y` on the clockwise arc from `x`, then the
distances decompose additively. -/
lemma fwdDist_add_of_lt {x y z : ZMod A}
    (hz : fwdDist x z < fwdDist x y) :
    fwdDist x y = fwdDist x z + fwdDist z y := by
  let a := fwdDist x z
  let b := fwdDist z y
  let c := fwdDist x y
  have hsum : y - x = (z - x) + (y - z) := by abel
  have hc : c = (a + b) % A := by
    calc
      c = (y - x).val := rfl
      _ = ((z - x) + (y - z)).val := by rw [hsum]
      _ = ((z - x).val + (y - z).val) % A := ZMod.val_add _ _
      _ = (a + b) % A := rfl
  have ha_lt : a < A := fwdDist_lt x z
  have hb_lt : b < A := fwdDist_lt z y
  have hnot_le : ¬ A ≤ a + b := by
    intro hge
    have h1 : (a + b) % A = (a + b - A) % A := Nat.mod_eq_sub_mod hge
    have h2 : a + b - A < A := by omega
    have h3 : (a + b) % A = a + b - A := by rw [h1, Nat.mod_eq_of_lt h2]
    have : c = a + b - A := by rw [hc, h3]
    omega
  have hlt : a + b < A := Nat.lt_of_not_ge hnot_le
  have hc_eq : c = a + b := by rw [hc, Nat.mod_eq_of_lt hlt]
  exact hc_eq

lemma fwdDist_z_y_pos_of_lt {x y z : ZMod A}
    (hz : fwdDist x z < fwdDist x y) : 0 < fwdDist z y := by
  have hxy : 0 < fwdDist x y := lt_of_le_of_lt (Nat.zero_le _) hz
  have h := fwdDist_add_of_lt hz
  omega

/-- If `z ≠ y` and `d(z,y) < d(x,y)`, then `z` lies strictly between `x`
and `y` on the clockwise arc and distances add. -/
lemma fwdDist_lt_of_right_lt {x y z : ZMod A}
    (hzy : z ≠ y) (h : fwdDist z y < fwdDist x y) :
    fwdDist x z < fwdDist x y ∧
      fwdDist x y = fwdDist x z + fwdDist z y := by
  let r := fwdDist x z
  let b := fwdDist z y
  let L := fwdDist x y
  have hsum : y - x = (z - x) + (y - z) := by abel
  have hL : L = (r + b) % A := by
    calc
      L = (y - x).val := rfl
      _ = ((z - x) + (y - z)).val := by rw [hsum]
      _ = ((z - x).val + (y - z).val) % A := ZMod.val_add _ _
      _ = (r + b) % A := rfl
  have hr_lt : r < A := fwdDist_lt x z
  have hb_lt : b < A := fwdDist_lt z y
  have hb_pos : 0 < b := fwdDist_pos_of_ne hzy
  have hnot_le : ¬ A ≤ r + b := by
    intro hge
    have h1 : (r + b) % A = (r + b - A) % A := Nat.mod_eq_sub_mod hge
    have h2 : r + b - A < A := by omega
    have h3 : (r + b) % A = r + b - A := by rw [h1, Nat.mod_eq_of_lt h2]
    have this : L = r + b - A := by rw [hL, h3]
    omega
  have hlt : r + b < A := Nat.lt_of_not_ge hnot_le
  have hL_eq : L = r + b := by rw [hL, Nat.mod_eq_of_lt hlt]
  have hrL : r < L := by omega
  exact ⟨hrL, hL_eq⟩

/-- If `d(x, z) = 0` then `z = x`; consequently a positive distance means the
two points differ. -/
lemma fwdDist_eq_zero_imp {x y : ZMod A} (h : fwdDist x y = 0) : x = y :=
  fwdDist_eq_zero_iff.mp h

/-- The forward distance from `x` to the next point of a finite nonempty set. -/
noncomputable def forwardGap (S : Finset (ZMod A)) (x : ZMod A) : ℕ :=
  if h : (S.erase x).Nonempty then
    ((S.erase x).image (fun y => fwdDist x y)).min'
      (Finset.Nonempty.image h (fun y => fwdDist x y))
  else A

lemma forwardGap_eq_min (S : Finset (ZMod A)) (x : ZMod A)
    (h : (S.erase x).Nonempty) :
    forwardGap S x =
      ((S.erase x).image (fun y => fwdDist x y)).min'
        (Finset.Nonempty.image h (fun y => fwdDist x y)) := by
  simp [forwardGap, h]

lemma forwardGap_mem (S : Finset (ZMod A)) (x : ZMod A)
    (h : (S.erase x).Nonempty) :
    ∃ y ∈ S, y ≠ x ∧ forwardGap S x = fwdDist x y := by
  rw [forwardGap_eq_min S x h]
  have hmem := Finset.min'_mem ((S.erase x).image (fun y => fwdDist x y))
    (Finset.Nonempty.image h (fun y => fwdDist x y))
  rcases Finset.mem_image.mp hmem with ⟨y, hy, hyval⟩
  rw [Finset.mem_erase] at hy
  exact ⟨y, hy.2, hy.1, hyval.symm⟩

lemma forwardGap_le (S : Finset (ZMod A)) (x y : ZMod A)
    (h : (S.erase x).Nonempty) (hy : y ∈ S) (hne : y ≠ x) :
    forwardGap S x ≤ fwdDist x y := by
  rw [forwardGap_eq_min S x h]
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hne, hy⟩, rfl⟩

lemma forwardGap_pos (S : Finset (ZMod A)) (x : ZMod A)
    (h : (S.erase x).Nonempty) : 0 < forwardGap S x := by
  rcases forwardGap_mem S x h with ⟨y, hyS, hyx, hgap⟩
  rw [hgap]
  exact fwdDist_pos_of_ne (Ne.symm hyx)

lemma forwardGap_lt (S : Finset (ZMod A)) (x : ZMod A)
    (h : (S.erase x).Nonempty) : forwardGap S x < A := by
  rcases forwardGap_mem S x h with ⟨y, _hyS, _hyx, hgap⟩
  rw [hgap]
  exact fwdDist_lt x y

end RotationGap

/-! ## Points of a finite rotation and the gap lemma -/

section RotationLemma

variable {A : ℕ} [NeZero A]

/-- The point set `S = {l t : 0 ≤ l < n}` in `ZMod A`. -/
def rotSet (n : ℕ) (t : ZMod A) : Finset (ZMod A) :=
  (Finset.range n).image (fun l : ℕ => ((l : ℕ) : ZMod A) * t)

/-- The point `s_l = l t`. -/
def rotPt (t : ZMod A) (l : ℕ) : ZMod A := ((l : ℕ) : ZMod A) * t

lemma rotPt_zero (t : ZMod A) : rotPt t 0 = 0 := by
  simp [rotPt]

lemma rotPt_succ (t : ZMod A) (l : ℕ) : rotPt t (l + 1) = rotPt t l + t := by
  simp [rotPt, Nat.cast_add, add_mul]

lemma mem_rotSet {n : ℕ} {t : ZMod A} {l : ℕ} (hl : l < n) :
    rotPt t l ∈ rotSet n t := by
  exact Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩

lemma rotSet_mem_exists {n : ℕ} {t : ZMod A} {y : ZMod A} (hy : y ∈ rotSet n t) :
    ∃ l < n, y = rotPt t l := by
  rcases Finset.mem_image.mp hy with ⟨l, hl, hly⟩
  exact ⟨l, Finset.mem_range.mp hl, hly.symm⟩

/-- The forward gap at index `l`: distance from `s_l = l t` to the next point of
`{s_0,...,s_{n-1}}`. -/
noncomputable def rotGap (n : ℕ) (t : ZMod A) (l : ℕ) : ℕ :=
  forwardGap (rotSet n t) (rotPt t l)

lemma rotGap_eq_forwardGap (n : ℕ) (t : ZMod A) (l : ℕ) :
    rotGap n t l = forwardGap (rotSet n t) (rotPt t l) := rfl

/-- The circular rotation-gap lemma (Paper 32, Lemma `lem:rotation-gap`), with
`g_l` the forward circular distance from `s_l = l t` to the next point of
`{s_0,...,s_{n-1}}`. -/
theorem rotation_gap_core (t : ZMod A) (n : ℕ) (hn : 0 < n)
    (hdist : ∀ i j : ℕ, i < n → j < n → rotPt t i = rotPt t j → i = j)
    (hmono : ∀ i j : ℕ, i < n → j < n → i ≤ j →
      rotGap n t i ≥ rotGap n t j) :
    ∃ a b : ℕ, ∀ l : ℕ, l < n →
      rotGap n t l = a ∨ rotGap n t l = b := by
  classical
  -- helper: if there is a strict drop at index i < n-1, then 0 is strictly
  -- between s(i+1) and its next point, and no point of S lies strictly
  -- between s(i+1) and 0.
  have hdrop_props : ∀ i, i < n - 1 →
      rotGap n t (i + 1) < rotGap n t i →
      (rotGap n t (i + 1) = fwdDist (rotPt t (i + 1)) 0) ∧
        (∀ z ∈ rotSet n t, 0 < fwdDist (rotPt t (i + 1)) z →
          ¬ fwdDist (rotPt t (i + 1)) z < fwdDist (rotPt t (i + 1)) 0) := by
    intro i hi hdrop
    have hi1n : i + 1 < n := by omega
    -- `S.erase (s (i+1))` is nonempty because 0 = s 0 is a different point
    have herase_x1 : ((rotSet n t).erase (rotPt t (i + 1))).Nonempty := by
      refine ⟨rotPt t 0, ?_⟩
      rw [Finset.mem_erase]
      refine ⟨?_, mem_rotSet hn⟩
      intro hEq
      exact (by omega : 0 ≠ i + 1) (hdist 0 (i + 1) hn hi1n hEq)
    -- Arc exclusion: any y ∈ S in the open arc from s(i+1) to s(i+1)+g i
    -- is 0.
    have harc : ∀ y ∈ rotSet n t, 0 < fwdDist (rotPt t (i + 1)) y →
        fwdDist (rotPt t (i + 1)) y < rotGap n t i → y = 0 := by
      intro y hyS hypos hylt
      by_contra hy0
      have hySub : y - t ∈ rotSet n t := by
        rcases rotSet_mem_exists hyS with ⟨k, hk, hky⟩
        have hk0 : k ≠ 0 := by
          intro hk0
          subst hk0
          have : y = 0 := by rw [hky, rotPt_zero]
          exact hy0 this
        have hk1 : k - 1 < n := by omega
        have hpt : rotPt t k = rotPt t ((k - 1) + 1) := by
          rw [show (k - 1) + 1 = k by omega]
        have hcalc : y - t = rotPt t (k - 1) := by
          calc
            y - t = rotPt t k - t := by rw [hky]
            _ = rotPt t ((k - 1) + 1) - t := by rw [hpt]
            _ = (rotPt t (k - 1) + t) - t := by rw [rotPt_succ]
            _ = rotPt t (k - 1) := by abel
        rw [hcalc]
        exact mem_rotSet hk1
      have hdist_eq : fwdDist (rotPt t i) (y - t) = fwdDist (rotPt t (i + 1)) y := by
        rw [rotPt_succ, fwdDist_add_left]
      have hne_sub : y - t ≠ rotPt t i := by
        intro hEq
        have hy_eq : y = rotPt t (i + 1) := by
          calc
            y = (y - t) + t := by abel
            _ = rotPt t i + t := by rw [hEq]
            _ = rotPt t (i + 1) := by rw [rotPt_succ]
        have hzero : fwdDist (rotPt t (i + 1)) y = 0 := by
          rw [hy_eq]
          exact fwdDist_eq_zero_iff.mpr rfl
        omega
      have herase_i : ((rotSet n t).erase (rotPt t i)).Nonempty := by
        refine ⟨rotPt t (i + 1), ?_⟩
        rw [Finset.mem_erase]
        refine ⟨?_, mem_rotSet hi1n⟩
        intro hEq
        exact (by omega : i + 1 ≠ i) (hdist (i + 1) i hi1n (by omega) hEq)
      have hle := forwardGap_le (rotSet n t) (rotPt t i) (y - t) herase_i hySub hne_sub
      have hle' : rotGap n t i ≤ fwdDist (rotPt t (i + 1)) y := by
        change forwardGap (rotSet n t) (rotPt t i) ≤ fwdDist (rotPt t (i + 1)) y
        rwa [hdist_eq] at hle
      omega
    -- The next point at s(i+1) lies in the open arc, hence is 0.
    rcases forwardGap_mem (rotSet n t) (rotPt t (i + 1)) herase_x1 with
      ⟨q, hqS, hqx, hqg⟩
    have hqpos : 0 < fwdDist (rotPt t (i + 1)) q := by
      rw [← hqg]
      exact forwardGap_pos (rotSet n t) (rotPt t (i + 1)) herase_x1
    have hqlt : fwdDist (rotPt t (i + 1)) q < rotGap n t i := by
      have hdrop' : forwardGap (rotSet n t) (rotPt t (i + 1)) < rotGap n t i := hdrop
      rwa [hqg] at hdrop'
    have hq0 : q = 0 := harc q hqS hqpos hqlt
    have hg_eq : rotGap n t (i + 1) = fwdDist (rotPt t (i + 1)) 0 := by
      change forwardGap (rotSet n t) (rotPt t (i + 1)) = fwdDist (rotPt t (i + 1)) 0
      rw [hqg, hq0]
    refine ⟨hg_eq, ?_⟩
    intro z hzS hzpos hzlt
    have hzlt' : fwdDist (rotPt t (i + 1)) z < rotGap n t (i + 1) := by
      rw [hg_eq]
      exact hzlt
    have hzarc : fwdDist (rotPt t (i + 1)) z < rotGap n t i :=
      lt_trans hzlt' hdrop
    have hz0 : z = 0 := harc z hzS hzpos hzarc
    subst hz0
    exact lt_irrefl _ hzlt
  -- Now show that two strict drops are impossible.
  have hno_two_drops : ∀ i j, i < n - 1 → j < n - 1 → i < j →
      ¬ (rotGap n t (i + 1) < rotGap n t i ∧ rotGap n t (j + 1) < rotGap n t j) := by
    intro i j hi hj hij hdrops
    rcases hdrops with ⟨hdi, hdj⟩
    rcases hdrop_props i hi hdi with ⟨hgi_eq, hgi_nobetween⟩
    rcases hdrop_props j hj hdj with ⟨hgj_eq, _⟩
    have hi1n : i + 1 < n := by omega
    have hj1n : j + 1 < n := by omega
    have hjj : j < n := by omega
    have hine : i + 1 ≠ j + 1 := by omega
    have hdistinct : rotPt t (i + 1) ≠ rotPt t (j + 1) := by
      intro hEq
      exact hine (hdist (i + 1) (j + 1) hi1n hj1n hEq)
    have hmono2 : rotGap n t j ≤ rotGap n t (i + 1) := by
      simpa using hmono (i + 1) j hi1n hjj (by omega)
    have hdj' : fwdDist (rotPt t (j + 1)) 0 < rotGap n t j := by
      rw [hgj_eq] at hdj
      exact hdj
    have hlt_to_zero : fwdDist (rotPt t (j + 1)) 0 < fwdDist (rotPt t (i + 1)) 0 := by
      calc
        fwdDist (rotPt t (j + 1)) 0 < rotGap n t j := hdj'
        _ ≤ rotGap n t (i + 1) := hmono2
        _ = fwdDist (rotPt t (i + 1)) 0 := hgi_eq
    have hz_ne_zero : rotPt t (j + 1) ≠ 0 := by
      intro hEq
      have hEq' : rotPt t (j + 1) = rotPt t 0 := by
        simpa [rotPt_zero] using hEq
      exact (by omega : j + 1 ≠ 0) (hdist (j + 1) 0 hj1n hn hEq')
    have hbetween := (fwdDist_lt_of_right_lt (x := rotPt t (i + 1)) (y := 0)
      (z := rotPt t (j + 1)) hz_ne_zero hlt_to_zero).1
    have hzpos : 0 < fwdDist (rotPt t (i + 1)) (rotPt t (j + 1)) :=
      fwdDist_pos_of_ne hdistinct
    exact hgi_nobetween (rotPt t (j + 1)) (mem_rotSet hj1n) hzpos hbetween
  -- A monotone sequence with at most one strict drop takes at most two values.
  have hmono' : ∀ i j : ℕ, i < n → j < n → i ≤ j →
      rotGap n t j ≤ rotGap n t i := by
    intro i j hi hj hij
    simpa using hmono i j hi hj hij
  have hno' : ∀ i j : ℕ, i < n - 1 → j < n - 1 → i < j →
      ¬ (rotGap n t (i + 1) < rotGap n t i ∧ rotGap n t (j + 1) < rotGap n t j) :=
    hno_two_drops
  by_cases hex : ∃ i, i < n - 1 ∧ rotGap n t (i + 1) < rotGap n t i
  · rcases hex with ⟨i, hi, hgi⟩
    refine ⟨rotGap n t 0, rotGap n t (i + 1), ?_⟩
    intro l hl
    by_cases hli : l ≤ i
    · left
      have hbefore : ∀ m, m ≤ i → m < n → rotGap n t m = rotGap n t 0 := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro hm hm_n
          have hmn : m < n := by omega
          have hmi : m < i := by omega
          have hnot : ¬ rotGap n t (m + 1) < rotGap n t m := by
            intro hd
            exact hno' m i (by omega) hi hmi ⟨hd, hgi⟩
          have hle : rotGap n t (m + 1) ≤ rotGap n t m :=
            hmono' m (m + 1) hmn hm_n (by omega)
          have heq : rotGap n t (m + 1) = rotGap n t m := by omega
          rw [heq, ih (by omega) hmn]
      exact hbefore l hli hl
    · right
      have hge : i + 1 ≤ l := by omega
      have hafter : ∀ d, i + 1 + d < n →
          rotGap n t (i + 1 + d) = rotGap n t (i + 1) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hlt
          have hprev_n : i + 1 + d < n := by omega
          have hprev_lt : i + 1 + d < n - 1 := by omega
          have hnot : ¬ rotGap n t (i + 1 + d + 1) < rotGap n t (i + 1 + d) := by
            intro hd
            exact hno' i (i + 1 + d) hi hprev_lt (by omega) ⟨hgi, hd⟩
          have hle : rotGap n t (i + 1 + d + 1) ≤ rotGap n t (i + 1 + d) :=
            hmono' (i + 1 + d) (i + 1 + d + 1) hprev_n (by omega) (by omega)
          have heq : rotGap n t (i + 1 + d + 1) = rotGap n t (i + 1 + d) := by omega
          rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega]
          rw [heq, ih hprev_n]
      rcases Nat.exists_eq_add_of_le hge with ⟨d, hd_eq⟩
      rw [hd_eq]
      exact hafter d (by omega)
  · refine ⟨rotGap n t 0, rotGap n t 0, ?_⟩
    intro l hl
    left
    have hno_all : ∀ m < n - 1, ¬ rotGap n t (m + 1) < rotGap n t m := by
      intro m hm hd
      exact hex ⟨m, hm, hd⟩
    have hconst : ∀ m, m < n → rotGap n t m = rotGap n t 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hmn : m < n := by omega
        have hnot : ¬ rotGap n t (m + 1) < rotGap n t m := by
          apply hno_all m
          omega
        have hle : rotGap n t (m + 1) ≤ rotGap n t m :=
          hmono' m (m + 1) hmn hm (by omega)
        have heq : rotGap n t (m + 1) = rotGap n t m := by omega
        rw [heq, ih hmn]
    exact hconst l hl

/-- Paper 32, Lemma `lem:rotation-gap` (unbundled form). -/
theorem rotation_gap (A0 : ℕ) (Apos : 0 < A0) (t : ZMod A0) (n : ℕ) (hn : 0 < n)
    (hdist : ∀ i j : ℕ, i < n → j < n → rotPt t i = rotPt t j → i = j)
    (hmono : ∀ i j : ℕ, i < n → j < n → i ≤ j →
      rotGap n t i ≥ rotGap n t j) :
    ∃ a b : ℕ, ∀ l : ℕ, l < n →
      rotGap n t l = a ∨ rotGap n t l = b := by
  have : NeZero A0 := ⟨Nat.pos_iff_ne_zero.mp Apos⟩
  exact rotation_gap_core (A := A0) t n hn hdist hmono

end RotationLemma

/-! ## The two-corner lemma -/

section TwoCorner

/-- The linear residue map `(i,j) ↦ i a + j b (mod m)`. -/
def residueMap (m : ℕ) (a b : ℤ) (u : Mon2) : ZMod m :=
  (u.1 : ZMod m) * (a : ZMod m) + (u.2 : ZMod m) * (b : ZMod m)

lemma residueMap_zero (m : ℕ) (a b : ℤ) : residueMap m a b zero2 = 0 := by
  simp [residueMap, zero2]

lemma residueMap_add (m : ℕ) (a b : ℤ) (u v : Mon2) :
    residueMap m a b (u + v) = residueMap m a b u + residueMap m a b v := by
  simp [residueMap, Prod.fst_add, Prod.snd_add, Nat.cast_add, add_mul]
  ring

lemma residueMap_eq_nsmul (m : ℕ) (a b : ℤ) (u : Mon2) :
    residueMap m a b u = u.1 • (a : ZMod m) + u.2 • (b : ZMod m) := by
  simp [residueMap, nsmul_eq_mul]

variable {m : ℕ} [NeZero m]

/-- The cyclic subgroup generated by the first coefficient `a`. -/
def residueSubgroup (α : ZMod m) : AddSubgroup (ZMod m) :=
  AddSubgroup.zmultiples α

lemma mem_residueSubgroup_iff {α x : ZMod m} :
    x ∈ residueSubgroup α ↔ ∃ k : ℤ, k • α = x := by
  simp [residueSubgroup, AddSubgroup.mem_zmultiples_iff]

lemma card_residueSubgroup (α : ZMod m) :
    Fintype.card (residueSubgroup α) = addOrderOf α := by
  rw [residueSubgroup]
  exact Fintype.card_zmultiples

lemma nsmul_card_zmod_eq_zero (β : ZMod m) : m • β = 0 := by
  simp [nsmul_eq_mul]

lemma exists_coset_order (α β : ZMod m) :
    ∃ k : ℕ, 0 < k ∧ k • β ∈ residueSubgroup α := by
  refine ⟨m, NeZero.pos m, ?_⟩
  rw [nsmul_card_zmod_eq_zero]
  exact (residueSubgroup α).zero_mem

/-- The order `c` of the class of `β` in `ZMod m ⧸ ⟨α⟩`, realized as the least
positive `c` with `c • β ∈ ⟨α⟩`. -/
noncomputable def cosetOrder (α β : ZMod m) : ℕ :=
  Nat.find (exists_coset_order (m := m) α β)

lemma cosetOrder_pos (α β : ZMod m) : 0 < cosetOrder α β :=
  (Nat.find_spec (exists_coset_order (m := m) α β)).1

lemma cosetOrder_mem (α β : ZMod m) :
    cosetOrder α β • β ∈ residueSubgroup α :=
  (Nat.find_spec (exists_coset_order (m := m) α β)).2

lemma cosetOrder_min (α β : ZMod m) {k : ℕ} (hk : 0 < k)
    (hkmem : k • β ∈ residueSubgroup α) : cosetOrder α β ≤ k :=
  Nat.find_min' (exists_coset_order (m := m) α β) ⟨hk, hkmem⟩

lemma nsmul_mem_residueSubgroup_of_dvd {α β : ZMod m} {c d : ℕ}
    (hc : c • β ∈ residueSubgroup α) (hdvd : c ∣ d) :
    d • β ∈ residueSubgroup α := by
  rcases hdvd with ⟨l, rfl⟩
  have hdecomp : (c * l) • β = l • (c • β) := by
    rw [mul_comm, mul_smul]
  rw [hdecomp]
  exact (residueSubgroup α).nsmul_mem hc l

lemma nsmul_sub_nat_eq (β : ZMod m) {q j : ℕ} (hqj : q ≤ j) :
    (j - q) • β = j • β - q • β := by
  have hsub : j - q + q = j := Nat.sub_add_cancel hqj
  have hsplit : j • β = (j - q) • β + q • β := by
    calc
      j • β = (j - q + q) • β := congrArg (fun x : ℕ => x • β) hsub.symm
      _ = (j - q) • β + q • β := add_nsmul _ _ _
  rw [hsplit]
  abel

/-- `a • β ∈ ⟨α⟩` exactly when `cosetOrder α β ∣ a`. -/
lemma nsmul_mem_residueSubgroup_iff_dvd (α β : ZMod m) (a : ℕ) :
    a • β ∈ residueSubgroup α ↔ cosetOrder α β ∣ a := by
  let c := cosetOrder α β
  have hcpos : 0 < c := cosetOrder_pos α β
  have hcmem : c • β ∈ residueSubgroup α := cosetOrder_mem α β
  constructor
  · intro hmem
    by_cases ha : a = 0
    · subst ha; exact dvd_zero c
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha
      let d := a / c
      let r := a % c
      have ha_eq : a = c * d + r := (Nat.div_add_mod a c).symm
      have hrlt : r < c := Nat.mod_lt a hcpos
      have hdc_mem : (c * d) • β ∈ residueSubgroup α :=
        nsmul_mem_residueSubgroup_of_dvd hcmem ⟨d, rfl⟩
      have ha_decomp : a • β = r • β + (c * d) • β := by
        rw [ha_eq, add_nsmul, add_comm]
      have hr_mem : r • β ∈ residueSubgroup α := by
        have hsub : r • β = a • β - (c * d) • β := by
          rw [ha_decomp]; abel
        rw [hsub]
        exact (residueSubgroup α).sub_mem hmem hdc_mem
      by_cases hr0 : r = 0
      · have hmod : a % c = 0 := by simpa [r] using hr0
        exact Nat.dvd_of_mod_eq_zero hmod
      · have hle := cosetOrder_min α β (Nat.pos_of_ne_zero hr0) hr_mem
        omega
  · intro hdvd
    exact nsmul_mem_residueSubgroup_of_dvd hcmem hdvd

lemma mod_eq_of_mul_add {c l q : ℕ} (hq : q < c) :
    (l * c + q) % c = q := by
  induction l with
  | zero => simpa using Nat.mod_eq_of_lt hq
  | succ l ih =>
    have h : (l + 1) * c + q = (l * c + q) + c := by ring
    rw [h, Nat.add_mod]
    simp only [Nat.mod_self, Nat.add_zero]
    rw [ih, Nat.mod_eq_of_lt hq]

lemma mod_eq_of_dvd_sub {c j q : ℕ} (hq : q < c) (hqj : q ≤ j)
    (hdvd : c ∣ j - q) : j % c = q := by
  rcases hdvd with ⟨l, hl⟩
  have hj : j = l * c + q := by
    have h1 : j = (j - q) + q := (Nat.sub_add_cancel hqj).symm
    rw [h1, hl, Nat.mul_comm]
  rw [hj]
  exact mod_eq_of_mul_add hq

lemma dvd_sub_of_mod_eq {c j q : ℕ} (hq : q < c) (hmod : j % c = q) :
    c ∣ j - q := by
  have hdiv := Nat.div_add_mod j c
  rw [Nat.mul_comm c (j / c), hmod] at hdiv
  have hle : q ≤ j := by omega
  refine ⟨j / c, ?_⟩
  rw [Nat.mul_comm c (j / c)]
  omega

/-- Two rows lie in the same coset of `⟨α⟩` exactly when their indices are
congruent modulo `cosetOrder α β`. -/
lemma coset_mem_iff_modEq (α β : ZMod m) {j q : ℕ} (hq : q < cosetOrder α β) :
    j • β - q • β ∈ residueSubgroup α ↔ j % cosetOrder α β = q := by
  let c := cosetOrder α β
  by_cases hqj : q ≤ j
  · have hsub : j • β - q • β = (j - q) • β := (nsmul_sub_nat_eq β hqj).symm
    rw [hsub, nsmul_mem_residueSubgroup_iff_dvd]
    constructor
    · intro hdvd
      exact mod_eq_of_dvd_sub hq hqj hdvd
    · intro hmod
      exact dvd_sub_of_mod_eq hq hmod
  · have hjq : j < q := Nat.lt_of_not_ge hqj
    have hne : j % c ≠ q := by
      have hjc : j < c := lt_trans hjq hq
      rw [Nat.mod_eq_of_lt hjc]
      omega
    constructor
    · intro hmem
      have hneg : -(j • β - q • β) ∈ residueSubgroup α :=
        (residueSubgroup α).neg_mem hmem
      have hsub : q • β - j • β = (q - j) • β :=
        (nsmul_sub_nat_eq β (Nat.le_of_lt hjq)).symm
      have hqjmem : (q - j) • β ∈ residueSubgroup α := by
        rw [← hsub]
        have : q • β - j • β = -(j • β - q • β) := by abel
        rw [this]
        exact hneg
      have hdvd := (nsmul_mem_residueSubgroup_iff_dvd α β (q - j)).mp hqjmem
      have hpos : 0 < q - j := by omega
      have hlt : q - j < c := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · intro hmod
      exact absurd hmod hne

/-- A coset `q • β + ⟨α⟩` as a finite set. -/
noncomputable def cosetSet (α β : ZMod m) (q : ℕ) : Finset (ZMod m) := by
  classical
  exact Finset.univ.filter (fun y => y - q • β ∈ residueSubgroup α)

lemma mem_cosetSet_iff {α β : ZMod m} {q : ℕ} {y : ZMod m} :
    y ∈ cosetSet α β q ↔ y - q • β ∈ residueSubgroup α := by
  classical
  simp [cosetSet]

lemma card_cosetSet (α β : ZMod m) (q : ℕ) :
    (cosetSet α β q).card = addOrderOf α := by
  classical
  let Hset : Finset (ZMod m) := Finset.univ.filter (fun y => y ∈ residueSubgroup α)
  have hHcard : Hset.card = Fintype.card (residueSubgroup α) := by
    rw [← Fintype.card_coe Hset]
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  have himg : Hset.image (fun y : ZMod m => y + q • β) = cosetSet α β q := by
    ext z
    constructor
    · intro hzim
      rw [Finset.mem_image] at hzim
      rcases hzim with ⟨y, hy, rfl⟩
      rw [mem_cosetSet_iff]
      have hyH : y ∈ residueSubgroup α := (Finset.mem_filter.mp hy).2
      have hzy : y + q • β - q • β = y := by abel
      rwa [hzy]
    · intro hz
      rw [mem_cosetSet_iff] at hz
      refine Finset.mem_image.mpr ⟨z - q • β, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      · abel
  have hinj : Function.Injective (fun y : ZMod m => y + q • β) := by
    intro x y hxy
    have := congrArg (fun z : ZMod m => z - q • β) hxy
    simpa using this
  rw [← himg, Finset.card_image_of_injective _ hinj, hHcard, card_residueSubgroup]

/-- The image of row `j` under the linear residue map. -/
noncomputable def rowImage (m : ℕ) (X : Finset Mon2) (a b : ℤ) (j : ℕ) : Finset (ZMod m) :=
  (rowSet X j).image (fun i : ℕ => residueMap m a b (i, j))

lemma mem_rowImage_iff {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (j : ℕ) (y : ZMod m) :
    y ∈ rowImage m X a b j ↔
      ∃ i < rowWidth X j, residueMap m a b (i, j) = y := by
  unfold rowImage
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hiy⟩
    rw [rowSet_eq_range X hX] at hi
    exact ⟨i, Finset.mem_range.mp hi, hiy⟩
  · rintro ⟨i, hi, hiy⟩
    refine ⟨i, ?_, hiy⟩
    rw [rowSet_eq_range X hX]
    exact Finset.mem_range.mpr hi

lemma rowImage_card {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2)) (j : ℕ) :
    (rowImage m X a b j).card = rowWidth X j := by
  unfold rowImage
  rw [Finset.card_image_of_injOn]
  · exact rowSet_card X j
  · intro p hp q hq hpq
    rw [rowSet_eq_range X hX] at hp hq
    have hp' : p < rowWidth X j := Finset.mem_range.mp hp
    have hq' : q < rowWidth X j := Finset.mem_range.mp hq
    have hpX : (p, j) ∈ X := (mem_row_iff X hX p j).mpr hp'
    have hqX : (q, j) ∈ X := (mem_row_iff X hX q j).mpr hq'
    have heq := hinj hpX hqX hpq
    exact congrArg Prod.fst heq

lemma rowImage_subset_coset {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (j q : ℕ)
    (hq : q < cosetOrder (a : ZMod m) (b : ZMod m))
    (hjq : j % cosetOrder (a : ZMod m) (b : ZMod m) = q) :
    rowImage m X a b j ⊆ cosetSet (a : ZMod m) (b : ZMod m) q := by
  intro y hy
  rcases (mem_rowImage_iff X hX a b j y).mp hy with ⟨i, hi, hiy⟩
  rw [mem_cosetSet_iff]
  rw [← hiy, residueMap_eq_nsmul]
  have hαmem : (a : ZMod m) ∈ residueSubgroup (a : ZMod m) := by
    rw [mem_residueSubgroup_iff]
    exact ⟨1, one_zsmul _⟩
  have hconst : j • (b : ZMod m) - q • (b : ZMod m) ∈
      residueSubgroup (a : ZMod m) :=
    (coset_mem_iff_modEq (a : ZMod m) (b : ZMod m) hq).mpr hjq
  have hsub : i • (a : ZMod m) + j • (b : ZMod m) - q • (b : ZMod m) =
      i • (a : ZMod m) + (j • (b : ZMod m) - q • (b : ZMod m)) := by abel
  rw [hsub]
  exact (residueSubgroup (a : ZMod m)).add_mem
    ((residueSubgroup (a : ZMod m)).nsmul_mem hαmem i) hconst

lemma rowImage_disjoint {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2))
    {j j' : ℕ} (hjj' : j ≠ j') :
    Disjoint (rowImage m X a b j) (rowImage m X a b j') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rcases (mem_rowImage_iff X hX a b j y).mp hy with ⟨i, hi, hiy⟩
  rcases (mem_rowImage_iff X hX a b j' y).mp hy' with ⟨i', hi', hi'y⟩
  have hpX : (i, j) ∈ X := (mem_row_iff X hX i j).mpr hi
  have hqX : (i', j') ∈ X := (mem_row_iff X hX i' j').mpr hi'
  have heq : residueMap m a b (i, j) = residueMap m a b (i', j') := by
    rw [hiy, hi'y]
  have hpts := hinj hpX hqX heq
  exact hjj' (congrArg Prod.snd hpts)

/-- Rows in residue class `q mod c` are exactly the rows whose images fill the
coset `q • β + ⟨α⟩`. -/
lemma rowImage_biUnion_coset {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (hm : X.card = m)
    (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2)) (q : ℕ)
    (hq : q < cosetOrder (a : ZMod m) (b : ZMod m)) :
    ((Finset.range (height2 X)).filter
        (fun j => j % cosetOrder (a : ZMod m) (b : ZMod m) = q)).biUnion
      (fun j => rowImage m X a b j) = cosetSet (a : ZMod m) (b : ZMod m) q := by
  classical
  let c := cosetOrder (a : ZMod m) (b : ZMod m)
  let α : ZMod m := (a : ZMod m)
  let β : ZMod m := (b : ZMod m)
  -- surjectivity of the residue map from `X`
  have hmpos : 0 < m := by
    rw [← hm]
    exact Finset.card_pos.mpr ⟨zero2, hX.1⟩
  have hInjOn : Set.InjOn (residueMap m a b) (↑X : Set Mon2) := hinj
  have himageCard : (X.image (residueMap m a b)).card = m := by
    rw [Finset.card_image_of_injOn hInjOn, hm]
  have himageUniv : X.image (residueMap m a b) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himageCard, ZMod.card]
  have hsurj : ∀ y : ZMod m, ∃ p ∈ X, residueMap m a b p = y := by
    intro y
    have hy : y ∈ X.image (residueMap m a b) := by rw [himageUniv]; exact Finset.mem_univ y
    exact Finset.mem_image.mp hy
  ext y
  constructor
  · intro hy
    rcases Finset.mem_biUnion.mp hy with ⟨j, hj, hyj⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact rowImage_subset_coset X hX a b j q hq hj.2 hyj
  · intro hy
    rw [mem_cosetSet_iff] at hy
    rcases hsurj y with ⟨p, hpX, hpy⟩
    rcases p with ⟨i, j⟩
    have hij : i < rowWidth X j := (mem_row_iff X hX i j).mp hpX
    have hjlt : j < height2 X := by
      rw [← rowWidth_pos_iff_lt_height X hX]
      exact lt_of_le_of_lt (Nat.zero_le i) hij
    -- convert coset membership of `y` to `j % c = q`
    have hαmem : α ∈ residueSubgroup α := by
      rw [mem_residueSubgroup_iff]
      exact ⟨1, one_zsmul _⟩
    have hmem : y - q • β ∈ residueSubgroup α := hy
    have hsubst : y - q • β = (i • α + j • β) - q • β := by
      rw [← hpy, residueMap_eq_nsmul]
    rw [hsubst] at hmem
    have h_i : i • α ∈ residueSubgroup α := (residueSubgroup α).nsmul_mem hαmem i
    have hjqmem : j • β - q • β ∈ residueSubgroup α := by
      have hsub := (residueSubgroup α).sub_mem hmem h_i
      have heq : (i • α + j • β - q • β) - i • α = j • β - q • β := by abel
      rwa [heq] at hsub
    have hjq : j % c = q := (coset_mem_iff_modEq α β hq).mp hjqmem
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hjq⟩
    · exact (mem_rowImage_iff X hX a b j y).mpr ⟨i, hij, hpy⟩

lemma cosetRowSum {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (hm : X.card = m)
    (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2)) (q : ℕ)
    (hq : q < cosetOrder (a : ZMod m) (b : ZMod m)) :
    ∑ j ∈ (Finset.range (height2 X)).filter
        (fun j => j % cosetOrder (a : ZMod m) (b : ZMod m) = q),
      rowWidth X j = addOrderOf (a : ZMod m) := by
  classical
  let c := cosetOrder (a : ZMod m) (b : ZMod m)
  let α : ZMod m := (a : ZMod m)
  let β : ZMod m := (b : ZMod m)
  let Srows := (Finset.range (height2 X)).filter (fun j => j % c = q)
  have hdisj : (↑Srows : Set ℕ).PairwiseDisjoint (fun j => rowImage m X a b j) := by
    intro j hj k hk hjk
    exact rowImage_disjoint X hX a b hinj (by omega)
  have hbi : Srows.biUnion (fun j => rowImage m X a b j) = cosetSet α β q :=
    rowImage_biUnion_coset X hX a b hm hinj q hq
  have hcard := Finset.card_biUnion hdisj
  rw [hbi, card_cosetSet] at hcard
  have hcards : ∑ j ∈ Srows, (rowImage m X a b j).card = ∑ j ∈ Srows, rowWidth X j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact rowImage_card X hX a b hinj j
  rw [hcards] at hcard
  change ∑ j ∈ Srows, rowWidth X j = addOrderOf α
  exact hcard.symm

/-- If two sums of natural numbers are equal and one summand family dominates
the other termwise, then equality holds termwise. -/
lemma eq_of_sum_le_eq {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ s, g x ≤ f x)
    (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x hx; simp at hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at hsum
    have hle_s : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x :=
      Finset.sum_le_sum (fun x hx => hle x (Finset.mem_insert_of_mem hx))
    have hle_a : g a ≤ f a := hle a (Finset.mem_insert_self a s)
    have hfa : f a = g a := by omega
    have hs_eq : ∑ x ∈ s, f x = ∑ x ∈ s, g x := by omega
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hfa
    · exact ih (fun y hy => hle y (Finset.mem_insert_of_mem hy)) hs_eq x hxs

lemma range_mul_filter_mod_zero {n c : ℕ} (hc : 0 < c) :
    (Finset.range (n * c)).filter (fun j => j % c = 0) =
      (Finset.range n).image (fun l => l * c) := by
  ext j
  constructor
  · intro hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hdiv := Nat.div_add_mod j c
    rw [Nat.mul_comm c (j / c), hj.2] at hdiv
    refine Finset.mem_image.mpr ⟨j / c, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hge
      have hge' : n ≤ j / c := Nat.le_of_not_gt hge
      have hmul : n * c ≤ (j / c) * c := Nat.mul_le_mul_right c hge'
      omega
    · simpa using hdiv
  · intro hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨l, hl, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rw [Finset.mem_range] at hl
      exact Nat.mul_lt_mul_of_pos_right hl hc
    · have := mod_eq_of_mul_add (c := c) (l := l) (q := 0) hc
      simpa using this

lemma range_mul_add_filter_mod_zero {n c r : ℕ} (hc : 0 < c) (hr : r < c) (hrpos : 0 < r) :
    (Finset.range (n * c + r)).filter (fun j => j % c = 0) =
      (Finset.range (n + 1)).image (fun l => l * c) := by
  ext j
  constructor
  · intro hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hdiv := Nat.div_add_mod j c
    rw [Nat.mul_comm c (j / c), hj.2] at hdiv
    refine Finset.mem_image.mpr ⟨j / c, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hge
      have hge' : n + 1 ≤ j / c := Nat.le_of_not_gt hge
      have hmul : (n + 1) * c ≤ (j / c) * c := Nat.mul_le_mul_right c hge'
      have hnc : (n + 1) * c = n * c + c := by ring
      omega
    · simpa using hdiv
  · intro hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨l, hl, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rw [Finset.mem_range] at hl
      have hle : l ≤ n := by omega
      have hmul : l * c ≤ n * c := Nat.mul_le_mul_right c hle
      omega
    · have := mod_eq_of_mul_add (c := c) (l := l) (q := 0) hc
      simpa using this

lemma range_mul_add_filter_mod_r {n c r : ℕ} (hc : 0 < c) (hr : r < c) :
    (Finset.range (n * c + r)).filter (fun j => j % c = r) =
      (Finset.range n).image (fun l => l * c + r) := by
  ext j
  constructor
  · intro hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hdiv := Nat.div_add_mod j c
    rw [Nat.mul_comm c (j / c), hj.2] at hdiv
    refine Finset.mem_image.mpr ⟨j / c, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hge
      have hge' : n ≤ j / c := Nat.le_of_not_gt hge
      have hmul : n * c ≤ (j / c) * c := Nat.mul_le_mul_right c hge'
      omega
    · exact hdiv
  · intro hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨l, hl, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rw [Finset.mem_range] at hl
      have hle : l ≤ n - 1 := by omega
      have hmul : l * c ≤ (n - 1) * c := Nat.mul_le_mul_right c hle
      -- (n - 1) * c + c = n * c when n > 0; if n = 0, range n is empty
      by_cases hn : n = 0
      · omega
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hprev : (n - 1) * c + c = n * c := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
    · exact mod_eq_of_mul_add hr

lemma range_mul_filter_mod {n c s : ℕ} (hc : 0 < c) (hs : s < c) :
    (Finset.range (n * c)).filter (fun j => j % c = s) =
      (Finset.range n).image (fun l => l * c + s) := by
  ext j
  constructor
  · intro hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hdiv := Nat.div_add_mod j c
    rw [Nat.mul_comm c (j / c), hj.2] at hdiv
    refine Finset.mem_image.mpr ⟨j / c, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hge
      have hge' : n ≤ j / c := Nat.le_of_not_gt hge
      have hmul : n * c ≤ (j / c) * c := Nat.mul_le_mul_right c hge'
      omega
    · exact hdiv
  · intro hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨l, hl, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rw [Finset.mem_range] at hl
      have hle : l ≤ n - 1 := by omega
      have hmul : l * c ≤ (n - 1) * c := Nat.mul_le_mul_right c hle
      by_cases hn : n = 0
      · omega
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hprev : (n - 1) * c + c = n * c := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
    · exact mod_eq_of_mul_add hs

/-- From the coset-sum identities: `height2 X = n c`, and the row widths are
constant on blocks of `c` consecutive rows. -/
lemma block_structure {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (hm : X.card = m)
    (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2)) :
    ∃ n : ℕ, 1 ≤ n ∧ height2 X = n * cosetOrder (a : ZMod m) (b : ZMod m) ∧
      ∀ l < n, ∀ s < cosetOrder (a : ZMod m) (b : ZMod m),
        rowWidth X (l * cosetOrder (a : ZMod m) (b : ZMod m) + s) =
          rowWidth X (l * cosetOrder (a : ZMod m) (b : ZMod m)) := by
  classical
  let α : ZMod m := (a : ZMod m)
  let β : ZMod m := (b : ZMod m)
  let c : ℕ := cosetOrder α β
  let H : ℕ := height2 X
  have hcpos : 0 < c := cosetOrder_pos α β
  have hHpos : 0 < H := by
    rcases height2_spec X hX with ⟨p, hp, hpH⟩
    omega
  let n : ℕ := H / c
  let r : ℕ := H % c
  have hrlt : r < c := Nat.mod_lt H hcpos
  have hH_eq : H = n * c + r := by
    have h := Nat.div_add_mod H c
    rw [Nat.mul_comm c n] at h
    exact h.symm
  have hsum0 : ∑ j ∈ (Finset.range (n * c + r)).filter (fun j => j % c = 0),
      rowWidth X j = addOrderOf α := by
    have hraw := cosetRowSum X hX a b hm hinj 0 (by simpa [c] using hcpos)
    simpa [c, H, hH_eq] using hraw
  by_cases hr0 : r = 0
  · -- Exact division `H = n c`.
    have hHnc : H = n * c := by rw [hH_eq, hr0, Nat.add_zero]
    have hnpos : 1 ≤ n := by
      by_contra hlt
      have hnzero : n = 0 := by
        by_contra hne
        exact hlt (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne))
      rw [hnzero, Nat.zero_mul] at hHnc
      omega
    refine ⟨n, hnpos, hHnc, ?_⟩
    intro l hl s hs
    have hQ0 := range_mul_filter_mod_zero (n := n) (c := c) hcpos
    have hsum0' : ∑ j ∈ (Finset.range (n * c)).filter (fun j => j % c = 0),
        rowWidth X j = addOrderOf α := by
      simpa [hHnc, hr0] using hsum0
    have hsum0_img : ∑ l ∈ Finset.range n, rowWidth X (l * c) = addOrderOf α := by
      have h := hsum0'
      rw [hQ0] at h
      rwa [Finset.sum_image (f := fun j : ℕ => rowWidth X j)
        (g := fun l : ℕ => l * c)
        (by intro x hx y hy hxy; exact Nat.mul_right_cancel hcpos hxy)] at h
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
      have hQs := range_mul_filter_mod (n := n) (c := c) (s := s) hcpos hs
      have hsums : ∑ j ∈ (Finset.range (n * c + r)).filter
          (fun j => j % c = s), rowWidth X j = addOrderOf α := by
        have hraw := cosetRowSum X hX a b hm hinj s (by simpa [c] using hs)
        simpa [c, H, hH_eq] using hraw
      have hsums' : ∑ j ∈ (Finset.range (n * c)).filter (fun j => j % c = s),
          rowWidth X j = addOrderOf α := by
        simpa [hHnc, hr0] using hsums
      have hsums_img : ∑ l ∈ Finset.range n, rowWidth X (l * c + s) =
          addOrderOf α := by
        have h := hsums'
        rw [hQs] at h
        rwa [Finset.sum_image (f := fun j : ℕ => rowWidth X j)
          (g := fun l : ℕ => l * c + s)
          (by
            intro x hx y hy hxy
            have hxy' : x * c + s = y * c + s := hxy
            exact Nat.mul_right_cancel hcpos (Nat.add_right_cancel hxy'))] at h
      have hle : ∀ l ∈ Finset.range n, rowWidth X (l * c + s) ≤ rowWidth X (l * c) := by
        intro l hl
        apply rowWidth_mono X hX
        omega
      have heq := eq_of_sum_le_eq hle (by rw [hsum0_img, hsums_img])
      have hres := (heq l (Finset.mem_range.mpr hl)).symm
      simpa [c] using hres
  · -- `r > 0`: contradiction from comparing coset 0 with coset r.
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hQ0 := range_mul_add_filter_mod_zero (n := n) (c := c) (r := r) hcpos hrlt hrpos
    have hQr := range_mul_add_filter_mod_r (n := n) (c := c) (r := r) hcpos hrlt
    have hsum0_img : ∑ l ∈ Finset.range (n + 1), rowWidth X (l * c) =
        addOrderOf α := by
      have h := hsum0
      rw [hQ0] at h
      rwa [Finset.sum_image (f := fun j : ℕ => rowWidth X j)
        (g := fun l : ℕ => l * c)
        (by intro x hx y hy hxy; exact Nat.mul_right_cancel hcpos hxy)] at h
    have hsumr : ∑ j ∈ (Finset.range (n * c + r)).filter (fun j => j % c = r),
        rowWidth X j = addOrderOf α := by
      have hraw := cosetRowSum X hX a b hm hinj r (by simpa [c] using hrlt)
      simpa [c, H, hH_eq] using hraw
    have hsumr_img : ∑ l ∈ Finset.range n, rowWidth X (l * c + r) =
        addOrderOf α := by
      have h := hsumr
      rw [hQr] at h
      rwa [Finset.sum_image (f := fun j : ℕ => rowWidth X j)
        (g := fun l : ℕ => l * c + r)
        (by
          intro x hx y hy hxy
          have hxy' : x * c + r = y * c + r := hxy
          exact Nat.mul_right_cancel hcpos (Nat.add_right_cancel hxy'))] at h
    have hsplit : ∑ l ∈ Finset.range (n + 1), rowWidth X (l * c) =
        (∑ l ∈ Finset.range n, rowWidth X (l * c)) + rowWidth X (n * c) := by
      rw [Finset.sum_range_succ]
    have hle : ∀ l ∈ Finset.range n, rowWidth X (l * c + r) ≤ rowWidth X (l * c) := by
      intro l hl
      apply rowWidth_mono X hX
      omega
    have hle_sum : ∑ l ∈ Finset.range n, rowWidth X (l * c + r) ≤
        ∑ l ∈ Finset.range n, rowWidth X (l * c) :=
      Finset.sum_le_sum (fun l hl => hle l hl)
    have hpos_extra : 0 < rowWidth X (n * c) := by
      rw [rowWidth_pos_iff_lt_height X hX]
      omega
    omega

/-! ### The cyclic quotient `ZMod m / ⟨α⟩ ≅ ZMod A` -/

/-- Map `ZMod A → ⟨α⟩` by `z ↦ z.val • α`, where `A = addOrderOf α`. -/
noncomputable def cycMap {m : ℕ} [NeZero m] (α : ZMod m) (z : ZMod (addOrderOf α)) : ZMod m :=
  z.val • α

lemma cycMap_intCast {m : ℕ} [NeZero m] (α : ZMod m) (z : ℤ) :
    cycMap α (z : ZMod (addOrderOf α)) = z • α := by
  let A := addOrderOf α
  have hApos : 0 < A := addOrderOf_pos α
  haveI : NeZero A := ⟨Nat.pos_iff_ne_zero.mp hApos⟩
  let w : ZMod A := (z : ZMod A)
  let v : ℕ := w.val
  have hvcast : ((v : ℤ) : ZMod A) = w := by
    simpa [v, w] using (ZMod.natCast_zmod_val (n := A) w)
  have hzero : (((v : ℤ) - z : ℤ) : ZMod A) = 0 := by
    rw [Int.cast_sub, hvcast]
    exact sub_self w
  have hdvd : (A : ℤ) ∣ ((v : ℤ) - z) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((v : ℤ) - z) A).mp hzero
  rcases hdvd with ⟨q, hq⟩
  have hAsmul : A • α = 0 := addOrderOf_nsmul_eq_zero α
  have hAmul : (A : ZMod m) * α = 0 := by
    simpa [nsmul_eq_mul] using hAsmul
  have hqcast : ((((v : ℤ) - z : ℤ) : ZMod m)) =
      (A : ZMod m) * (q : ZMod m) := by
    have h := congrArg (fun t : ℤ => (t : ZMod m)) hq
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h
  have hdiffmul : ((v : ZMod m) - (z : ZMod m)) * α = 0 := by
    have hsubcast : (v : ZMod m) - (z : ZMod m) = (A : ZMod m) * (q : ZMod m) := by
      simpa [Int.cast_sub, Int.cast_natCast] using hqcast
    rw [hsubcast, mul_right_comm, hAmul, zero_mul]
  have hvz : (v : ZMod m) * α = (z : ZMod m) * α := by
    have := sub_eq_zero.mp (by simpa [sub_mul] using hdiffmul)
    exact this
  calc
    cycMap α (z : ZMod A) = v • α := rfl
    _ = (v : ZMod m) * α := by rw [nsmul_eq_mul]
    _ = (z : ZMod m) * α := hvz
    _ = z • α := (zsmul_eq_mul α z).symm

lemma cycMap_natCast {m : ℕ} [NeZero m] (α : ZMod m) (k : ℕ) :
    cycMap α (k : ZMod (addOrderOf α)) = (k % addOrderOf α) • α := by
  let A := addOrderOf α
  haveI : NeZero A := ⟨Nat.pos_iff_ne_zero.mp (addOrderOf_pos α)⟩
  simp [cycMap, A, ZMod.val_natCast]

lemma cycMap_zero {m : ℕ} [NeZero m] (α : ZMod m) :
    cycMap α (0 : ZMod (addOrderOf α)) = 0 := by
  rw [show (0 : ZMod (addOrderOf α)) = ((0 : ℤ) : ZMod (addOrderOf α)) by simp]
  rw [cycMap_intCast]
  simp

lemma nsmul_eq_imp_eq_of_lt_order {m : ℕ} [NeZero m] (α : ZMod m) {u v : ℕ}
    (hu : u < addOrderOf α) (hv : v < addOrderOf α) (h : u • α = v • α) : u = v := by
  let A := addOrderOf α
  have hApos : 0 < A := addOrderOf_pos α
  have aux : ∀ a b : ℕ, a ≤ b → a < A → b < A → a • α = b • α → a = b := by
    intro a b hab ha hb hEq
    have hsub : (b - a) • α = 0 := by
      calc
        (b - a) • α = b • α - a • α := nsmul_sub_nat_eq α hab
        _ = 0 := sub_eq_zero.mpr hEq.symm
    have hdvd : A ∣ (b - a) := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hsub
    have hlt : b - a < A := by omega
    by_cases hzero : b - a = 0
    · omega
    · have hpos : 0 < b - a := Nat.pos_of_ne_zero hzero
      have hle := Nat.le_of_dvd hpos hdvd
      omega
  rcases le_total u v with huv | hvu
  · exact aux u v huv (by simpa [A] using hu) (by simpa [A] using hv) h
  · exact (aux v u hvu (by simpa [A] using hv) (by simpa [A] using hu) h.symm).symm

lemma cycMap_injective {m : ℕ} [NeZero m] (α : ZMod m) :
    Function.Injective (cycMap α) := by
  let A := addOrderOf α
  have hApos : 0 < A := addOrderOf_pos α
  haveI : NeZero A := ⟨Nat.pos_iff_ne_zero.mp hApos⟩
  intro z1 z2 h
  have hval : z1.val • α = z2.val • α := h
  have hv_eq : z1.val = z2.val :=
    nsmul_eq_imp_eq_of_lt_order α (ZMod.val_lt z1) (ZMod.val_lt z2) hval
  exact ZMod.val_injective A hv_eq

lemma cycMap_mem_residueSubgroup {m : ℕ} [NeZero m] (α : ZMod m)
    (z : ZMod (addOrderOf α)) :
    cycMap α z ∈ residueSubgroup α := by
  have hα : α ∈ residueSubgroup α := by
    rw [mem_residueSubgroup_iff]
    exact ⟨1, one_zsmul _⟩
  exact (residueSubgroup α).nsmul_mem hα z.val

lemma exists_cycMap_eq {m : ℕ} [NeZero m] {α x : ZMod m}
    (hx : x ∈ residueSubgroup α) :
    ∃ z : ZMod (addOrderOf α), cycMap α z = x := by
  rw [mem_residueSubgroup_iff] at hx
  rcases hx with ⟨k, hk⟩
  refine ⟨(k : ZMod (addOrderOf α)), ?_⟩
  rw [cycMap_intCast, hk]

/-- Cast injectivity on representatives `< A`. -/
lemma natCast_zmod_inj_of_lt {A : ℕ} [NeZero A] {i j : ℕ}
    (hi : i < A) (hj : j < A) (h : (i : ZMod A) = (j : ZMod A)) : i = j := by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
  exact hval

/-- Cyclic interval of length `w` starting at `s`. -/
def circInterval (A : ℕ) (s : ZMod A) (w : ℕ) : Finset (ZMod A) :=
  (Finset.range w).image (fun i : ℕ => s + (i : ZMod A))

lemma mem_circInterval {A : ℕ} {s : ZMod A} {w : ℕ} {y : ZMod A} :
    y ∈ circInterval A s w ↔ ∃ i < w, y = s + (i : ZMod A) := by
  unfold circInterval
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩

lemma circInterval_card {A : ℕ} [NeZero A] (s : ZMod A) {w : ℕ} (hw : w ≤ A) :
    (circInterval A s w).card = w := by
  unfold circInterval
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiA : i < A := lt_of_lt_of_le hi hw
    have hjA : j < A := lt_of_lt_of_le hj hw
    have h1 : (i : ZMod A) = (j : ZMod A) := by
      have h2 := congrArg (fun x : ZMod A => x - s) hij
      simpa using h2
    exact natCast_zmod_inj_of_lt hiA hjA h1

/-- The image of a cyclic interval under `cycMap` is the corresponding row
image under the linear residue map. -/
lemma cycMap_rotPt_add {m : ℕ} [NeZero m] (α β : ZMod m) (c : ℕ) (tInt : ℤ)
    (ht : tInt • α = c • β) (l i : ℕ) :
    cycMap α (rotPt ((tInt : ℤ) : ZMod (addOrderOf α)) l + (i : ZMod (addOrderOf α)))
      = i • α + (l * c) • β := by
  let A := addOrderOf α
  have hcast : rotPt ((tInt : ℤ) : ZMod A) l + (i : ZMod A) =
      ((l * tInt + i : ℤ) : ZMod A) := by
    unfold rotPt
    push_cast
    ring
  rw [hcast, cycMap_intCast]
  have ht_mul : (tInt : ZMod m) * α = (c : ZMod m) * β := by
    simpa [zsmul_eq_mul, nsmul_eq_mul] using ht
  have hmain : ((l * tInt + i : ℤ) : ZMod m) * α =
      (i : ZMod m) * α + ((l * c : ℕ) : ZMod m) * β := by
    have hcastlhs : ((l * tInt + i : ℤ) : ZMod m) =
        (l : ZMod m) * (tInt : ZMod m) + (i : ZMod m) := by
      rw [Int.cast_add, Int.cast_mul]
      norm_cast
    rw [hcastlhs, add_mul, mul_assoc, ht_mul, Nat.cast_mul]
    ring
  simpa [zsmul_eq_mul, nsmul_eq_mul] using hmain

lemma interval_image_eq_rowImage {m : ℕ} [NeZero m] (X : Finset Mon2) (hX : DivClosed2 X)
    (a b : ℤ) (c : ℕ) (tInt : ℤ)
    (ht : tInt • (a : ZMod m) = c • (b : ZMod m)) (l : ℕ) :
    (circInterval (addOrderOf (a : ZMod m))
        (rotPt ((tInt : ℤ) : ZMod (addOrderOf (a : ZMod m))) l)
        (rowWidth X (l * c))).image (cycMap (a : ZMod m)) =
      rowImage m X a b (l * c) := by
  let α : ZMod m := (a : ZMod m)
  let β : ZMod m := (b : ZMod m)
  let A := addOrderOf α
  ext y
  constructor
  · intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨x, hx, rfl⟩
    rw [mem_circInterval] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [mem_rowImage_iff X hX a b (l * c) (cycMap α (rotPt ((tInt : ℤ) : ZMod A) l + (i : ZMod A)))]
    refine ⟨i, hi, ?_⟩
    rw [cycMap_rotPt_add α β c tInt (by simpa [α, β] using ht) l i,
      residueMap_eq_nsmul]
  · intro hy
    rw [mem_rowImage_iff X hX a b (l * c) y] at hy
    rcases hy with ⟨i, hi, hiy⟩
    refine Finset.mem_image.mpr ⟨rotPt ((tInt : ℤ) : ZMod A) l + (i : ZMod A), ?_, ?_⟩
    · rw [mem_circInterval]
      exact ⟨i, hi, rfl⟩
    · rw [cycMap_rotPt_add α β c tInt (by simpa [α, β] using ht) l i]
      simpa [residueMap_eq_nsmul, α, β] using hiy

/-- If a family of cyclic intervals of lengths `W_l` starting at `s_l = l t`
covers the whole circle disjointly (with `n ≥ 2`), then `W_l` is the forward
gap from `s_l` to the next start. -/
lemma rotGap_eq_of_interval_cover {A : ℕ} [NeZero A] (t : ZMod A) (n : ℕ) (hn2 : 2 ≤ n)
    (W : ℕ → ℕ)
    (hWpos : ∀ l < n, 0 < W l)
    (hWcard : ∀ l < n, (circInterval A (rotPt t l) (W l)).card = W l)
    (hdist : ∀ i j : ℕ, i < n → j < n → rotPt t i = rotPt t j → i = j)
    (hdisj : ∀ l < n, ∀ k < n, l ≠ k →
      Disjoint (circInterval A (rotPt t l) (W l)) (circInterval A (rotPt t k) (W k)))
    (hcover : ∀ z : ZMod A, ∃ l < n, z ∈ circInterval A (rotPt t l) (W l)) :
    ∀ l < n, rotGap n t l = W l := by
  classical
  intro l hl
  let S := rotSet n t
  have hS_mem : ∀ i < n, rotPt t i ∈ S := fun i hi => mem_rotSet hi
  have herase : (S.erase (rotPt t l)).Nonempty := by
    by_cases hl0 : l = 0
    · refine ⟨rotPt t 1, ?_⟩
      rw [Finset.mem_erase]
      refine ⟨?_, hS_mem 1 (by omega)⟩
      intro hEq
      subst hl0
      have h10 : (1 : ℕ) = 0 := hdist 1 0 (by omega) (by omega) hEq
      omega
    · refine ⟨rotPt t 0, ?_⟩
      rw [Finset.mem_erase]
      refine ⟨?_, hS_mem 0 (by omega)⟩
      intro hEq
      have h0l : (0 : ℕ) = l := hdist 0 l (by omega) hl hEq
      omega
  have hWle : W l ≤ A := by
    have hcardle := Finset.card_le_card (Finset.subset_univ (circInterval A (rotPt t l) (W l)))
    rw [hWcard l hl, Finset.card_univ, ZMod.card] at hcardle
    exact hcardle
  have hWlt : W l < A := by
    by_contra hnot
    have hAle : A ≤ W l := Nat.le_of_not_gt hnot
    have hW_eq : W l = A := le_antisymm hWle hAle
    have huniv : circInterval A (rotPt t l) (W l) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [hWcard l hl, hW_eq, Finset.card_univ, ZMod.card]
    have hkexists : ∃ k < n, k ≠ l := by
      by_cases hl0 : l = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    rcases hkexists with ⟨k, hk, hkl⟩
    have hmemk : rotPt t k ∈ circInterval A (rotPt t k) (W k) := by
      rw [mem_circInterval]
      exact ⟨0, hWpos k hk, by simp⟩
    have hmeml : rotPt t k ∈ circInterval A (rotPt t l) (W l) := by
      rw [huniv]
      exact Finset.mem_univ _
    exact Finset.disjoint_left.mp (hdisj l hl k hk hkl.symm) hmeml hmemk
  have hlower_y : ∀ y ∈ S, y ≠ rotPt t l → W l ≤ fwdDist (rotPt t l) y := by
    intro y hyS hyne
    rcases rotSet_mem_exists hyS with ⟨k, hk, hky⟩
    have hkl : k ≠ l := by
      intro hEq
      apply hyne
      rw [hky, hEq]
    by_contra hnot
    have hlt : fwdDist (rotPt t l) y < W l := Nat.lt_of_not_ge hnot
    have hsne : rotPt t l ≠ y := Ne.symm hyne
    have hyI : y ∈ circInterval A (rotPt t l) (W l) := by
      rw [mem_circInterval]
      refine ⟨fwdDist (rotPt t l) y, hlt, ?_⟩
      have hsub : y - rotPt t l = (fwdDist (rotPt t l) y : ZMod A) := by
        unfold fwdDist
        exact (ZMod.natCast_zmod_val (n := A) (y - rotPt t l)).symm
      rw [← hsub]
      abel
    have hyIk : y ∈ circInterval A (rotPt t k) (W k) := by
      rw [mem_circInterval]
      exact ⟨0, hWpos k hk, by simp [hky]⟩
    exact Finset.disjoint_left.mp (hdisj l hl k hk hkl.symm) hyI hyIk
  -- find a next start at distance exactly W l
  let x : ZMod A := rotPt t l + (W l : ZMod A)
  rcases hcover x with ⟨k, hk, hxI⟩
  rw [mem_circInterval] at hxI
  rcases hxI with ⟨r, hr, hxr⟩
  have hkr : k ≠ l := by
    intro hEq
    have hxr' : x = rotPt t l + (r : ZMod A) := by
      simpa [hEq] using hxr
    have hWr : (W l : ZMod A) = (r : ZMod A) := by
      have hx1 : rotPt t l + (W l : ZMod A) = rotPt t l + (r : ZMod A) := by
        calc
          rotPt t l + (W l : ZMod A) = x := rfl
          _ = rotPt t l + (r : ZMod A) := hxr'
      exact add_left_cancel hx1
    have hrW : r < W l := by simpa [hEq] using hr
    have hEqW : W l = r := natCast_zmod_inj_of_lt hWlt (lt_trans hrW hWlt) hWr
    omega
  have hr0 : r = 0 := by
    by_contra hrne
    have hrpos : 0 < r := Nat.pos_of_ne_zero hrne
    have hW1 : 1 ≤ W l := hWpos l hl
    have hmem_l : rotPt t l + ((W l - 1 : ℕ) : ZMod A) ∈
        circInterval A (rotPt t l) (W l) := by
      rw [mem_circInterval]
      refine ⟨W l - 1, by omega, rfl⟩
    have hmem_k : rotPt t l + ((W l - 1 : ℕ) : ZMod A) ∈
        circInterval A (rotPt t k) (W k) := by
      rw [mem_circInterval]
      refine ⟨r - 1, by omega, ?_⟩
      -- x = s_l + W_l = s_k + r; subtract 1
      have hWdec : (W l : ZMod A) = ((W l - 1 : ℕ) : ZMod A) + 1 := by
        have hnat : (W l - 1) + 1 = W l := Nat.sub_add_cancel hW1
        have hcast : ((W l : ℕ) : ZMod A) = (((W l - 1) + 1 : ℕ) : ZMod A) :=
          congrArg (fun n : ℕ => (n : ZMod A)) hnat.symm
        simpa [Nat.cast_add, Nat.cast_one] using hcast
      have hrdec : (r : ZMod A) = ((r - 1 : ℕ) : ZMod A) + 1 := by
        have hnat : (r - 1) + 1 = r := Nat.sub_add_cancel hrpos
        have hcast : ((r : ℕ) : ZMod A) = (((r - 1) + 1 : ℕ) : ZMod A) :=
          congrArg (fun n : ℕ => (n : ZMod A)) hnat.symm
        simpa [Nat.cast_add, Nat.cast_one] using hcast
      -- hxr : x = s_k + r, with x = s_l + W_l
      have hEq : rotPt t l + (((W l - 1 : ℕ) : ZMod A) + 1) =
          rotPt t k + (((r - 1 : ℕ) : ZMod A) + 1) := by
        calc
          rotPt t l + (((W l - 1 : ℕ) : ZMod A) + 1) =
              rotPt t l + (W l : ZMod A) := by rw [hWdec]
          _ = rotPt t k + (r : ZMod A) := hxr
          _ = rotPt t k + (((r - 1 : ℕ) : ZMod A) + 1) := by rw [hrdec]
      have hEq' : rotPt t l + ((W l - 1 : ℕ) : ZMod A) =
          rotPt t k + ((r - 1 : ℕ) : ZMod A) := by
        have h1 : rotPt t l + ((W l - 1 : ℕ) : ZMod A) + 1 =
            rotPt t k + ((r - 1 : ℕ) : ZMod A) + 1 := by
          simpa [add_assoc] using hEq
        exact add_right_cancel h1
      exact hEq'
    exact Finset.disjoint_left.mp (hdisj l hl k hk hkr.symm) hmem_l hmem_k
  have hx_eq : x = rotPt t k := by
    rw [hxr, hr0]
    simp
  have hdist_eq : fwdDist (rotPt t l) (rotPt t k) = W l := by
    unfold fwdDist
    have hdiff : rotPt t k - rotPt t l = (W l : ZMod A) := by
      rw [← hx_eq]
      dsimp [x]
      abel
    rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt hWlt]
  have hkne_l : rotPt t l ≠ rotPt t k := by
    intro hEq
    have hkl_eq : k = l := hdist k l hk hl hEq.symm
    exact hkr hkl_eq
  have hle : forwardGap S (rotPt t l) ≤ W l := by
    have := forwardGap_le S (rotPt t l) (rotPt t k) herase (hS_mem k hk) hkne_l.symm
    rwa [hdist_eq] at this
  have hge : W l ≤ forwardGap S (rotPt t l) := by
    rcases forwardGap_mem S (rotPt t l) herase with ⟨y, hyS, hyne, hgy⟩
    rw [hgy]
    exact hlower_y y hyS hyne
  change forwardGap S (rotPt t l) = W l
  exact le_antisymm hle hge

/-- Row-width half of Paper 32, Lemma `lem:two-corner`. -/
lemma two_corner_rowWidths (m : ℕ) (X : Finset Mon2) (hX : DivClosed2 X)
    (hm : X.card = m) (a b : ℤ)
    (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2)) :
    RowWidthsAtMostTwo X := by
  classical
  have hmpos : 0 < m := by
    rw [← hm]
    exact Finset.card_pos.mpr ⟨zero2, hX.1⟩
  haveI : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hmpos⟩
  let α : ZMod m := (a : ZMod m)
  let β : ZMod m := (b : ZMod m)
  let c : ℕ := cosetOrder α β
  have hcpos : 0 < c := cosetOrder_pos α β
  rcases block_structure X hX a b hm hinj with ⟨n, hnpos, hH, hblock⟩
  have hH' : height2 X = n * c := by simpa [c] using hH
  have hblock' : ∀ l < n, ∀ s < c,
      rowWidth X (l * c + s) = rowWidth X (l * c) := by
    intro l hl s hs
    have := hblock l hl s (by simpa [c] using hs)
    simpa [c] using this
  by_cases hn1 : n = 1
  · refine ⟨rowWidth X 0, rowWidth X 0, ?_⟩
    intro j hj
    left
    have hjlt : j < c := by
      rw [hH'] at hj
      simpa [hn1] using hj
    have h0 := hblock' 0 (by omega) j hjlt
    simpa using h0
  · have hn2 : 2 ≤ n := by omega
    let A := addOrderOf α
    have hApos : 0 < A := addOrderOf_pos α
    haveI : NeZero A := ⟨Nat.pos_iff_ne_zero.mp hApos⟩
    rcases mem_residueSubgroup_iff.mp (cosetOrder_mem α β) with ⟨tInt, htInt⟩
    have ht : tInt • (a : ZMod m) = c • (b : ZMod m) := htInt
    let t : ZMod A := (tInt : ZMod A)
    let W : ℕ → ℕ := fun l => rowWidth X (l * c)
    have hImg : ∀ l < n,
        (circInterval A (rotPt t l) (W l)).image (cycMap α) =
          rowImage m X a b (l * c) := by
      intro l hl
      have hraw := interval_image_eq_rowImage X hX a b c tInt ht l
      simpa [A, t, W, α, β, c] using hraw
    have hWpos : ∀ l < n, 0 < W l := by
      intro l hl
      dsimp [W]
      rw [rowWidth_pos_iff_lt_height X hX, hH']
      exact Nat.mul_lt_mul_of_pos_right hl hcpos
    have hWcard : ∀ l < n, (circInterval A (rotPt t l) (W l)).card = W l := by
      intro l hl
      calc
        (circInterval A (rotPt t l) (W l)).card =
            ((circInterval A (rotPt t l) (W l)).image (cycMap α)).card :=
          (Finset.card_image_of_injective _ (cycMap_injective α)).symm
        _ = (rowImage m X a b (l * c)).card := by rw [hImg l hl]
        _ = rowWidth X (l * c) := rowImage_card X hX a b hinj (l * c)
        _ = W l := rfl
    have hdisj : ∀ l < n, ∀ k < n, l ≠ k →
        Disjoint (circInterval A (rotPt t l) (W l))
          (circInterval A (rotPt t k) (W k)) := by
      intro l hl k hk hlk
      rw [Finset.disjoint_left]
      intro z hzl hzk
      have hzrow_l : cycMap α z ∈ rowImage m X a b (l * c) := by
        rw [← hImg l hl]
        exact Finset.mem_image.mpr ⟨z, hzl, rfl⟩
      have hzrow_k : cycMap α z ∈ rowImage m X a b (k * c) := by
        rw [← hImg k hk]
        exact Finset.mem_image.mpr ⟨z, hzk, rfl⟩
      have hrows_ne : l * c ≠ k * c := by
        intro heq
        exact hlk (Nat.mul_right_cancel hcpos heq)
      exact Finset.disjoint_left.mp (rowImage_disjoint X hX a b hinj hrows_ne)
        hzrow_l hzrow_k
    have hdist : ∀ i j : ℕ, i < n → j < n → rotPt t i = rotPt t j → i = j := by
      intro i j hi hj hij
      by_contra hne
      have hmem_i : rotPt t i ∈ circInterval A (rotPt t i) (W i) := by
        rw [mem_circInterval]
        exact ⟨0, hWpos i hi, by simp⟩
      have hmem_j : rotPt t i ∈ circInterval A (rotPt t j) (W j) := by
        rw [mem_circInterval]
        refine ⟨0, hWpos j hj, ?_⟩
        simpa using hij
      exact Finset.disjoint_left.mp (hdisj i hi j hj hne) hmem_i hmem_j
    have hcover : ∀ z : ZMod A, ∃ l < n, z ∈ circInterval A (rotPt t l) (W l) := by
      intro z
      have hz_H : cycMap α z ∈ residueSubgroup α := cycMap_mem_residueSubgroup α z
      have hz_coset : cycMap α z ∈ cosetSet α β 0 := by
        rw [mem_cosetSet_iff]
        simpa using hz_H
      have hbi := rowImage_biUnion_coset X hX a b hm hinj 0 (by simpa [c] using hcpos)
      have hz_union : cycMap α z ∈
          ((Finset.range (height2 X)).filter (fun j => j % c = 0)).biUnion
            (fun j => rowImage m X a b j) := by
        rw [show ((Finset.range (height2 X)).filter (fun j => j % c = 0)).biUnion
              (fun j => rowImage m X a b j) = cosetSet α β 0 from
          by simpa [c] using hbi]
        exact hz_coset
      rcases Finset.mem_biUnion.mp hz_union with ⟨j, hj, hjrow⟩
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hQ0 := range_mul_filter_mod_zero (n := n) (c := c) hcpos
      have hQeq : (Finset.range (height2 X)).filter (fun j => j % c = 0) =
          (Finset.range n).image (fun l => l * c) := by
        simpa [hH'] using hQ0
      have hjimg : j ∈ (Finset.range n).image (fun l => l * c) := by
        rw [← hQeq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩
      rcases Finset.mem_image.mp hjimg with ⟨l, hlmem, hjl⟩
      have hl : l < n := Finset.mem_range.mp hlmem
      refine ⟨l, hl, ?_⟩
      have hjrow' : cycMap α z ∈ rowImage m X a b (l * c) := by
        rw [hjl]
        exact hjrow
      have hzimg : cycMap α z ∈ (circInterval A (rotPt t l) (W l)).image (cycMap α) := by
        rw [hImg l hl]
        exact hjrow'
      rcases Finset.mem_image.mp hzimg with ⟨x, hxI, hxz⟩
      have hxz' : x = z := cycMap_injective α hxz
      rwa [hxz'] at hxI
    have hrotGap := rotGap_eq_of_interval_cover (A := A) t n hn2 W
      hWpos hWcard hdist hdisj hcover
    have hmono : ∀ i j : ℕ, i < n → j < n → i ≤ j →
        rotGap n t i ≥ rotGap n t j := by
      intro i j hi hj hij
      rw [hrotGap i hi, hrotGap j hj]
      dsimp [W]
      exact rowWidth_mono X hX (Nat.mul_le_mul_right c hij)
    have hrn := rotation_gap_core (A := A) t n (by omega) hdist hmono
    rcases hrn with ⟨u, v, huv⟩
    refine ⟨u, v, ?_⟩
    intro j hj
    rw [hH'] at hj
    let l := j / c
    let s := j % c
    have hs : s < c := Nat.mod_lt j hcpos
    have hl : l < n := by
      dsimp [l]
      by_contra hnot
      have hge : n ≤ j / c := Nat.le_of_not_gt hnot
      have hmul : n * c ≤ (j / c) * c := Nat.mul_le_mul_right c hge
      have hdiv := Nat.div_add_mod j c
      rw [Nat.mul_comm c (j / c)] at hdiv
      omega
    have hj_eq : j = l * c + s := by
      dsimp [l, s]
      have hdiv := Nat.div_add_mod j c
      rw [Nat.mul_comm c (j / c)] at hdiv
      exact hdiv.symm
    rw [hj_eq, hblock' l hl s hs]
    have h := huv l hl
    rw [hrotGap l hl] at h
    exact h

end TwoCorner

section DivsetMatching

/-- Endpoint set of a (possibly looped) edge, represented by an ordered pair. -/
def endpts2 (e : Mon2 × Mon2) : Finset Mon2 := {e.1, e.2}

/-- An edge of the divisor-set graph `G(X)`. -/
def IsEdge2 (X : Finset Mon2) (e : Mon2 × Mon2) : Prop :=
  e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ zero2 ∧ e.2 ≠ zero2 ∧ e.1 + e.2 ∈ X

noncomputable def EdgeFinset2 (X : Finset Mon2) : Finset (Mon2 × Mon2) := by
  classical
  exact (X.product X).filter
    (fun e => e.1 ≠ zero2 ∧ e.2 ≠ zero2 ∧ e.1 + e.2 ∈ X)

lemma mem_EdgeFinset2 {X : Finset Mon2} {e : Mon2 × Mon2} :
    e ∈ EdgeFinset2 X ↔ IsEdge2 X e := by
  classical
  unfold EdgeFinset2 IsEdge2
  have hmem : e ∈ X.product X ↔ e.1 ∈ X ∧ e.2 ∈ X := Finset.mem_product
  rw [Finset.mem_filter, hmem]
  tauto

/-- A matching of `G(X)`: pairwise endpoint-disjoint edges (loops allowed). -/
def IsMatching2 (X : Finset Mon2) (M : Finset (Mon2 × Mon2)) : Prop :=
  (∀ e ∈ M, IsEdge2 X e) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (endpts2 e) (endpts2 f)

/-- Number of vertices covered by a matching. -/
def covered2 (M : Finset (Mon2 × Mon2)) : ℕ :=
  (M.biUnion endpts2).card

/-- Vertex-matching number `vm(G(X))`. -/
noncomputable def vm2 (X : Finset Mon2) : ℕ :=
  (EdgeFinset2 X).powerset.sup
    (fun M => if IsMatching2 X M then covered2 M else 0)

lemma covered2_le_vm2 {X : Finset Mon2} {M : Finset (Mon2 × Mon2)}
    (hM : IsMatching2 X M) : covered2 M ≤ vm2 X := by
  classical
  unfold vm2
  have hsub : M ⊆ EdgeFinset2 X := by
    intro e he
    exact mem_EdgeFinset2.mpr (hM.1 e he)
  have hmem : M ∈ (EdgeFinset2 X).powerset := Finset.mem_powerset.mpr hsub
  have hEq : (if IsMatching2 X M then covered2 M else 0) = covered2 M := if_pos hM
  rw [← hEq]
  exact Finset.le_sup (f := fun N : Finset (Mon2 × Mon2) =>
    if IsMatching2 X N then covered2 N else 0) hmem

/-- Lexicographic order on exponent pairs, used only to orient non-loop edges. -/
def lexLe (u v : Mon2) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2)

lemma lexLe_total (u v : Mon2) : lexLe u v ∨ lexLe v u := by
  unfold lexLe
  by_cases h : u.1 < v.1
  · exact Or.inl (Or.inl h)
  · by_cases heq : u.1 = v.1
    · rcases le_total u.2 v.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨heq, h2⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
    · exact Or.inr (Or.inl (by omega))

lemma lexLe_antisymm {u v : Mon2} (h1 : lexLe u v) (h2 : lexLe v u) : u = v := by
  unfold lexLe at h1 h2
  rcases h1 with hlt | ⟨he1, hle1⟩ <;> rcases h2 with hlt2 | ⟨he2, hle2⟩
  · omega
  · omega
  · omega
  · ext <;> omega

/-- Generic complement matching inside a finite set `S` with corner `c`. -/
lemma complement_matching {X S : Finset Mon2} {c : Mon2}
    (hcX : c ∈ X)
    (hSX : ∀ u ∈ S, u ∈ X)
    (hSne0 : ∀ u ∈ S, u ≠ zero2)
    (hc_ne0 : ∀ u ∈ S, c - u ≠ zero2)
    (hScomp : ∀ u ∈ S, c - u ∈ S)
    (hinvol : ∀ u ∈ S, c - (c - u) = u)
    (hsum : ∀ u ∈ S, u + (c - u) = c) :
    ∃ M : Finset (Mon2 × Mon2),
      IsMatching2 X M ∧ (∀ e ∈ M, endpts2 e ⊆ S) ∧ covered2 M = S.card := by
  classical
  let Sf : Finset Mon2 := S.filter (fun u => lexLe u (c - u))
  let M : Finset (Mon2 × Mon2) := Sf.image (fun u => (u, c - u))
  have hM_edges : ∀ e ∈ M, IsEdge2 X e := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    have huS : u ∈ S := hu.1
    have hcs : c - u ∈ S := hScomp u huS
    refine ⟨hSX u huS, hSX (c - u) hcs, hSne0 u huS, hc_ne0 u huS, ?_⟩
    rw [hsum u huS]
    exact hcX
  have hM_endpts : ∀ e ∈ M, endpts2 e ⊆ S := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    intro x hx
    simp only [endpts2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu.1
    · exact hScomp u hu.1
  have hM_disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (endpts2 e) (endpts2 f) := by
    intro e he f hf hne
    rw [Finset.mem_image] at he hf
    rcases he with ⟨u, hu, rfl⟩
    rcases hf with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hu hw
    have huS : u ∈ S := hu.1
    have hwS : w ∈ S := hw.1
    rw [Finset.disjoint_left]
    intro x hxe hxf
    simp only [endpts2, Finset.mem_insert, Finset.mem_singleton] at hxe hxf
    rcases hxe with hxu | hxcu <;> rcases hxf with hxw | hxcw
    · -- x = u = w
      have huw : u = w := hxu.symm.trans hxw
      have hEq : (u, c - u) = (w, c - w) := by rw [huw]
      exact hne hEq
    · -- x = u = c - w
      have hcw_eq_u : c - w = u := hxcw.symm.trans hxu
      have hcu_eq_w : c - u = w := by
        rw [← hxu, hxcw]
        exact hinvol w hwS
      have hlex1 : lexLe u w := by
        have h := hu.2
        simpa [hcu_eq_w] using h
      have hlex2 : lexLe w u := by
        have h := hw.2
        simpa [hcw_eq_u] using h
      have huw : u = w := lexLe_antisymm hlex1 hlex2
      have hEq : (u, c - u) = (w, c - w) := by rw [huw]
      exact hne hEq
    · -- x = c - u = w
      have hw_eq_cu : w = c - u := hxw.symm.trans hxcu
      have hcw_eq_u : c - w = u := by
        rw [hw_eq_cu]
        exact hinvol u huS
      have hlex1 : lexLe w u := by
        have h := hw.2
        simpa [hcw_eq_u] using h
      have hlex2 : lexLe u w := by
        have h := hu.2
        simpa [hw_eq_cu] using h
      have huw : w = u := lexLe_antisymm hlex1 hlex2
      have hEq : (u, c - u) = (w, c - w) := by rw [huw]
      exact hne hEq
    · -- c - u = c - w
      have hcu_eq : c - u = c - w := hxcu.symm.trans hxcw
      have huw : u = w := by
        have h := congrArg (fun z : Mon2 => c - z) hcu_eq
        simpa [hinvol u huS, hinvol w hwS] using h
      have hEq : (u, c - u) = (w, c - w) := by rw [huw]
      exact hne hEq
  have hM_cov : covered2 M = S.card := by
    unfold covered2
    have hb : M.biUnion endpts2 = S := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_biUnion] at hx
        rcases hx with ⟨e, he, hxe⟩
        exact hM_endpts e he hxe
      · intro hxS
        have hwS : c - x ∈ S := hScomp x hxS
        by_cases hle : lexLe x (c - x)
        · have hxf : x ∈ Sf := Finset.mem_filter.mpr ⟨hxS, hle⟩
          have hmem : (x, c - x) ∈ M := Finset.mem_image.mpr ⟨x, hxf, rfl⟩
          rw [Finset.mem_biUnion]
          refine ⟨(x, c - x), hmem, ?_⟩
          simp [endpts2]
        · have hle' : lexLe (c - x) x := by
            rcases lexLe_total x (c - x) with h | h
            · exact absurd h hle
            · exact h
          have hwf : c - x ∈ Sf := by
            refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
            simpa [hinvol x hxS] using hle'
          have hmem : (c - x, c - (c - x)) ∈ M :=
            Finset.mem_image.mpr ⟨c - x, hwf, rfl⟩
          have hpair : (c - x, c - (c - x)) = (c - x, x) := by rw [hinvol x hxS]
          rw [hpair] at hmem
          rw [Finset.mem_biUnion]
          refine ⟨(c - x, x), hmem, ?_⟩
          simp [endpts2]
    rw [hb]
  exact ⟨M, ⟨hM_edges, hM_disj⟩, hM_endpts, hM_cov⟩

/-- The points of row `j` below width `r`. -/
def rowRect (r j : ℕ) : Finset Mon2 :=
  (Finset.range r).image (fun i : ℕ => (i, j))

/-- A union of full rows of width `r` indexed by `J`. -/
def rectRows (r : ℕ) (J : Finset ℕ) : Finset Mon2 :=
  J.biUnion (fun j => rowRect r j)

lemma mem_rowRect {r j : ℕ} {p : Mon2} :
    p ∈ rowRect r j ↔ p.1 < r ∧ p.2 = j := by
  unfold rowRect
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨p.1, Finset.mem_range.mpr hp1, ?_⟩
    ext <;> simp [hp2]

lemma mem_rectRows {r : ℕ} {J : Finset ℕ} {p : Mon2} :
    p ∈ rectRows r J ↔ p.1 < r ∧ p.2 ∈ J := by
  unfold rectRows
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    rw [mem_rowRect] at hp
    exact ⟨hp.1, by rw [hp.2]; exact hj⟩
  · rintro ⟨hp1, hpJ⟩
    exact ⟨p.2, hpJ, (mem_rowRect).mpr ⟨hp1, rfl⟩⟩

lemma rectRows_card (r : ℕ) (J : Finset ℕ) :
    (rectRows r J).card = J.card * r := by
  classical
  unfold rectRows
  rw [Finset.card_biUnion]
  · have hrowcard : ∀ j : ℕ, (rowRect r j).card = r := by
      intro j
      unfold rowRect
      rw [Finset.card_image_of_injOn]
      · simp
      · intro x hx y hy hxy
        exact congrArg Prod.fst hxy
    simp_rw [hrowcard]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  · intro j hj k hk hjk
    change Disjoint (rowRect r j) (rowRect r k)
    rw [Finset.disjoint_left]
    intro p hpj hpk
    rw [mem_rowRect] at hpj hpk
    exact hjk (hpj.2.symm.trans hpk.2)

lemma card_eq_sum_rowWidth (X : Finset Mon2) (hX : DivClosed2 X) :
    X.card = ∑ j ∈ Finset.range (height2 X), rowWidth X j := by
  classical
  let rows : Finset ℕ := Finset.range (height2 X)
  have hXeq : X = rows.biUnion (fun j => rowRect (rowWidth X j) j) := by
    ext p
    constructor
    · intro hp
      have hpj : p.2 < height2 X := by
        rw [← rowWidth_pos_iff_lt_height X hX]
        have := (mem_row_iff X hX p.1 p.2).mp hp
        exact lt_of_le_of_lt (Nat.zero_le _) this
      refine Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_range.mpr hpj, ?_⟩
      exact (mem_rowRect).mpr ⟨(mem_row_iff X hX p.1 p.2).mp hp, rfl⟩
    · intro hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨j, hj, hpj⟩
      rw [Finset.mem_range] at hj
      rw [mem_rowRect] at hpj
      have hp' : p = (p.1, j) := by ext <;> simp [hpj.2]
      rw [hp']
      exact (mem_row_iff X hX p.1 j).mpr hpj.1
  conv_lhs => rw [hXeq]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    have hrowcard : (rowRect (rowWidth X j) j).card = rowWidth X j := by
      unfold rowRect
      rw [Finset.card_image_of_injOn]
      · simp
      · intro x hx y hy hxy
        exact congrArg Prod.fst hxy
    exact hrowcard
  · intro j hj k hk hjk
    change Disjoint (rowRect (rowWidth X j) j) (rowRect (rowWidth X k) k)
    rw [Finset.disjoint_left]
    intro p hpj hpk
    rw [mem_rowRect] at hpj hpk
    exact hjk (hpj.2.symm.trans hpk.2)

/-- Classification of the row widths when they take at most two values. -/
lemma rowWidth_shape (X : Finset Mon2) (hX : DivClosed2 X)
    (h2 : RowWidthsAtMostTwo X) :
    (∃ r H : ℕ, 1 ≤ r ∧ 1 ≤ H ∧ height2 X = H ∧
        ∀ j < H, rowWidth X j = r) ∨
      (∃ r s h H : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ h ∧ h < H ∧
        height2 X = H ∧
        (∀ j < h, rowWidth X j = r + s) ∧
        (∀ j : ℕ, h ≤ j → j < H → rowWidth X j = r)) := by
  classical
  let H := height2 X
  have hHpos : 0 < H := by
    rcases height2_spec X hX with ⟨p, hp, hp1⟩
    omega
  let u := rowWidth X 0
  let v := rowWidth X (H - 1)
  have hvleu : v ≤ u := rowWidth_mono X hX (by omega)
  have hmid : ∀ j < H, v ≤ rowWidth X j ∧ rowWidth X j ≤ u := by
    intro j hj
    constructor
    · exact rowWidth_mono X hX (by omega)
    · exact rowWidth_mono X hX (by omega)
  by_cases huv : u = v
  · left
    refine ⟨u, H, ?_, by omega, rfl, ?_⟩
    · have hu_pos : 0 < u := by
        dsimp [u]
        rw [rowWidth_pos_iff_lt_height X hX]
        omega
      omega
    · intro j hj
      have := hmid j hj
      omega
  · right
    have huv_lt : v < u := lt_of_le_of_ne hvleu (Ne.symm huv)
    have hex : ∃ j, j < H ∧ rowWidth X j = v := ⟨H - 1, by omega, rfl⟩
    let h := Nat.find hex
    have hspec : h < H ∧ rowWidth X h = v := Nat.find_spec hex
    have hhlt : h < H := hspec.1
    have hwh : rowWidth X h = v := hspec.2
    have hh1 : 1 ≤ h := by
      by_contra hnot
      have hh0 : h = 0 := by omega
      rw [hh0] at hwh
      exact huv (by dsimp [u, v] at hwh ⊢; omega)
    have hvpos : 0 < v := by
      rw [← hwh]
      rw [rowWidth_pos_iff_lt_height X hX]
      exact hhlt
    -- identify the two values supplied by `RowWidthsAtMostTwo` with `u,v`
    have hvals : ∀ j < H, rowWidth X j = u ∨ rowWidth X j = v := by
      rcases h2 with ⟨a, b, hab⟩
      have hu_ab : u = a ∨ u = b := hab 0 hHpos
      have hv_ab : v = a ∨ v = b := hab (H - 1) (by omega)
      have htrans : ∀ x : ℕ, (x = a ∨ x = b) → x = u ∨ x = v := by
        intro x hx
        rcases hu_ab with hua | hub <;> rcases hv_ab with hva | hvb
        · exfalso; apply huv; rw [hua, hva]
        · rcases hx with hxa | hxb
          · left; exact hxa.trans hua.symm
          · right; exact hxb.trans hvb.symm
        · rcases hx with hxa | hxb
          · right; exact hxa.trans hva.symm
          · left; exact hxb.trans hub.symm
        · exfalso; apply huv; rw [hub, hvb]
      intro j hj
      exact htrans (rowWidth X j) (hab j hj)
    refine ⟨v, u - v, h, H, hvpos, by omega, hh1, hhlt, rfl, ?_, ?_⟩
    · intro j hj
      have hw := hvals j (lt_trans hj hhlt)
      rcases hw with hwu | hwv
      · have : u = v + (u - v) := by omega
        omega
      · exfalso
        have hp : j < H ∧ rowWidth X j = v := ⟨lt_trans hj hhlt, hwv⟩
        exact Nat.find_min hex hj hp
    · intro j hhj hjH
      have hle : rowWidth X j ≤ v := by
        have := rowWidth_mono X hX (show h ≤ j from hhj)
        rwa [hwh] at this
      have hge : v ≤ rowWidth X j := (hmid j hjH).1
      omega

/-- Complement matching in a full `r × H` rectangle, excluding the two corners
`(0,0)` and `(r-1,H-1)`. -/
lemma rectRows_complement_match {X : Finset Mon2} (r H : ℕ) (hr : 1 ≤ r) (hH : 1 ≤ H)
    (hsub : rectRows r (Finset.range H) ⊆ X)
    (hcard2 : 2 ≤ (rectRows r (Finset.range H)).card) :
    ∃ M : Finset (Mon2 × Mon2),
      IsMatching2 X M ∧
      covered2 M = (rectRows r (Finset.range H)).card - 2 ∧
      (∀ e ∈ M, endpts2 e ⊆ rectRows r (Finset.range H)) := by
  classical
  let R := rectRows r (Finset.range H)
  let c : Mon2 := (r - 1, H - 1)
  let S : Finset Mon2 := (R.erase zero2).erase c
  have hzeroR : zero2 ∈ R := by
    rw [mem_rectRows]
    change 0 < r ∧ (0 : ℕ) ∈ Finset.range H
    exact ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hcR : c ∈ R := by
    rw [mem_rectRows]
    exact ⟨by dsimp [c]; omega, Finset.mem_range.mpr (by dsimp [c]; omega)⟩
  have hc_ne_zero : c ≠ zero2 := by
    intro hceq
    have hr1 : r = 1 := by
      have := congrArg Prod.fst hceq
      dsimp [c, zero2] at this
      omega
    have hH1 : H = 1 := by
      have := congrArg Prod.snd hceq
      dsimp [c, zero2] at this
      omega
    have hRcard : R.card = 1 := by
      dsimp [R]
      rw [rectRows_card]
      simp [hr1, hH1]
    have hRcard2 : 2 ≤ R.card := hcard2
    omega
  have hScard : S.card = R.card - 2 := by
    have hc_mem : c ∈ R.erase zero2 :=
      Finset.mem_erase.mpr ⟨hc_ne_zero, hcR⟩
    have h1 : (R.erase zero2).card = R.card - 1 :=
      Finset.card_erase_of_mem hzeroR
    have h2 : S.card = (R.erase zero2).card - 1 :=
      Finset.card_erase_of_mem hc_mem
    omega
  have hcoords : ∀ u ∈ S, u.1 < r ∧ u.2 < H := by
    intro u hu
    have h1 : u ∈ R.erase zero2 := (Finset.mem_erase.mp hu).2
    have huR : u ∈ R := (Finset.mem_erase.mp h1).2
    have hmem := (mem_rectRows).mp huR
    exact ⟨hmem.1, Finset.mem_range.mp hmem.2⟩
  have hSX : ∀ u ∈ S, u ∈ X := by
    intro u hu
    have h1 : u ∈ R.erase zero2 := (Finset.mem_erase.mp hu).2
    exact hsub ((Finset.mem_erase.mp h1).2)
  have hSne0 : ∀ u ∈ S, u ≠ zero2 := by
    intro u hu
    have h1 : u ∈ R.erase zero2 := (Finset.mem_erase.mp hu).2
    exact (Finset.mem_erase.mp h1).1
  have hc_ne0 : ∀ u ∈ S, c - u ≠ zero2 := by
    intro u hu hEq
    have huc : u ≠ c := (Finset.mem_erase.mp hu).1
    have huc_c := hcoords u hu
    have h1 : c.1 - u.1 = 0 := by
      have := congrArg Prod.fst hEq
      simpa [c, zero2] using this
    have h2 : c.2 - u.2 = 0 := by
      have := congrArg Prod.snd hEq
      simpa [c, zero2] using this
    have hueq : u = c := by
      ext <;> dsimp [c] at * <;> omega
    exact huc hueq
  have hScomp : ∀ u ∈ S, c - u ∈ S := by
    intro u hu
    have huc : u ≠ c := (Finset.mem_erase.mp hu).1
    have h1 : u ∈ R.erase zero2 := (Finset.mem_erase.mp hu).2
    have hu0 : u ≠ zero2 := (Finset.mem_erase.mp h1).1
    have huc_coords := hcoords u hu
    have hcuR : c - u ∈ R := by
      rw [mem_rectRows]
      refine ⟨?_, Finset.mem_range.mpr ?_⟩ <;> dsimp [c] <;> omega
    have hcu_ne0 : c - u ≠ zero2 := hc_ne0 u hu
    have hcu_nec : c - u ≠ c := by
      intro hEq
      have h1 : c.1 - u.1 = c.1 := by
        have := congrArg Prod.fst hEq
        simpa [c] using this
      have h2 : c.2 - u.2 = c.2 := by
        have := congrArg Prod.snd hEq
        simpa [c] using this
      have huz : u = zero2 := by
        ext <;> simp [zero2] <;> dsimp [c] at * <;> omega
      exact hu0 huz
    exact Finset.mem_erase.mpr ⟨hcu_nec, Finset.mem_erase.mpr ⟨hcu_ne0, hcuR⟩⟩
  have hinvol : ∀ u ∈ S, c - (c - u) = u := by
    intro u hu
    have hc := hcoords u hu
    ext <;> dsimp [c] <;> omega
  have hsum : ∀ u ∈ S, u + (c - u) = c := by
    intro u hu
    have hc := hcoords u hu
    ext <;> dsimp [c] <;> omega
  have hcX : c ∈ X := hsub hcR
  rcases complement_matching (X := X) (S := S) (c := c) hcX hSX hSne0 hc_ne0
      hScomp hinvol hsum with ⟨M, hM, hMend, hMcov⟩
  refine ⟨M, hM, ?_, ?_⟩
  · rw [hMcov, hScard]
  · intro e he x hx
    have hxS : x ∈ S := hMend e he hx
    have h1 : x ∈ R.erase zero2 := (Finset.mem_erase.mp hxS).2
    exact (Finset.mem_erase.mp h1).2

/-- Complement matching inside the upper band `0 ≤ i < r`,
`h ≤ j < H - h`, relative to the tall corner `(r-1,H-1)`. -/
lemma band_complement_match {X : Finset Mon2} (r H h : ℕ)
    (hr : 1 ≤ r) (hh1 : 1 ≤ h) (hgt : 2 * h < H)
    (hsub : rectRows r (Finset.range H) ⊆ X) :
    ∃ M : Finset (Mon2 × Mon2),
      IsMatching2 X M ∧
      covered2 M = (Finset.Ico h (H - h)).card * r ∧
      (∀ e ∈ M, endpts2 e ⊆ rectRows r (Finset.Ico h (H - h))) := by
  classical
  let T := rectRows r (Finset.Ico h (H - h))
  let c : Mon2 := (r - 1, H - 1)
  have hTsubR : T ⊆ rectRows r (Finset.range H) := by
    intro p hp
    rw [mem_rectRows] at hp ⊢
    refine ⟨hp.1, Finset.mem_range.mpr ?_⟩
    rw [Finset.mem_Ico] at hp
    omega
  have hTX : ∀ u ∈ T, u ∈ X := fun u hu => hsub (hTsubR hu)
  have hTcoords : ∀ u ∈ T, u.1 < r ∧ h ≤ u.2 ∧ u.2 < H - h := by
    intro u hu
    rw [mem_rectRows] at hu
    rw [Finset.mem_Ico] at hu
    exact ⟨hu.1, hu.2.1, hu.2.2⟩
  have hTne0 : ∀ u ∈ T, u ≠ zero2 := by
    intro u hu hEq
    have hu2 := (hTcoords u hu).2.1
    have := congrArg Prod.snd hEq
    simp [zero2] at this
    omega
  have hc_ne0 : ∀ u ∈ T, c - u ≠ zero2 := by
    intro u hu hEq
    have hu2 := (hTcoords u hu).2.2
    have h2 : c.2 - u.2 = 0 := by
      have := congrArg Prod.snd hEq
      simpa [c, zero2] using this
    dsimp [c] at h2
    omega
  have hTcomp : ∀ u ∈ T, c - u ∈ T := by
    intro u hu
    have hcoords := hTcoords u hu
    rw [mem_rectRows]
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [c] <;> omega
  have hinvol : ∀ u ∈ T, c - (c - u) = u := by
    intro u hu
    have hcoords := hTcoords u hu
    ext <;> dsimp [c] <;> omega
  have hsum : ∀ u ∈ T, u + (c - u) = c := by
    intro u hu
    have hcoords := hTcoords u hu
    ext <;> dsimp [c] <;> omega
  have hcX : c ∈ X := by
    apply hsub
    rw [mem_rectRows]
    exact ⟨by dsimp [c]; omega, Finset.mem_range.mpr (by dsimp [c]; omega)⟩
  rcases complement_matching (X := X) (S := T) (c := c) hcX hTX hTne0 hc_ne0
      hTcomp hinvol hsum with ⟨M, hM, hMend, hMcov⟩
  refine ⟨M, hM, ?_, ?_⟩
  · rw [hMcov]
    dsimp [T]
    rw [rectRows_card]
  · intro e he
    exact hMend e he

/-- Matching bound `3 vm(G(X)) ≥ 2(|X|-3)` under the at-most-two-row-widths
hypothesis (the conclusion of the two-corner lemma). -/
lemma matching_two_corner_rowWidths (X : Finset Mon2) (hX : DivClosed2 X)
    (h2 : RowWidthsAtMostTwo X) :
    3 * vm2 X ≥ 2 * (X.card - 3) := by
  classical
  by_cases hsmall : X.card ≤ 2
  · have hrhs : 2 * (X.card - 3) = 0 := by omega
    rw [hrhs]
    exact Nat.zero_le _
  · have hcard3 : 3 ≤ X.card := by omega
    rcases rowWidth_shape X hX h2 with hrect | htwo
    · rcases hrect with ⟨r, H, hr, hH, hHeight, hwidth⟩
      -- show `X = rectRows r (range H)`
      have hRX : rectRows r (Finset.range H) = X := by
        ext p
        constructor
        · intro hp
          rw [mem_rectRows] at hp
          rw [Finset.mem_range] at hp
          rw [mem_row_iff X hX p.1 p.2, hwidth p.2 hp.2]
          exact hp.1
        · intro hp
          have hpj : p.2 < H := by
            have := (mem_row_iff X hX p.1 p.2).mp hp
            have hpos : 0 < rowWidth X p.2 := lt_of_le_of_lt (Nat.zero_le _) this
            rw [rowWidth_pos_iff_lt_height X hX] at hpos
            omega
          rw [mem_rectRows]
          refine ⟨?_, Finset.mem_range.mpr hpj⟩
          have hp' := (mem_row_iff X hX p.1 p.2).mp hp
          rw [hwidth p.2 hpj] at hp'
          exact hp'
      have hsub : rectRows r (Finset.range H) ⊆ X := by rw [hRX]
      have hRcard : (rectRows r (Finset.range H)).card = X.card := by rw [hRX]
      have hcard2 : 2 ≤ (rectRows r (Finset.range H)).card := by omega
      rcases rectRows_complement_match r H hr hH hsub hcard2 with ⟨M, hM, hcov, _⟩
      have hle := covered2_le_vm2 hM
      omega
    · rcases htwo with ⟨r, s, h, H, hr, hs, hh1, hhlt, hHeight, hwidthTop, hwidthBot⟩
      have hHpos : 0 < H := by omega
      -- card of X
      have hcard_sum : X.card = r * H + s * h := by
        rw [card_eq_sum_rowWidth X hX, hHeight]
        have hsplitH : H = h + (H - h) := by omega
        rw [hsplitH, Finset.sum_range_add]
        have htop : ∑ j ∈ Finset.range h, rowWidth X j = h * (r + s) := by
          have : ∀ j ∈ Finset.range h, rowWidth X j = r + s := by
            intro j hj
            exact hwidthTop j (Finset.mem_range.mp hj)
          rw [Finset.sum_congr rfl this]
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hbot : ∑ k ∈ Finset.range (H - h), rowWidth X (h + k) = (H - h) * r := by
          have : ∀ k ∈ Finset.range (H - h), rowWidth X (h + k) = r := by
            intro k hk
            rw [Finset.mem_range] at hk
            exact hwidthBot (h + k) (by omega) (by omega)
          rw [Finset.sum_congr rfl this]
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [htop, hbot]
        ring
      -- tall rectangle subset
      let Tall := rectRows r (Finset.range H)
      have hTall_sub : Tall ⊆ X := by
        intro p hp
        rw [mem_rectRows] at hp
        rw [Finset.mem_range] at hp
        rw [mem_row_iff X hX p.1 p.2]
        have hge : r ≤ rowWidth X p.2 := by
          by_cases hph : p.2 < h
          · rw [hwidthTop p.2 hph]; omega
          · rw [hwidthBot p.2 (by omega) hp.2]
        exact lt_of_lt_of_le hp.1 hge
      let Bottom := rectRows (r + s) (Finset.range h)
      have hBottom_sub : Bottom ⊆ X := by
        intro p hp
        rw [mem_rectRows] at hp
        rw [Finset.mem_range] at hp
        rw [mem_row_iff X hX p.1 p.2]
        rw [hwidthTop p.2 hp.2]
        exact hp.1
      -- case 1: tall rectangle matching
      let a := r * H
      let b := s * h
      let c := r * h
      have hcard_eq : X.card = a + b := by
        simpa [a, b] using hcard_sum
      have hTall_card : Tall.card = a := by
        dsimp [Tall, a]
        rw [rectRows_card]
        simp [Finset.card_range, Nat.mul_comm]
      have hBottom_card : Bottom.card = b + c := by
        dsimp [Bottom, b, c]
        rw [rectRows_card]
        simp [Finset.card_range, Nat.mul_comm, Nat.add_mul]
        ring
      by_cases hcase1 : 2 * b ≤ a
      · have hTall_card2 : 2 ≤ Tall.card := by
          rw [hTall_card]
          dsimp [a, b] at hcase1
          have hbpos : 0 < b := by
            dsimp [b]
            exact Nat.mul_pos (by omega) (by omega)
          omega
        rcases rectRows_complement_match r H hr (by omega) hTall_sub hTall_card2 with ⟨M, hM, hcov, _⟩
        rw [hTall_card] at hcov
        have hle := covered2_le_vm2 hM
        rw [hcard_eq]
        omega
      · by_cases hcase2 : b + 3 * c ≥ 2 * a
        · have hBottom_card2 : 2 ≤ Bottom.card := by
            rw [hBottom_card]
            have hb1 : 1 ≤ b := by
              dsimp [b]
              have := Nat.mul_pos (by omega : 0 < s) (by omega : 0 < h)
              omega
            have hc1 : 1 ≤ c := by
              dsimp [c]
              have := Nat.mul_pos (by omega : 0 < r) (by omega : 0 < h)
              omega
            omega
          rcases rectRows_complement_match (r + s) h (by omega) hh1 hBottom_sub hBottom_card2 with
            ⟨M, hM, hcov, _⟩
          rw [hBottom_card] at hcov
          have hle := covered2_le_vm2 hM
          rw [hcard_eq]
          omega
        · -- case 3: bottom plus band
          push_neg at hcase1 hcase2
          -- derive `H > 2h` and `3c ≤ a+b`
          have hgt : 2 * h < H := by
            have hlt : 2 * c < a := by
              have ha2b : a < 2 * b := by omega
              have hb3c : b + 3 * c < 2 * a := by omega
              omega
            have hmul : r * (2 * h) < r * H := by
              dsimp [a, c] at hlt
              nlinarith
            exact (Nat.mul_lt_mul_left hr).mp hmul
          have hab : 3 * c ≤ a + b := by
            by_contra hnot
            have hlt : a + b < 3 * c := by omega
            -- b > a/2 and a+b<3c imply a<2c, contradict a>2c from above
            have hac : 2 * c < a := by
              have hlt2 : b + 3 * c < 2 * a := by omega
              have ha2b : a < 2 * b := by omega
              omega
            omega
          -- bottom matching and band matching
          have hBottom_card2 : 2 ≤ Bottom.card := by
            rw [hBottom_card]
            have hb1 : 1 ≤ b := by
              dsimp [b]
              have := Nat.mul_pos (by omega : 0 < s) (by omega : 0 < h)
              omega
            have hc1 : 1 ≤ c := by
              dsimp [c]
              have := Nat.mul_pos (by omega : 0 < r) (by omega : 0 < h)
              omega
            omega
          rcases rectRows_complement_match (r + s) h (by omega) hh1 hBottom_sub hBottom_card2 with
            ⟨M2, hM2, hcov2, hM2end⟩
          rcases band_complement_match r H h hr hh1 hgt hTall_sub with
            ⟨M3, hM3, hcov3, hM3end⟩
          -- endpoint disjointness of bottom and band
          let T := rectRows r (Finset.Ico h (H - h))
          have hBTdisj : Disjoint Bottom T := by
            rw [Finset.disjoint_left]
            intro p hpB hpT
            rw [mem_rectRows] at hpB hpT
            rw [Finset.mem_range] at hpB
            rw [Finset.mem_Ico] at hpT
            omega
          -- union matching
          have hM2end' : ∀ e ∈ M2, endpts2 e ⊆ Bottom := hM2end
          have hM3end' : ∀ e ∈ M3, endpts2 e ⊆ T := hM3end
          have hUnion_edges : ∀ e ∈ M2 ∪ M3, IsEdge2 X e := by
            intro e he
            rw [Finset.mem_union] at he
            rcases he with he | he
            · exact hM2.1 e he
            · exact hM3.1 e he
          have hUnion_disj : ∀ e ∈ M2 ∪ M3, ∀ f ∈ M2 ∪ M3, e ≠ f →
              Disjoint (endpts2 e) (endpts2 f) := by
            intro e he f hf hne
            rw [Finset.mem_union] at he hf
            rcases he with heM2 | heM3 <;> rcases hf with hfM2 | hfM3
            · exact hM2.2 e heM2 f hfM2 hne
            · rw [Finset.disjoint_left]
              intro x hxe hxf
              exact Finset.disjoint_left.mp hBTdisj (hM2end' e heM2 hxe) (hM3end' f hfM3 hxf)
            · rw [Finset.disjoint_left]
              intro x hxe hxf
              exact Finset.disjoint_left.mp hBTdisj (hM2end' f hfM2 hxf) (hM3end' e heM3 hxe)
            · exact hM3.2 e heM3 f hfM3 hne
          have hUnion_cov : covered2 (M2 ∪ M3) = covered2 M2 + covered2 M3 := by
            unfold covered2
            rw [Finset.union_biUnion]
            rw [Finset.card_union_of_disjoint]
            rw [Finset.disjoint_left]
            intro x hx2 hx3
            rw [Finset.mem_biUnion] at hx2 hx3
            rcases hx2 with ⟨e, he, hxe⟩
            rcases hx3 with ⟨f, hf, hxf⟩
            exact Finset.disjoint_left.mp hBTdisj (hM2end' e he hxe) (hM3end' f hf hxf)
          have hUnion_match : IsMatching2 X (M2 ∪ M3) := ⟨hUnion_edges, hUnion_disj⟩
          have hle := covered2_le_vm2 hUnion_match
          rw [hUnion_cov, hcov2, hcov3] at hle
          rw [hBottom_card] at hle
          -- compute band card
          have hIco_card : (Finset.Ico h (H - h)).card = H - 2 * h := by
            rw [Nat.card_Ico]
            omega
          rw [hIco_card] at hle
          -- hle : (b+c-2) + (H-2h)*r ≤ vm2 X
          -- rewrite (H-2h)*r = a - 2c
          have hband_eq : (H - 2 * h) * r = a - 2 * c := by
            dsimp [a, c]
            have hsub : H - 2 * h + 2 * h = H := Nat.sub_add_cancel (le_of_lt hgt)
            have hsum : (H - 2 * h) * r + 2 * (h * r) = r * H := by
              calc
                (H - 2 * h) * r + 2 * (h * r) =
                    (H - 2 * h) * r + (2 * h) * r := by ring
                _ = (H - 2 * h + 2 * h) * r := by rw [Nat.add_mul]
                _ = H * r := by rw [hsub]
                _ = r * H := by ring
            have hcomm : h * r = r * h := Nat.mul_comm h r
            omega
          rw [hband_eq] at hle
          have hbm : 2 ≤ b + c := by
            have hb1 : 1 ≤ b := by
              dsimp [b]
              have := Nat.mul_pos (by omega : 0 < s) (by omega : 0 < h)
              omega
            have hc1 : 1 ≤ c := by
              dsimp [c]
              have := Nat.mul_pos (by omega : 0 < r) (by omega : 0 < h)
              omega
            omega
          have hac : 2 * c ≤ a := by omega
          have hle' : a + b - c - 2 ≤ vm2 X := by
            have heq : b + c - 2 + (a - 2 * c) = a + b - c - 2 := by omega
            rwa [heq] at hle
          have h3ab : 3 ≤ a + b := by omega
          rw [hcard_eq]
          omega

end DivsetMatching

section MaximalAndDrops

/-- A row at which the row-width sequence drops (including the final drop to
zero after the last row). -/
def DropRow (X : Finset Mon2) (j : ℕ) : Prop :=
  j < height2 X ∧
    (j + 1 = height2 X ∨ rowWidth X (j + 1) < rowWidth X j)

noncomputable def dropSet (X : Finset Mon2) : Finset ℕ := by
  classical
  exact (Finset.range (height2 X)).filter (DropRow X)

lemma mem_dropSet {X : Finset Mon2} {j : ℕ} :
    j ∈ dropSet X ↔ DropRow X j := by
  classical
  unfold dropSet
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro hd; exact ⟨hd.1, hd⟩

lemma isMaximal2_of_dropRow (X : Finset Mon2) (hX : DivClosed2 X) {j : ℕ}
    (hd : DropRow X j) : IsMaximal2 X (rowWidth X j - 1, j) := by
  have hwpos : 0 < rowWidth X j := (rowWidth_pos_iff_lt_height X hX j).mpr hd.1
  have hmem : (rowWidth X j - 1, j) ∈ X := by
    rw [mem_row_iff X hX]
    omega
  refine ⟨hmem, ?_⟩
  intro v hv hle1 hle2
  by_cases hvj : v.2 = j
  · have hv1 : v.1 < rowWidth X j := by
      have h := (mem_row_iff X hX v.1 v.2).mp hv
      simpa [hvj] using h
    ext <;> simp
    · omega
    · exact hvj
  · have hvj_ge : j ≤ v.2 := hle2
    have hvj_lt : v.2 < height2 X := by
      have hv1' := (mem_row_iff X hX v.1 v.2).mp hv
      have hpos : 0 < rowWidth X v.2 := lt_of_le_of_lt (Nat.zero_le _) hv1'
      exact (rowWidth_pos_iff_lt_height X hX v.2).mp hpos
    have hvj_gt : j < v.2 := by omega
    have hmono : rowWidth X v.2 ≤ rowWidth X (j + 1) :=
      rowWidth_mono X hX (by omega)
    have hdrop_lt : rowWidth X (j + 1) < rowWidth X j := by
      rcases hd.2 with heq | hlt
      · omega
      · exact hlt
    have hv1lt : v.1 < rowWidth X v.2 := (mem_row_iff X hX v.1 v.2).mp hv
    omega

lemma dropRow_of_isMaximal2 (X : Finset Mon2) (hX : DivClosed2 X) {u : Mon2}
    (hu : IsMaximal2 X u) :
    u = (rowWidth X u.2 - 1, u.2) ∧ DropRow X u.2 := by
  have hmem : u ∈ X := hu.1
  have hu1lt : u.1 < rowWidth X u.2 := (mem_row_iff X hX u.1 u.2).mp hmem
  have hwpos : 0 < rowWidth X u.2 := lt_of_le_of_lt (Nat.zero_le _) hu1lt
  have hujlt : u.2 < height2 X := (rowWidth_pos_iff_lt_height X hX u.2).mp hwpos
  have hu1_eq : u.1 = rowWidth X u.2 - 1 := by
    by_contra hne
    have hlt2 : u.1 + 1 < rowWidth X u.2 := by omega
    have hdom : (u.1 + 1, u.2) ∈ X := (mem_row_iff X hX _ _).mpr hlt2
    have heq := hu.2 (u.1 + 1, u.2) hdom (by omega) (by omega)
    have hfirst := congrArg Prod.fst heq
    dsimp at hfirst
    omega
  have hueq : u = (rowWidth X u.2 - 1, u.2) := by
    ext <;> simp [hu1_eq]
  refine ⟨hueq, ⟨hujlt, ?_⟩⟩
  by_cases hnext : u.2 + 1 = height2 X
  · exact Or.inl hnext
  · right
    have hnextlt : u.2 + 1 < height2 X := by omega
    have hmono := rowWidth_mono X hX (show u.2 ≤ u.2 + 1 by omega)
    by_contra hnot
    have heq : rowWidth X (u.2 + 1) = rowWidth X u.2 := by omega
    have hdom : (u.1, u.2 + 1) ∈ X := (mem_row_iff X hX u.1 (u.2 + 1)).mpr (by
      rw [heq]
      exact hu1lt)
    have hEq := hu.2 (u.1, u.2 + 1) hdom (by omega) (by omega)
    have hsecond := congrArg Prod.snd hEq
    dsimp at hsecond
    omega

/-- Every positive row width occurs at a drop row. -/
lemma rowWidth_eq_at_drop (X : Finset Mon2) (hX : DivClosed2 X) {j : ℕ}
    (hj : j < height2 X) :
    ∃ k, k ∈ dropSet X ∧ rowWidth X j = rowWidth X k := by
  classical
  let H := height2 X
  have hex : ∃ k, j ≤ k ∧ k < H ∧ DropRow X k := by
    refine ⟨H - 1, by omega, by omega, ?_⟩
    exact ⟨by omega, Or.inl (by omega)⟩
  let k := Nat.find hex
  have hspec := Nat.find_spec hex
  have hjk : j ≤ k := hspec.1
  have hkH : k < H := hspec.2.1
  have hkdrop : DropRow X k := hspec.2.2
  refine ⟨k, mem_dropSet.mpr (by simpa [H] using hkdrop), ?_⟩
  have hconst : ∀ d, j + d ≤ k → rowWidth X (j + d) = rowWidth X j := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      have hltH : j + d < H := by omega
      have hnotdrop : ¬ DropRow X (j + d) := by
        intro hdrow
        have hk_le : k ≤ j + d := Nat.find_min' hex ⟨by omega, hltH, hdrow⟩
        omega
      have hnotLt : ¬ rowWidth X (j + d + 1) < rowWidth X (j + d) := by
        intro hlt
        exact hnotdrop ⟨hltH, Or.inr hlt⟩
      have hmono := rowWidth_mono X hX (show j + d ≤ j + d + 1 by omega)
      have heq : rowWidth X (j + d + 1) = rowWidth X (j + d) := by omega
      have hrewrite : j + (d + 1) = j + d + 1 := by omega
      rw [hrewrite, heq, hprev]
  have hjk' : j + (k - j) = k := by omega
  have hkval := hconst (k - j) (by omega)
  rw [hjk'] at hkval
  exact hkval.symm

lemma atMostTwoMaximal_of_rowWidths (X : Finset Mon2) (hX : DivClosed2 X)
    (h2 : RowWidthsAtMostTwo X) : AtMostTwoMaximal X := by
  classical
  rcases rowWidth_shape X hX h2 with hrect | htwo
  · rcases hrect with ⟨r, H, hr, hH, hHeight, hwidth⟩
    refine ⟨(r - 1, H - 1), (r - 1, H - 1), ?_⟩
    intro u hu
    rcases dropRow_of_isMaximal2 X hX hu with ⟨hueq, hdrop⟩
    have hujltH : u.2 < H := by rw [← hHeight]; exact hdrop.1
    have hnext : u.2 + 1 = H := by
      by_cases hEq : u.2 + 1 = height2 X
      · omega
      · exfalso
        have hlt := hdrop.2.resolve_left hEq
        have hu2ltH : u.2 < H := hujltH
        have hnltH : u.2 + 1 < H := by omega
        have hw0 := hwidth u.2 hu2ltH
        have hw1 := hwidth (u.2 + 1) hnltH
        omega
    have hu2 : u.2 = H - 1 := by omega
    have hrew : u = (r - 1, H - 1) := by
      rw [hueq, hu2, hwidth (H - 1) (by omega)]
    exact Or.inl hrew
  · rcases htwo with ⟨r, s, h, H, hr, hs, hh1, hhlt, hHeight, hwidthTop, hwidthBot⟩
    refine ⟨(r + s - 1, h - 1), (r - 1, H - 1), ?_⟩
    intro u hu
    rcases dropRow_of_isMaximal2 X hX hu with ⟨hueq, hdrop⟩
    have hujltH : u.2 < H := by rw [← hHeight]; exact hdrop.1
    by_cases hnext : u.2 + 1 = H
    · right
      have hu2 : u.2 = H - 1 := by omega
      have hrow : rowWidth X (H - 1) = r := hwidthBot (H - 1) (by omega) (by omega)
      rw [hueq, hu2, hrow]
    · left
      have hnltH : u.2 + 1 < H := by omega
      have hEqHeight : ¬ u.2 + 1 = height2 X := by rw [hHeight]; exact hnext
      have hlt := hdrop.2.resolve_left hEqHeight
      have hu2lt_h : u.2 < h := by
        by_contra hge
        push_neg at hge
        have hw0 := hwidthBot u.2 hge hujltH
        have hw1 := hwidthBot (u.2 + 1) (by omega) hnltH
        omega
      have hu2_eq : u.2 = h - 1 := by
        by_contra hne
        have hlt_h1 : u.2 + 1 < h := by omega
        have hw0 := hwidthTop u.2 hu2lt_h
        have hw1 := hwidthTop (u.2 + 1) hlt_h1
        omega
      have hrow : rowWidth X (h - 1) = r + s := hwidthTop (h - 1) (by omega)
      rw [hueq, hu2_eq, hrow]

lemma rowWidthsAtMostTwo_of_atMostTwoMaximal (X : Finset Mon2) (hX : DivClosed2 X)
    (hM : AtMostTwoMaximal X) : RowWidthsAtMostTwo X := by
  classical
  have hHpos : 0 < height2 X := by
    rcases height2_spec X hX with ⟨p, hp, hp1⟩
    omega
  rcases hM with ⟨m1, m2, hmax⟩
  have hdrop_card : (dropSet X).card ≤ 2 := by
    let φ : ℕ → Mon2 := fun j => (rowWidth X j - 1, j)
    have hinj : Set.InjOn φ (↑(dropSet X)) := by
      intro a ha b hb hab
      exact congrArg Prod.snd hab
    have himcard : ((dropSet X).image φ).card = (dropSet X).card :=
      Finset.card_image_of_injOn hinj
    have hsub : (dropSet X).image φ ⊆ ({m1, m2} : Finset Mon2) := by
      intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨j, hj, rfl⟩
      have hdrop : DropRow X j := mem_dropSet.mp hj
      have hmaxu := isMaximal2_of_dropRow X hX hdrop
      rcases hmax _ hmaxu with h | h <;> simp [φ, h]
    have hle := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := m1) (b := m2)
    omega
  let V := (Finset.range (height2 X)).image (rowWidth X)
  have hVsub : V ⊆ (dropSet X).image (rowWidth X) := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨j, hj, rfl⟩
    have hjlt : j < height2 X := Finset.mem_range.mp hj
    rcases rowWidth_eq_at_drop X hX hjlt with ⟨k, hk, hjk⟩
    exact Finset.mem_image.mpr ⟨k, hk, hjk.symm⟩
  have hVcard : V.card ≤ 2 := by
    have hle1 := Finset.card_le_card hVsub
    have hle2 := Finset.card_image_le (s := dropSet X) (f := rowWidth X)
    omega
  have hVne : V.Nonempty := by
    have hne : (Finset.range (height2 X)).Nonempty :=
      Finset.nonempty_range_iff.mpr (by omega)
    exact hne.image _
  have hVpos : 0 < V.card := Finset.card_pos.mpr hVne
  have hcases : V.card = 1 ∨ V.card = 2 := by omega
  rcases hcases with h1 | h2
  · rcases (Finset.card_eq_one.mp h1) with ⟨a, ha⟩
    refine ⟨a, a, ?_⟩
    intro j hj
    have hv : rowWidth X j ∈ V := by
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    rw [ha, Finset.mem_singleton] at hv
    exact Or.inl hv
  · rcases (Finset.card_eq_two.mp h2) with ⟨a, b, hab, hset⟩
    refine ⟨a, b, ?_⟩
    intro j hj
    have hv : rowWidth X j ∈ V := by
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hv
    exact hv

end MaximalAndDrops

section Paper32Labels

lemma deg2_eq_one_cases {p : Mon2} (h : deg2 p = 1) :
    p = (1, 0) ∨ p = (0, 1) := by
  unfold deg2 at h
  by_cases h1 : p.1 = 0
  · right
    have h2 : p.2 = 1 := by omega
    ext <;> simp [h1, h2]
  · left
    have h1' : p.1 = 1 := by omega
    have h2 : p.2 = 0 := by omega
    ext <;> simp [h1', h2]

/-- Paper 32, Lemma `lem:two-corner`. -/
theorem two_corner (X : Finset Mon2) (hX : DivClosed2 X) (a b : ℤ)
    (hinj : Set.InjOn (residueMap X.card a b) (↑X : Set Mon2)) :
    RowWidthsAtMostTwo X ∧ AtMostTwoMaximal X := by
  have hrw : RowWidthsAtMostTwo X :=
    two_corner_rowWidths X.card X hX rfl a b hinj
  exact ⟨hrw, atMostTwoMaximal_of_rowWidths X hX hrw⟩

/-- Paper 32, Lemma `lem:matching-two-corner`. -/
theorem matching_two_corner (X : Finset Mon2) (hX : DivClosed2 X)
    (hmax : AtMostTwoMaximal X) :
    3 * vm2 X ≥ 2 * (X.card - 3) :=
  matching_two_corner_rowWidths X hX (rowWidthsAtMostTwo_of_atMostTwoMaximal X hX hmax)

/-- One-variable chain lying on the `x`-axis. -/
private lemma cor_rit_n2_xaxis (X : Finset Mon2) (hX : DivClosed2 X) {m : ℕ}
    (hm : X.card = m) (hv1 : ((1, 0) : Mon2) ∈ X)
    (hv2 : ((0, 1) : Mon2) ∉ X) :
    3 * vm2 X ≥ 2 * (D2 X).card := by
  classical
  have hrow0 : rowWidth X 0 = m := by
    have hsubset : X ⊆ X.filter (fun p : Mon2 => p.2 = 0) := by
      intro p hp
      have hp2 : p.2 = 0 := by
        by_contra hne
        have hpos : 0 < p.2 := Nat.pos_of_ne_zero hne
        exact hv2 (hX.2 p hp (0, 1) (Nat.zero_le _) (by omega))
      exact Finset.mem_filter.mpr ⟨hp, hp2⟩
    have hfilt : X.filter (fun p : Mon2 => p.2 = 0) = X :=
      Finset.Subset.antisymm (Finset.filter_subset _ _) hsubset
    unfold rowWidth
    change (X.filter (fun p : Mon2 => p.2 = 0)).card = m
    rw [hfilt, hm]
  have hheight : height2 X = 1 := by
    rcases height2_spec X hX with ⟨p, hp, hp1⟩
    have hsubset : X ⊆ X.filter (fun q : Mon2 => q.2 = 0) := by
      intro q hq
      have hq2 : q.2 = 0 := by
        by_contra hne
        have hpos : 0 < q.2 := Nat.pos_of_ne_zero hne
        exact hv2 (hX.2 q hq (0, 1) (Nat.zero_le _) (by omega))
      exact Finset.mem_filter.mpr ⟨hq, hq2⟩
    have hp2 : p.2 = 0 := (Finset.mem_filter.mp (hsubset hp)).2
    omega
  have hXrect : X = rectRows m (Finset.range 1) := by
    ext p
    constructor
    · intro hp
      have hp2 : p.2 = 0 := by
        by_contra hne
        have hpos : 0 < p.2 := Nat.pos_of_ne_zero hne
        exact hv2 (hX.2 p hp (0, 1) (Nat.zero_le _) (by omega))
      rw [mem_rectRows]
      refine ⟨?_, by rw [Finset.mem_range]; omega⟩
      have hp1lt : p.1 < rowWidth X p.2 := (mem_row_iff X hX p.1 p.2).mp hp
      rw [hp2, hrow0] at hp1lt
      exact hp1lt
    · intro hp
      rw [mem_rectRows] at hp
      rw [Finset.mem_range] at hp
      have hp2 : p.2 = 0 := by omega
      have hpeq : p = (p.1, 0) := by ext <;> simp [hp2]
      rw [hpeq]
      exact (mem_row_iff X hX p.1 0).mpr (by rw [hrow0]; exact hp.1)
  have hX1 : X1_2 X = {(1, 0)} := by
    ext p
    constructor
    · intro hp
      rw [mem_X1_2] at hp
      rcases deg2_eq_one_cases hp.2 with rfl | rfl
      · simp
      · exact absurd hp.1 hv2
    · intro hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact mem_X1_2.mpr ⟨hv1, by simp [deg2]⟩
  have hcardD : (D2 X).card = m - 2 := by
    have hpart := card_partition2 X hX
    rw [hX1, hm] at hpart
    have h1 : ({(1, 0)} : Finset Mon2).card = 1 := Finset.card_singleton _
    rw [h1] at hpart
    have hm2 : 2 ≤ m := by omega
    omega
  have hm2 : 2 ≤ m := by
    have hpart := card_partition2 X hX
    rw [hX1, hm] at hpart
    have h1 : ({(1, 0)} : Finset Mon2).card = 1 := Finset.card_singleton _
    rw [h1] at hpart
    omega
  have hRcard : (rectRows m (Finset.range 1)).card = m := by
    rw [rectRows_card]
    simp [Finset.card_range]
  have hsub : rectRows m (Finset.range 1) ⊆ X := by rw [hXrect]
  have hcard2 : 2 ≤ (rectRows m (Finset.range 1)).card := by omega
  rcases rectRows_complement_match m 1 (by omega) (by omega) hsub hcard2 with ⟨M, hM, hcov, _⟩
  rw [hRcard] at hcov
  have hle := covered2_le_vm2 hM
  rw [hcardD]
  omega

/-- One-variable chain lying on the `y`-axis. -/
private lemma cor_rit_n2_yaxis (X : Finset Mon2) (hX : DivClosed2 X) {m : ℕ}
    (hm : X.card = m) (hv1 : ((1, 0) : Mon2) ∉ X)
    (hv2 : ((0, 1) : Mon2) ∈ X) :
    3 * vm2 X ≥ 2 * (D2 X).card := by
  classical
  have hcol : ∀ p ∈ X, p.1 = 0 := by
    intro p hp
    by_contra hne
    have hpos : 0 < p.1 := Nat.pos_of_ne_zero hne
    exact hv1 (hX.2 p hp (1, 0) (by omega) (Nat.zero_le _))
  let J : Finset ℕ := X.image (fun p : Mon2 => p.2)
  have hJcard : J.card = m := by
    dsimp [J]
    rw [Finset.card_image_of_injOn]
    · exact hm
    · intro p hp q hq hpq
      have hp1 := hcol p hp
      have hq1 := hcol q hq
      ext
      · rw [hp1, hq1]
      · exact hpq
  have hJdown : ∀ j ∈ J, ∀ j' ≤ j, j' ∈ J := by
    intro j hj j' hj'
    dsimp [J] at hj ⊢
    rcases Finset.mem_image.mp hj with ⟨p, hp, hpj⟩
    have hp1 := hcol p hp
    have hp_eq : p = (0, j) := by ext <;> simp [hp1, hpj]
    refine Finset.mem_image.mpr ⟨(0, j'), ?_, rfl⟩
    have := hX.2 p hp (0, j') (by omega) (by omega)
    simpa [hp_eq] using this
  have hJrange : J = Finset.range m := by
    rw [eq_range_card_of_downclosed J hJdown, hJcard]
  have hXrect : X = rectRows 1 (Finset.range m) := by
    ext p
    constructor
    · intro hp
      have hp1 := hcol p hp
      rw [mem_rectRows]
      refine ⟨by omega, ?_⟩
      rw [← hJrange]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · intro hp
      rw [mem_rectRows] at hp
      rw [← hJrange] at hp
      rcases Finset.mem_image.mp hp.2 with ⟨q, hq, hqj⟩
      have hp1 : p.1 = 0 := by omega
      have hq1 := hcol q hq
      have hq_eq : q = (0, p.2) := by ext <;> simp [hq1, hqj]
      have hp_eq : p = (0, p.2) := by ext <;> simp [hp1]
      rw [hp_eq, ← hq_eq]
      exact hq
  have hX1 : X1_2 X = {(0, 1)} := by
    ext p
    constructor
    · intro hp
      rw [mem_X1_2] at hp
      rcases deg2_eq_one_cases hp.2 with rfl | rfl
      · exact absurd hp.1 hv1
      · simp
    · intro hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact mem_X1_2.mpr ⟨hv2, by simp [deg2]⟩
  have hcardD : (D2 X).card = m - 2 := by
    have hpart := card_partition2 X hX
    rw [hX1, hm] at hpart
    have h1 : ({(0, 1)} : Finset Mon2).card = 1 := Finset.card_singleton _
    rw [h1] at hpart
    have hm2 : 2 ≤ m := by omega
    omega
  have hm2 : 2 ≤ m := by
    have hpart := card_partition2 X hX
    rw [hX1, hm] at hpart
    have h1 : ({(0, 1)} : Finset Mon2).card = 1 := Finset.card_singleton _
    rw [h1] at hpart
    omega
  have hRcard : (rectRows 1 (Finset.range m)).card = m := by
    rw [rectRows_card]
    simp [Finset.card_range]
  have hsub : rectRows 1 (Finset.range m) ⊆ X := by rw [hXrect]
  have hcard2 : 2 ≤ (rectRows 1 (Finset.range m)).card := by omega
  rcases rectRows_complement_match 1 m (by omega) (by omega) hsub hcard2 with ⟨M, hM, hcov, _⟩
  rw [hRcard] at hcov
  have hle := covered2_le_vm2 hM
  rw [hcardD]
  omega

/-- Paper 32, Corollary `cor:rit-n2`. -/
theorem cor_rit_n2 (X : Finset Mon2) (hX : DivClosed2 X) (m : ℕ) (hm : X.card = m)
    (a b : ℤ) (hinj : Set.InjOn (residueMap m a b) (↑X : Set Mon2)) :
    3 * vm2 X ≥ 2 * (D2 X).card := by
  classical
  by_cases hv1 : ((1, 0) : Mon2) ∈ X
  · by_cases hv2 : ((0, 1) : Mon2) ∈ X
    · -- both variables occur
      have hrc := two_corner_rowWidths m X hX hm a b hinj
      have hmatch := matching_two_corner_rowWidths X hX hrc
      have hX1 : X1_2 X = {(1, 0), (0, 1)} := by
        ext p
        constructor
        · intro hp
          rw [mem_X1_2] at hp
          rcases deg2_eq_one_cases hp.2 with rfl | rfl <;> simp
        · intro hp
          rw [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact mem_X1_2.mpr ⟨hv1, by simp [deg2]⟩
          · exact mem_X1_2.mpr ⟨hv2, by simp [deg2]⟩
      have hcardD : (D2 X).card = X.card - 3 := by
        have hpart := card_partition2 X hX
        rw [hX1] at hpart
        have h2card : ({(1, 0), (0, 1)} : Finset Mon2).card = 2 := by
          rw [Finset.card_insert_of_notMem]
          · simp
          · simp
        rw [h2card] at hpart
        omega
      rw [hcardD]
      exact hmatch
    · exact cor_rit_n2_xaxis X hX hm hv1 hv2
  · by_cases hv2 : ((0, 1) : Mon2) ∈ X
    · exact cor_rit_n2_yaxis X hX hm hv1 hv2
    · -- no variables: `X = {0}`
      have hXeq : X = {zero2} := by
        ext p
        constructor
        · intro hp
          have h1 : p.1 = 0 := by
            by_contra hne
            have hpos : 0 < p.1 := Nat.pos_of_ne_zero hne
            exact hv1 (hX.2 p hp (1, 0) (by omega) (Nat.zero_le _))
          have h2 : p.2 = 0 := by
            by_contra hne
            have hpos : 0 < p.2 := Nat.pos_of_ne_zero hne
            exact hv2 (hX.2 p hp (0, 1) (Nat.zero_le _) (by omega))
          rw [Finset.mem_singleton]
          ext <;> simp [zero2, h1, h2]
        · intro hp
          rw [Finset.mem_singleton] at hp
          subst hp
          exact hX.1
      have hD0 : D2 X = ∅ := by
        ext p
        constructor
        · intro hp
          rw [mem_D2] at hp
          have hpz : p = zero2 := by rw [hXeq] at hp; exact Finset.mem_singleton.mp hp.1
          rw [hpz] at hp
          simp [zero2, deg2] at hp
        · intro hp; simp at hp
      rw [hD0, Finset.card_empty]
      have : 0 ≤ vm2 X := Nat.zero_le _
      omega

end Paper32Labels

section FullModel

/-- Generic exponent vectors on a finite variable type `ι`. -/
abbrev GMon (ι : Type*) := ι → ℕ

section GenericMonomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gDeg (u : GMon ι) : ℕ := ∑ i, u i

noncomputable def gCoord (i : ι) : GMon ι := fun j => if j = i then 1 else 0

lemma gDeg_zero : gDeg (0 : GMon ι) = 0 := by
  simp [gDeg]

lemma gDeg_add (u v : GMon ι) : gDeg (u + v) = gDeg u + gDeg v := by
  simp [gDeg, Pi.add_apply, Finset.sum_add_distrib]

lemma gDeg_coord (i : ι) : gDeg (gCoord i) = 1 := by
  unfold gDeg gCoord
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma gCoord_le_iff {i : ι} {u : GMon ι} :
    gCoord i ≤ u ↔ 0 < u i := by
  constructor
  · intro h
    have := h i
    simp [gCoord] at this
    exact this
  · intro h j
    by_cases hj : j = i
    · subst hj
      simp [gCoord]
      omega
    · simp [gCoord, hj]

lemma gCoord_injective : Function.Injective (gCoord : ι → GMon ι) := by
  intro i j hij
  by_contra hne
  have h1 := congrFun hij i
  simp [gCoord, hne] at h1

lemma gCoord_ne_zero (i : ι) : gCoord i ≠ (0 : GMon ι) := by
  intro h
  have hi := congrFun h i
  simp [gCoord] at hi

lemma gDeg_pos_of_ne_zero {u : GMon ι} (hu : u ≠ 0) : 0 < gDeg u := by
  by_contra hnot
  have hzero : gDeg u = 0 := by omega
  apply hu
  funext i
  simp only [Pi.zero_apply]
  have hle : u i ≤ gDeg u := by
    dsimp [gDeg]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (u j)) (Finset.mem_univ i)
  omega

lemma gDeg_eq_one_cases {u : GMon ι} (hu : gDeg u = 1) :
    ∃ i : ι, u = gCoord i := by
  have hpos_exists : ∃ i, 0 < u i := by
    by_contra h
    push_neg at h
    have hzero : gDeg u = 0 := by
      dsimp [gDeg]
      exact Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
    omega
  rcases hpos_exists with ⟨i, hi⟩
  have hle : u i ≤ gDeg u := by
    dsimp [gDeg]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (u j)) (Finset.mem_univ i)
  have hui : u i = 1 := by omega
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst hj; simp [gCoord, hui]
  · have hsum_rest : ∑ k ∈ Finset.univ.erase i, u k = 0 := by
      have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := u) (a := i) (Finset.mem_univ i)
      dsimp [gDeg] at hu
      rw [hui] at hsplit
      omega
    have hle_j : u j ≤ ∑ k ∈ Finset.univ.erase i, u k :=
      Finset.single_le_sum (f := u) (fun k _ => Nat.zero_le (u k))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have huj : u j = 0 := by omega
    simp [gCoord, hj, huj]

/-- Finite divisor-closed set of monomials in variables `ι`. -/
def gDivClosed (X : Finset (GMon ι)) : Prop :=
  (0 : GMon ι) ∈ X ∧
    ∀ u ∈ X, ∀ v : GMon ι, (∀ i, v i ≤ u i) → v ∈ X

/-- Monomials of degree one (the occurring variables). -/
noncomputable def gX1 (X : Finset (GMon ι)) : Finset (GMon ι) :=
  X.filter (fun u => gDeg u = 1)

/-- Monomials of degree at least two. -/
noncomputable def gD (X : Finset (GMon ι)) : Finset (GMon ι) :=
  X.filter (fun u => 2 ≤ gDeg u)

/-- Additive monomial morphism condition. -/
def gMorph (X : Finset (GMon ι)) (f : GMon ι → ℕ) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X → f (u + v) = f u + f v

end GenericMonomials

/-- The variable type for a full model: the primitive generators other than the
multiplicity. -/
abbrev PrimVar (S : NS) := {p : ℕ // p ∈ S.primitives.erase S.mult}

/-- The two recalled propositions of Eliahou 2024 (Propositions 2.13 and 2.14)
for numerical semigroups, in normalized form on the variable type `PrimVar S`:
a divset model `f0 : X0 → Ap(S,m)` whose variables are labelled by their
primitive values, of size at most `m`, with `f0(X0_1) ⊆ P \ {m}` and
`Ap(S,m) \ f0(X0) ⊆ P \ {m}`. -/
structure RecEliahouDivset (S : NS) : Type where
  X0 : Finset (GMon (PrimVar S))
  f0 : GMon (PrimVar S) → ℕ
  divclosed : gDivClosed X0
  morph : gMorph X0 f0
  inj : Set.InjOn f0 (↑X0 : Set (GMon (PrimVar S)))
  apery : ∀ u ∈ X0, f0 u ∈ S.apery
  Dimage : (gD X0).image f0 = XcapD S
  card_le : X0.card ≤ S.mult
  X1sub : (gX1 X0).image f0 ⊆ S.primitives.erase S.mult
  missing_sub : (S.apery \ X0.image f0) ⊆ S.primitives.erase S.mult
  coord_val : ∀ i : PrimVar S, f0 (gCoord i) = i.val

/-- Extension of `f0` to all monomials: on `X0` it is `f0`; on a coordinate
monomial it is the primitive value of that coordinate; elsewhere `0`. -/
noncomputable def extendF (S : NS) (X0 : Finset (GMon (PrimVar S)))
    (f0 : GMon (PrimVar S) → ℕ) (u : GMon (PrimVar S)) : ℕ := by
  classical
  exact if u ∈ X0 then f0 u
    else if h : ∃ i : PrimVar S, gCoord i = u then (Classical.choose h).val else 0

lemma extendF_of_mem {S : NS} {X0 : Finset (GMon (PrimVar S))}
    {f0 : GMon (PrimVar S) → ℕ} {u : GMon (PrimVar S)} (hu : u ∈ X0) :
    extendF S X0 f0 u = f0 u := by
  classical
  simp [extendF, hu]

lemma extendF_coord {S : NS} {X0 : Finset (GMon (PrimVar S))}
    {f0 : GMon (PrimVar S) → ℕ} (hval : ∀ i : PrimVar S, f0 (gCoord i) = i.val)
    (i : PrimVar S) : extendF S X0 f0 (gCoord i) = i.val := by
  classical
  by_cases hi : gCoord i ∈ X0
  · rw [extendF_of_mem hi, hval i]
  · have hex : ∃ j : PrimVar S, gCoord j = gCoord i := ⟨i, rfl⟩
    have hchoose : Classical.choose hex = i := by
      have hspec : gCoord (Classical.choose hex) = gCoord i := Classical.choose_spec hex
      exact gCoord_injective hspec
    simp [extendF, hi, hex, hchoose]

/-- The Apéry elements not yet hit by a partial divset model. -/
noncomputable def missingAp (S : NS) (X0 : Finset (GMon (PrimVar S)))
    (f0 : GMon (PrimVar S) → ℕ) : Finset ℕ :=
  S.apery \ X0.image f0

/-- New coordinate monomials adjoined for missing primitive Apéry elements. -/
noncomputable def newCoords (S : NS) (X0 : Finset (GMon (PrimVar S)))
    (f0 : GMon (PrimVar S) → ℕ) : Finset (GMon (PrimVar S)) := by
  classical
  exact (missingAp S X0 f0).image (fun p =>
    if h : p ∈ S.primitives.erase S.mult then gCoord (⟨p, h⟩ : PrimVar S) else 0)

noncomputable def fullX (S : NS) (X0 : Finset (GMon (PrimVar S)))
    (f0 : GMon (PrimVar S) → ℕ) : Finset (GMon (PrimVar S)) :=
  X0 ∪ newCoords S X0 f0

noncomputable def fullF (S : NS) (X0 : Finset (GMon (PrimVar S)))
    (f0 : GMon (PrimVar S) → ℕ) : GMon (PrimVar S) → ℕ :=
  extendF S X0 f0

lemma mem_missingAp {S : NS} {X0 : Finset (GMon (PrimVar S))}
    {f0 : GMon (PrimVar S) → ℕ} {p : ℕ} :
    p ∈ missingAp S X0 f0 ↔ p ∈ S.apery ∧ p ∉ X0.image f0 := by
  simp [missingAp]

lemma mem_newCoords_of_missing {S : NS} {X0 : Finset (GMon (PrimVar S))}
    {f0 : GMon (PrimVar S) → ℕ} {p : ℕ}
    (hp : p ∈ missingAp S X0 f0) (hP : p ∈ S.primitives.erase S.mult) :
    gCoord (⟨p, hP⟩ : PrimVar S) ∈ newCoords S X0 f0 := by
  classical
  unfold newCoords
  rw [Finset.mem_image]
  refine ⟨p, hp, ?_⟩
  rw [dif_pos hP]

lemma mem_newCoords_iff {S : NS} {X0 : Finset (GMon (PrimVar S))}
    {f0 : GMon (PrimVar S) → ℕ}
    (hmiss : missingAp S X0 f0 ⊆ S.primitives.erase S.mult)
    {u : GMon (PrimVar S)} :
    u ∈ newCoords S X0 f0 ↔
      ∃ p, p ∈ missingAp S X0 f0 ∧ ∃ h : p ∈ S.primitives.erase S.mult,
        u = gCoord (⟨p, h⟩ : PrimVar S) := by
  classical
  unfold newCoords
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hpu⟩
    have hP : p ∈ S.primitives.erase S.mult := hmiss hp
    rw [dif_pos hP] at hpu
    exact ⟨p, hp, hP, hpu.symm⟩
  · rintro ⟨p, hp, hP, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [dif_pos hP]

lemma extendF_zero {S : NS} {X0 : Finset (GMon (PrimVar S))}
    {f0 : GMon (PrimVar S) → ℕ} (hdiv : gDivClosed X0)
    (hmorph : gMorph X0 f0) :
    extendF S X0 f0 (0 : GMon (PrimVar S)) = 0 := by
  rw [extendF_of_mem hdiv.1]
  have hm := hmorph 0 hdiv.1 0 hdiv.1 (by simpa using hdiv.1)
  simpa using hm

/-- Existence of the full divset data from the two recalled Eliahou
propositions. -/
theorem full_model_data (S : NS) (hrec : RecEliahouDivset S) :
    ∃ (X : Finset (GMon (PrimVar S))) (f : GMon (PrimVar S) → ℕ),
      gDivClosed X ∧ gMorph X f ∧ Set.InjOn f (↑X : Set (GMon (PrimVar S))) ∧
      X.card = S.mult ∧
      (∀ u ∈ X, f u ∈ S.apery) ∧ X.image f = S.apery ∧
      (gD X).image f = XcapD S ∧ (gX1 X).card = S.embeddingDim - 1 ∧
      ((gX1 X).image f = S.primitives.erase S.mult) ∧
      (∀ i : PrimVar S, f (gCoord i) = i.val) := by
  classical
  let X0 := hrec.X0
  let f0 := hrec.f0
  let M := missingAp S X0 f0
  have hPsubXap : S.primitives.erase S.mult ⊆ Xap S :=
    primitives_erase_mult_subset_X S
  have hPsubApery : S.primitives.erase S.mult ⊆ S.apery := by
    intro p hp
    exact ((mem_Xap S).mp (hPsubXap hp)).1
  have hX0subApery : X0.image f0 ⊆ S.apery := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    exact hrec.apery u hu
  have hMcard : M.card = S.mult - X0.card := by
    dsimp [M, missingAp]
    rw [Finset.card_sdiff]
    have hinter : X0.image f0 ∩ S.apery = X0.image f0 := by
      ext p; constructor
      · intro hp; exact (Finset.mem_inter.mp hp).1
      · intro hp; exact Finset.mem_inter.mpr ⟨hp, hX0subApery hp⟩
    rw [hinter]
    have himcard : (X0.image f0).card = X0.card := Finset.card_image_of_injOn hrec.inj
    rw [himcard, S.apery_card]
  have hnewcard : (newCoords S X0 f0).card = M.card := by
    dsimp [M]
    let φ : ℕ → GMon (PrimVar S) := fun p =>
      if h : p ∈ S.primitives.erase S.mult then gCoord (⟨p, h⟩ : PrimVar S) else 0
    have himage : (missingAp S X0 f0).image φ = newCoords S X0 f0 := by
      rfl
    rw [← himage]
    rw [Finset.card_image_of_injOn]
    intro p hp q hq hpq
    have hPp : p ∈ S.primitives.erase S.mult := hrec.missing_sub hp
    have hPq : q ∈ S.primitives.erase S.mult := hrec.missing_sub hq
    have hpq' : gCoord (⟨p, hPp⟩ : PrimVar S) = gCoord (⟨q, hPq⟩ : PrimVar S) := by
      dsimp [φ] at hpq
      rw [dif_pos hPp, dif_pos hPq] at hpq
      exact hpq
    have hsub := gCoord_injective hpq'
    exact congrArg Subtype.val hsub
  have hdisj : Disjoint X0 (newCoords S X0 f0) := by
    rw [Finset.disjoint_left]
    intro u hu0 hunew
    rw [mem_newCoords_iff hrec.missing_sub] at hunew
    rcases hunew with ⟨p, hpM, hP, rfl⟩
    have hpnot : p ∉ X0.image f0 := (mem_missingAp.mp hpM).2
    apply hpnot
    exact Finset.mem_image.mpr ⟨gCoord (⟨p, hP⟩ : PrimVar S), hu0, hrec.coord_val ⟨p, hP⟩⟩
  have hXcard : (fullX S X0 f0).card = S.mult := by
    unfold fullX
    rw [Finset.card_union_of_disjoint hdisj, hnewcard, hMcard]
    have hle : X0.card ≤ S.mult := hrec.card_le
    omega
  have hFzero : fullF S X0 f0 (0 : GMon (PrimVar S)) = 0 :=
    extendF_zero hrec.divclosed hrec.morph
  have hFmem : ∀ u ∈ X0, fullF S X0 f0 u = f0 u := fun u hu => extendF_of_mem hu
  have hFcoord : ∀ i : PrimVar S, fullF S X0 f0 (gCoord i) = i.val :=
    fun i => extendF_coord hrec.coord_val i
  have hFnew : ∀ u ∈ newCoords S X0 f0,
      ∃ i : PrimVar S, u = gCoord i ∧ i.val ∈ missingAp S X0 f0 := by
    intro u hu
    rw [mem_newCoords_iff hrec.missing_sub] at hu
    rcases hu with ⟨p, hpM, hP, rfl⟩
    refine ⟨⟨p, hP⟩, rfl, ?_⟩
    simpa using hpM
  have hFinj : Set.InjOn (fullF S X0 f0) (↑(fullX S X0 f0)) := by
    intro u hu v hv huv
    have hu' : u ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hu
    have hv' : v ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hv
    rcases Finset.mem_union.mp hu' with hu0 | hunew
    · rcases Finset.mem_union.mp hv' with hv0 | hvnew
      · rw [hFmem u hu0, hFmem v hv0] at huv
        exact hrec.inj hu0 hv0 huv
      · rcases hFnew v hvnew with ⟨i, hv_eq, hiM⟩
        subst hv_eq
        rw [hFcoord i, hFmem u hu0] at huv
        have himg : i.val ∈ X0.image f0 := Finset.mem_image.mpr ⟨u, hu0, huv⟩
        exact False.elim ((mem_missingAp.mp hiM).2 himg)
    · rcases Finset.mem_union.mp hv' with hv0 | hvnew
      · rcases hFnew u hunew with ⟨i, hu_eq, hiM⟩
        subst hu_eq
        rw [hFcoord i, hFmem v hv0] at huv
        have himg : i.val ∈ X0.image f0 := Finset.mem_image.mpr ⟨v, hv0, huv.symm⟩
        exact False.elim ((mem_missingAp.mp hiM).2 himg)
      · rcases hFnew u hunew with ⟨i, hu_eq, _⟩
        rcases hFnew v hvnew with ⟨j, hv_eq, _⟩
        subst hu_eq; subst hv_eq
        rw [hFcoord i, hFcoord j] at huv
        have hsub : (⟨i.val, i.property⟩ : PrimVar S) = j := Subtype.ext huv
        have : gCoord i = gCoord j := by rw [← hsub]
        rw [this]
  -- divisor closure
  have hDivX : gDivClosed (fullX S X0 f0) := by
    constructor
    · exact Finset.mem_union_left _ hrec.divclosed.1
    · intro u hu v hv
      have hu' : u ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hu
      rcases Finset.mem_union.mp hu' with hu0 | hunew
      · exact Finset.mem_union_left _ (hrec.divclosed.2 u hu0 v hv)
      · rcases hFnew u hunew with ⟨i, rfl, hiM⟩
        have hv_rest : ∀ j : PrimVar S, j ≠ i → v j = 0 := by
          intro j hj
          have hle := hv j
          have hcoord0 : gCoord i j = 0 := by simp [gCoord, hj]
          omega
        by_cases hvi0 : v i = 0
        · have hvzero : v = 0 := by
            funext j
            by_cases hj : j = i
            · subst hj; simpa using hvi0
            · exact hv_rest j hj
          subst hvzero
          exact Finset.mem_union_left _ hrec.divclosed.1
        · have hvi1 : v i = 1 := by
            have hle := hv i
            have hcoord1 : gCoord i i = 1 := by simp [gCoord]
            omega
          have hveq : v = gCoord i := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [gCoord, hvi1]
            · simp [gCoord, hj, hv_rest j hj]
          rw [hveq]
          have hP : i.val ∈ S.primitives.erase S.mult := i.property
          exact Finset.mem_union_right _
            (mem_newCoords_of_missing (p := i.val) hiM hP)
  -- value map stays in Ap(S,m)
  have hAperyF : ∀ u ∈ fullX S X0 f0, fullF S X0 f0 u ∈ S.apery := by
    intro u hu
    have hu' : u ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hu
    rcases Finset.mem_union.mp hu' with hu0 | hunew
    · rw [hFmem u hu0]; exact hrec.apery u hu0
    · rcases hFnew u hunew with ⟨i, rfl, _⟩
      rw [hFcoord i]
      exact hPsubApery i.property
  have hImageApery : (fullX S X0 f0).image (fullF S X0 f0) = S.apery := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      exact hAperyF u hu
    · intro hpA
      by_cases hmem : p ∈ X0.image f0
      · rcases Finset.mem_image.mp hmem with ⟨u, hu0, hup⟩
        exact Finset.mem_image.mpr ⟨u, Finset.mem_union_left _ hu0, by rw [hFmem u hu0, hup]⟩
      · have hpM : p ∈ M := mem_missingAp.mpr ⟨hpA, hmem⟩
        have hpP : p ∈ S.primitives.erase S.mult := hrec.missing_sub hpM
        refine Finset.mem_image.mpr ⟨gCoord (⟨p, hpP⟩ : PrimVar S), ?_, ?_⟩
        · exact Finset.mem_union_right _ (mem_newCoords_of_missing hpM hpP)
        · exact hFcoord ⟨p, hpP⟩
  -- the `D` part is unchanged
  have hDX : gD (fullX S X0 f0) = gD X0 := by
    ext u
    constructor
    · intro hu
      rw [gD, Finset.mem_filter] at hu
      have hu' : u ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hu.1
      rcases Finset.mem_union.mp hu' with hu0 | hunew
      · rw [gD, Finset.mem_filter]; exact ⟨hu0, hu.2⟩
      · rcases hFnew u hunew with ⟨i, rfl, _⟩
        have := gDeg_coord i
        omega
    · intro hu
      rw [gD, Finset.mem_filter] at hu
      rw [gD, Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ hu.1, hu.2⟩
  have hDimage : (gD (fullX S X0 f0)).image (fullF S X0 f0) = XcapD S := by
    rw [hDX]
    ext p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨u, huD, rfl⟩
      have hu0 : u ∈ X0 := (Finset.mem_filter.mp huD).1
      rw [hFmem u hu0, ← hrec.Dimage]
      exact Finset.mem_image.mpr ⟨u, huD, rfl⟩
    · intro hp
      rw [← hrec.Dimage] at hp
      rcases Finset.mem_image.mp hp with ⟨u, huD, hup⟩
      refine Finset.mem_image.mpr ⟨u, huD, ?_⟩
      rw [hFmem u (Finset.mem_filter.mp huD).1]
      simpa [f0] using hup
  -- morphism
  have hMorphX : gMorph (fullX S X0 f0) (fullF S X0 f0) := by
    intro u hu v hv huv
    by_cases huz : u = 0
    · subst huz
      rw [zero_add, hFzero]
      simp
    · by_cases hvz : v = 0
      · subst hvz
        rw [add_zero, hFzero]
        simp
      · have hu' : u ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hu
        have hv' : v ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hv
        rcases Finset.mem_union.mp hu' with hu0 | hunew
        · rcases Finset.mem_union.mp hv' with hv0 | hvnew
          · have huv' : u + v ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using huv
            have huv0 : u + v ∈ X0 := by
              rcases Finset.mem_union.mp huv' with h | hnew
              · exact h
              · exfalso
                rcases hFnew (u + v) hnew with ⟨i, hi, _⟩
                have hdegsum : gDeg u + gDeg v = 1 := by
                  have h1 : gDeg (u + v) = 1 := by rw [hi, gDeg_coord]
                  rwa [gDeg_add] at h1
                have hzero_case : u = 0 ∨ v = 0 := by
                  by_contra hne; push_neg at hne
                  have hupos := gDeg_pos_of_ne_zero hne.1
                  have hvpos := gDeg_pos_of_ne_zero hne.2
                  omega
                rcases hzero_case with hzu | hzv
                · have hv_newc : v ∈ newCoords S X0 f0 := by
                    rw [hzu] at hnew
                    simpa using hnew
                  exact Finset.disjoint_left.mp hdisj hv0 hv_newc
                · have hu_newc : u ∈ newCoords S X0 f0 := by
                    rw [hzv, add_zero] at hnew
                    simpa using hnew
                  exact Finset.disjoint_left.mp hdisj hu0 hu_newc
            rw [hFmem u hu0, hFmem v hv0, hFmem (u + v) huv0]
            exact hrec.morph u hu0 v hv0 huv0
          · exfalso
            rcases hFnew v hvnew with ⟨i, hv_eq, _⟩
            have hv_nz' : v ≠ 0 := by
              rw [hv_eq]; exact gCoord_ne_zero i
            have hu_nz : u ≠ 0 := huz
            have huv' : u + v ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using huv
            rcases Finset.mem_union.mp huv' with h0 | hnew
            · have hvX0 : v ∈ X0 := by
                refine hrec.divclosed.2 (u + v) h0 v ?_
                intro j
                simp [Pi.add_apply]
              exact Finset.disjoint_left.mp hdisj hvX0 hvnew
            · rcases hFnew (u + v) hnew with ⟨j, hsumj, _⟩
              have hdegsum : gDeg u + gDeg v = 1 := by
                have h1 : gDeg (u + v) = 1 := by rw [hsumj, gDeg_coord]
                rwa [gDeg_add] at h1
              have hupos := gDeg_pos_of_ne_zero hu_nz
              have hvpos := gDeg_pos_of_ne_zero hv_nz'
              omega
        · exfalso
          rcases hFnew u hunew with ⟨i, hu_eq, _⟩
          have hu_nz : u ≠ 0 := by rw [hu_eq]; exact gCoord_ne_zero i
          have hv_nz : v ≠ 0 := hvz
          have huv' : u + v ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using huv
          rcases Finset.mem_union.mp huv' with h0 | hnew
          · have huX0 : u ∈ X0 := by
              refine hrec.divclosed.2 (u + v) h0 u ?_
              intro j
              simp [Pi.add_apply]
            exact Finset.disjoint_left.mp hdisj huX0 hunew
          · rcases hFnew (u + v) hnew with ⟨j, hsumj, _⟩
            have hdegsum : gDeg u + gDeg v = 1 := by
              have h1 : gDeg (u + v) = 1 := by rw [hsumj, gDeg_coord]
              rwa [gDeg_add] at h1
            have hupos := gDeg_pos_of_ne_zero hu_nz
            have hvpos := gDeg_pos_of_ne_zero hv_nz
            omega
  -- `X1` image and cardinality
  have hX1image : (gX1 (fullX S X0 f0)).image (fullF S X0 f0) =
      S.primitives.erase S.mult := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨u, hu1, rfl⟩
      rw [gX1, Finset.mem_filter] at hu1
      have hu' : u ∈ X0 ∪ newCoords S X0 f0 := by simpa [fullX] using hu1.1
      rcases Finset.mem_union.mp hu' with hu0 | hunew
      · rw [hFmem u hu0]
        have hu1_0 : u ∈ gX1 hrec.X0 := by
          rw [gX1, Finset.mem_filter]
          exact ⟨by simpa [X0] using hu0, hu1.2⟩
        exact hrec.X1sub (Finset.mem_image.mpr ⟨u, hu1_0, rfl⟩)
      · rcases hFnew u hunew with ⟨i, rfl, _⟩
        rw [hFcoord i]
        exact i.property
    · intro hpP
      have hpApr : p ∈ S.apery := hPsubApery hpP
      have hprim := (S.mem_primitives).mp (Finset.mem_erase.mp hpP).2
      have hnotD : p ∉ XcapD S := by
        intro hpD
        rcases (mem_XcapD S).mp hpD with ⟨_, hdec⟩
        rcases hdec with ⟨y, z, hy, hz, hypos, hzpos, hsum⟩
        exact hprim.2.2 y z hy hz hypos hzpos hsum
      by_cases hmem : p ∈ X0.image f0
      · rcases Finset.mem_image.mp hmem with ⟨u, hu0, hup⟩
        have hu_ne0 : u ≠ 0 := by
          intro h0
          rw [h0] at hup
          have hf0zero : f0 0 = 0 := by
            have := hrec.morph 0 hrec.divclosed.1 0 hrec.divclosed.1
              (by simpa using hrec.divclosed.1)
            simpa using this
          rw [hf0zero] at hup
          have hp0 : p = 0 := hup.symm
          have hpne : p ≠ 0 := Nat.pos_iff_ne_zero.mp hprim.2.1
          exact hpne hp0
        have hposdeg : 0 < gDeg u := gDeg_pos_of_ne_zero hu_ne0
        have hdeg1 : gDeg u = 1 := by
          by_contra hne
          have hge2 : 2 ≤ gDeg u := by omega
          have huD : u ∈ gD X0 := by
            rw [gD, Finset.mem_filter]
            exact ⟨hu0, hge2⟩
          have hpD : p ∈ (gD X0).image f0 := Finset.mem_image.mpr ⟨u, huD, hup⟩
          rw [hrec.Dimage] at hpD
          exact hnotD hpD
        have hu1X : u ∈ gX1 (fullX S X0 f0) := by
          rw [gX1, Finset.mem_filter]
          exact ⟨Finset.mem_union_left _ hu0, hdeg1⟩
        refine Finset.mem_image.mpr ⟨u, hu1X, ?_⟩
        rw [hFmem u hu0, hup]
      · have hpM : p ∈ M := mem_missingAp.mpr ⟨hpApr, hmem⟩
        let i : PrimVar S := ⟨p, hpP⟩
        have hiX : gCoord i ∈ fullX S X0 f0 :=
          Finset.mem_union_right _ (mem_newCoords_of_missing hpM hpP)
        have hi1 : gCoord i ∈ gX1 (fullX S X0 f0) := by
          rw [gX1, Finset.mem_filter]
          exact ⟨hiX, gDeg_coord i⟩
        refine Finset.mem_image.mpr ⟨gCoord i, hi1, ?_⟩
        exact hFcoord i
  have hX1card : (gX1 (fullX S X0 f0)).card = S.embeddingDim - 1 := by
    have hinj1 : Set.InjOn (fullF S X0 f0) (↑(gX1 (fullX S X0 f0))) := by
      intro a ha b hb hab
      have ha' : a ∈ gX1 (fullX S X0 f0) := by simpa using ha
      have hb' : b ∈ gX1 (fullX S X0 f0) := by simpa using hb
      rw [gX1, Finset.mem_filter] at ha' hb'
      exact hFinj ha'.1 hb'.1 hab
    have hcard := Finset.card_image_of_injOn hinj1
    rw [hX1image] at hcard
    rw [← hcard]
    exact primitives_erase_mult_card S
  exact ⟨fullX S X0 f0, fullF S X0 f0, hDivX, hMorphX, hFinj, hXcard, hAperyF,
    hImageApery, hDimage, hX1card, hX1image, hFcoord⟩

end FullModel

section FullModelPhi

lemma gValue_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (val : ι → ℕ) {X : Finset (GMon ι)} {f : GMon ι → ℕ}
    (hdiv : gDivClosed X) (hmorph : gMorph X f) (hzero : f 0 = 0)
    (hcoord : ∀ i : ι, f (gCoord i) = val i) :
    ∀ u ∈ X, f u = ∑ i : ι, u i * val i := by
  classical
  have aux : ∀ d, ∀ u : GMon ι, gDeg u = d → u ∈ X →
      f u = ∑ i : ι, u i * val i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd hu
      by_cases huz : u = 0
      · subst huz
        rw [hzero]
        simp
      · have hpos_exists : ∃ i : ι, 0 < u i := by
          by_contra h
          push_neg at h
          have hdeg0 : gDeg u = 0 := by
            dsimp [gDeg]
            exact Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
          have hposdeg : 0 < gDeg u := gDeg_pos_of_ne_zero huz
          omega
        rcases hpos_exists with ⟨i, hi_pos⟩
        let w : GMon ι := u - gCoord i
        have hle : ∀ j : ι, gCoord i j ≤ u j := by
          intro j
          by_cases hj : j = i
          · subst hj; simp [gCoord]; omega
          · simp [gCoord, hj]
        have hwX : w ∈ X := by
          refine hdiv.2 u hu w ?_
          intro j
          simp [w, Pi.sub_apply]
        have hcX : gCoord i ∈ X := hdiv.2 u hu (gCoord i) hle
        have hu_eq : u = w + gCoord i := by
          funext j
          by_cases hj : j = i
          · simp [Pi.add_apply, w, gCoord, hj]
            omega
          · simp [w, gCoord, hj, Pi.add_apply]
        have hwdeg : gDeg w = d - 1 := by
          have hdeg_eq := congrArg gDeg hu_eq
          rw [gDeg_add, gDeg_coord] at hdeg_eq
          have hdeg_u : gDeg u = d := hd
          omega
        have hdpos : 0 < d := by
          rw [← hd]
          exact gDeg_pos_of_ne_zero huz
        have hwdeg_lt : gDeg w < d := by omega
        have ihw := ih (gDeg w) hwdeg_lt w rfl hwX
        have hm := hmorph w hwX (gCoord i) hcX (by rw [← hu_eq]; exact hu)
        have hsum : ∑ j : ι, u j * val j =
            (∑ j : ι, w j * val j) + val i := by
          calc
            ∑ j : ι, u j * val j =
                ∑ j : ι, (w j + gCoord i j) * val j := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hu_eq]
              rfl
            _ = ∑ j : ι, (w j * val j + gCoord i j * val j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [add_mul]
            _ = (∑ j : ι, w j * val j) + ∑ j : ι, gCoord i j * val j :=
              Finset.sum_add_distrib
            _ = (∑ j : ι, w j * val j) + val i := by
              congr 1
              rw [Finset.sum_eq_single i]
              · simp [gCoord]
              · intro j _ hji; simp [gCoord, hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        calc
          f u = f (w + gCoord i) := by rw [hu_eq]
          _ = f w + f (gCoord i) := hm
          _ = (∑ j : ι, w j * val j) + val i := by rw [ihw, hcoord i]
          _ = ∑ j : ι, u j * val j := hsum.symm
  intro u hu
  exact aux (gDeg u) u rfl hu

/-- The linear map `Z^{PrimVar} → Z/m` induced by the values on coordinate
monomials. -/
noncomputable def inducedPhi (S : NS) (f : GMon (PrimVar S) → ℕ)
    (u : GMon (PrimVar S)) : ZMod S.mult :=
  ∑ i : PrimVar S, (u i : ZMod S.mult) * (f (gCoord i) : ZMod S.mult)

lemma inducedPhi_eq_value {S : NS} {X : Finset (GMon (PrimVar S))}
    {f : GMon (PrimVar S) → ℕ}
    (hdiv : gDivClosed X) (hmorph : gMorph X f) (hzero : f 0 = 0)
    (hcoord : ∀ i : PrimVar S, f (gCoord i) = i.val) {u : GMon (PrimVar S)}
    (hu : u ∈ X) :
    inducedPhi S f u = (f u : ZMod S.mult) := by
  have hsum := gValue_eq_sum (fun i : PrimVar S => i.val) hdiv hmorph hzero hcoord u hu
  unfold inducedPhi
  rw [hsum]
  simp_rw [hcoord]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul]

lemma inducedPhi_injOn {S : NS} {X : Finset (GMon (PrimVar S))}
    {f : GMon (PrimVar S) → ℕ}
    (hdiv : gDivClosed X) (hmorph : gMorph X f) (hinj : Set.InjOn f (↑X))
    (hzero : f 0 = 0) (hcoord : ∀ i : PrimVar S, f (gCoord i) = i.val)
    (hapery : ∀ u ∈ X, f u ∈ S.apery) :
    Set.InjOn (inducedPhi S f) (↑X : Set (GMon (PrimVar S))) := by
  classical
  haveI : NeZero S.mult := ⟨Nat.pos_iff_ne_zero.mp S.mult_pos⟩
  intro u hu v hv huv
  have hmu := inducedPhi_eq_value hdiv hmorph hzero hcoord hu
  have hmv := inducedPhi_eq_value hdiv hmorph hzero hcoord hv
  rw [hmu, hmv] at huv
  have hmod : f u % S.mult = f v % S.mult := by
    have hval := congrArg ZMod.val huv
    simpa [ZMod.val_natCast] using hval
  let r : Fin S.mult := ⟨f u % S.mult, Nat.mod_lt _ S.mult_pos⟩
  rcases S.apery_one_per_residue r with ⟨x, hx, huniq⟩
  have hxu : f u = x := huniq (f u) ⟨hapery u hu, rfl⟩
  have hxv : f v = x := huniq (f v) ⟨hapery v hv, hmod.symm⟩
  have hfuv : f u = f v := hxu.trans hxv.symm
  exact hinj hu hv hfuv

lemma inducedPhi_bijective {S : NS} {X : Finset (GMon (PrimVar S))}
    {f : GMon (PrimVar S) → ℕ}
    (hdiv : gDivClosed X) (hmorph : gMorph X f) (hinj : Set.InjOn f (↑X))
    (hzero : f 0 = 0) (hcoord : ∀ i : PrimVar S, f (gCoord i) = i.val)
    (hapery : ∀ u ∈ X, f u ∈ S.apery) (hcard : X.card = S.mult) :
    Function.Bijective (fun u : {u // u ∈ X} => inducedPhi S f u.1) := by
  classical
  haveI : NeZero S.mult := ⟨Nat.pos_iff_ne_zero.mp S.mult_pos⟩
  have hInjOn := inducedPhi_injOn hdiv hmorph hinj hzero hcoord hapery
  have hinjSub : Function.Injective (fun u : {u // u ∈ X} => inducedPhi S f u.1) := by
    intro a b hab
    apply Subtype.ext
    exact hInjOn a.2 b.2 hab
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjSub, ?_⟩
  rw [Fintype.card_coe, hcard, ZMod.card]

lemma value_subgraph_property {S : NS} {X : Finset (GMon (PrimVar S))}
    {f : GMon (PrimVar S) → ℕ}
    (hdiv : gDivClosed X) (hmorph : gMorph X f) (hinj : Set.InjOn f (↑X))
    (hzero : f 0 = 0) (hapery : ∀ u ∈ X, f u ∈ S.apery) :
    ∀ u v : GMon (PrimVar S), u ∈ X → v ∈ X → u ≠ 0 → v ≠ 0 → u + v ∈ X →
      f u ∈ Paper28MatchingBound.Xstar S ∧
        f v ∈ Paper28MatchingBound.Xstar S ∧ f u + f v ∈ S.apery := by
  intro u v hu hv hu0 hv0 huv
  have hfuA : f u ∈ S.apery := hapery u hu
  have hfvA : f v ∈ S.apery := hapery v hv
  have hfu0 : f u ≠ 0 := by
    intro h0
    have hEq : f u = f 0 := by rw [hzero]; exact h0
    exact hu0 (hinj hu hdiv.1 hEq)
  have hfv0 : f v ≠ 0 := by
    intro h0
    have hEq : f v = f 0 := by rw [hzero]; exact h0
    exact hv0 (hinj hv hdiv.1 hEq)
  have hsumA : f u + f v ∈ S.apery := by
    rw [← hmorph u hu v hv huv]
    exact hapery (u + v) huv
  refine ⟨?_, ?_, hsumA⟩
  · exact (Paper28MatchingBound.mem_Xstar S).mpr ⟨hfuA, hfu0⟩
  · exact (Paper28MatchingBound.mem_Xstar S).mpr ⟨hfvA, hfv0⟩

/-- Paper 32, Lemma `lem:full-model`, reduced from the two recalled Eliahou
propositions (packaged in `RecEliahouDivset`). -/
theorem full_model (S : NS) (hrec : RecEliahouDivset S) :
    ∃ (X : Finset (GMon (PrimVar S))) (f : GMon (PrimVar S) → ℕ),
      gDivClosed X ∧ gMorph X f ∧ Set.InjOn f (↑X : Set (GMon (PrimVar S))) ∧
      X.card = S.mult ∧ (∀ i : PrimVar S, f (gCoord i) = i.val) ∧
      X.image f = S.apery ∧
      (gX1 X).card = S.embeddingDim - 1 ∧
      (gX1 X).image f = S.primitives.erase S.mult ∧
      (gD X).image f = XcapD S ∧ (gD X).card = (XcapD S).card ∧
      Set.InjOn (inducedPhi S f) (↑X : Set (GMon (PrimVar S))) ∧
      Function.Bijective (fun u : {u // u ∈ X} => inducedPhi S f u.1) ∧
      (∀ u ∈ X, inducedPhi S f u = (f u : ZMod S.mult)) ∧
      (∀ u v : GMon (PrimVar S), u ∈ X → v ∈ X → u ≠ 0 → v ≠ 0 → u + v ∈ X →
        f u ∈ Paper28MatchingBound.Xstar S ∧
          f v ∈ Paper28MatchingBound.Xstar S ∧ f u + f v ∈ S.apery) := by
  classical
  rcases full_model_data S hrec with
    ⟨X, f, hdiv, hmorph, hinj, hcard, hapery, himage, hDimage, hX1card, hX1image, hcoord⟩
  have hzero : f 0 = 0 := by
    have hm := hmorph 0 hdiv.1 0 hdiv.1 (by simpa using hdiv.1)
    simpa using hm
  have hDcard : (gD X).card = (XcapD S).card := by
    have hinjD : Set.InjOn f (↑(gD X) : Set (GMon (PrimVar S))) := by
      intro a ha b hb hab
      have ha' : a ∈ gD X := by simpa using ha
      have hb' : b ∈ gD X := by simpa using hb
      rw [gD, Finset.mem_filter] at ha' hb'
      exact hinj ha'.1 hb'.1 hab
    have hcardimg := Finset.card_image_of_injOn hinjD
    rw [hDimage] at hcardimg
    exact hcardimg.symm
  refine ⟨X, f, hdiv, hmorph, hinj, hcard, hcoord, himage, hX1card, hX1image,
    hDimage, hDcard, ?_, ?_, ?_, ?_⟩
  · exact inducedPhi_injOn hdiv hmorph hinj hzero hcoord hapery
  · exact inducedPhi_bijective hdiv hmorph hinj hzero hcoord hapery hcard
  · intro u hu
    exact inducedPhi_eq_value hdiv hmorph hzero hcoord hu
  · exact value_subgraph_property hdiv hmorph hinj hzero hapery

end FullModelPhi

section GraphTransfer

def orientPairNat (x y : ℕ) : ℕ × ℕ :=
  if x ≤ y then (x, y) else (y, x)

def mapEdge (f : Mon2 → ℕ) (e : Mon2 × Mon2) : ℕ × ℕ :=
  orientPairNat (f e.1) (f e.2)

lemma endpts_mapEdge (f : Mon2 → ℕ) (e : Mon2 × Mon2) :
    Paper28MatchingBound.endpts (mapEdge f e) = (endpts2 e).image f := by
  ext x
  unfold mapEdge orientPairNat endpts2 Paper28MatchingBound.endpts
  by_cases h : f e.1 ≤ f e.2
  · simp [h, Finset.mem_insert, Finset.mem_singleton, or_comm]
  · simp [h, Finset.mem_insert, Finset.mem_singleton, or_comm]

lemma root_covered_le_vm (S : NS) {M : Finset (ℕ × ℕ)}
    (hM : Paper32.IsMatching S M) :
    Paper32.covered M ≤ Paper32.vm S := by
  classical
  unfold Paper32.vm
  have hmem : M ∈ (Paper28MatchingBound.EdgeFinset S).powerset := by
    rw [Finset.mem_powerset]
    exact hM.1
  have hEq : (if Paper32.IsMatching S M then Paper32.covered M else 0) =
      Paper32.covered M := by simp [hM]
  rw [← hEq]
  exact Finset.le_sup
    (f := fun N : Finset (ℕ × ℕ) =>
      if Paper32.IsMatching S N then Paper32.covered N else 0) hmem

lemma mapEdge_mem_EdgeFinset (S : NS) {X : Finset Mon2} (hX : DivClosed2 X)
    {f : Mon2 → ℕ} (hzero : f zero2 = 0) (hinj : Set.InjOn f (↑X : Set Mon2))
    (hmorph : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X → f (u + v) = f u + f v)
    (hapery : ∀ u ∈ X, f u ∈ S.apery) {e : Mon2 × Mon2}
    (he : IsEdge2 X e) :
    mapEdge f e ∈ Paper28MatchingBound.EdgeFinset S := by
  rw [Paper28MatchingBound.mem_EdgeFinset]
  rcases he with ⟨h1, h2, h10, h20, hsum⟩
  have hfuA : f e.1 ∈ S.apery := hapery e.1 h1
  have hfvA : f e.2 ∈ S.apery := hapery e.2 h2
  have hfu0 : f e.1 ≠ 0 := by
    intro h0
    have hEq : f e.1 = f zero2 := by rw [hzero]; exact h0
    exact h10 (hinj h1 hX.1 hEq)
  have hfv0 : f e.2 ≠ 0 := by
    intro h0
    have hEq : f e.2 = f zero2 := by rw [hzero]; exact h0
    exact h20 (hinj h2 hX.1 hEq)
  have hsumA : f e.1 + f e.2 ∈ S.apery := by
    rw [← hmorph e.1 h1 e.2 h2 hsum]
    exact hapery (e.1 + e.2) hsum
  unfold mapEdge orientPairNat
  by_cases hle : f e.1 ≤ f e.2
  · rw [if_pos hle]
    exact ⟨(Paper28MatchingBound.mem_Xstar S).mpr ⟨hfuA, hfu0⟩,
      (Paper28MatchingBound.mem_Xstar S).mpr ⟨hfvA, hfv0⟩, hle, hsumA⟩
  · have hle' : f e.2 ≤ f e.1 := Nat.le_of_not_ge hle
    rw [if_neg hle]
    exact ⟨(Paper28MatchingBound.mem_Xstar S).mpr ⟨hfvA, hfv0⟩,
      (Paper28MatchingBound.mem_Xstar S).mpr ⟨hfuA, hfu0⟩, hle',
      by rw [add_comm]; exact hsumA⟩

lemma mapEdge_isMatching (S : NS) {X : Finset Mon2} (hX : DivClosed2 X)
    {f : Mon2 → ℕ} (hzero : f zero2 = 0) (hinj : Set.InjOn f (↑X : Set Mon2))
    (hmorph : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X → f (u + v) = f u + f v)
    (hapery : ∀ u ∈ X, f u ∈ S.apery) {M : Finset (Mon2 × Mon2)}
    (hM : IsMatching2 X M) :
    Paper32.IsMatching S (M.image (mapEdge f)) := by
  classical
  constructor
  · intro e' he'
    rw [Finset.mem_image] at he'
    rcases he' with ⟨e, he, rfl⟩
    exact mapEdge_mem_EdgeFinset S hX hzero hinj hmorph hapery (hM.1 e he)
  · intro e' he' f' hf' hne'
    rw [Finset.disjoint_left]
    intro x hxe hxf
    rw [Finset.mem_image] at he' hf'
    rcases he' with ⟨e, he, rfl⟩
    rcases hf' with ⟨g, hg, rfl⟩
    have hxes : x ∈ (endpts2 e).image f := by
      rwa [endpts_mapEdge] at hxe
    have hxfs : x ∈ (endpts2 g).image f := by
      rwa [endpts_mapEdge] at hxf
    rcases Finset.mem_image.mp hxes with ⟨a, ha, haf⟩
    rcases Finset.mem_image.mp hxfs with ⟨b, hb, hbf⟩
    have haX : a ∈ X := by
      have heEdge := hM.1 e he
      simp only [endpts2, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact heEdge.1
      · exact heEdge.2.1
    have hbX : b ∈ X := by
      have hgEdge := hM.1 g hg
      simp only [endpts2, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hgEdge.1
      · exact hgEdge.2.1
    have hab : a = b := hinj haX hbX (haf.trans hbf.symm)
    have heg : e ≠ g := by
      intro hEq
      apply hne'
      rw [hEq]
    have hdisj := hM.2 e he g hg heg
    exact Finset.disjoint_left.mp hdisj ha (by rw [hab]; exact hb)

lemma covered_mapEdge_image (S : NS) {X : Finset Mon2} {f : Mon2 → ℕ}
    (hinj : Set.InjOn f (↑X : Set Mon2)) {M : Finset (Mon2 × Mon2)}
    (hM : IsMatching2 X M) :
    Paper32.covered (M.image (mapEdge f)) = covered2 M := by
  classical
  unfold Paper32.covered covered2
  have hbi : (M.image (mapEdge f)).biUnion Paper28MatchingBound.endpts =
      (M.biUnion endpts2).image f := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨e', he', hxe⟩
      rw [Finset.mem_image] at he'
      rcases he' with ⟨e, he, rfl⟩
      have hx' : x ∈ (endpts2 e).image f := by
        rwa [endpts_mapEdge] at hxe
      rcases Finset.mem_image.mp hx' with ⟨a, ha, haf⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨e, he, ha⟩, haf⟩
    · intro hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨a, ha, haf⟩
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨e, he, hae⟩
      refine Finset.mem_biUnion.mpr ⟨mapEdge f e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
      rw [endpts_mapEdge, Finset.mem_image]
      exact ⟨a, hae, haf⟩
  rw [hbi]
  have hsubX : M.biUnion endpts2 ⊆ X := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨e, he, hae⟩
    have heEdge := hM.1 e he
    simp only [endpts2, Finset.mem_insert, Finset.mem_singleton] at hae
    rcases hae with rfl | rfl
    · exact heEdge.1
    · exact heEdge.2.1
  have hinjOn : Set.InjOn f (↑(M.biUnion endpts2) : Set Mon2) := by
    intro a ha b hb hab
    exact hinj (hsubX ha) (hsubX hb) hab
  rw [Finset.card_image_of_injOn hinjOn]

lemma vm2_le_root (S : NS) {X : Finset Mon2} (hX : DivClosed2 X)
    {f : Mon2 → ℕ} (hzero : f zero2 = 0) (hinj : Set.InjOn f (↑X : Set Mon2))
    (hmorph : ∀ u ∈ X, ∀ v ∈ X, u + v ∈ X → f (u + v) = f u + f v)
    (hapery : ∀ u ∈ X, f u ∈ S.apery) :
    vm2 X ≤ Paper32.vm S := by
  classical
  unfold vm2
  apply Finset.sup_le
  intro M _
  by_cases hM : IsMatching2 X M
  · simp only [hM, if_true]
    have hroot := mapEdge_isMatching S hX hzero hinj hmorph hapery hM
    have hcov := covered_mapEdge_image (S := S) (X := X) (f := f) hinj hM
    have hle := root_covered_le_vm S hroot
    rw [hcov] at hle
    exact hle
  · simp [hM]

end GraphTransfer

section EmbeddingDimLe3

noncomputable def toMon2 {S : NS} (e2 : PrimVar S ≃ Fin 2) (u : GMon (PrimVar S)) : Mon2 :=
  (u (e2.symm 0), u (e2.symm 1))

noncomputable def fromMon2 {S : NS} (e2 : PrimVar S ≃ Fin 2) (p : Mon2) :
    GMon (PrimVar S) :=
  fun i => if e2 i = 0 then p.1 else p.2

lemma primVar_eq_symm_zero_or_one {S : NS} (e2 : PrimVar S ≃ Fin 2) (i : PrimVar S) :
    i = e2.symm 0 ∨ i = e2.symm 1 := by
  have hfin : e2 i = 0 ∨ e2 i = 1 := by
    have hlt : (e2 i).val < 2 := (e2 i).isLt
    have hval : (e2 i).val = 0 ∨ (e2 i).val = 1 := by omega
    rcases hval with hv | hv
    · left; exact Fin.ext (by simpa using hv)
    · right; exact Fin.ext (by simpa using hv)
  rcases hfin with h | h
  · left
    rw [← h]
    exact (e2.symm_apply_apply i).symm
  · right
    rw [← h]
    exact (e2.symm_apply_apply i).symm

lemma fromMon2_toMon2 {S : NS} (e2 : PrimVar S ≃ Fin 2) (u : GMon (PrimVar S)) :
    fromMon2 e2 (toMon2 e2 u) = u := by
  funext i
  rcases primVar_eq_symm_zero_or_one e2 i with hi | hi <;> rw [hi] <;>
    simp [fromMon2, toMon2, e2.apply_symm_apply]

lemma toMon2_fromMon2 {S : NS} (e2 : PrimVar S ≃ Fin 2) (p : Mon2) :
    toMon2 e2 (fromMon2 e2 p) = p := by
  ext <;> simp [fromMon2, toMon2, e2.apply_symm_apply]

lemma toMon2_injective {S : NS} (e2 : PrimVar S ≃ Fin 2) :
    Function.Injective (toMon2 (S := S) e2) := by
  intro u v h
  rw [← fromMon2_toMon2 e2 u, ← fromMon2_toMon2 e2 v, h]

lemma toMon2_add {S : NS} (e2 : PrimVar S ≃ Fin 2) (u v : GMon (PrimVar S)) :
    toMon2 e2 (u + v) = toMon2 e2 u + toMon2 e2 v := by
  ext <;> simp [toMon2, Pi.add_apply]

lemma toMon2_le_iff {S : NS} (e2 : PrimVar S ≃ Fin 2) (u v : GMon (PrimVar S)) :
    toMon2 e2 u ≤ toMon2 e2 v ↔ u ≤ v := by
  constructor
  · intro h i
    rcases primVar_eq_symm_zero_or_one e2 i with hi | hi
    · rw [hi]; exact h.1
    · rw [hi]; exact h.2
  · intro h
    constructor
    · exact h (e2.symm 0)
    · exact h (e2.symm 1)

lemma gDeg_eq_deg2_toMon2 {S : NS} (e2 : PrimVar S ≃ Fin 2)
    (u : GMon (PrimVar S)) :
    gDeg u = deg2 (toMon2 e2 u) := by
  have huniv : (Finset.univ : Finset (PrimVar S)) = {e2.symm 0, e2.symm 1} := by
    ext i
    constructor
    · intro _
      simpa [Finset.mem_insert, Finset.mem_singleton] using primVar_eq_symm_zero_or_one e2 i
    · intro _; exact Finset.mem_univ i
  have hab : e2.symm 0 ≠ e2.symm 1 := by
    intro h
    have := e2.symm.injective h
    exact absurd this (by decide)
  calc
    gDeg u = Finset.univ.sum u := rfl
    _ = ({e2.symm 0, e2.symm 1} : Finset (PrimVar S)).sum u := by rw [huniv]
    _ = u (e2.symm 0) + u (e2.symm 1) := Finset.sum_pair hab
    _ = deg2 (toMon2 e2 u) := rfl

lemma case_e3 (S : NS) (he : S.embeddingDim = 3) (hrec : RecEliahouDivset S) :
    S.embeddingDim * Paper32.vm S ≥ 2 * (XcapD S).card := by
  classical
  have hcardPrim : Fintype.card (PrimVar S) = 2 := by
    change Fintype.card ↥(S.primitives.erase S.mult) = 2
    rw [Fintype.card_coe, primitives_erase_mult_card S, he]
  let e2 : PrimVar S ≃ Fin 2 := Fintype.equivFinOfCardEq hcardPrim
  rcases full_model S hrec with
    ⟨X, f, hdiv, hmorph, hinj, hcardX, hcoord, himage, hX1card, hX1image, hDimg,
      hDcard, hinjPhi, hbijPhi, hPhiEq, hsubgraph⟩
  have hzero_f : f 0 = 0 := by
    have hm := hmorph 0 hdiv.1 0 hdiv.1 (by simpa using hdiv.1)
    simpa using hm
  have hApery : ∀ u ∈ X, f u ∈ S.apery := by
    intro u hu
    rw [← himage]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  let X2 : Finset Mon2 := X.image (toMon2 e2)
  let f2 : Mon2 → ℕ := fun p => f (fromMon2 e2 p)
  have memX2 : ∀ p : Mon2, p ∈ X2 ↔ fromMon2 e2 p ∈ X := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, hup⟩
      rw [← hup, fromMon2_toMon2]
      exact hu
    · intro hp
      exact Finset.mem_image.mpr ⟨fromMon2 e2 p, hp, toMon2_fromMon2 e2 p⟩
  have hX2card : X2.card = S.mult := by
    dsimp [X2]
    rw [Finset.card_image_of_injOn (by intro a _ b _ hab; exact toMon2_injective e2 hab)]
    exact hcardX
  have hDiv2 : DivClosed2 X2 := by
    constructor
    · rw [memX2]
      have hz : fromMon2 e2 zero2 = (0 : GMon (PrimVar S)) := by
        funext i; simp [fromMon2, zero2]
      rw [hz]
      exact hdiv.1
    · intro p hp q hq1 hq2
      rw [memX2] at hp ⊢
      have hle : fromMon2 e2 q ≤ fromMon2 e2 p := by
        intro i
        rcases primVar_eq_symm_zero_or_one e2 i with hi | hi
        · rw [hi]
          have h1 : fromMon2 e2 q (e2.symm 0) = q.1 := by
            dsimp [fromMon2]
            rw [if_pos (e2.apply_symm_apply (0 : Fin 2))]
          have h2 : fromMon2 e2 p (e2.symm 0) = p.1 := by
            dsimp [fromMon2]
            rw [if_pos (e2.apply_symm_apply (0 : Fin 2))]
          rw [h1, h2]
          exact hq1
        · rw [hi]
          have h1 : fromMon2 e2 q (e2.symm 1) = q.2 := by
            dsimp [fromMon2]
            rw [e2.apply_symm_apply (1 : Fin 2)]
            simp
          have h2 : fromMon2 e2 p (e2.symm 1) = p.2 := by
            dsimp [fromMon2]
            rw [e2.apply_symm_apply (1 : Fin 2)]
            simp
          rw [h1, h2]
          exact hq2
      exact hdiv.2 (fromMon2 e2 p) hp (fromMon2 e2 q) hle
  have hzero2 : f2 zero2 = 0 := by
    have hz : fromMon2 e2 zero2 = (0 : GMon (PrimVar S)) := by
      funext i; simp [fromMon2, zero2]
    simp [f2, hz, hzero_f]
  have hinj2 : Set.InjOn f2 (↑X2 : Set Mon2) := by
    intro p hp q hq hpq
    have hp' : p ∈ X2 := by simpa using hp
    have hq' : q ∈ X2 := by simpa using hq
    rw [memX2] at hp' hq'
    have hf : f (fromMon2 e2 p) = f (fromMon2 e2 q) := hpq
    have hpq' := hinj hp' hq' hf
    rw [← toMon2_fromMon2 e2 p, ← toMon2_fromMon2 e2 q, hpq']
  have hmorph2 : ∀ p ∈ X2, ∀ q ∈ X2, p + q ∈ X2 → f2 (p + q) = f2 p + f2 q := by
    intro p hp q hq hpq
    rw [memX2] at hp hq hpq
    have hfrom_add : fromMon2 e2 (p + q) = fromMon2 e2 p + fromMon2 e2 q := by
      apply toMon2_injective e2
      rw [toMon2_fromMon2, toMon2_add, toMon2_fromMon2, toMon2_fromMon2]
    have hsumX : fromMon2 e2 p + fromMon2 e2 q ∈ X := by rwa [← hfrom_add]
    have hm := hmorph (fromMon2 e2 p) hp (fromMon2 e2 q) hq hsumX
    change f (fromMon2 e2 (p + q)) = f (fromMon2 e2 p) + f (fromMon2 e2 q)
    rw [hfrom_add]
    exact hm
  have hapery2 : ∀ p ∈ X2, f2 p ∈ S.apery := by
    intro p hp
    rw [memX2] at hp
    exact hApery (fromMon2 e2 p) hp
  have hmemD2 : ∀ p : Mon2, p ∈ D2 X2 ↔ fromMon2 e2 p ∈ gD X := by
    intro p
    rw [mem_D2, gD, Finset.mem_filter]
    constructor
    · rintro ⟨hpX, hdeg⟩
      rw [memX2] at hpX
      refine ⟨hpX, ?_⟩
      rw [gDeg_eq_deg2_toMon2 e2, toMon2_fromMon2]
      exact hdeg
    · rintro ⟨huX, hdegD⟩
      constructor
      · rw [memX2]; exact huX
      · have hdeg := hdegD
        rw [gDeg_eq_deg2_toMon2 e2, toMon2_fromMon2] at hdeg
        exact hdeg
  have hD2image : D2 X2 = (gD X).image (toMon2 e2) := by
    ext p
    constructor
    · intro hp
      have hmem := (hmemD2 p).mp hp
      exact Finset.mem_image.mpr ⟨fromMon2 e2 p, hmem, toMon2_fromMon2 e2 p⟩
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, hup⟩
      rw [hmemD2, ← hup, fromMon2_toMon2]
      exact hu
  have hD2card : (D2 X2).card = (XcapD S).card := by
    rw [hD2image]
    have hinjD : Set.InjOn (toMon2 e2) (↑(gD X) : Set (GMon (PrimVar S))) := by
      intro a _ b _ hab
      exact toMon2_injective e2 hab
    rw [Finset.card_image_of_injOn hinjD]
    exact hDcard
  -- residue map injectivity
  let aCoeff : ℤ := (f (gCoord (e2.symm 0)) : ℤ)
  let bCoeff : ℤ := (f (gCoord (e2.symm 1)) : ℤ)
  have hind_eq : ∀ u : GMon (PrimVar S),
      inducedPhi S f u = residueMap S.mult aCoeff bCoeff (toMon2 e2 u) := by
    intro u
    have huniv : (Finset.univ : Finset (PrimVar S)) = {e2.symm 0, e2.symm 1} := by
      ext i
      constructor
      · intro _
        simpa [Finset.mem_insert, Finset.mem_singleton] using primVar_eq_symm_zero_or_one e2 i
      · intro _; exact Finset.mem_univ i
    have hab : e2.symm 0 ≠ e2.symm 1 := by
      intro h
      have := e2.symm.injective h
      exact absurd this (by decide)
    unfold inducedPhi residueMap toMon2
    rw [huniv, Finset.sum_pair hab]
    simp [aCoeff, bCoeff]
  have hresInj : Set.InjOn (residueMap S.mult aCoeff bCoeff) (↑X2 : Set Mon2) := by
    intro p hp q hq hpq
    have hp' : p ∈ X2 := by simpa using hp
    have hq' : q ∈ X2 := by simpa using hq
    rw [memX2] at hp' hq'
    have hp_eq : residueMap S.mult aCoeff bCoeff p =
        inducedPhi S f (fromMon2 e2 p) := by
      rw [hind_eq (fromMon2 e2 p), toMon2_fromMon2]
    have hq_eq : residueMap S.mult aCoeff bCoeff q =
        inducedPhi S f (fromMon2 e2 q) := by
      rw [hind_eq (fromMon2 e2 q), toMon2_fromMon2]
    have hphi := hinjPhi hp' hq' (by rw [← hp_eq, ← hq_eq]; exact hpq)
    rw [← toMon2_fromMon2 e2 p, ← toMon2_fromMon2 e2 q, hphi]
  have hresInj' : Set.InjOn (residueMap X2.card aCoeff bCoeff) (↑X2 : Set Mon2) := by
    rw [hX2card]
    exact hresInj
  have htc := two_corner X2 hDiv2 aCoeff bCoeff hresInj'
  have hmatch := matching_two_corner X2 hDiv2 htc.2
  have hvmroot := vm2_le_root S hDiv2 hzero2 hinj2 hmorph2 hapery2
  have hDval : (XcapD S).card = S.mult - 3 := by
    rw [XcapD_card S, he]
  have hvm2ge : 2 * (D2 X2).card ≤ 3 * vm2 X2 := by
    rw [hD2card, hDval, ← hX2card]
    exact hmatch
  rw [he]
  calc
    2 * (XcapD S).card = 2 * (D2 X2).card := by rw [hD2card]
    _ ≤ 3 * vm2 X2 := hvm2ge
    _ ≤ 3 * Paper32.vm S := Nat.mul_le_mul_left 3 hvmroot

end EmbeddingDimLe3

lemma mult_ge_two_ns (S : NS) : 2 ≤ S.mult := by
  by_contra hnot
  have hpos : 0 < S.mult := S.mult_pos
  have hm1 : S.mult = 1 := by omega
  have hall : ∀ n : ℕ, n ∈ S := by
    intro n
    have hn : n = n * S.mult := by rw [hm1, Nat.mul_one]
    rw [hn]
    exact S.mul_mult_mem n
  rcases S.exists_gap with ⟨g, hg⟩
  exact hg (hall g)

section CaseE2

noncomputable def toXaxis {S : NS} (i0 : PrimVar S) (u : GMon (PrimVar S)) : Mon2 :=
  (u i0, 0)

noncomputable def fromXaxis {S : NS} (i0 : PrimVar S) (p : Mon2) : GMon (PrimVar S) :=
  fun _ => p.1

lemma case_e2 (S : NS) (he : S.embeddingDim = 2) (hrec : RecEliahouDivset S) :
    S.embeddingDim * Paper32.vm S ≥ 2 * (XcapD S).card := by
  classical
  have hcardPrim : Fintype.card (PrimVar S) = 1 := by
    change Fintype.card ↥(S.primitives.erase S.mult) = 1
    rw [Fintype.card_coe, primitives_erase_mult_card S, he]
  have hunivcard : (Finset.univ : Finset (PrimVar S)).card = 1 := by
    rw [Finset.card_univ]
    exact hcardPrim
  rcases Finset.card_eq_one.mp hunivcard with ⟨i0, hi0⟩
  have hall : ∀ i : PrimVar S, i = i0 := by
    intro i
    have hmem : i ∈ (Finset.univ : Finset (PrimVar S)) := Finset.mem_univ i
    rw [hi0, Finset.mem_singleton] at hmem
    exact hmem
  have huniv : (Finset.univ : Finset (PrimVar S)) = {i0} := hi0
  rcases full_model S hrec with
    ⟨X, f, hdiv, hmorph, hinj, hcardX, hcoord, himage, hX1card, hX1image, hDimg,
      hDcard, hinjPhi, hbijPhi, hPhiEq, hsubgraph⟩
  have hzero_f : f 0 = 0 := by
    have hm := hmorph 0 hdiv.1 0 hdiv.1 (by simpa using hdiv.1)
    simpa using hm
  have hApery : ∀ u ∈ X, f u ∈ S.apery := by
    intro u hu
    rw [← himage]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  let X2 : Finset Mon2 := X.image (toXaxis i0)
  let f2 : Mon2 → ℕ := fun p => f (fromXaxis i0 p)
  have hgDeg_eval : ∀ u : GMon (PrimVar S), gDeg u = u i0 := by
    intro u
    calc
      gDeg u = Finset.univ.sum u := rfl
      _ = ({i0} : Finset (PrimVar S)).sum u := by rw [huniv]
      _ = u i0 := by simp
  have from_toX : ∀ u : GMon (PrimVar S), fromXaxis i0 (toXaxis i0 u) = u := by
    intro u
    funext i
    simp [fromXaxis, toXaxis, hall i]
  have toX_from : ∀ p : Mon2, p.2 = 0 → toXaxis i0 (fromXaxis i0 p) = p := by
    intro p hp2
    ext <;> simp [fromXaxis, toXaxis, hp2]
  have memX2 : ∀ p : Mon2, p ∈ X2 ↔ p.2 = 0 ∧ fromXaxis i0 p ∈ X := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, hup⟩
      have hp2 : p.2 = 0 := by rw [← hup]; rfl
      refine ⟨hp2, ?_⟩
      rw [← hup, from_toX]
      exact hu
    · rintro ⟨hp2, hpX⟩
      have : p = toXaxis i0 (fromXaxis i0 p) := (toX_from p hp2).symm
      rw [this]
      exact Finset.mem_image.mpr ⟨fromXaxis i0 p, hpX, rfl⟩
  have hX2card : X2.card = S.mult := by
    dsimp [X2]
    rw [Finset.card_image_of_injOn]
    · exact hcardX
    · intro u _ v _ huv
      rw [← from_toX u, ← from_toX v, huv]
  have hDiv2 : DivClosed2 X2 := by
    constructor
    · rw [memX2]
      have hz : fromXaxis i0 zero2 = (0 : GMon (PrimVar S)) := by
        funext i; simp [fromXaxis, zero2]
      exact ⟨rfl, by rw [hz]; exact hdiv.1⟩
    · intro p hp q hq1 hq2
      rw [memX2] at hp ⊢
      have hq2zero : q.2 = 0 := by omega
      refine ⟨hq2zero, ?_⟩
      have hle : fromXaxis i0 q ≤ fromXaxis i0 p := by
        intro i
        simp [fromXaxis]
        omega
      exact hdiv.2 (fromXaxis i0 p) hp.2 (fromXaxis i0 q) hle
  have hzero2 : f2 zero2 = 0 := by
    have hz : fromXaxis i0 zero2 = (0 : GMon (PrimVar S)) := by
      funext i; simp [fromXaxis, zero2]
    simp [f2, hz, hzero_f]
  have hinj2 : Set.InjOn f2 (↑X2 : Set Mon2) := by
    intro p hp q hq hpq
    have hp' : p ∈ X2 := by simpa using hp
    have hq' : q ∈ X2 := by simpa using hq
    rw [memX2] at hp' hq'
    have hf : f (fromXaxis i0 p) = f (fromXaxis i0 q) := hpq
    have hpq' := hinj hp'.2 hq'.2 hf
    apply Prod.ext
    · have := congrFun hpq' i0
      simpa [fromXaxis] using this
    · omega
  have hmorph2 : ∀ p ∈ X2, ∀ q ∈ X2, p + q ∈ X2 → f2 (p + q) = f2 p + f2 q := by
    intro p hp q hq hpq
    rw [memX2] at hp hq hpq
    have hfrom_add : fromXaxis i0 (p + q) = fromXaxis i0 p + fromXaxis i0 q := by
      funext i
      simp [fromXaxis, Pi.add_apply]
    have hsumX : fromXaxis i0 p + fromXaxis i0 q ∈ X := by simpa [← hfrom_add] using hpq.2
    have hm := hmorph (fromXaxis i0 p) hp.2 (fromXaxis i0 q) hq.2 hsumX
    change f (fromXaxis i0 (p + q)) = f (fromXaxis i0 p) + f (fromXaxis i0 q)
    rw [hfrom_add]
    exact hm
  have hapery2 : ∀ p ∈ X2, f2 p ∈ S.apery := by
    intro p hp
    rw [memX2] at hp
    exact hApery (fromXaxis i0 p) hp.2
  have hmemD2 : ∀ p : Mon2, p ∈ D2 X2 ↔ p.2 = 0 ∧ fromXaxis i0 p ∈ gD X := by
    intro p
    rw [mem_D2, gD, Finset.mem_filter]
    constructor
    · rintro ⟨hpX, hdeg⟩
      rw [memX2] at hpX
      refine ⟨hpX.1, hpX.2, ?_⟩
      have hdeg' := hdeg
      have hg := hgDeg_eval (fromXaxis i0 p)
      have hfrom : fromXaxis i0 p i0 = p.1 := by simp [fromXaxis]
      unfold deg2 at hdeg'
      omega
    · rintro ⟨hp2, huX, hdegD⟩
      refine ⟨(memX2 p).mpr ⟨hp2, huX⟩, ?_⟩
      have hdeg := hdegD
      have hg := hgDeg_eval (fromXaxis i0 p)
      have hfrom : fromXaxis i0 p i0 = p.1 := by simp [fromXaxis]
      unfold deg2
      omega
  have hD2card : (D2 X2).card = (XcapD S).card := by
    have himg : (D2 X2).image (fromXaxis i0) = gD X := by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_image.mp hu with ⟨p, hpD, hup⟩
        have hp := (hmemD2 p).mp hpD
        rw [← hup]
        exact hp.2
      · intro hu
        have huX : u ∈ X := (Finset.mem_filter.mp hu).1
        have huDeg : 2 ≤ gDeg u := (Finset.mem_filter.mp hu).2
        have hdeg_to : 2 ≤ deg2 (toXaxis i0 u) := by
          have hg := hgDeg_eval u
          simp [deg2, toXaxis] at hg ⊢
          omega
        have hpX2 : toXaxis i0 u ∈ X2 := by
          rw [memX2]
          refine ⟨rfl, ?_⟩
          rw [from_toX u]
          exact huX
        have hpD : toXaxis i0 u ∈ D2 X2 := by
          rw [mem_D2]
          exact ⟨hpX2, hdeg_to⟩
        refine Finset.mem_image.mpr ⟨toXaxis i0 u, hpD, ?_⟩
        exact from_toX u
    have hinj_from : Set.InjOn (fromXaxis i0) (↑(D2 X2) : Set Mon2) := by
      intro p hp q hq hpq
      have hpD : p ∈ D2 X2 := by simpa using hp
      have hqD : q ∈ D2 X2 := by simpa using hq
      have hp2 : p.2 = 0 := (memX2 p).mp (Finset.mem_filter.mp hpD).1 |>.1
      have hq2 : q.2 = 0 := (memX2 q).mp (Finset.mem_filter.mp hqD).1 |>.1
      have h1 := congrFun hpq i0
      apply Prod.ext
      · simpa [fromXaxis] using h1
      · omega
    have hcardimg := Finset.card_image_of_injOn hinj_from
    rw [himg] at hcardimg
    exact hcardimg.symm.trans hDcard
  -- `X2` is a one-row rectangle
  have hrow0 : rowWidth X2 0 = S.mult := by
    have hfilt : X2.filter (fun p : Mon2 => p.2 = 0) = X2 := by
      apply Finset.Subset.antisymm (Finset.filter_subset _ _)
      intro p hp
      exact Finset.mem_filter.mpr ⟨hp, ((memX2 p).mp hp).1⟩
    unfold rowWidth
    change (X2.filter (fun p : Mon2 => p.2 = 0)).card = S.mult
    rw [hfilt, hX2card]
  have hX2rect : X2 = rectRows S.mult (Finset.range 1) := by
    ext p
    constructor
    · intro hp
      have hp2 : p.2 = 0 := ((memX2 p).mp hp).1
      rw [mem_rectRows]
      refine ⟨?_, by rw [Finset.mem_range]; omega⟩
      have hlt := (mem_row_iff X2 hDiv2 p.1 p.2).mp hp
      rwa [hp2, hrow0] at hlt
    · intro hp
      rw [mem_rectRows] at hp
      rw [Finset.mem_range] at hp
      have hp2 : p.2 = 0 := by omega
      have hlt : p.1 < rowWidth X2 0 := by rw [hrow0]; exact hp.1
      have hpX : (p.1, 0) ∈ X2 := (mem_row_iff X2 hDiv2 p.1 0).mpr hlt
      have hpeq : p = (p.1, 0) := by ext <;> simp [hp2]
      rwa [hpeq]
  have hm2 : 2 ≤ S.mult := mult_ge_two_ns S
  have hRcard : (rectRows S.mult (Finset.range 1)).card = S.mult := by
    rw [rectRows_card]
    simp
  have hsub : rectRows S.mult (Finset.range 1) ⊆ X2 := by rw [← hX2rect]
  have hcard2 : 2 ≤ (rectRows S.mult (Finset.range 1)).card := by
    rw [hRcard]; exact hm2
  rcases rectRows_complement_match S.mult 1 (by omega) (by omega) hsub hcard2 with
    ⟨M, hM, hcov, _⟩
  rw [hRcard] at hcov
  have hvm2 : S.mult - 2 ≤ vm2 X2 := by
    have hle := covered2_le_vm2 hM
    omega
  have hvmroot := vm2_le_root S hDiv2 hzero2 hinj2 hmorph2 hapery2
  have hDval : (XcapD S).card = S.mult - 2 := by
    rw [XcapD_card S, he]
  rw [he, hDval]
  have hvmroot_ge : S.mult - 2 ≤ Paper32.vm S := le_trans hvm2 hvmroot
  omega

end CaseE2

/-- Paper 32, Theorem `thm:e-le3`, reduced from the recalled Eliahou
propositions (packaged in `RecEliahouDivset`). -/
theorem thm_e_le3 (S : NS) (he : S.embeddingDim ≤ 3) (hrec : RecEliahouDivset S) :
    S.embeddingDim * Paper32.vm S ≥ 2 * (XcapD S).card := by
  have hge2 : 2 ≤ S.embeddingDim := Paper31.two_le_embeddingDim S
  rcases (by omega : S.embeddingDim = 2 ∨ S.embeddingDim = 3) with h2 | h3
  · simpa [h2] using case_e2 S h2 hrec
  · simpa [h3] using case_e3 S h3 hrec

/-! ## End of first development chunk (to be completed) -/

end Paper32
end NumericalSemigroup
