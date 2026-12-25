import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper33LB2

/-! # Fourth-core definitions: boundary simplices and linear maps mod m_d

This file sets up the objects needed for the fourth-core workstream of
Paper 33 v4: the two-dimensional triangle `tri2`, the boundary simplex
`bdry d` (denoted `B_d` in the paper), the full simplex `simplexS d`
(denoted `S_d`), the integer `m_d = (3d^2+3d+2)/2 = |B_d|`, and the
linear residue map `linZMod`.  All statements are exact finite-set
statements; no axioms are introduced. -/

namespace NumericalSemigroup.Paper33

open scoped BigOperators
set_option linter.all false
noncomputable section

/-! ## The 2D triangle `tri2 d = {(i,j) : i+j <= d}` -/

/-- The two-dimensional discrete triangle of side `d`: all pairs `(i,j)` of
natural numbers with `i + j <= d`. -/
def tri2 (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1)).biUnion (fun i =>
    (Finset.range (d + 1 - i)).image (fun j => (i, j)))

/-- Membership in `tri2 d` is exactly the linear inequality `i + j <= d`. -/
lemma mem_tri2 {d : ℕ} {p : ℕ × ℕ} :
    p ∈ tri2 d ↔ p.1 + p.2 ≤ d := by
  simp only [tri2, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    omega
  · intro h
    refine ⟨p.1, by omega, p.2, by omega, rfl⟩

/-- The rows of `tri2 d` (indexed by the first coordinate) are pairwise
disjoint finite sets. -/
lemma tri2_disjoint (d : ℕ) :
    (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint
      (fun i => (Finset.range (d + 1 - i)).image (fun j => (i, j))) := by
  intro i hi j hj hne
  change Disjoint ((Finset.range (d + 1 - i)).image (fun k => (i, k)))
    ((Finset.range (d + 1 - j)).image (fun k => (j, k)))
  rw [Finset.disjoint_left]
  intro p hpi hpj
  simp only [Finset.mem_image] at hpi hpj
  rcases hpi with ⟨a, ha, rfl⟩
  rcases hpj with ⟨b, hb, hEq⟩
  exact hne (congrArg Prod.fst hEq).symm

/-- The elementary sum `sum_{i<N} (N - i) = N(N+1)/2`, stated without
division as `2 * sum = N(N+1)`. -/
lemma sum_range_sub_mul_two (N : ℕ) :
    2 * (∑ i ∈ Finset.range N, (N - i)) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hlast : n + 1 - n = 1 := by omega
      rw [hlast]
      have h : ∀ i ∈ Finset.range n, (n + 1 - i) = (n - i) + 1 := by
        intro i hi; have := Finset.mem_range.mp hi; omega
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
      have hcard : (∑ i ∈ Finset.range n, (1:ℕ)) = n := by simp
      rw [hcard]
      simp only [Nat.mul_add, Nat.mul_one, ih]
      ring

/-- Cardinality of the 2D triangle: `|tri2 d| = (d+1)(d+2)/2`. -/
lemma tri2_card (d : ℕ) : (tri2 d).card = (d + 1) * (d + 2) / 2 := by
  rw [tri2, Finset.card_biUnion (tri2_disjoint d)]
  have h : ∀ i ∈ Finset.range (d + 1),
      ((Finset.range (d + 1 - i)).image (fun j => (i, j))).card = d + 1 - i := by
    intro i hi
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact congrArg Prod.snd h
  rw [Finset.sum_congr rfl h]
  apply Nat.eq_div_of_mul_eq_right (by norm_num : (2:ℕ) ≠ 0)
  have h2 := sum_range_sub_mul_two (d + 1)
  rw [mul_comm]
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2

/-- The triangle with first coordinate positive. -/
def tri2Pos (d : ℕ) : Finset (ℕ × ℕ) :=
  (tri2 d).filter (fun p => 1 ≤ p.1)

/-- The triangle with both coordinates positive. -/
def tri2Pos2 (d : ℕ) : Finset (ℕ × ℕ) :=
  (tri2 d).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2)

/-- Membership in `tri2Pos`. -/
lemma mem_tri2Pos {d : ℕ} {p : ℕ × ℕ} :
    p ∈ tri2Pos d ↔ 1 ≤ p.1 ∧ p.1 + p.2 ≤ d := by
  simp only [tri2Pos, Finset.mem_filter, mem_tri2]
  constructor
  · rintro ⟨h, h1⟩; exact ⟨h1, h⟩
  · rintro ⟨h1, h⟩; exact ⟨h, h1⟩

/-- Membership in `tri2Pos2`. -/
lemma mem_tri2Pos2 {d : ℕ} {p : ℕ × ℕ} :
    p ∈ tri2Pos2 d ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ d := by
  simp only [tri2Pos2, Finset.mem_filter, mem_tri2]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨h, h1, h2⟩

/-- The row with first coordinate zero. -/
def tri2Row0 (d : ℕ) : Finset (ℕ × ℕ) :=
  (tri2 d).filter (fun p => p.1 = 0)

/-- The row with first coordinate zero is the image of `range (d+1)`. -/
lemma tri2Row0_eq_image (d : ℕ) :
    tri2Row0 d = (Finset.range (d + 1)).image (fun j => (0, j)) := by
  ext p
  simp only [tri2Row0, Finset.mem_filter, mem_tri2, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨hp, h1⟩
    refine ⟨p.2, by omega, ?_⟩
    ext <;> simp [h1]
  · rintro ⟨j, hj, rfl⟩
    simp only [Prod.mk.eta]
    exact ⟨by omega, by simp⟩

/-- `tri2 d` splits disjointly into the row `p.1 = 0` and `tri2Pos d`. -/
lemma tri2_eq_row0_union_pos (d : ℕ) :
    tri2 d = tri2Row0 d ∪ tri2Pos d := by
  ext p
  simp only [tri2Row0, tri2Pos, Finset.mem_union, Finset.mem_filter, mem_tri2]
  constructor
  · intro hp
    by_cases h : p.1 = 0
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, by omega⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

/-- The row `p.1 = 0` and `tri2Pos d` are disjoint. -/
lemma disjoint_row0_pos (d : ℕ) : Disjoint (tri2Row0 d) (tri2Pos d) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [tri2Row0, tri2Pos, Finset.mem_filter] at h1 h2
  omega

/-- Cardinality of `tri2Pos d`, stated as `2 * card = d(d+1)`. -/
lemma two_mul_tri2Pos_card (d : ℕ) : 2 * (tri2Pos d).card = d * (d + 1) := by
  have hsplit := tri2_eq_row0_union_pos d
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint (disjoint_row0_pos d)] at hcard
  have hrow : (tri2Row0 d).card = d + 1 := by
    rw [tri2Row0_eq_image]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h; exact congrArg Prod.snd h
  have htri := tri2_card d
  have hmul : 2 * (tri2 d).card = (d + 1) * (d + 2) := by
    rw [htri]
    exact Nat.mul_div_cancel' (by
      -- `(d+1)(d+2)` is even
      have he := Nat.even_mul_succ_self (d + 1)
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        (even_iff_two_dvd.mp he))
  rw [hrow] at hcard
  -- `hcard : card (tri2 d) = d + 1 + card (tri2Pos d)`
  have h2 : 2 * ((d + 1) + (tri2Pos d).card) = (d + 1) * (d + 2) := by
    rw [← hcard]; exact hmul
  rw [Nat.mul_add] at h2
  rw [show 2 * (d + 1) = 2 * d + 2 by ring] at h2
  have hcalc : (d + 1) * (d + 2) = 2 * (d + 1) + d * (d + 1) := by ring
  rw [hcalc] at h2
  omega

/-- Cardinality of `tri2Pos d`: `|tri2Pos d| = d(d+1)/2`. -/
lemma tri2Pos_card (d : ℕ) : (tri2Pos d).card = d * (d + 1) / 2 := by
  apply Nat.eq_div_of_mul_eq_right (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_comm]
  simpa [mul_comm] using two_mul_tri2Pos_card d

/-- The column with second coordinate zero inside `tri2Pos`. -/
def tri2PosCol0 (d : ℕ) : Finset (ℕ × ℕ) :=
  (tri2Pos d).filter (fun p => p.2 = 0)

/-- The column `p.2 = 0` inside `tri2Pos` is the image of `range d` under
`i ↦ (i+1, 0)`. -/
lemma tri2PosCol0_eq_image (d : ℕ) :
    tri2PosCol0 d = (Finset.range d).image (fun i => (i + 1, 0)) := by
  ext p
  simp only [tri2PosCol0, tri2Pos, Finset.mem_filter, mem_tri2, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, hsum⟩, h2⟩
    refine ⟨p.1 - 1, by omega, ?_⟩
    ext <;> simp <;> omega
  · rintro ⟨i, hi, rfl⟩
    simp only [Prod.mk.eta]
    exact ⟨⟨by omega, by omega⟩, by simp⟩

/-- `tri2Pos d` splits disjointly into the column `p.2 = 0` and `tri2Pos2 d`. -/
lemma tri2Pos_eq_col0_union_pos2 (d : ℕ) :
    tri2Pos d = tri2PosCol0 d ∪ tri2Pos2 d := by
  ext p
  simp only [tri2PosCol0, tri2Pos2, tri2Pos, Finset.mem_union, Finset.mem_filter,
    mem_tri2]
  constructor
  · rintro ⟨hp, h1⟩
    by_cases h2 : p.2 = 0
    · exact Or.inl ⟨⟨hp, h1⟩, h2⟩
    · exact Or.inr ⟨hp, h1, by omega⟩
  · rintro ((⟨⟨hp, h1⟩, _⟩) | ⟨hp, h1, h2⟩)
    · exact ⟨hp, h1⟩
    · exact ⟨hp, h1⟩

/-- Disjointness of the column and `tri2Pos2`. -/
lemma disjoint_col0_pos2 (d : ℕ) : Disjoint (tri2PosCol0 d) (tri2Pos2 d) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [tri2PosCol0, tri2Pos2, Finset.mem_filter] at h1 h2
  omega

/-- Cardinality of `tri2Pos2 d`, stated as `2 * card = d(d-1)`. -/
lemma two_mul_tri2Pos2_card (d : ℕ) : 2 * (tri2Pos2 d).card = d * (d - 1) := by
  have hsplit := tri2Pos_eq_col0_union_pos2 d
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint (disjoint_col0_pos2 d)] at hcard
  have hcol : (tri2PosCol0 d).card = d := by
    rw [tri2PosCol0_eq_image]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      have := congrArg Prod.fst h
      simpa using this
  have hpos := two_mul_tri2Pos_card d
  have h2 : 2 * (d + (tri2Pos2 d).card) = d * (d + 1) := by
    rw [hcol] at hcard
    rw [hcard] at hpos
    exact hpos
  rw [Nat.mul_add] at h2
  have hcalc : d * (d + 1) = 2 * d + d * (d - 1) := by
    rcases d with _ | n
    · simp
    · simp [Nat.succ_mul, Nat.mul_succ]; ring
  rw [hcalc] at h2
  omega

/-- Cardinality of `tri2Pos2 d`: `|tri2Pos2 d| = d(d-1)/2`. -/
lemma tri2Pos2_card (d : ℕ) : (tri2Pos2 d).card = d * (d - 1) / 2 := by
  apply Nat.eq_div_of_mul_eq_right (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_comm]
  simpa [mul_comm] using two_mul_tri2Pos2_card d

/-! ## The boundary simplex `bdry d = B_d` in `ℕ³` -/

/-- The face `x = 0` of the boundary simplex. -/
def bdryX (d : ℕ) : Finset P3 :=
  (tri2 d).image (fun p : ℕ × ℕ => (⟨0, p.1, p.2⟩ : P3))

/-- The part of the face `y = 0` with `x >= 1` (so disjoint from `bdryX`). -/
def bdryY (d : ℕ) : Finset P3 :=
  (tri2Pos d).image (fun p : ℕ × ℕ => (⟨p.1, 0, p.2⟩ : P3))

/-- The part of the face `z = 0` with `x >= 1` and `y >= 1`. -/
def bdryZ (d : ℕ) : Finset P3 :=
  (tri2Pos2 d).image (fun p : ℕ × ℕ => (⟨p.1, p.2, 0⟩ : P3))

/-- The boundary simplex `B_d`: points of `ℕ³` with coordinate sum at most
`d` and at least one zero coordinate, presented as a disjoint union of
three parameterized pieces. -/
def bdry (d : ℕ) : Finset P3 :=
  bdryX d ∪ bdryY d ∪ bdryZ d

/-- The full simplex `S_d = {u : |u| <= d}`. -/
def simplexS (d : ℕ) : Finset P3 :=
  (box (⟨d, d, d⟩ : P3)).filter (fun u => u.x + u.y + u.z ≤ d)

/-- The integer `m_d = (3d^2+3d+2)/2`, the cardinality of `B_d`. -/
def m_d (d : ℕ) : ℕ := (3 * d ^ 2 + 3 * d + 2) / 2

/-- Injectivity of the maps used to parametrize the faces. -/
lemma bdryX_map_inj : Function.Injective
    (fun p : ℕ × ℕ => (⟨0, p.1, p.2⟩ : P3)) := by
  intro p q h
  have h1 := congrArg P3.y h
  have h2 := congrArg P3.z h
  exact Prod.ext h1 h2

/-- Injectivity of the map parametrizing `bdryY`. -/
lemma bdryY_map_inj : Function.Injective
    (fun p : ℕ × ℕ => (⟨p.1, 0, p.2⟩ : P3)) := by
  intro p q h
  have h1 := congrArg P3.x h
  have h2 := congrArg P3.z h
  exact Prod.ext h1 h2

/-- Injectivity of the map parametrizing `bdryZ`. -/
lemma bdryZ_map_inj : Function.Injective
    (fun p : ℕ × ℕ => (⟨p.1, p.2, 0⟩ : P3)) := by
  intro p q h
  have h1 := congrArg P3.x h
  have h2 := congrArg P3.y h
  exact Prod.ext h1 h2

/-- Membership in the `x = 0` face: `x = 0` and `y + z <= d`. -/
lemma mem_bdryX {d : ℕ} {u : P3} :
    u ∈ bdryX d ↔ u.x = 0 ∧ u.y + u.z ≤ d := by
  simp only [bdryX, Finset.mem_image, mem_tri2]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp [hp]
  · rintro ⟨hx, hsum⟩
    refine ⟨(u.y, u.z), ?_, ?_⟩
    · show u.y + u.z ≤ d; exact hsum
    · apply P3.ext' <;> simp [hx]

/-- Membership in the `y = 0`, `x >= 1` piece. -/
lemma mem_bdryY {d : ℕ} {u : P3} :
    u ∈ bdryY d ↔ 1 ≤ u.x ∧ u.y = 0 ∧ u.x + u.z ≤ d := by
  simp only [bdryY, Finset.mem_image, mem_tri2Pos]
  constructor
  · rintro ⟨p, ⟨hp1, hp⟩, rfl⟩
    simp [hp1, hp]
  · rintro ⟨hx1, hy, hsum⟩
    refine ⟨(u.x, u.z), ⟨hx1, ?_⟩, ?_⟩
    · show u.x + u.z ≤ d; exact hsum
    · apply P3.ext' <;> simp [hy]

/-- Membership in the `z = 0`, `x,y >= 1` piece. -/
lemma mem_bdryZ {d : ℕ} {u : P3} :
    u ∈ bdryZ d ↔ 1 ≤ u.x ∧ 1 ≤ u.y ∧ u.z = 0 ∧ u.x + u.y ≤ d := by
  simp only [bdryZ, Finset.mem_image, mem_tri2Pos2]
  constructor
  · rintro ⟨p, ⟨hp1, hp2, hp⟩, rfl⟩
    simp [hp1, hp2, hp]
  · rintro ⟨hx1, hy1, hz, hsum⟩
    refine ⟨(u.x, u.y), ⟨hx1, hy1, ?_⟩, ?_⟩
    · show u.x + u.y ≤ d; exact hsum
    · apply P3.ext' <;> simp [hz]

/-- Exact membership characterization of `B_d`: coordinate sum at most `d`
and at least one zero coordinate. -/
lemma mem_bdry {d : ℕ} {u : P3} :
    u ∈ bdry d ↔ u.x + u.y + u.z ≤ d ∧ (u.x = 0 ∨ u.y = 0 ∨ u.z = 0) := by
  simp only [bdry, Finset.mem_union, mem_bdryX, mem_bdryY, mem_bdryZ]
  constructor
  · rintro ((⟨hx, hs⟩ | ⟨hx1, hy, hs⟩) | ⟨hx1, hy1, hz, hs⟩)
    · exact ⟨by omega, Or.inl hx⟩
    · exact ⟨by omega, Or.inr (Or.inl hy)⟩
    · exact ⟨by omega, Or.inr (Or.inr hz)⟩
  · rintro ⟨hsum, hzero⟩
    by_cases hx0 : u.x = 0
    · exact Or.inl (Or.inl ⟨hx0, by omega⟩)
    · have hx1 : 1 ≤ u.x := by omega
      by_cases hy0 : u.y = 0
      · exact Or.inl (Or.inr ⟨hx1, hy0, by omega⟩)
      · have hy1 : 1 ≤ u.y := by omega
        have hz0 : u.z = 0 := by
          rcases hzero with h | h | h
          · exact absurd h hx0
          · exact absurd h hy0
          · exact h
        exact Or.inr ⟨hx1, hy1, hz0, by omega⟩

/-- Membership in the full simplex `S_d`. -/
lemma mem_simplexS {d : ℕ} {u : P3} :
    u ∈ simplexS d ↔ u.x + u.y + u.z ≤ d := by
  simp only [simplexS, Finset.mem_filter, mem_box, ple]
  constructor
  · intro h; exact h.2
  · intro h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

/-- Every boundary point is a simplex point. -/
lemma bdry_subset_simplexS (d : ℕ) : bdry d ⊆ simplexS d := by
  intro u hu
  rw [mem_simplexS]
  exact (mem_bdry.mp hu).1

/-- The three parametrized pieces of `bdry d` are pairwise disjoint. -/
lemma disjoint_bdryX_bdryY (d : ℕ) : Disjoint (bdryX d) (bdryY d) := by
  rw [Finset.disjoint_left]
  intro u hx hy
  rw [mem_bdryX] at hx
  rw [mem_bdryY] at hy
  omega

/-- `bdryX` is disjoint from `bdryZ`. -/
lemma disjoint_bdryX_bdryZ (d : ℕ) : Disjoint (bdryX d) (bdryZ d) := by
  rw [Finset.disjoint_left]
  intro u hx hz
  rw [mem_bdryX] at hx
  rw [mem_bdryZ] at hz
  omega

/-- `bdryY` is disjoint from `bdryZ`. -/
lemma disjoint_bdryY_bdryZ (d : ℕ) : Disjoint (bdryY d) (bdryZ d) := by
  rw [Finset.disjoint_left]
  intro u hy hz
  rw [mem_bdryY] at hy
  rw [mem_bdryZ] at hz
  omega

/-- `bdryX ∪ bdryY` is disjoint from `bdryZ`. -/
lemma disjoint_bdryXY_bdryZ (d : ℕ) :
    Disjoint (bdryX d ∪ bdryY d) (bdryZ d) := by
  rw [Finset.disjoint_union_left]
  exact ⟨disjoint_bdryX_bdryZ d, disjoint_bdryY_bdryZ d⟩

/-- Cardinalities of the three faces, doubled to avoid division. -/
lemma two_mul_bdryX_card (d : ℕ) : 2 * (bdryX d).card = (d + 1) * (d + 2) := by
  rw [bdryX, Finset.card_image_of_injective _ bdryX_map_inj, tri2_card]
  exact Nat.mul_div_cancel' (by
    have he := Nat.even_mul_succ_self (d + 1)
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (even_iff_two_dvd.mp he))

/-- Cardinality of `bdryY`, doubled. -/
lemma two_mul_bdryY_card (d : ℕ) : 2 * (bdryY d).card = d * (d + 1) := by
  rw [bdryY, Finset.card_image_of_injective _ bdryY_map_inj]
  exact two_mul_tri2Pos_card d

/-- Cardinality of `bdryZ`, doubled. -/
lemma two_mul_bdryZ_card (d : ℕ) : 2 * (bdryZ d).card = d * (d - 1) := by
  rw [bdryZ, Finset.card_image_of_injective _ bdryZ_map_inj]
  exact two_mul_tri2Pos2_card d

/-- Cardinality of the boundary simplex: `|B_d| = m_d = (3d^2+3d+2)/2`. -/
lemma bdry_card (d : ℕ) : (bdry d).card = m_d d := by
  rw [bdry, Finset.card_union_of_disjoint (disjoint_bdryXY_bdryZ d),
    Finset.card_union_of_disjoint (disjoint_bdryX_bdryY d)]
  show (bdryX d).card + (bdryY d).card + (bdryZ d).card =
      (3 * d ^ 2 + 3 * d + 2) / 2
  apply Nat.eq_div_of_mul_eq_right (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_comm]
  have hX := two_mul_bdryX_card d
  have hY := two_mul_bdryY_card d
  have hZ := two_mul_bdryZ_card d
  have hsum : ((bdryX d).card + (bdryY d).card + (bdryZ d).card) * 2 =
      2 * (bdryX d).card + 2 * (bdryY d).card + 2 * (bdryZ d).card := by ring
  rw [hsum, hX, hY, hZ]
  rcases d with _ | n
  · simp
  · -- `d = n+1`: verify the polynomial identity
    simp [Nat.succ_mul, Nat.mul_succ]
    ring

/-! ## Linear maps modulo `m` -/

/-- The linear residue map `u ↦ a u_x + b u_y + c u_z (mod m)` with integer
coefficients `a,b,c`. -/
def linZMod (m : ℕ) (a b c : ℤ) (u : P3) : ZMod m :=
  ((a * (u.x : ℤ) + b * (u.y : ℤ) + c * (u.z : ℤ) : ℤ) : ZMod m)

/-- `B_d` admits an injective linear map modulo `m_d`. -/
def HasInjBd (d : ℕ) : Prop :=
  ∃ a b c : ℤ, Set.InjOn (fun u : P3 => linZMod (m_d d) a b c u) (bdry d : Set P3)

end

end NumericalSemigroup.Paper33
