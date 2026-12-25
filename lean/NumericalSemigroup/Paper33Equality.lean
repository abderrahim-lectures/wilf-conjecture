import NumericalSemigroup.Paper33LB2

/-!
# Paper 33 — Equality workstream (`thm:pdfamily`, `prop:pclassification`, `thm:coprimepair`)

This module formalizes the equality family `P_d` of Paper 33 v4 together with
the partial-tripod classification and the coprime-pair injection theorem.
It imports the existing base modules `Paper33Base` and `Paper33LB2` (boxes and
the box-complement matching bound).

Everything is proved in the kernel with standard axioms only.  The two finite
census clauses of `prop:pclassification` are exposed as one explicit `Prop`
bridge (`PCensusBridge`), which is never assumed by the unconditional theorems.
-/

namespace NumericalSemigroup.Paper33

open scoped BigOperators

set_option linter.all false

noncomputable section

/-! ## Coordinate permutations on `P3` -/

/-- The `i`-th coordinate of a point of `ℕ³` (`i ∈ {0,1,2}`). -/
def pcoord (i : Fin 3) (u : P3) : ℕ :=
  if i.val = 0 then u.x else if i.val = 1 then u.y else u.z

/-- Build a point of `ℕ³` from its three coordinates. -/
def mkP3 (f : Fin 3 → ℕ) : P3 := ⟨f 0, f 1, f 2⟩

@[simp] lemma pcoord_zero (u : P3) : pcoord 0 u = u.x := by simp [pcoord]
@[simp] lemma pcoord_one (u : P3) : pcoord 1 u = u.y := by simp [pcoord]
@[simp] lemma pcoord_two (u : P3) : pcoord 2 u = u.z := by simp [pcoord]

lemma pcoord_mkP3 (i : Fin 3) (f : Fin 3 → ℕ) : pcoord i (mkP3 f) = f i := by
  fin_cases i <;> simp [pcoord, mkP3]

/-- Coordinate permutation of `ℕ³` induced by `σ : Equiv.Perm (Fin 3)`:
the new `i`-th coordinate is the old `σ i`-th coordinate. -/
def permP3 (σ : Equiv.Perm (Fin 3)) (u : P3) : P3 :=
  mkP3 (fun i => pcoord (σ i) u)

lemma pcoord_permP3 (σ : Equiv.Perm (Fin 3)) (u : P3) (i : Fin 3) :
    pcoord i (permP3 σ u) = pcoord (σ i) u := by
  simp [permP3, pcoord_mkP3]

lemma pcoord_permP3_permP3 (τ σ : Equiv.Perm (Fin 3)) (u : P3) (i : Fin 3) :
    pcoord i (permP3 τ (permP3 σ u)) = pcoord (σ (τ i)) u := by
  rw [pcoord_permP3, pcoord_permP3]

@[simp] lemma permP3_symm_permP3 (σ : Equiv.Perm (Fin 3)) (u : P3) :
    permP3 σ.symm (permP3 σ u) = u := by
  apply P3.ext'
  · simpa using pcoord_permP3_permP3 σ.symm σ u 0
  · simpa using pcoord_permP3_permP3 σ.symm σ u 1
  · simpa using pcoord_permP3_permP3 σ.symm σ u 2

@[simp] lemma permP3_permP3_symm (σ : Equiv.Perm (Fin 3)) (u : P3) :
    permP3 σ (permP3 σ.symm u) = u := by
  have h := permP3_symm_permP3 σ.symm u
  simpa using h

/-- Coordinate permutation of a finite subset of `ℕ³`. -/
def permFinset (σ : Equiv.Perm (Fin 3)) (X : Finset P3) : Finset P3 :=
  X.image (permP3 σ)

lemma mem_permFinset {σ : Equiv.Perm (Fin 3)} {X : Finset P3} {u : P3} :
    u ∈ permFinset σ X ↔ permP3 σ.symm u ∈ X := by
  simp only [permFinset, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hu
    exact ⟨permP3 σ.symm u, hu, by simpa using permP3_permP3_symm σ u⟩

lemma p3CardPermFinset (σ : Equiv.Perm (Fin 3)) (X : Finset P3) :
    (permFinset σ X).card = X.card := by
  rw [permFinset, Finset.card_image_of_injOn]
  intro a _ b _ h
  have h' := congrArg (permP3 σ.symm) h
  simpa using h'

/-- Two shape families are coordinate-permutation equivalent. -/
def IsCoordPerm (X Y : Finset P3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), permFinset σ X = Y

/-! ## Boxes, cardinality, and the tripod family -/

/-- Cardinality of an integer box `[0,w]` in `ℕ³`. -/
def boxEquiv (w : P3) : box w ≃ Fin (w.x + 1) × Fin (w.y + 1) × Fin (w.z + 1) where
  toFun u :=
    (⟨u.val.x, by have h := (mem_box.mp u.property).1; omega⟩,
     ⟨u.val.y, by have h := (mem_box.mp u.property).2.1; omega⟩,
     ⟨u.val.z, by have h := (mem_box.mp u.property).2.2; omega⟩)
  invFun p :=
    ⟨⟨p.1.val, p.2.1.val, p.2.2.val⟩, by
      rw [mem_box]
      exact ⟨Nat.lt_succ_iff.mp p.1.isLt, Nat.lt_succ_iff.mp p.2.1.isLt,
        Nat.lt_succ_iff.mp p.2.2.isLt⟩⟩
  left_inv u := by apply Subtype.ext; apply P3.ext' <;> rfl
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext; rfl
    · apply Prod.ext <;> apply Fin.ext <;> rfl

lemma box_card (w : P3) :
    (box w).card = (w.x + 1) * (w.y + 1) * (w.z + 1) := by
  have h := Fintype.card_congr (boxEquiv w)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  rw [h]; ring

/-- The box `[0, d + a e₁]`. -/
def box1 (d : P3) (a : ℕ) : Finset P3 := box ⟨d.x + a, d.y, d.z⟩
/-- The box `[0, d + a e₂]`. -/
def box2 (d : P3) (a : ℕ) : Finset P3 := box ⟨d.x, d.y + a, d.z⟩
/-- The box `[0, d + a e₃]`. -/
def box3 (d : P3) (a : ℕ) : Finset P3 := box ⟨d.x, d.y, d.z + a⟩

lemma mem_box1 {d : P3} {a : ℕ} {u : P3} :
    u ∈ box1 d a ↔ u.x ≤ d.x + a ∧ u.y ≤ d.y ∧ u.z ≤ d.z := by
  simp [box1, mem_box, ple]

lemma mem_box2 {d : P3} {a : ℕ} {u : P3} :
    u ∈ box2 d a ↔ u.x ≤ d.x ∧ u.y ≤ d.y + a ∧ u.z ≤ d.z := by
  simp [box2, mem_box, ple]

lemma mem_box3 {d : P3} {a : ℕ} {u : P3} :
    u ∈ box3 d a ↔ u.x ≤ d.x ∧ u.y ≤ d.y ∧ u.z ≤ d.z + a := by
  simp [box3, mem_box, ple]

lemma box1_card (d : P3) (a : ℕ) :
    (box1 d a).card = (d.x + a + 1) * (d.y + 1) * (d.z + 1) := by
  rw [box1, box_card]

lemma box2_card (d : P3) (a : ℕ) :
    (box2 d a).card = (d.x + 1) * (d.y + a + 1) * (d.z + 1) := by
  rw [box2, box_card]

lemma box3_card (d : P3) (a : ℕ) :
    (box3 d a).card = (d.x + 1) * (d.y + 1) * (d.z + a + 1) := by
  rw [box3, box_card]

lemma box1_inter_box2 (d : P3) (a b : ℕ) :
    box1 d a ∩ box2 d b = box d := by
  ext u
  simp only [Finset.mem_inter, mem_box1, mem_box2, mem_box, ple]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, h2, h3⟩, ⟨h1, by omega, h3⟩⟩

lemma box1_inter_box3 (d : P3) (a c : ℕ) :
    box1 d a ∩ box3 d c = box d := by
  ext u
  simp only [Finset.mem_inter, mem_box1, mem_box3, mem_box, ple]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, h2, h3⟩, ⟨h1, h2, by omega⟩⟩

lemma box2_inter_box3 (d : P3) (b c : ℕ) :
    box2 d b ∩ box3 d c = box d := by
  ext u
  simp only [Finset.mem_inter, mem_box2, mem_box3, mem_box, ple]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by omega, h3⟩, ⟨h1, h2, by omega⟩⟩

lemma box1_inter_box2_inter_box3 (d : P3) (a b c : ℕ) :
    box1 d a ∩ box2 d b ∩ box3 d c = box d := by
  ext u
  simp only [Finset.mem_inter, mem_box1, mem_box2, mem_box3, mem_box, ple]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩, ⟨h7, h8, h9⟩⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨by omega, h2, h3⟩, ⟨h1, by omega, h3⟩⟩, ⟨h1, h2, by omega⟩⟩

/-- The partial tripod `X(d;a) = ⋃_{i=1}^3 [0, d + a_i e_i]`. -/
def tripod (d a : P3) : Finset P3 :=
  box1 d a.x ∪ box2 d a.y ∪ box3 d a.z

lemma mem_tripod {d a u : P3} :
    u ∈ tripod d a ↔ u ∈ box1 d a.x ∨ u ∈ box2 d a.y ∨ u ∈ box3 d a.z := by
  simp [tripod, Finset.mem_union]

lemma box1_subset_tripod (d a : P3) : box1 d a.x ⊆ tripod d a := by
  intro u hu; rw [mem_tripod]; exact Or.inl hu

lemma box2_subset_tripod (d a : P3) : box2 d a.y ⊆ tripod d a := by
  intro u hu; rw [mem_tripod]; exact Or.inr (Or.inl hu)

lemma box3_subset_tripod (d a : P3) : box3 d a.z ⊆ tripod d a := by
  intro u hu; rw [mem_tripod]; exact Or.inr (Or.inr hu)

/-- Cardinality of a partial tripod. -/
lemma tripod_card (d a : P3) :
    (tripod d a).card =
      (d.x + 1) * (d.y + 1) * (d.z + 1)
        + a.x * (d.y + 1) * (d.z + 1)
        + a.y * (d.x + 1) * (d.z + 1)
        + a.z * (d.x + 1) * (d.y + 1) := by
  classical
  let D := (box d).card
  let B1 := box1 d a.x
  let B2 := box2 d a.y
  let B3 := box3 d a.z
  have hD : D = (d.x + 1) * (d.y + 1) * (d.z + 1) := box_card d
  have hB1 : B1.card = D + a.x * (d.y + 1) * (d.z + 1) := by
    rw [show B1.card = (d.x + a.x + 1) * (d.y + 1) * (d.z + 1) from box1_card d a.x, hD]
    ring
  have hB2 : B2.card = D + a.y * (d.x + 1) * (d.z + 1) := by
    rw [show B2.card = (d.x + 1) * (d.y + a.y + 1) * (d.z + 1) from box2_card d a.y, hD]
    ring
  have hB3 : B3.card = D + a.z * (d.x + 1) * (d.y + 1) := by
    rw [show B3.card = (d.x + 1) * (d.y + 1) * (d.z + a.z + 1) from box3_card d a.z, hD]
    ring
  have h12 : (B1 ∪ B2).card = D + a.x * (d.y + 1) * (d.z + 1)
      + a.y * (d.x + 1) * (d.z + 1) := by
    have h := Finset.card_union_add_card_inter B1 B2
    have hint : B1 ∩ B2 = box d := box1_inter_box2 d a.x a.y
    rw [hint] at h
    change (B1 ∪ B2).card + D = B1.card + B2.card at h
    rw [hB1, hB2] at h
    have h' : (B1 ∪ B2).card + D =
        (D + a.x * (d.y + 1) * (d.z + 1) + a.y * (d.x + 1) * (d.z + 1)) + D := by
      rw [h]; ring
    exact Nat.add_right_cancel h'
  have hinter : (B1 ∪ B2) ∩ B3 = box d := by
    change (box1 d a.x ∪ box2 d a.y) ∩ box3 d a.z = box d
    rw [Finset.union_inter_distrib_right, box1_inter_box3, box2_inter_box3, Finset.union_self]
  have h123 : ((B1 ∪ B2) ∪ B3).card =
      D + a.x * (d.y + 1) * (d.z + 1)
        + a.y * (d.x + 1) * (d.z + 1)
        + a.z * (d.x + 1) * (d.y + 1) := by
    have h := Finset.card_union_add_card_inter (B1 ∪ B2) B3
    rw [hinter] at h
    change ((B1 ∪ B2) ∪ B3).card + D = (B1 ∪ B2).card + B3.card at h
    rw [h12, hB3] at h
    have h' : ((B1 ∪ B2) ∪ B3).card + D =
        (D + a.x * (d.y + 1) * (d.z + 1)
          + a.y * (d.x + 1) * (d.z + 1)
          + a.z * (d.x + 1) * (d.y + 1)) + D := by
      rw [h]; ring
    exact Nat.add_right_cancel h'
  simpa [tripod, B1, B2, B3, hD] using h123

/-- The equality family `P_d = ⋃_i [0, d + p_i e_i]`, `p_i = d_i + 1`. -/
def Pd (d : P3) : Finset P3 :=
  tripod d ⟨d.x + 1, d.y + 1, d.z + 1⟩

lemma pdD_pos (d : P3) : 0 < (d.x + 1) * (d.y + 1) * (d.z + 1) := by
  positivity

lemma mem_Pd {d u : P3} :
    u ∈ Pd d ↔ u ∈ box1 d (d.x + 1) ∨ u ∈ box2 d (d.y + 1) ∨ u ∈ box3 d (d.z + 1) :=
  mem_tripod

lemma Pd_card (d : P3) :
    (Pd d).card = 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) := by
  rw [Pd, tripod_card]
  ring

lemma isDivset_box (w : P3) : IsDivset (box w) := by
  constructor
  · exact pzero_mem_box w
  · intro u hu v hv
    rw [mem_box] at hu ⊢
    exact ⟨le_trans hv.1 hu.1, le_trans hv.2.1 hu.2.1, le_trans hv.2.2 hu.2.2⟩

lemma isDivset_union {X Y : Finset P3} (hX : IsDivset X) (hY : IsDivset Y) :
    IsDivset (X ∪ Y) := by
  constructor
  · exact Finset.mem_union_left _ hX.1
  · intro u hu v hv
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_union_left _ (hX.2 u h v hv)
    · exact Finset.mem_union_right _ (hY.2 u h v hv)

lemma isDivset_tripod (d a : P3) : IsDivset (tripod d a) := by
  have h12 : IsDivset (box1 d a.x ∪ box2 d a.y) :=
    isDivset_union (isDivset_box _) (isDivset_box _)
  have h123 : IsDivset ((box1 d a.x ∪ box2 d a.y) ∪ box3 d a.z) :=
    isDivset_union h12 (isDivset_box _)
  simpa [tripod, Finset.union_assoc] using h123

lemma isDivset_Pd (d : P3) : IsDivset (Pd d) := isDivset_tripod d _

/-- Coordinate bound from the divisor chain: a divset of size `N` has all
coordinates at most `N-1`. -/
lemma divset_coord_le_card {X : Finset P3} (hX : IsDivset X) {u : P3} (hu : u ∈ X) :
    u.x + 1 ≤ X.card ∧ u.y + 1 ≤ X.card ∧ u.z + 1 ≤ X.card := by
  have hxsub : (Finset.range (u.x + 1)).image (fun j => (⟨j, 0, 0⟩ : P3)) ⊆ X := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [Finset.mem_range] at hj
    apply hX.2 u hu
    simp only [ple]
    omega
  have hxcard : ((Finset.range (u.x + 1)).image (fun j => (⟨j, 0, 0⟩ : P3))).card =
      u.x + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ h
      exact congrArg P3.x h
  have hx : u.x + 1 ≤ X.card := by
    have := Finset.card_le_card hxsub
    omega
  have hysub : (Finset.range (u.y + 1)).image (fun j => (⟨0, j, 0⟩ : P3)) ⊆ X := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [Finset.mem_range] at hj
    apply hX.2 u hu
    simp only [ple]
    omega
  have hycard : ((Finset.range (u.y + 1)).image (fun j => (⟨0, j, 0⟩ : P3))).card =
      u.y + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ h
      exact congrArg P3.y h
  have hy : u.y + 1 ≤ X.card := by
    have := Finset.card_le_card hysub
    omega
  have hzsub : (Finset.range (u.z + 1)).image (fun j => (⟨0, 0, j⟩ : P3)) ⊆ X := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [Finset.mem_range] at hj
    apply hX.2 u hu
    simp only [ple]
    omega
  have hzcard : ((Finset.range (u.z + 1)).image (fun j => (⟨0, 0, j⟩ : P3))).card =
      u.z + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ h
      exact congrArg P3.z h
  have hz : u.z + 1 ≤ X.card := by
    have := Finset.card_le_card hzsub
    omega
  exact ⟨hx, hy, hz⟩

/-- Every divset of size at most `N` is contained in the box `[0,N-1]³`. -/
lemma divset_subset_box_of_card_le {X : Finset P3} (hX : IsDivset X) {N : ℕ}
    (hN : X.card ≤ N) : X ⊆ box (⟨N - 1, N - 1, N - 1⟩ : P3) := by
  intro u hu
  rw [mem_box, ple]
  change u.x ≤ N - 1 ∧ u.y ≤ N - 1 ∧ u.z ≤ N - 1
  have hc := divset_coord_le_card hX hu
  omega

/-! ## Degree-one points and corners of `Pd` -/

/-- The three degree-one points of `ℕ³`. -/
def e1 : P3 := ⟨1, 0, 0⟩
def e2 : P3 := ⟨0, 1, 0⟩
def e3 : P3 := ⟨0, 0, 1⟩

lemma mem_Pd_e1 (d : P3) : e1 ∈ Pd d := by
  rw [mem_Pd]
  left
  rw [mem_box1]
  simp only [e1]
  exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩

lemma mem_Pd_e2 (d : P3) : e2 ∈ Pd d := by
  rw [mem_Pd]
  right; left
  rw [mem_box2]
  simp only [e2]
  exact ⟨by omega, by omega, Nat.zero_le _⟩

lemma mem_Pd_e3 (d : P3) : e3 ∈ Pd d := by
  rw [mem_Pd]
  right; right
  rw [mem_box3]
  simp only [e3]
  exact ⟨by omega, Nat.zero_le _, by omega⟩

lemma deg_one_eq_e (u : P3) (hu : u.x + u.y + u.z = 1) :
    u = e1 ∨ u = e2 ∨ u = e3 := by
  rcases u with ⟨x, y, z⟩
  simp only at hu
  have hcases : (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0) ∨
      (x = 0 ∧ y = 0 ∧ z = 1) := by omega
  rcases hcases with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · left; apply P3.ext' <;> simp [e1, hx, hy, hz]
  · right; left; apply P3.ext' <;> simp [e2, hx, hy, hz]
  · right; right; apply P3.ext' <;> simp [e3, hx, hy, hz]

lemma n1_Pd (d : P3) : n1 (Pd d) = 3 := by
  classical
  have hfilt : (Pd d).filter (fun u => u.x + u.y + u.z = 1) = {e1, e2, e3} := by
    ext u
    constructor
    · intro hu
      obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp hu
      rcases deg_one_eq_e u hdeg with rfl | rfl | rfl <;> simp
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_Pd_e1 d, by simp [e1]⟩
      · exact Finset.mem_filter.mpr ⟨mem_Pd_e2 d, by simp [e2]⟩
      · exact Finset.mem_filter.mpr ⟨mem_Pd_e3 d, by simp [e3]⟩
  have hcard : ({e1, e2, e3} : Finset P3).card = 3 := by
    decide
  rw [show n1 (Pd d) = ((Pd d).filter (fun u => u.x + u.y + u.z = 1)).card from rfl, hfilt, hcard]

/-- The three corners of `Pd`. -/
def pdw1 (d : P3) : P3 := ⟨2 * d.x + 1, d.y, d.z⟩
def pdw2 (d : P3) : P3 := ⟨d.x, 2 * d.y + 1, d.z⟩
def pdw3 (d : P3) : P3 := ⟨d.x, d.y, 2 * d.z + 1⟩

lemma pdw1_eq_box1_top (d : P3) : pdw1 d = ⟨d.x + (d.x + 1), d.y, d.z⟩ := by
  apply P3.ext' <;> simp [pdw1] <;> omega

lemma pdw2_eq_box2_top (d : P3) : pdw2 d = ⟨d.x, d.y + (d.y + 1), d.z⟩ := by
  apply P3.ext' <;> simp [pdw2] <;> omega

lemma pdw3_eq_box3_top (d : P3) : pdw3 d = ⟨d.x, d.y, d.z + (d.z + 1)⟩ := by
  apply P3.ext' <;> simp [pdw3] <;> omega

lemma mem_Pd_pdw1 (d : P3) : pdw1 d ∈ Pd d := by
  rw [mem_Pd]; left; rw [mem_box1]
  rw [pdw1_eq_box1_top]
  simp [ple]

lemma mem_Pd_pdw2 (d : P3) : pdw2 d ∈ Pd d := by
  rw [mem_Pd]; right; left; rw [mem_box2]
  rw [pdw2_eq_box2_top]
  simp [ple]

lemma mem_Pd_pdw3 (d : P3) : pdw3 d ∈ Pd d := by
  rw [mem_Pd]; right; right; rw [mem_box3]
  rw [pdw3_eq_box3_top]
  simp [ple]

lemma corners_Pd_eq (d : P3) :
    corners (Pd d) = {pdw1 d, pdw2 d, pdw3 d} := by
  classical
  ext u
  constructor
  · intro hu
    rw [mem_corners] at hu
    obtain ⟨huX, hu0, hmax⟩ := hu
    rw [mem_Pd] at huX
    rcases huX with h1 | h2 | h3
    · have hle : ple u (pdw1 d) := by
        rw [pdw1_eq_box1_top]
        exact mem_box.mp h1
      have htop : pdw1 d ∈ Pd d := mem_Pd_pdw1 d
      have heq : pdw1 d = u := hmax (pdw1 d) htop hle
      simp [heq]
    · have hle : ple u (pdw2 d) := by
        rw [pdw2_eq_box2_top]
        exact mem_box.mp h2
      have htop : pdw2 d ∈ Pd d := mem_Pd_pdw2 d
      have heq : pdw2 d = u := hmax (pdw2 d) htop hle
      simp [heq]
    · have hle : ple u (pdw3 d) := by
        rw [pdw3_eq_box3_top]
        exact mem_box.mp h3
      have htop : pdw3 d ∈ Pd d := mem_Pd_pdw3 d
      have heq : pdw3 d = u := hmax (pdw3 d) htop hle
      simp [heq]
  · intro hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rw [mem_corners]
      refine ⟨mem_Pd_pdw1 d, ?_, ?_⟩
      · intro h; have := congrArg P3.x h; simp [pdw1, pzero] at this
      · intro v hv hle
        have hle' : 2 * d.x + 1 ≤ v.x ∧ d.y ≤ v.y ∧ d.z ≤ v.z := by
          simpa [ple, pdw1] using hle
        rw [mem_Pd] at hv
        rcases hv with hv1 | hv2 | hv3
        · rw [mem_box1] at hv1
          apply P3.ext' <;> simp [pdw1] <;> omega
        · rw [mem_box2] at hv2
          omega
        · rw [mem_box3] at hv3
          omega
    · rw [mem_corners]
      refine ⟨mem_Pd_pdw2 d, ?_, ?_⟩
      · intro h; have := congrArg P3.y h; simp [pdw2, pzero] at this
      · intro v hv hle
        have hle' : d.x ≤ v.x ∧ 2 * d.y + 1 ≤ v.y ∧ d.z ≤ v.z := by
          simpa [ple, pdw2] using hle
        rw [mem_Pd] at hv
        rcases hv with hv1 | hv2 | hv3
        · rw [mem_box1] at hv1
          omega
        · rw [mem_box2] at hv2
          apply P3.ext' <;> simp [pdw2] <;> omega
        · rw [mem_box3] at hv3
          omega
    · rw [mem_corners]
      refine ⟨mem_Pd_pdw3 d, ?_, ?_⟩
      · intro h; have := congrArg P3.z h; simp [pdw3, pzero] at this
      · intro v hv hle
        have hle' : d.x ≤ v.x ∧ d.y ≤ v.y ∧ 2 * d.z + 1 ≤ v.z := by
          simpa [ple, pdw3] using hle
        rw [mem_Pd] at hv
        rcases hv with hv1 | hv2 | hv3
        · rw [mem_box1] at hv1
          omega
        · rw [mem_box2] at hv2
          omega
        · rw [mem_box3] at hv3
          apply P3.ext' <;> simp [pdw3] <;> omega

lemma corners_Pd_card (d : P3) : (corners (Pd d)).card = 3 := by
  rw [corners_Pd_eq]
  have h1 : pdw1 d ≠ pdw2 d := by
    intro h; have := congrArg P3.x h; simp [pdw1, pdw2] at this; omega
  have h2 : pdw1 d ≠ pdw3 d := by
    intro h; have := congrArg P3.x h; simp [pdw1, pdw3] at this; omega
  have h3 : pdw2 d ≠ pdw3 d := by
    intro h; have := congrArg P3.y h; simp [pdw2, pdw3] at this; omega
  simp [h1, h2, h3]

lemma verts_Pd_card (d : P3) :
    (verts (Pd d)).card = 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 4 := by
  have hv := verts_card_add (isDivset_Pd d)
  have hc := corners_Pd_card d
  have hcard := Pd_card d
  omega


/-! ## The matching number and margin of `P_d` -/

/-- If `u ∈ P_d` and `u ∉ [0,d]`, then `u` lies in exactly one arm and exceeds
`d` in the corresponding coordinate. -/
lemma mem_Pd_arm_cases {d u : P3} (hu : u ∈ Pd d) (hnot : u ∉ box d) :
    (u ∈ box1 d (d.x + 1) ∧ d.x < u.x) ∨
    (u ∈ box2 d (d.y + 1) ∧ d.y < u.y) ∨
    (u ∈ box3 d (d.z + 1) ∧ d.z < u.z) := by
  rw [mem_Pd] at hu
  rcases hu with h1 | h2 | h3
  · left
    refine ⟨h1, ?_⟩
    rw [mem_box1] at h1
    by_contra hle
    exact hnot (by rw [mem_box]; exact ⟨by omega, h1.2.1, h1.2.2⟩)
  · right; left
    refine ⟨h2, ?_⟩
    rw [mem_box2] at h2
    by_contra hle
    exact hnot (by rw [mem_box]; exact ⟨h2.1, by omega, h2.2.2⟩)
  · right; right
    refine ⟨h3, ?_⟩
    rw [mem_box3] at h3
    by_contra hle
    exact hnot (by rw [mem_box]; exact ⟨h3.1, h3.2.1, by omega⟩)

/-- A point of `P_d` whose double is in `P_d` belongs to the central box `[0,d]`. -/
lemma double_mem_Pd_mem_box {d u : P3} (hu2 : padd u u ∈ Pd d) : u ∈ box d := by
  rw [mem_Pd] at hu2
  rw [mem_box, ple]
  rcases hu2 with h1 | h2 | h3
  · rw [mem_box1] at h1
    simp only [padd_x, padd_y, padd_z] at h1
    exact ⟨by omega, by omega, by omega⟩
  · rw [mem_box2] at h2
    simp only [padd_x, padd_y, padd_z] at h2
    exact ⟨by omega, by omega, by omega⟩
  · rw [mem_box3] at h3
    simp only [padd_x, padd_y, padd_z] at h3
    exact ⟨by omega, by omega, by omega⟩

/-- Two points outside the central box `[0,d]` have their sum outside `P_d`. -/
lemma arm_sum_not_mem_Pd {d u v : P3} (hu : u ∈ Pd d) (huC : u ∉ box d)
    (hv : v ∈ Pd d) (hvC : v ∉ box d) : padd u v ∉ Pd d := by
  intro hs0
  rcases mem_Pd_arm_cases hu huC with ⟨huA, hux⟩ | ⟨huA, huy⟩ | ⟨huA, huz⟩ <;>
  rcases mem_Pd_arm_cases hv hvC with ⟨hvA, hvx⟩ | ⟨hvA, hvy⟩ | ⟨hvA, hvz⟩ <;>
  rw [mem_Pd] at hs0 <;>
  rcases hs0 with hsA | hsA | hsA <;>
  simp only [mem_box1, mem_box2, mem_box3, padd_x, padd_y, padd_z] at huA hvA hsA <;>
  omega

/-- If `u ∈ P_d \ [0,d]` and `u + v ∈ P_d`, then `v ∈ [0,d]`. -/
lemma edge_other_mem_box {d u v : P3} (hu : u ∈ Pd d) (huC : u ∉ box d)
    (hv : v ∈ Pd d) (hsum : padd u v ∈ Pd d) : v ∈ box d := by
  rcases mem_Pd_arm_cases hu huC with ⟨huA, hux⟩ | ⟨huA, huy⟩ | ⟨huA, huz⟩ <;>
  rw [mem_Pd] at hsum <;>
  rcases hsum with hsA | hsA | hsA <;>
  simp only [mem_box1, mem_box2, mem_box3, padd_x, padd_y, padd_z] at huA hsA <;>
  rw [mem_box] <;>
  exact ⟨by omega, by omega, by omega⟩

/-- **General matching upper bound**: if the double of every vertex lies in the
central box `C = [0,d]` and no two points outside `C` have their sum in `X`,
then at most `2(|C|-1)` vertices can be covered by a loopy matching. -/
lemma vm_le_of_double_and_arm (X : Finset P3) (d : P3)
    (hdouble : ∀ u : P3, padd u u ∈ X → u ∈ box d)
    (harm : ∀ u v : P3, u ∈ X → u ∉ box d → v ∈ X → v ∉ box d → padd u v ∉ X) :
    vm X ≤ 2 * (box d).card - 2 := by
  classical
  let D := (box d).card
  let C := box d
  have hCcard : C.card = D := rfl
  have hDpos : 0 < D := by
    dsimp [D]
    exact Finset.card_pos.mpr ⟨pzero, pzero_mem_box d⟩
  have hC0 : pzero ∈ C := pzero_mem_box d
  have hCerase : (C.erase pzero).card = D - 1 := by
    rw [Finset.card_erase_of_mem hC0, hCcard]
  apply vm_le_of_forall
  intro M
  let Fix : Finset P3 := M.S.filter (fun u => M.partner u = u)
  let Rep : Finset P3 := M.S.filter (fun u => M.partner u ≠ u ∧ encP u < encP (M.partner u))
  let PairImg : Finset P3 := Rep.image M.partner
  have hFix_sub : Fix ⊆ M.S := fun u hu => (Finset.mem_filter.mp hu).1
  have hRep_sub : Rep ⊆ M.S := fun u hu => (Finset.mem_filter.mp hu).1
  have hPair_sub : PairImg ⊆ M.S := by
    intro y hy
    simp only [PairImg, Finset.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact M.hpartner u ((Finset.mem_filter.mp hu).1)
  have hSdecomp : M.S = Fix ∪ (Rep ∪ PairImg) := by
    ext u
    simp only [Finset.mem_union]
    constructor
    · intro huS
      by_cases hfix : M.partner u = u
      · left; exact Finset.mem_filter.mpr ⟨huS, hfix⟩
      · right
        have hne_partner : M.partner u ≠ u := hfix
        have hne_enc : encP u ≠ encP (M.partner u) := by
          intro h
          exact hfix (encP_injective h).symm
        by_cases hlt : encP u < encP (M.partner u)
        · left; exact Finset.mem_filter.mpr ⟨huS, ⟨hne_partner, hlt⟩⟩
        · right
          have hgt : encP (M.partner u) < encP u := by omega
          have huS' : M.partner u ∈ M.S := M.hpartner u huS
          have hinv : M.partner (M.partner u) = u := M.hinvol u huS
          have hne' : M.partner (M.partner u) ≠ M.partner u := by rw [hinv]; exact fun h => hfix h.symm
          have hmemRep : M.partner u ∈ Rep :=
            Finset.mem_filter.mpr ⟨huS', ⟨hne', by rwa [hinv]⟩⟩
          rw [Finset.mem_image]
          exact ⟨M.partner u, hmemRep, hinv⟩
    · intro hu
      rcases hu with hfix | hrep | himg
      · exact hFix_sub hfix
      · exact hRep_sub hrep
      · exact hPair_sub himg
  have hFix_disj : Disjoint Fix (Rep ∪ PairImg) := by
    rw [Finset.disjoint_union_right]
    constructor
    · rw [Finset.disjoint_left]
      intro u huF huR
      have h1 := (Finset.mem_filter.mp huF).2
      have h2 := (Finset.mem_filter.mp huR).2.1
      exact h2 h1
    · rw [Finset.disjoint_left]
      intro u huF huI
      simp only [PairImg, Finset.mem_image] at huI
      obtain ⟨v, hvR, rfl⟩ := huI
      have hvS : v ∈ M.S := hRep_sub hvR
      have h1 := (Finset.mem_filter.mp huF).2
      have h2 := (Finset.mem_filter.mp hvR).2.1
      rw [M.hinvol v hvS] at h1
      exact h2 h1.symm
  have hRep_disj_pair : Disjoint Rep PairImg := by
    rw [Finset.disjoint_left]
    intro u huR huI
    simp only [PairImg, Finset.mem_image] at huI
    obtain ⟨v, hvR, hvu⟩ := huI
    have hvS : v ∈ M.S := hRep_sub hvR
    have huS : u ∈ M.S := hRep_sub huR
    have hu1 := (Finset.mem_filter.mp huR).2
    have hv1 := (Finset.mem_filter.mp hvR).2
    have hpu : M.partner u = v := by
      rw [← hvu]; exact M.hinvol v hvS
    have h1 : encP u < encP v := by
      have h := hu1.2
      rwa [hpu] at h
    have h2 : encP v < encP u := by
      have h := hv1.2
      rwa [hvu] at h
    omega
  have hpaircard : PairImg.card = Rep.card := by
    change (Rep.image M.partner).card = Rep.card
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have haS : a ∈ M.S := hRep_sub (Finset.mem_coe.mp ha)
    have hbS : b ∈ M.S := hRep_sub (Finset.mem_coe.mp hb)
    calc a = M.partner (M.partner a) := (M.hinvol a haS).symm
         _ = M.partner (M.partner b) := by rw [hab]
         _ = b := M.hinvol b hbS
  have hS_card : M.S.card = Fix.card + 2 * Rep.card := by
    have h1 : M.S.card = Fix.card + (Rep ∪ PairImg).card := by
      rw [hSdecomp, Finset.card_union_of_disjoint hFix_disj]
    have h2 : (Rep ∪ PairImg).card = Rep.card + PairImg.card :=
      Finset.card_union_of_disjoint hRep_disj_pair
    rw [h1, h2, hpaircard]
    omega
  -- The map sending each representative pair to an endpoint in the central box.
  let g : P3 → P3 := fun u => if u ∈ C then u else M.partner u
  have hg_mem : ∀ u ∈ Rep, g u ∈ C := by
    intro u huR
    have huS : u ∈ M.S := hRep_sub huR
    have huX : u ∈ X := M.hS u huS
    have hpuS : M.partner u ∈ M.S := M.hpartner u huS
    have hpuX : M.partner u ∈ X := M.hS (M.partner u) hpuS
    have hsum : padd u (M.partner u) ∈ X := M.hsum u huS
    by_cases huC : u ∈ C
    · simpa [g, huC] using huC
    · have hpuC : M.partner u ∈ C := by
        by_contra hnot
        exact harm u (M.partner u) huX huC hpuX hnot hsum
      simpa [g, huC] using hpuC
  have hFix_mem : ∀ u ∈ Fix, u ∈ C := by
    intro u huF
    have huS : u ∈ M.S := hFix_sub huF
    have hpu : M.partner u = u := (Finset.mem_filter.mp huF).2
    have hsum : padd u (M.partner u) ∈ X := M.hsum u huS
    rw [hpu] at hsum
    exact hdouble u hsum
  have hg_ne0 : ∀ u ∈ Rep, g u ≠ pzero := by
    intro u huR h0
    have huS : u ∈ M.S := hRep_sub huR
    by_cases huC : u ∈ C
    · have hgu : g u = u := if_pos huC
      rw [hgu] at h0
      exact M.hS0 u huS h0
    · have hgu : g u = M.partner u := if_neg huC
      rw [hgu] at h0
      exact M.hS0 (M.partner u) (M.hpartner u huS) h0
  have hFix_ne0 : ∀ u ∈ Fix, u ≠ pzero := by
    intro u huF h0
    have huS : u ∈ M.S := hFix_sub huF
    rw [h0] at huS
    exact M.hS0 pzero huS rfl
  -- injectivity of `g` on `Rep`
  have hg_inj : Set.InjOn g (Rep : Set P3) := by
    intro u hu v hv hguv
    have huR : u ∈ Rep := Finset.mem_coe.mp hu
    have hvR : v ∈ Rep := Finset.mem_coe.mp hv
    have huS : u ∈ M.S := hRep_sub huR
    have hvS : v ∈ M.S := hRep_sub hvR
    have hu_enc : encP u < encP (M.partner u) := (Finset.mem_filter.mp huR).2.2
    have hv_enc : encP v < encP (M.partner v) := (Finset.mem_filter.mp hvR).2.2
    by_cases huC : u ∈ C
    · have hgu : g u = u := if_pos huC
      by_cases hvC : v ∈ C
      · have hgv : g v = v := if_pos hvC
        rw [hgu, hgv] at hguv
        exact hguv
      · have hgv : g v = M.partner v := if_neg hvC
        rw [hgu, hgv] at hguv
        have hpu : M.partner u = v := by rw [hguv]; exact M.hinvol v hvS
        have h1 : encP u < encP v := by rwa [hpu] at hu_enc
        have h2 : encP v < encP u := by
          have h := hv_enc
          rwa [← hguv] at h
        omega
    · have hgu : g u = M.partner u := if_neg huC
      by_cases hvC : v ∈ C
      · have hgv : g v = v := if_pos hvC
        rw [hgu, hgv] at hguv
        have hpv : M.partner v = u := by rw [← hguv]; exact M.hinvol u huS
        have h1 : encP v < encP u := by rwa [hpv] at hv_enc
        have h2 : encP u < encP v := by
          have h := hu_enc
          rwa [hguv] at h
        omega
      · have hgv : g v = M.partner v := if_neg hvC
        rw [hgu, hgv] at hguv
        calc u = M.partner (M.partner u) := (M.hinvol u huS).symm
             _ = M.partner (M.partner v) := by rw [hguv]
             _ = v := M.hinvol v hvS
  have hsubset : Fix ∪ Rep.image g ⊆ C.erase pzero := by
    intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hF | hI
    · exact Finset.mem_erase.mpr ⟨hFix_ne0 u hF, hFix_mem u hF⟩
    · rw [Finset.mem_image] at hI
      obtain ⟨v, hv, rfl⟩ := hI
      exact Finset.mem_erase.mpr ⟨hg_ne0 v hv, hg_mem v hv⟩
  have hdisj_g : Disjoint Fix (Rep.image g) := by
    rw [Finset.disjoint_left]
    intro u huF huI
    rw [Finset.mem_image] at huI
    obtain ⟨v, hvR, rfl⟩ := huI
    have hvS : v ∈ M.S := hRep_sub hvR
    have hvlt := (Finset.mem_filter.mp hvR).2
    have hfix := (Finset.mem_filter.mp huF).2
    by_cases hvC : v ∈ C
    · have hgv : g v = v := if_pos hvC
      rw [hgv] at hfix
      exact hvlt.1 hfix
    · have hgv : g v = M.partner v := if_neg hvC
      rw [hgv] at hfix
      rw [M.hinvol v hvS] at hfix
      exact hvlt.1 hfix.symm
  have hFixRep_le : Fix.card + Rep.card ≤ D - 1 := by
    have hcardUnion : (Fix ∪ Rep.image g).card = Fix.card + Rep.card := by
      rw [Finset.card_union_of_disjoint hdisj_g, Finset.card_image_of_injOn]
      intro a ha b hb hab
      exact hg_inj ha hb hab
    have hle := Finset.card_le_card hsubset
    rw [hcardUnion, hCerase] at hle
    exact hle
  have hRep_le : Rep.card ≤ D - 1 := by omega
  have hbound : M.S.card ≤ 2 * D - 2 := by omega
  exact hbound


lemma vm_Pd_le (d : P3) :
    vm (Pd d) ≤ 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 2 := by
  have hcard : (box d).card = (d.x + 1) * (d.y + 1) * (d.z + 1) := box_card d
  have h := vm_le_of_double_and_arm (Pd d) d
    (fun u hu => double_mem_Pd_mem_box hu)
    (fun u v hu huC hv hvC => arm_sum_not_mem_Pd hu huC hv hvC)
  rw [hcard] at h
  exact h

/-- **Exact matching number of `P_d`**: `vm(P_d) = 2D - 2` with `D = ∏(d_i+1)`. -/
theorem vm_Pd_eq (d : P3) :
    vm (Pd d) = 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 2 := by
  apply le_antisymm (vm_Pd_le d)
  have hw : pdw1 d ∈ corners (Pd d) := by
    rw [corners_Pd_eq]; simp
  have hbox := vm_ge_box (isDivset_Pd d) hw
  have hboxcard : (box (pdw1 d)).card = 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) := by
    rw [box_card]
    simp only [pdw1]
    ring
  rw [hboxcard] at hbox
  exact hbox

lemma Dcount_Pd (d : P3) :
    Dcount (Pd d) = 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 4 := by
  have hpart := card_degree_partition (isDivset_Pd d)
  have hn := n1_Pd d
  have hc := Pd_card d
  omega

/-- **RIT margin of `P_d`**: `M(P_d) = 0`. -/
theorem margin_Pd_eq_zero (d : P3) : margin (Pd d) = 0 := by
  unfold margin
  rw [n1_Pd d, Dcount_Pd d, vm_Pd_eq d]
  set D : ℕ := (d.x + 1) * (d.y + 1) * (d.z + 1) with hDdef
  have hD : 1 ≤ D := by
    rw [hDdef]
    have h := pdD_pos d
    omega
  have hsub1 : 2 * D - 2 = 2 * (D - 1) := by omega
  have hsub2 : 4 * D - 4 = 4 * (D - 1) := by omega
  rw [hsub1, hsub2]
  push_cast
  ring


/-! ## The four-block decomposition of `P_d` and the injectivity test -/

/-- The four block shifts `0, p₁e₁, p₂e₂, p₃e₃` of `P_d`. -/
def bshift (d : P3) (k : Fin 4) : P3 :=
  if k = 0 then pzero
  else if k = 1 then ⟨d.x + 1, 0, 0⟩
  else if k = 2 then ⟨0, d.y + 1, 0⟩
  else ⟨0, 0, d.z + 1⟩

lemma bshift_zero (d : P3) : bshift d 0 = pzero := by simp [bshift]
lemma bshift_one (d : P3) : bshift d 1 = ⟨d.x + 1, 0, 0⟩ := by simp [bshift]
lemma bshift_two (d : P3) : bshift d 2 = ⟨0, d.y + 1, 0⟩ := by simp [bshift]
lemma bshift_three (d : P3) : bshift d 3 = ⟨0, 0, d.z + 1⟩ := by simp [bshift]

/-- The `k`-th block `C + shift_k` of `P_d`. -/
def Blocks (d : P3) (k : Fin 4) : Finset P3 :=
  (box d).image (fun c => padd c (bshift d k))

lemma mem_Blocks {d : P3} {k : Fin 4} {u : P3} :
    u ∈ Blocks d k ↔ ∃ c ∈ box d, padd c (bshift d k) = u := by
  simp only [Blocks, Finset.mem_image]

lemma box1_eq_blocks (d : P3) :
    box1 d (d.x + 1) = Blocks d 0 ∪ Blocks d 1 := by
  ext u
  constructor
  · intro hu
    rw [mem_box1] at hu
    rw [Finset.mem_union]
    by_cases hx : u.x ≤ d.x
    · left
      rw [mem_Blocks]
      refine ⟨u, ?_, ?_⟩
      · rw [mem_box]; exact ⟨hx, hu.2.1, hu.2.2⟩
      · apply P3.ext' <;> simp [bshift, padd, pzero]
    · right
      rw [mem_Blocks]
      let c : P3 := ⟨u.x - (d.x + 1), u.y, u.z⟩
      refine ⟨c, ?_, ?_⟩
      · rw [mem_box]
        refine ⟨?_, hu.2.1, hu.2.2⟩
        simp only [c]
        omega
      · apply P3.ext' <;> simp [c, bshift, padd]
        omega
  · intro hu
    rw [Finset.mem_union] at hu
    rcases hu with h0 | h1
    · rw [mem_Blocks] at h0
      obtain ⟨c, hc, rfl⟩ := h0
      rw [mem_box1]
      have hcb := mem_box.mp hc
      simp only [ple] at hcb
      rw [bshift_zero]
      simp only [padd, pzero]
      exact ⟨by omega, hcb.2.1, hcb.2.2⟩
    · rw [mem_Blocks] at h1
      obtain ⟨c, hc, rfl⟩ := h1
      rw [mem_box1]
      have hcb := mem_box.mp hc
      simp only [ple] at hcb
      rw [bshift_one]
      simp only [padd]
      exact ⟨by omega, hcb.2.1, hcb.2.2⟩

lemma box2_eq_blocks (d : P3) :
    box2 d (d.y + 1) = Blocks d 0 ∪ Blocks d 2 := by
  ext u
  constructor
  · intro hu
    rw [mem_box2] at hu
    rw [Finset.mem_union]
    by_cases hy : u.y ≤ d.y
    · left
      rw [mem_Blocks]
      refine ⟨u, ?_, ?_⟩
      · rw [mem_box]; exact ⟨hu.1, hy, hu.2.2⟩
      · apply P3.ext' <;> simp [bshift, padd, pzero]
    · right
      rw [mem_Blocks]
      let c : P3 := ⟨u.x, u.y - (d.y + 1), u.z⟩
      refine ⟨c, ?_, ?_⟩
      · rw [mem_box]
        refine ⟨hu.1, ?_, hu.2.2⟩
        simp only [c]
        omega
      · apply P3.ext' <;> simp [c, bshift, padd]
        omega
  · intro hu
    rw [Finset.mem_union] at hu
    rcases hu with h0 | h2
    · rw [mem_Blocks] at h0
      obtain ⟨c, hc, rfl⟩ := h0
      rw [mem_box2]
      have hcb := mem_box.mp hc
      simp only [ple] at hcb
      rw [bshift_zero]
      simp only [padd, pzero]
      exact ⟨hcb.1, by omega, hcb.2.2⟩
    · rw [mem_Blocks] at h2
      obtain ⟨c, hc, rfl⟩ := h2
      rw [mem_box2]
      have hcb := mem_box.mp hc
      simp only [ple] at hcb
      rw [bshift_two]
      simp only [padd]
      exact ⟨hcb.1, by omega, hcb.2.2⟩

lemma box3_eq_blocks (d : P3) :
    box3 d (d.z + 1) = Blocks d 0 ∪ Blocks d 3 := by
  ext u
  constructor
  · intro hu
    rw [mem_box3] at hu
    rw [Finset.mem_union]
    by_cases hz : u.z ≤ d.z
    · left
      rw [mem_Blocks]
      refine ⟨u, ?_, ?_⟩
      · rw [mem_box]; exact ⟨hu.1, hu.2.1, hz⟩
      · apply P3.ext' <;> simp [bshift, padd, pzero]
    · right
      rw [mem_Blocks]
      let c : P3 := ⟨u.x, u.y, u.z - (d.z + 1)⟩
      refine ⟨c, ?_, ?_⟩
      · rw [mem_box]
        refine ⟨hu.1, hu.2.1, ?_⟩
        simp only [c]
        omega
      · apply P3.ext' <;> simp [c, bshift, padd]
        omega
  · intro hu
    rw [Finset.mem_union] at hu
    rcases hu with h0 | h3
    · rw [mem_Blocks] at h0
      obtain ⟨c, hc, rfl⟩ := h0
      rw [mem_box3]
      have hcb := mem_box.mp hc
      simp only [ple] at hcb
      rw [bshift_zero]
      simp only [padd, pzero]
      exact ⟨hcb.1, hcb.2.1, by omega⟩
    · rw [mem_Blocks] at h3
      obtain ⟨c, hc, rfl⟩ := h3
      rw [mem_box3]
      have hcb := mem_box.mp hc
      simp only [ple] at hcb
      rw [bshift_three]
      simp only [padd]
      exact ⟨hcb.1, hcb.2.1, by omega⟩

lemma Pd_eq_blocks (d : P3) :
    Pd d = Blocks d 0 ∪ Blocks d 1 ∪ Blocks d 2 ∪ Blocks d 3 := by
  rw [Pd, tripod, box1_eq_blocks, box2_eq_blocks, box3_eq_blocks]
  ext u
  simp only [Finset.mem_union]
  tauto

lemma mem_Pd_blocks_exists {d u : P3} (hu : u ∈ Pd d) :
    ∃ (k : Fin 4) (c : P3), c ∈ box d ∧ u = padd c (bshift d k) := by
  have h4 := hu
  rw [Pd_eq_blocks] at h4
  simp only [Finset.mem_union] at h4
  rcases h4 with ((h0 | h1) | h2) | h3
  · rw [mem_Blocks] at h0; obtain ⟨c, hc, rfl⟩ := h0; exact ⟨0, c, hc, rfl⟩
  · rw [mem_Blocks] at h1; obtain ⟨c, hc, rfl⟩ := h1; exact ⟨1, c, hc, rfl⟩
  · rw [mem_Blocks] at h2; obtain ⟨c, hc, rfl⟩ := h2; exact ⟨2, c, hc, rfl⟩
  · rw [mem_Blocks] at h3; obtain ⟨c, hc, rfl⟩ := h3; exact ⟨3, c, hc, rfl⟩

/-- The value of the block shift in the quotient `ℤ/g` (multiples of `g`). -/
def blockH (R : ℕ) (k : Fin 4) : ℕ :=
  if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 * R else 2 * R + 1

lemma blockH_le (R : ℕ) (k : Fin 4) : blockH R k ≤ 2 * R + 1 := by
  fin_cases k <;> simp [blockH] <;> omega

/-- Decoding `2j + blockH(k)` modulo `4R`: the pair `(j,k)` is determined. -/
lemma block_decode (R : ℕ) (hR : 1 ≤ R) (j j' : ℕ) (hj : j < R) (hj' : j' < R)
    (k k' : Fin 4) (h : 2 * j + blockH R k = 2 * j' + blockH R k') :
    j = j' ∧ k = k' := by
  fin_cases k <;> fin_cases k' <;> simp [blockH] at h ⊢ <;> omega

/-- Existence of `t < y` such that `2R + 1 + 4Rt` is coprime to `y`. -/
lemma exists_coprime_B (R y : ℕ) (hy : 1 ≤ y) :
    ∃ t : ℕ, t < y ∧ Nat.Coprime (2 * R + 1 + 4 * R * t) y := by
  classical
  have hy0 : y ≠ 0 := by omega
  let tset : Finset ℕ := y.primeFactors
  let aval : ℕ → ℕ := fun q => if q ∣ (2 * R + 1) then 1 else 0
  have hnonzero : ∀ q ∈ tset, q ≠ 0 := by
    intro q hq
    exact (Nat.mem_primeFactors.mp hq).1.ne_zero
  have hpair : Set.Pairwise (↑tset : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    have hp' : p ∈ y.primeFactors := by simpa [tset] using hp
    have hq' : q ∈ y.primeFactors := by simpa [tset] using hq
    have hpp : p.Prime := ((Nat.mem_primeFactors (n := y)).mp hp').1
    have hqq : q.Prime := ((Nat.mem_primeFactors (n := y)).mp hq').1
    exact (Nat.coprime_primes hpp hqq).mpr hpq
  let k := Nat.chineseRemainderOfFinset aval id tset hnonzero hpair
  have htlt : k.val % y < y := Nat.mod_lt _ (by omega)
  refine ⟨k.val % y, htlt, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpB : p ∣ (2 * R + 1 + 4 * R * (k.val % y)) :=
    dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpy : p ∣ y := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hp_mem : p ∈ tset := (Nat.mem_primeFactors).mpr ⟨hp, hpy, hy0⟩
  have hkmod : k.val ≡ aval p [MOD p] := k.property p hp_mem
  have htmod : k.val % y ≡ k.val [MOD p] := by
    have h1 : k.val % y ≡ k.val [MOD y] := Nat.mod_modEq k.val y
    exact Nat.ModEq.of_dvd hpy h1
  have hval : 2 * R + 1 + 4 * R * (k.val % y) ≡
      2 * R + 1 + 4 * R * aval p [MOD p] := by
    have hm := (htmod.mul_left (4 * R)).trans (hkmod.mul_left (4 * R))
    exact hm.add_left (2 * R + 1)
  have hB0 : 2 * R + 1 + 4 * R * (k.val % y) ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr hpB
  have hBaval0 : 2 * R + 1 + 4 * R * aval p ≡ 0 [MOD p] :=
    hval.symm.trans hB0
  have hpBaval : p ∣ (2 * R + 1 + 4 * R * aval p) :=
    Nat.modEq_zero_iff_dvd.mp hBaval0
  dsimp only [aval] at hpBaval
  by_cases hdiv : p ∣ (2 * R + 1)
  · rw [if_pos hdiv] at hpBaval
    have h6 : p ∣ 6 * R + 1 := by
      have hEq : 2 * R + 1 + 4 * R * 1 = 6 * R + 1 := by ring
      rwa [hEq] at hpBaval
    have hdiv' := hdiv
    obtain ⟨a, ha⟩ := hdiv'
    have h3 : p ∣ 6 * R + 3 := by
      refine ⟨3 * a, ?_⟩
      calc 6 * R + 3 = 3 * (2 * R + 1) := by ring
        _ = 3 * (p * a) := by rw [ha]
        _ = p * (3 * a) := by ring
    have h2 : p ∣ (6 * R + 3) - (6 * R + 1) := Nat.dvd_sub h3 h6
    have hp2 : p ∣ 2 := by simpa using h2
    obtain ⟨b, hb⟩ := hp2
    have h2R : p ∣ 2 * R := ⟨b * R, by rw [hb]; ring⟩
    have h1 : p ∣ (2 * R + 1) - 2 * R := Nat.dvd_sub hdiv h2R
    have hp1 : p ∣ 1 := by simpa using h1
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  · rw [if_neg hdiv] at hpBaval
    exact hdiv hpBaval


/-- The linear form `a · u` as a natural number. -/
def pdot (a u : P3) : ℕ := a.x * u.x + a.y * u.y + a.z * u.z

lemma linModP_eq_pdot (m : ℕ) (a u : P3) : linModP m a u = (pdot a u : ZMod m) := rfl

/-- The ordered parameters `(x,R,y) = (d₁+1, d₂+1, d₃+1)` and the coefficient
triple `a = (y, 2xy, xB)` with `B = 2R+1+4Rt`. -/
def ordX (d : P3) : ℕ := d.x + 1
def ordR (d : P3) : ℕ := d.y + 1
def ordY (d : P3) : ℕ := d.z + 1
def ordG (d : P3) : ℕ := ordX d * ordY d
def ordM (d : P3) : ℕ := 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1))
def ordB (d : P3) (t : ℕ) : ℕ := 2 * ordR d + 1 + 4 * ordR d * t
def ordA (d : P3) (t : ℕ) : P3 :=
  ⟨ordY d, 2 * ordX d * ordY d, ordX d * ordB d t⟩

/-- The linear form of a point in the `k`-th block of `P_d`, modulo `4D`. -/
lemma pdot_block_mod (d : P3) (t : ℕ) (k : Fin 4) (c : P3) :
    pdot (ordA d t) (padd c (bshift d k)) ≡
      pdot (ordA d t) c + ordG d * blockH (ordR d) k [MOD ordM d] := by
  have hbase : ∀ u : P3,
      pdot (ordA d t) u =
        ordY d * u.x + (2 * ordX d * ordY d) * u.y + (ordX d * ordB d t) * u.z := by
    intro u; rfl
  fin_cases k
  · simp [bshift, blockH]
    have h1 : pdot (ordA d t) (padd c pzero) = pdot (ordA d t) c := by
      rw [hbase, hbase]; simp [padd, pzero]
    rw [h1]
  · simp [bshift, blockH]
    have h1 : pdot (ordA d t) (padd c ⟨d.x + 1, 0, 0⟩) =
        pdot (ordA d t) c + ordG d * 1 := by
      rw [hbase, hbase]; simp [padd, ordG, ordX, ordY]; ring
    rw [h1, mul_one]
  · simp [bshift, blockH]
    have h1 : pdot (ordA d t) (padd c ⟨0, d.y + 1, 0⟩) =
        pdot (ordA d t) c + ordG d * (2 * ordR d) := by
      rw [hbase, hbase]; simp [padd, ordG, ordR, ordX, ordY]; ring
    rw [h1]
  · simp [bshift, blockH]
    have h1 : pdot (ordA d t) (padd c ⟨0, 0, d.z + 1⟩) =
        pdot (ordA d t) c + ordG d * (2 * ordR d + 1) + ordM d * t := by
      rw [hbase, hbase]
      simp [padd, ordG, ordR, ordX, ordY, ordB, ordM]
      ring
    rw [h1]
    have hzero : ordM d * t ≡ 0 [MOD ordM d] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨t, by ring⟩
    have h2 : pdot (ordA d t) c + ordG d * (2 * ordR d + 1) + ordM d * t ≡
        pdot (ordA d t) c + ordG d * (2 * ordR d + 1) [MOD ordM d] := by
      have h := (Nat.ModEq.refl (pdot (ordA d t) c + ordG d * (2 * ordR d + 1))).add hzero
      simpa using h
    exact h2


/-- **Coprime-pair injection (ordered form)**: if the first and third parameters
`p₁ = d₁+1` and `p₃ = d₃+1` are coprime, then the explicit map
`φ(i,j,k) = p₃ i + 2p₁p₃ j + p₁ B k (mod 4p₁p₂p₃)`, with
`B = 2p₂+1+4p₂t`, is injective on `P_d`. -/
theorem coprimepair_ordered (d : P3) (hcop : Nat.Coprime (d.x + 1) (d.z + 1)) :
    ∃ a : P3, Set.InjOn (fun u => linModP (ordM d) a u) (Pd d : Set P3) := by
  classical
  obtain ⟨t, ht, hcopB⟩ := exists_coprime_B (d.y + 1) (d.z + 1) (by omega)
  refine ⟨ordA d t, ?_⟩
  intro u hu v hv heq
  -- Convert the `ZMod` equality to a congruence modulo `ordM d`.
  have hmod : pdot (ordA d t) u ≡ pdot (ordA d t) v [MOD ordM d] := by
    change (pdot (ordA d t) u : ZMod (ordM d)) = (pdot (ordA d t) v : ZMod (ordM d)) at heq
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
  -- Decompose both points into one of the four blocks of `P_d`.
  have huPd : u ∈ Pd d := Finset.mem_coe.mp hu
  have hvPd : v ∈ Pd d := Finset.mem_coe.mp hv
  obtain ⟨k, c, hc, hu_eq⟩ := mem_Pd_blocks_exists huPd
  obtain ⟨k', c', hc', hv_eq⟩ := mem_Pd_blocks_exists hvPd
  rw [hu_eq] at hmod ⊢
  rw [hv_eq] at hmod ⊢
  -- Replace each side by `pdot(c) + g * blockH`.
  have hbu := pdot_block_mod d t k c
  have hbv := pdot_block_mod d t k' c'
  have hstep : pdot (ordA d t) c + ordG d * blockH (ordR d) k ≡
      pdot (ordA d t) c' + ordG d * blockH (ordR d) k' [MOD ordM d] :=
    hbu.symm.trans (hmod.trans hbv)
  -- Cancel the multiples of `g = p₁ p₃`.
  have hgdvd : ordG d ∣ ordM d := by
    refine ⟨4 * (d.y + 1), ?_⟩
    simp only [ordG, ordM, ordX, ordY]
    ring
  have hmodg : pdot (ordA d t) c + ordG d * blockH (ordR d) k ≡
      pdot (ordA d t) c' + ordG d * blockH (ordR d) k' [MOD ordG d] :=
    Nat.ModEq.of_dvd hgdvd hstep
  have hzero_k : ordG d * blockH (ordR d) k ≡ 0 [MOD ordG d] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨blockH (ordR d) k, by ring⟩
  have hzero_k' : ordG d * blockH (ordR d) k' ≡ 0 [MOD ordG d] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨blockH (ordR d) k', by ring⟩
  have hA : pdot (ordA d t) c + ordG d * blockH (ordR d) k ≡
      pdot (ordA d t) c [MOD ordG d] :=
    (Nat.ModEq.refl (pdot (ordA d t) c)).add hzero_k
  have hB : pdot (ordA d t) c' + ordG d * blockH (ordR d) k' ≡
      pdot (ordA d t) c' [MOD ordG d] :=
    (Nat.ModEq.refl (pdot (ordA d t) c')).add hzero_k'
  have hpdot_modg : pdot (ordA d t) c ≡ pdot (ordA d t) c' [MOD ordG d] :=
    hA.symm.trans (hmodg.trans hB)
  -- Discard the middle term `2xy * c.y`, which is a multiple of `g`.
  have hpdot_c : pdot (ordA d t) c ≡
      (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z [MOD ordG d] := by
    have hEq : pdot (ordA d t) c =
        ((d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z) +
          (2 * (d.x + 1) * (d.z + 1)) * c.y := by
      simp only [pdot, ordA, ordX, ordY, ordB]
      ring
    rw [hEq]
    have hmid : (2 * (d.x + 1) * (d.z + 1)) * c.y ≡ 0 [MOD ordG d] := by
      refine Nat.modEq_zero_iff_dvd.mpr ⟨2 * c.y, ?_⟩
      simp only [ordG, ordX, ordY]
      ring
    have h := (Nat.ModEq.refl ((d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z)).add hmid
    simpa using h
  have hpdot_c' : pdot (ordA d t) c' ≡
      (d.z + 1) * c'.x + (d.x + 1) * ordB d t * c'.z [MOD ordG d] := by
    have hEq : pdot (ordA d t) c' =
        ((d.z + 1) * c'.x + (d.x + 1) * ordB d t * c'.z) +
          (2 * (d.x + 1) * (d.z + 1)) * c'.y := by
      simp only [pdot, ordA, ordX, ordY, ordB]
      ring
    rw [hEq]
    have hmid : (2 * (d.x + 1) * (d.z + 1)) * c'.y ≡ 0 [MOD ordG d] := by
      refine Nat.modEq_zero_iff_dvd.mpr ⟨2 * c'.y, ?_⟩
      simp only [ordG, ordX, ordY]
      ring
    have h := (Nat.ModEq.refl ((d.z + 1) * c'.x + (d.x + 1) * ordB d t * c'.z)).add hmid
    simpa using h
  have hcore : (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z ≡
      (d.z + 1) * c'.x + (d.x + 1) * ordB d t * c'.z [MOD ordG d] :=
    hpdot_c.symm.trans (hpdot_modg.trans hpdot_c')
  -- First coordinate: reduce modulo `x = d.x + 1` and cancel `y = d.z + 1`.
  have hxdvd : (d.x + 1) ∣ ordG d := by
    refine ⟨d.z + 1, ?_⟩
    simp only [ordG, ordX, ordY]
  have hmodx := Nat.ModEq.of_dvd hxdvd hcore
  have hxz : (d.x + 1) * ordB d t * c.z ≡ 0 [MOD (d.x + 1)] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨ordB d t * c.z, by ring⟩
  have hxz' : (d.x + 1) * ordB d t * c'.z ≡ 0 [MOD (d.x + 1)] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨ordB d t * c'.z, by ring⟩
  have hLx : (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z ≡
      (d.z + 1) * c.x [MOD (d.x + 1)] :=
    (Nat.ModEq.refl ((d.z + 1) * c.x)).add hxz
  have hRx : (d.z + 1) * c'.x + (d.x + 1) * ordB d t * c'.z ≡
      (d.z + 1) * c'.x [MOD (d.x + 1)] :=
    (Nat.ModEq.refl ((d.z + 1) * c'.x)).add hxz'
  have h1 : (d.z + 1) * c.x ≡ (d.z + 1) * c'.x [MOD (d.x + 1)] :=
    hLx.symm.trans (hmodx.trans hRx)
  have hcop_x : Nat.gcd (d.x + 1) (d.z + 1) = 1 := hcop
  have hxmod : c.x ≡ c'.x [MOD (d.x + 1)] :=
    Nat.ModEq.cancel_left_of_coprime hcop_x h1
  have hcxlt : c.x < d.x + 1 := by
    have hb := mem_box.mp hc; simp only [ple] at hb; omega
  have hcx'lt : c'.x < d.x + 1 := by
    have hb := mem_box.mp hc'; simp only [ple] at hb; omega
  have hcx_eq : c.x = c'.x := Nat.ModEq.eq_of_lt_of_lt hxmod hcxlt hcx'lt
  -- Third coordinate: cancel `x` from modulus, then cancel `B` modulo `y`.
  have hcore2 := hcore
  rw [← hcx_eq] at hcore2
  have hcancel : (d.x + 1) * ordB d t * c.z ≡
      (d.x + 1) * ordB d t * c'.z [MOD ordG d] := by
    have hzeroL : (d.z + 1) * c.x ≡ (d.z + 1) * c.x [MOD ordG d] := Nat.ModEq.refl _
    exact hzeroL.add_left_cancel hcore2
  have hcancel' : (d.x + 1) * (ordB d t * c.z) ≡
      (d.x + 1) * (ordB d t * c'.z) [MOD (d.x + 1) * (d.z + 1)] := by
    have hG : ordG d = (d.x + 1) * (d.z + 1) := by simp [ordG, ordX, ordY]
    have hcancelG := hcancel
    rw [hG] at hcancelG
    simpa only [mul_assoc] using hcancelG
  have hBz : ordB d t * c.z ≡ ordB d t * c'.z [MOD (d.z + 1)] :=
    Nat.ModEq.mul_left_cancel' (by omega : d.x + 1 ≠ 0) hcancel'
  have hcopBy : Nat.gcd (d.z + 1) (ordB d t) = 1 := by
    have h : Nat.Coprime (ordB d t) (d.z + 1) := by
      simpa only [ordB, ordR] using hcopB
    rwa [Nat.gcd_comm]
  have hzmod : c.z ≡ c'.z [MOD (d.z + 1)] :=
    Nat.ModEq.cancel_left_of_coprime hcopBy hBz
  have hczlt : c.z < d.z + 1 := by
    have hb := mem_box.mp hc; simp only [ple] at hb; omega
  have hcz'lt : c'.z < d.z + 1 := by
    have hb := mem_box.mp hc'; simp only [ple] at hb; omega
  have hcz_eq : c.z = c'.z := Nat.ModEq.eq_of_lt_of_lt hzmod hczlt hcz'lt
  -- Reduce the remaining congruence to `2 c.y + blockH(k)` modulo `4R`.
  have hm2 : ordM d = ordG d * (4 * (d.y + 1)) := by
    simp only [ordM, ordG, ordX, ordY]
    ring
  have hstepL : (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z +
        ordG d * (2 * c.y + blockH (ordR d) k) ≡
      (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z +
        ordG d * (2 * c'.y + blockH (ordR d) k') [MOD ordM d] := by
    have h1 : pdot (ordA d t) c + ordG d * blockH (ordR d) k =
        ((d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z) +
          ordG d * (2 * c.y + blockH (ordR d) k) := by
      simp only [pdot, ordA, ordX, ordY, ordB, ordG]
      ring
    have h2 : pdot (ordA d t) c' + ordG d * blockH (ordR d) k' =
        ((d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z) +
          ordG d * (2 * c'.y + blockH (ordR d) k') := by
      simp only [pdot, ordA, ordX, ordY, ordB, ordG]
      rw [← hcx_eq, ← hcz_eq]
      ring
    rw [h1, h2] at hstep
    exact hstep
  have hgstep : ordG d * (2 * c.y + blockH (ordR d) k) ≡
      ordG d * (2 * c'.y + blockH (ordR d) k') [MOD ordM d] := by
    have hL : (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z ≡
        (d.z + 1) * c.x + (d.x + 1) * ordB d t * c.z [MOD ordM d] := Nat.ModEq.refl _
    exact hL.add_left_cancel hstepL
  have hgstep2 : ordG d * (2 * c.y + blockH (ordR d) k) ≡
      ordG d * (2 * c'.y + blockH (ordR d) k') [MOD ordG d * (4 * (d.y + 1))] := by
    rwa [hm2] at hgstep
  have hGne : ordG d ≠ 0 := by
    simp only [ordG, ordX, ordY]
    positivity
  have hdecode_mod : 2 * c.y + blockH (ordR d) k ≡
      2 * c'.y + blockH (ordR d) k' [MOD 4 * (d.y + 1)] :=
    Nat.ModEq.mul_left_cancel' hGne hgstep2
  have hcylt : c.y < d.y + 1 := by
    have hb := mem_box.mp hc; simp only [ple] at hb; omega
  have hcy'lt : c'.y < d.y + 1 := by
    have hb := mem_box.mp hc'; simp only [ple] at hb; omega
  have hv1 : 2 * c.y + blockH (ordR d) k < 4 * (d.y + 1) := by
    have hle := blockH_le (ordR d) k
    simp only [ordR] at hle ⊢
    omega
  have hv2 : 2 * c'.y + blockH (ordR d) k' < 4 * (d.y + 1) := by
    have hle := blockH_le (ordR d) k'
    simp only [ordR] at hle ⊢
    omega
  have hval_eq : 2 * c.y + blockH (ordR d) k =
      2 * c'.y + blockH (ordR d) k' :=
    Nat.ModEq.eq_of_lt_of_lt hdecode_mod hv1 hv2
  have hR : 1 ≤ ordR d := by simp [ordR]
  obtain ⟨hcy_eq, hk_eq⟩ := block_decode (ordR d) hR c.y c'.y hcylt hcy'lt k k' hval_eq
  -- Assemble `c = c'` and `k = k'`.
  have hc_eq : c = c' := by
    apply P3.ext'
    · exact hcx_eq
    · exact hcy_eq
    · exact hcz_eq
  rw [hc_eq, hk_eq]


/-! ## General coprime-pair theorem (all three choices of pair) -/

/-- Swap the second and third coordinates of `ℕ³`. -/
def swap23 (u : P3) : P3 := ⟨u.x, u.z, u.y⟩
/-- Swap the first and second coordinates of `ℕ³`. -/
def swap12 (u : P3) : P3 := ⟨u.y, u.x, u.z⟩

@[simp] lemma swap23_swap23 (u : P3) : swap23 (swap23 u) = u := by
  apply P3.ext' <;> simp [swap23]
@[simp] lemma swap12_swap12 (u : P3) : swap12 (swap12 u) = u := by
  apply P3.ext' <;> simp [swap12]

lemma pdot_swap23 (A u : P3) : pdot (swap23 A) u = pdot A (swap23 u) := by
  simp only [pdot, swap23]; ring
lemma pdot_swap12 (A u : P3) : pdot (swap12 A) u = pdot A (swap12 u) := by
  simp only [pdot, swap12]; ring

lemma ordM_swap23 (d : P3) : ordM (swap23 d) = ordM d := by
  simp only [ordM, swap23]; ring
lemma ordM_swap12 (d : P3) : ordM (swap12 d) = ordM d := by
  simp only [ordM, swap12]; ring

lemma mem_Pd_swap23_forward {d u : P3} (hu : u ∈ Pd d) :
    swap23 u ∈ Pd (swap23 d) := by
  rw [mem_Pd] at hu ⊢
  rcases hu with h1 | h2 | h3
  · left
    rw [mem_box1] at h1 ⊢
    simp only [swap23] at h1 ⊢
    exact ⟨h1.1, h1.2.2, h1.2.1⟩
  · right; right
    rw [mem_box2] at h2
    rw [mem_box3]
    simp only [swap23] at h2 ⊢
    exact ⟨h2.1, h2.2.2, h2.2.1⟩
  · right; left
    rw [mem_box3] at h3
    rw [mem_box2]
    simp only [swap23] at h3 ⊢
    exact ⟨h3.1, h3.2.2, h3.2.1⟩

lemma mem_Pd_swap23 {d u : P3} : u ∈ Pd d ↔ swap23 u ∈ Pd (swap23 d) := by
  constructor
  · exact mem_Pd_swap23_forward
  · intro hu
    have h := mem_Pd_swap23_forward (d := swap23 d) (u := swap23 u) hu
    simpa using h

lemma mem_Pd_swap12_forward {d u : P3} (hu : u ∈ Pd d) :
    swap12 u ∈ Pd (swap12 d) := by
  rw [mem_Pd] at hu ⊢
  rcases hu with h1 | h2 | h3
  · right; left
    rw [mem_box1] at h1
    rw [mem_box2]
    simp only [swap12] at h1 ⊢
    exact ⟨h1.2.1, h1.1, h1.2.2⟩
  · left
    rw [mem_box2] at h2
    rw [mem_box1]
    simp only [swap12] at h2 ⊢
    exact ⟨h2.2.1, h2.1, h2.2.2⟩
  · right; right
    rw [mem_box3] at h3
    rw [mem_box3]
    simp only [swap12] at h3 ⊢
    exact ⟨h3.2.1, h3.1, h3.2.2⟩

lemma mem_Pd_swap12 {d u : P3} : u ∈ Pd d ↔ swap12 u ∈ Pd (swap12 d) := by
  constructor
  · exact mem_Pd_swap12_forward
  · intro hu
    have h := mem_Pd_swap12_forward (d := swap12 d) (u := swap12 u) hu
    simpa using h

/-- **Theorem `thm:coprimepair`**: if two of the parameters `p₁,p₂,p₃` are
coprime, then `P_d` admits an injective linear residue map modulo `4D`. -/
theorem coprimepair (d : P3)
    (h : Nat.Coprime (d.x + 1) (d.y + 1) ∨
         Nat.Coprime (d.x + 1) (d.z + 1) ∨
         Nat.Coprime (d.y + 1) (d.z + 1)) :
    ∃ a : P3, Set.InjOn (fun u => linModP (ordM d) a u) (Pd d : Set P3) := by
  rcases h with h12 | h13 | h23
  · -- coprime pair `(p₁,p₂)`: swap coordinates 2 and 3 and use the ordered form.
    have hcond : Nat.Coprime ((swap23 d).x + 1) ((swap23 d).z + 1) := by
      simpa [swap23] using h12
    obtain ⟨A, hA⟩ := coprimepair_ordered (swap23 d) hcond
    have hA' : Set.InjOn (fun u => linModP (ordM d) A u) (Pd (swap23 d) : Set P3) := by
      rw [← ordM_swap23 d]
      exact hA
    refine ⟨swap23 A, ?_⟩
    intro u hu v hv heq
    have hu' : swap23 u ∈ (Pd (swap23 d) : Set P3) :=
      Finset.mem_coe.mpr (mem_Pd_swap23.mp (Finset.mem_coe.mp hu))
    have hv' : swap23 v ∈ (Pd (swap23 d) : Set P3) :=
      Finset.mem_coe.mpr (mem_Pd_swap23.mp (Finset.mem_coe.mp hv))
    have hlink : ∀ w : P3,
        linModP (ordM d) (swap23 A) w = linModP (ordM d) A (swap23 w) := by
      intro w
      rw [linModP_eq_pdot, linModP_eq_pdot, pdot_swap23]
    have hAeq : linModP (ordM d) A (swap23 u) =
        linModP (ordM d) A (swap23 v) := by
      rw [← hlink u, ← hlink v]
      exact heq
    have hswap := hA' hu' hv' hAeq
    have := congrArg swap23 hswap
    simpa using this
  · exact coprimepair_ordered d h13
  · -- coprime pair `(p₂,p₃)`: swap coordinates 1 and 2 and use the ordered form.
    have hcond : Nat.Coprime ((swap12 d).x + 1) ((swap12 d).z + 1) := by
      simpa [swap12] using h23
    obtain ⟨A, hA⟩ := coprimepair_ordered (swap12 d) hcond
    have hA' : Set.InjOn (fun u => linModP (ordM d) A u) (Pd (swap12 d) : Set P3) := by
      rw [← ordM_swap12 d]
      exact hA
    refine ⟨swap12 A, ?_⟩
    intro u hu v hv heq
    have hu' : swap12 u ∈ (Pd (swap12 d) : Set P3) :=
      Finset.mem_coe.mpr (mem_Pd_swap12.mp (Finset.mem_coe.mp hu))
    have hv' : swap12 v ∈ (Pd (swap12 d) : Set P3) :=
      Finset.mem_coe.mpr (mem_Pd_swap12.mp (Finset.mem_coe.mp hv))
    have hlink : ∀ w : P3,
        linModP (ordM d) (swap12 A) w = linModP (ordM d) A (swap12 w) := by
      intro w
      rw [linModP_eq_pdot, linModP_eq_pdot, pdot_swap12]
    have hAeq : linModP (ordM d) A (swap12 u) =
        linModP (ordM d) A (swap12 v) := by
      rw [← hlink u, ← hlink v]
      exact heq
    have hswap := hA' hu' hv' hAeq
    have := congrArg swap12 hswap
    simpa using this


/-! ## The injection clause of `thm:pdfamily` and the `P_(2,2,2)` obstruction -/

/-- If `min_i p_i = 1`, then `P_d` admits a linear residue injection modulo `4D`.
This is the injection clause of `thm:pdfamily`; it is a direct consequence of
`thm:coprimepair` (a `1` is coprime to everything). -/
theorem Pd_injection_min_p_one (d : P3)
    (hmin : d.x + 1 = 1 ∨ d.y + 1 = 1 ∨ d.z + 1 = 1) :
    ∃ a : P3, Set.InjOn (fun u => linModP (ordM d) a u) (Pd d : Set P3) := by
  apply coprimepair d
  rcases hmin with h1 | h2 | h3
  · left
    rw [h1]
    exact Nat.coprime_one_left _
  · right; right
    rw [h2]
    exact Nat.coprime_one_left _
  · right; left
    rw [h3]
    exact Nat.coprime_one_right _

/-- The parameter `d = (1,1,1)` of `P_(2,2,2)`. -/
def d222 : P3 := ⟨1, 1, 1⟩

lemma ordM_d222 : ordM d222 = 32 := by
  simp only [ordM, d222]

lemma P222_sum_x : (∑ u ∈ Pd d222, u.x) = 32 := by decide
lemma P222_sum_y : (∑ u ∈ Pd d222, u.y) = 32 := by decide
lemma P222_sum_z : (∑ u ∈ Pd d222, u.z) = 32 := by decide

/-- **`P_(2,2,2)` has no linear residue injection** (first clause of
`prop:pclassification`): its coordinate sum vector is `(32,32,32) ≡ (0,0,0)`
modulo `32`, whereas a bijection would force the sum of residues to be
`0+1+⋯+31 ≡ 16 (mod 32)`. -/
theorem P222_not_injective :
    ¬ ∃ a : P3, Set.InjOn (fun u => linModP 32 a u) (Pd d222 : Set P3) := by
  rintro ⟨a, hinj⟩
  let X : Finset P3 := Pd d222
  have hcardX : X.card = 32 := by
    change (Pd d222).card = 32
    rw [Pd_card]
    simp only [d222]
  let g : P3 → ZMod 32 := fun u => linModP 32 a u
  have hinjX : Set.InjOn g (X : Set P3) := by
    intro x hx y hy hxy
    exact hinj (by simpa [X] using hx) (by simpa [X] using hy) hxy
  have himgcard : (X.image g).card = X.card := Finset.card_image_of_injOn hinjX
  have himguniv : X.image g = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himgcard, hcardX, ZMod.card]
  have hsum_img : (∑ z ∈ X.image g, z) = ∑ u ∈ X, g u :=
    Finset.sum_image (s := X) (g := g) (f := fun z : ZMod 32 => z) hinjX
  have hxsum : (∑ u ∈ X, u.x) = 32 := by
    change (∑ u ∈ Pd d222, u.x) = 32
    exact P222_sum_x
  have hysum : (∑ u ∈ X, u.y) = 32 := by
    change (∑ u ∈ Pd d222, u.y) = 32
    exact P222_sum_y
  have hzsum : (∑ u ∈ X, u.z) = 32 := by
    change (∑ u ∈ Pd d222, u.z) = 32
    exact P222_sum_z
  have hnat : (∑ u ∈ X, (a.x * u.x + a.y * u.y + a.z * u.z)) =
      a.x * 32 + a.y * 32 + a.z * 32 := by
    have h1 : (∑ u ∈ X, (a.x * u.x + a.y * u.y + a.z * u.z)) =
        (∑ u ∈ X, a.x * u.x) + (∑ u ∈ X, a.y * u.y) + (∑ u ∈ X, a.z * u.z) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [h1, ← Finset.mul_sum X (fun u => u.x) a.x,
      ← Finset.mul_sum X (fun u => u.y) a.y,
      ← Finset.mul_sum X (fun u => u.z) a.z, hxsum, hysum, hzsum]
  have hsumL : (∑ u ∈ X, g u) = 0 := by
    have hcast : (∑ u ∈ X, g u) =
        ((∑ u ∈ X, (a.x * u.x + a.y * u.y + a.z * u.z)) : ℕ) := by
      simp only [g, linModP]
      push_cast
      rfl
    rw [hcast, hnat, ZMod.natCast_eq_zero_iff]
    refine ⟨a.x + a.y + a.z, ?_⟩
    ring
  have hsumR : (∑ z : ZMod 32, z) = 16 := by decide
  have hEq : (∑ z : ZMod 32, z) = 0 := by
    calc (∑ z : ZMod 32, z) = ∑ z ∈ X.image g, z := by rw [himguniv]
      _ = ∑ u ∈ X, g u := hsum_img
      _ = 0 := hsumL
  rw [hsumR] at hEq
  exact (by decide : (16 : ZMod 32) ≠ 0) hEq


/-! ## Partial-tripod classification (`prop:pclassification`, second clause) -/

/-- The maximal point of the first arm box `[0, d + a e₁]`. -/
def ttop1 (d : P3) (a : ℕ) : P3 := ⟨d.x + a, d.y, d.z⟩
def ttop2 (d : P3) (a : ℕ) : P3 := ⟨d.x, d.y + a, d.z⟩
def ttop3 (d : P3) (a : ℕ) : P3 := ⟨d.x, d.y, d.z + a⟩

lemma double_mem_tripod_mem_box {d a u : P3}
    (hb1 : a.x ≤ d.x + 1) (hb2 : a.y ≤ d.y + 1) (hb3 : a.z ≤ d.z + 1)
    (hu2 : padd u u ∈ tripod d a) : u ∈ box d := by
  rw [mem_tripod] at hu2
  rw [mem_box, ple]
  rcases hu2 with h1 | h2 | h3
  · rw [mem_box1] at h1
    simp only [padd_x, padd_y, padd_z] at h1
    exact ⟨by omega, by omega, by omega⟩
  · rw [mem_box2] at h2
    simp only [padd_x, padd_y, padd_z] at h2
    exact ⟨by omega, by omega, by omega⟩
  · rw [mem_box3] at h3
    simp only [padd_x, padd_y, padd_z] at h3
    exact ⟨by omega, by omega, by omega⟩

lemma mem_tripod_arm_cases {d a u : P3} (hu : u ∈ tripod d a) (hnot : u ∉ box d) :
    (u ∈ box1 d a.x ∧ d.x < u.x) ∨
    (u ∈ box2 d a.y ∧ d.y < u.y) ∨
    (u ∈ box3 d a.z ∧ d.z < u.z) := by
  rw [mem_tripod] at hu
  rcases hu with h1 | h2 | h3
  · left
    refine ⟨h1, ?_⟩
    rw [mem_box1] at h1
    by_contra hle
    exact hnot (by rw [mem_box]; exact ⟨by omega, h1.2.1, h1.2.2⟩)
  · right; left
    refine ⟨h2, ?_⟩
    rw [mem_box2] at h2
    by_contra hle
    exact hnot (by rw [mem_box]; exact ⟨h2.1, by omega, h2.2.2⟩)
  · right; right
    refine ⟨h3, ?_⟩
    rw [mem_box3] at h3
    by_contra hle
    exact hnot (by rw [mem_box]; exact ⟨h3.1, h3.2.1, by omega⟩)

lemma arm_sum_not_mem_tripod {d a u v : P3}
    (hb1 : a.x ≤ d.x + 1) (hb2 : a.y ≤ d.y + 1) (hb3 : a.z ≤ d.z + 1)
    (hu : u ∈ tripod d a) (huC : u ∉ box d)
    (hv : v ∈ tripod d a) (hvC : v ∉ box d) : padd u v ∉ tripod d a := by
  intro hs0
  rcases mem_tripod_arm_cases hu huC with ⟨huA, hux⟩ | ⟨huA, huy⟩ | ⟨huA, huz⟩ <;>
  rcases mem_tripod_arm_cases hv hvC with ⟨hvA, hvx⟩ | ⟨hvA, hvy⟩ | ⟨hvA, hvz⟩ <;>
  rw [mem_tripod] at hs0 <;>
  rcases hs0 with hsA | hsA | hsA <;>
  simp only [mem_box1, mem_box2, mem_box3, padd_x, padd_y, padd_z] at huA hvA hsA <;>
  omega

lemma ttop1_mem_corners (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    ttop1 d a.x ∈ corners (tripod d a) := by
  rw [mem_corners]
  refine ⟨box1_subset_tripod d a (self_mem_box _), ?_, ?_⟩
  · intro h; have := congrArg P3.x h; simp only [ttop1, pzero] at this; omega
  · intro v hv hle
    rw [mem_tripod] at hv
    rcases hv with hv1 | hv2 | hv3
    · rw [mem_box1] at hv1
      simp only [ple, ttop1] at hle hv1
      apply P3.ext' <;> simp [ttop1] <;> omega
    · rw [mem_box2] at hv2
      simp only [ple, ttop1] at hle hv2
      omega
    · rw [mem_box3] at hv3
      simp only [ple, ttop1] at hle hv3
      omega

lemma ttop2_mem_corners (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    ttop2 d a.y ∈ corners (tripod d a) := by
  rw [mem_corners]
  refine ⟨box2_subset_tripod d a (self_mem_box _), ?_, ?_⟩
  · intro h; have := congrArg P3.y h; simp only [ttop2, pzero] at this; omega
  · intro v hv hle
    rw [mem_tripod] at hv
    rcases hv with hv1 | hv2 | hv3
    · rw [mem_box1] at hv1
      simp only [ple, ttop2] at hle hv1
      omega
    · rw [mem_box2] at hv2
      simp only [ple, ttop2] at hle hv2
      apply P3.ext' <;> simp [ttop2] <;> omega
    · rw [mem_box3] at hv3
      simp only [ple, ttop2] at hle hv3
      omega

lemma ttop3_mem_corners (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    ttop3 d a.z ∈ corners (tripod d a) := by
  rw [mem_corners]
  refine ⟨box3_subset_tripod d a (self_mem_box _), ?_, ?_⟩
  · intro h; have := congrArg P3.z h; simp only [ttop3, pzero] at this; omega
  · intro v hv hle
    rw [mem_tripod] at hv
    rcases hv with hv1 | hv2 | hv3
    · rw [mem_box1] at hv1
      simp only [ple, ttop3] at hle hv1
      omega
    · rw [mem_box2] at hv2
      simp only [ple, ttop3] at hle hv2
      omega
    · rw [mem_box3] at hv3
      simp only [ple, ttop3] at hle hv3
      apply P3.ext' <;> simp [ttop3] <;> omega

lemma n1_tripod (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    n1 (tripod d a) = 3 := by
  classical
  have he1 : e1 ∈ tripod d a := by
    apply box1_subset_tripod
    rw [mem_box1]
    simp only [e1]
    exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩
  have he2 : e2 ∈ tripod d a := by
    apply box2_subset_tripod
    rw [mem_box2]
    simp only [e2]
    exact ⟨Nat.zero_le _, by omega, Nat.zero_le _⟩
  have he3 : e3 ∈ tripod d a := by
    apply box3_subset_tripod
    rw [mem_box3]
    simp only [e3]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by omega⟩
  have hfilt : (tripod d a).filter (fun u => u.x + u.y + u.z = 1) = {e1, e2, e3} := by
    ext u
    constructor
    · intro hu
      obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp hu
      rcases deg_one_eq_e u hdeg with rfl | rfl | rfl <;> simp
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he1, by simp [e1]⟩
      · exact Finset.mem_filter.mpr ⟨he2, by simp [e2]⟩
      · exact Finset.mem_filter.mpr ⟨he3, by simp [e3]⟩
  have hcard : ({e1, e2, e3} : Finset P3).card = 3 := by decide
  rw [show n1 (tripod d a) = ((tripod d a).filter (fun u => u.x + u.y + u.z = 1)).card from rfl,
    hfilt, hcard]

lemma vm_tripod_ge1 (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    (d.x + 1) * (d.y + 1) * (d.z + 1) + a.x * (d.y + 1) * (d.z + 1) - 2 ≤
      vm (tripod d a) := by
  have hw := ttop1_mem_corners d a ha1 ha2 ha3
  have hvm := vm_ge_box (isDivset_tripod d a) hw
  have hcard : (box (ttop1 d a.x)).card =
      (d.x + 1) * (d.y + 1) * (d.z + 1) + a.x * (d.y + 1) * (d.z + 1) := by
    rw [show box (ttop1 d a.x) = box1 d a.x from rfl, box1_card]
    ring
  rw [hcard] at hvm
  exact hvm

lemma vm_tripod_ge2 (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    (d.x + 1) * (d.y + 1) * (d.z + 1) + a.y * (d.x + 1) * (d.z + 1) - 2 ≤
      vm (tripod d a) := by
  have hw := ttop2_mem_corners d a ha1 ha2 ha3
  have hvm := vm_ge_box (isDivset_tripod d a) hw
  have hcard : (box (ttop2 d a.y)).card =
      (d.x + 1) * (d.y + 1) * (d.z + 1) + a.y * (d.x + 1) * (d.z + 1) := by
    rw [show box (ttop2 d a.y) = box2 d a.y from rfl, box2_card]
    ring
  rw [hcard] at hvm
  exact hvm

lemma vm_tripod_ge3 (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z) :
    (d.x + 1) * (d.y + 1) * (d.z + 1) + a.z * (d.x + 1) * (d.y + 1) - 2 ≤
      vm (tripod d a) := by
  have hw := ttop3_mem_corners d a ha1 ha2 ha3
  have hvm := vm_ge_box (isDivset_tripod d a) hw
  have hcard : (box (ttop3 d a.z)).card =
      (d.x + 1) * (d.y + 1) * (d.z + 1) + a.z * (d.x + 1) * (d.y + 1) := by
    rw [show box (ttop3 d a.z) = box3 d a.z from rfl, box3_card]
    ring
  rw [hcard] at hvm
  exact hvm

lemma vm_tripod_le (d a : P3) (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z)
    (hb1 : a.x ≤ d.x + 1) (hb2 : a.y ≤ d.y + 1) (hb3 : a.z ≤ d.z + 1) :
    vm (tripod d a) ≤ 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 2 := by
  have hcard : (box d).card = (d.x + 1) * (d.y + 1) * (d.z + 1) := box_card d
  have h := vm_le_of_double_and_arm (tripod d a) d
    (fun u hu => double_mem_tripod_mem_box hb1 hb2 hb3 hu)
    (fun u v hu huC hv hvC => arm_sum_not_mem_tripod hb1 hb2 hb3 hu huC hv hvC)
  rw [hcard] at h
  exact h

/-- Linear arithmetic core of the partial-tripod classification. -/
lemma partial_tripod_arith (D A1 A2 A3 vm dc : ℕ)
    (hcard : (dc : ℤ) + 4 = (D : ℤ) + A1 + A2 + A3)
    (hM : 4 * (vm : ℤ) - 2 * (dc : ℤ) = 0)
    (hle : (vm : ℤ) ≤ 2 * (D : ℤ) - 2)
    (hge1 : (D : ℤ) + A1 - 2 ≤ (vm : ℤ))
    (hge2 : (D : ℤ) + A2 - 2 ≤ (vm : ℤ))
    (hge3 : (D : ℤ) + A3 - 2 ≤ (vm : ℤ)) :
    (A1 : ℤ) = D ∧ (A2 : ℤ) = D ∧ (A3 : ℤ) = D := by
  omega

/-- **Second clause of `prop:pclassification`**: the partial tripod
`X(d;a) = ⋃_i [0, d + a_i e_i]` with `1 ≤ a_i ≤ p_i` has margin `0` exactly
when `a_i = p_i = d_i + 1` for all `i`. -/
theorem partial_tripod_margin_zero_iff (d a : P3)
    (ha1 : 1 ≤ a.x) (ha2 : 1 ≤ a.y) (ha3 : 1 ≤ a.z)
    (hb1 : a.x ≤ d.x + 1) (hb2 : a.y ≤ d.y + 1) (hb3 : a.z ≤ d.z + 1) :
    margin (tripod d a) = 0 ↔ a = ⟨d.x + 1, d.y + 1, d.z + 1⟩ := by
  constructor
  · intro hM
    let X := tripod d a
    let D := (d.x + 1) * (d.y + 1) * (d.z + 1)
    let A1 := a.x * (d.y + 1) * (d.z + 1)
    let A2 := a.y * (d.x + 1) * (d.z + 1)
    let A3 := a.z * (d.x + 1) * (d.y + 1)
    have hcardNat : X.card = D + A1 + A2 + A3 := by
      change (tripod d a).card = D + A1 + A2 + A3
      rw [tripod_card]
    have hdcNat : Dcount X + 4 = D + A1 + A2 + A3 := by
      have hpart := card_degree_partition (isDivset_tripod d a)
      have hn := n1_tripod d a ha1 ha2 ha3
      have hc : (tripod d a).card = D + A1 + A2 + A3 := hcardNat
      change Dcount (tripod d a) + 4 = D + A1 + A2 + A3
      omega
    have hcardZ : (Dcount X : ℤ) + 4 = (D : ℤ) + A1 + A2 + A3 := by
      exact_mod_cast hdcNat
    have hMZ : 4 * (vm X : ℤ) - 2 * (Dcount X : ℤ) = 0 := by
      have h := hM
      unfold margin at h
      rw [show n1 X = 3 from n1_tripod d a ha1 ha2 ha3] at h
      change ((3 + 1 : ℕ) : ℤ) * (vm X : ℤ) - 2 * (Dcount X : ℤ) = 0 at h
      norm_num at h
      exact h
    have hDpos : 0 < D := by
      change 0 < (d.x + 1) * (d.y + 1) * (d.z + 1)
      positivity
    have hA1pos : 0 < A1 := by
      have h1 : 0 < a.x := by omega
      have h2 : 0 < d.y + 1 := by omega
      have h3 : 0 < d.z + 1 := by omega
      change 0 < a.x * (d.y + 1) * (d.z + 1)
      exact mul_pos (mul_pos h1 h2) h3
    have hA2pos : 0 < A2 := by
      have h1 : 0 < a.y := by omega
      have h2 : 0 < d.x + 1 := by omega
      have h3 : 0 < d.z + 1 := by omega
      change 0 < a.y * (d.x + 1) * (d.z + 1)
      exact mul_pos (mul_pos h1 h2) h3
    have hA3pos : 0 < A3 := by
      have h1 : 0 < a.z := by omega
      have h2 : 0 < d.x + 1 := by omega
      have h3 : 0 < d.y + 1 := by omega
      change 0 < a.z * (d.x + 1) * (d.y + 1)
      exact mul_pos (mul_pos h1 h2) h3
    have hleN := vm_tripod_le d a ha1 ha2 ha3 hb1 hb2 hb3
    have hleZ : (vm X : ℤ) ≤ 2 * (D : ℤ) - 2 := by
      have h2 : vm X + 2 ≤ 2 * D := by
        have h := Nat.add_le_add_right hleN 2
        have hP : 2 ≤ 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) := by omega
        have hsub : 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 2 + 2 =
            2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) := Nat.sub_add_cancel hP
        rw [hsub] at h
        change vm (tripod d a) + 2 ≤ 2 * D at h
        exact h
      have h2Z : ((vm X + 2 : ℕ) : ℤ) ≤ ((2 * D : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h2Z
      omega
    have hge1N := vm_tripod_ge1 d a ha1 ha2 ha3
    have hge2N := vm_tripod_ge2 d a ha1 ha2 ha3
    have hge3N := vm_tripod_ge3 d a ha1 ha2 ha3
    have hge1Z : (D : ℤ) + A1 - 2 ≤ (vm X : ℤ) := by
      have h2 : D + A1 ≤ vm X + 2 := by
        have h := Nat.add_le_add_right hge1N 2
        have hsub : D + A1 - 2 + 2 = D + A1 := Nat.sub_add_cancel (by omega)
        change D + A1 - 2 + 2 ≤ vm (tripod d a) + 2 at h
        rw [hsub] at h
        exact h
      have h2Z : ((D + A1 : ℕ) : ℤ) ≤ ((vm X + 2 : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h2Z
      omega
    have hge2Z : (D : ℤ) + A2 - 2 ≤ (vm X : ℤ) := by
      have h2 : D + A2 ≤ vm X + 2 := by
        have h := Nat.add_le_add_right hge2N 2
        have hsub : D + A2 - 2 + 2 = D + A2 := Nat.sub_add_cancel (by omega)
        change D + A2 - 2 + 2 ≤ vm (tripod d a) + 2 at h
        rw [hsub] at h
        exact h
      have h2Z : ((D + A2 : ℕ) : ℤ) ≤ ((vm X + 2 : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h2Z
      omega
    have hge3Z : (D : ℤ) + A3 - 2 ≤ (vm X : ℤ) := by
      have h2 : D + A3 ≤ vm X + 2 := by
        have h := Nat.add_le_add_right hge3N 2
        have hsub : D + A3 - 2 + 2 = D + A3 := Nat.sub_add_cancel (by omega)
        change D + A3 - 2 + 2 ≤ vm (tripod d a) + 2 at h
        rw [hsub] at h
        exact h
      have h2Z : ((D + A3 : ℕ) : ℤ) ≤ ((vm X + 2 : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h2Z
      omega
    obtain ⟨hA1Z, hA2Z, hA3Z⟩ :=
      partial_tripod_arith D A1 A2 A3 (vm X) (Dcount X) hcardZ hMZ hleZ hge1Z hge2Z hge3Z
    have hA1 : A1 = D := by exact_mod_cast hA1Z
    have hA2 : A2 = D := by exact_mod_cast hA2Z
    have hA3 : A3 = D := by exact_mod_cast hA3Z
    have hp23 : 0 < (d.y + 1) * (d.z + 1) := by positivity
    have hp13 : 0 < (d.x + 1) * (d.z + 1) := by positivity
    have hp12 : 0 < (d.x + 1) * (d.y + 1) := by positivity
    have hx : a.x = d.x + 1 := by
      apply Nat.mul_right_cancel hp23
      calc a.x * ((d.y + 1) * (d.z + 1)) = A1 := by simp only [A1]; ring
        _ = D := hA1
        _ = (d.x + 1) * ((d.y + 1) * (d.z + 1)) := by simp only [D]; ring
    have hy : a.y = d.y + 1 := by
      apply Nat.mul_right_cancel hp13
      calc a.y * ((d.x + 1) * (d.z + 1)) = A2 := by simp only [A2]; ring
        _ = D := hA2
        _ = (d.y + 1) * ((d.x + 1) * (d.z + 1)) := by simp only [D]; ring
    have hz : a.z = d.z + 1 := by
      apply Nat.mul_right_cancel hp12
      calc a.z * ((d.x + 1) * (d.y + 1)) = A3 := by simp only [A3]; ring
        _ = D := hA3
        _ = (d.z + 1) * ((d.x + 1) * (d.y + 1)) := by simp only [D]; ring
    apply P3.ext'
    · exact hx
    · exact hy
    · exact hz
  · intro h
    subst h
    exact margin_Pd_eq_zero d


/-! ## Exact finite census clauses of `prop:pclassification` (explicit bridge) -/

/-- All coordinate permutations of a shape. -/
noncomputable def allPerms (X : Finset P3) : Finset (Finset P3) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (fun σ => permFinset σ X)

/-- The union of the coordinate-permutation orbits of a family of representatives. -/
noncomputable def orbitUnion (reps : Finset P3) : Finset (Finset P3) := by
  classical
  exact reps.biUnion (fun d => allPerms (Pd d))

/-- The six coordinate-orbit representatives of `c=3, n₁=3` equality shapes of
size at most `20`: `p=(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,2,2),(1,1,5)`. -/
def repsEq20 : Finset P3 :=
  {⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 1⟩, ⟨0, 0, 4⟩}

/-- The five orbit representatives of `P_d` with `4D ≤ 16`. -/
def repsInj16 : Finset P3 :=
  {⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 1⟩}

/-- Finite census of all `|X₁|=3`, `c=3` equality shapes of size at most `20`
inside the box `[0,19]³` (which contains every divset of size at most `20`). -/
noncomputable def censusEq20 : Finset (Finset P3) := by
  classical
  exact ((box (⟨19, 19, 19⟩ : P3)).powerset).filter (fun X =>
    IsDivset X ∧ n1 X = 3 ∧ X.card ≤ 20 ∧ (corners X).card = 3 ∧ margin X = 0)

/-- Finite census of all residue-injective `|X₁|=3`, `c=3` equality shapes of
size at most `16` inside the box `[0,15]³`.  Residue injectivity is tested with
modulus `|X|`, i.e. by an injective linear map `ℤ³ → ℤ/|X|`. -/
noncomputable def censusInjEq16 : Finset (Finset P3) := by
  classical
  exact ((box (⟨15, 15, 15⟩ : P3)).powerset).filter (fun X =>
    IsDivset X ∧ n1 X = 3 ∧ X.card ≤ 16 ∧ (corners X).card = 3 ∧ margin X = 0 ∧
      ∃ a : P3, Set.InjOn (fun u => linModP X.card a u) (X : Set P3))

/-- **Explicit finite census bridge for `prop:pclassification`.**

The two finite census clauses of the paper are pure finite enumerations and are
isolated here as a single `Prop` hypothesis.  The first clause says that the
`c=3, |X₁|=3` equality shapes of size at most `20` are exactly the 16 labelled
shapes in the six coordinate orbits of `repsEq20`; the second says that the
residue-injective equality shapes of size at most `16` are exactly the
coordinate-permutation orbits of the five `P_d` with `4D ≤ 16` together with
the coordinate-permutation orbit of the book `B_4 = bookP 4` (`16` labelled
shapes). -/
def PCensusBridge : Prop :=
  censusEq20 = orbitUnion repsEq20 ∧
  censusEq20.card = 16 ∧
  repsEq20.card = 6 ∧
  (∀ d1 ∈ repsEq20, ∀ d2 ∈ repsEq20, IsCoordPerm (Pd d1) (Pd d2) → d1 = d2) ∧
  censusInjEq16 = (orbitUnion repsInj16 ∪ allPerms (bookP 4)) ∧
  censusInjEq16.card = 16

/-- **`prop:pclassification`**: the three clauses of the proposition.  The first
two clauses are proved; the finite census clauses are supplied by the explicit
`PCensusBridge` hypothesis. -/
theorem prop_pclassification (hbridge : PCensusBridge) :
    (¬ ∃ a : P3, Set.InjOn (fun u => linModP 32 a u) (Pd d222 : Set P3)) ∧
    (∀ d a : P3, 1 ≤ a.x → 1 ≤ a.y → 1 ≤ a.z →
        a.x ≤ d.x + 1 → a.y ≤ d.y + 1 → a.z ≤ d.z + 1 →
        (margin (tripod d a) = 0 ↔ a = ⟨d.x + 1, d.y + 1, d.z + 1⟩)) ∧
    PCensusBridge := by
  refine ⟨P222_not_injective, ?_, hbridge⟩
  intro d a ha1 ha2 ha3 hb1 hb2 hb3
  exact partial_tripod_margin_zero_iff d a ha1 ha2 ha3 hb1 hb2 hb3

/-! ## Exact paper-labelled theorem packages -/

/-- **`thm:pdfamily`**: all five clauses of the equality family theorem,
including the injection when `min_i p_i = 1`. -/
theorem thm_pdfamily (d : P3) :
    (Pd d).card = 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) ∧
    n1 (Pd d) = 3 ∧
    (corners (Pd d)).card = 3 ∧
    (verts (Pd d)).card = 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 4 ∧
    vm (Pd d) = 2 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) - 2 ∧
    margin (Pd d) = 0 ∧
    ((d.x + 1 = 1 ∨ d.y + 1 = 1 ∨ d.z + 1 = 1) →
      ∃ a : P3, Set.InjOn (fun u => linModP (4 * ((d.x + 1) * (d.y + 1) * (d.z + 1))) a u)
        (Pd d : Set P3)) := by
  refine ⟨Pd_card d, n1_Pd d, corners_Pd_card d, verts_Pd_card d, vm_Pd_eq d,
    margin_Pd_eq_zero d, ?_⟩
  intro hmin
  obtain ⟨a, ha⟩ := Pd_injection_min_p_one d hmin
  exact ⟨a, by simpa [ordM] using ha⟩

/-- **`thm:coprimepair`**: if two of `p₁,p₂,p₃ = d_i+1` are coprime, then
`P_d` admits an injective linear map `ℤ³ → ℤ/(4p₁p₂p₃)`. -/
theorem thm_coprimepair (d : P3)
    (h : Nat.Coprime (d.x + 1) (d.y + 1) ∨
         Nat.Coprime (d.x + 1) (d.z + 1) ∨
         Nat.Coprime (d.y + 1) (d.z + 1)) :
    ∃ a : P3, Set.InjOn (fun u => linModP (4 * ((d.x + 1) * (d.y + 1) * (d.z + 1))) a u)
      (Pd d : Set P3) := by
  obtain ⟨a, ha⟩ := coprimepair d h
  exact ⟨a, by simpa [ordM] using ha⟩


end

end NumericalSemigroup.Paper33
