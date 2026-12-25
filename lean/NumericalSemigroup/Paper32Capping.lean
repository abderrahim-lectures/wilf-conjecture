import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28LoopyIdentity

set_option maxRecDepth 100000

/-!
# Paper 32, Section 5: the capping filtration

This file formalizes the capping section of
`papers/wilf-etame-matching.tex`:

* special Kunz vectors and their loopy graph in Kunz coordinates;
* the target set `T(k)`, `D(k) = |T(k)|`, `e(k) = m - D(k)`,
  `v(k) = vm(G(k))`, and the margin `M(k) = e(k) v(k) - 2 D(k)`;
* the capped vector `k^(t)`, Theorem `thm:capping`, Corollaries
  `cor:capping-formula` and `cor:capping-depth`;
* terminal special Kunz vectors, Theorem `thm:descent` and Corollary
  `cor:descent-reduction`;
* Proposition `prop:minimal-counterexample`;
* Proposition `prop:terminal-family`.

All arithmetic is exact (`Nat`/`Int`), there are no new axioms, no `sorry`
and no `native_decide`.
-/

namespace NumericalSemigroup
namespace Paper32Capping

/-! ## 1. Special Kunz vectors and their Eliahou graph -/

/-- A special Kunz vector of multiplicity `m` and depth `q`, indexed by
residues `0,1,...,m-1` with coordinate `0` equal to `0`. -/
structure IsSpecialKunz (m q : ℕ) (k : ℕ → ℕ) : Prop where
  two_le_mult : 2 ≤ m
  zero_coord : k 0 = 0
  coord_bounds : ∀ i, 1 ≤ i → i < m → 1 ≤ k i ∧ k i ≤ q
  top_coord : k (m - 1) = q
  kunz : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m →
    (i + j) % m ≠ 0 →
      k ((i + j) % m) ≤ k i + k j + (if m ≤ i + j then 1 else 0)

/-- Target residue of the pair `(i,j)`. -/
def target (m i j : ℕ) : ℕ := (i + j) % m

/-- Carry of the pair `(i,j)`: `0` when `i+j < m`, `1` when `m ≤ i+j`. -/
def carry (m i j : ℕ) : ℕ := if m ≤ i + j then 1 else 0

/-- The Kunz edge condition for the canonical representative `i ≤ j`. -/
def IsEdge (m : ℕ) (k : ℕ → ℕ) (i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ j ∧ j < m ∧ target m i j ≠ 0 ∧
    k (target m i j) = k i + k j + carry m i j

/-- The capped vector `k^(t)`, with coordinate `i` equal to `min (k i) t`. -/
def capK (k : ℕ → ℕ) (t : ℕ) : ℕ → ℕ := fun i => min (k i) t

/-- Canonically oriented edge set `{{i,j} : 1 ≤ i ≤ j < m}` in Kunz
coordinates. -/
noncomputable def edgePairs (m : ℕ) (k : ℕ → ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 (m - 1)) ×ˢ (Finset.Icc 1 (m - 1))).filter
    (fun p => p.1 ≤ p.2 ∧ IsEdge m k p.1 p.2)

/-- Target set `T(k)`. -/
noncomputable def targetSet (m : ℕ) (k : ℕ → ℕ) : Finset ℕ :=
  (edgePairs m k).image (fun p => target m p.1 p.2)

/-- `D(k) = |T(k)|`. -/
noncomputable def D (m : ℕ) (k : ℕ → ℕ) : ℕ := (targetSet m k).card

/-- `e(k) = m - D(k)`. -/
noncomputable def e (m : ℕ) (k : ℕ → ℕ) : ℕ := m - D m k

/-- True-edge adjacency on residue classes `Fin m`. -/
def Adj (m : ℕ) (k : ℕ → ℕ) (u v : Fin m) : Prop :=
  u.val < v.val ∧ IsEdge m k u.val v.val

/-- Loop predicate on residue classes `Fin m`. -/
def Loop (m : ℕ) (k : ℕ → ℕ) (u : Fin m) : Prop :=
  IsEdge m k u.val u.val

instance (m : ℕ) (k : ℕ → ℕ) : DecidableRel (Adj m k) :=
  fun u v => by unfold Adj IsEdge target carry; infer_instance

instance (m : ℕ) (k : ℕ → ℕ) : DecidablePred (Loop m k) :=
  fun u => by unfold Loop IsEdge target carry; infer_instance

/-- `v(k) = vm(G(k))`, the maximum number of vertices covered by a loopy
matching (computed by the Paper 28 loopy-matching API). -/
noncomputable def v (m : ℕ) (k : ℕ → ℕ) : ℕ :=
  Paper28Loopy.vmLoopy (Adj m k) (Loop m k)

/-- `vmLoopy` is invariant under pointwise-equivalent adjacency and loop
predicates. -/
lemma vmLoopy_congr {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {a1 a2 : V → V → Prop} {l1 l2 : V → Prop}
    [DecidableRel a1] [DecidableRel a2] [DecidablePred l1] [DecidablePred l2]
    (ha : ∀ u v, a1 u v ↔ a2 u v) (hl : ∀ u, l1 u ↔ l2 u) :
    Paper28Loopy.vmLoopy a1 l1 = Paper28Loopy.vmLoopy a2 l2 := by
  unfold Paper28Loopy.vmLoopy
  apply Finset.sup_congr rfl
  intro N _
  have hmat : Paper28Loopy.IsLoopyMatching a1 l1 N ↔
      Paper28Loopy.IsLoopyMatching a2 l2 N := by
    unfold Paper28Loopy.IsLoopyMatching
    have hfirst : (∀ e ∈ N, (e.1 = e.2 ∧ l1 e.1) ∨ (e.1 < e.2 ∧ a1 e.1 e.2)) ↔
        (∀ e ∈ N, (e.1 = e.2 ∧ l2 e.1) ∨ (e.1 < e.2 ∧ a2 e.1 e.2)) := by
      constructor
      · intro h e he
        rcases h e he with h | h
        · exact Or.inl ⟨h.1, (hl e.1).mp h.2⟩
        · exact Or.inr ⟨h.1, (ha e.1 e.2).mp h.2⟩
      · intro h e he
        rcases h e he with h | h
        · exact Or.inl ⟨h.1, (hl e.1).mpr h.2⟩
        · exact Or.inr ⟨h.1, (ha e.1 e.2).mpr h.2⟩
    constructor
    · intro h; exact ⟨hfirst.mp h.1, h.2⟩
    · intro h; exact ⟨hfirst.mpr h.1, h.2⟩
  by_cases h1 : Paper28Loopy.IsLoopyMatching a1 l1 N
  · have h2 : Paper28Loopy.IsLoopyMatching a2 l2 N := hmat.mp h1
    simp [h1, h2]
  · have h2 : ¬ Paper28Loopy.IsLoopyMatching a2 l2 N :=
      fun h => h1 (hmat.mpr h)
    simp [h1, h2]

lemma mem_edgePairs {m : ℕ} {k : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ edgePairs m k ↔ IsEdge m k p.1 p.2 := by
  classical
  unfold edgePairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, _⟩, _, h⟩
    exact h
  · intro h
    rcases h with ⟨hi, hij, hj, hne, heq⟩
    exact ⟨⟨⟨hi, by omega⟩, ⟨by omega, by omega⟩⟩, hij,
      ⟨hi, hij, hj, hne, heq⟩⟩

lemma mem_targetSet {m : ℕ} {k : ℕ → ℕ} {r : ℕ} :
    r ∈ targetSet m k ↔ ∃ p ∈ edgePairs m k, target m p.1 p.2 = r := by
  classical
  unfold targetSet
  constructor
  · intro hr
    rw [Finset.mem_image] at hr
    exact hr
  · intro hr
    rw [Finset.mem_image]
    exact hr

lemma isEdge_iff_of_edgePairs_eq {m : ℕ} {k k' : ℕ → ℕ}
    (h : edgePairs m k = edgePairs m k') (i j : ℕ) :
    IsEdge m k i j ↔ IsEdge m k' i j := by
  have hh := congrArg (fun s : Finset (ℕ × ℕ) => (i, j) ∈ s) h
  simpa [mem_edgePairs] using hh

lemma v_eq_of_edgePairs_eq {m : ℕ} {k k' : ℕ → ℕ}
    (h : edgePairs m k = edgePairs m k') : v m k = v m k' := by
  unfold v
  apply vmLoopy_congr
  · intro u v
    unfold Adj
    constructor
    · rintro ⟨hlt, he⟩
      exact ⟨hlt, (isEdge_iff_of_edgePairs_eq h u.val v.val).mp he⟩
    · rintro ⟨hlt, he⟩
      exact ⟨hlt, (isEdge_iff_of_edgePairs_eq h u.val v.val).mpr he⟩
  · intro u
    unfold Loop
    exact isEdge_iff_of_edgePairs_eq h u.val u.val

/-- The margin `M(k) = e(k) v(k) - 2 D(k)` in `ℤ`. -/
noncomputable def M (m : ℕ) (k : ℕ → ℕ) : ℤ :=
  (e m k : ℤ) * (v m k : ℤ) - 2 * (D m k : ℤ)

/-! ### Elementary API for edges, targets and `D` -/

lemma carry_eq_zero_or_one (m i j : ℕ) :
    carry m i j = 0 ∨ carry m i j = 1 := by
  unfold carry
  split_ifs <;> omega

lemma target_lt {m : ℕ} (hm : 0 < m) (i j : ℕ) : target m i j < m :=
  Nat.mod_lt _ hm

lemma isEdge_bounds {m : ℕ} {k : ℕ → ℕ} {i j : ℕ}
    (h : IsEdge m k i j) : 1 ≤ i ∧ i < m ∧ 1 ≤ j ∧ j < m ∧ i ≤ j := by
  rcases h with ⟨hi, hij, hj, _, _⟩
  omega

lemma isEdge_target_ne_zero {m : ℕ} {k : ℕ → ℕ} {i j : ℕ}
    (h : IsEdge m k i j) : target m i j ≠ 0 := by
  exact h.2.2.2.1

lemma targetSet_subset_range {m : ℕ} {k : ℕ → ℕ} (hm : 2 ≤ m) :
    targetSet m k ⊆ Finset.range m := by
  intro r hr
  rw [mem_targetSet] at hr
  rcases hr with ⟨p, hp, rfl⟩
  rcases (mem_edgePairs.mp hp) with ⟨_, _, hj, _, _⟩
  exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))

lemma D_le_m_of_two_le {m : ℕ} {k : ℕ → ℕ} (hm : 2 ≤ m) :
    D m k ≤ m := by
  unfold D
  calc (targetSet m k).card ≤ (Finset.range m).card :=
        Finset.card_le_card (targetSet_subset_range hm)
    _ = m := Finset.card_range m

lemma D_le_m {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k) :
    D m k ≤ m := D_le_m_of_two_le hk.two_le_mult

/-! ### Min helpers -/

lemma one_le_min {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ min a b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right (by omega)]; exact hb

lemma min_eq_left' {a b : ℕ} (h : a ≤ b) : min a b = a := min_eq_left h

lemma min_eq_right' {a b : ℕ} (h : b ≤ a) : min a b = b := min_eq_right h

/-! ## 2. Theorem `thm:capping` -/

/-- Pointwise Kunz inequality after capping. -/
lemma kunz_cap_pointwise {a b r t c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hineq : r ≤ a + b + c) (hc : c = 0 ∨ c = 1) :
    min r t ≤ min a t + min b t + c := by
  by_cases hr : r ≤ t
  · rw [min_eq_left hr]
    by_cases hai : a ≤ t <;> by_cases hbi : b ≤ t
    · rw [min_eq_left hai, min_eq_left hbi]; exact hineq
    · have hbt : min b t = t := min_eq_right (by omega)
      have ha1 : 1 ≤ min a t := one_le_min ha ht
      rw [hbt, min_eq_left hai]; omega
    · have hat : min a t = t := min_eq_right (by omega)
      have hb1 : 1 ≤ min b t := one_le_min hb ht
      rw [hat, min_eq_left hbi]; omega
    · have hat : min a t = t := min_eq_right (by omega)
      have hbt : min b t = t := min_eq_right (by omega)
      rw [hat, hbt]
      omega
  · have hrt : min r t = t := min_eq_right (by omega)
    rw [hrt]
    by_cases hai : a ≤ t <;> by_cases hbi : b ≤ t
    · rw [min_eq_left hai, min_eq_left hbi]; omega
    · have hbt : min b t = t := min_eq_right (by omega)
      have ha1 : 1 ≤ min a t := one_le_min ha ht
      rw [hbt, min_eq_left hai]; omega
    · have hat : min a t = t := min_eq_right (by omega)
      have hb1 : 1 ≤ min b t := one_le_min hb ht
      rw [hat, min_eq_left hbi]; omega
    · have hat : min a t = t := min_eq_right (by omega)
      have hbt : min b t = t := min_eq_right (by omega)
      rw [hat, hbt]
      have hc0 : 0 ≤ c := Nat.zero_le c
      omega

/-- The capped vector is a valid special Kunz vector of depth `t`. -/
theorem isSpecialKunz_cap {m q t : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (ht2 : 2 ≤ t) (htq : t ≤ q) :
    IsSpecialKunz m t (capK k t) := by
  refine ⟨hk.two_le_mult, ?_, ?_, ?_, ?_⟩
  · simp [capK, hk.zero_coord]
  · intro i hi1 him
    have hb := hk.coord_bounds i hi1 him
    constructor
    · exact one_le_min hb.1 (by omega)
    · exact min_le_right _ _
  · simp [capK, hk.top_coord, Nat.min_eq_right htq]
  · intro i j hi1 him hj1 hjm hrne
    have hbi := hk.coord_bounds i hi1 him
    have hbj := hk.coord_bounds j hj1 hjm
    have hineq := hk.kunz i j hi1 him hj1 hjm hrne
    have hc := carry_eq_zero_or_one m i j
    have h := kunz_cap_pointwise (a := k i) (b := k j) (r := k ((i+j) % m))
      (t := t) (c := carry m i j) hbi.1 hbj.1 (by omega) hineq hc
    simpa [capK, target, carry] using h

/-- Edge membership after capping, forward direction. -/
lemma isEdge_of_isEdge_cap {m q t : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (ht2 : 2 ≤ t) {i j : ℕ}
    (h : IsEdge m (capK k t) i j) :
    IsEdge m k i j ∧ k (target m i j) ≤ t := by
  rcases h with ⟨hi, hij, hj, hne, heq⟩
  have him : i < m := by omega
  have hjm : j < m := by omega
  have hbi := hk.coord_bounds i hi him
  have hbj := hk.coord_bounds j (by omega) hjm
  have hε := carry_eq_zero_or_one m i j
  have hε0 : 0 ≤ carry m i j := Nat.zero_le _
  have heq' : min (k (target m i j)) t =
      min (k i) t + min (k j) t + carry m i j := by
    simpa [capK] using heq
  have hkr : k (target m i j) ≤ t := by
    by_contra hnot
    have hgt : t < k (target m i j) := Nat.lt_of_not_le hnot
    have hrmin : min (k (target m i j)) t = t := min_eq_right (le_of_lt hgt)
    by_cases hai : k i ≤ t
    · by_cases hbj' : k j ≤ t
      · rw [hrmin, min_eq_left hai, min_eq_left hbj'] at heq'
        have hne' : (i + j) % m ≠ 0 := by simpa [target] using hne
        have hkunz : k (target m i j) ≤ k i + k j + carry m i j := by
          simpa [target, carry] using hk.kunz i j hi him (by omega) hjm hne'
        omega
      · have hbt : min (k j) t = t := min_eq_right (by omega)
        have hai' : 1 ≤ min (k i) t := one_le_min hbi.1 (by omega)
        rw [hrmin, hbt] at heq'
        omega
    · have hat : min (k i) t = t := min_eq_right (by omega)
      have hbj1 : 1 ≤ min (k j) t := one_le_min hbj.1 (by omega)
      rw [hrmin, hat] at heq'
      omega
  have hki : k i ≤ t := by
    by_contra hnot
    have hgt : t < k i := Nat.lt_of_not_le hnot
    have hat : min (k i) t = t := min_eq_right (le_of_lt hgt)
    have hrmin : min (k (target m i j)) t = k (target m i j) := min_eq_left hkr
    have hbj1 : 1 ≤ min (k j) t := one_le_min hbj.1 (by omega)
    rw [hrmin, hat] at heq'
    omega
  have hkj : k j ≤ t := by
    by_contra hnot
    have hgt : t < k j := Nat.lt_of_not_le hnot
    have hbt : min (k j) t = t := min_eq_right (le_of_lt hgt)
    have hrmin : min (k (target m i j)) t = k (target m i j) := min_eq_left hkr
    have hai1 : 1 ≤ min (k i) t := one_le_min hbi.1 (by omega)
    rw [hrmin, hbt] at heq'
    omega
  have hrmin : min (k (target m i j)) t = k (target m i j) := min_eq_left hkr
  have hki' : min (k i) t = k i := min_eq_left hki
  have hkj' : min (k j) t = k j := min_eq_left hkj
  refine ⟨⟨hi, hij, hj, hne, ?_⟩, hkr⟩
  rw [hrmin, hki', hkj'] at heq'
  exact heq'

/-- Edge membership after capping, reverse direction. -/
lemma isEdge_cap_of_isEdge {m q t : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (ht2 : 2 ≤ t) {i j : ℕ}
    (h : IsEdge m k i j) (hle : k (target m i j) ≤ t) :
    IsEdge m (capK k t) i j := by
  rcases h with ⟨hi, hij, hj, hne, heq⟩
  have him : i < m := by omega
  have hjm : j < m := by omega
  have hbi := hk.coord_bounds i hi him
  have hbj := hk.coord_bounds j (by omega) hjm
  have hε0 : 0 ≤ carry m i j := Nat.zero_le _
  have hki : k i ≤ t := by omega
  have hkj : k j ≤ t := by omega
  have hkr : k (target m i j) ≤ t := hle
  refine ⟨hi, hij, hj, hne, ?_⟩
  simp [capK, min_eq_left hki, min_eq_left hkj, min_eq_left hkr]
  exact heq

/-- The edge set of the capped vector is the set of edges of `k` whose
target coordinate is at most `t`. -/
theorem edgePairs_cap {m q t : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (ht2 : 2 ≤ t) :
    edgePairs m (capK k t) =
      (edgePairs m k).filter (fun p => k (target m p.1 p.2) ≤ t) := by
  classical
  ext p
  rw [Finset.mem_filter, mem_edgePairs, mem_edgePairs]
  constructor
  · intro hp
    exact isEdge_of_isEdge_cap hk ht2 hp
  · rintro ⟨hkedge, hle⟩
    exact isEdge_cap_of_isEdge hk ht2 hkedge hle

/-- In depth one there are no edges. -/
lemma edgePairs_empty_of_depth_one {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (hq : q = 1) :
    edgePairs m k = ∅ := by
  ext p
  rw [mem_edgePairs]; simp
  intro hp
  exfalso
  rcases hp with ⟨hi, hij, hj, hne, heq⟩
  have him : p.1 < m := by omega
  have hjm : p.2 < m := by omega
  have hbi := hk.coord_bounds p.1 hi him
  have hbj := hk.coord_bounds p.2 (by omega) hjm
  have hrlt : target m p.1 p.2 < m :=
    target_lt (by have := hk.two_le_mult; omega) p.1 p.2
  have hrpos : 1 ≤ target m p.1 p.2 := Nat.pos_of_ne_zero hne
  have hbr := hk.coord_bounds (target m p.1 p.2) hrpos hrlt
  have hε := carry_eq_zero_or_one m p.1 p.2
  have hr1 : k (target m p.1 p.2) ≤ 1 := by omega
  have hi1 : 1 ≤ k p.1 := hbi.1
  have hj1 : 1 ≤ k p.2 := hbj.1
  omega

/-- The cap at level one has no edges for every valid special Kunz vector. -/
lemma edgePairs_cap_one_empty {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    edgePairs m (capK k 1) = ∅ := by
  ext p
  rw [mem_edgePairs]; simp
  intro hp
  exfalso
  rcases hp with ⟨hi, hij, hj, hne, heq⟩
  have him : p.1 < m := by omega
  have hjm : p.2 < m := by omega
  have hbi := hk.coord_bounds p.1 hi him
  have hbj := hk.coord_bounds p.2 (by omega) hjm
  have hrlt : target m p.1 p.2 < m :=
    target_lt (by have := hk.two_le_mult; omega) p.1 p.2
  have hrpos : 1 ≤ target m p.1 p.2 := Nat.pos_of_ne_zero hne
  have hbr := hk.coord_bounds (target m p.1 p.2) hrpos hrlt
  have hε := carry_eq_zero_or_one m p.1 p.2
  have hkr1 : min (k (target m p.1 p.2)) 1 = 1 :=
    min_eq_right (by omega)
  have hki1 : min (k p.1) 1 = 1 := min_eq_right (by omega)
  have hkj1 : min (k p.2) 1 = 1 := min_eq_right (by omega)
  simp only [capK] at heq
  rw [hkr1, hki1, hkj1] at heq
  omega

/-- Capping at the full depth leaves the edge set unchanged. -/
lemma edgePairs_cap_self {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    edgePairs m (capK k q) = edgePairs m k := by
  classical
  by_cases hq1 : q = 1
  · subst q
    rw [edgePairs_cap_one_empty hk, edgePairs_empty_of_depth_one hk rfl]
  · have hqpos : 1 ≤ q := by
      have h := (hk.coord_bounds (m - 1) (by have := hk.two_le_mult; omega)
        (by have := hk.two_le_mult; omega)).1
      rw [hk.top_coord] at h
      exact h
    have hq2 : 2 ≤ q := by omega
    rw [edgePairs_cap hk hq2]
    ext p
    rw [Finset.mem_filter, mem_edgePairs]
    constructor
    · intro h; exact h.1
    · intro hp
      refine ⟨hp, ?_⟩
      have hto := hk.coord_bounds (target m p.1 p.2)
        (Nat.pos_of_ne_zero hp.2.2.2.1)
        (target_lt (by have := hk.two_le_mult; omega) p.1 p.2)
      exact hto.2

lemma D_cap_self {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k) :
    D m (capK k q) = D m k := by
  unfold D targetSet
  rw [edgePairs_cap_self hk]

lemma e_cap_self {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k) :
    e m (capK k q) = e m k := by
  unfold e; rw [D_cap_self hk]

lemma v_cap_self {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k) :
    v m (capK k q) = v m k := by
  apply v_eq_of_edgePairs_eq
  exact edgePairs_cap_self hk

lemma M_cap_self {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k) :
    M m (capK k q) = M m k := by
  unfold M
  rw [e_cap_self hk, v_cap_self hk, D_cap_self hk]

/-! ## 3. Corollaries `cor:capping-formula` and `cor:capping-depth` -/

lemma D_cap_mono {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k)
    {t1 t2 : ℕ} (ht1 : 2 ≤ t1) (ht2 : 2 ≤ t2) (hle : t1 ≤ t2) :
    D m (capK k t1) ≤ D m (capK k t2) := by
  unfold D targetSet
  rw [edgePairs_cap hk ht1, edgePairs_cap hk ht2]
  apply Finset.card_le_card
  intro r hr
  rw [Finset.mem_image] at hr ⊢
  rcases hr with ⟨p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 hle⟩

/-- `cor:capping-formula`: exact one-step margin formula. -/
theorem cor_capping_formula {m q t : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (ht3 : 3 ≤ t) (htq : t ≤ q) :
    M m (capK k t) - M m (capK k (t - 1)) =
      (e m (capK k t) : ℤ) *
        ((v m (capK k t) : ℤ) - (v m (capK k (t - 1)) : ℤ)) -
      ((D m (capK k t) - D m (capK k (t - 1)) : ℕ) : ℤ) *
        ((v m (capK k (t - 1)) : ℤ) + 2) := by
  have ht2 : 2 ≤ t := by omega
  have htprev2 : 2 ≤ t - 1 := by omega
  have htprev_le : t - 1 ≤ t := by omega
  have htprevq : t - 1 ≤ q := by omega
  let Dp : ℕ := D m (capK k (t - 1))
  let Dt : ℕ := D m (capK k t)
  let vp : ℕ := v m (capK k (t - 1))
  let vt : ℕ := v m (capK k t)
  have hDle : Dp ≤ Dt := D_cap_mono hk htprev2 ht2 htprev_le
  have hDt_le : Dt ≤ m := D_le_m_of_two_le hk.two_le_mult
  let z : ℕ := Dt - Dp
  have hDtadd : Dt = Dp + z := by
    dsimp [z]
    exact (Nat.add_sub_cancel' hDle).symm
  have hem : m - Dp = (m - Dt) + z := by
    dsimp [z]
    omega
  have hDtZ : (Dt : ℤ) = (Dp : ℤ) + (z : ℤ) := by
    exact_mod_cast hDtadd
  have hDpZ : (Dp : ℤ) = (Dt : ℤ) - (z : ℤ) := by linarith
  have hemZ : ((m - Dp : ℕ) : ℤ) = ((m - Dt : ℕ) : ℤ) + (z : ℤ) := by
    exact_mod_cast hem
  unfold M e
  change ((m - Dt : ℕ) : ℤ) * (vt : ℤ) - 2 * (Dt : ℤ) -
      (((m - Dp : ℕ) : ℤ) * (vp : ℤ) - 2 * (Dp : ℤ)) =
    ((m - Dt : ℕ) : ℤ) * ((vt : ℤ) - (vp : ℤ)) -
      (z : ℤ) * ((vp : ℤ) + 2)
  rw [hemZ, hDpZ]
  ring

/-- Maximum coordinate over the target set `T(k)`. -/
noncomputable def targetMax (m : ℕ) (k : ℕ → ℕ) : ℕ :=
  (targetSet m k).sup (fun r => k r)

lemma target_le_targetMax {m : ℕ} {k : ℕ → ℕ} {r : ℕ}
    (hr : r ∈ targetSet m k) : k r ≤ targetMax m k := by
  unfold targetMax
  exact Finset.le_sup (f := fun r => k r) hr

lemma targetMax_le {m : ℕ} {k : ℕ → ℕ} {B : ℕ}
    (h : ∀ r ∈ targetSet m k, k r ≤ B) : targetMax m k ≤ B := by
  unfold targetMax
  exact Finset.sup_le h

lemma isEdge_target_ge_two {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {i j : ℕ} (h : IsEdge m k i j) :
    2 ≤ k (target m i j) := by
  rcases h with ⟨hi, hij, hj, hne, heq⟩
  have him : i < m := by omega
  have hjm : j < m := by omega
  have hbi := hk.coord_bounds i hi him
  have hbj := hk.coord_bounds j (by omega) hjm
  have hε0 : 0 ≤ carry m i j := Nat.zero_le _
  rw [heq]
  omega

/-- `cor:capping-depth`: depth normalisation at the largest target
coordinate. -/
theorem cor_capping_depth {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (hq : 2 ≤ q) (hD : 0 < D m k) :
    let tstar := targetMax m k
    IsSpecialKunz m tstar (capK k tstar) ∧
    edgePairs m (capK k tstar) = edgePairs m k ∧
    D m (capK k tstar) = D m k ∧
    e m (capK k tstar) = e m k ∧
    v m (capK k tstar) = v m k ∧
    M m (capK k tstar) = M m k := by
  intro tstar
  have hne : (targetSet m k).Nonempty := by
    rw [← Finset.card_pos]
    exact hD
  obtain ⟨r0, hr0⟩ := hne
  have hlow : 2 ≤ tstar := by
    have h1 : 2 ≤ k r0 := by
      rw [mem_targetSet] at hr0
      rcases hr0 with ⟨p, hp, rfl⟩
      exact isEdge_target_ge_two hk (mem_edgePairs.mp hp)
    exact le_trans h1 (target_le_targetMax hr0)
  have hup : tstar ≤ q := by
    apply targetMax_le
    intro r hr
    rw [mem_targetSet] at hr
    rcases hr with ⟨p, hp, rfl⟩
    rcases mem_edgePairs.mp hp with ⟨hi, hij, hj, hne, _⟩
    have him : p.1 < m := by omega
    have hjm : p.2 < m := by omega
    have hrpos : 1 ≤ target m p.1 p.2 := Nat.pos_of_ne_zero hne
    have hrlt : target m p.1 p.2 < m :=
      target_lt (by have := hk.two_le_mult; omega) p.1 p.2
    exact (hk.coord_bounds (target m p.1 p.2) hrpos hrlt).2
  have hcapvalid : IsSpecialKunz m tstar (capK k tstar) :=
    isSpecialKunz_cap hk hlow hup
  have hE : edgePairs m (capK k tstar) = edgePairs m k := by
    rw [edgePairs_cap hk hlow]
    ext p
    rw [Finset.mem_filter, mem_edgePairs]
    constructor
    · intro h; exact h.1
    · intro hp
      refine ⟨hp, ?_⟩
      have hmem : target m p.1 p.2 ∈ targetSet m k := by
        rw [mem_targetSet]
        exact ⟨p, mem_edgePairs.mpr hp, rfl⟩
      exact target_le_targetMax hmem
  have hDcap : D m (capK k tstar) = D m k := by
    unfold D targetSet
    rw [hE]
  have hecap : e m (capK k tstar) = e m k := by
    unfold e; rw [hDcap]
  have hvcap : v m (capK k tstar) = v m k :=
    v_eq_of_edgePairs_eq hE
  have hMcap : M m (capK k tstar) = M m k := by
    unfold M; rw [hecap, hvcap, hDcap]
  exact ⟨hcapvalid, hE, hDcap, hecap, hvcap, hMcap⟩

/-! ### Star-graph matching-number helpers -/

lemma endpts_card_le_two {V : Type*} [DecidableEq V] (e : V × V) :
    (Paper28Loopy.endpts e).card ≤ 2 := by
  unfold Paper28Loopy.endpts
  calc ({e.1, e.2} : Finset V).card ≤ ({e.2} : Finset V).card + 1 :=
        Finset.card_insert_le e.1 {e.2}
    _ = 2 := by simp

lemma vmLoopy_le_of_bound {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {adj : V → V → Prop} {loop : V → Prop}
    [DecidableRel adj] [DecidablePred loop] {C : ℕ}
    (h : ∀ N, Paper28Loopy.IsLoopyMatching adj loop N → Paper28Loopy.covered N ≤ C) :
    Paper28Loopy.vmLoopy adj loop ≤ C := by
  classical
  unfold Paper28Loopy.vmLoopy
  apply Finset.sup_le
  intro N _
  by_cases hM : Paper28Loopy.IsLoopyMatching adj loop N
  · rw [if_pos hM]
    exact h N hM
  · rw [if_neg hM]
    exact Nat.zero_le C

lemma le_vmLoopy_of_matching {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {adj : V → V → Prop} {loop : V → Prop}
    [DecidableRel adj] [DecidablePred loop] {N : Finset (V × V)}
    (hN : Paper28Loopy.IsLoopyMatching adj loop N) :
    Paper28Loopy.covered N ≤ Paper28Loopy.vmLoopy adj loop := by
  classical
  unfold Paper28Loopy.vmLoopy
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun N : Finset (V × V) =>
      if Paper28Loopy.IsLoopyMatching adj loop N then Paper28Loopy.covered N else 0)
    (Finset.mem_univ N)
  simpa [hN] using h

lemma v_eq_zero_of_edgePairs_empty {m : ℕ} {k : ℕ → ℕ}
    (h : edgePairs m k = ∅) : v m k = 0 := by
  unfold v
  apply Nat.eq_zero_of_le_zero
  apply vmLoopy_le_of_bound (C := 0)
  intro N hN
  have hNempty : N = ∅ := by
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rcases hN.1 e he with hloop | htrue
    · have hp : (e.1.val, e.1.val) ∈ edgePairs m k := by
        rw [mem_edgePairs]
        simpa [Loop] using hloop.2
      rw [h] at hp
      simp at hp
    · have hp : (e.1.val, e.2.val) ∈ edgePairs m k := by
        rw [mem_edgePairs]
        simpa [Adj] using htrue.2.2
      rw [h] at hp
      simp at hp
  rw [hNempty]
  simp [Paper28Loopy.covered]

lemma vm_le_two_of_touch {m : ℕ} {k : ℕ → ℕ} {c : Fin m}
    (htouch : ∀ p ∈ edgePairs m k, p.1 = c.val ∨ p.2 = c.val) :
    v m k ≤ 2 := by
  unfold v
  apply vmLoopy_le_of_bound (C := 2)
  intro N hN
  have hc_mem : ∀ e ∈ N, c ∈ Paper28Loopy.endpts e := by
    intro e he
    rcases hN.1 e he with hloop | htrue
    · have hp : (e.1.val, e.1.val) ∈ edgePairs m k := by
        rw [mem_edgePairs]
        simpa [Loop] using hloop.2
      have hc := htouch (e.1.val, e.1.val) hp
      have hcval : e.1.val = c.val := by
        rcases hc with h | h <;> exact h
      have hfin : e.1 = c := Fin.ext hcval
      simp [Paper28Loopy.endpts, hfin]
    · have hp : (e.1.val, e.2.val) ∈ edgePairs m k := by
        rw [mem_edgePairs]
        simpa [Adj] using htrue.2.2
      have hc := htouch (e.1.val, e.2.val) hp
      rcases hc with h | h
      · have hfin : e.1 = c := Fin.ext h
        simp [Paper28Loopy.endpts, hfin]
      · have hfin : e.2 = c := Fin.ext h
        simp [Paper28Loopy.endpts, hfin]
  have hNcard : N.card ≤ 1 := by
    by_contra hgt
    have h1 : 1 < N.card := by omega
    obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp h1
    have hdisj := hN.2 e1 he1 e2 he2 hne
    exact (Finset.disjoint_left.mp hdisj) (hc_mem e1 he1) (hc_mem e2 he2)
  by_cases hNempty : N = ∅
  · simp [Paper28Loopy.covered, hNempty]
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hNempty
    have hsub : N ⊆ {e} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hxe
      have h1 : 1 < N.card :=
        Finset.one_lt_card.mpr ⟨e, he, x, hx, fun h => hxe h.symm⟩
      omega
    have hcov_sub : N.biUnion Paper28Loopy.endpts ⊆ Paper28Loopy.endpts e := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨f, hf, hyf⟩
      have hfe : f = e := by simpa [Finset.mem_singleton] using hsub hf
      subst hfe
      exact hyf
    have hcard := Finset.card_le_card hcov_sub
    have hend := endpts_card_le_two e
    exact le_trans hcard hend

lemma vm_eq_two_of_touch_and_true {m : ℕ} {k : ℕ → ℕ} {c : Fin m}
    (htouch : ∀ p ∈ edgePairs m k, p.1 = c.val ∨ p.2 = c.val)
    (htrue : ∃ p ∈ edgePairs m k, p.1 < p.2) : v m k = 2 := by
  apply le_antisymm (vm_le_two_of_touch htouch)
  obtain ⟨p, hp, hlt⟩ := htrue
  obtain ⟨i, j⟩ := p
  rcases mem_edgePairs.mp hp with ⟨hi, hij, hj, hne, heq⟩
  have him : i < m := by omega
  have hjm : j < m := by omega
  let u : Fin m := ⟨i, him⟩
  let w : Fin m := ⟨j, hjm⟩
  have huw : u ≠ w := by
    intro h
    have hval := congrArg Fin.val h
    simp [u, w] at hval
    omega
  let N : Finset (Fin m × Fin m) := {(u, w)}
  have hN : Paper28Loopy.IsLoopyMatching (Adj m k) (Loop m k) N := by
    constructor
    · intro e he
      simp only [N, Finset.mem_singleton] at he
      subst he
      right
      constructor
      · show u.val < w.val
        exact hlt
      · show u.val < w.val ∧ IsEdge m k u.val w.val
        exact ⟨hlt, ⟨hi, hij, hj, hne, heq⟩⟩
    · intro e1 he1 e2 he2 hne
      simp only [N, Finset.mem_singleton] at he1 he2
      subst he1
      subst he2
      exact absurd rfl hne
  have hcov : Paper28Loopy.covered N = 2 := by
    unfold Paper28Loopy.covered
    have hunion : N.biUnion Paper28Loopy.endpts = ({u, w} : Finset (Fin m)) := by
      ext x
      simp [N, Paper28Loopy.endpts]
    rw [hunion, Finset.card_pair huw]
  have hlow := le_vmLoopy_of_matching hN
  rw [hcov] at hlow
  simpa [v] using hlow

lemma vm_eq_one_of_single_loop {m : ℕ} {k : ℕ → ℕ} {c : Fin m}
    (hE : edgePairs m k = {(c.val, c.val)}) : v m k = 1 := by
  have hloop_edge : IsEdge m k c.val c.val := by
    have hmem : (c.val, c.val) ∈ edgePairs m k := by
      rw [hE]
      simp
    exact mem_edgePairs.mp hmem
  have hloop : Loop m k c := hloop_edge
  have hN : Paper28Loopy.IsLoopyMatching (Adj m k) (Loop m k) {(c, c)} := by
    constructor
    · intro e he
      simp only [Finset.mem_singleton] at he
      subst he
      left
      exact ⟨rfl, hloop⟩
    · intro e1 he1 e2 he2 hne
      simp only [Finset.mem_singleton] at he1 he2
      subst he1
      subst he2
      exact absurd rfl hne
  have hcov : Paper28Loopy.covered {(c, c)} = 1 := by
    unfold Paper28Loopy.covered Paper28Loopy.endpts
    simp
  have hlow : 1 ≤ v m k := by
    have h := le_vmLoopy_of_matching hN
    rw [hcov] at h
    simpa [v] using h
  apply le_antisymm ?_ hlow
  unfold v
  apply vmLoopy_le_of_bound (C := 1)
  intro N hNmatch
  have hsub : N ⊆ {(c, c)} := by
    intro e he
    rw [Finset.mem_singleton]
    rcases hNmatch.1 e he with hloop_e | htrue
    · have hp : (e.1.val, e.1.val) ∈ edgePairs m k := by
        rw [mem_edgePairs]
        simpa [Loop] using hloop_e.2
      rw [hE] at hp
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hp
      have h1 : e.1 = c := Fin.ext hp.1
      have h2 : e.2 = c := by rw [← hloop_e.1, h1]
      exact Prod.ext h1 h2
    · have hp : (e.1.val, e.2.val) ∈ edgePairs m k := by
        rw [mem_edgePairs]
        simpa [Adj] using htrue.2.2
      rw [hE] at hp
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hp
      have h1 : e.1 = c := Fin.ext hp.1
      have h2 : e.2 = c := Fin.ext hp.2
      exact Prod.ext h1 h2
  by_cases hNempty : N = ∅
  · simp [Paper28Loopy.covered, hNempty]
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hNempty
    have heq : e = (c, c) := by simpa [Finset.mem_singleton] using hsub he
    have hN_eq : N = {(c, c)} := by
      ext x
      constructor
      · intro hx
        simpa [Finset.mem_singleton] using hsub hx
      · intro hx
        rw [Finset.mem_singleton] at hx
        subst hx
        rw [← heq]
        exact he
    have hcov' : Paper28Loopy.covered N = 1 := by
      rw [hN_eq]
      unfold Paper28Loopy.covered Paper28Loopy.endpts
      simp
    exact le_of_eq hcov'

/-! ## 4. Terminal vectors, `thm:descent` and `cor:descent-reduction` -/

/-- A special Kunz vector is terminal when `q = 2`, or `q ≥ 3` and every
strict capping has strictly larger margin. -/
structure IsTerminal (m q : ℕ) (k : ℕ → ℕ) : Prop where
  valid : IsSpecialKunz m q k
  terminal : q = 2 ∨ (3 ≤ q ∧ ∀ t, 2 ≤ t → t < q → M m (capK k t) > M m k)

/-- One strict capping step. -/
def StrictCap (q q' : ℕ) (k k' : ℕ → ℕ) : Prop :=
  q' < q ∧ 2 ≤ q' ∧ k' = capK k q'

/-- Reachability by a finite sequence of strict cappings. -/
def CapsFrom (q : ℕ) (k : ℕ → ℕ) (q' : ℕ) (k' : ℕ → ℕ) : Prop :=
  Relation.ReflTransGen
    (fun p p' : ℕ × (ℕ → ℕ) => StrictCap p.1 p'.1 p.2 p'.2)
    (q, k) (q', k')

lemma isSpecialKunz_of_strictCap {m q q' : ℕ} {k k' : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (h : StrictCap q q' k k') :
    IsSpecialKunz m q' k' := by
  rcases h with ⟨hlt, hq'2, rfl⟩
  exact isSpecialKunz_cap hk hq'2 (le_of_lt hlt)

/-- In depth one the margin is zero. -/
lemma M_eq_zero_of_depth_one {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (hq : q = 1) : M m k = 0 := by
  have hE : edgePairs m k = ∅ := edgePairs_empty_of_depth_one hk hq
  have hD : D m k = 0 := by
    unfold D targetSet
    rw [hE]
    simp
  have hv : v m k = 0 := v_eq_zero_of_edgePairs_empty hE
  unfold M
  rw [hD, hv]
  simp

/-- `thm:descent`: every special Kunz vector of depth `q ≥ 2` descends by
strict cappings to a terminal special Kunz vector with margin not exceeding
the original margin. -/
theorem thm_descent {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) (hq : 2 ≤ q) :
    ∃ q' k', IsSpecialKunz m q' k' ∧ IsTerminal m q' k' ∧
      CapsFrom q k q' k' ∧ M m k' ≤ M m k := by
  let P : ℕ → Prop := fun n =>
    ∀ k : ℕ → ℕ, IsSpecialKunz m n k → 2 ≤ n →
      ∃ q' k', IsSpecialKunz m q' k' ∧ IsTerminal m q' k' ∧
        CapsFrom n k q' k' ∧ M m k' ≤ M m k
  have hP : ∀ n, P n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih k hk hq
    by_cases hterm : n = 2 ∨ (3 ≤ n ∧ ∀ t, 2 ≤ t → t < n → M m (capK k t) > M m k)
    · refine ⟨n, k, hk, ⟨hk, hterm⟩, Relation.ReflTransGen.refl, le_refl _⟩
    · have hn3 : 3 ≤ n := by
        have hn2 : n = 2 ∨ 3 ≤ n := by omega
        rcases hn2 with h2 | h3
        · exact absurd (Or.inl h2) hterm
        · exact h3
      have hforall : ¬ ∀ t, 2 ≤ t → t < n → M m (capK k t) > M m k := by
        intro h; exact hterm (Or.inr ⟨hn3, h⟩)
      push_neg at hforall
      obtain ⟨t, ht2, htn, hMle⟩ := hforall
      have hkcap : IsSpecialKunz m t (capK k t) :=
        isSpecialKunz_cap hk ht2 (le_of_lt htn)
      have hstep : StrictCap n t k (capK k t) := ⟨htn, ht2, rfl⟩
      have hreach1 : CapsFrom n k t (capK k t) :=
        Relation.ReflTransGen.single hstep
      obtain ⟨q', k', hk', hterm', hreach', hM'⟩ :=
        ih t htn (capK k t) hkcap ht2
      refine ⟨q', k', hk', hterm', ?_, le_trans hM' hMle⟩
      exact Relation.ReflTransGen.trans hreach1 hreach'
  exact hP q k hk hq

/-! ## 5. Proposition `prop:terminal-family` -/

/-- The primitive terminal family `k^(q) = (q-2, 1, q-1, 2, q-1, 3, q)`
of multiplicity eight. -/
def terminalFamilyK (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q - 2
  | 2 => 1
  | 3 => q - 1
  | 4 => 2
  | 5 => q - 1
  | 6 => 3
  | 7 => q
  | _ => 0

/-- A Kunz vector is primitive when it is not a nontrivial scalar multiple
(of another integer vector on the residues `1,...,m-1`). -/
def IsPrimitiveKunz (m : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 2 ≤ c → ¬ ∃ k' : ℕ → ℕ, ∀ i, i < m → k i = c * k' i

lemma terminalFamily_valid {q : ℕ} (hq : 8 ≤ q) :
    IsSpecialKunz 8 q (terminalFamilyK q) := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩
  · intro i hi1 hi8
    interval_cases i <;> simp [terminalFamilyK] <;> omega
  · simpa [terminalFamilyK] using (rfl : terminalFamilyK q 7 = q)
  · intro i j hi1 hi8 hj1 hj8 hr
    interval_cases i <;> interval_cases j <;>
      simp_all [terminalFamilyK] <;> omega

lemma terminalFamily_primitive {q : ℕ} (hq : 8 ≤ q) :
    IsPrimitiveKunz 8 (terminalFamilyK q) := by
  intro c hc h
  rcases h with ⟨k', hk'⟩
  have h1 := hk' 2 (by decide : 2 < 8)
  have hprod : c * k' 2 = 1 := by
    simpa [terminalFamilyK] using h1.symm
  have hc1 : c = 1 := (Nat.dvd_one.mp ⟨k' 2, hprod.symm⟩)
  omega

lemma edgePairs_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    edgePairs 8 (terminalFamilyK q) =
      ({(1, 2), (2, 2), (2, 4), (2, 5)} : Finset (ℕ × ℕ)) := by
  ext p
  rw [mem_edgePairs]
  obtain ⟨i, j⟩ := p
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨hi, hij, hj, hne, heq⟩
    have hi8 : i < 8 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [target, carry] at * <;>
      norm_num [terminalFamilyK] at * <;> try omega
  · intro hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [IsEdge, target, carry, terminalFamilyK] <;> try omega
    · simp [IsEdge, target, carry, terminalFamilyK] <;> try omega
    · simp [IsEdge, target, carry, terminalFamilyK] <;> try omega
    · simp [IsEdge, target, carry, terminalFamilyK] <;> try omega

lemma targetSet_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    targetSet 8 (terminalFamilyK q) = ({3, 4, 6, 7} : Finset ℕ) := by
  unfold targetSet
  rw [edgePairs_terminalFamily hq]
  decide

lemma D_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    D 8 (terminalFamilyK q) = 4 := by
  unfold D
  rw [targetSet_terminalFamily hq]
  decide

lemma e_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    e 8 (terminalFamilyK q) = 4 := by
  unfold e
  rw [D_terminalFamily hq]

lemma v_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    v 8 (terminalFamilyK q) = 2 := by
  apply vm_eq_two_of_touch_and_true (c := ⟨2, by decide⟩)
  · intro p hp
    rw [edgePairs_terminalFamily hq] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨(1, 2), ?_, by decide⟩
    rw [edgePairs_terminalFamily hq]
    simp

lemma M_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    M 8 (terminalFamilyK q) = 0 := by
  unfold M
  rw [e_terminalFamily hq, v_terminalFamily hq, D_terminalFamily hq]
  norm_num

/-! ### Capped edge sets of the terminal family -/

lemma edgePairs_terminalFamily_cap_two {q : ℕ} (hq : 8 ≤ q) :
    edgePairs 8 (capK (terminalFamilyK q) 2) = ({(2, 2)} : Finset (ℕ × ℕ)) := by
  rw [edgePairs_cap (terminalFamily_valid hq) (by decide : 2 ≤ 2),
    edgePairs_terminalFamily hq]
  ext p
  obtain ⟨i, j⟩ := p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h4, hle⟩
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [target, terminalFamilyK] at hle <;> try omega
    · simp
    · simp [target, terminalFamilyK] at hle <;> try omega
    · simp [target, terminalFamilyK] at hle <;> try omega
  · intro hp
    rcases hp with ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · simp
    · simp [target, terminalFamilyK]

lemma edgePairs_terminalFamily_cap_middle {q t : ℕ} (hq : 8 ≤ q)
    (ht3 : 3 ≤ t) (htle : t ≤ q - 2) :
    edgePairs 8 (capK (terminalFamilyK q) t) =
      ({(2, 2), (2, 4)} : Finset (ℕ × ℕ)) := by
  rw [edgePairs_cap (terminalFamily_valid hq) (by omega),
    edgePairs_terminalFamily hq]
  ext p
  obtain ⟨i, j⟩ := p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h4, hle⟩
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [target, terminalFamilyK] at hle <;> try omega
    · simp <;> try omega
    · simp [target, terminalFamilyK] <;> try omega
    · simp [target, terminalFamilyK] at hle <;> try omega
  · intro hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, ?_⟩
      · simp
      · simp [target, terminalFamilyK] <;> omega
    · refine ⟨?_, ?_⟩
      · simp
      · simp [target, terminalFamilyK] <;> omega

lemma edgePairs_terminalFamily_cap_pred {q : ℕ} (hq : 8 ≤ q) :
    edgePairs 8 (capK (terminalFamilyK q) (q - 1)) =
      ({(1, 2), (2, 2), (2, 4)} : Finset (ℕ × ℕ)) := by
  rw [edgePairs_cap (terminalFamily_valid hq) (by omega),
    edgePairs_terminalFamily hq]
  ext p
  obtain ⟨i, j⟩ := p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h4, hle⟩
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [target, terminalFamilyK] <;> omega
    · simp [target, terminalFamilyK] <;> omega
    · simp [target, terminalFamilyK] <;> omega
    · simp [target, terminalFamilyK] at hle <;> try omega
  · intro hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, ?_⟩
      · simp
      · simp [target, terminalFamilyK] <;> omega
    · refine ⟨?_, ?_⟩
      · simp
      · simp [target, terminalFamilyK] <;> omega
    · refine ⟨?_, ?_⟩
      · simp
      · simp [target, terminalFamilyK] <;> omega

lemma D_cap_two_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    D 8 (capK (terminalFamilyK q) 2) = 1 := by
  unfold D targetSet
  rw [edgePairs_terminalFamily_cap_two hq]
  decide

lemma v_cap_two_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    v 8 (capK (terminalFamilyK q) 2) = 1 := by
  apply vm_eq_one_of_single_loop (c := ⟨2, by decide⟩)
  exact edgePairs_terminalFamily_cap_two hq

lemma M_cap_two_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    M 8 (capK (terminalFamilyK q) 2) = 5 := by
  unfold M e
  rw [D_cap_two_terminalFamily hq, v_cap_two_terminalFamily hq]
  norm_num

lemma D_cap_middle_terminalFamily {q t : ℕ} (hq : 8 ≤ q)
    (ht3 : 3 ≤ t) (htle : t ≤ q - 2) :
    D 8 (capK (terminalFamilyK q) t) = 2 := by
  unfold D targetSet
  rw [edgePairs_terminalFamily_cap_middle hq ht3 htle]
  decide

lemma v_cap_middle_terminalFamily {q t : ℕ} (hq : 8 ≤ q)
    (ht3 : 3 ≤ t) (htle : t ≤ q - 2) :
    v 8 (capK (terminalFamilyK q) t) = 2 := by
  apply vm_eq_two_of_touch_and_true (c := ⟨2, by decide⟩)
  · intro p hp
    rw [edgePairs_terminalFamily_cap_middle hq ht3 htle] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  · refine ⟨(2, 4), ?_, by decide⟩
    rw [edgePairs_terminalFamily_cap_middle hq ht3 htle]
    simp

lemma M_cap_middle_terminalFamily {q t : ℕ} (hq : 8 ≤ q)
    (ht3 : 3 ≤ t) (htle : t ≤ q - 2) :
    M 8 (capK (terminalFamilyK q) t) = 8 := by
  unfold M e
  rw [D_cap_middle_terminalFamily hq ht3 htle,
    v_cap_middle_terminalFamily hq ht3 htle]
  norm_num

lemma D_cap_pred_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    D 8 (capK (terminalFamilyK q) (q - 1)) = 3 := by
  unfold D targetSet
  rw [edgePairs_terminalFamily_cap_pred hq]
  decide

lemma v_cap_pred_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    v 8 (capK (terminalFamilyK q) (q - 1)) = 2 := by
  apply vm_eq_two_of_touch_and_true (c := ⟨2, by decide⟩)
  · intro p hp
    rw [edgePairs_terminalFamily_cap_pred hq] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · refine ⟨(1, 2), ?_, by decide⟩
    rw [edgePairs_terminalFamily_cap_pred hq]
    simp

lemma M_cap_pred_terminalFamily {q : ℕ} (hq : 8 ≤ q) :
    M 8 (capK (terminalFamilyK q) (q - 1)) = 4 := by
  unfold M e
  rw [D_cap_pred_terminalFamily hq, v_cap_pred_terminalFamily hq]
  norm_num

/-- `prop:terminal-family`: the infinite primitive terminal equality family of
multiplicity eight. -/
theorem prop_terminal_family {q : ℕ} (hq : 8 ≤ q) :
    IsSpecialKunz 8 q (terminalFamilyK q) ∧
    IsPrimitiveKunz 8 (terminalFamilyK q) ∧
    e 8 (terminalFamilyK q) = 4 ∧
    D 8 (terminalFamilyK q) = 4 ∧
    v 8 (terminalFamilyK q) = 2 ∧
    M 8 (terminalFamilyK q) = 0 ∧
    IsTerminal 8 q (terminalFamilyK q) ∧
    ∀ t, 2 ≤ t → t < q → 4 ≤ M 8 (capK (terminalFamilyK q) t) := by
  have hvalid := terminalFamily_valid hq
  have hprim := terminalFamily_primitive hq
  have he := e_terminalFamily hq
  have hD := D_terminalFamily hq
  have hv := v_terminalFamily hq
  have hM := M_terminalFamily hq
  refine ⟨hvalid, hprim, he, hD, hv, hM, ?_, ?_⟩
  · refine ⟨hvalid, ?_⟩
    right
    constructor
    · omega
    · intro t ht2 htl
      rw [hM]
      by_cases h2 : t = 2
      · subst t
        rw [M_cap_two_terminalFamily hq]
        norm_num
      · have ht3 : 3 ≤ t := by omega
        by_cases hmid : t ≤ q - 2
        · rw [M_cap_middle_terminalFamily hq ht3 hmid]
          norm_num
        · have htq : t = q - 1 := by omega
          subst t
          rw [M_cap_pred_terminalFamily hq]
          norm_num
  · intro t ht2 htl
    by_cases h2 : t = 2
    · subst t
      rw [M_cap_two_terminalFamily hq]
      norm_num
    · have ht3 : 3 ≤ t := by omega
      by_cases hmid : t ≤ q - 2
      · rw [M_cap_middle_terminalFamily hq ht3 hmid]
        norm_num
      · have htq : t = q - 1 := by omega
        subst t
        rw [M_cap_pred_terminalFamily hq]

/-! ## 6. Proposition `prop:minimal-counterexample` -/

/-- The depth-two bound of Theorem `thm:q2` in Kunz-vector form. -/
def DepthTwoBound : Prop :=
  ∀ (m q : ℕ) (k : ℕ → ℕ), IsSpecialKunz m q k → q = 2 → 0 ≤ M m k

/-- The matching-number-at-most-two bound of Theorem `thm:vm-le2` in
Kunz-vector form. -/
def VmLeTwoBound : Prop :=
  ∀ (m q : ℕ) (k : ℕ → ℕ), IsSpecialKunz m q k → v m k ≤ 2 → 0 ≤ M m k

/-- `prop:minimal-counterexample`: profile of a minimal-depth negative-margin
special Kunz vector. -/
theorem prop_minimal_counterexample
    (hDepthTwo : DepthTwoBound) (hVmLeTwo : VmLeTwoBound)
    {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k)
    (hneg : M m k < 0)
    (hminimal : ∀ q' k', IsSpecialKunz m q' k' → q' < q → 0 ≤ M m k') :
    3 ≤ q ∧
    (∀ t, 2 ≤ t → t < q → 0 ≤ M m (capK k t)) ∧
    3 ≤ v m k ∧
    1 ≤ D m k - D m (capK k (q - 1)) ∧
    (e m k : ℤ) * ((v m k : ℤ) - (v m (capK k (q - 1)) : ℤ)) <
      ((D m k - D m (capK k (q - 1)) : ℕ) : ℤ) *
        ((v m (capK k (q - 1)) : ℤ) + 2) := by
  have hqpos : 1 ≤ q := by
    have hb := hk.coord_bounds 1 (by omega) (by have := hk.two_le_mult; omega)
    omega
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    have hzero := M_eq_zero_of_depth_one hk hq1
    linarith
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hqeq : q = 2 := by omega
    have hnonneg := hDepthTwo m q k hk hqeq
    linarith
  have hMt : ∀ t, 2 ≤ t → t < q → 0 ≤ M m (capK k t) := by
    intro t ht2 htl
    exact hminimal t (capK k t) (isSpecialKunz_cap hk ht2 (le_of_lt htl)) htl
  have hv3 : 3 ≤ v m k := by
    by_contra hlt
    have hvle : v m k ≤ 2 := by omega
    have hnonneg := hVmLeTwo m q k hk hvle
    linarith
  have hqprev2 : 2 ≤ q - 1 := by omega
  have hDle : D m (capK k (q - 1)) ≤ D m k := by
    have h := D_cap_mono hk hqprev2 (by omega : 2 ≤ q) (by omega : q - 1 ≤ q)
    rwa [D_cap_self hk] at h
  have hz : 1 ≤ D m k - D m (capK k (q - 1)) := by
    by_contra hlt
    have hzero : D m k - D m (capK k (q - 1)) = 0 := by omega
    have hDprev_eq : D m (capK k (q - 1)) = D m k := by omega
    have hTsub : targetSet m (capK k (q - 1)) ⊆ targetSet m k := by
      intro r hr
      rw [mem_targetSet] at hr ⊢
      rcases hr with ⟨p, hp, rfl⟩
      have hp' := hp
      rw [edgePairs_cap hk hqprev2, Finset.mem_filter] at hp'
      exact ⟨p, hp'.1, rfl⟩
    have hTcard : (targetSet m k).card ≤ (targetSet m (capK k (q - 1))).card := by
      have hcard := hDprev_eq
      unfold D at hcard
      omega
    have hTeq : targetSet m (capK k (q - 1)) = targetSet m k :=
      Finset.eq_of_subset_of_card_le hTsub hTcard
    have hEeq : edgePairs m (capK k (q - 1)) = edgePairs m k := by
      rw [edgePairs_cap hk hqprev2]
      ext p
      rw [Finset.mem_filter, mem_edgePairs]
      constructor
      · intro hp; exact hp.1
      · intro hp
        refine ⟨hp, ?_⟩
        have hmem : target m p.1 p.2 ∈ targetSet m (capK k (q - 1)) := by
          rw [hTeq, mem_targetSet]
          exact ⟨p, mem_edgePairs.mpr hp, rfl⟩
        rw [mem_targetSet] at hmem
        rcases hmem with ⟨p', hp', htar⟩
        have hp'f := hp'
        rw [edgePairs_cap hk hqprev2, Finset.mem_filter] at hp'f
        have hle := hp'f.2
        rwa [htar] at hle
    have hvprev : v m (capK k (q - 1)) = v m k :=
      v_eq_of_edgePairs_eq hEeq
    have hMprev : M m (capK k (q - 1)) = M m k := by
      unfold M e
      rw [hDprev_eq, hvprev]
    have hnonneg_prev : 0 ≤ M m (capK k (q - 1)) :=
      hMt (q - 1) hqprev2 (by omega)
    rw [hMprev] at hnonneg_prev
    linarith
  have hMdiff : M m k - M m (capK k (q - 1)) < 0 := by
    have hnonneg_prev : 0 ≤ M m (capK k (q - 1)) :=
      hMt (q - 1) hqprev2 (by omega)
    linarith
  have hform := cor_capping_formula hk hq3 (le_refl q)
  rw [M_cap_self hk, e_cap_self hk, v_cap_self hk, D_cap_self hk] at hform
  refine ⟨hq3, hMt, hv3, hz, ?_⟩
  linarith

/-! ## 7. Corollary `cor:descent-reduction` -/

/-- `X = Ap(S,m) \ {0}` as a finite set of integers. -/
noncomputable def XstarNS (S : NS) : Finset ℕ := S.apery.erase 0

/-- `X ∩ D`, where `D = S* + S*`, represented as decomposable nonzero Apéry
elements. -/
noncomputable def XcapDN5 (S : NS) : Finset ℕ := by
  classical
  exact (XstarNS S).filter
    (fun x => ∃ y ∈ XstarNS S, ∃ z ∈ XstarNS S, y + z = x)

/-- Eliahou adjacency on residues of the Apéry set. -/
def AdjNS (S : NS) (u v : Fin S.mult) : Prop :=
  u.val < v.val ∧ u.val ≠ 0 ∧ v.val ≠ 0 ∧
    (S.aperyRep u + S.aperyRep v) ∈ S.apery

/-- Eliahou loops on residues of the Apéry set. -/
def LoopNS (S : NS) (u : Fin S.mult) : Prop :=
  u.val ≠ 0 ∧ (S.aperyRep u + S.aperyRep u) ∈ S.apery

/-- `vm(G(S))` on the Apéry residue classes. -/
noncomputable def vmNS (S : NS) : ℕ := by
  classical
  exact Paper28Loopy.vmLoopy (AdjNS S) (LoopNS S)

/-- Explicit bridge from a special numerical semigroup `S` to its special
Kunz vector `k` (source correspondence used by the capping reduction). -/
structure KunzModel (S : NS) (q : ℕ) (k : ℕ → ℕ) : Prop where
  rho_zero : S.rho = 0
  q_eq : q = S.q
  valid : IsSpecialKunz S.mult q k
  D_eq : D S.mult k = (XcapDN5 S).card
  e_eq : e S.mult k = S.embeddingDim
  v_eq : v S.mult k = vmNS S

/-- `cor:descent-reduction`: if every terminal special Kunz vector has
nonnegative margin, then every special numerical semigroup satisfies the
`e`-tame matching inequality. The Kunz-model correspondence is an explicit
hypothesis in this Lean package. -/
theorem cor_descent_reduction
    (hTerm : ∀ (m q : ℕ) (k : ℕ → ℕ), IsTerminal m q k → 0 ≤ M m k)
    (hBridge : ∀ S : NS, S.rho = 0 → ∃ q k, KunzModel S q k) :
    ∀ S : NS, S.rho = 0 →
      (S.embeddingDim : ℤ) * (vmNS S : ℤ) ≥ 2 * ((XcapDN5 S).card : ℤ) := by
  intro S hρ
  obtain ⟨q, k, hmodel⟩ := hBridge S hρ
  have hq_eq : q = S.q := hmodel.q_eq
  have hMmodel : M S.mult k =
      (S.embeddingDim : ℤ) * (vmNS S : ℤ) -
        2 * ((XcapDN5 S).card : ℤ) := by
    unfold M
    rw [hmodel.e_eq, hmodel.v_eq, hmodel.D_eq]
  have hMk : 0 ≤ M S.mult k := by
    by_cases hq1 : S.q = 1
    · have hq1' : q = 1 := by omega
      rw [M_eq_zero_of_depth_one hmodel.valid hq1']
    · have hq2 : 2 ≤ q := by
        have hqpos := S.q_pos
        omega
      obtain ⟨q', k', hk', hterm', hreach', hM'⟩ :=
        thm_descent hmodel.valid hq2
      exact le_trans (hTerm S.mult q' k' hterm') hM'
  rw [hMmodel] at hMk
  linarith

end Paper32Capping
end NumericalSemigroup
