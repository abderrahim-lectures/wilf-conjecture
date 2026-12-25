import NumericalSemigroup.Paper32GraphDefs
import NumericalSemigroup.Paper32GraphClass

/-!
# Paper 32 graph section — loopy matching number and the `vmG ≤ 2` theorems

This module instantiates the abstract loopy-graph classification on the
Eliahou graph `G(S)` and proves:

* `thm:vm-le2`: `e(S) · vmG(G(S)) ≥ 2 |X ∩ D|` when `vmG(G(S)) ≤ 2`;
* `prop:vm-le2-equality`: the exact equality description;
* the auxiliary bridge bound `vmG(G(S)) ≤ vm_f(G(S))` and the bridge
  `prop:star-bridge`, hence
* `cor:vm-le2-wilf`: `W(S) ≥ 0` for special `S` with `vmG(G(S)) ≤ 2`.
-/

namespace NumericalSemigroup
namespace Paper32

open Classical
open Paper28Section2 Paper28MatchingBound

set_option maxHeartbeats 1000000

noncomputable section

variable (S : NS)

/-! ## The Eliahou graph of `S` and its loopy matching number -/

/-- The vertex type of `G(S)`. -/
abbrev GV (S : NS) := ↥(V S)

/-- True-edge adjacency (unordered, symmetric) on the vertex type. -/
def adjW (S : NS) (u v : GV S) : Prop := u.1 ≠ v.1 ∧ u.1 + v.1 ∈ X S

/-- Loops at a vertex. -/
def loopW (S : NS) (u : GV S) : Prop := 2 * u.1 ∈ X S

/-- The vertex-maximal loopy matching number `vmG(G(S))`. -/
noncomputable def vmG (S : NS) : ℕ := by
  classical
  exact Paper28Loopy.vmLoopy (adjW S) (loopW S)

lemma GV_mem_X (u : GV S) : u.1 ∈ X S := ((mem_V S).mp u.2).1

lemma GV_mem_S (u : GV S) : u.1 ∈ S := X_mem_S S (GV_mem_X S u)

lemma GV_pos (u : GV S) : 0 < u.1 := X_pos S (GV_mem_X S u)

lemma GV_ne_zero (u : GV S) : u.1 ≠ 0 := ne_of_gt (GV_pos S u)

lemma adjW_symm {u v : GV S} (h : adjW S u v) : adjW S v u :=
  ⟨h.1.symm, by rw [add_comm]; exact h.2⟩

lemma adjW_irrefl (u : GV S) : ¬ adjW S u u := fun h => h.1 rfl

lemma loopW_iff (u : GV S) : loopW S u ↔ 2 * u.1 ∈ X S := Iff.rfl

/-- A loopy matching certifies a lower bound for `vmG`. -/
lemma vm_ge_of_matching {N : Finset (GV S × GV S)}
    (hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N) :
    Paper28Loopy.covered N ≤ vmG S := by
  classical
  unfold vmG
  exact le_vmLoopy_of_matching (adj := adjW S) (loop := loopW S) hN

/-- An upper bound for `vmG` from a bound on every loopy matching. -/
lemma vm_le_of_forall {k : ℕ}
    (h : ∀ N : Finset (GV S × GV S),
      Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N →
        Paper28Loopy.covered N ≤ k) :
    vmG S ≤ k := by
  classical
  unfold vmG
  exact vmLoopy_le_of_forall (adj := adjW S) (loop := loopW S) h

lemma covered_loop_singleton (u : GV S) :
    Paper28Loopy.covered ({(u, u)} : Finset (GV S × GV S)) = 1 := by
  rw [Paper28Loopy.covered]
  have h : ({(u, u)} : Finset (GV S × GV S)).biUnion Paper28Loopy.endpts = {u} := by
    ext x
    simp [Paper28Loopy.endpts]
  rw [h, Finset.card_singleton]

lemma matching_loop_singleton (u : GV S) (hl : loopW S u) :
    Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) {(u, u)} := by
  constructor
  · intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact Or.inl ⟨rfl, hl⟩
  · intro e1 he1 e2 he2 hne
    rw [Finset.mem_singleton] at he1 he2
    rw [he1, he2] at hne
    exact absurd rfl hne

lemma vm_ge_one_of_loop (u : GV S) (hl : loopW S u) : 1 ≤ vmG S := by
  have h := vm_ge_of_matching S (matching_loop_singleton S u hl)
  rwa [covered_loop_singleton S u] at h

lemma covered_edge_pair (u v : GV S) (huv : u ≠ v) :
    Paper28Loopy.covered ({(u, v)} : Finset (GV S × GV S)) = 2 := by
  rw [Paper28Loopy.covered]
  have h : ({(u, v)} : Finset (GV S × GV S)).biUnion Paper28Loopy.endpts = {u, v} := by
    ext x
    simp [Paper28Loopy.endpts]
  rw [h, Finset.card_pair huv]

lemma matching_true_edge (u v : GV S) (huv : u < v) (hadj : adjW S u v) :
    Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) {(u, v)} := by
  constructor
  · intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact Or.inr ⟨huv, hadj⟩
  · intro e1 he1 e2 he2 hne
    rw [Finset.mem_singleton] at he1 he2
    rw [he1, he2] at hne
    exact absurd rfl hne

lemma vm_ge_two_of_ordered_edge (u v : GV S) (huv : u < v) (hadj : adjW S u v) :
    2 ≤ vmG S := by
  have h := vm_ge_of_matching S (matching_true_edge S u v huv hadj)
  rw [covered_edge_pair S u v (ne_of_lt huv)] at h
  exact h

lemma vm_ge_two_of_adj (u v : GV S) (hne : u ≠ v) (hadj : adjW S u v) :
    2 ≤ vmG S := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact vm_ge_two_of_ordered_edge S u v hlt hadj
  · exact vm_ge_two_of_ordered_edge S v u hgt (adjW_symm S hadj)

lemma covered_two_loops (u v : GV S) (huv : u ≠ v) :
    Paper28Loopy.covered ({(u, u), (v, v)} : Finset (GV S × GV S)) = 2 := by
  rw [Paper28Loopy.covered]
  have h : ({(u, u), (v, v)} : Finset (GV S × GV S)).biUnion Paper28Loopy.endpts =
      {u, v} := by
    ext x
    simp [Paper28Loopy.endpts]
  rw [h, Finset.card_pair huv]

lemma matching_two_loops (u v : GV S) (huv : u ≠ v)
    (hu : loopW S u) (hv : loopW S v) :
    Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) {(u, u), (v, v)} := by
  constructor
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨rfl, hu⟩
    · exact Or.inl ⟨rfl, hv⟩
  · intro e1 he1 e2 he2 hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
    · exact absurd rfl hne
    · simp [Paper28Loopy.endpts, huv]
    · simp [Paper28Loopy.endpts, Ne.symm huv]
    · exact absurd rfl hne

lemma vm_ge_two_of_two_loops (u v : GV S) (huv : u ≠ v)
    (hu : loopW S u) (hv : loopW S v) : 2 ≤ vmG S := by
  have h := vm_ge_of_matching S (matching_two_loops S u v huv hu hv)
  rw [covered_two_loops S u v huv] at h
  exact h

/-- Upper bound `vmG ≤ 2` for a looped star. -/
lemma vm_le_two_of_looped_star (c : GV S) (L : Finset (GV S))
    (hloop_only : ∀ x : GV S, x ≠ c → ¬ loopW S x)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L)) :
    vmG S ≤ 2 := by
  apply vm_le_of_forall S
  intro N hN
  have hNcard : N.card ≤ 1 := by
    by_contra h
    have h2 : 1 < N.card := by omega
    obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp h2
    have hc_endpts : ∀ e ∈ N, c = e.1 ∨ c = e.2 := by
      intro e he
      rcases hN.1 e he with ⟨heq, hloop⟩ | ⟨hlt, hadj⟩
      · left
        by_contra hxc
        exact hloop_only e.1 (fun hh => hxc hh.symm) hloop
      · rcases (hadj_iff e.1 e.2).mp hadj with ⟨h1, _⟩ | ⟨h2', _⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2'.symm
    have hc1 : c ∈ Paper28Loopy.endpts e1 := by
      rcases hc_endpts e1 he1 with h | h <;> simp [Paper28Loopy.endpts, h]
    have hc2 : c ∈ Paper28Loopy.endpts e2 := by
      rcases hc_endpts e2 he2 with h | h <;> simp [Paper28Loopy.endpts, h]
    exact (Finset.disjoint_left.mp (hN.2 e1 he1 e2 he2 hne)) hc1 hc2
  rw [Paper28Loopy.covered]
  rcases (by omega : N.card = 0 ∨ N.card = 1) with h0 | h1
  · have hN0 : N = ∅ := Finset.card_eq_zero.mp h0
    simp [hN0]
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have hb : ({(e : GV S × GV S)} : Finset (GV S × GV S)).biUnion
        Paper28Loopy.endpts = Paper28Loopy.endpts e := by simp
    rw [hb]
    show (Paper28Loopy.endpts e).card ≤ 2
    have he : Paper28Loopy.endpts e = {e.1, e.2} := rfl
    rw [he]
    by_cases hdiag : e.1 = e.2
    · rw [hdiag]
      simp
    · rw [Finset.card_pair hdiag]

/-! ## Vertex-set cardinal forms of the classification types -/

lemma eq_val_of_mem_V_of_single {c : GV S} (hc : ∀ x : GV S, x = c)
    {x : ℕ} (hx : x ∈ V S) : x = c.1 :=
  congrArg Subtype.val (hc ⟨x, hx⟩)

lemma V_eq_singleton {c : GV S} (hc : ∀ x : GV S, x = c) :
    V S = {c.1} := by
  ext x
  constructor
  · intro hx
    exact Finset.mem_singleton.mpr (eq_val_of_mem_V_of_single S hc hx)
  · intro hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact c.2

lemma V_eq_pair {a b : GV S} (hc : ∀ x : GV S, x = a ∨ x = b) :
    V S = {a.1, b.1} := by
  ext x
  constructor
  · intro hx
    rcases hc ⟨x, hx⟩ with h | h
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
  · intro hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h]
      exact a.2
    · rw [h]
      exact b.2

lemma V_eq_triple {a b c : GV S}
    (hc : ∀ x : GV S, x = a ∨ x = b ∨ x = c) :
    V S = {a.1, b.1, c.1} := by
  ext x
  constructor
  · intro hx
    rcases hc ⟨x, hx⟩ with h | h | h
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))))
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · rw [h]; exact a.2
    · rw [h]; exact b.2
    · rw [h]; exact c.2

lemma card_V_eq_singleton {c : GV S} (hc : ∀ x : GV S, x = c) :
    (V S).card = 1 := by
  rw [V_eq_singleton S hc]
  simp

lemma card_V_eq_pair {a b : GV S} (hne : a ≠ b)
    (hc : ∀ x : GV S, x = a ∨ x = b) :
    (V S).card = 2 := by
  rw [V_eq_pair S hc, Finset.card_pair]
  intro h
  exact hne (Subtype.ext h)

lemma card_V_eq_triple {a b c : GV S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc : ∀ x : GV S, x = a ∨ x = b ∨ x = c) :
    (V S).card = 3 := by
  rw [V_eq_triple S hc]
  have h1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have h2 : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  have h3 : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
  rw [Finset.card_insert_of_notMem (by simp [h2, h1]), Finset.card_insert_of_notMem (by simp [h3]),
    Finset.card_singleton]

/-! ## Degree computations for the small graph types -/

/-- A leaf of a looped or loopless star with centre `c` has degree one. -/
lemma leaf_deg_one (c : GV S) (L : Finset (GV S)) (hcL : c ∉ L)
    (hloop_only : ∀ x : GV S, x ≠ c → ¬ loopW S x)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L))
    {y : GV S} (hyL : y ∈ L) : degS S y.1 = 1 := by
  have hyc : y ≠ c := fun h => hcL (h ▸ hyL)
  have hcy : adjW S c y := (hadj_iff c y).mpr (Or.inl ⟨rfl, hyL⟩)
  have hyX : y.1 ∈ X S := GV_mem_X S y
  have hcX : c.1 ∈ X S := GV_mem_X S c
  have hfilter : (X S).filter (fun z => y.1 + z ∈ X S) = {c.1} := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzX, hyz⟩ := hz
      have hzV : z ∈ V S := by
        by_cases hzy : z = y.1
        · rw [hzy]
          exact y.2
        · exact (mem_V_of_edge S hyX hzX (fun h => hzy h.symm) hyz).2
      have hyz_ne : y.1 ≠ z := by
        intro h
        have h2 : 2 * y.1 ∈ X S := by
          have hh : 2 * y.1 = y.1 + z := by omega
          rw [hh]; exact hyz
        exact hloop_only y hyc h2
      have hadj_yz : adjW S y ⟨z, hzV⟩ := ⟨fun h => hyz_ne (by rw [h]), hyz⟩
      rcases (hadj_iff y ⟨z, hzV⟩).mp hadj_yz with ⟨hyc', _⟩ | ⟨hzc, _⟩
      · exact absurd hyc' hyc
      · rw [Finset.mem_singleton]
        exact congrArg Subtype.val hzc
    · intro hz
      rw [Finset.mem_singleton] at hz
      rw [hz, Finset.mem_filter]
      refine ⟨hcX, ?_⟩
      have := hcy.2
      rwa [add_comm] at this
  unfold degS
  rw [hfilter, Finset.card_singleton]

/-- Every vertex of a triangle type has degree two (at vertex `a`). -/
lemma triangle_deg_two (a b c : GV S)
    (hno : ∀ x : GV S, ¬ loopW S x)
    (hcov : ∀ x : GV S, x = a ∨ x = b ∨ x = c)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = b ∧ y = c) ∨ (x = c ∧ y = b))
    (hbc : b.1 ≠ c.1) :
    degS S a.1 = 2 := by
  have hfilter : (X S).filter (fun z => a.1 + z ∈ X S) = {b.1, c.1} := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzX, haz⟩ := hz
      have hzv : z ∈ V S := by
        by_cases hza : z = a.1
        · rw [hza]
          exact a.2
        · exact (mem_V_of_edge S (GV_mem_X S a) hzX (fun h => hza h.symm) haz).2
      rcases hcov ⟨z, hzv⟩ with h | h | h
      · exfalso
        have hza : z = a.1 := congrArg Subtype.val h
        apply hno a
        show 2 * a.1 ∈ X S
        have h2 : 2 * a.1 = a.1 + z := by rw [hza]; omega
        rw [h2]
        exact haz
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [Finset.mem_filter]
        exact ⟨GV_mem_X S b, (hadj_iff a b).mpr (Or.inl ⟨rfl, rfl⟩) |>.2⟩
      · rw [Finset.mem_filter]
        exact ⟨GV_mem_X S c,
          (hadj_iff a c).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) |>.2⟩
  unfold degS
  rw [hfilter, Finset.card_pair hbc]

/-- In a two-loop graph without true edges, every vertex has degree one. -/
lemma two_loops_deg_one (c a : GV S) (hcov : ∀ x : GV S, x = c ∨ x = a)
    (hnoadj : ∀ x y : GV S, ¬ adjW S x y) :
    degS S c.1 = 1 ∧ degS S a.1 = 1 := by
  have hloopc : 2 * c.1 ∈ X S := by
    rcases ((mem_V S).mp c.2).2 with h2 | ⟨y, hyX, hyne, hsum⟩
    · exact h2
    · exfalso
      have hyV : y ∈ V S :=
        (mem_V_of_edge S (GV_mem_X S c) hyX (fun h => hyne h.symm) hsum).2
      exact hnoadj c ⟨y, hyV⟩ ⟨fun h => hyne h.symm, hsum⟩
  have hloopa : 2 * a.1 ∈ X S := by
    rcases ((mem_V S).mp a.2).2 with h2 | ⟨y, hyX, hyne, hsum⟩
    · exact h2
    · exfalso
      have hyV : y ∈ V S :=
        (mem_V_of_edge S (GV_mem_X S a) hyX (fun h => hyne h.symm) hsum).2
      exact hnoadj a ⟨y, hyV⟩ ⟨fun h => hyne h.symm, hsum⟩
  have hcgraph : (X S).filter (fun z => c.1 + z ∈ X S) = {c.1} := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzX, hcz⟩ := hz
      have hzv : z ∈ V S := by
        by_cases hzc : z = c.1
        · rw [hzc]; exact c.2
        · exact (mem_V_of_edge S (GV_mem_X S c) hzX (fun h => hzc h.symm) hcz).2
      by_cases hzc : z = c.1
      · rw [Finset.mem_singleton]; exact hzc
      · rcases hcov ⟨z, hzv⟩ with h | h
        · rw [Finset.mem_singleton]; exact congrArg Subtype.val h
        · exfalso
          have hadj : adjW S c ⟨z, hzv⟩ := ⟨fun hh => hzc hh.symm, hcz⟩
          exact hnoadj c ⟨z, hzv⟩ hadj
    · intro hz
      rw [Finset.mem_singleton] at hz
      rw [hz, Finset.mem_filter]
      exact ⟨GV_mem_X S c, by rw [← two_mul]; exact hloopc⟩
  have hagr : (X S).filter (fun z => a.1 + z ∈ X S) = {a.1} := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzX, haz⟩ := hz
      have hzv : z ∈ V S := by
        by_cases hza : z = a.1
        · rw [hza]; exact a.2
        · exact (mem_V_of_edge S (GV_mem_X S a) hzX (fun h => hza h.symm) haz).2
      by_cases hza : z = a.1
      · rw [Finset.mem_singleton]; exact hza
      · rcases hcov ⟨z, hzv⟩ with h | h
        · exfalso
          have hadj : adjW S a ⟨z, hzv⟩ := ⟨fun hh => hza hh.symm, haz⟩
          exact hnoadj a ⟨z, hzv⟩ hadj
        · rw [Finset.mem_singleton]; exact congrArg Subtype.val h
    · intro hz
      rw [Finset.mem_singleton] at hz
      rw [hz, Finset.mem_filter]
      exact ⟨GV_mem_X S a, by rw [← two_mul]; exact hloopa⟩
  unfold degS
  rw [hcgraph, hagr]
  simp

/-- In a two-loop graph with the edge between the loops, every vertex has
degree two. -/
lemma two_loops_edge_deg_two (c a : GV S) (hca : c ≠ a) (Hcov : ∀ x : GV S, x = c ∨ x = a)
    (hlc : loopW S c) (hla : loopW S a)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔ (x = c ∧ y = a) ∨ (x = a ∧ y = c)) :
    degS S c.1 = 2 ∧ degS S a.1 = 2 := by
  have hcgraph : (X S).filter (fun z => c.1 + z ∈ X S) = {c.1, a.1} := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzX, hcz⟩ := hz
      have hzv : z ∈ V S := by
        by_cases hzc : z = c.1
        · rw [hzc]; exact c.2
        · exact (mem_V_of_edge S (GV_mem_X S c) hzX (fun h => hzc h.symm) hcz).2
      rcases Hcov ⟨z, hzv⟩ with h | h
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz, Finset.mem_filter]
        exact ⟨GV_mem_X S c, by rw [← two_mul]; exact hlc⟩
      · rw [hz, Finset.mem_filter]
        exact ⟨GV_mem_X S a, ((hadj_iff c a).mpr (Or.inl ⟨rfl, rfl⟩)).2⟩
  have hagr : (X S).filter (fun z => a.1 + z ∈ X S) = {c.1, a.1} := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzX, haz⟩ := hz
      have hzv : z ∈ V S := by
        by_cases hza : z = a.1
        · rw [hza]; exact a.2
        · exact (mem_V_of_edge S (GV_mem_X S a) hzX (fun h => hza h.symm) haz).2
      rcases Hcov ⟨z, hzv⟩ with h | h
      · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h)))
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz, Finset.mem_filter]
        exact ⟨GV_mem_X S c, ((hadj_iff a c).mpr (Or.inr ⟨rfl, rfl⟩)).2⟩
      · rw [hz, Finset.mem_filter]
        exact ⟨GV_mem_X S a, by rw [← two_mul]; exact hla⟩
  unfold degS
  rw [hcgraph, hagr]
  have hcard : ({c.1, a.1} : Finset ℕ).card = 2 :=
    Finset.card_pair (fun h => hca (Subtype.ext h))
  rw [hcard]
  exact ⟨rfl, rfl⟩

/-- Every vertex of a triangle type has degree two. -/
lemma triangle_deg_two_any (a b c : GV S)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    (hno : ∀ x : GV S, ¬ loopW S x)
    (hcov : ∀ x : GV S, x = a ∨ x = b ∨ x = c)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = b ∧ y = c) ∨ (x = c ∧ y = b))
    {x : GV S} (hx : x = a ∨ x = b ∨ x = c) :
    degS S x.1 = 2 := by
  have hxX : x.1 ∈ X S := GV_mem_X S x
  have hadj_of_ne : ∀ y : GV S, (y = a ∨ y = b ∨ y = c) → y ≠ x → adjW S x y := by
    intro y hy hne
    rcases hx with hxa | hxb | hxc <;> rcases hy with hya | hyb | hyc
    · exact absurd (hya.trans hxa.symm) hne
    · rw [hxa, hyb]
      exact (hadj_iff a b).mpr (Or.inl ⟨rfl, rfl⟩)
    · rw [hxa, hyc]
      exact (hadj_iff a c).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · rw [hxb, hya]
      exact (hadj_iff b a).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd (hyb.trans hxb.symm) hne
    · rw [hxb, hyc]
      exact (hadj_iff b c).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · rw [hxc, hya]
      exact (hadj_iff c a).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · rw [hxc, hyb]
      exact (hadj_iff c b).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · exact absurd (hyc.trans hxc.symm) hne
  have hsub : (X S).filter (fun z => x.1 + z ∈ X S) ⊆
      ({a.1, b.1, c.1} : Finset ℕ) \ {x.1} := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzX, hxz⟩ := hz
    have hzx : z ≠ x.1 := by
      intro h
      apply hno x
      show 2 * x.1 ∈ X S
      have h2 : 2 * x.1 = x.1 + z := by rw [h]; omega
      rw [h2]
      exact hxz
    have hzV : z ∈ V S :=
      (mem_V_of_edge S hxX hzX (fun hh => hzx hh.symm) hxz).2
    have hzcov := hcov ⟨z, hzV⟩
    rw [Finset.mem_sdiff]
    constructor
    · rcases hzcov with h | h | h
      · have hv : z = a.1 := congrArg Subtype.val h
        rw [hv]; simp
      · have hv : z = b.1 := congrArg Subtype.val h
        rw [hv]; simp
      · have hv : z = c.1 := congrArg Subtype.val h
        rw [hv]; simp
    · rw [Finset.mem_singleton]
      exact hzx
  have hsup : ({a.1, b.1, c.1} : Finset ℕ) \ {x.1} ⊆
      (X S).filter (fun z => x.1 + z ∈ X S) := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    obtain ⟨hzT, hznotx⟩ := hz
    rw [Finset.mem_singleton] at hznotx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
    have hzV : z ∈ V S := by
      rcases hzT with h | h | h
      · rw [h]; exact a.2
      · rw [h]; exact b.2
      · rw [h]; exact c.2
    have hzx : z ≠ x.1 := hznotx
    have hzcov : (⟨z, hzV⟩ : GV S) = a ∨ (⟨z, hzV⟩ : GV S) = b ∨
        (⟨z, hzV⟩ : GV S) = c := by
      rcases hzT with h | h | h
      · left; exact Subtype.ext h
      · right; left; exact Subtype.ext h
      · right; right; exact Subtype.ext h
    have hadj : adjW S x ⟨z, hzV⟩ :=
      hadj_of_ne ⟨z, hzV⟩ hzcov (fun h => hzx (by simpa using congrArg Subtype.val h))
    rw [Finset.mem_filter]
    exact ⟨((mem_V S).mp hzV).1, hadj.2⟩
  have hfilter := Finset.Subset.antisymm hsub hsup
  unfold degS
  rw [hfilter]
  rcases hx with hxa | hxb | hxc
  · rw [hxa]
    have hset : ({a.1, b.1, c.1} : Finset ℕ) \ {a.1} = {b.1, c.1} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, hne⟩
        rcases h with h | h | h
        · exact absurd h (by simpa using hne)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩
    rw [hset, Finset.card_pair hbc]
  · rw [hxb]
    have hset : ({a.1, b.1, c.1} : Finset ℕ) \ {b.1} = {a.1, c.1} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, hne⟩
        rcases h with h | h | h
        · exact Or.inl h
        · exact absurd h (by simpa using hne)
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hab⟩
        · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩
    rw [hset, Finset.card_pair hac]
  · rw [hxc]
    have hset : ({a.1, b.1, c.1} : Finset ℕ) \ {c.1} = {a.1, b.1} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, hne⟩
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (by simpa using hne)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hac⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc⟩
    rw [hset, Finset.card_pair hab]

/-- Uniqueness of Apéry elements in a residue class modulo `m`. -/
lemma eq_of_mem_apery_modEq {y z : ℕ} (hy : y ∈ S.apery) (hz : z ∈ S.apery)
    (h : y % S.mult = z % S.mult) : y = z := by
  have h1 := S.eq_aperyRep_of_mem_apery hy
  have h2 := S.eq_aperyRep_of_mem_apery hz
  have hfin : (⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩ : Fin S.mult) =
      ⟨z % S.mult, Nat.mod_lt z S.mult_pos⟩ := Fin.ext h
  rw [h1, h2, hfin]

/-! ## The seven classification cases: exact invariants -/

/-- Case 1: a single loop at `c`. -/
lemma case_T1 (c : GV S) (hsingle : ∀ x : GV S, x = c)
    (hlc : loopW S c) (hnoadj : ∀ x y : GV S, ¬ adjW S x y) :
    (XD S).card = 1 ∧ ((V S) ∩ XD S).card = 0 ∧ 2 ≤ S.embeddingDim ∧ 1 ≤ vmG S := by
  have hVeq : V S = {c.1} := V_eq_singleton S hsingle
  have hVcard : (V S).card = 1 := card_V_eq_singleton S hsingle
  have hmemV : ∀ x : ℕ, x ∈ V S → x = c.1 := fun x hx =>
    eq_val_of_mem_V_of_single S hsingle hx
  have hcX : c.1 ∈ X S := GV_mem_X S c
  have hcpos : 0 < c.1 := GV_pos S c
  have hXD : XD S = {2 * c.1} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, _⟩ := exists_vertex_edge_of_mem_XD S hw
      have hx : x = c.1 := hmemV x hxV
      have hy : y = c.1 := hmemV y hyV
      rw [Finset.mem_singleton]
      omega
    · intro hw
      rw [Finset.mem_singleton] at hw
      rw [hw, two_mul]
      have h2 : c.1 + c.1 ∈ X S := by rw [← two_mul]; exact hlc
      exact weight_mem_XD S hcX hcX h2
  have hd : (XD S).card = 1 := by rw [hXD]; simp
  have hempty : (V S) ∩ XD S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    rw [hXD, Finset.mem_singleton] at hwD
    have hwv : w = c.1 := hmemV w hwV
    omega
  have hinter : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
  have he : 2 ≤ S.embeddingDim := by
    have h := card_V_add_one_le_embeddingDim_add_inter_V S
    rw [hVcard, hinter] at h
    omega
  have hvm1 : 1 ≤ vmG S := vm_ge_one_of_loop S c hlc
  exact ⟨hd, hinter, he, hvm1⟩

/-- Case 2: a single true edge `{a,b}`. -/
lemma case_T2 (a b : GV S) (hne : a ≠ b)
    (hcov : ∀ x : GV S, x = a ∨ x = b) (hadj : adjW S a b)
    (hnoloop : ∀ x : GV S, ¬ loopW S x) :
    (XD S).card = 1 ∧ ((V S) ∩ XD S).card = 0 ∧ 3 ≤ S.embeddingDim ∧ 2 ≤ vmG S := by
  have hapos : 0 < a.1 := GV_pos S a
  have hbpos : 0 < b.1 := GV_pos S b
  have hXD : XD S = {a.1 + b.1} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, hcase⟩ := exists_vertex_edge_of_mem_XD S hw
      rw [Finset.mem_singleton]
      rcases hcase with hEq | hEdge
      · exfalso
        have hloop : loopW S ⟨x, hxV⟩ := by
          show 2 * x ∈ X S
          rw [show 2 * x = x + y by omega, hxy]
          exact ((mem_XD S).mp hw).1
        exact hnoloop ⟨x, hxV⟩ hloop
      · have hx : x = a.1 ∨ x = b.1 := by
          rcases hcov ⟨x, hxV⟩ with h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (congrArg Subtype.val h)
        have hy : y = a.1 ∨ y = b.1 := by
          rcases hcov ⟨y, hyV⟩ with h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (congrArg Subtype.val h)
        have hxyne : x ≠ y := hEdge.2.2.1
        rcases hx with hx' | hx' <;> rcases hy with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxyne
        · omega
        · omega
        · exact absurd (hx'.trans hy'.symm) hxyne
    · intro hw
      rw [Finset.mem_singleton] at hw
      rw [hw]
      exact weight_mem_XD S (GV_mem_X S a) (GV_mem_X S b) hadj.2
  have hd : (XD S).card = 1 := by rw [hXD]; simp
  have hVeq : V S = {a.1, b.1} := V_eq_pair S hcov
  have hempty : (V S) ∩ XD S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    rw [hXD, Finset.mem_singleton] at hwD
    rw [hVeq] at hwV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV
    rcases hwV with h | h <;> rw [h] at hwD <;> omega
  have hinter : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
  have he : 3 ≤ S.embeddingDim := by
    have h := card_V_add_one_le_embeddingDim_add_inter_V S
    rw [card_V_eq_pair S hne hcov, hinter] at h
    omega
  have hvm2 : 2 ≤ vmG S := vm_ge_two_of_adj S a b hne hadj
  exact ⟨hd, hinter, he, hvm2⟩

/-- Case 3: a looped star with centre `c` and nonempty leaf set `L`. -/
lemma case_T3 (c : GV S) (L : Finset (GV S)) (hcL : c ∉ L) (hLne : L.Nonempty)
    (hcov : ∀ x : GV S, x = c ∨ x ∈ L) (hlc : loopW S c)
    (hloop_only : ∀ x : GV S, x ≠ c → ¬ loopW S x)
    (hadj_iff : ∀ x y : GV S, adjW S x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L)) :
    (XD S).card = L.card + 1 ∧ (V S).card = L.card + 1 ∧
    ((V S) ∩ XD S ⊆ {2 * c.1}) ∧ 2 ≤ vmG S ∧ vmG S ≤ 2 := by
  have hcX : c.1 ∈ X S := GV_mem_X S c
  have hVcard : (V S).card = L.card + 1 := by
    have huniv : (Finset.univ : Finset (GV S)) = insert c L := by
      ext x
      constructor
      · intro _
        exact Finset.mem_insert.mpr (hcov x)
      · intro _
        exact Finset.mem_univ x
    have hcard : Fintype.card (GV S) = L.card + 1 := by
      rw [← Finset.card_univ, huniv]
      exact Finset.card_insert_of_notMem hcL
    rw [← Fintype.card_coe (V S)]
    exact hcard
  have hXD : XD S = insert (2 * c.1) (L.image (fun y : GV S => c.1 + y.1)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, hcase⟩ := exists_vertex_edge_of_mem_XD S hw
      rw [Finset.mem_insert]
      rcases hcase with hEq | hEdge
      · left
        have hxval : x = c.1 := by
          have hloop : loopW S ⟨x, hxV⟩ := by
            show 2 * x ∈ X S
            rw [show 2 * x = x + y by omega, hxy]
            exact ((mem_XD S).mp hw).1
          have hxc : (⟨x, hxV⟩ : GV S) = c := by
            by_contra hne
            exact hloop_only ⟨x, hxV⟩ hne hloop
          exact congrArg Subtype.val hxc
        rw [← hxy, ← hxval]
        omega
      · have hadj' : adjW S ⟨x, hxV⟩ ⟨y, hyV⟩ :=
          ⟨hEdge.2.2.1, hEdge.2.2.2⟩
        rcases (hadj_iff ⟨x, hxV⟩ ⟨y, hyV⟩).mp hadj' with ⟨hxc, hyL⟩ | ⟨hyc, hxL⟩
        · right
          rw [Finset.mem_image]
          refine ⟨⟨y, hyV⟩, hyL, ?_⟩
          have hxval : x = c.1 := congrArg Subtype.val hxc
          rw [← hxy, hxval]
        · right
          rw [Finset.mem_image]
          refine ⟨⟨x, hxV⟩, hxL, ?_⟩
          have hyval : y = c.1 := congrArg Subtype.val hyc
          show c.1 + x = w
          rw [← hxy, hyval]
          omega
    · intro hw
      rw [Finset.mem_insert] at hw
      rcases hw with hw2 | hwim
      · rw [hw2, two_mul]
        have h2 : c.1 + c.1 ∈ X S := by rw [← two_mul]; exact hlc
        exact weight_mem_XD S hcX hcX h2
      · rw [Finset.mem_image] at hwim
        obtain ⟨y, hyL, hyeq⟩ := hwim
        rw [← hyeq]
        exact weight_mem_XD S hcX (GV_mem_X S y)
          ((hadj_iff c y).mpr (Or.inl ⟨rfl, hyL⟩)).2
  have hnotmem : 2 * c.1 ∉ L.image (fun y : GV S => c.1 + y.1) := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨y, hyL, hyeq⟩ := hm
    have hyval : y.1 = c.1 := by
      have hcpos : 0 < c.1 := GV_pos S c
      omega
    exact hcL ((Subtype.ext hyval) ▸ hyL)
  have himgcard : (L.image (fun y : GV S => c.1 + y.1)).card = L.card := by
    apply Finset.card_image_of_injective
    intro y1 y2 h
    simp only at h
    exact Subtype.ext (by omega)
  have hd : (XD S).card = L.card + 1 := by
    rw [hXD, Finset.card_insert_of_notMem hnotmem, himgcard]
  have hVinter_sub : (V S) ∩ XD S ⊆ {2 * c.1} := by
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    rw [Finset.mem_singleton]
    rcases hcov ⟨w, hwV⟩ with hwc | hwL
    · have hwval : w = c.1 := congrArg Subtype.val hwc
      have hwD' := hwD
      rw [hXD, Finset.mem_insert] at hwD'
      rcases hwD' with h2 | him
      · exact h2
      · rw [Finset.mem_image] at him
        obtain ⟨y, hyL, hyeq⟩ := him
        have hypos : 0 < y.1 := GV_pos S y
        omega
    · have hwD' := hwD
      rw [hXD, Finset.mem_insert] at hwD'
      rcases hwD' with h2 | him
      · exact h2
      · rw [Finset.mem_image] at him
        obtain ⟨y, hyL, hyeq⟩ := him
        have hwpos : 0 < w := X_pos S ((mem_V S).mp hwV).1
        by_cases hyw : y = (⟨w, hwV⟩ : GV S)
        · have hyval : y.1 = w := congrArg Subtype.val hyw
          exfalso
          have hcpos := GV_pos S c
          omega
        · exfalso
          have hdeg_y := leaf_deg_one S c L hcL hloop_only hadj_iff hyL
          have hdeg_w := leaf_deg_one S c L hcL hloop_only hadj_iff hwL
          have hne : y.1 ≠ w := fun h => hyw (Subtype.ext h)
          have hcS : c.1 ∈ S := GV_mem_S S c
          have hcpos : 0 < c.1 := GV_pos S c
          have heq : w = y.1 + c.1 := by omega
          have hlt := degS_lt_of_add S (u := y.1) (v := w) (w := c.1)
            y.2 hwV hne hcS hcpos heq
          rw [hdeg_y, hdeg_w] at hlt
          omega
  have hvm2 : 2 ≤ vmG S := by
    obtain ⟨y, hyL⟩ := hLne
    have hyc : c ≠ y := fun h => hcL (h ▸ hyL)
    exact vm_ge_two_of_adj S c y hyc ((hadj_iff c y).mpr (Or.inl ⟨rfl, hyL⟩))
  have hvmle2 : vmG S ≤ 2 := vm_le_two_of_looped_star S c L hloop_only hadj_iff
  exact ⟨hd, hVcard, hVinter_sub, hvm2, hvmle2⟩

/-- Case 4: a loopless star with centre `c` and nonempty leaf set `L`. -/
lemma case_T4 (c : GV S) (L : Finset (GV S)) (hcL : c ∉ L) (hLne : L.Nonempty)
    (hcov : ∀ x : GV S, x = c ∨ x ∈ L)
    (hno : ∀ x : GV S, ¬ loopW S x)
    (hadj_iff : ∀ x y : GV S, adjW S x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L)) :
    (XD S).card = L.card ∧ (V S).card = L.card + 1 ∧
    ((V S) ∩ XD S = ∅) ∧ 2 ≤ vmG S := by
  have hcX : c.1 ∈ X S := GV_mem_X S c
  have hVcard : (V S).card = L.card + 1 := by
    have huniv : (Finset.univ : Finset (GV S)) = insert c L := by
      ext x
      constructor
      · intro _
        exact Finset.mem_insert.mpr (hcov x)
      · intro _
        exact Finset.mem_univ x
    have hcard : Fintype.card (GV S) = L.card + 1 := by
      rw [← Finset.card_univ, huniv]
      exact Finset.card_insert_of_notMem hcL
    rw [← Fintype.card_coe (V S)]
    exact hcard
  have hXD : XD S = L.image (fun y : GV S => c.1 + y.1) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, hcase⟩ := exists_vertex_edge_of_mem_XD S hw
      rcases hcase with hEq | hEdge
      · exfalso
        have hloop : loopW S ⟨x, hxV⟩ := by
          show 2 * x ∈ X S
          rw [show 2 * x = x + y by omega, hxy]
          exact ((mem_XD S).mp hw).1
        exact hno ⟨x, hxV⟩ hloop
      · have hadj' : adjW S ⟨x, hxV⟩ ⟨y, hyV⟩ :=
          ⟨hEdge.2.2.1, hEdge.2.2.2⟩
        rcases (hadj_iff ⟨x, hxV⟩ ⟨y, hyV⟩).mp hadj' with ⟨hxc, hyL⟩ | ⟨hyc, hxL⟩
        · rw [Finset.mem_image]
          refine ⟨⟨y, hyV⟩, hyL, ?_⟩
          have hxval : x = c.1 := congrArg Subtype.val hxc
          rw [← hxy, hxval]
        · rw [Finset.mem_image]
          refine ⟨⟨x, hxV⟩, hxL, ?_⟩
          have hyval : y = c.1 := congrArg Subtype.val hyc
          show c.1 + x = w
          rw [← hxy, hyval]
          omega
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨y, hyL, hyeq⟩ := hw
      rw [← hyeq]
      exact weight_mem_XD S hcX (GV_mem_X S y)
        ((hadj_iff c y).mpr (Or.inl ⟨rfl, hyL⟩)).2
  have himgcard : (L.image (fun y : GV S => c.1 + y.1)).card = L.card := by
    apply Finset.card_image_of_injective
    intro y1 y2 h
    simp only at h
    exact Subtype.ext (by omega)
  have hd : (XD S).card = L.card := by
    rw [hXD, himgcard]
  have hloop_only : ∀ x : GV S, x ≠ c → ¬ loopW S x :=
    fun x _ hlx => hno x hlx
  have hempty : (V S) ∩ XD S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    rw [hXD, Finset.mem_image] at hwD
    obtain ⟨y, hyL, hyeq⟩ := hwD
    rcases hcov ⟨w, hwV⟩ with hwc | hwL
    · have hwval : w = c.1 := congrArg Subtype.val hwc
      have hypos : 0 < y.1 := GV_pos S y
      omega
    · have hwpos : 0 < w := X_pos S ((mem_V S).mp hwV).1
      by_cases hyw : y = (⟨w, hwV⟩ : GV S)
      · have hyval : y.1 = w := congrArg Subtype.val hyw
        have hcpos : 0 < c.1 := GV_pos S c
        omega
      · have hdeg_y := leaf_deg_one S c L hcL hloop_only hadj_iff hyL
        have hdeg_w := leaf_deg_one S c L hcL hloop_only hadj_iff hwL
        have hne : y.1 ≠ w := fun h => hyw (Subtype.ext h)
        have hcS : c.1 ∈ S := GV_mem_S S c
        have hcpos : 0 < c.1 := GV_pos S c
        have heq : w = y.1 + c.1 := by omega
        have hlt := degS_lt_of_add S (u := y.1) (v := w) (w := c.1)
          y.2 hwV hne hcS hcpos heq
        rw [hdeg_y, hdeg_w] at hlt
        omega
  have hvm2 : 2 ≤ vmG S := by
    obtain ⟨y, hyL⟩ := hLne
    have hyc : c ≠ y := fun h => hcL (h ▸ hyL)
    exact vm_ge_two_of_adj S c y hyc ((hadj_iff c y).mpr (Or.inl ⟨rfl, hyL⟩))
  exact ⟨hd, hVcard, hempty, hvm2⟩

/-- Arithmetic helper: `e ≥ 3`, `v ≥ 2`, `e v = 6` forces `e = 3`, `v = 2`. -/
lemma mul_eq_six_of_ge {e v : ℕ} (he : 3 ≤ e) (hv : 2 ≤ v) (h : e * v = 6) :
    e = 3 ∧ v = 2 := by
  have hepos : 0 < e := by omega
  have hle : e * v ≤ e * 2 := by
    have : 6 ≤ e * 2 := by omega
    omega
  have hvle : v ≤ 2 := Nat.le_of_mul_le_mul_left hle hepos
  have hv2 : v = 2 := by omega
  rw [hv2] at h
  have he3 : e = 3 := by omega
  exact ⟨he3, hv2⟩

/-- Case 5: a triangle on `a, b, c`. -/
lemma case_T5 (a b c : GV S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ x : GV S, x = a ∨ x = b ∨ x = c)
    (hno : ∀ x : GV S, ¬ loopW S x)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = b ∧ y = c) ∨ (x = c ∧ y = b)) :
    (XD S).card = 3 ∧ (V S).card = 3 ∧ ((V S) ∩ XD S = ∅) ∧ 2 ≤ vmG S := by
  have habv : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hacv : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  have hbcv : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
  have hapos : 0 < a.1 := GV_pos S a
  have hbpos : 0 < b.1 := GV_pos S b
  have hcpos : 0 < c.1 := GV_pos S c
  have hXD : XD S = {a.1 + b.1, a.1 + c.1, b.1 + c.1} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, hcase⟩ := exists_vertex_edge_of_mem_XD S hw
      rcases hcase with hEq | hEdge
      · exfalso
        have hloop : loopW S ⟨x, hxV⟩ := by
          show 2 * x ∈ X S
          rw [show 2 * x = x + y by omega, hxy]
          exact ((mem_XD S).mp hw).1
        exact hno ⟨x, hxV⟩ hloop
      · have hadj' : adjW S ⟨x, hxV⟩ ⟨y, hyV⟩ := ⟨hEdge.2.2.1, hEdge.2.2.2⟩
        have hxcv := hcov ⟨x, hxV⟩
        have hycv := hcov ⟨y, hyV⟩
        have hxval : x = a.1 ∨ x = b.1 ∨ x = c.1 := by
          rcases hxcv with h | h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (Or.inl (congrArg Subtype.val h))
          · exact Or.inr (Or.inr (congrArg Subtype.val h))
        have hyval : y = a.1 ∨ y = b.1 ∨ y = c.1 := by
          rcases hycv with h | h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (Or.inl (congrArg Subtype.val h))
          · exact Or.inr (Or.inr (congrArg Subtype.val h))
        have hxyne : x ≠ y := hEdge.2.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hxval with hx' | hx' | hx' <;> rcases hyval with hy' | hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxyne
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact absurd (hx'.trans hy'.symm) hxyne
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
        · exact absurd (hx'.trans hy'.symm) hxyne
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw' | hw' | hw'
      · rw [hw']
        exact weight_mem_XD S (GV_mem_X S a) (GV_mem_X S b)
          ((hadj_iff a b).mpr (Or.inl ⟨rfl, rfl⟩)).2
      · rw [hw']
        exact weight_mem_XD S (GV_mem_X S a) (GV_mem_X S c)
          ((hadj_iff a c).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).2
      · rw [hw']
        exact weight_mem_XD S (GV_mem_X S b) (GV_mem_X S c)
          ((hadj_iff b c).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).2
  have hd : (XD S).card = 3 := by
    rw [hXD]
    have h1 : a.1 + b.1 ≠ a.1 + c.1 := by omega
    have h2 : a.1 + b.1 ≠ b.1 + c.1 := by omega
    have h3 : a.1 + c.1 ≠ b.1 + c.1 := by omega
    have hnotmem : a.1 + b.1 ∉ ({a.1 + c.1, b.1 + c.1} : Finset ℕ) := by
      simp [h1, h2, hbc]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair h3]
  have hVcard : (V S).card = 3 := card_V_eq_triple S hab hac hbc hcov
  have hdega : degS S a.1 = 2 :=
    triangle_deg_two_any S a b c habv hacv hbcv hno hcov hadj_iff (Or.inl rfl)
  have hdegb : degS S b.1 = 2 :=
    triangle_deg_two_any S a b c habv hacv hbcv hno hcov hadj_iff (Or.inr (Or.inl rfl))
  have hdegc : degS S c.1 = 2 :=
    triangle_deg_two_any S a b c habv hacv hbcv hno hcov hadj_iff (Or.inr (Or.inr rfl))
  have hempty : (V S) ∩ XD S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    have hwVmem : w ∈ V S := hwV
    rw [V_eq_triple S hcov] at hwV
    rw [hXD] at hwD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV hwD
    rcases hwV with h | h | h <;> rw [h] at hwD hwVmem <;>
      rcases hwD with hd1 | hd1 | hd1
    · omega
    · omega
    · -- a = b + c
      have hlt := degS_lt_of_add S (u := b.1) (v := a.1) (w := c.1)
        b.2 hwVmem (fun hh => habv hh.symm) (GV_mem_S S c) hcpos (by omega)
      rw [hdegb, hdega] at hlt
      omega
    · omega
    · -- b = a + c
      have hlt := degS_lt_of_add S (u := a.1) (v := b.1) (w := c.1)
        a.2 hwVmem habv (GV_mem_S S c) hcpos (by omega)
      rw [hdega, hdegb] at hlt
      omega
    · omega
    · -- c = a + b
      have hlt := degS_lt_of_add S (u := a.1) (v := c.1) (w := b.1)
        a.2 hwVmem hacv (GV_mem_S S b) hbpos (by omega)
      rw [hdega, hdegc] at hlt
      omega
    · omega
    · omega
  have hvm2 : 2 ≤ vmG S :=
    vm_ge_two_of_adj S a b hab ((hadj_iff a b).mpr (Or.inl ⟨rfl, rfl⟩))
  exact ⟨hd, hVcard, hempty, hvm2⟩

/-- Case 6: two loops on `c, a` with no true edge. -/
lemma case_T6 (c a : GV S) (hca : c ≠ a)
    (hcov : ∀ x : GV S, x = c ∨ x = a) (hlc : loopW S c) (hla : loopW S a)
    (hnoadj : ∀ x y : GV S, ¬ adjW S x y) :
    (XD S).card = 2 ∧ (V S).card = 2 ∧ ((V S) ∩ XD S = ∅) ∧ 2 ≤ vmG S := by
  have hcpos : 0 < c.1 := GV_pos S c
  have hapos : 0 < a.1 := GV_pos S a
  have hcav : c.1 ≠ a.1 := fun h => hca (Subtype.ext h)
  have hXD : XD S = {2 * c.1, 2 * a.1} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, hcase⟩ := exists_vertex_edge_of_mem_XD S hw
      rcases hcase with hEq | hEdge
      · rcases hcov ⟨x, hxV⟩ with h | h
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          have hxval : x = c.1 := congrArg Subtype.val h
          rw [← hxy]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          have hxval : x = a.1 := congrArg Subtype.val h
          rw [← hxy]
          omega
      · exfalso
        exact hnoadj ⟨x, hxV⟩ ⟨y, hyV⟩ ⟨hEdge.2.2.1, hEdge.2.2.2⟩
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw' | hw'
      · rw [hw', two_mul]
        have h2 : c.1 + c.1 ∈ X S := by rw [← two_mul]; exact hlc
        exact weight_mem_XD S (GV_mem_X S c) (GV_mem_X S c) h2
      · rw [hw', two_mul]
        have h2 : a.1 + a.1 ∈ X S := by rw [← two_mul]; exact hla
        exact weight_mem_XD S (GV_mem_X S a) (GV_mem_X S a) h2
  have hd : (XD S).card = 2 := by
    rw [hXD, Finset.card_pair]
    omega
  have hVcard : (V S).card = 2 := card_V_eq_pair S hca hcov
  have hdeg := two_loops_deg_one S c a hcov hnoadj
  have hempty : (V S) ∩ XD S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    have hwVmem : w ∈ V S := hwV
    rw [V_eq_pair S hcov] at hwV
    rw [hXD] at hwD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV hwD
    rcases hwV with h | h <;> rw [h] at hwD hwVmem <;>
      rcases hwD with hd1 | hd1
    · omega
    · have hlt := degS_lt_of_add S (u := a.1) (v := c.1) (w := a.1)
        a.2 hwVmem (fun hh => hcav hh.symm) (GV_mem_S S a) hapos (by omega)
      rw [hdeg.1, hdeg.2] at hlt
      omega
    · have hlt := degS_lt_of_add S (u := c.1) (v := a.1) (w := c.1)
        c.2 hwVmem hcav (GV_mem_S S c) hcpos (by omega)
      rw [hdeg.1, hdeg.2] at hlt
      omega
    · omega
  have hvm2 : 2 ≤ vmG S := vm_ge_two_of_two_loops S c a hca hlc hla
  exact ⟨hd, hVcard, hempty, hvm2⟩

/-- Case 7: two loops on `c, a` together with the edge `{c,a}`. -/
lemma case_T7 (c a : GV S) (hca : c ≠ a)
    (hcov : ∀ x : GV S, x = c ∨ x = a) (hlc : loopW S c) (hla : loopW S a)
    (hadj_iff : ∀ x y : GV S,
      adjW S x y ↔ (x = c ∧ y = a) ∨ (x = a ∧ y = c)) :
    (XD S).card = 3 ∧ (V S).card = 2 ∧ ((V S) ∩ XD S = ∅) ∧ 2 ≤ vmG S ∧
    S.embeddingDim * vmG S ≠ 2 * (XD S).card := by
  have hcpos : 0 < c.1 := GV_pos S c
  have hapos : 0 < a.1 := GV_pos S a
  have hcav : c.1 ≠ a.1 := fun h => hca (Subtype.ext h)
  have hXD : XD S = {2 * c.1, 2 * a.1, c.1 + a.1} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, hcase⟩ := exists_vertex_edge_of_mem_XD S hw
      rcases hcase with hEq | hEdge
      · rcases hcov ⟨x, hxV⟩ with h | h
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          have hxval : x = c.1 := congrArg Subtype.val h
          rw [← hxy]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left
          have hxval : x = a.1 := congrArg Subtype.val h
          rw [← hxy]
          omega
      · have hadj' : adjW S ⟨x, hxV⟩ ⟨y, hyV⟩ := ⟨hEdge.2.2.1, hEdge.2.2.2⟩
        rcases (hadj_iff ⟨x, hxV⟩ ⟨y, hyV⟩).mp hadj' with ⟨hxc, hya⟩ | ⟨hxa, hyc⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right
          have hxval : x = c.1 := congrArg Subtype.val hxc
          have hyval : y = a.1 := congrArg Subtype.val hya
          rw [← hxy, hxval, hyval]
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right
          have hxval : x = a.1 := congrArg Subtype.val hxa
          have hyval : y = c.1 := congrArg Subtype.val hyc
          rw [← hxy, hxval, hyval]
          omega
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw' | hw' | hw'
      · rw [hw', two_mul]
        have h2 : c.1 + c.1 ∈ X S := by rw [← two_mul]; exact hlc
        exact weight_mem_XD S (GV_mem_X S c) (GV_mem_X S c) h2
      · rw [hw', two_mul]
        have h2 : a.1 + a.1 ∈ X S := by rw [← two_mul]; exact hla
        exact weight_mem_XD S (GV_mem_X S a) (GV_mem_X S a) h2
      · rw [hw']
        exact weight_mem_XD S (GV_mem_X S c) (GV_mem_X S a)
          ((hadj_iff c a).mpr (Or.inl ⟨rfl, rfl⟩)).2
  have hd : (XD S).card = 3 := by
    rw [hXD]
    have h1 : 2 * c.1 ≠ 2 * a.1 := by omega
    have h2 : 2 * c.1 ≠ c.1 + a.1 := by omega
    have h3 : 2 * a.1 ≠ c.1 + a.1 := by omega
    have hnotmem : 2 * c.1 ∉ ({2 * a.1, c.1 + a.1} : Finset ℕ) := by
      simp [h2, h1]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair h3]
  have hVcard : (V S).card = 2 := card_V_eq_pair S hca hcov
  have hdeg := two_loops_edge_deg_two S c a hca hcov hlc hla hadj_iff
  have hempty : (V S) ∩ XD S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [Finset.mem_inter] at hw
    obtain ⟨hwV, hwD⟩ := hw
    have hwVmem : w ∈ V S := hwV
    rw [V_eq_pair S hcov] at hwV
    rw [hXD] at hwD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwV hwD
    rcases hwV with h | h <;> rw [h] at hwD hwVmem <;>
      rcases hwD with hd1 | hd1 | hd1
    · omega
    · have hlt := degS_lt_of_add S (u := a.1) (v := c.1) (w := a.1)
        a.2 hwVmem (fun hh => hcav hh.symm) (GV_mem_S S a) hapos (by omega)
      rw [hdeg.1, hdeg.2] at hlt
      omega
    · omega
    · have hlt := degS_lt_of_add S (u := c.1) (v := a.1) (w := c.1)
        c.2 hwVmem hcav (GV_mem_S S c) hcpos (by omega)
      rw [hdeg.1, hdeg.2] at hlt
      omega
    · omega
    · omega
  have hvm2 : 2 ≤ vmG S :=
    vm_ge_two_of_adj S c a hca ((hadj_iff c a).mpr (Or.inl ⟨rfl, rfl⟩))
  have he3 : 3 ≤ S.embeddingDim := by
    have h := card_V_add_one_le_embeddingDim_add_inter_V S
    have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
    rw [hVcard, hcardI] at h
    omega
  have hne : S.embeddingDim * vmG S ≠ 2 * (XD S).card := by
    intro heq
    have h6 : S.embeddingDim * vmG S = 6 := by rw [heq, hd]
    obtain ⟨he3v, hv2⟩ := mul_eq_six_of_ge he3 hvm2 h6
    have hm6 : S.mult = 6 := by
      have hm := mult_eq_embeddingDim_add_XD S
      rw [he3v, hd] at hm
      omega
    have hXcard : (X S).card = 5 := by rw [X_card_graph, hm6]
    have hunion_sub : V S ∪ XD S ⊆ X S :=
      Finset.union_subset (V_subset_X S) (XD_subset_X S)
    have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
    have hcardU : (V S ∪ XD S).card = 5 := by
      have h := Finset.card_union_add_card_inter (V S) (XD S)
      rw [hVcard, hd, hcardI] at h
      omega
    have hXeq : X S = V S ∪ XD S := by
      have h := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
      exact h.symm
    -- Some nonzero Apéry element has residue 3 modulo 6.
    let r3 : Fin S.mult := ⟨3, by omega⟩
    obtain ⟨x, hx, -⟩ := S.apery_one_per_residue r3
    have hxmod : x % S.mult = 3 := hx.2
    have hxX : x ∈ X S := by
      refine (mem_X S).mpr ⟨hx.1, ?_⟩
      intro h0
      rw [h0] at hxmod
      simp at hxmod
    have hxmod6 : x % 6 = 3 := by rw [← hm6]; exact hxmod
    have hxunion : x ∈ V S ∪ XD S := by rw [← hXeq]; exact hxX
    rw [Finset.mem_union] at hxunion
    have hres3 : c.1 % 6 = 3 ∨ a.1 % 6 = 3 ∨ (2 * c.1) % 6 = 3 ∨
        (2 * a.1) % 6 = 3 ∨ (c.1 + a.1) % 6 = 3 := by
      rcases hxunion with hxV | hxD
      · rw [V_eq_pair S hcov] at hxV
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxV
        rcases hxV with h | h
        · left; rw [← hxmod6, h]
        · right; left; rw [← hxmod6, h]
      · rw [hXD] at hxD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
        rcases hxD with h | h | h
        · right; right; left; rw [← hxmod6, h]
        · right; right; right; left; rw [← hxmod6, h]
        · right; right; right; right; rw [← hxmod6, h]
    have hcap : c.1 ∈ S.apery := X_mem_apery S (GV_mem_X S c)
    have haap : a.1 ∈ S.apery := X_mem_apery S (GV_mem_X S a)
    have hc2ap : (2 * c.1) ∈ S.apery := X_mem_apery S hlc
    have ha2ap : (2 * a.1) ∈ S.apery := X_mem_apery S hla
    have hzero : (0 : ℕ) ∈ S.apery := (S.mem_apery).mpr S.isApery_zero
    have hc6ne0 : c.1 % 6 ≠ 0 := by
      intro h
      have hmodS : c.1 % S.mult = (0 : ℕ) % S.mult := by
        rw [hm6]; simp [h]
      have hceq := eq_of_mem_apery_modEq S hcap hzero hmodS
      omega
    have ha6ne0 : a.1 % 6 ≠ 0 := by
      intro h
      have hmodS : a.1 % S.mult = (0 : ℕ) % S.mult := by
        rw [hm6]; simp [h]
      have haeq := eq_of_mem_apery_modEq S haap hzero hmodS
      omega
    have hc6ne3 : c.1 % 6 ≠ 3 := by
      intro h3
      have h2mod : (2 * c.1) % 6 = 0 := by
        rw [Nat.mul_mod, h3]
      have hmodS : (2 * c.1) % S.mult = (0 : ℕ) % S.mult := by
        rw [hm6]; simp [h2mod]
      have h2eq := eq_of_mem_apery_modEq S hc2ap hzero hmodS
      have hpos2 : 0 < 2 * c.1 := by omega
      omega
    have ha6ne3 : a.1 % 6 ≠ 3 := by
      intro h3
      have h2mod : (2 * a.1) % 6 = 0 := by
        rw [Nat.mul_mod, h3]
      have hmodS : (2 * a.1) % S.mult = (0 : ℕ) % S.mult := by
        rw [hm6]; simp [h2mod]
      have h2eq := eq_of_mem_apery_modEq S ha2ap hzero hmodS
      have hpos2 : 0 < 2 * a.1 := by omega
      omega
    have hc6lt : c.1 % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have ha6lt : a.1 % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hc_opts : c.1 % 6 = 1 ∨ c.1 % 6 = 2 ∨ c.1 % 6 = 4 ∨ c.1 % 6 = 5 := by omega
    have ha_opts : a.1 % 6 = 1 ∨ a.1 % 6 = 2 ∨ a.1 % 6 = 4 ∨ a.1 % 6 = 5 := by omega
    have huniq6 : ∀ u v : ℕ, u ∈ S.apery → v ∈ S.apery → u % 6 = v % 6 → u = v := by
      intro u v hu hv h
      exact eq_of_mem_apery_modEq S hu hv (by rw [hm6]; exact h)
    have hmemXD2c : 2 * c.1 ∈ XD S := by rw [hXD]; simp
    have hmemXD2a : 2 * a.1 ∈ XD S := by rw [hXD]; simp
    rcases hc_opts with hc | hc | hc | hc <;> rcases ha_opts with ha | ha | ha | ha
    · omega
    · have hmod : (2 * c.1) % 6 = a.1 % 6 := by omega
      have heq' := huniq6 (2 * c.1) a.1 hc2ap haap hmod
      have hmem : a.1 ∈ V S ∩ XD S := Finset.mem_inter.mpr
        ⟨a.2, by rw [← heq']; exact hmemXD2c⟩
      rw [hempty] at hmem; simp at hmem
    · omega
    · omega
    · have hmod : (2 * a.1) % 6 = c.1 % 6 := by omega
      have heq' := huniq6 (2 * a.1) c.1 ha2ap hcap hmod
      have hmem : c.1 ∈ V S ∩ XD S := Finset.mem_inter.mpr
        ⟨c.2, by rw [← heq']; exact hmemXD2a⟩
      rw [hempty] at hmem; simp at hmem
    · exact absurd (Subtype.ext (huniq6 c.1 a.1 hcap haap (by omega))) hca
    · omega
    · omega
    · omega
    · omega
    · exact absurd (Subtype.ext (huniq6 c.1 a.1 hcap haap (by omega))) hca
    · have hmod : (2 * a.1) % 6 = c.1 % 6 := by omega
      have heq' := huniq6 (2 * a.1) c.1 ha2ap hcap hmod
      have hmem : c.1 ∈ V S ∩ XD S := Finset.mem_inter.mpr
        ⟨c.2, by rw [← heq']; exact hmemXD2a⟩
      rw [hempty] at hmem; simp at hmem
    · omega
    · omega
    · have hmod : (2 * c.1) % 6 = a.1 % 6 := by omega
      have heq' := huniq6 (2 * c.1) a.1 hc2ap haap hmod
      have hmem : a.1 ∈ V S ∩ XD S := Finset.mem_inter.mpr
        ⟨a.2, by rw [← heq']; exact hmemXD2c⟩
      rw [hempty] at hmem; simp at hmem
    · exact absurd (Subtype.ext (huniq6 c.1 a.1 hcap haap (by omega))) hca
  exact ⟨hd, hVcard, hempty, hvm2, hne⟩

/-! ## Inequality for `vmG ≤ 2` (`thm:vm-le2`) -/

theorem thm_vm_le2 (hvm : vmG S ≤ 2) :
    2 * (XD S).card ≤ S.embeddingDim * vmG S := by
  by_cases hVempty : V S = ∅
  · have hd0 : (XD S).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, _⟩ := exists_vertex_edge_of_mem_XD S hw
      have hx0 : x ∈ (∅ : Finset ℕ) := by rw [← hVempty]; exact hxV
      simp at hx0
    rw [hd0]
    simp
  · have hneV : (V S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
    obtain ⟨xve, hxve⟩ := hneV
    have hne : Nonempty (GV S) := ⟨⟨xve, hxve⟩⟩
    have hsym : ∀ x y : GV S, adjW S x y → adjW S y x := fun x y h => adjW_symm S h
    have hirr : ∀ x : GV S, ¬ adjW S x x := fun x => adjW_irrefl S x
    have hnoiso : ∀ x : GV S, loopW S x ∨ ∃ y : GV S, adjW S x y := by
      intro x
      rcases ((mem_V S).mp x.2).2 with h2 | ⟨y, hyX, hyne, hsum⟩
      · exact Or.inl h2
      · right
        have hyV : y ∈ V S :=
          (mem_V_of_edge S (GV_mem_X S x) hyX hyne.symm hsum).2
        refine ⟨⟨y, hyV⟩, ?_, ?_⟩
        · exact hyne.symm
        · exact hsum
    have hclass := loopy_classification (adj := adjW S) (loop := loopW S)
      hsym hirr hnoiso hne hvm
    rcases hclass with ⟨c, hsingle, hlc, hnoadj⟩ | ⟨a, b, hneab, hcov, hadj, hnoloop, hadjiff⟩ |
      ⟨c, L, hcL, hLne, hcov, hlc, hloop_only, hadjiff⟩ |
      ⟨c, L, hcL, hLne, hcov, hnoloop, hadjiff⟩ |
      ⟨a, b, c, hab, hac, hbc, hcov, hnoloop, hadjiff⟩ |
      ⟨c, a, hca, hcov, hlc, hla, hnoadj⟩ |
      ⟨c, a, hca, hcov, hlc, hla, hadjiff⟩
    · obtain ⟨hd, hinter, he, hv1⟩ := case_T1 S c hsingle hlc hnoadj
      rw [hd]
      have hprod := Nat.mul_le_mul he hv1
      omega
    · obtain ⟨hd, hinter, he, hv2⟩ := case_T2 S a b hneab hcov hadj hnoloop
      rw [hd]
      have hprod := Nat.mul_le_mul he hv2
      omega
    · obtain ⟨hd, hVcard, hsub, hv2, hvle2⟩ :=
        case_T3 S c L hcL hLne hcov hlc hloop_only hadjiff
      have hcardI : ((V S) ∩ XD S).card ≤ 1 := by
        have h := Finset.card_le_card hsub
        simpa using h
      have he : L.card + 1 ≤ S.embeddingDim := by
        have h := card_V_add_one_le_embeddingDim_add_inter_V S
        rw [hVcard] at h
        omega
      rw [hd]
      have hprod := Nat.mul_le_mul he hv2
      omega
    · obtain ⟨hd, hVcard, hempty, hv2⟩ := case_T4 S c L hcL hLne hcov hnoloop hadjiff
      have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
      have he : L.card + 2 ≤ S.embeddingDim := by
        have h := card_V_add_one_le_embeddingDim_add_inter_V S
        rw [hVcard, hcardI] at h
        omega
      rw [hd]
      have hprod := Nat.mul_le_mul he hv2
      omega
    · obtain ⟨hd, hVcard, hempty, hv2⟩ :=
        case_T5 S a b c hab hac hbc hcov hnoloop hadjiff
      have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
      have he : 4 ≤ S.embeddingDim := by
        have h := card_V_add_one_le_embeddingDim_add_inter_V S
        rw [hVcard, hcardI] at h
        omega
      rw [hd]
      have hprod := Nat.mul_le_mul he hv2
      omega
    · obtain ⟨hd, hVcard, hempty, hv2⟩ :=
        case_T6 S c a hca hcov hlc hla hnoadj
      have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
      have he : 3 ≤ S.embeddingDim := by
        have h := card_V_add_one_le_embeddingDim_add_inter_V S
        rw [hVcard, hcardI] at h
        omega
      rw [hd]
      have hprod := Nat.mul_le_mul he hv2
      omega
    · obtain ⟨hd, hVcard, hempty, hv2, hneeq⟩ :=
        case_T7 S c a hca hcov hlc hla hadjiff
      have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
      have he : 3 ≤ S.embeddingDim := by
        have h := card_V_add_one_le_embeddingDim_add_inter_V S
        rw [hVcard, hcardI] at h
        omega
      rw [hd]
      have hprod := Nat.mul_le_mul he hv2
      omega

theorem vm_le2_margin (hvm : vmG S ≤ 2) :
    2 * (XD S).card ≤ S.embeddingDim * vmG S := thm_vm_le2 S hvm

/-! ## Equality cases (`prop:vm-le2-equality`) -/

/-- The single-loop graph type of `G(S)`. -/
def IsSingleLoopType (S : NS) : Prop :=
  ∃ c : GV S, (∀ x : GV S, x = c) ∧ loopW S c ∧ (∀ x y : GV S, ¬ adjW S x y)

/-- The looped-star graph type of `G(S)` with centre `c`. -/
def IsLoopedStarType (S : NS) (c : GV S) : Prop :=
  ∃ L : Finset (GV S), c ∉ L ∧ L.Nonempty ∧
    (∀ x : GV S, x = c ∨ x ∈ L) ∧ loopW S c ∧
    (∀ x : GV S, x ≠ c → ¬ loopW S x) ∧
    (∀ x y : GV S, adjW S x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L))

lemma mul_eq_two_of_ge {e v : ℕ} (he : 2 ≤ e) (hv : 1 ≤ v) (h : e * v = 2) :
    e = 2 ∧ v = 1 := by
  have hvle : v ≤ 1 := by
    have hle : e * v ≤ e * 1 := by omega
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have hv1 : v = 1 := by omega
  rw [hv1] at h
  have he2 : e = 2 := by omega
  exact ⟨he2, hv1⟩

theorem prop_vm_le2_equality (hvm : vmG S ≤ 2) :
    S.embeddingDim * vmG S = 2 * (XD S).card ↔
      (XD S).card = 0 ∨
      (S.mult = 3 ∧ S.embeddingDim = 2 ∧ (XD S).card = 1 ∧ vmG S = 1 ∧
        IsSingleLoopType S) ∨
      (∃ c : GV S, IsLoopedStarType S c ∧ S.embeddingDim = (XD S).card ∧
        ((V S) ∩ XD S = {2 * c.1}) ∧ (V S ∪ XD S = X S)) := by
  constructor
  · intro heq
    by_cases hVempty : V S = ∅
    · -- d = 0
      left
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨x, hxV, y, hyV, hle, hxy, _⟩ := exists_vertex_edge_of_mem_XD S hw
      have hx0 : x ∈ (∅ : Finset ℕ) := by rw [← hVempty]; exact hxV
      simp at hx0
    · have hneV : (V S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
      obtain ⟨xve, hxve⟩ := hneV
      have hne : Nonempty (GV S) := ⟨⟨xve, hxve⟩⟩
      have hsym : ∀ x y : GV S, adjW S x y → adjW S y x := fun x y h => adjW_symm S h
      have hirr : ∀ x : GV S, ¬ adjW S x x := fun x => adjW_irrefl S x
      have hnoiso : ∀ x : GV S, loopW S x ∨ ∃ y : GV S, adjW S x y := by
        intro x
        rcases ((mem_V S).mp x.2).2 with h2 | ⟨y, hyX, hyne, hsum⟩
        · exact Or.inl h2
        · right
          have hyV : y ∈ V S :=
            (mem_V_of_edge S (GV_mem_X S x) hyX hyne.symm hsum).2
          refine ⟨⟨y, hyV⟩, ?_, ?_⟩
          · exact hyne.symm
          · exact hsum
      have hclass := loopy_classification (adj := adjW S) (loop := loopW S)
        hsym hirr hnoiso hne hvm
      rcases hclass with ⟨c, hsingle, hlc, hnoadj⟩ | ⟨a, b, hneab, hcov, hadj, hnoloop, hadjiff⟩ |
        ⟨c, L, hcL, hLne, hcov, hlc, hloop_only, hadjiff⟩ |
        ⟨c, L, hcL, hLne, hcov, hnoloop, hadjiff⟩ |
        ⟨a, b, c, hab, hac, hbc, hcov, hnoloop, hadjiff⟩ |
        ⟨c, a, hca, hcov, hlc, hla, hnoadj⟩ |
        ⟨c, a, hca, hcov, hlc, hla, hadjiff⟩
      · obtain ⟨hd, hinter, he, hv1⟩ := case_T1 S c hsingle hlc hnoadj
        obtain ⟨he2, hv2⟩ := mul_eq_two_of_ge he hv1 (by rw [heq, hd])
        have hm3 : S.mult = 3 := by
          have hm := mult_eq_embeddingDim_add_XD S
          rw [he2, hd] at hm
          omega
        refine Or.inr (Or.inl ⟨hm3, he2, hd, hv2, c, hsingle, hlc, hnoadj⟩)
      · obtain ⟨hd, hinter, he, hv2⟩ := case_T2 S a b hneab hcov hadj hnoloop
        have hprod := Nat.mul_le_mul he hv2
        omega
      · obtain ⟨hd, hVcard, hsub, hv2, hvle2⟩ :=
          case_T3 S c L hcL hLne hcov hlc hloop_only hadjiff
        have hcardI_le : ((V S) ∩ XD S).card ≤ 1 := by
          have h := Finset.card_le_card hsub
          simpa using h
        have he : L.card + 1 ≤ S.embeddingDim := by
          have h := card_V_add_one_le_embeddingDim_add_inter_V S
          rw [hVcard] at h
          omega
        have heq' : S.embeddingDim * vmG S = 2 * (L.card + 1) := by rw [heq, hd]
        have hd_eq_e : L.card + 1 = S.embeddingDim := by
          have h1 : 2 * (L.card + 1) ≤ 2 * S.embeddingDim := Nat.mul_le_mul_left 2 he
          have h2 : 2 * S.embeddingDim ≤ 2 * (L.card + 1) := by
            rw [← heq']
            have := Nat.mul_le_mul_left S.embeddingDim hv2
            omega
          omega
        have hLet : S.embeddingDim = (XD S).card := by rw [hd]; omega
        have hinter_pos : 0 < ((V S) ∩ XD S).card := by
          have h := card_V_add_one_le_embeddingDim_add_inter_V S
          rw [hVcard] at h
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
        have hw2c : w = 2 * c.1 := by
          have := hsub hw
          simpa using this
        have hinter_eq : (V S) ∩ XD S = {2 * c.1} := by
          ext z
          constructor
          · intro hz
            have := hsub hz
            simpa using this
          · intro hz
            rw [Finset.mem_singleton] at hz
            rw [hz, ← hw2c]
            exact hw
        have hunion_eq : V S ∪ XD S = X S := by
          have hunion_sub : V S ∪ XD S ⊆ X S :=
            Finset.union_subset (V_subset_X S) (XD_subset_X S)
          have hcardU : (V S ∪ XD S).card = (X S).card := by
            have h := Finset.card_union_add_card_inter (V S) (XD S)
            have hcardI : ((V S) ∩ XD S).card = 1 := by rw [hinter_eq]; simp
            rw [hVcard, hd, hcardI] at h
            rw [X_card_graph]
            have hm := mult_eq_embeddingDim_add_XD S
            rw [hLet, hd] at hm
            have hmpos : 0 < S.mult := S.mult_pos
            omega
          exact Finset.eq_of_subset_of_card_le hunion_sub (by omega)
        refine Or.inr (Or.inr ⟨c, ?_, hLet, hinter_eq, hunion_eq⟩)
        exact ⟨L, hcL, hLne, hcov, hlc, hloop_only, hadjiff⟩
      · obtain ⟨hd, hVcard, hempty, hv2⟩ := case_T4 S c L hcL hLne hcov hnoloop hadjiff
        have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
        have he : L.card + 2 ≤ S.embeddingDim := by
          have h := card_V_add_one_le_embeddingDim_add_inter_V S
          rw [hVcard, hcardI] at h
          omega
        have hprod := Nat.mul_le_mul he hv2
        omega
      · obtain ⟨hd, hVcard, hempty, hv2⟩ :=
          case_T5 S a b c hab hac hbc hcov hnoloop hadjiff
        have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
        have he : 4 ≤ S.embeddingDim := by
          have h := card_V_add_one_le_embeddingDim_add_inter_V S
          rw [hVcard, hcardI] at h
          omega
        have hprod := Nat.mul_le_mul he hv2
        omega
      · obtain ⟨hd, hVcard, hempty, hv2⟩ :=
          case_T6 S c a hca hcov hlc hla hnoadj
        have hcardI : ((V S) ∩ XD S).card = 0 := by rw [hempty]; simp
        have he : 3 ≤ S.embeddingDim := by
          have h := card_V_add_one_le_embeddingDim_add_inter_V S
          rw [hVcard, hcardI] at h
          omega
        have hprod := Nat.mul_le_mul he hv2
        omega
      · obtain ⟨hd, hVcard, hempty, hv2, hneeq⟩ :=
          case_T7 S c a hca hcov hlc hla hadjiff
        exact absurd heq hneeq
  · rintro (hd0 | ⟨hm3, he2, hd1, hv1, c, hsingle, hlc, hnoadj⟩ |
      ⟨c, hstar, hed, hinter, hunion⟩)
    · have hvm0 : vmG S = 0 := by
        have hDempty : XD S = ∅ := Finset.card_eq_zero.mp hd0
        have hzero : (0 : ℕ) ≤ vmG S := Nat.zero_le _
        apply le_antisymm _ hzero
        apply vm_le_of_forall S
        intro N hN
        have hNempty : N = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          rcases hN.1 e he with ⟨heq, hloop⟩ | ⟨hlt, hadj⟩
          · have hsumX : e.1.1 + e.2.1 ∈ X S := by
              have h2 : 2 * e.1.1 = e.1.1 + e.2.1 := by rw [← heq]; omega
              rw [← h2]
              exact hloop
            have hmem : e.1.1 + e.2.1 ∈ XD S :=
              weight_mem_XD S (GV_mem_X S e.1) (GV_mem_X S e.2) hsumX
            rw [hDempty] at hmem
            simp at hmem
          · have hmem : e.1.1 + e.2.1 ∈ XD S :=
              weight_mem_XD S (GV_mem_X S e.1) (GV_mem_X S e.2) hadj.2
            rw [hDempty] at hmem
            simp at hmem
        rw [hNempty, Paper28Loopy.covered]
        simp
      rw [hvm0, hd0]
      simp
    · rw [he2, hv1, hd1]
    · obtain ⟨L, hcL, hLne, hcov, hlc, hloop_only, hadjiff⟩ := hstar
      obtain ⟨hd, hVcard, hsub, hv2, hvle2⟩ :=
        case_T3 S c L hcL hLne hcov hlc hloop_only hadjiff
      have hvm_eq : vmG S = 2 := le_antisymm hvle2 hv2
      rw [hed, hvm_eq]
      omega

/-! ## Bridge from the integral matching number to `W(S)` and `cor:vm-le2-wilf` -/

lemma Vfinset_eq_V (S : NS) : Vfinset S = V S := by
  ext x
  constructor
  · intro hx
    rw [mem_Vfinset] at hx
    obtain ⟨hxX, y, hyX, hsum⟩ := hx
    rw [mem_Xstar] at hxX hyX
    rw [mem_V]
    refine ⟨(mem_X S).mpr hxX, ?_⟩
    have hsumX : x + y ∈ X S :=
      (mem_X S).mpr ⟨hsum, by
        have hxpos : 0 < x := Nat.pos_of_ne_zero hxX.2
        have hypos : 0 < y := Nat.pos_of_ne_zero hyX.2
        omega⟩
    by_cases hxy : x = y
    · left
      subst hxy
      simpa [two_mul] using hsumX
    · exact Or.inr ⟨y, (mem_X S).mpr hyX, fun h => hxy h.symm, hsumX⟩
  · intro hx
    rw [mem_V] at hx
    obtain ⟨hxX, h2 | ⟨y, hyX, hne, hsumX⟩⟩ := hx
    · rw [mem_Vfinset]
      refine ⟨(mem_Xstar S).mpr ((mem_X S).mp hxX), x,
        (mem_Xstar S).mpr ((mem_X S).mp hxX), ?_⟩
      rw [show x + x = 2 * x by omega]
      exact X_mem_apery S h2
    · rw [mem_Vfinset]
      exact ⟨(mem_Xstar S).mpr ((mem_X S).mp hxX), y,
        (mem_Xstar S).mpr ((mem_X S).mp hyX), X_mem_apery S hsumX⟩

lemma levelOf_zero (S : NS) : levelOf S 0 = 0 := by
  unfold levelOf
  rw [Nat.zero_add]
  exact Nat.div_eq_of_lt S.rho_lt_mult

lemma depth_zero (S : NS) : depth S 0 = S.q := by
  unfold depth
  rw [levelOf_zero S, Nat.sub_zero]

lemma L_card_eq_q_add_tau_graph (S : NS) :
    S.L.card = S.q + ∑ x ∈ X S, depth S x := by
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).mpr S.isApery_zero
  have herase : S.apery = insert (0 : ℕ) (X S) := by
    unfold X
    exact (Finset.insert_erase h0).symm
  have h0not : (0 : ℕ) ∉ X S := by
    unfold X
    simp
  calc S.L.card = ∑ a ∈ S.apery, (S.q - levelOf S a) := card_L_eq_sum_apery_weights S
    _ = ∑ a ∈ S.apery, depth S a := rfl
    _ = ∑ a ∈ insert (0 : ℕ) (X S), depth S a := by rw [herase]
    _ = depth S 0 + ∑ x ∈ X S, depth S x := by rw [Finset.sum_insert h0not]
    _ = S.q + ∑ x ∈ X S, depth S x := by rw [depth_zero]

lemma W_eq_embeddingDim_tau_sub (hρ : S.rho = 0) :
    S.W = (S.embeddingDim : ℤ) * (∑ x ∈ X S, (depth S x : ℤ)) -
      (S.q : ℤ) * ((XD S).card : ℤ) := by
  have hc : S.conductor = S.q * S.mult := by
    have h := S.conductor_eq_q_mul_sub_rho
    rw [hρ] at h
    simpa using h
  have hm := mult_eq_embeddingDim_add_XD S
  have hL := L_card_eq_q_add_tau_graph S
  have hLcast : (S.L.card : ℤ) = (S.q : ℤ) + ((∑ x ∈ X S, depth S x : ℕ) : ℤ) := by
    exact_mod_cast hL
  have hmZ : (S.mult : ℤ) = (S.embeddingDim : ℤ) + ((XD S).card : ℤ) := by
    exact_mod_cast hm
  have hcZ : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast hc
  have hsumZ : ((∑ x ∈ X S, depth S x : ℕ) : ℤ) = ∑ x ∈ X S, (depth S x : ℤ) := by
    push_cast
    rfl
  unfold NS.W
  rw [hLcast, hcZ, hmZ, hsumZ]
  ring

/-- Canonical ordered pair of endpoint values of an oriented edge. -/
def pairOf (S : NS) (e : GV S × GV S) : ℕ × ℕ :=
  (min e.1.1 e.2.1, max e.1.1 e.2.1)

lemma pairOf_injOn {N : Finset (GV S × GV S)}
    (hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N) :
    ∀ e ∈ N, ∀ e' ∈ N, pairOf S e = pairOf S e' → e = e' := by
  intro e he e' he' hp
  by_contra hne
  have hdisj := hN.2 e he e' he' hne
  have h1 : min e.1.1 e.2.1 = min e'.1.1 e'.2.1 := by
    have := congrArg Prod.fst hp
    simpa [pairOf] using this
  have h2 : max e.1.1 e.2.1 = max e'.1.1 e'.2.1 := by
    have := congrArg Prod.snd hp
    simpa [pairOf] using this
  have hvals : e.1.1 = e'.1.1 ∨ e.1.1 = e'.2.1 ∨ e.2.1 = e'.1.1 ∨ e.2.1 = e'.2.1 := by
    rcases le_total e.1.1 e.2.1 with hle | hle <;>
      rcases le_total e'.1.1 e'.2.1 with hle' | hle'
    · rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      rw [min_eq_left hle'] at h1
      rw [max_eq_right hle'] at h2
      omega
    · rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      rw [min_eq_right hle'] at h1
      rw [max_eq_left hle'] at h2
      omega
    · rw [min_eq_right hle] at h1
      rw [max_eq_left hle] at h2
      rw [min_eq_left hle'] at h1
      rw [max_eq_right hle'] at h2
      omega
    · rw [min_eq_right hle] at h1
      rw [max_eq_left hle] at h2
      rw [min_eq_right hle'] at h1
      rw [max_eq_left hle'] at h2
      omega
  have he1 : e.1 ∈ Paper28Loopy.endpts e := by simp [Paper28Loopy.endpts]
  have he2 : e.2 ∈ Paper28Loopy.endpts e := by simp [Paper28Loopy.endpts]
  rcases hvals with h | h | h | h
  · have hsub : e.1 = e'.1 := Subtype.ext h
    have hmem : e.1 ∈ Paper28Loopy.endpts e' := by
      rw [hsub]; simp [Paper28Loopy.endpts]
    exact (Finset.disjoint_left.mp hdisj) he1 hmem
  · have hsub : e.1 = e'.2 := Subtype.ext h
    have hmem : e.1 ∈ Paper28Loopy.endpts e' := by
      rw [hsub]; simp [Paper28Loopy.endpts]
    exact (Finset.disjoint_left.mp hdisj) he1 hmem
  · have hsub : e.2 = e'.1 := Subtype.ext h
    have hmem : e.2 ∈ Paper28Loopy.endpts e' := by
      rw [hsub]; simp [Paper28Loopy.endpts]
    exact (Finset.disjoint_left.mp hdisj) he2 hmem
  · have hsub : e.2 = e'.2 := Subtype.ext h
    have hmem : e.2 ∈ Paper28Loopy.endpts e' := by
      rw [hsub]; simp [Paper28Loopy.endpts]
    exact (Finset.disjoint_left.mp hdisj) he2 hmem

lemma pairOf_mem_EdgeFinset {N : Finset (GV S × GV S)}
    (hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N)
    {e : GV S × GV S} (he : e ∈ N) : pairOf S e ∈ EdgeFinset S := by
  rw [mem_EdgeFinset]
  rcases hN.1 e he with ⟨heq, hloop⟩ | ⟨hlt, hadj⟩
  · have hpair : pairOf S e = (e.1.1, e.1.1) := by
      simp [pairOf, heq]
    rw [hpair]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mem_Xstar S).mpr ⟨X_mem_apery S (GV_mem_X S e.1), GV_ne_zero S e.1⟩
    · exact (mem_Xstar S).mpr ⟨X_mem_apery S (GV_mem_X S e.1), GV_ne_zero S e.1⟩
    · exact le_rfl
    · simpa [two_mul] using X_mem_apery S hloop
  · have hval_lt : e.1.1 < e.2.1 := hlt
    have hpair : pairOf S e = (e.1.1, e.2.1) := by
      simp [pairOf, min_eq_left (le_of_lt hval_lt), max_eq_right (le_of_lt hval_lt)]
    rw [hpair]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mem_Xstar S).mpr ⟨X_mem_apery S (GV_mem_X S e.1), GV_ne_zero S e.1⟩
    · exact (mem_Xstar S).mpr ⟨X_mem_apery S (GV_mem_X S e.2), GV_ne_zero S e.2⟩
    · exact le_of_lt hval_lt
    · exact X_mem_apery S hadj.2

/-- Indicator weights of the edge set of a loopy matching. -/
def matchingW (S : NS) (N : Finset (GV S × GV S)) : (ℕ × ℕ) → ℝ :=
  fun p => if p ∈ N.image (pairOf S) then 1 else 0

lemma matchingW_feasible {N : Finset (GV S × GV S)}
    (hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N) :
    Feasible S (matchingW S N) := by
  constructor
  · intro e he
    show 0 ≤ (if e ∈ N.image (pairOf S) then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro v hv
    have hvV : v ∈ V S := by
      rw [← Vfinset_eq_V S]; exact hv
    let D : Finset (ℕ × ℕ) := (EdgeFinset S).filter (fun e => v = e.1 ∨ v = e.2)
    let M : Finset (ℕ × ℕ) := N.image (pairOf S)
    have hsum : load S (matchingW S N) v =
        ((D.filter (fun p => p ∈ M)).card : ℝ) := by
      unfold load
      have hD : (EdgeFinset S).filter (fun e => v = e.1 ∨ v = e.2) = D := rfl
      rw [hD]
      have hload : ∑ e ∈ D, matchingW S N e =
          ∑ e ∈ D, (if e ∈ M then (1 : ℝ) else 0) := rfl
      rw [hload]
      have hcardf : ((D.filter (fun e => e ∈ M)).card : ℝ) =
          ∑ e ∈ D, (if e ∈ M then (1 : ℝ) else 0) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hcardf]
    have hcard : (D.filter (fun p => p ∈ M)).card ≤ 1 := by
      by_contra h
      have h2 : 1 < (D.filter (fun p => p ∈ M)).card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      rw [Finset.mem_filter] at hp hq
      obtain ⟨hpD, hpM⟩ := hp
      obtain ⟨hqD, hqM⟩ := hq
      rw [Finset.mem_image] at hpM hqM
      obtain ⟨ep, hepN, hepp⟩ := hpM
      obtain ⟨eq, heqN, heqq⟩ := hqM
      have hepne : ep ≠ eq := by
        intro h
        subst h
        exact hpq (hepp.symm.trans heqq)
      have hdisj := hN.2 ep hepN eq heqN hepne
      have hvp : v = p.1 ∨ v = p.2 := (Finset.mem_filter.mp hpD).2
      have hvq : v = q.1 ∨ v = q.2 := (Finset.mem_filter.mp hqD).2
      have endpoint_mem : ∀ (r : ℕ × ℕ) (er : GV S × GV S),
          pairOf S er = r → (v = r.1 ∨ v = r.2) →
          (⟨v, hvV⟩ : GV S) ∈ Paper28Loopy.endpts er := by
        intro r er her hvr
        have hr1 : r.1 = min er.1.1 er.2.1 := by rw [← her]; rfl
        have hr2 : r.2 = max er.1.1 er.2.1 := by rw [← her]; rfl
        have hv_eq : v = er.1.1 ∨ v = er.2.1 := by
          rcases hvr with h | h
          · rw [h]
            rcases le_total er.1.1 er.2.1 with hle | hle
            · left; rw [min_eq_left hle] at hr1; exact hr1
            · right; rw [min_eq_right hle] at hr1; exact hr1
          · rw [h]
            rcases le_total er.1.1 er.2.1 with hle | hle
            · right; rw [max_eq_right hle] at hr2; exact hr2
            · left; rw [max_eq_left hle] at hr2; exact hr2
        rcases hv_eq with h | h
        · have hsub : (⟨v, hvV⟩ : GV S) = er.1 := Subtype.ext h
          rw [hsub]; simp [Paper28Loopy.endpts]
        · have hsub : (⟨v, hvV⟩ : GV S) = er.2 := Subtype.ext h
          rw [hsub]; simp [Paper28Loopy.endpts]
      have hvin := endpoint_mem p ep hepp hvp
      have hvin2 := endpoint_mem q eq heqq hvq
      exact (Finset.disjoint_left.mp hdisj) hvin hvin2
    rw [hsum]
    exact_mod_cast hcard

lemma matching_obj_eq (hρ : S.rho = 0) {N : Finset (GV S × GV S)}
    (hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N) :
    obj S (matchingW S N) = ((S.q : ℝ) - 2) / 2 * (Paper28Loopy.covered N : ℝ) := by
  let M : Finset (ℕ × ℕ) := N.image (pairOf S)
  have hMsub : M ⊆ EdgeFinset S := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact pairOf_mem_EdgeFinset S hN he
  have hinj := pairOf_injOn S hN
  have hobj : obj S (matchingW S N) = ∑ e ∈ M, omega S e := by
    unfold obj matchingW
    have hMdef : (fun p : ℕ × ℕ => p ∈ N.image (pairOf S)) = (fun p => p ∈ M) := rfl
    calc ∑ e ∈ EdgeFinset S, omega S e * (if e ∈ N.image (pairOf S) then (1 : ℝ) else 0)
        = ∑ e ∈ EdgeFinset S, (if e ∈ M then omega S e else 0) := by
            apply Finset.sum_congr rfl
            intro e he
            by_cases h : e ∈ M
            · have h' : e ∈ N.image (pairOf S) := h
              rw [if_pos h, if_pos h']
              ring
            · have h' : ¬ e ∈ N.image (pairOf S) := h
              rw [if_neg h, if_neg h']
              ring
      _ = ∑ e ∈ (EdgeFinset S).filter (fun e => e ∈ M), omega S e := by
            rw [Finset.sum_filter]
      _ = ∑ e ∈ M, omega S e := by
            have hf : (EdgeFinset S).filter (fun e => e ∈ M) = M := by
              ext p; constructor
              · intro hp; exact (Finset.mem_filter.mp hp).2
              · intro hp; exact Finset.mem_filter.mpr ⟨hMsub hp, hp⟩
            rw [hf]
  have hsumM : ∑ e ∈ M, omega S e = ∑ e ∈ N, omega S (pairOf S e) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj x hx y hy hxy
  have hterm : ∀ e ∈ N, omega S (pairOf S e) =
      ((S.q : ℝ) - 2) / 2 * ((Paper28Loopy.endpts e).card : ℝ) := by
    intro e he
    have hmem := pairOf_mem_EdgeFinset S hN he
    rw [omega_eq_of_rho_zero S hρ _ hmem]
    rcases hN.1 e he with ⟨heq, hloop⟩ | ⟨hlt, hadj⟩
    · have hdiag : (pairOf S e).1 = (pairOf S e).2 := by simp [pairOf, heq]
      have hcard : (Paper28Loopy.endpts e).card = 1 := by
        have : Paper28Loopy.endpts e = {e.1} := by simp [Paper28Loopy.endpts, heq]
        rw [this, Finset.card_singleton]
      rw [if_pos hdiag, hcard]
      simp
    · have hdiag : ¬ (pairOf S e).1 = (pairOf S e).2 := by
        intro h
        have hvlt : e.1.1 < e.2.1 := hlt
        have hp : pairOf S e = (e.1.1, e.2.1) := by
          simp [pairOf, min_eq_left (le_of_lt hvlt), max_eq_right (le_of_lt hvlt)]
        rw [hp] at h
        exact absurd h (ne_of_lt hvlt)
      have hcard : (Paper28Loopy.endpts e).card = 2 := by
        have hne : e.1 ≠ e.2 := ne_of_lt hlt
        have : Paper28Loopy.endpts e = {e.1, e.2} := rfl
        rw [this, Finset.card_pair hne]
      rw [if_neg hdiag, hcard]
      norm_num
  have hsum : ∑ e ∈ N, omega S (pairOf S e) =
      ((S.q : ℝ) - 2) / 2 * ∑ e ∈ N, ((Paper28Loopy.endpts e).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    exact hterm e he
  have hcov : Paper28Loopy.covered N = ∑ e ∈ N, (Paper28Loopy.endpts e).card := by
    rw [Paper28Loopy.covered]
    exact Finset.card_biUnion (fun e1 he1 e2 he2 hne => hN.2 e1 he1 e2 he2 hne)
  have hcovR : (∑ e ∈ N, ((Paper28Loopy.endpts e).card : ℝ)) =
      (Paper28Loopy.covered N : ℝ) := by
    rw [hcov]
    push_cast
    rfl
  rw [hobj, hsumM, hsum, hcovR]

lemma tau_ge_of_vm (hρ : S.rho = 0) (hq : 2 ≤ S.q) :
    (∑ x ∈ Xstar S, (depth S x : ℝ)) ≥
      ((V S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * (vmG S : ℝ) := by
  have hpoint : ∀ N : Finset (GV S × GV S),
      Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N →
      (∑ x ∈ Xstar S, (depth S x : ℝ)) ≥
        ((V S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * (Paper28Loopy.covered N : ℝ) := by
    intro N hN
    have hw := matchingW_feasible S hN
    have hmb := matchingbound S
    rw [Vfinset_eq_V S] at hmb
    have hobjle : obj S (matchingW S N) ≤ muF S :=
      le_csSup (muF_bddAbove S) ⟨matchingW S N, hw, rfl⟩
    have hobj := matching_obj_eq S hρ hN
    have hscale : ((S.q : ℝ) - 2) / 2 * (Paper28Loopy.covered N : ℝ) ≤ muF S := by
      rw [← hobj]
      exact hobjle
    linarith
  classical
  let f : Finset (GV S × GV S) → ℕ := fun N =>
    if Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N then Paper28Loopy.covered N else 0
  have hne_univ : (Finset.univ : Finset (Finset (GV S × GV S))).Nonempty :=
    ⟨∅, Finset.mem_univ _⟩
  obtain ⟨Nbest, -, hbest⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset (GV S × GV S))) hne_univ f
  have hvm_eq : vmG S = f Nbest := by
    unfold vmG Paper28Loopy.vmLoopy
    exact hbest
  by_cases hNb : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) Nbest
  · rw [hvm_eq]
    simp only [f, if_pos hNb]
    exact hpoint Nbest hNb
  · rw [hvm_eq]
    have hf0 : f Nbest = 0 := by simp [f, hNb]
    rw [hf0]
    have hmb := matchingbound S
    rw [Vfinset_eq_V S] at hmb
    have hm0 := muF_nonneg S
    have hbase : ((V S).card : ℝ) ≤ ∑ x ∈ Xstar S, (depth S x : ℝ) := by linarith
    simpa using hbase

lemma q_eq_one_W_nonneg (hq : S.q = 1) : 0 ≤ S.W := by
  obtain ⟨hc, hrho⟩ := Paper28Section2.q_eq_one_characterization S hq
  have hL : S.L = {0} := by
    ext x
    constructor
    · intro hx
      rw [S.mem_L] at hx
      obtain ⟨hxS, hxc⟩ := hx
      rw [hc] at hxc
      have hx0 := S.eq_zero_of_mem_lt_mult hxS hxc
      simp [hx0]
    · intro hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [S.mem_L]
      refine ⟨S.zero_mem, ?_⟩
      have := S.conductor_pos
      omega
  have hprims : S.primitives = Finset.Ico S.mult (2 * S.mult) := by
    ext p
    constructor
    · intro hp
      have hp' := (S.mem_primitives).mp hp
      rw [Finset.mem_Ico]
      constructor
      · exact S.mult_le hp'.1 hp'.2.1
      · have hlt := S.primitive_lt_conductor_add_mult hp'
        rw [hc] at hlt
        omega
    · intro hp
      rw [Finset.mem_Ico] at hp
      obtain ⟨hge, hlt⟩ := hp
      rw [S.mem_primitives]
      refine ⟨?_, by omega, ?_⟩
      · exact S.mem_of_conductor_le (by omega)
      · intro y z hy hz hypos hzpos heq
        have hyge := S.mult_le hy hypos
        have hzge := S.mult_le hz hzpos
        omega
  have he : S.embeddingDim = S.mult := by
    unfold NS.embeddingDim
    rw [hprims, Nat.card_Ico]
    omega
  have hLcard : S.L.card = 1 := by rw [hL]; simp
  have hW : S.W = 0 := by
    unfold NS.W
    rw [he, hLcard, hc]
    ring
  rw [hW]

lemma vm_le_card (S : NS) : vmG S ≤ (V S).card := by
  apply vm_le_of_forall S
  intro N hN
  rw [Paper28Loopy.covered]
  have hsub : N.biUnion Paper28Loopy.endpts ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ] at hc
  simpa using hc

/-- Bridge step `prop:star-bridge` for `q ≥ 2` (and `ρ = 0`). -/
theorem prop_star_bridge_qge2 (hρ : S.rho = 0) (hq : 2 ≤ S.q)
    (hstar : 2 * (XD S).card ≤ S.embeddingDim * vmG S) :
    0 ≤ S.W := by
  have hτ0 := tau_ge_of_vm S hρ hq
  have hτ : (∑ x ∈ X S, (depth S x : ℝ)) ≥
      ((V S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * (vmG S : ℝ) := by
    simpa [X, Xstar] using hτ0
  have hvmcard := vm_le_card S
  have hW := W_eq_embeddingDim_tau_sub S hρ
  have hWcast : (S.W : ℝ) = (S.embeddingDim : ℝ) * (∑ x ∈ X S, (depth S x : ℝ)) -
      (S.q : ℝ) * ((XD S).card : ℝ) := by
    rw [hW]
    push_cast
    ring
  have hWR : 0 ≤ (S.W : ℝ) := by
    rw [hWcast]
    have he_nonneg : (0 : ℝ) ≤ (S.embeddingDim : ℝ) := Nat.cast_nonneg _
    have hstep : (S.embeddingDim : ℝ) *
          (((V S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * (vmG S : ℝ)) -
          (S.q : ℝ) * ((XD S).card : ℝ) ≤
        (S.embeddingDim : ℝ) * (∑ x ∈ X S, (depth S x : ℝ)) -
          (S.q : ℝ) * ((XD S).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hτ he_nonneg
      linarith
    have hident : (S.embeddingDim : ℝ) *
          (((V S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * (vmG S : ℝ)) -
          (S.q : ℝ) * ((XD S).card : ℝ) =
        (S.embeddingDim : ℝ) * (((V S).card : ℝ) - (vmG S : ℝ)) +
          ((S.q : ℝ) / 2) * ((S.embeddingDim : ℝ) * (vmG S : ℝ) -
            2 * ((XD S).card : ℝ)) := by ring
    have hterm1 : 0 ≤ (S.embeddingDim : ℝ) * (((V S).card : ℝ) - (vmG S : ℝ)) := by
      apply mul_nonneg he_nonneg
      have : (vmG S : ℝ) ≤ ((V S).card : ℝ) := by exact_mod_cast hvmcard
      linarith
    have hterm2 : 0 ≤ ((S.q : ℝ) / 2) * ((S.embeddingDim : ℝ) * (vmG S : ℝ) -
        2 * ((XD S).card : ℝ)) := by
      apply mul_nonneg
      · have : (2 : ℝ) ≤ S.q := by exact_mod_cast hq
        linarith
      · have hstarR : (2 : ℝ) * ((XD S).card : ℝ) ≤
            (S.embeddingDim : ℝ) * (vmG S : ℝ) := by exact_mod_cast hstar
        linarith
    have hnonneg : 0 ≤ (S.embeddingDim : ℝ) *
          (((V S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * (vmG S : ℝ)) -
          (S.q : ℝ) * ((XD S).card : ℝ) := by
      rw [hident]
      linarith
    linarith
  exact_mod_cast hWR

/-- Paper 32 Corollary `cor:vm-le2-wilf`. -/
theorem cor_vm_le2_wilf (hρ : S.rho = 0) (hvm : vmG S ≤ 2) : 0 ≤ S.W := by
  by_cases hq1 : S.q = 1
  · exact q_eq_one_W_nonneg S hq1
  · have hq2 : 2 ≤ S.q := by
      have := S.q_pos
      omega
    exact prop_star_bridge_qge2 S hρ hq2 (thm_vm_le2 S hvm)

end

end Paper32
end NumericalSemigroup
