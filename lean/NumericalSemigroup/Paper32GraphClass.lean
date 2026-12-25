import NumericalSemigroup.Paper28LoopyIdentity

/-!
# Paper 32 graph section — abstract loopy-graph classification

This module proves Paper 32 Lemma `lem:loopy-classification`: a finite loopy
graph with no isolated vertices and vertex-maximal matching number at most two
is one of seven types (single loop, single true edge, looped star, loopless
star, triangle, two loops, or two loops together with the edge between them).

It is developed for an arbitrary finite linearly ordered type with a symmetric
irreflexive adjacency relation and a loop predicate, using the loopy-matching
definitions of `NumericalSemigroup.Paper28Loopy`.
-/

namespace NumericalSemigroup
namespace Paper32

open Classical

noncomputable section

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable {adj : V → V → Prop} [DecidableRel adj]
variable {loop : V → Prop} [DecidablePred loop]

/-- A loopy matching certifies a lower bound for `vmLoopy`. -/
lemma le_vmLoopy_of_matching {N : Finset (V × V)}
    (hN : Paper28Loopy.IsLoopyMatching adj loop N) :
    Paper28Loopy.covered N ≤ Paper28Loopy.vmLoopy adj loop := by
  unfold Paper28Loopy.vmLoopy
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun N : Finset (V × V) =>
      if Paper28Loopy.IsLoopyMatching adj loop N then Paper28Loopy.covered N else 0)
    (Finset.mem_univ N)
  simpa [hN] using h

/-- An upper bound for `vmLoopy` from a bound on every loopy matching. -/
lemma vmLoopy_le_of_forall {k : ℕ}
    (h : ∀ N : Finset (V × V), Paper28Loopy.IsLoopyMatching adj loop N →
      Paper28Loopy.covered N ≤ k) :
    Paper28Loopy.vmLoopy adj loop ≤ k := by
  unfold Paper28Loopy.vmLoopy
  rw [Finset.sup_le_iff]
  intro N _
  by_cases hN : Paper28Loopy.IsLoopyMatching adj loop N
  · simp [hN, h N hN]
  · simp [hN]

/-- At most two loops when `vm ≤ 2` (three loops cover three vertices). -/
lemma loopSet_card_le_two (hvm : Paper28Loopy.vmLoopy adj loop ≤ 2) :
    (Paper28Loopy.loopSet loop).card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ (Paper28Loopy.loopSet loop).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  let N : Finset (V × V) := T.image (fun c => (c, c))
  have hloopT : ∀ c ∈ T, loop c := by
    intro c hc
    have := hTsub hc
    simpa [Paper28Loopy.loopSet] using this
  have hN : Paper28Loopy.IsLoopyMatching adj loop N := by
    constructor
    · intro e he
      rw [Finset.mem_image] at he
      obtain ⟨c, hcT, rfl⟩ := he
      exact Or.inl ⟨rfl, hloopT c hcT⟩
    · intro e1 he1 e2 he2 hne
      rw [Finset.mem_image] at he1 he2
      obtain ⟨c1, hc1, rfl⟩ := he1
      obtain ⟨c2, hc2, rfl⟩ := he2
      have hcne : c1 ≠ c2 := by
        intro h
        apply hne
        rw [h]
      simp [Paper28Loopy.endpts, hcne]
  have hcov : 3 ≤ Paper28Loopy.covered N := by
    have hsub : T ⊆ N.biUnion Paper28Loopy.endpts := by
      intro x hxT
      rw [Finset.mem_biUnion]
      exact ⟨(x, x), Finset.mem_image.mpr ⟨x, hxT, rfl⟩,
        by simp [Paper28Loopy.endpts]⟩
    have hc := Finset.card_le_card hsub
    rw [hTcard] at hc
    exact hc
  have := le_vmLoopy_of_matching (adj := adj) (loop := loop) hN
  omega

/-- Two disjoint true edges would cover four vertices. -/
lemma not_two_disjoint_edges (hvm : Paper28Loopy.vmLoopy adj loop ≤ 2)
    {a b c d : V} (hab : a < b) (h1 : adj a b) (hcd : c < d) (h2 : adj c d)
    (hd : Disjoint ({a, b} : Finset V) ({c, d} : Finset V)) : False := by
  let N : Finset (V × V) := {(a, b), (c, d)}
  have hN : Paper28Loopy.IsLoopyMatching adj loop N := by
    constructor
    · intro e he
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inr ⟨hab, h1⟩
      · exact Or.inr ⟨hcd, h2⟩
    · intro e1 he1 e2 he2 hne
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
      · exact absurd rfl hne
      · simpa [Paper28Loopy.endpts] using hd
      · simpa [Paper28Loopy.endpts] using hd.symm
      · exact absurd rfl hne
  have hcov : 4 ≤ Paper28Loopy.covered N := by
    have hsub : ({a, b} : Finset V) ∪ ({c, d} : Finset V) ⊆
        N.biUnion Paper28Loopy.endpts := by
      intro z hz
      rw [Finset.mem_union] at hz
      rw [Finset.mem_biUnion]
      rcases hz with hz | hz
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzz | hzz
        · rw [hzz]; exact ⟨(a, b), by simp [N], by simp [Paper28Loopy.endpts]⟩
        · rw [hzz]; exact ⟨(a, b), by simp [N], by simp [Paper28Loopy.endpts]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzz | hzz
        · rw [hzz]; exact ⟨(c, d), by simp [N], by simp [Paper28Loopy.endpts]⟩
        · rw [hzz]; exact ⟨(c, d), by simp [N], by simp [Paper28Loopy.endpts]⟩
    have hc := Finset.card_le_card hsub
    have hcardU : (({a, b} : Finset V) ∪ ({c, d} : Finset V)).card = 4 := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_pair (ne_of_lt hab),
        Finset.card_pair (ne_of_lt hcd)]
    rw [hcardU] at hc
    exact hc
  have := le_vmLoopy_of_matching (adj := adj) (loop := loop) hN
  omega

/-- A loop disjoint from a true edge would cover three vertices. -/
lemma not_loop_disjoint_edge (hvm : Paper28Loopy.vmLoopy adj loop ≤ 2)
    {c a b : V} (hl : loop c) (hab : a < b) (h1 : adj a b)
    (hca : c ≠ a) (hcb : c ≠ b) : False := by
  let N : Finset (V × V) := {(c, c), (a, b)}
  have hN : Paper28Loopy.IsLoopyMatching adj loop N := by
    constructor
    · intro e he
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨rfl, hl⟩
      · exact Or.inr ⟨hab, h1⟩
    · intro e1 he1 e2 he2 hne
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
      · exact absurd rfl hne
      · simp [Paper28Loopy.endpts, hca, hcb]
      · simp [Paper28Loopy.endpts, hca, hcb]
      · exact absurd rfl hne
  have hcov : 3 ≤ Paper28Loopy.covered N := by
    have hsub : ({c} : Finset V) ∪ ({a, b} : Finset V) ⊆
        N.biUnion Paper28Loopy.endpts := by
      intro z hz
      rw [Finset.mem_union] at hz
      rw [Finset.mem_biUnion]
      rcases hz with hz | hz
      · have hzz : z = c := by simpa using hz
        rw [hzz]
        exact ⟨(c, c), by simp [N], by simp [Paper28Loopy.endpts]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzz | hzz
        · rw [hzz]; exact ⟨(a, b), by simp [N], by simp [Paper28Loopy.endpts]⟩
        · rw [hzz]; exact ⟨(a, b), by simp [N], by simp [Paper28Loopy.endpts]⟩
    have hc := Finset.card_le_card hsub
    have hdisj : Disjoint ({c} : Finset V) ({a, b} : Finset V) := by
      rw [Finset.disjoint_singleton_left]
      simp [hca, hcb]
    have hcardU : (({c} : Finset V) ∪ ({a, b} : Finset V)).card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_pair (ne_of_lt hab)]
    rw [hcardU] at hc
    exact hc
  have := le_vmLoopy_of_matching (adj := adj) (loop := loop) hN
  omega

/-- With two loops at `c ≠ a`, every true edge must be the edge `{c,a}`. -/
lemma edge_eq_of_two_loops (hvm : Paper28Loopy.vmLoopy adj loop ≤ 2)
    {c a x y : V} (hca : c ≠ a) (hlc : loop c) (hla : loop a)
    (hxy : x < y) (hadj : adj x y) :
    (x = c ∧ y = a) ∨ (x = a ∧ y = c) := by
  have hc : c = x ∨ c = y := by
    by_contra h
    have h1 : c ≠ x := fun hcx => h (Or.inl hcx)
    have h2 : c ≠ y := fun hcy => h (Or.inr hcy)
    exact not_loop_disjoint_edge (adj := adj) (loop := loop) hvm hlc hxy hadj h1 h2
  have ha : a = x ∨ a = y := by
    by_contra h
    have h1 : a ≠ x := fun hax => h (Or.inl hax)
    have h2 : a ≠ y := fun hay => h (Or.inr hay)
    exact not_loop_disjoint_edge (adj := adj) (loop := loop) hvm hla hxy hadj h1 h2
  rcases hc with hcx | hcy
  · rcases ha with hax | hay
    · exact absurd (by rw [hcx, hax]) hca
    · exact Or.inl ⟨hcx.symm, hay.symm⟩
  · rcases ha with hax | hay
    · exact Or.inr ⟨hax.symm, hcy.symm⟩
    · exact absurd (by rw [hcy, hay]) hca

/-- Paper 32 Lemma `lem:loopy-classification`. -/
theorem loopy_classification
    (hsym : ∀ x y : V, adj x y → adj y x)
    (hirr : ∀ x : V, ¬ adj x x)
    (hnoiso : ∀ x : V, loop x ∨ ∃ y : V, adj x y)
    (hne : Nonempty V)
    (hvm : Paper28Loopy.vmLoopy adj loop ≤ 2) :
    (∃ c : V, (∀ x : V, x = c) ∧ loop c ∧ (∀ x y : V, ¬ adj x y)) ∨
    (∃ a b : V, a ≠ b ∧ (∀ x : V, x = a ∨ x = b) ∧ adj a b ∧
      (∀ x : V, ¬ loop x) ∧
      (∀ x y : V, adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a))) ∨
    (∃ c : V, ∃ L : Finset V, c ∉ L ∧ L.Nonempty ∧
      (∀ x : V, x = c ∨ x ∈ L) ∧ loop c ∧ (∀ x : V, x ≠ c → ¬ loop x) ∧
      (∀ x y : V, adj x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L))) ∨
    (∃ c : V, ∃ L : Finset V, c ∉ L ∧ L.Nonempty ∧
      (∀ x : V, x = c ∨ x ∈ L) ∧ (∀ x : V, ¬ loop x) ∧
      (∀ x y : V, adj x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L))) ∨
    (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ x : V, x = a ∨ x = b ∨ x = c) ∧ (∀ x : V, ¬ loop x) ∧
      (∀ x y : V, adj x y ↔
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = b ∧ y = c) ∨ (x = c ∧ y = b))) ∨
    (∃ c a : V, c ≠ a ∧ (∀ x : V, x = c ∨ x = a) ∧ loop c ∧ loop a ∧
      (∀ x y : V, ¬ adj x y)) ∨
    (∃ c a : V, c ≠ a ∧ (∀ x : V, x = c ∨ x = a) ∧ loop c ∧ loop a ∧
      (∀ x y : V, adj x y ↔ (x = c ∧ y = a) ∨ (x = a ∧ y = c))) := by
  classical
  have hL2 := loopSet_card_le_two (adj := adj) (loop := loop) hvm
  -- Two true edges are never disjoint.
  have hinter : ∀ {u v x y : V}, u < v → x < y → adj u v → adj x y →
      u = x ∨ u = y ∨ v = x ∨ v = y := by
    intro u v x y huv hxy h1 h2
    by_contra h
    have hux : u ≠ x := fun hux => h (Or.inl hux)
    have huy : u ≠ y := fun huy => h (Or.inr (Or.inl huy))
    have hvx : v ≠ x := fun hvx => h (Or.inr (Or.inr (Or.inl hvx)))
    have hvy : v ≠ y := fun hvy => h (Or.inr (Or.inr (Or.inr hvy)))
    have hd : Disjoint ({u, v} : Finset V) ({x, y} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
      · exact hux rfl
      · exact huy rfl
      · exact hvx rfl
      · exact hvy rfl
    exact not_two_disjoint_edges (adj := adj) (loop := loop) hvm huv h1 hxy h2 hd
  -- Unordered form: any two true edges share an endpoint.
  have hinter_nh : ∀ {u v x y : V}, u ≠ v → x ≠ y → adj u v → adj x y →
      u = x ∨ u = y ∨ v = x ∨ v = y := by
    intro u v x y huv hxy h1 h2
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rcases lt_or_gt_of_ne hxy with hlt2 | hgt2
      · exact hinter hlt hlt2 h1 h2
      · have h := hinter hlt hgt2 h1 (hsym x y h2)
        rcases h with a | a | a | a
        · exact Or.inr (Or.inl a)
        · exact Or.inl a
        · exact Or.inr (Or.inr (Or.inr a))
        · exact Or.inr (Or.inr (Or.inl a))
    · have h1' := hsym u v h1
      rcases lt_or_gt_of_ne hxy with hlt2 | hgt2
      · have h := hinter hgt hlt2 h1' h2
        rcases h with a | a | a | a
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr a))
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · have h := hinter hgt hgt2 h1' (hsym x y h2)
        rcases h with a | a | a | a
        · exact Or.inr (Or.inr (Or.inr a))
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inl a)
        · exact Or.inl a
  by_cases hL0 : (Paper28Loopy.loopSet loop).card = 0
  · -- ------------------------------------------------------------ no loops
    have hno : ∀ x : V, ¬ loop x := by
      intro x hx
      have hxL : x ∈ Paper28Loopy.loopSet loop := by
        simp [Paper28Loopy.loopSet, hx]
      have : 0 < (Paper28Loopy.loopSet loop).card := Finset.card_pos.mpr ⟨x, hxL⟩
      omega
    obtain ⟨x0⟩ := hne
    have hedge_ex : ∃ u v : V, u < v ∧ adj u v := by
      rcases hnoiso x0 with hl | ⟨y, hy⟩
      · exact absurd hl (hno x0)
      · have hne0 : x0 ≠ y := by
          intro h
          subst h
          exact hirr x0 hy
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact ⟨x0, y, hlt, hy⟩
        · exact ⟨y, x0, hgt, hsym x0 y hy⟩
    obtain ⟨a0, b0, hab0, h0⟩ := hedge_ex
    by_cases hstar : ∃ c : V, ∀ u v : V, u < v → adj u v → c = u ∨ c = v
    · -- ----------------------------------------------------- loopless star
      obtain ⟨c, hc⟩ := hstar
      let L : Finset V := Finset.univ.filter (fun x : V => x ≠ c ∧ adj c x)
      have hcL : c ∉ L := by
        simp [L]
      have hLne : L.Nonempty := by
        rcases hc a0 b0 hab0 h0 with hca | hcb
        · refine ⟨b0, ?_⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [hca]; exact (ne_of_lt hab0).symm,
            by rw [hca]; exact h0⟩
        · refine ⟨a0, ?_⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [hcb]; exact ne_of_lt hab0,
            by rw [hcb]; exact hsym a0 b0 h0⟩
      have hcover : ∀ x : V, x = c ∨ x ∈ L := by
        intro x
        by_cases hxc : x = c
        · exact Or.inl hxc
        · right
          rcases hnoiso x with hl | ⟨y, hxy⟩
          · exact absurd hl (hno x)
          · have hxyne : x ≠ y := by
              intro h
              subst h
              exact hirr x hxy
            have hcx : adj c x := by
              rcases lt_or_gt_of_ne hxyne with hlt | hgt
              · rcases hc x y hlt hxy with hxc' | hyc
                · exact absurd hxc'.symm hxc
                · have hxc2 : adj x c := by rwa [← hyc] at hxy
                  exact hsym x c hxc2
              · have hadj' : adj y x := hsym x y hxy
                rcases hc y x hgt hadj' with hyc | hxc'
                · have hxc2 : adj c x := by rwa [← hyc] at hadj'
                  exact hxc2
                · exact absurd hxc'.symm hxc
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hxc, hcx⟩
      have hadj_iff : ∀ x y : V, adj x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L) := by
        intro x y
        constructor
        · intro hxy
          have hxyne : x ≠ y := by
            intro h
            subst h
            exact hirr x hxy
          rcases lt_or_gt_of_ne hxyne with hlt | hgt
          · rcases hc x y hlt hxy with hxc | hyc
            · left
              refine ⟨hxc.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hxc]; exact hxyne.symm,
                by rw [hxc]; exact hxy⟩
            · right
              refine ⟨hyc.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hyc]; exact hxyne,
                by rw [hyc]; exact hsym x y hxy⟩
          · have hadj' : adj y x := hsym x y hxy
            rcases hc y x hgt hadj' with hyc | hxc
            · right
              refine ⟨hyc.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hyc]; exact hxyne,
                by rw [hyc]; exact hadj'⟩
            · left
              refine ⟨hxc.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hxc]; exact hxyne.symm,
                by rw [hxc]; exact hsym y x hadj'⟩
        · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
          · exact (Finset.mem_filter.mp hy).2.2
          · exact hsym _ _ (Finset.mem_filter.mp hx).2.2
      by_cases hLcard : L.card = 1
      · -- single true edge
        obtain ⟨y, hyL⟩ := Finset.card_eq_one.mp hLcard
        have hy_mem : y ∈ L := by rw [hyL]; simp
        have hyne : y ≠ c := (Finset.mem_filter.mp hy_mem).2.1
        have hadjcy : adj c y := (Finset.mem_filter.mp hy_mem).2.2
        have hcover2 : ∀ x : V, x = c ∨ x = y := by
          intro x
          rcases hcover x with h | hL
          · exact Or.inl h
          · right
            rw [hyL] at hL
            exact Finset.mem_singleton.mp hL
        have hadj_iff2 : ∀ x y' : V, adj x y' ↔
            (x = c ∧ y' = y) ∨ (x = y ∧ y' = c) := by
          intro x y'
          have h := hadj_iff x y'
          rw [hyL] at h
          simpa [Finset.mem_singleton, and_comm, and_left_comm, and_assoc] using h
        exact Or.inr (Or.inl ⟨c, y, hyne.symm, hcover2, hadjcy, hno, hadj_iff2⟩)
      · -- loopless star
        have hL2' : 2 ≤ L.card := by
          have := Finset.card_pos.mpr hLne
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, L, hcL, hLne, hcover, hno, hadj_iff⟩)))
    · -- ------------------------------------------------------------- triangle
      have hstar' : ∀ c : V, ∃ u v : V, u < v ∧ adj u v ∧ ¬ (c = u ∨ c = v) := by
        intro c
        by_cases hc : ∃ u v : V, u < v ∧ adj u v ∧ ¬ (c = u ∨ c = v)
        · exact hc
        · exfalso
          apply hstar
          refine ⟨c, ?_⟩
          intro u v huv hadj
          by_contra hnot
          exact hc ⟨u, v, huv, hadj, hnot⟩
      obtain ⟨c1, d1, hcd1, h2, hnc1⟩ := hstar' a0
      have hna : a0 ≠ c1 ∧ a0 ≠ d1 := by
        constructor
        · intro h; exact hnc1 (Or.inl h)
        · intro h; exact hnc1 (Or.inr h)
      have hcommon := hinter hab0 hcd1 h0 h2
      have hb_common : b0 = c1 ∨ b0 = d1 := by
        rcases hcommon with h | h | h | h
        · exact absurd h hna.1
        · exact absurd h hna.2
        · exact Or.inl h
        · exact Or.inr h
      -- `s` is the endpoint of the edge `{c1,d1}` different from `b0`.
      obtain ⟨s, hbs, hsne, hsa⟩ : ∃ s : V, adj b0 s ∧ b0 ≠ s ∧ a0 ≠ s := by
        rcases hb_common with hbc | hbd
        · refine ⟨d1, ?_, ?_, ?_⟩
          · rw [hbc]; exact h2
          · rw [hbc]; exact ne_of_lt hcd1
          · intro h; exact hna.2 h
        · refine ⟨c1, ?_, ?_, ?_⟩
          · rw [hbd]; exact hsym c1 d1 h2
          · rw [hbd]; exact (ne_of_lt hcd1).symm
          · intro h; exact hna.1 h
      -- An edge not containing `b0` must be `{a0,s}`, so `adj a0 s`.
      obtain ⟨x1, y1, hxy1, hadj1, hnb⟩ := hstar' b0
      have hnb_x : b0 ≠ x1 := fun h => hnb (Or.inl h)
      have hnb_y : b0 ≠ y1 := fun h => hnb (Or.inr h)
      have hcompa := hinter hab0 hxy1 h0 hadj1
      have ha0_in : a0 = x1 ∨ a0 = y1 := by
        rcases hcompa with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hnb_x
        · exact absurd h hnb_y
      have hs_in : s = x1 ∨ s = y1 := by
        have hcomps := hinter_nh hxy1.ne hsne hadj1 hbs
        rcases hcomps with h | h | h | h
        · exact absurd h.symm hnb_x
        · exact Or.inl h.symm
        · exact absurd h.symm hnb_y
        · exact Or.inr h.symm
      have has_adj : adj a0 s := by
        rcases ha0_in with hax | hay
        · rcases hs_in with hsx | hsy
          · exfalso; exact hsa (by rw [hax, hsx])
          · rw [hax, hsy]; exact hadj1
        · rcases hs_in with hsx | hsy
          · rw [hay, hsx]; exact hsym x1 y1 hadj1
          · exfalso; exact hsa (by rw [hay, hsy])
      have hab_ne : a0 ≠ b0 := ne_of_lt hab0
      have has_ne : a0 ≠ s := hsa
      have hbs_ne : b0 ≠ s := hsne
      have hT : ∀ u v : V, u < v → adj u v → u ∈ ({a0, b0, s} : Finset V) ∧
          v ∈ ({a0, b0, s} : Finset V) := by
        intro u v huv huvadj
        have huT : u ∈ ({a0, b0, s} : Finset V) := by
          by_contra hu
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
          push_neg at hu
          obtain ⟨hua, hub, hus⟩ := hu
          have c1' := hinter_nh huv.ne hab_ne huvadj h0
          have c2' := hinter_nh huv.ne hsne huvadj hbs
          have c3' := hinter_nh huv.ne hsa huvadj has_adj
          rcases c1' with h | h | h | h
          · exact hua h
          · exact hub h
          · rcases c2' with h2 | h2 | h2 | h2
            · exact hub h2
            · exact hus h2
            · exact hab_ne (h.symm.trans h2)
            · exact hsa (h.symm.trans h2)
          · rcases c3' with h3 | h3 | h3 | h3
            · exact hua h3
            · exact hus h3
            · exact hab_ne (h.symm.trans h3).symm
            · exact hbs_ne (h.symm.trans h3)
        have hvT : v ∈ ({a0, b0, s} : Finset V) := by
          by_contra hv
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
          push_neg at hv
          obtain ⟨hva, hvb, hvs⟩ := hv
          have c1' := hinter_nh huv.ne hab_ne huvadj h0
          have c2' := hinter_nh huv.ne hsne huvadj hbs
          have c3' := hinter_nh huv.ne hsa huvadj has_adj
          rcases c1' with h | h | h | h
          · rcases c2' with h2 | h2 | h2 | h2
            · exact hab_ne (h.symm.trans h2)
            · exact hsa (h.symm.trans h2)
            · exact hvb h2
            · exact hvs h2
          · rcases c3' with h3 | h3 | h3 | h3
            · exact hab_ne (h.symm.trans h3).symm
            · exact hbs_ne (h.symm.trans h3)
            · exact hva h3
            · exact hvs h3
          · exact hva h
          · exact hvb h
        exact ⟨huT, hvT⟩
      have hVsub : ∀ x : V, x ∈ ({a0, b0, s} : Finset V) := by
        intro x
        rcases hnoiso x with hl | ⟨y, hxy⟩
        · exact absurd hl (hno x)
        · have hxyne : x ≠ y := by
            intro h; subst h; exact hirr x hxy
          have hmem : x ∈ ({a0, b0, s} : Finset V) ∧
              y ∈ ({a0, b0, s} : Finset V) := by
            rcases lt_or_gt_of_ne hxyne with hlt | hgt
            · exact hT x y hlt hxy
            · exact ⟨(hT y x hgt (hsym x y hxy)).2, (hT y x hgt (hsym x y hxy)).1⟩
          exact hmem.1
      have hcover : ∀ x : V, x = a0 ∨ x = b0 ∨ x = s := by
        intro x
        have hx := hVsub x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        tauto
      have hadj_iff : ∀ x y : V, adj x y ↔
          (x = a0 ∧ y = b0) ∨ (x = b0 ∧ y = a0) ∨
          (x = a0 ∧ y = s) ∨ (x = s ∧ y = a0) ∨
          (x = b0 ∧ y = s) ∨ (x = s ∧ y = b0) := by
        intro x y
        constructor
        · intro hxy
          have hxyne : x ≠ y := by
            intro h; subst h; exact hirr x hxy
          rcases lt_or_gt_of_ne hxyne with hlt | hgt
          · have hmem := hT x y hlt hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            obtain ⟨hx, hy⟩ := hmem
            rcases hx with hxa | hxb | hxs <;> rcases hy with hya | hyb | hys
            · exact absurd (hxa.trans hya.symm) hxyne
            · exact Or.inl ⟨hxa, hyb⟩
            · exact Or.inr (Or.inr (Or.inl ⟨hxa, hys⟩))
            · exact Or.inr (Or.inl ⟨hxb, hya⟩)
            · exact absurd (hxb.trans hyb.symm) hxyne
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxb, hys⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxs, hya⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxs, hyb⟩))))
            · exact absurd (hxs.trans hys.symm) hxyne
          · have h' : adj y x := hsym x y hxy
            have hmem := hT y x hgt h'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            obtain ⟨hy, hx⟩ := hmem
            rcases hy with hya | hyb | hys <;> rcases hx with hxa | hxb | hxs
            · exact absurd (hxa.trans hya.symm) hxyne
            · exact Or.inr (Or.inl ⟨hxb, hya⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxs, hya⟩)))
            · exact Or.inl ⟨hxa, hyb⟩
            · exact absurd (hxb.trans hyb.symm) hxyne
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxs, hyb⟩))))
            · exact Or.inr (Or.inr (Or.inl ⟨hxa, hys⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxb, hys⟩))))
            · exact absurd (hxs.trans hys.symm) hxyne
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
            ⟨hx, hy⟩ | ⟨hx, hy⟩)
          · rw [hx, hy]; exact h0
          · rw [hx, hy]; exact hsym a0 b0 h0
          · rw [hx, hy]; exact has_adj
          · rw [hx, hy]; exact hsym a0 s has_adj
          · rw [hx, hy]; exact hbs
          · rw [hx, hy]; exact hsym b0 s hbs
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a0, b0, s, hab_ne, has_ne, hbs_ne, hcover, hno, hadj_iff⟩))))
  · by_cases hL1 : (Paper28Loopy.loopSet loop).card = 1
    · -- ------------------------------------------------------- one loop
      obtain ⟨c, hcset⟩ := Finset.card_eq_one.mp hL1
      have hlc : loop c := by
        have hc_mem : c ∈ Paper28Loopy.loopSet loop := by rw [hcset]; simp
        simpa [Paper28Loopy.loopSet] using hc_mem
      have honly : ∀ x : V, loop x → x = c := by
        intro x hx
        have hxL : x ∈ Paper28Loopy.loopSet loop := by
          simp [Paper28Loopy.loopSet, hx]
        rw [hcset] at hxL
        exact Finset.mem_singleton.mp hxL
      have hedge_contains : ∀ {u v : V}, u < v → adj u v → c = u ∨ c = v := by
        intro u v huv huvadj
        by_contra h
        have h1 : c ≠ u := fun hcu => h (Or.inl hcu)
        have h2 : c ≠ v := fun hcv => h (Or.inr hcv)
        exact not_loop_disjoint_edge (adj := adj) (loop := loop) hvm hlc huv huvadj h1 h2
      let L : Finset V := Finset.univ.filter (fun x : V => x ≠ c ∧ adj c x)
      have hcL : c ∉ L := by simp [L]
      have hcover : ∀ x : V, x = c ∨ x ∈ L := by
        intro x
        by_cases hxc : x = c
        · exact Or.inl hxc
        · right
          rcases hnoiso x with hlx | ⟨y, hxy⟩
          · exact absurd (honly x hlx) hxc
          · have hxyne : x ≠ y := by
              intro h; subst h; exact hirr x hxy
            have hcx : adj c x := by
              rcases lt_or_gt_of_ne hxyne with hlt | hgt
              · rcases hedge_contains hlt hxy with hcu | hcv
                · exact absurd hcu.symm hxc
                · rw [← hcv] at hxy; exact hsym x c hxy
              · have hadj' : adj y x := hsym x y hxy
                rcases hedge_contains hgt hadj' with hcu | hcv
                · rw [← hcu] at hadj'; exact hadj'
                · exact absurd hcv.symm hxc
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hxc, hcx⟩
      have hadj_iff : ∀ x y : V, adj x y ↔ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L) := by
        intro x y
        constructor
        · intro hxy
          have hxyne : x ≠ y := by
            intro h; subst h; exact hirr x hxy
          rcases lt_or_gt_of_ne hxyne with hlt | hgt
          · rcases hedge_contains hlt hxy with hcx | hcy
            · left
              refine ⟨hcx.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hcx]; exact hxyne.symm,
                by rw [hcx]; exact hxy⟩
            · right
              refine ⟨hcy.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hcy]; exact hxyne,
                by rw [hcy]; exact hsym x y hxy⟩
          · have hadj' : adj y x := hsym x y hxy
            rcases hedge_contains hgt hadj' with hcy | hcx
            · right
              refine ⟨hcy.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hcy]; exact hxyne,
                by rw [hcy]; exact hadj'⟩
            · left
              refine ⟨hcx.symm, ?_⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [hcx]; exact hxyne.symm,
                by rw [hcx]; exact hsym y x hadj'⟩
        · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
          · exact (Finset.mem_filter.mp hy).2.2
          · exact hsym _ _ (Finset.mem_filter.mp hx).2.2
      by_cases hLne : L.Nonempty
      · -- looped star
        refine Or.inr (Or.inr (Or.inl ⟨c, L, hcL, hLne, hcover, hlc, ?_, hadj_iff⟩))
        intro x hxc hlx
        exact hxc (honly x hlx)
      · -- single loop
        have hsingle : ∀ x : V, x = c := by
          intro x
          rcases hcover x with h | h
          · exact h
          · exact absurd ⟨x, h⟩ hLne
        refine Or.inl ⟨c, hsingle, hlc, ?_⟩
        intro x y hxy
        rw [hsingle x, hsingle y] at hxy
        exact hirr c hxy
    · -- ------------------------------------------------------- two loops
      have hL2' : (Paper28Loopy.loopSet loop).card = 2 := by omega
      obtain ⟨c, a, hca, hcaset⟩ := Finset.card_eq_two.mp hL2'
      have hc_mem : c ∈ Paper28Loopy.loopSet loop := by rw [hcaset]; simp
      have ha_mem : a ∈ Paper28Loopy.loopSet loop := by rw [hcaset]; simp
      have hlc : loop c := by simpa [Paper28Loopy.loopSet] using hc_mem
      have hla : loop a := by simpa [Paper28Loopy.loopSet] using ha_mem
      have honly : ∀ x : V, loop x → x = c ∨ x = a := by
        intro x hx
        have hxL : x ∈ Paper28Loopy.loopSet loop := by
          simp [Paper28Loopy.loopSet, hx]
        rw [hcaset] at hxL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
        exact hxL
      have hcover : ∀ x : V, x = c ∨ x = a := by
        intro x
        rcases hnoiso x with hlx | ⟨y, hxy⟩
        · exact honly x hlx
        · have hxyne : x ≠ y := by
            intro h; subst h; exact hirr x hxy
          rcases lt_or_gt_of_ne hxyne with hlt | hgt
          · have := edge_eq_of_two_loops (adj := adj) (loop := loop) hvm hca hlc hla hlt hxy
            rcases this with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact Or.inl hx
            · exact Or.inr hx
          · have hadj' : adj y x := hsym x y hxy
            have := edge_eq_of_two_loops (adj := adj) (loop := loop) hvm hca hlc hla hgt hadj'
            rcases this with ⟨_, hx⟩ | ⟨_, hx⟩
            · exact Or.inr hx
            · exact Or.inl hx
      by_cases hadjca : adj c a
      · -- two loops together with the edge
        have hiff : ∀ x y : V, adj x y ↔ (x = c ∧ y = a) ∨ (x = a ∧ y = c) := by
          intro x y
          constructor
          · intro hxy
            have hxyne : x ≠ y := by
              intro h; subst h; exact hirr x hxy
            rcases lt_or_gt_of_ne hxyne with hlt | hgt
            · have := edge_eq_of_two_loops (adj := adj) (loop := loop) hvm hca hlc hla hlt hxy
              rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · exact Or.inl ⟨hx, hy⟩
              · exact Or.inr ⟨hx, hy⟩
            · have hadj' : adj y x := hsym x y hxy
              have := edge_eq_of_two_loops (adj := adj) (loop := loop) hvm hca hlc hla hgt hadj'
              rcases this with ⟨hy, hx⟩ | ⟨hy, hx⟩
              · exact Or.inr ⟨hx, hy⟩
              · exact Or.inl ⟨hx, hy⟩
          · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
            · rw [hx, hy]; exact hadjca
            · rw [hx, hy]; exact hsym c a hadjca
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨c, a, hca, hcover, hlc, hla, hiff⟩)))))
      · -- two loops without the edge
        have hnoedge : ∀ x y : V, ¬ adj x y := by
          intro x y hxy
          have hxyne : x ≠ y := by
            intro h; subst h; exact hirr x hxy
          rcases lt_or_gt_of_ne hxyne with hlt | hgt
          · have := edge_eq_of_two_loops (adj := adj) (loop := loop) hvm hca hlc hla hlt hxy
            rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx, hy] at hxy; exact hadjca hxy
            · rw [hx, hy] at hxy; exact hadjca (hsym a c hxy)
          · have hadj' : adj y x := hsym x y hxy
            have := edge_eq_of_two_loops (adj := adj) (loop := loop) hvm hca hlc hla hgt hadj'
            rcases this with ⟨hy, hx⟩ | ⟨hy, hx⟩
            · rw [hx, hy] at hadj'; exact hadjca hadj'
            · rw [hx, hy] at hadj'; exact hadjca (hsym a c hadj')
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c, a, hca, hcover, hlc, hla, hnoedge⟩)))))

end Abstract

end

end Paper32
end NumericalSemigroup
