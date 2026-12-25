import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper33PFam
import NumericalSemigroup.Paper33PFamMatching
import NumericalSemigroup.Paper33CornerTwoPage

/-!
# Paper 33, corner-bounded tameness workstream (`corner`)

This module formalizes the labelled results of Paper 33 v4 assigned to the
`corner` workstream:

* `lem:nonvertices`  — non-vertices of `G(X)` are exactly maximal monomials;
* `lem:boxmatch`     — box-reflection matchings and the graph `H`;
* `lem:degreematching` — degree-bounded matching bound (with the no-isolated
  hypothesis and the corrected isolated-deletion version);
* `thm:cornerbound`  — corner-bounded injection-free RIT;
* `thm:cornerbound2page` — the analytic two-page corner bound;
* `prop:sharpcornerfamilies` — the sharp families `P_r` and `P_r^+`.

All statements use the base definitions of `NumericalSemigroup.Paper33Base`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-! ## `lem:nonvertices` -/

/-- Paper 33, Lemma `lem:nonvertices`: for `u ∈ X \ {1}`, the point `u` is
not a vertex of `G(X)` iff `u` is maximal in `X`. -/
theorem lem_nonvertices (X : Finset P3) (hX : IsDivset X) {u : P3}
    (hu : u ∈ X) (hu0 : u ≠ pzero) :
    u ∉ verts X ↔ u ∈ corners X := by
  classical
  have h := (vertex_iff_not_max hX hu hu0)
  rw [mem_verts]
  constructor
  · intro hnot
    by_contra hc
    exact hnot (h.mpr hc)
  · intro hc hv
    exact (h.mp hv) hc

/-- Paper 33, Lemma `lem:nonvertices`, cardinal form:
`|V(G(X))| = m - 1 - c`. -/
theorem lem_nonvertices_card (X : Finset P3) (hX : IsDivset X) :
    (verts X).card + 1 + (corners X).card = X.card := by
  exact verts_card_add hX

/-- Paper 33, Lemma `lem:nonvertices`, subtraction form:
`|V(G(X))| = m - 1 - c`. -/
theorem lem_nonvertices_card_sub (X : Finset P3) (hX : IsDivset X) :
    (verts X).card = X.card - 1 - (corners X).card := by
  have h := verts_card_add hX
  omega

/-! ## `lem:boxmatch` -/

/-- The box `B_w = {u : u ≤ w}` below a monomial `w`. -/
def boxP (w : P3) : Finset P3 :=
  (Finset.range (w.x + 1)).biUnion fun i =>
    (Finset.range (w.y + 1)).biUnion fun j =>
      (Finset.range (w.z + 1)).image fun k => (⟨i, j, k⟩ : P3)

lemma mem_boxP {w u : P3} : u ∈ boxP w ↔ ple u w := by
  classical
  unfold boxP ple
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, hEq⟩
    subst hEq
    simp only [P3.x, P3.y, P3.z]
    omega
  · rintro ⟨hx, hy, hz⟩
    refine ⟨u.x, by omega, u.y, by omega, u.z, by omega, ?_⟩
    apply P3.ext' <;> simp

/-- The box involution `ρ_w(u) = w - u`. -/
def boxInv (w u : P3) : P3 := psub w u

lemma boxInv_mem {w u : P3} (h : ple u w) : boxInv w u ∈ boxP w := by
  rw [mem_boxP]
  exact psub_le_right h

lemma boxInv_invol {w u : P3} (h : ple u w) : boxInv w (boxInv w u) = u := by
  have hx := h.1
  have hy := h.2.1
  have hz := h.2.2
  apply P3.ext' <;> simp [boxInv, psub] <;> omega

lemma boxInv_ne_zero {w u : P3} (h : ple u w) (hne : u ≠ w) : boxInv w u ≠ pzero := by
  intro hz
  exact hne ((psub_eq_zero h).mp hz).symm

lemma boxInv_ne_self_of_ne_zero {w u : P3} (h : ple u w) (hu0 : u ≠ pzero) :
    boxInv w u ≠ w := by
  intro hEq
  apply hu0
  have hx := congrArg P3.x hEq
  have hy := congrArg P3.y hEq
  have hz := congrArg P3.z hEq
  simp only [boxInv, psub_x, psub_y, psub_z] at hx hy hz
  have hxle := h.1
  have hyle := h.2.1
  have hzle := h.2.2
  apply P3.ext' <;> simp [pzero] <;> omega

/-- For a corner `w`, the reflection `u ↦ w - u` on `B_w \ {0, w}` with
fixed points as loops is a loopy matching of `G(X)`. -/
def cornerBoxMatching (X : Finset P3) (hX : IsDivset X) {w : P3}
    (hw : w ∈ corners X) : LoopyMatching X where
  S := (boxP w).filter (fun u => u ≠ pzero ∧ u ≠ w)
  partner := fun u => psub w u
  hS := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hle : ple u w := mem_boxP.mp hu.1
    exact hX.2 w (mem_corners.mp hw).1 u hle
  hS0 := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2.1
  hpartner := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    have hle : ple u w := mem_boxP.mp hu.1
    refine ⟨boxInv_mem hle, ?_, ?_⟩
    · exact boxInv_ne_zero hle hu.2.2
    · exact boxInv_ne_self_of_ne_zero hle hu.2.1
  hinvol := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact boxInv_invol (mem_boxP.mp hu.1)
  hsum := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hle : ple u w := mem_boxP.mp hu.1
    show padd u (psub w u) ∈ X
    rw [padd_psub hle]
    exact (mem_corners.mp hw).1

/-- A non-loop pair of the box reflection at a corner is an edge of the
simple graph `H` of Lemma `lem:boxmatch`. -/
lemma box_pair_HEdge (X : Finset P3) (hX : IsDivset X) {w u : P3}
    (hw : w ∈ corners X) (hu : u ∈ boxP w) (hu0 : u ≠ pzero) (huw : u ≠ w)
    (hne : u ≠ psub w u) :
    HEdge X u (psub w u) := by
  have hle : ple u w := mem_boxP.mp hu
  have hwX : w ∈ X := (mem_corners.mp hw).1
  have hvX : psub w u ∈ X := hX.2 w hwX (psub w u) (psub_le_right hle)
  have hv0 : psub w u ≠ pzero := boxInv_ne_zero hle huw
  have hsum_mem : padd u (psub w u) ∈ X := by
    rw [padd_psub hle]; exact hwX
  have huX : u ∈ X := hX.2 w hwX u hle
  have huV : u ∈ verts X := by
    rw [mem_verts]
    exact ⟨huX, hu0, psub w u, hvX, hv0, hsum_mem⟩
  have hvV : psub w u ∈ verts X := by
    rw [mem_verts]
    refine ⟨hvX, hv0, u, huX, hu0, ?_⟩
    rw [padd_comm]
    exact hsum_mem
  exact ⟨huV, hvV, hne, by rw [padd_psub hle]; exact hw⟩

/-- Every edge of `H` is a non-loop pair from the box of the corner equal to
the sum of its endpoints. -/
lemma HEdge_box_data {X : Finset P3} {u v : P3} (h : HEdge X u v) :
    padd u v ∈ corners X ∧ u ∈ boxP (padd u v) ∧ v = psub (padd u v) u ∧
      u ≠ pzero ∧ v ≠ pzero ∧ u ≠ v := by
  have huv : padd u v ∈ corners X := h.2.2.2
  have huV := h.1
  have hvV := h.2.1
  have huX := (mem_verts.mp huV).1
  have hvX := (mem_verts.mp hvV).1
  have hu0 := (mem_verts.mp huV).2.1
  have hv0 := (mem_verts.mp hvV).2.1
  have hne := h.2.2.1
  have hleu : ple u (padd u v) := by
    simp only [ple, padd_x, padd_y, padd_z]; omega
  have hv_eq : v = psub (padd u v) u := by
    apply P3.ext' <;> simp [psub, padd] <;> omega
  refine ⟨huv, mem_boxP.mpr hleu, hv_eq, hu0, hv0, hne⟩

/-- In the graph `H` of Lemma `lem:boxmatch`, the degree of every vertex is
at most the number of corners. -/
lemma degree_H_le_corners (X : Finset P3) (u : P3) :
    (neighborSet X u).card ≤ (corners X).card :=
  neighborSet_card_le_corners X u

/-- Every unlooped vertex has positive degree in `H`. -/
lemma unlooped_degree_pos (X : Finset P3) (hX : IsDivset X) {u : P3}
    (hu : u ∈ verts X) (hloop : padd u u ∉ X) :
    ∃ v, HEdge X u v :=
  exists_HEdge_of_unlooped hX hu hloop

/-- Every vertex of `nonisolated X` has positive degree in `H`. -/
lemma nonisolated_pos_degree (X : Finset P3) {u : P3} (hu : u ∈ nonisolated X) :
    ∃ v, HEdge X u v := by
  classical
  have h := (Finset.mem_filter.mp hu).2
  obtain ⟨v, hv⟩ := h
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Paper 33, Lemma `lem:boxmatch`: the box reflections form loopy matchings,
their non-loop edges form the simple graph `H` of maximum degree `≤ c`, and
every unlooped vertex has positive degree in `H`. -/
theorem lem_boxmatch (X : Finset P3) (hX : IsDivset X) :
    (∀ w ∈ corners X, ∃ M : LoopyMatching X,
        M.S = (boxP w).filter (fun u => u ≠ pzero ∧ u ≠ w) ∧
        M.partner = (fun u => psub w u)) ∧
    (∀ u ∈ verts X, padd u u ∉ X → ∃ v, HEdge X u v) ∧
    (∀ u, (neighborSet X u).card ≤ (corners X).card) ∧
    (∀ u v, HEdge X u v → ∃ w ∈ corners X, u ∈ boxP w ∧ v = psub w u) ∧
    (∀ w ∈ corners X, ∀ u ∈ boxP w, u ≠ pzero → u ≠ w → u ≠ psub w u →
        HEdge X u (psub w u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact ⟨cornerBoxMatching X hX hw, rfl, rfl⟩
  · intro u hu hloop
    exact unlooped_degree_pos X hX hu hloop
  · intro u
    exact degree_H_le_corners X u
  · intro u v h
    obtain ⟨hw, hu, hv, _, _, _⟩ := HEdge_box_data h
    exact ⟨padd u v, hw, hu, hv⟩
  · intro w hw u hu hu0 huw hne
    exact box_pair_HEdge X hX hw hu hu0 huw hne

/-! ## `lem:degreematching` -/

/-- The covered vertex set `S` of a true matching has even cardinality. -/
lemma TrueMatching.S_card_even {V : Finset P3} {Adj : P3 → P3 → Prop}
    (M : TrueMatching V Adj) : Even M.S.card := by
  classical
  let Rep : Finset P3 := M.S.filter (fun x => encP x < encP (M.partner x))
  have hcover : M.S = Rep ∪ Rep.image M.partner := by
    ext x
    constructor
    · intro hxS
      have hxne : x ≠ M.partner x := fun h => M.hne x hxS h.symm
      have henc : encP x ≠ encP (M.partner x) := fun h => hxne (encP_injective h)
      by_cases hlt : encP x < encP (M.partner x)
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hxS, hlt⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hgt : encP (M.partner x) < encP x := by omega
        have hmem : M.partner x ∈ Rep := Finset.mem_filter.mpr ⟨M.hmem x hxS, by rwa [M.hinvol x hxS]⟩
        exact ⟨M.partner x, hmem, M.hinvol x hxS⟩
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · rw [Finset.mem_image] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact M.hmem y (Finset.mem_filter.mp hy).1
  have hdisj : Disjoint Rep (Rep.image M.partner) := by
    rw [Finset.disjoint_left]
    intro x hx hximg
    rw [Finset.mem_image] at hximg
    obtain ⟨y, hy, hyx⟩ := hximg
    have hxS : x ∈ M.S := (Finset.mem_filter.mp hx).1
    have hyS : y ∈ M.S := (Finset.mem_filter.mp hy).1
    have hltx : encP x < encP (M.partner x) := (Finset.mem_filter.mp hx).2
    have hlty : encP y < encP (M.partner y) := (Finset.mem_filter.mp hy).2
    have hpx : M.partner x = y := by rw [← hyx, M.hinvol y hyS]
    rw [hyx] at hlty
    rw [hpx] at hltx
    omega
  have himgcard : (Rep.image M.partner).card = Rep.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have haS : a ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hbS : b ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    calc a = M.partner (M.partner a) := (M.hinvol a haS).symm
      _ = M.partner (M.partner b) := by rw [hab]
      _ = b := M.hinvol b hbS
  rw [hcover, Finset.card_union_of_disjoint hdisj, himgcard]
  exact ⟨Rep.card, rfl⟩

lemma TrueMatching.two_mul_div_two_S {V : Finset P3} {Adj : P3 → P3 → Prop}
    (M : TrueMatching V Adj) :
    2 * (M.S.card / 2) = M.S.card :=
  Nat.two_mul_div_two_of_even (M.S_card_even)

/-- Paper 33, Lemma `lem:degreematching`, with the explicit no-isolated-vertex
hypothesis (the printed statement omits it; see REPORT.md erratum).  A true
matching covering `S` satisfies `2|V(H)| ≤ (c+1)|S|`, i.e. the number of
matching edges is at least `|V(H)|/(c+1)`. -/
theorem lem_degreematching_noiso (X : Finset P3) (c : ℕ)
    (hc : (corners X).card ≤ c)
    (hnoiso : ∀ u ∈ verts X, ∃ v ∈ verts X, HEdge X u v) :
    ∃ M : TrueMatching (verts X) (HEdge X),
      2 * (verts X).card ≤ (c + 1) * M.S.card := by
  classical
  have hdeg : ∀ u ∈ verts X, (adjSet (verts X) (HEdge X) u).card ≤ c := by
    intro u hu
    have hEq : adjSet (verts X) (HEdge X) u = neighborSet X u := by
      ext v
      simp [adjSet, neighborSet]
    rw [hEq]
    exact (neighborSet_card_le_corners X u).trans hc
  exact degree_bounded_matching_card (verts X) (HEdge X) c
    (fun u v h => HEdge_symm h) (fun u => HEdge_irrefl u) hdeg hnoiso

/-- Paper 33, Lemma `lem:degreematching`, corrected form after deleting
isolated vertices of `H`: the graph `H'` on `nonisolated X` has a matching
covering at least `2|V(H')|/(c+1)` vertices. -/
theorem lem_degreematching_isolated_deleted (X : Finset P3) :
    ∃ M : TrueMatching (nonisolated X) (HEdge X),
      2 * (nonisolated X).card ≤ ((corners X).card + 1) * M.S.card :=
  nonisolated_matching X (corners X).card le_rfl

/-- Paper 33, Lemma `lem:degreematching`, no-isolated version stated with the
matching edge count `|M| = |S|/2`: `|V(H)| ≤ (c+1)|M|`. -/
theorem lem_degreematching_noiso_edges (X : Finset P3) (c : ℕ)
    (hc : (corners X).card ≤ c)
    (hnoiso : ∀ u ∈ verts X, ∃ v ∈ verts X, HEdge X u v) :
    ∃ M : TrueMatching (verts X) (HEdge X),
      (verts X).card ≤ (c + 1) * (M.S.card / 2) := by
  obtain ⟨M, hM⟩ := lem_degreematching_noiso X c hc hnoiso
  refine ⟨M, ?_⟩
  have h2 := M.two_mul_div_two_S
  have hR : (c + 1) * M.S.card = 2 * ((c + 1) * (M.S.card / 2)) := by
    calc (c + 1) * M.S.card
        = (c + 1) * (2 * (M.S.card / 2)) := by rw [h2]
      _ = 2 * ((c + 1) * (M.S.card / 2)) := by ring
  have h' : 2 * (verts X).card ≤ 2 * ((c + 1) * (M.S.card / 2)) := by
    calc 2 * (verts X).card ≤ (c + 1) * M.S.card := hM
      _ = 2 * ((c + 1) * (M.S.card / 2)) := hR
  exact Nat.le_of_mul_le_mul_left h' (by norm_num)

/-- Paper 33, Lemma `lem:degreematching`, corrected isolated-deletion version
with matching edge count: `|V(H')| ≤ (c+1)|M|`. -/
theorem lem_degreematching_isolated_deleted_edges (X : Finset P3) :
    ∃ M : TrueMatching (nonisolated X) (HEdge X),
      (nonisolated X).card ≤ ((corners X).card + 1) * (M.S.card / 2) := by
  obtain ⟨M, hM⟩ := lem_degreematching_isolated_deleted X
  refine ⟨M, ?_⟩
  have h2 := M.two_mul_div_two_S
  have hR : ((corners X).card + 1) * M.S.card =
      2 * (((corners X).card + 1) * (M.S.card / 2)) := by
    calc ((corners X).card + 1) * M.S.card
        = ((corners X).card + 1) * (2 * (M.S.card / 2)) := by rw [h2]
      _ = 2 * (((corners X).card + 1) * (M.S.card / 2)) := by ring
  have h' : 2 * (nonisolated X).card ≤
      2 * (((corners X).card + 1) * (M.S.card / 2)) := by
    calc 2 * (nonisolated X).card ≤ ((corners X).card + 1) * M.S.card := hM
      _ = 2 * (((corners X).card + 1) * (M.S.card / 2)) := hR
  exact Nat.le_of_mul_le_mul_left h' (by norm_num)

/-! ## `thm:cornerbound` -/

/-- Paper 33, Theorem `thm:cornerbound`, matching bound:
`2 vm(G(X)) ≥ |V(G(X))|`. -/
theorem thm_cornerbound_verts (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X = 3) (hc : (corners X).card ≤ 3) :
    2 * vm X ≥ (verts X).card := by
  obtain ⟨L, hL⟩ := c_le_3_matching_bound X hX hc
  have hvm : L.S.card ≤ vm X := le_vm L
  omega

/-- Paper 33, Theorem `thm:cornerbound`, exact chain
`2 vm(G(X)) ≥ |V(G(X))| = m-1-c ≥ m-4 = D(X)` and `4 vm ≥ 2D`, plus
`0 ≤ margin X`. -/
theorem thm_cornerbound (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X = 3) (hc : (corners X).card ≤ 3) :
    2 * vm X ≥ (verts X).card ∧
    (verts X).card = X.card - 1 - (corners X).card ∧
    (verts X).card ≥ X.card - 4 ∧
    X.card - 4 = Dcount X ∧
    4 * vm X ≥ 2 * Dcount X ∧
    0 ≤ margin X := by
  have hverts : 2 * vm X ≥ (verts X).card :=
    thm_cornerbound_verts X hX hn1 hc
  have hvadd := verts_card_add hX
  have hpart := card_degree_partition hX
  have hsub : (verts X).card = X.card - 1 - (corners X).card := by omega
  have hge : (verts X).card ≥ X.card - 4 := by omega
  have hD : X.card - 4 = Dcount X := by omega
  have hRIT : 4 * vm X ≥ 2 * Dcount X := c_le_3_RIT X hX hn1 hc
  have hmar : 0 ≤ margin X := c_le_3_margin_nonneg X hX hn1 hc
  exact ⟨hverts, hsub, hge, hD, hRIT, hmar⟩

/-- Paper 33, Theorem `thm:cornerbound2page`: two-page analytic corner bound.
The hypothesis `hsupp` expresses that, after a coordinate permutation, `X` is
contained in `{x=0} ∪ {y=0}` (i.e. in the union of two coordinate planes). -/
theorem thm_cornerbound2page (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X = 3)
    (hsupp : (∀ u ∈ X, u.x = 0 ∨ u.y = 0) ∨
              (∀ u ∈ X, u.x = 0 ∨ u.z = 0) ∨
              (∀ u ∈ X, u.y = 0 ∨ u.z = 0)) :
    (corners X).card ≤ ⌊2 * Real.sqrt (X.card : ℝ) - 1⌋₊ :=
  cornerbound2page X hX hn1 hsupp

/-! ## `prop:sharpcornerfamilies`: the families `P_r` and `P_r^+` -/

/-- The extra point `(r+1,0,0)` of `P_r^+`. -/
def pNew (r : ℕ) : P3 := ⟨r + 1, 0, 0⟩

/-- `P_r^+ = P_r ∪ {(r+1,0,0)}`. -/
def PFamPlus (r : ℕ) : Finset P3 := insert (pNew r) (PFam r)

lemma mem_PFamPlus {r : ℕ} {u : P3} :
    u ∈ PFamPlus r ↔ u ∈ PFam r ∨ u = pNew r := by
  simp [PFamPlus, or_comm]

lemma pNew_not_mem_PFam (r : ℕ) : pNew r ∉ PFam r := by
  intro h
  have hdeg := PFam_deg_le h
  simp only [pNew, P3.x, P3.y, P3.z] at hdeg
  omega

/-- `|P_r^+| = r^2 + r + 2`. -/
theorem PFamPlus_card (r : ℕ) : (PFamPlus r).card = r * r + r + 2 := by
  rw [PFamPlus, Finset.card_insert_of_notMem (pNew_not_mem_PFam r), PFam_card]

/-- `P_r^+` is a divset. -/
lemma PFamPlus_isDivset (r : ℕ) (hr : 1 ≤ r) : IsDivset (PFamPlus r) := by
  classical
  constructor
  · exact Finset.mem_insert_of_mem (PFam_isDivset r hr).1
  · intro u hu v hvle
    rw [mem_PFamPlus] at hu ⊢
    rcases hu with huP | rfl
    · exact Or.inl ((PFam_isDivset r hr).2 u huP v hvle)
    · have hvy : v.y = 0 := by
        have := hvle.2.1; simp [pNew] at this; omega
      have hvz : v.z = 0 := by
        have := hvle.2.2; simp [pNew] at this; omega
      have hvxle : v.x ≤ r + 1 := by
        have := hvle.1; simp [pNew] at this; omega
      by_cases hx : v.x ≤ r
      · left
        apply Finset.mem_union_left
        rw [mem_pagePa_iff]
        exact ⟨hvy, by omega⟩
      · right
        apply P3.ext' <;> simp [pNew, hvy, hvz] <;> omega

/-- `|(P_r^+)_1| = 3` for `r ≥ 2`. -/
lemma PFamPlus_n1 (r : ℕ) (hr : 2 ≤ r) : n1 (PFamPlus r) = 3 := by
  have hfilter : (PFamPlus r).filter (fun u => u.x + u.y + u.z = 1) =
      (PFam r).filter (fun u => u.x + u.y + u.z = 1) := by
    ext u
    rw [PFamPlus, Finset.mem_filter, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hu | hu, hdeg⟩
      · exfalso
        rw [hu] at hdeg
        simp [pNew] at hdeg
        omega
      · exact ⟨hu, hdeg⟩
    · rintro ⟨hu, hdeg⟩
      exact ⟨Or.inr hu, hdeg⟩
  have h := congrArg Finset.card hfilter
  simpa [n1] using h.trans (PFam_n1 r hr)

/-- Corners of `P_r^+`: the new point `(r+1,0,0)` and the old corners of
`P_r` except `(r,0,0)`. -/
lemma PFamPlus_corners_iff (r : ℕ) (hr : 2 ≤ r) {u : P3} :
    u ∈ corners (PFamPlus r) ↔
      u = pNew r ∨ (u ∈ corners (PFam r) ∧ u ≠ (⟨r, 0, 0⟩ : P3)) := by
  classical
  constructor
  · intro hc
    rw [mem_corners] at hc
    obtain ⟨huX, hu0, hmax⟩ := hc
    rw [mem_PFamPlus] at huX
    rcases huX with huP | rfl
    · have hcP : u ∈ corners (PFam r) := by
        rw [mem_corners]
        refine ⟨huP, hu0, ?_⟩
        intro v hvP huv
        exact hmax v (Finset.mem_insert_of_mem hvP) huv
      refine Or.inr ⟨hcP, ?_⟩
      intro hEq
      subst hEq
      have hle : ple (⟨r, 0, 0⟩ : P3) (pNew r) := by
        simp [ple, pNew]
      have hne : (⟨r, 0, 0⟩ : P3) ≠ pNew r := by
        intro h
        have := congrArg P3.x h
        simp [pNew] at this
      exact hne (hmax (pNew r) (Finset.mem_insert_self _ _) hle).symm
    · exact Or.inl rfl
  · intro hcases
    rw [mem_corners]
    rcases hcases with rfl | ⟨hcP, hneR⟩
    · refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro h
        have := congrArg P3.x h
        simp [pNew, pzero] at this
      · intro v hvPlus hle
        rw [mem_PFamPlus] at hvPlus
        rcases hvPlus with hvP | rfl
        · have hdeg := PFam_deg_le hvP
          have hxle : (pNew r).x ≤ v.x := hle.1
          simp [pNew] at hxle hdeg
          omega
        · rfl
    · have hcP0 : u ∈ corners (PFam r) := hcP
      rw [mem_corners] at hcP
      obtain ⟨huP, hu0, hmaxP⟩ := hcP
      refine ⟨Finset.mem_insert_of_mem huP, hu0, ?_⟩
      intro v hvPlus hle
      rw [mem_PFamPlus] at hvPlus
      rcases hvPlus with hvP | rfl
      · exact hmaxP v hvP hle
      · have hy : u.y = 0 := by
          have := hle.2.1; simp [pNew] at this; omega
        have hz : u.z = 0 := by
          have := hle.2.2; simp [pNew] at this; omega
        have hx : u.x = r := by
          have hc := (PFam_corners_iff (r := r) hr).mp hcP0
          rcases hc with ⟨_, hdeg⟩ | ⟨_, hy1, _⟩
          · omega
          · omega
        have huEq : u = (⟨r, 0, 0⟩ : P3) := by
          apply P3.ext' <;> simp [hx, hy, hz]
        exact absurd huEq hneR

/-- `P_r^+` has `2r` corners for `r ≥ 2`. -/
theorem PFamPlus_corners (r : ℕ) (hr : 2 ≤ r) :
    (corners (PFamPlus r)).card = 2 * r := by
  classical
  have hset : corners (PFamPlus r) =
      insert (pNew r) ((corners (PFam r)).erase (⟨r, 0, 0⟩ : P3)) := by
    ext u
    rw [PFamPlus_corners_iff r hr, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨hc, hne⟩)
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_erase.mpr ⟨hne, hc⟩)
    · intro h
      rcases h with hNew | herase
      · exact Or.inl hNew
      · have h' := Finset.mem_erase.mp herase
        exact Or.inr ⟨h'.2, h'.1⟩
  have hnewnot : pNew r ∉ (corners (PFam r)).erase (⟨r, 0, 0⟩ : P3) := by
    intro h
    have hc := (Finset.mem_erase.mp h).2
    exact pNew_not_mem_PFam r (mem_corners.mp hc).1
  have hin : (⟨r, 0, 0⟩ : P3) ∈ corners (PFam r) := by
    rw [PFam_corners_iff (r := r) hr]
    left
    constructor
    · rfl
    · simp
  rw [hset, Finset.card_insert_of_notMem hnewnot,
    Finset.card_erase_of_mem hin, PFam_corners r hr]
  omega

/-- The integer form `i - (r+1)j - rk` modulo `r^2+r+2`, used for `P_r^+`. -/
def pphiPlusMod (r : ℕ) (u : P3) : ZMod (r * r + r + 2) :=
  (pphiInt r u : ZMod (r * r + r + 2))

lemma pphiInt_new (r : ℕ) : pphiInt r (pNew r) = (r : ℤ) + 1 := by
  simp [pphiInt, pNew]

lemma pphiInt_mem_PFam_bounds (r : ℕ) (hr : 2 ≤ r) {u : P3} (hu : u ∈ PFam r) :
    -((r : ℤ) * (r : ℤ)) ≤ pphiInt r u ∧ pphiInt r u ≤ (r : ℤ) := by
  have hr1 : 1 ≤ r := by omega
  rcases Finset.mem_union.mp hu with huA | huB
  · rw [mem_pagePa_iff] at huA
    rw [pphiInt_eq_valA huA.1]
    have hb := valA_bounds huA.1 huA.2
    exact hb
  · rw [mem_pagePb_iff hr1] at huB
    rw [pphiInt_eq_valB huB.1]
    have hb := valB_bounds hr1 huB.1 huB.2
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
    constructor <;> nlinarith

/-- `φ(i,j,k) = i - (r+1)j - rk mod r^2+r+2` is injective on `P_r^+`. -/
theorem PFamPlus_injective (r : ℕ) (hr : 2 ≤ r) :
    Set.InjOn (fun u => pphiPlusMod r u) (PFamPlus r : Set P3) := by
  classical
  intro u hu v hv heq
  have hu' : u ∈ PFamPlus r := Finset.mem_coe.mp hu
  have hv' : v ∈ PFamPlus r := Finset.mem_coe.mp hv
  rw [mem_PFamPlus] at hu' hv'
  have hm : 0 < r * r + r + 2 := by
    have : 0 < r := by omega
    nlinarith
  have hmZ : ((r * r + r + 2 : ℕ) : ℤ) = (r : ℤ) * (r : ℤ) + (r : ℤ) + 2 := by
    push_cast; ring
  dsimp only [pphiPlusMod] at heq
  have heq' : (pphiInt r u : ZMod (r * r + r + 2)) =
      (pphiInt r v : ZMod (r * r + r + 2)) := heq
  rcases hu' with huP | rfl
  · rcases hv' with hvP | rfl
    · -- both in P_r
      have hbu := pphiInt_mem_PFam_bounds r hr huP
      have hbv := pphiInt_mem_PFam_bounds r hr hvP
      have hInt : pphiInt r u = pphiInt r v := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [hmZ]; nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
        · rw [hmZ]; nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
      have heqOld : (pphiMod r u : ZMod (r * r + r + 1)) = pphiMod r v := by
        dsimp only [pphiMod]
        rw [hInt]
      exact PFam_injective r hr (Finset.mem_coe.mpr huP) (Finset.mem_coe.mpr hvP) heqOld
    · -- u in P_r, v = pNew
      have hbu := pphiInt_mem_PFam_bounds r hr huP
      rw [pphiInt_new] at heq'
      have hInt : pphiInt r u = (r : ℤ) + 1 := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [hmZ]; have := hbu.2; nlinarith
        · rw [hmZ]; have := hbu.1; nlinarith
      have := hbu.2
      omega
  · -- u = pNew
    rcases hv' with hvP | rfl
    · have hbv := pphiInt_mem_PFam_bounds r hr hvP
      rw [pphiInt_new] at heq'
      have hInt : (r : ℤ) + 1 = pphiInt r v := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [hmZ]; have := hbv.1; nlinarith
        · rw [hmZ]; have := hbv.1; nlinarith
      have := hbv.2
      omega
    · rfl

/-- Integer floor equivalence: if `(2r+1)^2 ≤ 4m < (2r+2)^2` and `m ≥ 1`, then
`floor(2√m - 1) = 2r`. -/
lemma nat_floor_two_sqrt_sub_one_eq {m r : ℕ} (hm0 : 0 < m)
    (hlo : (2 * r + 1) ^ 2 ≤ 4 * m)
    (hhi : 4 * m < (2 * r + 2) ^ 2) :
    ⌊2 * Real.sqrt (m : ℝ) - 1⌋₊ = 2 * r := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hsqrt0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hmR)]
    exact_mod_cast hm0
  have ha : 0 ≤ 2 * Real.sqrt (m : ℝ) - 1 := by linarith
  rw [Nat.floor_eq_iff ha]
  constructor
  · -- 2r ≤ 2√m - 1
    have hhalf : ((2 * r + 1 : ℕ) : ℝ) / 2 ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hmR)]
      have hcast : (((2 * r + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (m : ℝ) := by
        exact_mod_cast hlo
      nlinarith
    have hhalf2 : 2 * (r : ℝ) + 1 ≤ 2 * Real.sqrt (m : ℝ) := by
      have hc : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
      rw [hc] at hmul
      linarith
    have hcast : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  · -- 2√m - 1 < 2r + 1
    have hsqrt_lt : Real.sqrt (m : ℝ) < (r : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
      have hcast : (4 * m : ℝ) < (((2 * r + 2 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast hhi
      have hr : (((2 * r + 2 : ℕ) : ℝ)) = 2 * ((r : ℝ) + 1) := by
        push_cast; ring
      rw [hr] at hcast
      nlinarith
    have hcast : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hcast]
    linarith

/-- `P_r` attains the corner bound `C = 2r = floor(2√m - 1)`. -/
theorem PFam_corners_eq_floor (r : ℕ) (hr : 2 ≤ r) :
    (corners (PFam r)).card = ⌊2 * Real.sqrt ((PFam r).card : ℝ) - 1⌋₊ := by
  rw [PFam_corners r hr, PFam_card]
  have hm0 : 0 < r * r + r + 1 := by nlinarith
  have hfloor := nat_floor_two_sqrt_sub_one_eq (m := r * r + r + 1) (r := r) hm0 ?_ ?_
  · exact hfloor.symm
  · nlinarith
  · nlinarith

/-- `P_r^+` attains the corner bound `C = 2r = floor(2√m - 1)`. -/
theorem PFamPlus_corners_eq_floor (r : ℕ) (hr : 2 ≤ r) :
    (corners (PFamPlus r)).card = ⌊2 * Real.sqrt ((PFamPlus r).card : ℝ) - 1⌋₊ := by
  rw [PFamPlus_corners r hr, PFamPlus_card]
  have hm0 : 0 < r * r + r + 2 := by nlinarith
  have hfloor := nat_floor_two_sqrt_sub_one_eq (m := r * r + r + 2) (r := r) hm0 ?_ ?_
  · exact hfloor.symm
  · nlinarith
  · nlinarith

/-- The map `φ(i,j,k) = i-(r+1)j-rk mod r^2+r+1` is bijective on `P_r`. -/
theorem PFam_pphiMod_bij (r : ℕ) (hr : 2 ≤ r) :
    Set.BijOn (fun u => pphiMod r u) (PFam r : Set P3)
      (Set.univ : Set (ZMod (r * r + r + 1))) := by
  classical
  refine ⟨?_, PFam_injective r hr, ?_⟩
  · intro u hu
    exact Set.mem_univ _
  · intro y hy
    let S : Finset (ZMod (r * r + r + 1)) :=
      (PFam r).image (fun u => pphiMod r u)
    have hcardS : S.card = Fintype.card (ZMod (r * r + r + 1)) := by
      dsimp [S]
      rw [Finset.card_image_of_injOn (PFam_injective r hr)]
      rw [PFam_card, ZMod.card]
    have hS : S = Finset.univ := Finset.eq_univ_of_card S hcardS
    have hyS : y ∈ S := by rw [hS]; exact Finset.mem_univ y
    rw [Finset.mem_image] at hyS
    obtain ⟨u, hu, huy⟩ := hyS
    exact ⟨u, Finset.mem_coe.mp hu, huy⟩

/-- The map `φ(i,j,k) = i-(r+1)j-rk mod r^2+r+2` is bijective on `P_r^+`. -/
theorem PFamPlus_pphiPlusMod_bij (r : ℕ) (hr : 2 ≤ r) :
    Set.BijOn (fun u => pphiPlusMod r u) (PFamPlus r : Set P3)
      (Set.univ : Set (ZMod (r * r + r + 2))) := by
  classical
  refine ⟨?_, PFamPlus_injective r hr, ?_⟩
  · intro u hu
    exact Set.mem_univ _
  · intro y hy
    let S : Finset (ZMod (r * r + r + 2)) :=
      (PFamPlus r).image (fun u => pphiPlusMod r u)
    have hcardS : S.card = Fintype.card (ZMod (r * r + r + 2)) := by
      dsimp [S]
      rw [Finset.card_image_of_injOn (PFamPlus_injective r hr)]
      rw [PFamPlus_card, ZMod.card]
    have hS : S = Finset.univ := Finset.eq_univ_of_card S hcardS
    have hyS : y ∈ S := by rw [hS]; exact Finset.mem_univ y
    rw [Finset.mem_image] at hyS
    obtain ⟨u, hu, huy⟩ := hyS
    exact ⟨u, Finset.mem_coe.mp hu, huy⟩

/-- Paper 33, Proposition `prop:sharpcornerfamilies`: both `P_r` and `P_r^+`
have three coordinate vertices, `2r` corners, and attain the corner bound;
both displayed maps are bijective on their respective sets. -/
theorem prop_sharpcornerfamilies (r : ℕ) (hr : 2 ≤ r) :
    (PFam r).card = r * r + r + 1 ∧
    (PFamPlus r).card = r * r + r + 2 ∧
    n1 (PFam r) = 3 ∧
    n1 (PFamPlus r) = 3 ∧
    (corners (PFam r)).card = 2 * r ∧
    (corners (PFamPlus r)).card = 2 * r ∧
    (corners (PFam r)).card = ⌊2 * Real.sqrt ((PFam r).card : ℝ) - 1⌋₊ ∧
    (corners (PFamPlus r)).card = ⌊2 * Real.sqrt ((PFamPlus r).card : ℝ) - 1⌋₊ ∧
    Set.BijOn (fun u => pphiMod r u) (PFam r : Set P3)
      (Set.univ : Set (ZMod (r * r + r + 1))) ∧
    Set.BijOn (fun u => pphiPlusMod r u) (PFamPlus r : Set P3)
      (Set.univ : Set (ZMod (r * r + r + 2))) := by
  refine ⟨PFam_card r, PFamPlus_card r, PFam_n1 r hr, PFamPlus_n1 r hr,
    PFam_corners r hr, PFamPlus_corners r hr,
    PFam_corners_eq_floor r hr, PFamPlus_corners_eq_floor r hr,
    PFam_pphiMod_bij r hr, PFamPlus_pphiPlusMod_bij r hr⟩

end

end NumericalSemigroup.Paper33
