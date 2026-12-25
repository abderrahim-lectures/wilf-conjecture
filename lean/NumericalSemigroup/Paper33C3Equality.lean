import NumericalSemigroup.Paper33Equality

/-!
# Paper 33 — Theorem `thm:c3equality` (all-size `c = 3` equality classification)

This module formalizes Theorem `thm:c3equality` of
`papers/wilf-etame-rit-n3.tex` (v4):

> Let `X ⊂ ℕ³` be a finite nonempty divset with `|X₁| = 3` and exactly three
> maximal monomials `w₁,w₂,w₃`. Then `M(X) = 0` if and only if, after a
> coordinate permutation, `X = P_d` for some `d ∈ ℕ³`.

The forward direction is the paper's degree/`K_{1,3}` + fixed-point elimination
argument, formalized in full.  The converse direction uses the invariant
computation `M(P_d) = 0` of Theorem `thm:pdfamily`, isolated as the named
explicit bridge `Prop` `PFamilyMarginBridge` below.

## Conventions and erratum

The paper writes `w_i = 2d + e_i` for the corners of `P_d` in
`thm:pdfamily` and at the end of `thm:c3equality`.  That display is
inconsistent with the block decomposition
`P_d = C ⊔ (C+p_1e_1) ⊔ (C+p_2e_2) ⊔ (C+p_3e_3)` (`C=[0,d]`, `p_i=d_i+1`):
the c3Box `[0,d+p_ie_i]` has coordinate `i` equal to `2d_i+1` and its other
coordinates equal to `d_t` (not `2d_t`).  The proof of `thm:c3equality` itself
derives `w_i = d + a_i e_i`, `a_i = d_i + 1 = p_i`, i.e. `w_i = d + p_i e_i`.
We therefore define `wc d i = d + (d_i+1) e_i` and `c3Pd d = ⋃_i [0, wc d i]`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-! ## Boxes, the equality family `P_d`, and coordinate permutations -/

/-- Coordinate `i : Fin 3` of a point of `ℕ³`. -/
def coord3 (u : P3) (i : Fin 3) : ℕ :=
  if i = 0 then u.x else if i = 1 then u.y else u.z

/-- Build a point of `ℕ³` from its three coordinates indexed by `Fin 3`. -/
def ofCoord3 (f : Fin 3 → ℕ) : P3 := ⟨f 0, f 1, f 2⟩

@[simp] lemma coord3_zero (u : P3) : coord3 u 0 = u.x := by simp [coord3]
@[simp] lemma coord3_one (u : P3) : coord3 u 1 = u.y := by simp [coord3]
@[simp] lemma coord3_two (u : P3) : coord3 u 2 = u.z := by simp [coord3]

lemma coord3_ofCoord3 (f : Fin 3 → ℕ) (i : Fin 3) : coord3 (ofCoord3 f) i = f i := by
  fin_cases i <;> simp [coord3, ofCoord3]

lemma ofCoord3_coord3 (u : P3) : ofCoord3 (fun i => coord3 u i) = u := by
  apply P3.ext' <;> simp [ofCoord3]

lemma ext_of_coord3_eq {u v : P3} (h : ∀ i : Fin 3, coord3 u i = coord3 v i) : u = v := by
  apply P3.ext'
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2

lemma ple_iff_coord3 {u v : P3} : ple u v ↔ ∀ i : Fin 3, coord3 u i ≤ coord3 v i := by
  constructor
  · intro h i
    fin_cases i <;> simp [coord3, ple] at h ⊢ <;> omega
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩

lemma coord3_padd (u v : P3) (i : Fin 3) :
    coord3 (padd u v) i = coord3 u i + coord3 v i := by
  fin_cases i <;> simp [coord3, padd]

lemma coord3_psub (u v : P3) (i : Fin 3) :
    coord3 (psub u v) i = coord3 u i - coord3 v i := by
  fin_cases i <;> simp [coord3, psub]

lemma coord3_pzero (i : Fin 3) : coord3 pzero i = 0 := by
  fin_cases i <;> simp [coord3, pzero]

lemma coord3_psmul (k : ℕ) (u : P3) (i : Fin 3) :
    coord3 (psmul k u) i = k * coord3 u i := by
  fin_cases i <;> simp [coord3, psmul]

/-- The c3Box `[0,w] = {u : ℕ³ : u ≤ w}`. -/
def c3Box (w : P3) : Finset P3 :=
  ((Finset.range (w.x + 1)) ×ˢ
    ((Finset.range (w.y + 1)) ×ˢ (Finset.range (w.z + 1)))).image
    (fun t : ℕ × ℕ × ℕ => (⟨t.1, t.2.1, t.2.2⟩ : P3))

lemma c3MemBox {w u : P3} : u ∈ c3Box w ↔ ple u w := by
  unfold c3Box
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b, c⟩, ht, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at ht
    have hx : u.x = a := by simpa using (congrArg P3.x h).symm
    have hy : u.y = b := by simpa using (congrArg P3.y h).symm
    have hz : u.z = c := by simpa using (congrArg P3.z h).symm
    obtain ⟨ha, hb, hc⟩ := ht
    exact ⟨by omega, by omega, by omega⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(u.x, u.y, u.z), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · apply P3.ext' <;> simp

lemma card_box (w : P3) :
    (c3Box w).card = (w.x + 1) * (w.y + 1) * (w.z + 1) := by
  unfold c3Box
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_product]
    ring
  · intro a b h
    have hx : a.1 = b.1 := by simpa using congrArg P3.x h
    have hy : a.2.1 = b.2.1 := by simpa using congrArg P3.y h
    have hz : a.2.2 = b.2.2 := by simpa using congrArg P3.z h
    rcases a with ⟨ax, ay, az⟩
    rcases b with ⟨bx, by_, bz⟩
    simp only at hx hy hz
    simp [hx, hy, hz]

lemma c3PzeroMemBox (w : P3) : pzero ∈ c3Box w := by
  rw [c3MemBox]; simp [ple, pzero]

/-- The corner `d + (d_i+1) e_i` of the equality family `P_d`. -/
def wc (d : P3) (i : Fin 3) : P3 :=
  ofCoord3 (fun j => coord3 d j + if j = i then coord3 d j + 1 else 0)

lemma coord3_wc (d : P3) (i j : Fin 3) :
    coord3 (wc d i) j = coord3 d j + if j = i then coord3 d j + 1 else 0 := by
  rw [wc, coord3_ofCoord3]

lemma wc_gt_at (d : P3) (i : Fin 3) : coord3 (wc d i) i > coord3 d i := by
  rw [coord3_wc]; simp

lemma wc_eq_outside (d : P3) (i j : Fin 3) (hji : j ≠ i) :
    coord3 (wc d i) j = coord3 d j := by
  rw [coord3_wc]; simp [hji]

/-- The equality family `P_d = ⋃_{i=1}^3 [0, d + (d_i+1) e_i]`. -/
def c3Pd (d : P3) : Finset P3 :=
  (Finset.univ : Finset (Fin 3)).biUnion (fun i => c3Box (wc d i))

lemma c3MemPd {d u : P3} :
    u ∈ c3Pd d ↔ ∃ i : Fin 3, ple u (wc d i) := by
  unfold c3Pd
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, (c3MemBox).mp hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_univ _, (c3MemBox).mpr hi⟩

/-- `D = |C| = ∏ (d_i+1)` for the parameter c3Box `C = [0,d]`. -/
def Dval (d : P3) : ℕ := (d.x + 1) * (d.y + 1) * (d.z + 1)

/-! ### Coordinate permutations -/

/-- Coordinate permutation action on `ℕ³`: coordinate `i` of `permP σ u` is
coordinate `σ i` of `u`. -/
def permP (σ : Equiv.Perm (Fin 3)) (u : P3) : P3 :=
  ofCoord3 (fun i => coord3 u (σ i))

lemma coord3_permP (σ : Equiv.Perm (Fin 3)) (u : P3) (i : Fin 3) :
    coord3 (permP σ u) i = coord3 u (σ i) := by
  rw [permP, coord3_ofCoord3]

lemma permP_pzero (σ : Equiv.Perm (Fin 3)) : permP σ pzero = pzero := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_permP, coord3_pzero, coord3_pzero]

lemma permP_symm_apply (σ : Equiv.Perm (Fin 3)) (u : P3) :
    permP σ (permP σ.symm u) = u := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_permP, coord3_permP]
  simp

lemma permP_apply_symm (σ : Equiv.Perm (Fin 3)) (u : P3) :
    permP σ.symm (permP σ u) = u := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_permP, coord3_permP]
  simp

lemma permP_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (permP σ) := by
  intro u v h
  apply ext_of_coord3_eq; intro i
  have h' := congrArg (fun w => coord3 w (σ.symm i)) h
  rw [coord3_permP, coord3_permP] at h'
  simpa using h'

lemma permP_one (u : P3) : permP (1 : Equiv.Perm (Fin 3)) u = u := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_permP]; simp

lemma padd_permP (σ : Equiv.Perm (Fin 3)) (u v : P3) :
    permP σ (padd u v) = padd (permP σ u) (permP σ v) := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_permP, coord3_padd, coord3_padd, coord3_permP, coord3_permP]

lemma psub_permP (σ : Equiv.Perm (Fin 3)) (u v : P3) :
    permP σ (psub u v) = psub (permP σ u) (permP σ v) := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_permP, coord3_psub, coord3_psub, coord3_permP, coord3_permP]

lemma ple_permP {σ : Equiv.Perm (Fin 3)} {u v : P3} :
    ple (permP σ u) (permP σ v) ↔ ple u v := by
  rw [ple_iff_coord3, ple_iff_coord3]
  constructor
  · intro h i
    have := h (σ.symm i)
    rw [coord3_permP, coord3_permP] at this
    simpa using this
  · intro h i
    rw [coord3_permP, coord3_permP]
    exact h (σ i)

lemma ple_permP_iff {σ : Equiv.Perm (Fin 3)} {u v : P3} :
    ple (permP σ u) v ↔ ple u (permP σ.symm v) := by
  have hv : v = permP σ (permP σ.symm v) := (permP_symm_apply σ v).symm
  conv_lhs => rw [hv]
  exact ple_permP

lemma ple_permP_iff' {σ : Equiv.Perm (Fin 3)} {u v : P3} :
    ple u (permP σ v) ↔ ple (permP σ.symm u) v := by
  have hu : u = permP σ (permP σ.symm u) := (permP_symm_apply σ u).symm
  conv_lhs => rw [hu]
  exact ple_permP

lemma mem_box_permP {σ : Equiv.Perm (Fin 3)} {w u : P3} :
    permP σ u ∈ c3Box w ↔ u ∈ c3Box (permP σ.symm w) := by
  rw [c3MemBox, c3MemBox]
  exact ple_permP_iff

lemma permP_wc (σ : Equiv.Perm (Fin 3)) (d : P3) (i : Fin 3) :
    permP σ (wc d i) = wc (permP σ d) (σ.symm i) := by
  apply ext_of_coord3_eq; intro j
  rw [coord3_permP, coord3_wc, coord3_wc]
  have h1 : coord3 (permP σ d) j = coord3 d (σ j) := coord3_permP σ d j
  rw [h1]
  have h2 : (σ j = i) ↔ (j = σ.symm i) := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  simp only [h2, add_comm]

/-- Image of a finset under a coordinate permutation. -/
def c3PermFinset (σ : Equiv.Perm (Fin 3)) (X : Finset P3) : Finset P3 :=
  X.image (permP σ)

lemma c3MemPermFinset {σ : Equiv.Perm (Fin 3)} {X : Finset P3} {u : P3} :
    u ∈ c3PermFinset σ X ↔ permP σ.symm u ∈ X := by
  unfold c3PermFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [permP_apply_symm]
    exact hx
  · intro hu
    exact ⟨permP σ.symm u, hu, permP_symm_apply σ u⟩

lemma permFinset_symm_permFinset (σ : Equiv.Perm (Fin 3)) (X : Finset P3) :
    c3PermFinset σ.symm (c3PermFinset σ X) = X := by
  ext u
  rw [c3MemPermFinset, c3MemPermFinset]
  simp only [Equiv.symm_symm]
  rw [permP_apply_symm]

lemma permFinset_one (X : Finset P3) :
    c3PermFinset (1 : Equiv.Perm (Fin 3)) X = X := by
  ext u
  rw [c3MemPermFinset]
  show permP (1 : Equiv.Perm (Fin 3)) u ∈ X ↔ u ∈ X
  rw [permP_one]

lemma permFinset_Pd (σ : Equiv.Perm (Fin 3)) (d : P3) :
    c3PermFinset σ (c3Pd d) = c3Pd (permP σ d) := by
  ext u
  rw [c3MemPermFinset, c3MemPd, c3MemPd]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨σ.symm i, ?_⟩
    rw [← permP_wc σ d i]
    exact (ple_permP_iff' (σ := σ) (u := u) (v := wc d i)).mpr hi
  · rintro ⟨j, hj⟩
    refine ⟨σ j, ?_⟩
    have hw : wc (permP σ d) j = permP σ (wc d (σ j)) := by
      rw [permP_wc]; simp
    rw [hw] at hj
    exact (ple_permP_iff' (σ := σ) (u := u) (v := wc d (σ j))).mp hj

/-- The `P_d` invariant of Theorem `thm:pdfamily` used in the converse:
`M(P_d) = 0` for every parameter `d`.  This is the named explicit bridge
`Prop`; it is supplied by the `equality` workstream (`thm:pdfamily`) when
available. -/
def PFamilyMarginBridge : Prop :=
  ∀ d : P3, margin (c3Pd d) = 0

/-! ## Basic divset / c3Box / corner facts -/

section BasicDivset

lemma ple_refl (u : P3) : ple u u := ⟨le_rfl, le_rfl, le_rfl⟩

lemma ple_trans {u v w : P3} (h1 : ple u v) (h2 : ple v w) : ple u w :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, le_trans h1.2.2 h2.2.2⟩

lemma ple_self_padd_left (u v : P3) : ple u (padd u v) := by
  simp [ple, padd]

lemma ple_self_padd_right (u v : P3) : ple v (padd u v) := by
  simp [ple, padd]

lemma ple_padd_congr {a b c d : P3} (h1 : ple a c) (h2 : ple b d) :
    ple (padd a b) (padd c d) := by
  simp [ple, padd] at h1 h2 ⊢
  omega

lemma padd_left_cancel {a b c : P3} (h : padd c a = padd c b) : a = b := by
  apply ext_of_coord3_eq; intro i
  have hi := congrArg (fun w => coord3 w i) h
  rw [coord3_padd, coord3_padd] at hi
  omega

lemma padd_eq_self_iff {a b : P3} : padd a b = a ↔ b = pzero := by
  constructor
  · intro h
    apply ext_of_coord3_eq; intro i
    have hi := congrArg (fun w => coord3 w i) h
    rw [coord3_padd] at hi
    rw [coord3_pzero]
    omega
  · rintro rfl
    apply ext_of_coord3_eq; intro i
    rw [coord3_padd, coord3_pzero]
    omega

lemma c3BoxSubsetOfCorner {X : Finset P3} (hX : IsDivset X) {w : P3} (hw : w ∈ corners X) :
    c3Box w ⊆ X := by
  intro u hu
  exact hX.2 w (mem_corners.mp hw).1 u (c3MemBox.mp hu)

lemma divset_eq_biUnion_boxes {X : Finset P3} (hX : IsDivset X)
    (hC : (corners X).Nonempty) :
    X = (corners X).biUnion c3Box := by
  apply Finset.Subset.antisymm
  · intro u hu
    by_cases h0 : u = pzero
    · obtain ⟨w, hw⟩ := hC
      exact Finset.mem_biUnion.mpr ⟨w, hw, by rw [h0]; exact c3PzeroMemBox w⟩
    · obtain ⟨w, hwC, huw⟩ := exists_corner_ge hX hu h0
      exact Finset.mem_biUnion.mpr ⟨w, hwC, (c3MemBox).mpr huw⟩
  · intro u hu
    obtain ⟨w, hwC, huw⟩ := Finset.mem_biUnion.mp hu
    exact hX.2 w (mem_corners.mp hwC).1 u (c3MemBox.mp huw)

lemma mem_box_corner_nonempty {X : Finset P3} (hX : IsDivset X)
    (hC : (corners X).Nonempty) {u : P3} (hu : u ∈ X) :
    ∃ w ∈ corners X, u ∈ c3Box w := by
  by_cases h0 : u = pzero
  · obtain ⟨w, hw⟩ := hC
    exact ⟨w, hw, by rw [h0]; exact c3PzeroMemBox w⟩
  · obtain ⟨w, hwC, huw⟩ := exists_corner_ge hX hu h0
    exact ⟨w, hwC, (c3MemBox).mpr huw⟩

/-! ### Corner-c3Box cover counts and the degree identity -/

/-- `cCard X u` is the number of corner boxes containing `u`. -/
def cCard (X : Finset P3) (u : P3) : ℕ :=
  ((corners X).filter (fun w => u ∈ c3Box w)).card

/-- `fCard X u` is the number of corner boxes in which `u` is the fixed point
`2u = w` of the complement involution. -/
def fCard (X : Finset P3) (u : P3) : ℕ :=
  ((corners X).filter (fun w => padd u u = w)).card

lemma cCard_le_corners (X : Finset P3) (u : P3) :
    cCard X u ≤ (corners X).card := Finset.card_filter_le _ _

lemma fCard_le_one (X : Finset P3) (u : P3) : fCard X u ≤ 1 := by
  rw [fCard, Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact ha.2.symm.trans hb.2

lemma fCard_eq_one_iff {X : Finset P3} {u : P3} :
    fCard X u = 1 ↔ ∃ w ∈ corners X, padd u u = w := by
  rw [fCard, Finset.card_eq_one]
  constructor
  · rintro ⟨w, hw_eq⟩
    have hw : w ∈ (corners X).filter (fun w => padd u u = w) := by
      rw [hw_eq]; simp
    rw [Finset.mem_filter] at hw
    exact ⟨w, hw.1, hw.2⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w, ?_⟩
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hz⟩; exact hz.symm.trans h
    · intro hz; subst hz; exact ⟨hw, h⟩

lemma fCard_eq_zero_iff {X : Finset P3} {u : P3} :
    fCard X u = 0 ↔ ∀ w ∈ corners X, padd u u ≠ w := by
  rw [fCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h w hw heq
    exact h w (Finset.mem_filter.mpr ⟨hw, heq⟩)
  · intro h w hw
    rw [Finset.mem_filter] at hw
    exact h w hw.1 hw.2

lemma fixed_mem_box {X : Finset P3} {u w : P3} (hw : w ∈ corners X)
    (h : padd u u = w) : u ∈ c3Box w := by
  rw [c3MemBox, ← h]
  exact ple_self_padd_left u u

/-- The complement partner `w - u` of `u ∈ [0,w]` is a vertex whenever `u` is. -/
lemma psub_mem_verts {X : Finset P3} (hX : IsDivset X) {w u : P3}
    (hw : w ∈ corners X) (huV : u ∈ verts X) (huw : u ∈ c3Box w) :
    psub w u ∈ verts X := by
  have hu_mem := mem_verts.mp huV
  obtain ⟨huX, hu0, _⟩ := hu_mem
  have huw' : ple u w := c3MemBox.mp huw
  obtain ⟨hwX, hw0, hwmax⟩ := mem_corners.mp hw
  have hvX : psub w u ∈ X := hX.2 w hwX _ (psub_le_right huw')
  have hv0 : psub w u ≠ pzero := by
    intro hz
    have hwu : w = u := (psub_eq_zero huw').mp hz
    have hnotc : u ∉ corners X :=
      (vertex_iff_not_max hX huX hu0).mp (mem_verts.mp huV)
    exact hnotc (hwu ▸ hw)
  have hvnotc : psub w u ∉ corners X := by
    intro hvc
    have hvw : ple (psub w u) w := psub_le_right huw'
    have hw_eq : w = psub w u := (mem_corners.mp hvc).2.2 w hwX hvw
    have hu0' : u = pzero := by
      apply ext_of_coord3_eq; intro i
      have hcoord := congrArg (fun z => coord3 z i) hw_eq
      rw [coord3_psub] at hcoord
      have hle : coord3 u i ≤ coord3 w i := (ple_iff_coord3.mp huw') i
      rw [coord3_pzero]
      omega
    exact hu0 hu0'
  have hisV : isVertex X (psub w u) := by
    refine ⟨hvX, hv0, u, huX, hu0, ?_⟩
    change padd (psub w u) u ∈ X
    rw [padd_comm, padd_psub huw']
    exact hwX
  exact (mem_verts).mpr hisV

/-- For a non-fixed point `u ∈ [0,w] ∩ V`, the pair `{u, w-u}` is a true edge. -/
lemma psub_HEdge {X : Finset P3} (hX : IsDivset X) {w u : P3}
    (hw : w ∈ corners X) (huV : u ∈ verts X) (huw : u ∈ c3Box w)
    (hnotfix : padd u u ≠ w) :
    HEdge X u (psub w u) := by
  have huw' : ple u w := c3MemBox.mp huw
  have hvV := psub_mem_verts hX hw huV huw
  have hsum : padd u (psub w u) = w := padd_psub huw'
  have hne : u ≠ psub w u := by
    intro h
    apply hnotfix
    exact (congrArg (fun z => padd u z) h).trans hsum
  exact ⟨huV, hvV, hne, by rw [hsum]; exact hw⟩

/-- The neighbours of `u ∈ V` in the corner-pair graph are exactly the
complement partners `w-u` over the boxes containing `u` in which `u` is not
fixed. -/
lemma neighborSet_eq_image_psub {X : Finset P3} (hX : IsDivset X) {u : P3}
    (huV : u ∈ verts X) :
    neighborSet X u =
      ((corners X).filter (fun w => u ∈ c3Box w ∧ padd u u ≠ w)).image
        (fun w => psub w u) := by
  classical
  ext v
  rw [Finset.mem_image]
  constructor
  · intro hv
    have hv' := Finset.mem_filter.mp hv
    obtain ⟨hvV, hE⟩ := hv'
    obtain ⟨huV', hvV', huvne, hsumC⟩ := hE
    have hubox : u ∈ c3Box (padd u v) := c3MemBox.mpr (ple_self_padd_left u v)
    have hnotfix : padd u u ≠ padd u v := by
      intro h
      exact huvne (padd_left_cancel h)
    refine ⟨padd u v, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hsumC, hubox, hnotfix⟩
    · apply ext_of_coord3_eq; intro i
      rw [coord3_psub, coord3_padd]
      omega
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw
    obtain ⟨hwC, huw, hnotfix⟩ := hw
    have hE := psub_HEdge hX hwC huV huw hnotfix
    exact Finset.mem_filter.mpr ⟨hE.2.1, hE⟩

/-- Degree identity: `c(u) = deg_H(u) + f(u)` for every vertex `u`. -/
lemma cCard_eq_neighbor_card_add_fCard {X : Finset P3} (hX : IsDivset X) {u : P3}
    (huV : u ∈ verts X) :
    cCard X u = (neighborSet X u).card + fCard X u := by
  classical
  set F : Finset P3 := (corners X).filter (fun w => u ∈ c3Box w) with hF
  set F0 : Finset P3 := (corners X).filter (fun w => padd u u = w) with hF0
  set T : Finset P3 :=
    (corners X).filter (fun w => u ∈ c3Box w ∧ padd u u ≠ w) with hT
  have hF0sub : F0 ⊆ F := by
    intro w hw
    rw [hF0, Finset.mem_filter] at hw
    rw [hF, Finset.mem_filter]
    exact ⟨hw.1, fixed_mem_box hw.1 hw.2⟩
  have hT_eq : T = F \ F0 := by
    ext w
    rw [hT, hF, hF0, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_filter]
    constructor
    · rintro ⟨hwC, hbox, hne⟩
      exact ⟨⟨hwC, hbox⟩, fun h => hne h.2⟩
    · rintro ⟨⟨hwC, hbox⟩, hnot⟩
      exact ⟨hwC, hbox, fun heq => hnot ⟨hwC, heq⟩⟩
  have hcardF : F.card = T.card + F0.card := by
    rw [hT_eq]
    exact (Finset.card_sdiff_add_card_eq_card hF0sub).symm
  have hneigh := neighborSet_eq_image_psub hX huV
  have hcardT : T.card = (neighborSet X u).card := by
    rw [hneigh]
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' : a ∈ corners X ∧ u ∈ c3Box a := by
      have hthis : a ∈ (corners X).filter (fun w => u ∈ c3Box w ∧ padd u u ≠ w) :=
        Finset.mem_coe.mp ha
      rw [Finset.mem_filter] at hthis
      exact ⟨hthis.1, hthis.2.1⟩
    have hb' : b ∈ corners X ∧ u ∈ c3Box b := by
      have hthis : b ∈ (corners X).filter (fun w => u ∈ c3Box w ∧ padd u u ≠ w) :=
        Finset.mem_coe.mp hb
      rw [Finset.mem_filter] at hthis
      exact ⟨hthis.1, hthis.2.1⟩
    have halea : ple u a := c3MemBox.mp ha'.2
    have hlebe : ple u b := c3MemBox.mp hb'.2
    calc a = padd u (psub a u) := (padd_psub halea).symm
         _ = padd u (psub b u) := congrArg (padd u) hab
         _ = b := padd_psub hlebe
  change F.card = (neighborSet X u).card + F0.card
  rw [hcardF, hcardT]

/-! ## Double counting and the `K_{1,3}` rerouting step -/

lemma reroute5
    {V : Finset P3} {Adj : P3 → P3 → Prop}
    (M : TrueMatching V Adj)
    {c l c' l' u v : P3}
    (hcS : c ∈ M.S) (hlS : l ∈ M.S) (hc'S : c' ∈ M.S) (hl'S : l' ∈ M.S)
    (hcl : M.partner c = l) (hc'l' : M.partner c' = l')
    (hcc' : c ≠ c') (hcl' : c ≠ l') (hlc' : l ≠ c') (hll' : l ≠ l')
    (huV : u ∈ V) (hvV : v ∈ V) (huS : u ∉ M.S) (hvS : v ∉ M.S) (huv : u ≠ v)
    (hsym : ∀ a b, Adj a b → Adj b a)
    (huc_adj : Adj u c) (hll'_adj : Adj l l') (hc'v_adj : Adj c' v) :
    ∃ M' : TrueMatching V Adj, M'.S.card = M.S.card + 2 := by
  classical
  -- involutivity on the four matched points
  have hlc : M.partner l = c := by
    rw [← hcl, M.hinvol c hcS]
  have hl'c' : M.partner l' = c' := by
    rw [← hc'l', M.hinvol c' hc'S]
  have hcl_ne : c ≠ l := by
    intro h; apply M.hne c hcS; apply hcl.trans; exact h.symm
  have hc'l'_ne : c' ≠ l' := by
    intro h; apply M.hne c' hc'S; apply hc'l'.trans; exact h.symm
  -- all six points are pairwise distinct
  have huc_ne : u ≠ c := fun h => huS (h ▸ hcS)
  have hul_ne : u ≠ l := fun h => huS (h ▸ hlS)
  have huc'_ne : u ≠ c' := fun h => huS (h ▸ hc'S)
  have hul'_ne : u ≠ l' := fun h => huS (h ▸ hl'S)
  have hvc_ne : v ≠ c := fun h => hvS (h ▸ hcS)
  have hvl_ne : v ≠ l := fun h => hvS (h ▸ hlS)
  have hvc'_ne : v ≠ c' := fun h => hvS (h ▸ hc'S)
  have hvl'_ne : v ≠ l' := fun h => hvS (h ▸ hl'S)
  let P : P3 → P3 := fun w =>
    if w = u then c
    else if w = c then u
    else if w = l then l'
    else if w = l' then l
    else if w = c' then v
    else if w = v then c'
    else M.partner w
  have hP_u : P u = c := by simp [P]
  have hP_c : P c = u := by simp [P, huc_ne.symm]
  have hP_l : P l = l' := by simp [P, hul_ne.symm, hcl_ne.symm]
  have hP_l' : P l' = l := by simp [P, hul'_ne.symm, hcl'.symm, hll'.symm]
  have hP_c' : P c' = v := by simp [P, huc'_ne.symm, hcc'.symm, hlc'.symm, hc'l'_ne]
  have hP_v : P v = c' := by
    simp [P, huv.symm, hvc_ne, hvl_ne, hvc'_ne, hvl'_ne]
  have hP_other : ∀ w ∈ M.S, w ≠ c → w ≠ l → w ≠ c' → w ≠ l' → P w = M.partner w := by
    intro w hw hwc hwl hwc' hwl'
    have hwu : w ≠ u := fun h => huS (h ▸ hw)
    have hwv : w ≠ v := fun h => hvS (h ▸ hw)
    simp [P, hwu, hwc, hwl, hwc', hwl', hwv]
  have hP_other_inv : ∀ w ∈ M.S, w ≠ c → w ≠ l → w ≠ c' → w ≠ l' → P (M.partner w) = w := by
    intro w hw hwc hwl hwc' hwl'
    have hpS : M.partner w ∈ M.S := M.hmem w hw
    have hp_u : M.partner w ≠ u := fun h => huS (h ▸ hpS)
    have hp_v : M.partner w ≠ v := fun h => hvS (h ▸ hpS)
    have hp_c : M.partner w ≠ c := by
      intro h; apply hwl; rw [← M.hinvol w hw, h, hcl]
    have hp_l : M.partner w ≠ l := by
      intro h; apply hwc; rw [← M.hinvol w hw, h, hlc]
    have hp_c' : M.partner w ≠ c' := by
      intro h; apply hwl'; rw [← M.hinvol w hw, h, hc'l']
    have hp_l' : M.partner w ≠ l' := by
      intro h; apply hwc'; rw [← M.hinvol w hw, h, hl'c']
    simp [P, hp_u, hp_v, hp_c, hp_l, hp_c', hp_l']
    exact M.hinvol w hw
  refine ⟨{
    S := insert u (insert v M.S)
    partner := P
    hS := ?_
    hmem := ?_
    hinvol := ?_
    hne := ?_
    hadj := ?_ }, ?_⟩
  · -- hS
    intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu]; exact huV
    · rw [hwv]; exact hvV
    · exact M.hS w hw
  · -- hmem
    intro w hw
    simp only [Finset.mem_insert] at hw ⊢
    rcases hw with hwu | hwv | hw
    · rw [hwu, hP_u]; exact Or.inr (Or.inr hcS)
    · rw [hwv, hP_v]; exact Or.inr (Or.inr hc'S)
    · by_cases hwc : w = c
      · rw [hwc, hP_c]; exact Or.inl rfl
      · by_cases hwl : w = l
        · rw [hwl, hP_l]; exact Or.inr (Or.inr hl'S)
        · by_cases hwc' : w = c'
          · rw [hwc', hP_c']; exact Or.inr (Or.inl rfl)
          · by_cases hwl' : w = l'
            · rw [hwl', hP_l']; exact Or.inr (Or.inr hlS)
            · rw [hP_other w hw hwc hwl hwc' hwl']
              exact Or.inr (Or.inr (M.hmem w hw))
  · -- hinvol
    intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu, hP_u, hP_c]
    · rw [hwv, hP_v, hP_c']
    · by_cases hwc : w = c
      · rw [hwc, hP_c, hP_u]
      · by_cases hwl : w = l
        · rw [hwl, hP_l, hP_l']
        · by_cases hwc' : w = c'
          · rw [hwc', hP_c', hP_v]
          · by_cases hwl' : w = l'
            · rw [hwl', hP_l', hP_l]
            · rw [hP_other w hw hwc hwl hwc' hwl', hP_other_inv w hw hwc hwl hwc' hwl']
  · -- hne
    intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu, hP_u]; exact huc_ne.symm
    · rw [hwv, hP_v]; exact hvc'_ne.symm
    · by_cases hwc : w = c
      · rw [hwc, hP_c]; exact huc_ne
      · by_cases hwl : w = l
        · rw [hwl, hP_l]; exact hll'.symm
        · by_cases hwc' : w = c'
          · rw [hwc', hP_c']; exact hvc'_ne
          · by_cases hwl' : w = l'
            · rw [hwl', hP_l']; exact hll'
            · rw [hP_other w hw hwc hwl hwc' hwl']; exact M.hne w hw
  · -- hadj
    intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu, hP_u]; exact huc_adj
    · rw [hwv, hP_v]; exact hsym c' v hc'v_adj
    · by_cases hwc : w = c
      · rw [hwc, hP_c]; exact hsym u c huc_adj
      · by_cases hwl : w = l
        · rw [hwl, hP_l]; exact hll'_adj
        · by_cases hwc' : w = c'
          · rw [hwc', hP_c']; exact hc'v_adj
          · by_cases hwl' : w = l'
            · rw [hwl', hP_l']; exact hsym l l' hll'_adj
            · rw [hP_other w hw hwc hwl hwc' hwl']; exact M.hadj w hw
  · -- card
    have hu_not : u ∉ insert v M.S := by
      simp only [Finset.mem_insert]
      push Not
      exact ⟨huv, huS⟩
    change (insert u (insert v M.S)).card = M.S.card + 2
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hvS]


lemma sum_card_filter_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → Finset β)
    (hsub : ∀ x ∈ s, f x ⊆ t) :
    ∑ x ∈ s, (f x).card = ∑ y ∈ t, (s.filter (fun x => y ∈ f x)).card := by
  classical
  have h1 : ∀ x ∈ s, (f x).card = ∑ y ∈ t, (if y ∈ f x then (1 : ℕ) else 0) := by
    intro x hx
    have hsubx : f x ⊆ t := hsub x hx
    have hfilter : (t.filter (fun y => y ∈ f x)) = f x := by
      ext y
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsubx h, h⟩⟩
    calc (f x).card = ∑ y ∈ f x, (1 : ℕ) := Finset.card_eq_sum_ones _
      _ = (t.filter (fun y => y ∈ f x)).card := by
          rw [hfilter]; exact (Finset.card_eq_sum_ones _).symm
      _ = ∑ y ∈ t, (if y ∈ f x then (1 : ℕ) else 0) := by
          rw [Finset.card_filter]
  calc ∑ x ∈ s, (f x).card
      = ∑ x ∈ s, ∑ y ∈ t, (if y ∈ f x then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl h1
    _ = ∑ y ∈ t, ∑ x ∈ s, (if y ∈ f x then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ y ∈ t, (s.filter (fun x => y ∈ f x)).card := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.card_filter]

lemma all_eq_one_of_sum_eq_card {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (g : ι → ℕ)
    (hpos : ∀ y ∈ t, 1 ≤ g y) (hsum : ∑ y ∈ t, g y = t.card) :
    ∀ y ∈ t, g y = 1 := by
  classical
  intro y0 hy0
  by_contra hne
  have hge : 2 ≤ g y0 := by have := hpos y0 hy0; omega
  have hsplit := Finset.add_sum_erase t g hy0
  have hrestpos : ∀ y ∈ t.erase y0, 1 ≤ g y := fun y hy =>
    hpos y (Finset.mem_of_mem_erase hy)
  have hrestle : ∑ y ∈ t.erase y0, g y ≥ (t.erase y0).card := by
    calc ∑ y ∈ t.erase y0, g y ≥ ∑ _y ∈ t.erase y0, (1 : ℕ) :=
          Finset.sum_le_sum hrestpos
      _ = (t.erase y0).card := by simp
  have hcarderase : (t.erase y0).card + 1 = t.card := Finset.card_erase_add_one hy0
  omega

lemma fiber_card_eq_one_of_sum_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → Finset β)
    (hsub : ∀ x ∈ s, f x ⊆ t)
    (hcover : ∀ y ∈ t, ∃ x ∈ s, y ∈ f x)
    (hsum : ∑ x ∈ s, (f x).card = t.card) :
    ∀ y ∈ t, (s.filter (fun x => y ∈ f x)).card = 1 := by
  classical
  have hdouble := sum_card_filter_mem s t f hsub
  have hsum' : ∑ y ∈ t, (s.filter (fun x => y ∈ f x)).card = t.card := by
    rw [← hdouble]; exact hsum
  apply all_eq_one_of_sum_eq_card t (fun y => (s.filter (fun x => y ∈ f x)).card)
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := hcover y hy
    have hmem : x ∈ s.filter (fun x => y ∈ f x) := Finset.mem_filter.mpr ⟨hx, hyx⟩
    exact Finset.card_pos.mpr ⟨x, hmem⟩
  · exact hsum'

lemma mem_neighborSet {X : Finset P3} {u v : P3} :
    v ∈ neighborSet X u ↔ v ∈ verts X ∧ HEdge X u v := by
  classical
  simp [neighborSet]

lemma mem_nonisolated {X : Finset P3} {u : P3} :
    u ∈ nonisolated X ↔ u ∈ verts X ∧ (neighborSet X u).Nonempty := by
  classical
  simp [nonisolated]

/-! ### The corner minimum `d = w₁ ∧ w₂ ∧ w₃` -/

/-- Componentwise minimum of all corners of `X`, written `cornerMin X hC`. -/
def cornerMin (X : Finset P3) (hC : (corners X).Nonempty) : P3 :=
  ofCoord3 (fun i =>
    ((corners X).image (fun w => coord3 w i)).min' (hC.image (fun w => coord3 w i)))

lemma coord3_cornerMin (X : Finset P3) (hC : (corners X).Nonempty) (i : Fin 3) :
    coord3 (cornerMin X hC) i =
      ((corners X).image (fun w => coord3 w i)).min' (hC.image (fun w => coord3 w i)) := by
  rw [cornerMin, coord3_ofCoord3]

lemma cornerMin_ple {X : Finset P3} (hC : (corners X).Nonempty) {w : P3}
    (hw : w ∈ corners X) : ple (cornerMin X hC) w := by
  rw [ple_iff_coord3]
  intro i
  rw [coord3_cornerMin]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)

lemma ple_cornerMin {X : Finset P3} (hC : (corners X).Nonempty) {z : P3}
    (hz : ∀ w ∈ corners X, ple z w) : ple z (cornerMin X hC) := by
  rw [ple_iff_coord3]
  intro i
  rw [coord3_cornerMin]
  apply Finset.le_min'
  intro a ha
  rw [Finset.mem_image] at ha
  obtain ⟨w, hw, rfl⟩ := ha
  exact (ple_iff_coord3.mp (hz w hw)) i

lemma cornerMin_coord_attained (X : Finset P3) (hC : (corners X).Nonempty)
    (i : Fin 3) :
    ∃ w ∈ corners X, coord3 w i = coord3 (cornerMin X hC) i := by
  have hmem := Finset.min'_mem ((corners X).image (fun w => coord3 w i))
    (hC.image (fun w => coord3 w i))
  rw [Finset.mem_image] at hmem
  obtain ⟨w, hw, hweq⟩ := hmem
  exact ⟨w, hw, by rw [coord3_cornerMin]; exact hweq⟩

lemma cornerMin_ne_corner {X : Finset P3} (hCne : (corners X).Nonempty)
    (hc : (corners X).card = 3) {w : P3} (hw : w ∈ corners X) :
    cornerMin X hCne ≠ w := by
  intro heq
  have hgt : 1 < (corners X).card := by omega
  obtain ⟨w', hw', hw'ne⟩ : ∃ w' ∈ corners X, w' ≠ w := by
    by_contra h
    push Not at h
    have hsub : corners X ⊆ {w} := by
      intro z hz; rw [Finset.mem_singleton]; exact h z hz
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hle : ple w w' := by
    rw [← heq]
    exact cornerMin_ple hCne hw'
  have hmax := (mem_corners.mp hw).2.2 w' (mem_corners.mp hw').1 hle
  exact hw'ne hmax

lemma cCard_eq_three_iff {X : Finset P3} (hc : (corners X).card = 3)
    (hCne : (corners X).Nonempty) {u : P3} :
    cCard X u = 3 ↔ ple u (cornerMin X hCne) := by
  constructor
  · intro h3
    have hFcard : ((corners X).filter (fun w => u ∈ c3Box w)).card = (corners X).card := by
      change cCard X u = (corners X).card
      rw [h3, hc]
    have hFeq : (corners X).filter (fun w => u ∈ c3Box w) = corners X := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      omega
    apply ple_cornerMin hCne
    intro w hw
    have hwF : w ∈ (corners X).filter (fun w => u ∈ c3Box w) := by rw [hFeq]; exact hw
    exact c3MemBox.mp (Finset.mem_filter.mp hwF).2
  · intro hple
    have hFeq : (corners X).filter (fun w => u ∈ c3Box w) = corners X := by
      ext w
      rw [Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro hw
        exact ⟨hw, c3MemBox.mpr (ple_trans hple (cornerMin_ple hCne hw))⟩
    rw [cCard, hFeq, hc]

lemma cCard_pos {X : Finset P3} (hX : IsDivset X) {u : P3} (huV : u ∈ verts X) :
    0 < cCard X u := by
  have hu := mem_verts.mp huV
  obtain ⟨w, hwC, huw⟩ := exists_corner_ge hX hu.1 hu.2.1
  rw [cCard]
  apply Finset.card_pos.mpr
  exact ⟨w, Finset.mem_filter.mpr ⟨hwC, (c3MemBox).mpr huw⟩⟩

lemma cCard_cases {X : Finset P3} (hX : IsDivset X) (hc : (corners X).card = 3)
    {u : P3} (huV : u ∈ verts X)
    (hdeg : (neighborSet X u).card = 1 ∨ (neighborSet X u).card = 3) :
    (cCard X u = 1 ∧ fCard X u = 0 ∧ (neighborSet X u).card = 1) ∨
    (cCard X u = 2 ∧ fCard X u = 1 ∧ (neighborSet X u).card = 1) ∨
    (cCard X u = 3 ∧ fCard X u = 0 ∧ (neighborSet X u).card = 3) := by
  have hid := cCard_eq_neighbor_card_add_fCard hX huV
  have hf := fCard_le_one X u
  have hcle := cCard_le_corners X u
  rw [hc] at hcle
  have hpos := cCard_pos hX huV
  rcases hdeg with h1 | h3
  · omega
  · omega

lemma verts_card_eq_two_vm {X : Finset P3} (hX : IsDivset X) (hn1 : n1 X = 3)
    (hc : (corners X).card = 3) (hm : margin X = 0) :
    (verts X).card = 2 * vm X := by
  have h1 := card_degree_partition hX
  have h2 := verts_card_add hX
  have hD_eq : Dcount X = (verts X).card := by omega
  have hmZ : (2 : ℤ) * (vm X : ℤ) = (Dcount X : ℤ) := by
    unfold margin at hm
    rw [hn1] at hm
    push_cast at hm
    omega
  have hNat : 2 * vm X = Dcount X := by exact_mod_cast hmZ
  omega

lemma nonisolated_eq_verts_of_margin_zero {X : Finset P3} (hX : IsDivset X)
    (hn1 : n1 X = 3) (hc : (corners X).card = 3) (hm : margin X = 0) :
    nonisolated X = verts X := by
  classical
  obtain ⟨M0, hM0⟩ := nonisolated_matching X 3 (le_of_eq hc)
  obtain ⟨L, hL⟩ := loopyMatching_of_trueMatching M0
  let V := verts X
  let Vn := nonisolated X
  let D := V \ Vn
  have hsub : Vn ⊆ V := nonisolated_subset_verts X
  have hVcard : V.card = 2 * vm X := by
    dsimp [V]
    exact verts_card_eq_two_vm hX hn1 hc hm
  have hVsplit : V.card = Vn.card + D.card := by
    have h := Finset.card_sdiff_add_card_eq_card (s := Vn) (t := V) hsub
    dsimp [D]
    omega
  have hM0sub : M0.S ⊆ Vn := fun u hu => M0.hS u hu
  have hVn_le : Vn.card ≤ 2 * M0.S.card := by
    dsimp [Vn]
    omega
  have hDloop : D ⊆ loopSet X := by
    intro u hu
    have hu' := Finset.mem_sdiff.mp hu
    exact Finset.mem_filter.mpr ⟨hu'.1, loop_of_isolated hX hu'.1 hu'.2⟩
  have hunion_sub : M0.S ∪ D ⊆ M0.S ∪ loopSet X := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (hDloop h2)
  have hdisj : Disjoint M0.S D := by
    rw [Finset.disjoint_left]
    intro u huS huD
    exact (Finset.mem_sdiff.mp huD).2 (hM0sub huS)
  have hcard_union : (M0.S ∪ D).card = M0.S.card + D.card :=
    Finset.card_union_of_disjoint hdisj
  have hle1 : M0.S.card + D.card ≤ (M0.S ∪ loopSet X).card := by
    rw [← hcard_union]
    exact Finset.card_le_card hunion_sub
  have hle2 : (M0.S ∪ loopSet X).card ≤ vm X := by
    rw [← hL]
    exact le_vm L
  have hbound : M0.S.card + D.card ≤ vm X := hle1.trans hle2
  have hD0 : D.card = 0 := by omega
  have hDempty : D = ∅ := Finset.card_eq_zero.mp hD0
  have hVsub : V ⊆ Vn := by
    have := (Finset.sdiff_eq_empty_iff_subset).mp hDempty
    exact this
  have hVeq : Vn = V := Finset.Subset.antisymm hsub hVsub
  simpa [Vn, V] using hVeq

/-- The point `k e_s` supported on coordinate `s`. -/
def axisP (s : Fin 3) (k : ℕ) : P3 :=
  ofCoord3 (fun i => if i = s then k else 0)

lemma coord3_axisP (s : Fin 3) (k : ℕ) (i : Fin 3) :
    coord3 (axisP s k) i = if i = s then k else 0 := by
  rw [axisP, coord3_ofCoord3]

lemma axisP_ne_zero {s : Fin 3} {k : ℕ} (hk : 0 < k) : axisP s k ≠ pzero := by
  intro h
  have hc := congrArg (fun z => coord3 z s) h
  rw [coord3_axisP, if_pos rfl, coord3_pzero] at hc
  omega

lemma psub_psub {w u : P3} (h : ple u w) : psub w (psub w u) = u := by
  apply ext_of_coord3_eq; intro i
  rw [coord3_psub, coord3_psub]
  have hi := (ple_iff_coord3.mp h) i
  omega

lemma box_mono {a b : P3} (h : ple a b) : c3Box a ⊆ c3Box b := by
  intro u hu
  exact c3MemBox.mpr (ple_trans (c3MemBox.mp hu) h)

lemma pzero_mem_cornerMin (X : Finset P3) (hC : (corners X).Nonempty) :
    pzero ∈ c3Box (cornerMin X hC) := c3PzeroMemBox _

end BasicDivset

lemma loopyMatching_of_trueMatching_verts {X : Finset P3}
    (M : TrueMatching (verts X) (HEdge X)) :
    ∃ L : LoopyMatching X, L.S = M.S ∪ loopSet X := by
  classical
  let Sfinal : Finset P3 := M.S ∪ loopSet X
  let P : P3 → P3 := fun w => if w ∈ M.S then M.partner w else w
  have hP_memS : ∀ w ∈ M.S, P w = M.partner w := by
    intro w hw; simp [P, hw]
  have hP_notS : ∀ w, w ∉ M.S → P w = w := by
    intro w hw; simp [P, hw]
  have hMSsubV' : M.S ⊆ verts X := fun w hw => M.hS w hw
  have hV'X : ∀ w ∈ verts X, w ∈ X := by
    intro w hw
    exact (mem_verts.mp hw).1
  have hloopX : ∀ w ∈ loopSet X, w ∈ X := by
    intro w hw
    exact (mem_verts.mp (Finset.mem_filter.mp hw).1).1
  refine ⟨{
    S := Sfinal
    partner := P
    hS := ?_
    hS0 := ?_
    hpartner := ?_
    hinvol := ?_
    hsum := ?_ }, rfl⟩
  · intro w hw
    have hw' : w ∈ M.S ∨ w ∈ loopSet X := Finset.mem_union.mp hw
    rcases hw' with h1 | h2
    · exact hV'X w (hMSsubV' h1)
    · exact hloopX w h2
  · intro w hw
    have hw' : w ∈ M.S ∨ w ∈ loopSet X := Finset.mem_union.mp hw
    rcases hw' with h1 | h2
    · exact (mem_verts.mp (hMSsubV' h1)).2.1
    · exact (mem_verts.mp (Finset.mem_filter.mp h2).1).2.1
  · intro w hw
    rw [Finset.mem_union] at hw ⊢
    by_cases hwS : w ∈ M.S
    · left
      rw [hP_memS w hwS]
      exact M.hmem w hwS
    · have hwL : w ∈ loopSet X := by
        rcases hw with h1 | h2
        · exact absurd h1 hwS
        · exact h2
      right
      rw [hP_notS w hwS]
      exact hwL
  · intro w hw
    by_cases hwS : w ∈ M.S
    · have hPwS : M.partner w ∈ M.S := M.hmem w hwS
      rw [hP_memS w hwS, hP_memS (M.partner w) hPwS]
      exact M.hinvol w hwS
    · rw [hP_notS w hwS, hP_notS w hwS]
  · intro w hw
    have hw' : w ∈ M.S ∨ w ∈ loopSet X := Finset.mem_union.mp hw
    rcases hw' with h1 | h2
    · rw [hP_memS w h1]
      have hadj := M.hadj w h1
      exact (mem_corners.mp hadj.2.2.2).1
    · have hloop : padd w w ∈ X := (Finset.mem_filter.mp h2).2
      by_cases hwS : w ∈ M.S
      · rw [hP_memS w hwS]
        have hadj := M.hadj w hwS
        exact (mem_corners.mp hadj.2.2.2).1
      · rw [hP_notS w hwS]
        exact hloop

section K13

/-- The equality-case graph structure: if `M(X) = 0`, `|X₁| = 3`, `X` has three
corners and the graph `H` on `verts X` with corner-pair edges `HEdge` has no
isolated vertices, then every vertex has degree `1` or `3`, centres have only
leaves as neighbours, and every leaf has a centre as neighbour. -/
lemma k13_structure {X : Finset P3} (hX : IsDivset X) (hc : (corners X).card = 3)
    (hVeq : nonisolated X = verts X) (hvm : (verts X).card = 2 * vm X) :
    (∀ u ∈ verts X, (neighborSet X u).card = 1 ∨ (neighborSet X u).card = 3) ∧
    (∀ u v : P3, HEdge X u v → (neighborSet X u).card = 3 →
      (neighborSet X v).card = 1) ∧
    (∀ u v : P3, HEdge X u v → (neighborSet X u).card = 1 →
      (neighborSet X v).card = 3) := by
  classical
  let V : Finset P3 := verts X
  obtain ⟨M, hMmaxcard⟩ := exists_maxTM V (HEdge X)
  -- Any matching on `V` yields a loopy matching whose covered set contains `M'.S`.
  have hupper : ∀ M' : TrueMatching V (HEdge X), M'.S.card ≤ vm X := by
    intro M'
    obtain ⟨L, hL⟩ := loopyMatching_of_trueMatching_verts M'
    have h1 : M'.S.card ≤ L.S.card := by
      rw [hL]
      exact Finset.card_le_card (Finset.subset_union_left)
    have h2 : L.S.card ≤ vm X := le_vm L
    omega
  have hmaxTM_le : maxTM V (HEdge X) ≤ vm X := by
    have := hupper M
    rw [hMmaxcard] at this
    exact this
  -- Lower bound from the degree-bounded matching lemma.
  obtain ⟨M0, hM0⟩ := nonisolated_matching X 3 (le_of_eq hc)
  let M0V : TrueMatching V (HEdge X) :=
    { S := M0.S
      partner := M0.partner
      hS := fun u hu => by
        have h := M0.hS u hu
        rw [hVeq] at h
        exact h
      hmem := M0.hmem
      hinvol := M0.hinvol
      hne := M0.hne
      hadj := M0.hadj }
  have hM0le : M0.S.card ≤ maxTM V (HEdge X) := le_maxTM M0V
  have hcardV' : (nonisolated X).card = (verts X).card := by rw [hVeq]
  have hvm_le : vm X ≤ maxTM V (HEdge X) := by omega
  have hmax_eq : maxTM V (HEdge X) = vm X := le_antisymm hmaxTM_le hvm_le
  have hMcard : M.S.card = vm X := by
    rw [hMmaxcard, hmax_eq]
  have hmax : ∀ M' : TrueMatching V (HEdge X), M'.S.card ≤ M.S.card := by
    intro M'
    rw [hMcard]
    exact hupper M'
  have hV2 : V.card = 2 * M.S.card := by
    dsimp [V]
    rw [hMcard]
    exact hvm
  -- The unmatched set `I = V \ M.S`.
  let I : Finset P3 := V \ M.S
  have hMSsubV : M.S ⊆ V := fun u hu => M.hS u hu
  have hIcard : I.card = M.S.card := by
    have h := Finset.card_sdiff_add_card_eq_card hMSsubV
    dsimp [I]
    omega
  -- `I` is independent.
  have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ HEdge X u v := by
    intro u hu v hv hE
    have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
    have huS : u ∉ M.S := (Finset.mem_sdiff.mp hu).2
    have hvS : v ∉ M.S := (Finset.mem_sdiff.mp hv).2
    have huvne : u ≠ v := by
      intro h
      have hE' : HEdge X v v := by simpa [h] using hE
      exact HEdge_irrefl v hE' 
    have hsym : ∀ a b : P3, HEdge X a b → HEdge X b a :=
      fun a b h => HEdge_symm h
    let M' := M.addPair huV hvV huS hvS huvne hsym hE
    have hcard := M.card_addPair huV hvV huS hvS huvne hsym hE
    have hle := hmax M'
    rw [hcard] at hle
    omega
  -- Each matched edge has at most two uncovered neighbours.
  have hcov_le_two : ∀ x ∈ M.S,
      (I.filter (fun u => HEdge X u x ∨ HEdge X u (M.partner x))).card ≤ 2 := by
    intro x hxS
    let y := M.partner x
    have hyS : y ∈ M.S := M.hmem x hxS
    let A := I.filter (fun u => HEdge X u x)
    let B := I.filter (fun u => HEdge X u y)
    have hcov_eq : I.filter (fun u => HEdge X u x ∨ HEdge X u (M.partner x)) = A ∪ B := by
      ext u
      simp only [A, B, Finset.mem_filter, Finset.mem_union]
      tauto
    have hA2 : A.card ≤ 2 := by
      have hsub : insert y A ⊆ neighborSet X x := by
        intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with huy | huA
        · rw [huy]
          have hxy : HEdge X x y := M.hadj x hxS
          exact Finset.mem_filter.mpr ⟨hxy.2.1, hxy⟩
        · have huA' := Finset.mem_filter.mp huA
          have huV : u ∈ V := (Finset.mem_sdiff.mp huA'.1).1
          exact Finset.mem_filter.mpr ⟨huV, HEdge_symm huA'.2⟩
      have hyA : y ∉ A := by
        intro hyA
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyA).1).2 hyS
      have hcard : (insert y A).card = A.card + 1 := Finset.card_insert_of_notMem hyA
      have hle : (insert y A).card ≤ (neighborSet X x).card := Finset.card_le_card hsub
      have hdeg : (neighborSet X x).card ≤ 3 := by
        have := neighborSet_card_le_corners X x
        omega
      omega
    have hB2 : B.card ≤ 2 := by
      have hsub : insert x B ⊆ neighborSet X y := by
        intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with hux | huB
        · rw [hux]
          have hyx : HEdge X y x := by
            have h := M.hadj y hyS
            have hyx' : M.partner y = x := by
              dsimp [y]; rw [M.hinvol x hxS]
            simpa [hyx'] using h
          exact Finset.mem_filter.mpr ⟨hyx.2.1, hyx⟩
        · have huB' := Finset.mem_filter.mp huB
          have huV : u ∈ V := (Finset.mem_sdiff.mp huB'.1).1
          exact Finset.mem_filter.mpr ⟨huV, HEdge_symm huB'.2⟩
      have hxB : x ∉ B := by
        intro hxB
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2 hxS
      have hcard : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
      have hle : (insert x B).card ≤ (neighborSet X y).card := Finset.card_le_card hsub
      have hdeg : (neighborSet X y).card ≤ 3 := by
        have := neighborSet_card_le_corners X y
        omega
      omega
    rw [hcov_eq]
    by_contra hbig
    push Not at hbig
    -- Both `A` and `B` are nonempty, and pick distinct `u ∈ A`, `v ∈ B`.
    have hAne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : A ∪ B = B := by rw [h, Finset.empty_union]
      rw [this] at hbig; omega
    have hBne : B.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : A ∪ B = A := by rw [h, Finset.union_empty]
      rw [this] at hbig; omega
    have hex : ∃ u ∈ A, ∃ v ∈ B, u ≠ v := by
      by_contra hcon
      push Not at hcon
      obtain ⟨u0, hu0⟩ := hAne
      obtain ⟨v0, hv0⟩ := hBne
      have huv0 : u0 = v0 := hcon u0 hu0 v0 hv0
      have hsub : A ∪ B ⊆ {u0} := by
        intro w hw
        rcases Finset.mem_union.mp hw with hwA | hwB
        · rw [Finset.mem_singleton]; exact (hcon w hwA v0 hv0).trans huv0.symm
        · rw [Finset.mem_singleton]; exact (hcon u0 hu0 w hwB).symm
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨u, huA, v, hvB, huvne⟩ := hex
    have huI : u ∈ I := (Finset.mem_filter.mp huA).1
    have hvI : v ∈ I := (Finset.mem_filter.mp hvB).1
    have huV : u ∈ V := (Finset.mem_sdiff.mp huI).1
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hvI).1
    have huS : u ∉ M.S := (Finset.mem_sdiff.mp huI).2
    have hvS : v ∉ M.S := (Finset.mem_sdiff.mp hvI).2
    have hux : HEdge X u x := (Finset.mem_filter.mp huA).2
    have hvy : HEdge X v y := (Finset.mem_filter.mp hvB).2
    have hsym : ∀ a b : P3, HEdge X a b → HEdge X b a :=
      fun a b h => HEdge_symm h
    let M' := M.augment hxS rfl huV hvV huS hvS huvne hsym hux hvy
    have hcard := M.card_augment hxS rfl huV hvV huS hvS huvne hsym hux hvy
    have hle := hmax M'
    rw [hcard] at hle
    omega
  -- Splitting `M.S` into one representative per matched pair.
  let repOf : P3 → P3 := fun x =>
    if encP x < encP (M.partner x) then x else M.partner x
  let Rep : Finset P3 := M.S.filter (fun x => encP x < encP (M.partner x))
  have hrepOf_mem : ∀ x ∈ M.S, repOf x ∈ Rep := by
    intro x hxS
    have hxne : x ≠ M.partner x := fun h => M.hne x hxS h.symm
    have henc_ne : encP x ≠ encP (M.partner x) := fun h => hxne (encP_injective h)
    by_cases hlt : encP x < encP (M.partner x)
    · have hrepr : repOf x = x := by simp [repOf, hlt]
      rw [hrepr]
      exact Finset.mem_filter.mpr ⟨hxS, hlt⟩
    · have hgt : encP (M.partner x) < encP x := by omega
      have hx' : M.partner x ∈ M.S := M.hmem x hxS
      have hinv : M.partner (M.partner x) = x := M.hinvol x hxS
      have hrepr : repOf x = M.partner x := by simp [repOf, hlt]
      rw [hrepr]
      refine Finset.mem_filter.mpr ⟨hx', ?_⟩
      rw [hinv]; exact hgt
  have hRep_sub : Rep ⊆ M.S := fun x hx => (Finset.mem_filter.mp hx).1
  let Bset : Finset P3 := M.S.filter (fun x => ¬ encP x < encP (M.partner x))
  have hB_eq : Bset = M.S \ Rep := by
    ext x
    simp only [Bset, Rep, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxS, hnot⟩; exact ⟨hxS, fun h => hnot h.2⟩
    · rintro ⟨hxS, hnot⟩; exact ⟨hxS, fun hlt => hnot ⟨hxS, hlt⟩⟩
  have hpartner_image : Rep.image M.partner = Bset := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hxRep, rfl⟩ := hy
      have hxS : x ∈ M.S := (Finset.mem_filter.mp hxRep).1
      have hlt : encP x < encP (M.partner x) := (Finset.mem_filter.mp hxRep).2
      have hinv : M.partner (M.partner x) = x := M.hinvol x hxS
      refine Finset.mem_filter.mpr ⟨M.hmem x hxS, ?_⟩
      rw [hinv]
      omega
    · intro hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyS, hnot⟩ := hy
      have hyne : y ≠ M.partner y := fun h => M.hne y hyS h.symm
      have henc_ne : encP y ≠ encP (M.partner y) := fun h => hyne (encP_injective h)
      have hgt : encP (M.partner y) < encP y := by omega
      have hxRep : M.partner y ∈ Rep := by
        refine Finset.mem_filter.mpr ⟨M.hmem y hyS, ?_⟩
        rw [M.hinvol y hyS]
        exact hgt
      rw [Finset.mem_image]
      exact ⟨M.partner y, hxRep, M.hinvol y hyS⟩
  have himgcard : Bset.card = Rep.card := by
    rw [← hpartner_image]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have haS : a ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hbS : b ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    calc a = M.partner (M.partner a) := (M.hinvol a haS).symm
         _ = M.partner (M.partner b) := by rw [hab]
         _ = b := M.hinvol b hbS
  have hMS_card : M.S.card = 2 * Rep.card := by
    have h := Finset.card_sdiff_add_card_eq_card hRep_sub
    rw [← hB_eq, himgcard] at h
    omega
  -- The covering family `cov x = {u ∈ I : u is adjacent to x or to partner x}`.
  let cov : P3 → Finset P3 := fun x =>
    I.filter (fun u => HEdge X u x ∨ HEdge X u (M.partner x))
  have hcov_sub : ∀ x ∈ Rep, cov x ⊆ I := fun x hx => Finset.filter_subset _ _
  have hI_nonempty_neighbors : ∀ u ∈ I, (neighborSet X u).Nonempty := by
    intro u huI
    have huV : u ∈ V := (Finset.mem_sdiff.mp huI).1
    have huNon : u ∈ nonisolated X := by rw [hVeq]; exact huV
    exact (mem_nonisolated.mp huNon).2
  have hrep_cases : ∀ x ∈ M.S, x = repOf x ∨ x = M.partner (repOf x) := by
    intro x hxS
    unfold repOf
    split_ifs with hlt
    · left; rfl
    · right; rw [M.hinvol x hxS]
  have hcover : I ⊆ Rep.biUnion cov := by
    intro u huI
    rw [Finset.mem_biUnion]
    obtain ⟨v, hv⟩ := hI_nonempty_neighbors u huI
    have hv' := Finset.mem_filter.mp hv
    have hvV : v ∈ V := hv'.1
    have hE : HEdge X u v := hv'.2
    have hvS : v ∈ M.S := by
      by_contra hnot
      have hvI : v ∈ I := Finset.mem_sdiff.mpr ⟨hvV, hnot⟩
      exact hI_indep u huI v hvI hE
    have hxRep : repOf v ∈ Rep := hrepOf_mem v hvS
    refine ⟨repOf v, hxRep, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨huI, ?_⟩
    rcases hrep_cases v hvS with hvx | hvx
    · left; rw [← hvx]; exact hE
    · right; rw [← hvx]; exact hE
  have hI_eq : I = Rep.biUnion cov := by
    apply Finset.Subset.antisymm hcover
    intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨x, hx, hux⟩ := hu
    exact (Finset.mem_filter.mp hux).1
  have hIcard_eq : I.card = 2 * Rep.card := by
    rw [hIcard, hMS_card]
  have hsum_le : ∑ x ∈ Rep, (cov x).card ≤ 2 * Rep.card := by
    calc ∑ x ∈ Rep, (cov x).card ≤ ∑ _x ∈ Rep, (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hcov_le_two x (hRep_sub hx)
      _ = 2 * Rep.card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hsum_ge : I.card ≤ ∑ x ∈ Rep, (cov x).card := by
    calc I.card = (Rep.biUnion cov).card := by rw [← hI_eq]
      _ ≤ ∑ x ∈ Rep, (cov x).card := Finset.card_biUnion_le
  have hsum_eq : ∑ x ∈ Rep, (cov x).card = I.card := by omega
  have hcov_eq_two : ∀ x ∈ Rep, (cov x).card = 2 := by
    intro x0 hx0
    have hx0M : x0 ∈ M.S := hRep_sub hx0
    have hle : (cov x0).card ≤ 2 := hcov_le_two x0 hx0M
    by_contra hne
    have hlt : (cov x0).card < 2 := by omega
    have hsplit := Finset.add_sum_erase Rep (fun x => (cov x).card) hx0
    have hrest : ∑ x ∈ Rep.erase x0, (cov x).card ≤ 2 * (Rep.erase x0).card := by
      calc ∑ x ∈ Rep.erase x0, (cov x).card ≤ ∑ _x ∈ Rep.erase x0, (2 : ℕ) := by
            apply Finset.sum_le_sum
            intro x hx
            exact hcov_le_two x (hRep_sub (Finset.mem_of_mem_erase hx))
        _ = 2 * (Rep.erase x0).card := by
            rw [Finset.sum_const, smul_eq_mul]; ring
    have hcarderase : (Rep.erase x0).card + 1 = Rep.card := Finset.card_erase_add_one hx0
    omega
  have hfiber : ∀ u ∈ I, (Rep.filter (fun x => u ∈ cov x)).card = 1 := by
    apply fiber_card_eq_one_of_sum_eq Rep I cov hcov_sub
    · intro y hy
      have := hcover hy
      rw [Finset.mem_biUnion] at this
      obtain ⟨x, hx, hyx⟩ := this
      exact ⟨x, hx, hyx⟩
    · exact hsum_eq

  -- Every neighbour of a vertex of `I` lies in `M.S`.
  have hI_neigh_M : ∀ u ∈ I, ∀ w : P3, HEdge X u w → w ∈ M.S := by
    intro u huI w hE
    by_contra hwS
    have hwV : w ∈ V := hE.2.1
    exact hI_indep u huI w (Finset.mem_sdiff.mpr ⟨hwV, hwS⟩) hE
  -- No vertex of `I` is adjacent to both endpoints of a matched pair.
  have hnot_both : ∀ u ∈ I, ∀ x ∈ Rep,
      ¬ (HEdge X u x ∧ HEdge X u (M.partner x)) := by
    intro u huI x hxRep hboth
    have hxM : x ∈ M.S := hRep_sub hxRep
    let y := M.partner x
    have hu_cov : u ∈ cov x := by
      rw [Finset.mem_filter]
      exact ⟨huI, Or.inl hboth.1⟩
    have hcov_card : (cov x).card = 2 := hcov_eq_two x hxRep
    obtain ⟨z, hzmem, hzne⟩ : ∃ z ∈ cov x, z ≠ u := by
      by_contra h
      push Not at h
      have hsub : cov x ⊆ {u} := by
        intro z hz
        rw [Finset.mem_singleton]
        exact h z hz
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hzI : z ∈ I := (Finset.mem_filter.mp hzmem).1
    have hzV : z ∈ V := (Finset.mem_sdiff.mp hzI).1
    have hzS : z ∉ M.S := (Finset.mem_sdiff.mp hzI).2
    have huV : u ∈ V := (Finset.mem_sdiff.mp huI).1
    have huS : u ∉ M.S := (Finset.mem_sdiff.mp huI).2
    have hsym : ∀ a b : P3, HEdge X a b → HEdge X b a :=
      fun a b h => HEdge_symm h
    rcases (Finset.mem_filter.mp hzmem).2 with hzx | hzy
    · -- z is adjacent to x, u to y
      let M' := M.augment hxM rfl hzV huV hzS huS hzne hsym hzx hboth.2
      have hcard := M.card_augment hxM rfl hzV huV hzS huS hzne hsym hzx hboth.2
      have hle := hmax M'
      rw [hcard] at hle
      omega
    · -- z is adjacent to y, u to x
      let M' := M.augment hxM rfl huV hzV huS hzS hzne.symm hsym hboth.1 hzy
      have hcard := M.card_augment hxM rfl huV hzV huS hzS hzne.symm hsym hboth.1 hzy
      have hle := hmax M'
      rw [hcard] at hle
      omega
  -- Every vertex of `I` has a unique neighbour in `M.S`.
  have hI_neigh_unique : ∀ u ∈ I, ∀ w1 ∈ M.S, ∀ w2 ∈ M.S,
      HEdge X u w1 → HEdge X u w2 → w1 = w2 := by
    intro u huI w1 hw1M w2 hw2M hE1 hE2
    have hmem_cov : ∀ z ∈ M.S, HEdge X u z →
        u ∈ cov (repOf z) := by
      intro z hzM hEuz
      rw [Finset.mem_filter]
      refine ⟨huI, ?_⟩
      rcases hrep_cases z hzM with hzx | hzx
      · left; rw [← hzx]; exact hEuz
      · right; rw [← hzx]; exact hEuz
    have hmem1 : repOf w1 ∈ Rep.filter (fun x => u ∈ cov x) :=
      Finset.mem_filter.mpr ⟨hrepOf_mem w1 hw1M, hmem_cov w1 hw1M hE1⟩
    have hmem2 : repOf w2 ∈ Rep.filter (fun x => u ∈ cov x) :=
      Finset.mem_filter.mpr ⟨hrepOf_mem w2 hw2M, hmem_cov w2 hw2M hE2⟩
    have hcard := hfiber u huI
    rw [Finset.card_eq_one] at hcard
    obtain ⟨z0, hz0⟩ := hcard
    rw [hz0] at hmem1 hmem2
    have hrep1 : repOf w1 = z0 := by simpa using hmem1
    have hrep2 : repOf w2 = z0 := by simpa using hmem2
    have hreq : repOf w1 = repOf w2 := hrep1.trans hrep2.symm
    rcases hrep_cases w1 hw1M with h1 | h1 <;> rcases hrep_cases w2 hw2M with h2 | h2
    · rw [h1, h2]; exact hreq
    · exfalso
      have hxRep : repOf w1 ∈ Rep := hrepOf_mem w1 hw1M
      apply hnot_both u huI (repOf w1) hxRep
      constructor
      · rw [← h1]; exact hE1
      · rw [hreq, ← h2]; exact hE2
    · exfalso
      have hxRep : repOf w2 ∈ Rep := hrepOf_mem w2 hw2M
      apply hnot_both u huI (repOf w2) hxRep
      constructor
      · rw [← h2]; exact hE2
      · rw [← hreq, ← h1]; exact hE1
    · rw [h1, h2]
      have : M.partner (repOf w1) = M.partner (repOf w2) := by rw [hreq]
      exact this
  -- Every vertex of `I` has degree one.
  have hI_deg_one : ∀ u ∈ I, (neighborSet X u).card = 1 := by
    intro u huI
    obtain ⟨v, hv⟩ := hI_nonempty_neighbors u huI
    have hv' := Finset.mem_filter.mp hv
    have hvV : v ∈ V := hv'.1
    have hEuv : HEdge X u v := hv'.2
    have hvM : v ∈ M.S := hI_neigh_M u huI v hEuv
    have hsub : neighborSet X u ⊆ {v} := by
      intro w hw
      rw [Finset.mem_singleton]
      have hw' := Finset.mem_filter.mp hw
      have hEuw : HEdge X u w := hw'.2
      have hwM : w ∈ M.S := hI_neigh_M u huI w hEuw
      exact hI_neigh_unique u huI w hwM v hvM hEuw hEuv
    have hcard1 : neighborSet X u = {v} := by
      apply Finset.Subset.antisymm hsub
      intro z hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact hv
    rw [hcard1, Finset.card_singleton]
  -- Dichotomy of the corner-pair graph for matched pairs.
  have hpair_dich : ∀ x ∈ Rep,
      ((I.filter (fun z => HEdge X z x)).card = 2 ∧
       (I.filter (fun z => HEdge X z (M.partner x))).card = 0) ∨
      ((I.filter (fun z => HEdge X z x)).card = 0 ∧
       (I.filter (fun z => HEdge X z (M.partner x))).card = 2) := by
    intro x hxRep
    have hxM : x ∈ M.S := hRep_sub hxRep
    let y := M.partner x
    have hyM : y ∈ M.S := M.hmem x hxM
    let A := I.filter (fun z => HEdge X z x)
    let B := I.filter (fun z => HEdge X z y)
    have hcovx : cov x = A ∪ B := by
      ext z
      simp only [cov, A, B, Finset.mem_filter, Finset.mem_union]
      tauto
    have hAcard : A.card ≤ 2 := by
      have hsub : A ⊆ cov x := by
        intro z hz; rw [hcovx]; exact Finset.mem_union_left _ hz
      have := Finset.card_le_card hsub
      rw [hcov_eq_two x hxRep] at this
      exact this
    have hBcard : B.card ≤ 2 := by
      have hsub : B ⊆ cov x := by
        intro z hz; rw [hcovx]; exact Finset.mem_union_right _ hz
      have := Finset.card_le_card hsub
      rw [hcov_eq_two x hxRep] at this
      exact this
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      have hzA' := Finset.mem_filter.mp hzA
      have hzB' := Finset.mem_filter.mp hzB
      exact hnot_both z hzA'.1 x hxRep ⟨hzA'.2, hzB'.2⟩
    have hsum2 : A.card + B.card = 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hcovx]
      exact hcov_eq_two x hxRep
    have hnotbothne : ¬ (A.Nonempty ∧ B.Nonempty) := by
      rintro ⟨⟨z, hzA⟩, ⟨w, hwB⟩⟩
      have hzA' := Finset.mem_filter.mp hzA
      have hwB' := Finset.mem_filter.mp hwB
      have hzw : z ≠ w := by
        intro h
        apply Finset.disjoint_left.mp hdisj hzA
        rw [h]; exact hwB
      have hzV : z ∈ V := (Finset.mem_sdiff.mp hzA'.1).1
      have hwV : w ∈ V := (Finset.mem_sdiff.mp hwB'.1).1
      have hzS : z ∉ M.S := (Finset.mem_sdiff.mp hzA'.1).2
      have hwS : w ∉ M.S := (Finset.mem_sdiff.mp hwB'.1).2
      have hsym : ∀ a b : P3, HEdge X a b → HEdge X b a :=
        fun a b h => HEdge_symm h
      let M' := M.augment hxM rfl hzV hwV hzS hwS hzw hsym hzA'.2 hwB'.2
      have hcard := M.card_augment hxM rfl hzV hwV hzS hwS hzw hsym hzA'.2 hwB'.2
      have hle := hmax M'
      rw [hcard] at hle
      omega
    have hA0_or_B0 : A = ∅ ∨ B = ∅ := by
      by_contra h
      push Not at h
      exact hnotbothne h
    rcases hA0_or_B0 with hA0 | hB0
    · right
      have hA0' : A.card = 0 := by rw [hA0]; simp
      have hB2 : B.card = 2 := by omega
      exact ⟨by simpa [A] using hA0', by simpa [B, y] using hB2⟩
    · left
      have hB0' : B.card = 0 := by rw [hB0]; simp
      have hA2 : A.card = 2 := by omega
      exact ⟨by simpa [A] using hA2, by simpa [B, y] using hB0'⟩
  -- A centre has degree three and its neighbour set is `{partner} ∪` its two
  -- uncovered neighbours.
  have hcenter_any : ∀ z ∈ M.S,
      (I.filter (fun q => HEdge X q z)).card = 2 →
      (I.filter (fun q => HEdge X q (M.partner z))).card = 0 →
      (neighborSet X z).card = 3 ∧
      neighborSet X z = insert (M.partner z) (I.filter (fun q => HEdge X q z)) := by
    intro z hzM hAz hBz
    let Az := I.filter (fun q => HEdge X q z)
    let y := M.partner z
    have hyM : y ∈ M.S := M.hmem z hzM
    have hy_notAz : y ∉ Az := by
      intro hyA
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyA).1).2 hyM
    have hsub : insert y Az ⊆ neighborSet X z := by
      intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with hqy | hqA
      · rw [hqy]
        have hzy : HEdge X z y := M.hadj z hzM
        exact Finset.mem_filter.mpr ⟨hzy.2.1, hzy⟩
      · have hA := Finset.mem_filter.mp hqA
        have hqV : q ∈ V := (Finset.mem_sdiff.mp hA.1).1
        exact Finset.mem_filter.mpr ⟨hqV, HEdge_symm hA.2⟩
    have hcardins : (insert y Az).card = Az.card + 1 :=
      Finset.card_insert_of_notMem hy_notAz
    have hle : (insert y Az).card ≤ (neighborSet X z).card := Finset.card_le_card hsub
    have hdeg : (neighborSet X z).card ≤ 3 := by
      have := neighborSet_card_le_corners X z
      omega
    have hAz' : Az.card = 2 := hAz
    have hcard3 : (neighborSet X z).card = 3 := by omega
    have heq : neighborSet X z = insert y Az := by
      symm
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨hcard3, heq⟩
  -- Transfer the pair dichotomy to every vertex of `M.S`.
  have hS_dich : ∀ w ∈ M.S,
      ((I.filter (fun q => HEdge X q w)).card = 2 ∧
       (I.filter (fun q => HEdge X q (M.partner w))).card = 0) ∨
      ((I.filter (fun q => HEdge X q w)).card = 0 ∧
       (I.filter (fun q => HEdge X q (M.partner w))).card = 2) := by
    intro w hwM
    let x := repOf w
    have hxRep : x ∈ Rep := hrepOf_mem w hwM
    have hxM : x ∈ M.S := hRep_sub hxRep
    have hinvx : M.partner (M.partner x) = x := M.hinvol x hxM
    rcases hpair_dich x hxRep with h1 | h1
    · rcases hrep_cases w hwM with hwx | hwx
      · left
        rw [hwx]
        exact h1
      · right
        rw [hwx]
        constructor
        · simpa using h1.2
        · rw [hinvx]; exact h1.1
    · rcases hrep_cases w hwM with hwx | hwx
      · right
        rw [hwx]
        exact h1
      · left
        rw [hwx]
        constructor
        · simpa using h1.2
        · rw [hinvx]; exact h1.1
  -- A non-centre has degree one.
  have hnoncenter_any : ∀ z ∈ M.S,
      (I.filter (fun q => HEdge X q z)).card = 0 →
      (I.filter (fun q => HEdge X q (M.partner z))).card = 2 →
      (neighborSet X z).card = 1 := by
    intro z hzM hAz hBz
    let z' := M.partner z
    have hz'M : z' ∈ M.S := M.hmem z hzM
    have hpartner_z' : M.partner z' = z := M.hinvol z hzM
    have hA_z' : (I.filter (fun q => HEdge X q z')).card = 2 := by
      simpa [z'] using hBz
    have hB_z' : (I.filter (fun q => HEdge X q (M.partner z'))).card = 0 := by
      rw [hpartner_z']; exact hAz
    have hcenter_z' := hcenter_any z' hz'M hA_z' hB_z'
    have hsub : neighborSet X z ⊆ {z'} := by
      intro w hw
      rw [Finset.mem_singleton]
      have hw' := Finset.mem_filter.mp hw
      have hwV : w ∈ V := hw'.1
      have hEwz : HEdge X w z := HEdge_symm hw'.2
      by_contra hne
      by_cases hwI : w ∈ I
      · have hwA : w ∈ I.filter (fun q => HEdge X q z) :=
          Finset.mem_filter.mpr ⟨hwI, hEwz⟩
        have hAz0 : I.filter (fun q => HEdge X q z) = ∅ := Finset.card_eq_zero.mp hAz
        rw [hAz0] at hwA; simp at hwA
      · have hwM : w ∈ M.S := by
          by_contra hnot
          exact hwI (Finset.mem_sdiff.mpr ⟨hwV, hnot⟩)
        rcases hS_dich w hwM with hwc | hwn
        · -- w is a centre
          have hcw := hcenter_any w hwM hwc.1 hwc.2
          have hzmem : z ∈ neighborSet X w :=
            Finset.mem_filter.mpr ⟨hMSsubV hzM, hEwz⟩
          rw [hcw.2] at hzmem
          rw [Finset.mem_insert] at hzmem
          rcases hzmem with hzeq | hzA
          · apply hne
            have hzw : M.partner z = w := by
              calc M.partner z = M.partner (M.partner w) := by rw [hzeq]
                _ = w := M.hinvol w hwM
            exact hzw.symm
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzA).1).2 hzM
        · -- w is a non-centre: construct a length-5 augmenting path
          let w2 := M.partner w
          have hw2M : w2 ∈ M.S := M.hmem w hwM
          have hpartner_w2 : M.partner w2 = w := M.hinvol w hwM
          have hA_w2 : (I.filter (fun q => HEdge X q w2)).card = 2 := by
            simpa [w2] using hwn.2
          have hB_w2 : (I.filter (fun q => HEdge X q (M.partner w2))).card = 0 := by
            rw [hpartner_w2]; exact hwn.1
          have hBz_ne : (I.filter (fun q => HEdge X q z')).Nonempty := by
            exact Finset.card_pos.mp (by omega)
          obtain ⟨v, hvB⟩ := hBz_ne
          have hvI : v ∈ I := (Finset.mem_filter.mp hvB).1
          have hvz' : HEdge X v z' := (Finset.mem_filter.mp hvB).2
          have hAw_ne : (I.filter (fun q => HEdge X q w2)).Nonempty := by
            exact Finset.card_pos.mp (by omega)
          obtain ⟨u, huB⟩ := hAw_ne
          have huI : u ∈ I := (Finset.mem_filter.mp huB).1
          have huw2 : HEdge X u w2 := (Finset.mem_filter.mp huB).2
          have hvV : v ∈ V := (Finset.mem_sdiff.mp hvI).1
          have huV : u ∈ V := (Finset.mem_sdiff.mp huI).1
          have hvS : v ∉ M.S := (Finset.mem_sdiff.mp hvI).2
          have huS : u ∉ M.S := (Finset.mem_sdiff.mp huI).2
          have huv_ne : v ≠ u := by
            intro h
            have huw2' : HEdge X v w2 := by rw [h]; exact huw2
            have hz'w2 : z' = w2 := hI_neigh_unique v hvI z' hz'M w2 hw2M hvz' huw2'
            have hwz : w = z := by
              have hp : M.partner w2 = M.partner z' := by rw [hz'w2]
              rw [hpartner_w2, hpartner_z'] at hp
              exact hp
            exact HEdge_irrefl z (by rw [hwz] at hEwz; exact hEwz)
          have hz'_ne_w2 : z' ≠ w2 := by
            intro h
            have hp : M.partner w2 = M.partner z' := by rw [h]
            rw [hpartner_w2, hpartner_z'] at hp
            exact HEdge_irrefl z (by rw [hp] at hEwz; exact hEwz)
          have hz'_ne_w : z' ≠ w := fun h => hne h.symm
          have hz_ne_w2 : z ≠ w2 := by
            intro h
            have hwz' : w = z' := by
              calc w = M.partner w2 := hpartner_w2.symm
                _ = M.partner z := by rw [h]
                _ = z' := rfl
            exact hne hwz'
          have hz_ne_w : z ≠ w := by
            intro h; exact HEdge_irrefl z (by rw [← h] at hEwz; exact hEwz)
          have hsym : ∀ a b : P3, HEdge X a b → HEdge X b a :=
            fun a b h => HEdge_symm h
          obtain ⟨M', hM'card⟩ := reroute5 M hz'M hzM hw2M hwM
            hpartner_z' hpartner_w2 hz'_ne_w2 hz'_ne_w hz_ne_w2 hz_ne_w
            hvV huV hvS huS huv_ne hsym hvz'
            (HEdge_symm hEwz) (HEdge_symm huw2)
          have hle := hmax M'
          rw [hM'card] at hle
          omega
    have hz_in : z' ∈ neighborSet X z := by
      have hzz' : HEdge X z z' := M.hadj z hzM
      exact Finset.mem_filter.mpr ⟨hzz'.2.1, hzz'⟩
    have heq : neighborSet X z = {z'} := by
      apply Finset.Subset.antisymm hsub
      intro q hq
      rw [Finset.mem_singleton] at hq
      rw [hq]
      exact hz_in
    rw [heq, Finset.card_singleton]
  -- Every vertex has degree 1 or 3.
  have hdeg_all : ∀ u ∈ verts X, (neighborSet X u).card = 1 ∨
      (neighborSet X u).card = 3 := by
    intro u huV
    by_cases huI : u ∈ I
    · exact Or.inl (hI_deg_one u huI)
    · have huM : u ∈ M.S := by
        by_contra hnot
        exact huI (Finset.mem_sdiff.mpr ⟨huV, hnot⟩)
      rcases hS_dich u huM with hc | hn
      · exact Or.inr (hcenter_any u huM hc.1 hc.2).1
      · exact Or.inl (hnoncenter_any u huM hn.1 hn.2)
  have hcenter_leaf : ∀ u v : P3, HEdge X u v → (neighborSet X u).card = 3 →
      (neighborSet X v).card = 1 := by
    intro u v hE hdeg
    have huV : u ∈ V := hE.1
    have huM : u ∈ M.S := by
      by_contra hnot
      have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨huV, hnot⟩
      have := hI_deg_one u huI
      omega
    rcases hS_dich u huM with hc | hn
    · have hcu := hcenter_any u huM hc.1 hc.2
      have hvmem : v ∈ neighborSet X u := Finset.mem_filter.mpr ⟨hE.2.1, hE⟩
      rw [hcu.2] at hvmem
      rw [Finset.mem_insert] at hvmem
      rcases hvmem with hv_eq | hvA
      · rw [hv_eq]
        apply hnoncenter_any (M.partner u) (M.hmem u huM)
        · simpa using hc.2
        · rw [M.hinvol u huM]; exact hc.1
      · have hvI : v ∈ I := (Finset.mem_filter.mp hvA).1
        exact hI_deg_one v hvI
    · have := hnoncenter_any u huM hn.1 hn.2
      omega
  have hleaf_center : ∀ u v : P3, HEdge X u v → (neighborSet X u).card = 1 →
      (neighborSet X v).card = 3 := by
    intro u v hE hdeg1
    have huV : u ∈ V := hE.1
    have hvV : v ∈ V := hE.2.1
    have huniq : ∀ w : P3, HEdge X u w → w = v := by
      intro w hwE
      by_contra hne
      have hwmem : w ∈ neighborSet X u := Finset.mem_filter.mpr ⟨hwE.2.1, hwE⟩
      have hvmem : v ∈ neighborSet X u := Finset.mem_filter.mpr ⟨hvV, hE⟩
      have hle1 : (neighborSet X u).card ≤ 1 := by omega
      rw [Finset.card_le_one] at hle1
      exact hne (hle1 w hwmem v hvmem)
    by_cases huI : u ∈ I
    · have hvM : v ∈ M.S := hI_neigh_M u huI v hE
      have hv_center : ((I.filter (fun q => HEdge X q v)).card = 2 ∧
          (I.filter (fun q => HEdge X q (M.partner v))).card = 0) := by
        rcases hS_dich v hvM with hc | hn
        · exact hc
        · exfalso
          have huA : u ∈ I.filter (fun q => HEdge X q v) :=
            Finset.mem_filter.mpr ⟨huI, hE⟩
          have hn0 : I.filter (fun q => HEdge X q v) = ∅ := Finset.card_eq_zero.mp hn.1
          rw [hn0] at huA; simp at huA
      exact (hcenter_any v hvM hv_center.1 hv_center.2).1
    · have huM : u ∈ M.S := by
        by_contra hnot
        exact huI (Finset.mem_sdiff.mpr ⟨huV, hnot⟩)
      have hu_non : ((I.filter (fun q => HEdge X q u)).card = 0 ∧
          (I.filter (fun q => HEdge X q (M.partner u))).card = 2) := by
        rcases hS_dich u huM with hc | hn
        · exfalso
          have := (hcenter_any u huM hc.1 hc.2).1
          omega
        · exact hn
      have hup : HEdge X u (M.partner u) := M.hadj u huM
      have hveq : v = M.partner u := (huniq (M.partner u) hup).symm
      rw [hveq]
      apply (hcenter_any (M.partner u) (M.hmem u huM) ?_ ?_).1
      · simpa using hu_non.2
      · rw [M.hinvol u huM]; exact hu_non.1
  exact ⟨hdeg_all, hcenter_leaf, hleaf_center⟩

end K13

lemma card_box_coord3 (w : P3) :
    (c3Box w).card = ∏ i : Fin 3, (coord3 w i + 1) := by
  rw [card_box, Fin.prod_univ_three]
  simp [coord3_zero, coord3_one, coord3_two]

section Forward

/-- Forward direction of Theorem `thm:c3equality`: prove `X = P_d` from
`M(X) = 0`. -/
lemma c3_equality_forward {X : Finset P3} (hX : IsDivset X) (hn1 : n1 X = 3)
    (hc : (corners X).card = 3) (hm : margin X = 0) :
    ∃ d : P3, X = c3Pd d := by
  classical
  have hCne : (corners X).Nonempty := Finset.card_pos.mp (by omega)
  let d : P3 := cornerMin X hCne
  have hd_def : d = cornerMin X hCne := rfl
  have hVcard := verts_card_eq_two_vm hX hn1 hc hm
  have hVeq := nonisolated_eq_verts_of_margin_zero hX hn1 hc hm
  obtain ⟨hdeg, hcenter_leaf, hleaf_center⟩ := k13_structure hX hc hVeq hVcard
  have hd_corner : ∀ w ∈ corners X, ple d w := fun w hw => cornerMin_ple hCne hw
  have hd_ne : ∀ w ∈ corners X, d ≠ w := fun w hw => cornerMin_ne_corner hCne hc hw
  have hc3_iff : ∀ u : P3, cCard X u = 3 ↔ ple u d :=
    fun u => cCard_eq_three_iff hc hCne
  have hCb_sub_X : c3Box d ⊆ X := by
    intro z hz
    obtain ⟨w, hw⟩ := hCne
    exact c3BoxSubsetOfCorner hX hw (box_mono (hd_corner w hw) hz)
  have hCb_ne0 : ∀ z ∈ c3Box d, z ≠ pzero → z ∈ verts X := by
    intro z hz z0
    have hXz : z ∈ X := hCb_sub_X hz
    have hnotc : z ∉ corners X := by
      intro hzc
      obtain ⟨w, hw, hwne⟩ : ∃ w ∈ corners X, w ≠ z := by
        by_contra h
        push Not at h
        have hsub : corners X ⊆ {z} := by
          intro q hq
          rw [Finset.mem_singleton]
          exact h q hq
        have hle := Finset.card_le_card hsub
        simp at hle
        omega
      have hzw : ple z w := ple_trans (c3MemBox.mp hz) (hd_corner w hw)
      have hwz : w = z := (mem_corners.mp hzc).2.2 w (mem_corners.mp hw).1 hzw
      exact hwne hwz
    exact (mem_verts).mpr ((vertex_iff_not_max hX hXz z0).mpr hnotc)
  -- No fixed points of the three complement involutions.
  have hno_fixed : ∀ u ∈ verts X, fCard X u = 0 := by
    intro u huV
    by_contra hfne
    have hf1 : fCard X u = 1 := by
      have := fCard_le_one X u
      omega
    obtain ⟨wi, hwiC, hwi_eq⟩ := fCard_eq_one_iff.mp hf1
    have hu_mem := mem_verts.mp huV
    have huX : u ∈ X := hu_mem.1
    have hu0 : u ≠ pzero := hu_mem.2.1
    have hdeg_u := hdeg u huV
    have hc2 : cCard X u = 2 := by
      rcases cCard_cases hX hc huV hdeg_u with h1 | h2 | h3
      · omega
      · exact h2.1
      · omega
    have hdu1 : (neighborSet X u).card = 1 := by
      rcases cCard_cases hX hc huV hdeg_u with h1 | h2 | h3
      · omega
      · exact h2.2.2
      · omega
    -- The two corners containing `u`, and the third one.
    let S : Finset P3 := (corners X).filter (fun w => u ∈ c3Box w)
    have hScard : S.card = 2 := hc2
    have hwiS : wi ∈ S := by
      refine Finset.mem_filter.mpr ⟨hwiC, ?_⟩
      rw [c3MemBox, ← hwi_eq]
      exact ple_self_padd_left u u
    have hSerase_card : (S.erase wi).card = 1 := by
      rw [Finset.card_erase_of_mem hwiS, hScard]
    obtain ⟨wj, hwjS'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase wi).card)
    have hwjS : wj ∈ S := (Finset.mem_erase.mp hwjS').2
    have hwj_ne_wi : wj ≠ wi := (Finset.mem_erase.mp hwjS').1
    have hwjC : wj ∈ corners X := (Finset.mem_filter.mp hwjS).1
    have huwj_box : u ∈ c3Box wj := (Finset.mem_filter.mp hwjS).2
    have huwj : ple u wj := c3MemBox.mp huwj_box
    -- the third corner `wk`
    let T : Finset P3 := ((corners X).erase wi).erase wj
    have hTcard : T.card = 1 := by
      have hwjC' : wj ∈ (corners X).erase wi := Finset.mem_erase.mpr ⟨hwj_ne_wi, hwjC⟩
      dsimp [T]
      rw [Finset.card_erase_of_mem hwjC', Finset.card_erase_of_mem hwiC, hc]
    obtain ⟨wk, hwkT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hwkT' := Finset.mem_erase.mp hwkT
    have hwk_ne_wj : wk ≠ wj := hwkT'.1
    have hwk_erase_wi := Finset.mem_erase.mp hwkT'.2
    have hwk_ne_wi : wk ≠ wi := hwk_erase_wi.1
    have hwkC : wk ∈ corners X := hwk_erase_wi.2
    -- `wk` does not contain `u`
    have huwk_not_box : u ∉ c3Box wk := by
      intro huwk
      have hwkS : wk ∈ S := Finset.mem_filter.mpr ⟨hwkC, huwk⟩
      have hwkS' : wk ∈ S.erase wi := Finset.mem_erase.mpr ⟨hwk_ne_wi, hwkS⟩
      have hpair_sub : ({wj, wk} : Finset P3) ⊆ S.erase wi := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hwjS'
        · exact hwkS'
      have hpair_card : ({wj, wk} : Finset P3).card = 2 := by
        have hmem : wj ∉ ({wk} : Finset P3) := by
          simp only [Finset.mem_singleton]
          exact Ne.symm hwk_ne_wj
        rw [Finset.card_insert_of_notMem hmem, Finset.card_singleton]
      have := Finset.card_le_card hpair_sub
      omega
    -- the three corners are exhausted
    have htri_sub : ({wi, wj, wk} : Finset P3) ⊆ corners X := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have htri_card : ({wi, wj, wk} : Finset P3).card = 3 := by
      have h1 : wi ∉ ({wj, wk} : Finset P3) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hwj_ne_wi, Ne.symm hwk_ne_wi⟩
      have h2 : wj ∉ ({wk} : Finset P3) := by
        simp only [Finset.mem_singleton]
        exact Ne.symm hwk_ne_wj
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      simp
    have hcorners_eq : corners X = {wi, wj, wk} := by
      symm
      exact Finset.eq_of_subset_of_card_le htri_sub (by omega)
    -- the c3Box partner `v = wj - u`
    let v : P3 := psub wj u
    have hnotfix_wj : padd u u ≠ wj := by
      intro h
      apply hwj_ne_wi
      rw [← hwi_eq, h]
    have hvV : v ∈ verts X := psub_mem_verts hX hwjC huV huwj_box
    have hEuv : HEdge X u v := psub_HEdge hX hwjC huV huwj_box hnotfix_wj
    have hvdeg3 : (neighborSet X v).card = 3 := hleaf_center u v hEuv hdu1
    have hv_c3 : cCard X v = 3 := by
      rcases cCard_cases hX hc hvV (hdeg v hvV) with h1 | h2 | h3
      · omega
      · omega
      · exact h3.1
    have hv_le_d : ple v d := (hc3_iff v).mp hv_c3
    -- a coordinate where `u` exceeds `d`
    have hd_le_wk : ple d wk := hd_corner wk hwkC
    have hex_s : ∃ s : Fin 3, coord3 d s < coord3 u s := by
      by_contra h
      push Not at h
      have hnotple : ple u wk := by
        rw [ple_iff_coord3]
        intro s
        have h1 := h s
        have h2 := (ple_iff_coord3.mp hd_le_wk) s
        omega
      exact huwk_not_box ((c3MemBox).mpr hnotple)
    obtain ⟨s, hs⟩ := hex_s
    -- coordinate comparisons for `wi`, `wj`, `wk`
    have hwi_coord : ∀ i : Fin 3, coord3 wi i = 2 * coord3 u i := by
      intro i
      have h := congrArg (fun z => coord3 z i) hwi_eq
      rw [coord3_padd] at h
      omega
    have hwj_coord : ∀ i : Fin 3, coord3 wj i = coord3 u i + coord3 v i := by
      intro i
      have h := congrArg (fun z => coord3 z i) (padd_psub huwj)
      rw [coord3_padd] at h
      exact h.symm
    have hwi_gt : coord3 d s < coord3 wi s := by
      rw [hwi_coord s]; omega
    have hwj_gt : coord3 d s < coord3 wj s := by
      rw [hwj_coord s]; omega
    have hwk_eq_d : coord3 wk s = coord3 d s := by
      obtain ⟨wstar, hwstarC, hwstar_eq⟩ := cornerMin_coord_attained X hCne s
      rw [← hd_def] at hwstar_eq
      have hwstar3 : wstar = wi ∨ wstar = wj ∨ wstar = wk := by
        have hmem := hwstarC
        rw [hcorners_eq] at hmem
        simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
      rcases hwstar3 with h1 | h2 | h3
      · exfalso
        rw [h1] at hwstar_eq
        omega
      · exfalso
        rw [h2] at hwstar_eq
        omega
      · rw [h3] at hwstar_eq
        exact hwstar_eq
    -- the point `x₀ = (d_s+1) e_s`
    let x0 : P3 := axisP s (coord3 d s + 1)
    have hx0_coord : ∀ i : Fin 3, coord3 x0 i = if i = s then coord3 d s + 1 else 0 :=
      fun i => coord3_axisP s (coord3 d s + 1) i
    have hx0_le_u : ple x0 u := by
      rw [ple_iff_coord3]
      intro i
      rw [hx0_coord]
      by_cases his : i = s
      · rw [if_pos his, his]; omega
      · rw [if_neg his]; exact Nat.zero_le _
    have hu_le_wi : ple u wi := by
      rw [← hwi_eq]
      exact ple_self_padd_left u u
    have hx0_le_wi : ple x0 wi := ple_trans hx0_le_u hu_le_wi
    have hx0X : x0 ∈ X := hX.2 u huX x0 hx0_le_u
    have hx0_0 : x0 ≠ pzero := axisP_ne_zero (by omega : 0 < coord3 d s + 1)
    have hx0_wi : x0 ∈ c3Box wi := (c3MemBox).mpr hx0_le_wi
    have hx0_wj : x0 ∈ c3Box wj := (c3MemBox).mpr (ple_trans hx0_le_u huwj)
    have hx0_not_wk : x0 ∉ c3Box wk := by
      intro h
      have hple := c3MemBox.mp h
      have hcoord := (ple_iff_coord3.mp hple) s
      rw [hx0_coord, if_pos rfl, hwk_eq_d] at hcoord
      omega
    have hx0_not_corner : x0 ∉ corners X := by
      intro hx0C
      have hwi_eq_x0 : wi = x0 :=
        (mem_corners.mp hx0C).2.2 wi (mem_corners.mp hwiC).1 hx0_le_wi
      have hu_le_x0 : ple u x0 := by
        rw [← hwi_eq_x0]; exact hu_le_wi
      have hu_eq_x0 : u = x0 := by
        apply ext_of_coord3_eq
        intro i
        have h1 := (ple_iff_coord3.mp hx0_le_u) i
        have h2 := (ple_iff_coord3.mp hu_le_x0) i
        omega
      have huc : u ∈ corners X := by rw [hu_eq_x0]; exact hx0C
      exact ((vertex_iff_not_max hX huX hu0).mp hu_mem) huc
    have hx0V : x0 ∈ verts X :=
      (mem_verts).mpr ((vertex_iff_not_max hX hx0X hx0_0).mpr hx0_not_corner)
    have hx0_c2 : cCard X x0 = 2 := by
      have hfilter_eq : (corners X).filter (fun w => x0 ∈ c3Box w) = {wi, wj} := by
        ext z
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzC, hzbox⟩
          have hz3 := hzC
          rw [hcorners_eq] at hz3
          rcases (by simpa [Finset.mem_insert, Finset.mem_singleton] using hz3) with h1 | h2 | h3
          · left; exact h1
          · right; exact h2
          · exfalso; rw [h3] at hzbox; exact hx0_not_wk hzbox
        · rintro (rfl | rfl)
          · exact ⟨hwiC, hx0_wi⟩
          · exact ⟨hwjC, hx0_wj⟩
      have hcard_pair : ({wi, wj} : Finset P3).card = 2 := by
        have hmem : wi ∉ ({wj} : Finset P3) := by
          simp only [Finset.mem_singleton]
          exact Ne.symm hwj_ne_wi
        rw [Finset.card_insert_of_notMem hmem, Finset.card_singleton]
      rw [cCard, hfilter_eq, hcard_pair]
    have hx0_f1 : fCard X x0 = 1 := by
      rcases cCard_cases hX hc hx0V (hdeg x0 hx0V) with h1 | h2 | h3
      · omega
      · exact h2.2.1
      · omega
    obtain ⟨wl, hwlC, hwl_eq⟩ := fCard_eq_one_iff.mp hx0_f1
    have hsum_x0_le_wi : ple (padd x0 x0) wi := by
      rw [← hwi_eq]
      exact ple_padd_congr hx0_le_u hx0_le_u
    have hwl_eq_wi : wl = wi := by
      have hle : ple wl wi := by rw [← hwl_eq]; exact hsum_x0_le_wi
      have h := (mem_corners.mp hwlC).2.2 wi (mem_corners.mp hwiC).1 hle
      exact h.symm
    have hx0_eq_u : x0 = u := by
      apply ext_of_coord3_eq
      intro i
      have hsum : padd x0 x0 = padd u u := by rw [hwl_eq, hwl_eq_wi, ← hwi_eq]
      have h := congrArg (fun z => coord3 z i) hsum
      rw [coord3_padd, coord3_padd] at h
      omega
    have hu_pattern : ∀ i : Fin 3, coord3 u i = if i = s then coord3 d s + 1 else 0 := by
      intro i
      rw [← hx0_eq_u]
      exact hx0_coord i
    have hd_outside : ∀ i : Fin 3, i ≠ s → coord3 d i = 0 := by
      intro i his
      have hwi_i : coord3 wi i = 0 := by
        simp [hwi_coord i, hu_pattern i, if_neg his]
      have hdle := (ple_iff_coord3.mp (hd_corner wi hwiC)) i
      omega
    -- compare `wj ≤ wi`
    have hwj_le_wi : ple wj wi := by
      rw [ple_iff_coord3]
      intro i
      have hv_le := (ple_iff_coord3.mp hv_le_d) i
      by_cases his : i = s
      · rw [his]
        rw [hwj_coord s, hu_pattern s, if_pos rfl, hwi_coord s, hu_pattern s, if_pos rfl]
        have hvs : coord3 v s ≤ coord3 d s := (ple_iff_coord3.mp hv_le_d) s
        omega
      · rw [hwj_coord i, hu_pattern i, if_neg his, hwi_coord i, hu_pattern i, if_neg his]
        have hdi := hd_outside i his
        have hvi : coord3 v i ≤ coord3 d i := (ple_iff_coord3.mp hv_le_d) i
        omega
    have hcontra : wi = wj :=
      (mem_corners.mp hwjC).2.2 wi (mem_corners.mp hwiC).1 hwj_le_wi
    exact hwj_ne_wi hcontra.symm

  -- No vertex of `V` has `c(u) = 2`.
  have hno_c2 : ∀ u ∈ verts X, cCard X u ≠ 2 := by
    intro u huV h2
    rcases cCard_cases hX hc huV (hdeg u huV) with h1 | h2' | h3
    · omega
    · have := hno_fixed u huV; omega
    · omega
  have hc1_deg : ∀ u ∈ verts X, cCard X u = 1 → (neighborSet X u).card = 1 := by
    intro u huV h1
    rcases cCard_cases hX hc huV (hdeg u huV) with h1' | h2 | h3
    · exact h1'.2.2
    · omega
    · omega
  have hc3_deg : ∀ u ∈ verts X, cCard X u = 3 → (neighborSet X u).card = 3 := by
    intro u huV h3c
    rcases cCard_cases hX hc huV (hdeg u huV) with h1 | h2 | h3
    · omega
    · omega
    · exact h3.2.2
  -- Box decomposition `B_i = C ⊔ (w_i - C)` and `|B_i| = 2|C|`.
  have hbox_decomp : ∀ wc ∈ corners X,
      c3Box wc \ c3Box d = (c3Box d).image (fun v => psub wc v) ∧
      Disjoint (c3Box d) ((c3Box d).image (fun v => psub wc v)) ∧
      (c3Box wc).card = 2 * (c3Box d).card := by
    intro wc hwcC
    have hd_wc : ple d wc := hd_corner wc hwcC
    have hCb_sub_B : c3Box d ⊆ c3Box wc := box_mono hd_wc
    have hB_sub_X : c3Box wc ⊆ X := c3BoxSubsetOfCorner hX hwcC
    have hpsub_zero : psub wc pzero = wc := by
      apply ext_of_coord3_eq; intro i
      rw [coord3_psub, coord3_pzero]; omega
    have hinj_im : Set.InjOn (fun v => psub wc v) (c3Box d : Set P3) := by
      intro a ha b hb hab
      have ha' : ple a wc := ple_trans (c3MemBox.mp (Finset.mem_coe.mp ha)) hd_wc
      have hb' : ple b wc := ple_trans (c3MemBox.mp (Finset.mem_coe.mp hb)) hd_wc
      have hab' : psub wc a = psub wc b := hab
      calc a = psub wc (psub wc a) := (psub_psub ha').symm
           _ = psub wc (psub wc b) := by rw [hab']
           _ = b := psub_psub hb'
    have himg_card : ((c3Box d).image (fun v => psub wc v)).card = (c3Box d).card :=
      Finset.card_image_of_injOn hinj_im
    have hA_sub : (c3Box d).image (fun v => psub wc v) ⊆ c3Box wc \ c3Box d := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨v, hvCb, rfl⟩ := hz
      have hv_le_wc : ple v wc := ple_trans (c3MemBox.mp hvCb) hd_wc
      have hz_box : psub wc v ∈ c3Box wc := c3MemBox.mpr (psub_le_right hv_le_wc)
      have hz_notCb : psub wc v ∉ c3Box d := by
        intro hzCb
        have hsum : padd v (psub wc v) = wc := by
          exact padd_psub hv_le_wc
        by_cases hv0 : v = pzero
        · have hz_eq_wc : psub wc v = wc := by rw [hv0]; exact hpsub_zero
          rw [hz_eq_wc] at hzCb
          have hplewd : ple wc d := c3MemBox.mp hzCb
          have hwd : wc = d := ext_of_coord3_eq (fun i =>
            le_antisymm ((ple_iff_coord3.mp hplewd) i) ((ple_iff_coord3.mp hd_wc) i))
          exact hd_ne wc hwcC hwd.symm
        · by_cases hz0 : psub wc v = pzero
          · have hvwc : wc = v := (psub_eq_zero hv_le_wc).mp hz0
            have hwcd : wc ∈ c3Box d := by rw [hvwc]; exact hvCb
            have hplewd : ple wc d := c3MemBox.mp hwcd
            have hwd : wc = d := ext_of_coord3_eq (fun i =>
              le_antisymm ((ple_iff_coord3.mp hplewd) i) ((ple_iff_coord3.mp hd_wc) i))
            exact hd_ne wc hwcC hwd.symm
          · have hzV : psub wc v ∈ verts X := hCb_ne0 _ hzCb hz0
            have hvV : v ∈ verts X := hCb_ne0 v hvCb hv0
            have hne : psub wc v ≠ v := by
              intro h
              have hfix : padd v v = wc := by
                rw [h] at hsum
                exact hsum
              have hfpos : 0 < fCard X v := by
                rw [fCard]
                exact Finset.card_pos.mpr ⟨wc, Finset.mem_filter.mpr ⟨hwcC, hfix⟩⟩
              have := hno_fixed v hvV
              omega
            have hE : HEdge X (psub wc v) v := by
              refine ⟨hzV, hvV, hne, ?_⟩
              rw [padd_comm, hsum]; exact hwcC
            have hz_c3 : cCard X (psub wc v) = 3 := (hc3_iff _).mpr (c3MemBox.mp hzCb)
            have hv_c3 : cCard X v = 3 := (hc3_iff _).mpr (c3MemBox.mp hvCb)
            have hdz := hc3_deg _ hzV hz_c3
            have hdv := hc3_deg _ hvV hv_c3
            have := hcenter_leaf _ _ hE hdz
            omega
      exact Finset.mem_sdiff.mpr ⟨hz_box, hz_notCb⟩
    have hB_sub_A : c3Box wc \ c3Box d ⊆ (c3Box d).image (fun v => psub wc v) := by
      intro z hz
      have hz' := Finset.mem_sdiff.mp hz
      have hz_box : z ∈ c3Box wc := hz'.1
      have hz_notCb : z ∉ c3Box d := hz'.2
      have hz_le_wc : ple z wc := c3MemBox.mp hz_box
      have hzX : z ∈ X := hB_sub_X hz_box
      by_cases hzwc : z = wc
      · refine Finset.mem_image.mpr ⟨pzero, c3PzeroMemBox d, ?_⟩
        rw [hzwc, hpsub_zero]
      · have hz0 : z ≠ pzero := by
          intro h; apply hz_notCb; rw [h]; exact c3PzeroMemBox d
        have hznotc : z ∉ corners X := by
          intro hzc
          have h := (mem_corners.mp hzc).2.2 wc (mem_corners.mp hwcC).1 hz_le_wc
          exact hzwc h.symm
        have hzV : z ∈ verts X :=
          (mem_verts).mpr ((vertex_iff_not_max hX hzX hz0).mpr hznotc)
        have hc_not3 : cCard X z ≠ 3 := by
          intro h3
          have hple_d : ple z d := (hc3_iff z).mp h3
          exact hz_notCb ((c3MemBox).mpr hple_d)
        have hc1 : cCard X z = 1 := by
          rcases cCard_cases hX hc hzV (hdeg z hzV) with h1 | h2 | h3
          · exact h1.1
          · exact absurd h2.1 (hno_c2 z hzV)
          · exact absurd h3.1 hc_not3
        have hdeg_z : (neighborSet X z).card = 1 := hc1_deg z hzV hc1
        have hnotfix : padd z z ≠ wc := by
          intro h
          have hfpos : 0 < fCard X z := by
            rw [fCard]
            exact Finset.card_pos.mpr ⟨wc, Finset.mem_filter.mpr ⟨hwcC, h⟩⟩
          have := hno_fixed z hzV
          omega
        let v := psub wc z
        have hvV : v ∈ verts X := psub_mem_verts hX hwcC hzV hz_box
        have hE : HEdge X z v := psub_HEdge hX hwcC hzV hz_box hnotfix
        have hv_deg : (neighborSet X v).card = 3 := hleaf_center z v hE hdeg_z
        have hv_c3 : cCard X v = 3 := by
          rcases cCard_cases hX hc hvV (hdeg v hvV) with h1 | h2 | h3
          · omega
          · omega
          · exact h3.1
        have hv_d : ple v d := (hc3_iff v).mp hv_c3
        have hvCb : v ∈ c3Box d := (c3MemBox).mpr hv_d
        refine Finset.mem_image.mpr ⟨v, hvCb, ?_⟩
        exact psub_psub hz_le_wc
    have hboxdiff : c3Box wc \ c3Box d = (c3Box d).image (fun v => psub wc v) :=
      Finset.Subset.antisymm hB_sub_A hA_sub
    have hdisj : Disjoint (c3Box d) ((c3Box d).image (fun v => psub wc v)) := by
      rw [Finset.disjoint_left]
      intro z hzCb hzA
      rw [Finset.mem_image] at hzA
      obtain ⟨v, hvCb, rfl⟩ := hzA
      have hv_le_wc : ple v wc := ple_trans (c3MemBox.mp hvCb) hd_wc
      have hsum : padd v (psub wc v) = wc := by
        exact padd_psub hv_le_wc
      by_cases hz0 : psub wc v = pzero
      · have hvwc : wc = v := (psub_eq_zero hv_le_wc).mp hz0
        have hwcd : wc ∈ c3Box d := by rw [hvwc]; exact hvCb
        have hplewd : ple wc d := c3MemBox.mp hwcd
        have hwd : wc = d := ext_of_coord3_eq (fun i =>
          le_antisymm ((ple_iff_coord3.mp hplewd) i) ((ple_iff_coord3.mp hd_wc) i))
        exact hd_ne wc hwcC hwd.symm
      · by_cases hv0 : v = pzero
        · have hz_eq_wc : psub wc v = wc := by rw [hv0]; exact hpsub_zero
          rw [hz_eq_wc] at hzCb
          have hplewd : ple wc d := c3MemBox.mp hzCb
          have hwd : wc = d := ext_of_coord3_eq (fun i =>
            le_antisymm ((ple_iff_coord3.mp hplewd) i) ((ple_iff_coord3.mp hd_wc) i))
          exact hd_ne wc hwcC hwd.symm
        · have hzV : psub wc v ∈ verts X := hCb_ne0 _ hzCb hz0
          have hvV : v ∈ verts X := hCb_ne0 v hvCb hv0
          have hne : psub wc v ≠ v := by
            intro h
            have hfix : padd v v = wc := by
              rw [h] at hsum
              exact hsum
            have hfpos : 0 < fCard X v := by
              rw [fCard]
              exact Finset.card_pos.mpr ⟨wc, Finset.mem_filter.mpr ⟨hwcC, hfix⟩⟩
            have := hno_fixed v hvV
            omega
          have hE : HEdge X (psub wc v) v := by
            refine ⟨hzV, hvV, hne, ?_⟩
            rw [padd_comm, hsum]; exact hwcC
          have hz_c3 : cCard X (psub wc v) = 3 := (hc3_iff _).mpr (c3MemBox.mp hzCb)
          have hv_c3 : cCard X v = 3 := (hc3_iff _).mpr (c3MemBox.mp hvCb)
          have hdz := hc3_deg _ hzV hz_c3
          have hdv := hc3_deg _ hvV hv_c3
          have := hcenter_leaf _ _ hE hdz
          omega
    have hbox_card : (c3Box wc).card = 2 * (c3Box d).card := by
      have hsplit : c3Box wc = c3Box d ∪ (c3Box wc \ c3Box d) := by
        ext z
        rw [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hzz
          by_cases hzd : z ∈ c3Box d
          · exact Or.inl hzd
          · exact Or.inr ⟨hzz, hzd⟩
        · rintro (h | ⟨h, _⟩)
          · exact hCb_sub_B h
          · exact h
      have hdisjdiff : Disjoint (c3Box d) (c3Box wc \ c3Box d) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        exact (Finset.mem_sdiff.mp hz').2 hz
      have hsplit_card : (c3Box wc).card = (c3Box d ∪ (c3Box wc \ c3Box d)).card :=
        congrArg Finset.card hsplit
      calc (c3Box wc).card = (c3Box d ∪ (c3Box wc \ c3Box d)).card := hsplit_card
        _ = (c3Box d).card + (c3Box wc \ c3Box d).card :=
            Finset.card_union_of_disjoint hdisjdiff
        _ = (c3Box d).card + (c3Box d).card := by rw [hboxdiff, himg_card]
        _ = 2 * (c3Box d).card := by omega
    exact ⟨hboxdiff, hdisj, hbox_card⟩
  -- Every corner exceeds `d` in a unique coordinate.
  have hex_exceed : ∀ wc ∈ corners X, ∃ s : Fin 3, coord3 d s < coord3 wc s := by
    intro wc hwcC
    by_contra h
    push Not at h
    have hle : ple wc d := by
      rw [ple_iff_coord3]
      intro i
      have := h i
      omega
    have hwd : wc = d := ext_of_coord3_eq (fun i =>
      le_antisymm ((ple_iff_coord3.mp hle) i) ((ple_iff_coord3.mp (hd_corner wc hwcC)) i))
    exact hd_ne wc hwcC hwd.symm
  let sfun : P3 → Fin 3 := fun wc =>
    if h : wc ∈ corners X then Classical.choose (hex_exceed wc h) else 0
  have sfun_spec : ∀ wc ∈ corners X, coord3 d (sfun wc) < coord3 wc (sfun wc) := by
    intro wc hwcC
    dsimp [sfun]
    rw [dif_pos hwcC]
    exact Classical.choose_spec (hex_exceed wc hwcC)
  have hdiff_outside : ∀ wc ∈ corners X, ∀ i : Fin 3,
      i ≠ sfun wc → coord3 wc i = coord3 d i := by
    intro wc hwcC i his
    let s := sfun wc
    have hs : coord3 d s < coord3 wc s := sfun_spec wc hwcC
    let x : P3 := axisP s (coord3 d s + 1)
    have hx_coord : ∀ j : Fin 3, coord3 x j = if j = s then coord3 d s + 1 else 0 :=
      fun j => coord3_axisP s (coord3 d s + 1) j
    have hx_le_wc : ple x wc := by
      rw [ple_iff_coord3]
      intro j
      rw [hx_coord]
      by_cases hjs : j = s
      · rw [if_pos hjs, hjs]
        omega
      · rw [if_neg hjs]; exact Nat.zero_le _
    have hx_box : x ∈ c3Box wc := c3MemBox.mpr hx_le_wc
    have hx_notCb : x ∉ c3Box d := by
      intro h
      have hcoord := (ple_iff_coord3.mp (c3MemBox.mp h)) s
      rw [hx_coord, if_pos rfl] at hcoord
      omega
    have hx_diff : x ∈ c3Box wc \ c3Box d := Finset.mem_sdiff.mpr ⟨hx_box, hx_notCb⟩
    have hbd := (hbox_decomp wc hwcC).1
    rw [hbd] at hx_diff
    rw [Finset.mem_image] at hx_diff
    obtain ⟨v, hvCb, hvx⟩ := hx_diff
    have hv_le_wc : ple v wc := ple_trans (c3MemBox.mp hvCb) (hd_corner wc hwcC)
    have hsum : padd v x = wc := by
      rw [← hvx]
      exact padd_psub hv_le_wc
    have hsum_coord := congrArg (fun z => coord3 z i) hsum
    rw [coord3_padd] at hsum_coord
    have hxi : coord3 x i = 0 := by
      rw [hx_coord, if_neg his]
    rw [hxi, add_zero] at hsum_coord
    have hvi : coord3 v i ≤ coord3 d i := (ple_iff_coord3.mp (c3MemBox.mp hvCb)) i
    have hdi : coord3 d i ≤ coord3 wc i := (ple_iff_coord3.mp (hd_corner wc hwcC)) i
    omega
  have hsfun_inj : ∀ wc ∈ corners X, ∀ wc' ∈ corners X,
      sfun wc = sfun wc' → wc = wc' := by
    intro wc hwcC wc' hwc'C hss
    by_contra hne
    have hout1 := hdiff_outside wc hwcC
    have hout2 := hdiff_outside wc' hwc'C
    by_cases hcomp : coord3 wc (sfun wc) ≤ coord3 wc' (sfun wc)
    · have hple : ple wc wc' := by
        rw [ple_iff_coord3]
        intro i
        by_cases his : i = sfun wc
        · rw [his]; exact hcomp
        · rw [hout1 i his]
          have his' : i ≠ sfun wc' := by rwa [← hss]
          rw [hout2 i his']
      have h := (mem_corners.mp hwcC).2.2 wc' (mem_corners.mp hwc'C).1 hple
      exact hne h.symm
    · have hgt : coord3 wc' (sfun wc) ≤ coord3 wc (sfun wc) := by omega
      have hple : ple wc' wc := by
        rw [ple_iff_coord3]
        intro i
        by_cases his : i = sfun wc
        · rw [his]; exact hgt
        · rw [hout1 i his]
          have his' : i ≠ sfun wc' := by rwa [← hss]
          rw [hout2 i his']
      have h := (mem_corners.mp hwc'C).2.2 wc (mem_corners.mp hwcC).1 hple
      exact hne h
  let F : Finset (Fin 3) := (corners X).image sfun
  have hFcard : F.card = 3 := by
    rw [Finset.card_image_of_injOn]
    · exact hc
    · intro a ha b hb hab
      exact hsfun_inj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
  have hFuniv : F = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ F)
    simp [hFcard]
  -- Each corner is `wc d s` for its unique exceeding coordinate `s`.
  have hcorner_eq_wcd : ∀ w0 ∈ corners X, w0 = wc d (sfun w0) := by
    intro w0 hw0C
    let s := sfun w0
    have hs : coord3 d s < coord3 w0 s := sfun_spec w0 hw0C
    have hout := hdiff_outside w0 hw0C
    have hcard_eq : (c3Box w0).card = 2 * (c3Box d).card := (hbox_decomp w0 hw0C).2.2
    have hprod_eq : ∏ i : Fin 3, (coord3 w0 i + 1) =
        2 * ∏ i : Fin 3, (coord3 d i + 1) := by
      rw [← card_box_coord3, ← card_box_coord3]
      exact hcard_eq
    let P : ℕ := ∏ i ∈ (Finset.univ : Finset (Fin 3)).erase s, (coord3 d i + 1)
    have hPpos : 0 < P := by
      apply Finset.prod_pos
      intro i hi
      omega
    have hprod_wc : ∏ i ∈ (Finset.univ : Finset (Fin 3)).erase s, (coord3 w0 i + 1) = P := by
      apply Finset.prod_congr rfl
      intro i hi
      have his : i ≠ s := (Finset.mem_erase.mp hi).1
      rw [hout i his]
    have hsplit_wc := Finset.mul_prod_erase (Finset.univ : Finset (Fin 3))
      (fun i => coord3 w0 i + 1) (Finset.mem_univ s)
    have hsplit_d := Finset.mul_prod_erase (Finset.univ : Finset (Fin 3))
      (fun i => coord3 d i + 1) (Finset.mem_univ s)
    have hmul : (coord3 w0 s + 1) * P =
        2 * ((coord3 d s + 1) * P) := by
      have h1 : (coord3 w0 s + 1) * P = ∏ i : Fin 3, (coord3 w0 i + 1) := by
        rw [← hprod_wc, hsplit_wc]
      have h2 : (coord3 d s + 1) * P = ∏ i : Fin 3, (coord3 d i + 1) := by
        rw [show P = ∏ i ∈ (Finset.univ : Finset (Fin 3)).erase s,
          (coord3 d i + 1) from rfl, hsplit_d]
      rw [h1, h2, hprod_eq]
    have hEq2 : (coord3 w0 s + 1) * P = (2 * (coord3 d s + 1)) * P := by
      rw [hmul]; ring
    have hsc := Nat.mul_right_cancel hPpos hEq2
    apply ext_of_coord3_eq
    intro i
    by_cases his : i = s
    · rw [his, coord3_wc, if_pos rfl]
      omega
    · rw [coord3_wc, if_neg his, add_zero]
      exact hout i his
  -- The corners of `X` are exactly the three corners of `P_d`.
  have hcorners_Pd : corners X = (Finset.univ : Finset (Fin 3)).image (wc d) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · intro hwC
      exact ⟨sfun w, Finset.mem_univ _, (hcorner_eq_wcd w hwC).symm⟩
    · rintro ⟨s, _, rfl⟩
      have hmemF : s ∈ F := by rw [hFuniv]; exact Finset.mem_univ s
      rw [Finset.mem_image] at hmemF
      obtain ⟨w1, hw1C, hw1_s⟩ := hmemF
      have hw1_eq : w1 = wc d s := by
        rw [hcorner_eq_wcd w1 hw1C, hw1_s]
      rw [← hw1_eq]
      exact hw1C
  refine ⟨d, ?_⟩
  rw [divset_eq_biUnion_boxes hX hCne]
  unfold c3Pd
  ext z
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hwC, hwz⟩
    rw [hcorners_Pd] at hwC
    rw [Finset.mem_image] at hwC
    obtain ⟨i, _, rfl⟩ := hwC
    exact ⟨i, Finset.mem_univ _, hwz⟩
  · rintro ⟨i, _, hiz⟩
    refine ⟨wc d i, ?_, hiz⟩
    rw [hcorners_Pd]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Theorem `thm:c3equality` (Paper 33 v4).

For a finite nonempty divset `X ⊂ ℕ³` with `|X₁| = 3` and exactly three maximal
monomials, `M(X) = 0` if and only if, after a coordinate permutation, `X = P_d`
for some `d ∈ ℕ³`.

The forward direction is unconditional (`c3_equality_forward`).  The converse
uses the invariant computation `M(P_d) = 0` of Theorem `thm:pdfamily`, passed
as the explicit bridge `Prop` `PFamilyMarginBridge`. -/
theorem thm_c3equality (hbridge : PFamilyMarginBridge) (X : Finset P3)
    (hX : IsDivset X) (hne : X.Nonempty) (hn1 : n1 X = 3)
    (hc : (corners X).card = 3) :
    margin X = 0 ↔ ∃ (σ : Equiv.Perm (Fin 3)) (d : P3),
      c3PermFinset σ X = c3Pd d := by
  constructor
  · intro hm
    obtain ⟨d, hXd⟩ := c3_equality_forward hX hn1 hc hm
    refine ⟨1, d, ?_⟩
    rw [permFinset_one]
    exact hXd
  · rintro ⟨σ, d, hσ⟩
    have h1 := congrArg (c3PermFinset σ.symm) hσ
    rw [permFinset_symm_permFinset, permFinset_Pd] at h1
    rw [h1]
    exact hbridge (permP σ.symm d)

end Forward

end


/-! ## Discharging the `PFamilyMarginBridge` from `thm:pdfamily` -/

/-- The two definitions of the equality family `P_d` agree:
the `c3` union of the three boxes with corners `wc d i = d + (d_i+1)e_i`
is the `Equality` tripod `Pd d = ⋃_i [0, d + (d_i+1)e_i]`. -/
lemma c3Pd_eq_Pd (d : P3) : c3Pd d = Pd d := by
  ext u
  rw [c3MemPd, mem_Pd]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      rw [mem_box1]
      simpa [wc, ofCoord3, coord3, ple] using hi
    · right; left
      rw [mem_box2]
      simpa [wc, ofCoord3, coord3, ple] using hi
    · right; right
      rw [mem_box3]
      simpa [wc, ofCoord3, coord3, ple] using hi
  · intro hu
    rcases hu with h1 | h2 | h3
    · refine ⟨0, ?_⟩
      rw [mem_box1] at h1
      simpa [wc, ofCoord3, coord3, ple] using h1
    · refine ⟨1, ?_⟩
      rw [mem_box2] at h2
      simpa [wc, ofCoord3, coord3, ple] using h2
    · refine ⟨2, ?_⟩
      rw [mem_box3] at h3
      simpa [wc, ofCoord3, coord3, ple] using h3

/-- The bridge `PFamilyMarginBridge` of `thm:c3equality` is now proved from
Theorem `thm:pdfamily` (`margin_Pd_eq_zero`). -/
theorem pFamilyMarginBridge_proof : PFamilyMarginBridge := by
  intro d
  rw [c3Pd_eq_Pd d]
  exact margin_Pd_eq_zero d

/-- Theorem `thm:c3equality`, unconditional: the converse uses the proved
`PFamilyMarginBridge`, so there is no remaining assumption. -/
theorem thm_c3equality_unconditional (X : Finset P3)
    (hX : IsDivset X) (hne : X.Nonempty) (hn1 : n1 X = 3)
    (hc : (corners X).card = 3) :
    margin X = 0 ↔ ∃ (σ : Equiv.Perm (Fin 3)) (d : P3),
      c3PermFinset σ X = c3Pd d :=
  thm_c3equality pFamilyMarginBridge_proof X hX hne hn1 hc

end NumericalSemigroup.Paper33

#print axioms NumericalSemigroup.Paper33.thm_c3equality
#print axioms NumericalSemigroup.Paper33.c3_equality_forward
#print axioms NumericalSemigroup.Paper33.PFamilyMarginBridge
#print axioms NumericalSemigroup.Paper33.k13_structure
#print axioms NumericalSemigroup.Paper33.c3Pd_eq_Pd
#print axioms NumericalSemigroup.Paper33.pFamilyMarginBridge_proof
#print axioms NumericalSemigroup.Paper33.thm_c3equality_unconditional


