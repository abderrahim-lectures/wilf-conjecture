import NumericalSemigroup.Paper33Base

namespace NumericalSemigroup.Paper33

open scoped BigOperators

set_option linter.all false
noncomputable section

/-! # Two-box complement matching bound LB2 for the loopy sum graph

This file formalizes Lemma 2.1 (two-box complement matching) of
`research/etame-rit-n3b/m8_c45/REPORT.md`: for a divset `X` with distinct
corners `w_i, w_j`, `vm(G(X)) >= |B_{w_i}| - 2 + |L \ B_{w_i}| + E(i,j)`.
-/

/-- Integer box `[0,w]` inside `ℕ³`. -/
def box (w : P3) : Finset P3 :=
  (Finset.range (w.x + 1)).biUnion fun i =>
    (Finset.range (w.y + 1)).biUnion fun j =>
      (Finset.range (w.z + 1)).image fun k => (⟨i, j, k⟩ : P3)

lemma mem_box {w u : P3} : u ∈ box w ↔ ple u w := by
  simp only [box, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ple]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, rfl⟩
    exact ⟨Nat.lt_succ_iff.mp hi, Nat.lt_succ_iff.mp hj, Nat.lt_succ_iff.mp hk⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨u.x, Nat.lt_succ_of_le hx, u.y, Nat.lt_succ_of_le hy, u.z,
      Nat.lt_succ_of_le hz, rfl⟩

lemma pzero_mem_box (w : P3) : pzero ∈ box w := by
  rw [mem_box]; simp [ple, pzero]

lemma self_mem_box (w : P3) : w ∈ box w := by
  rw [mem_box]; simp [ple]

lemma box_subset_of_corner {X : Finset P3} {w : P3} (hX : IsDivset X)
    (hw : w ∈ corners X) : box w ⊆ X := by
  intro u hu
  exact hX.2 w (mem_corners.mp hw).1 u (mem_box.mp hu)

/-- For a corner `w`, every element of `B_w \ {0, w}` is a vertex of `G(X)`. -/
lemma box_mem_verts {X : Finset P3} (hX : IsDivset X) {w u : P3}
    (hw : w ∈ corners X) (hu : u ∈ box w) (hu0 : u ≠ pzero) (huw : u ≠ w) :
    u ∈ verts X := by
  have hple : ple u w := mem_box.mp hu
  have hwX : w ∈ X := (mem_corners.mp hw).1
  have huX : u ∈ X := box_subset_of_corner hX hw hu
  have hvX : psub w u ∈ X := hX.2 w hwX (psub w u) (psub_le_right hple)
  have hv0 : psub w u ≠ pzero := by
    intro hz
    exact huw ((psub_eq_zero hple).mp hz).symm
  rw [mem_verts]
  refine ⟨huX, hu0, psub w u, hvX, hv0, ?_⟩
  show padd u (psub w u) ∈ X
  rw [padd_psub hple]
  exact hwX

/-- The set `B_w \ {0, w}` for a corner `w`. -/
def boxRest (w : P3) : Finset P3 :=
  (box w).filter (fun u => u ≠ pzero ∧ u ≠ w)

lemma mem_boxRest {w u : P3} :
    u ∈ boxRest w ↔ u ∈ box w ∧ u ≠ pzero ∧ u ≠ w := by
  simp [boxRest]

lemma boxRest_ple {w u : P3} (hu : u ∈ boxRest w) : ple u w :=
  mem_box.mp (mem_boxRest.mp hu).1

lemma boxRest_psub_mem {w u : P3} (hu : u ∈ boxRest w) :
    psub w u ∈ boxRest w := by
  obtain ⟨hbox, hu0, huw⟩ := mem_boxRest.mp hu
  have hple : ple u w := mem_box.mp hbox
  refine mem_boxRest.mpr ⟨mem_box.mpr (psub_le_right hple), ?_, ?_⟩
  · intro hz
    exact huw ((psub_eq_zero hple).mp hz).symm
  · intro hEq
    have hsum : padd u w = w := by
      have h1 := padd_psub hple
      rw [hEq] at h1
      exact h1
    have hx : u.x = 0 := by
      have := congrArg P3.x hsum
      simp [padd] at this
      omega
    have hy : u.y = 0 := by
      have := congrArg P3.y hsum
      simp [padd] at this
      omega
    have hz : u.z = 0 := by
      have := congrArg P3.z hsum
      simp [padd] at this
      omega
    exact hu0 (P3.ext' hx hy hz)

lemma psub_boxRest_invol {w u : P3} (hu : u ∈ boxRest w) :
    psub w (psub w u) = u := by
  have hple : ple u w := boxRest_ple hu
  apply P3.ext' <;> simp [psub] <;> unfold ple at hple <;> omega

lemma boxRest_card {w : P3} (hw0 : w ≠ pzero) :
    (boxRest w).card = (box w).card - 2 := by
  have h0 : pzero ∈ box w := pzero_mem_box w
  have hw : w ∈ box w := self_mem_box w
  have hne : (pzero : P3) ≠ w := fun h => hw0 h.symm
  have hEq : boxRest w = ((box w).erase pzero).erase w := by
    ext u
    simp only [boxRest, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hEq]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0, hw⟩)]
  rw [Finset.card_erase_of_mem h0]
  omega

/-- The complement involution matching on `B_w \ {0,w}`. -/
def boxMatching {X : Finset P3} {w : P3} (hX : IsDivset X) (hw : w ∈ corners X) :
    LoopyMatching X where
  S := boxRest w
  partner := fun u => psub w u
  hS := fun u hu => box_subset_of_corner hX hw (mem_boxRest.mp hu).1
  hS0 := fun u hu => (mem_boxRest.mp hu).2.1
  hpartner := fun u hu => boxRest_psub_mem hu
  hinvol := fun u hu => psub_boxRest_invol hu
  hsum := fun u hu => by
    rw [padd_psub (boxRest_ple hu)]
    exact (mem_corners.mp hw).1

lemma vm_ge_box {X : Finset P3} {w : P3} (hX : IsDivset X) (hw : w ∈ corners X) :
    (box w).card - 2 ≤ vm X := by
  have h := le_vm (boxMatching hX hw)
  change (boxRest w).card ≤ vm X at h
  rw [boxRest_card (mem_corners.mp hw).2.1] at h
  exact h


/-! ## The second box: `M_{i,j}^{out}` -/

/-- Elements of `B_{w_j}` whose box-complement partner also lies outside `B_{w_i}`. -/
def S2 (wi wj : P3) : Finset P3 :=
  (box wj).filter (fun u => u ∉ box wi ∧ psub wj u ∉ box wi)

lemma mem_S2 {wi wj u : P3} :
    u ∈ S2 wi wj ↔ u ∈ box wj ∧ u ∉ box wi ∧ psub wj u ∉ box wi := by
  simp [S2]

lemma S2_subset_boxj {wi wj : P3} : S2 wi wj ⊆ box wj :=
  fun u hu => (mem_S2.mp hu).1

lemma S2_not_boxi {wi wj u : P3} (hu : u ∈ S2 wi wj) : u ∉ box wi :=
  (mem_S2.mp hu).2.1

lemma S2_psub_not_boxi {wi wj u : P3} (hu : u ∈ S2 wi wj) :
    psub wj u ∉ box wi :=
  (mem_S2.mp hu).2.2

lemma psub_psub_cancel {u w : P3} (h : ple u w) : psub w (psub w u) = u := by
  apply P3.ext' <;> simp [psub] <;> unfold ple at h <;> omega

lemma S2_psub_mem {wi wj u : P3} (hu : u ∈ S2 wi wj) : psub wj u ∈ S2 wi wj := by
  obtain ⟨hb, hni, hnp⟩ := mem_S2.mp hu
  have hple : ple u wj := mem_box.mp hb
  refine mem_S2.mpr ⟨mem_box.mpr (psub_le_right hple), hnp, ?_⟩
  rw [psub_psub_cancel hple]
  exact hni

lemma S2_vertices {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) {u : P3} (hu : u ∈ S2 wi wj) :
    u ∈ verts X := by
  have hb : u ∈ box wj := S2_subset_boxj hu
  have hni : u ∉ box wi := S2_not_boxi hu
  have hnp : psub wj u ∉ box wi := S2_psub_not_boxi hu
  have hu0 : u ≠ pzero := by
    intro h; exact hni (h ▸ pzero_mem_box wi)
  have huw : u ≠ wj := by
    intro h
    apply hnp
    have hz : psub wj u = pzero := by
      rw [h]; apply P3.ext' <;> simp [psub, pzero]
    rw [hz]
    exact pzero_mem_box wi
  exact box_mem_verts hX hwj hb hu0 huw

lemma mem_loopSet_iff {X : Finset P3} {u : P3} (hu : u ∈ verts X) :
    u ∈ loopSet X ↔ padd u u ∈ X := by
  simp [loopSet, hu]

/-- The `E(i,j)` set: unlooped vertices of `S2`. -/
def Eset (X : Finset P3) (wi wj : P3) : Finset P3 :=
  (S2 wi wj).filter (fun u => padd u u ∉ X)

lemma Eset_eq_sdiff {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) :
    Eset X wi wj = S2 wi wj \ loopSet X := by
  ext u
  simp only [Eset, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hu, hnot⟩
    refine ⟨hu, ?_⟩
    intro hl
    exact hnot ((mem_loopSet_iff (S2_vertices hX hwi hwj hu)).mp hl)
  · rintro ⟨hu, hnot⟩
    refine ⟨hu, ?_⟩
    intro h2
    exact hnot ((mem_loopSet_iff (S2_vertices hX hwi hwj hu)).mpr h2)

/-- The vertex set of the two-box matching. -/
noncomputable def LBset (X : Finset P3) (wi wj : P3) : Finset P3 :=
  boxRest wi ∪ (((loopSet X) \ box wi) ∪ S2 wi wj)

/-- The partner map of the two-box matching. -/
def LBpartner (wi wj u : P3) : P3 :=
  if u ∈ S2 wi wj then psub wj u
  else if u ∈ boxRest wi then psub wi u
  else u

lemma disjoint_boxRest_boxi (X : Finset P3) (wi : P3) :
    Disjoint (boxRest wi) ((loopSet X) \ box wi) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  exact (Finset.mem_sdiff.mp h2).2 (mem_boxRest.mp h1).1

lemma disjoint_boxRest_S2 (wi wj : P3) : Disjoint (boxRest wi) (S2 wi wj) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  exact S2_not_boxi h2 (mem_boxRest.mp h1).1

lemma disjoint_boxRest_union (X : Finset P3) (wi wj : P3) :
    Disjoint (boxRest wi) (((loopSet X) \ box wi) ∪ S2 wi wj) := by
  rw [Finset.disjoint_union_right]
  exact ⟨disjoint_boxRest_boxi X wi, disjoint_boxRest_S2 wi wj⟩

lemma LBset_card (X : Finset P3) (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) :
    (LBset X wi wj).card =
      (box wi).card - 2 + ((loopSet X) \ box wi).card + (Eset X wi wj).card := by
  classical
  have h1 : (LBset X wi wj).card =
      (boxRest wi).card + (((loopSet X) \ box wi) ∪ S2 wi wj).card := by
    rw [LBset, Finset.card_union_of_disjoint (disjoint_boxRest_union X wi wj)]
  -- split `A ∪ S2` into `A` and `S2 \ A`
  have hdisj : Disjoint ((loopSet X) \ box wi) (S2 wi wj \ ((loopSet X) \ box wi)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hunion : ((loopSet X) \ box wi) ∪ (S2 wi wj \ ((loopSet X) \ box wi)) =
      ((loopSet X) \ box wi) ∪ S2 wi wj := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h2 : (((loopSet X) \ box wi) ∪ S2 wi wj).card =
      ((loopSet X) \ box wi).card + (S2 wi wj \ ((loopSet X) \ box wi)).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h3 : S2 wi wj \ ((loopSet X) \ box wi) = S2 wi wj \ loopSet X := by
    ext u
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hS2, hnot⟩
      exact ⟨hS2, fun hl => hnot ⟨hl, fun hb => S2_not_boxi hS2 hb⟩⟩
    · rintro ⟨hS2, hnot⟩
      exact ⟨hS2, fun hc => hnot hc.1⟩
  rw [h1, h2, h3, Eset_eq_sdiff hX hwi hwj, boxRest_card (mem_corners.mp hwi).2.1]
  omega

/-! ## Verification of the two-box matching -/

lemma loopSet_subset_verts (X : Finset P3) : loopSet X ⊆ verts X :=
  fun u hu => (Finset.mem_filter.mp hu).1

lemma boxRest_subset_box (w : P3) : boxRest w ⊆ box w :=
  fun u hu => (mem_boxRest.mp hu).1

lemma LBset_subset_X {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) :
    LBset X wi wj ⊆ X := by
  intro u hu
  simp only [LBset, Finset.mem_union, Finset.mem_sdiff] at hu
  rcases hu with h | ⟨h, _⟩ | h
  · exact box_subset_of_corner hX hwi (mem_boxRest.mp h).1
  · exact (mem_verts.mp (loopSet_subset_verts X h)).1
  · exact box_subset_of_corner hX hwj (S2_subset_boxj h)

lemma LBset_mem_verts {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) {u : P3}
    (hu : u ∈ LBset X wi wj) : u ∈ verts X := by
  simp only [LBset, Finset.mem_union, Finset.mem_sdiff] at hu
  rcases hu with h | ⟨h, _⟩ | h
  · exact box_mem_verts hX hwi (mem_boxRest.mp h).1 (mem_boxRest.mp h).2.1
      (mem_boxRest.mp h).2.2
  · exact loopSet_subset_verts X h
  · exact S2_vertices hX hwi hwj h

lemma LBset_ne_zero {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) {u : P3}
    (hu : u ∈ LBset X wi wj) : u ≠ pzero :=
  (mem_verts.mp (LBset_mem_verts hX hwi hwj hu)).2.1

lemma LBpartner_mem {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) {u : P3}
    (hu : u ∈ LBset X wi wj) :
    LBpartner wi wj u ∈ LBset X wi wj := by
  by_cases h2 : u ∈ S2 wi wj
  · simp only [LBpartner, if_pos h2]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (S2_psub_mem h2))
  · by_cases h1 : u ∈ boxRest wi
    · simp only [LBpartner, if_neg h2, if_pos h1]
      exact Finset.mem_union_left _ (boxRest_psub_mem h1)
    · have hmem : u ∈ LBset X wi wj := hu
      simp only [LBset, Finset.mem_union, Finset.mem_sdiff] at hmem
      have hL : u ∈ loopSet X ∧ u ∉ box wi := by
        rcases hmem with h | h | h
        · exact absurd h h1
        · exact h
        · exact absurd h h2
      simp only [LBpartner, if_neg h2, if_neg h1]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr hL))

lemma LBpartner_invol {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) {u : P3}
    (hu : u ∈ LBset X wi wj) :
    LBpartner wi wj (LBpartner wi wj u) = u := by
  by_cases h2 : u ∈ S2 wi wj
  · have h2' : LBpartner wi wj u = psub wj u := if_pos h2
    have hmem : psub wj u ∈ S2 wi wj := S2_psub_mem h2
    have h3 : LBpartner wi wj (psub wj u) = psub wj (psub wj u) := by
      simp only [LBpartner, if_pos hmem]
    rw [h2', h3, psub_psub_cancel (mem_box.mp (mem_S2.mp h2).1)]
  · by_cases h1 : u ∈ boxRest wi
    · have h1' : LBpartner wi wj u = psub wi u := by
        simp only [LBpartner, if_neg h2, if_pos h1]
      have hmem : psub wi u ∈ boxRest wi := boxRest_psub_mem h1
      have hnot2 : psub wi u ∉ S2 wi wj := fun h =>
        S2_not_boxi h (mem_boxRest.mp hmem).1
      rw [h1', LBpartner, if_neg hnot2, if_pos hmem]
      exact psub_boxRest_invol h1
    · have hmem : u ∈ LBset X wi wj := hu
      simp only [LBset, Finset.mem_union, Finset.mem_sdiff] at hmem
      have hL : u ∈ loopSet X ∧ u ∉ box wi := by
        rcases hmem with h | h | h
        · exact absurd h h1
        · exact h
        · exact absurd h h2
      have hp : LBpartner wi wj u = u := by
        simp only [LBpartner, if_neg h2, if_neg h1]
      rw [hp, hp]

lemma LBpartner_sum {X : Finset P3} (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) {u : P3}
    (hu : u ∈ LBset X wi wj) :
    padd u (LBpartner wi wj u) ∈ X := by
  by_cases h2 : u ∈ S2 wi wj
  · have hp : LBpartner wi wj u = psub wj u := if_pos h2
    rw [hp, padd_psub (mem_box.mp (mem_S2.mp h2).1)]
    exact (mem_corners.mp hwj).1
  · by_cases h1 : u ∈ boxRest wi
    · have hp : LBpartner wi wj u = psub wi u := by
        simp only [LBpartner, if_neg h2, if_pos h1]
      rw [hp, padd_psub (boxRest_ple h1)]
      exact (mem_corners.mp hwi).1
    · have hmem : u ∈ LBset X wi wj := hu
      simp only [LBset, Finset.mem_union, Finset.mem_sdiff] at hmem
      have hL : u ∈ loopSet X ∧ u ∉ box wi := by
        rcases hmem with h | h | h
        · exact absurd h h1
        · exact h
        · exact absurd h h2
      have hp : LBpartner wi wj u = u := by
        simp only [LBpartner, if_neg h2, if_neg h1]
      rw [hp]
      exact (mem_loopSet_iff (loopSet_subset_verts X hL.1)).mp hL.1

/-- The two-box complement matching as a `LoopyMatching`. -/
noncomputable def LBmatching (X : Finset P3) (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) : LoopyMatching X where
  S := LBset X wi wj
  partner := LBpartner wi wj
  hS := fun u hu => LBset_subset_X hX hwi hwj hu
  hS0 := fun u hu => LBset_ne_zero hX hwi hwj hu
  hpartner := fun u hu => LBpartner_mem hX hwi hwj hu
  hinvol := fun u hu => LBpartner_invol hX hwi hwj hu
  hsum := fun u hu => LBpartner_sum hX hwi hwj hu

/-- **Lemma 2.1 (two-box complement matching bound).** For distinct corners
`w_i, w_j` of a divset `X`:
`vm(G(X)) >= |B_{w_i}| - 2 + |L \ B_{w_i}| + |E(i,j)|`. -/
theorem LB2_bound (X : Finset P3) (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) (hne : wi ≠ wj) :
    (box wi).card - 2 + ((loopSet X) \ box wi).card + (Eset X wi wj).card ≤ vm X := by
  have h := le_vm (LBmatching X hX hwi hwj)
  change (LBset X wi wj).card ≤ vm X at h
  rwa [LBset_card X hX hwi hwj] at h

end

end NumericalSemigroup.Paper33
