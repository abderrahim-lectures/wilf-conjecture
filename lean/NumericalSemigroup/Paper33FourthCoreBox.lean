import NumericalSemigroup.Paper33LB2

/-! # Lemma `lem:boxengine`: the sequential multi-box matching engine

This file formalizes the sequential multi-box reflection matching engine of
Paper 33 v4, Lemma `lem:boxengine` (reported as Lemma S in
`results/etame-rit-n3c.md`, §2.4).  Given a divset `X` and a list of corners,
the engine scans the corners in order, at each corner `w` adding every
disjoint non-fixed complementary pair `{u, w-u}` with both endpoints unused
and at least one endpoint fcUnlooped, and finally loops every unused looped
vertex.  We prove that the result is a valid `LoopyMatching`, compute its
coverage `LBS`, and prove that when the order starts with `wi, wj` its
coverage dominates the two-box bound `LB2(i,j)` of `Paper33LB2`. -/

namespace NumericalSemigroup.Paper33

open scoped BigOperators
set_option linter.all false
noncomputable section

/-! ## Unlooped vertices and one engine step -/

/-- The fcUnlooped vertices `U = V \ L` of the sum graph of a divset. -/
def fcUnlooped (X : Finset P3) : Finset P3 :=
  verts X \ loopSet X

/-- Membership in the fcUnlooped vertex set. -/
lemma mem_unlooped {X : Finset P3} {u : P3} :
    u ∈ fcUnlooped X ↔ u ∈ verts X ∧ u ∉ loopSet X := by
  simp [fcUnlooped]

/-- Every fcUnlooped vertex is a vertex, and every vertex lies in `X`. -/
lemma unlooped_subset_verts (X : Finset P3) : fcUnlooped X ⊆ verts X :=
  Finset.sdiff_subset

/-- Every vertex belongs to the divset. -/
lemma verts_subset_X (X : Finset P3) : verts X ⊆ X :=
  fun u hu => (mem_verts.mp hu).1

/-- A vertex is never a corner. -/
lemma verts_ne_corner {X : Finset P3} (hX : IsDivset X) {u w : P3}
    (hu : u ∈ verts X) (hw : w ∈ corners X) : u ≠ w := by
  intro hEq
  subst hEq
  have hnot := (vertex_iff_not_max hX (mem_verts.mp hu).1 (mem_verts.mp hu).2.1).mp
    (mem_verts.mp hu)
  exact hnot hw

/-- The set of vertices newly added at the step with current corner `w` and
already-used set `used`: elements `u` in `B_w \ {0,w}` such that `u` and
`w-u` are both unused and at least one of them is fcUnlooped. -/
def boxStepNew (X : Finset P3) (used : Finset P3) (w : P3) : Finset P3 :=
  (boxRest w).filter (fun u =>
    u ∉ used ∧ psub w u ∉ used ∧
      (u ∈ fcUnlooped X ∨ psub w u ∈ fcUnlooped X))

/-- Membership in `boxStepNew`. -/
lemma mem_boxStepNew_iff {X : Finset P3} {used : Finset P3} {w u : P3} :
    u ∈ boxStepNew X used w ↔
      u ∈ boxRest w ∧ u ∉ used ∧ psub w u ∉ used ∧
        (u ∈ fcUnlooped X ∨ psub w u ∈ fcUnlooped X) := by
  simp [boxStepNew]

/-- `boxStepNew` is contained in `boxRest w`. -/
lemma boxStepNew_subset_boxRest (X used : Finset P3) (w : P3) :
    boxStepNew X used w ⊆ boxRest w :=
  Finset.filter_subset _ _

/-- Nothing in `boxStepNew` was already used. -/
lemma boxStepNew_not_mem_used {X used : Finset P3} {w u : P3}
    (hu : u ∈ boxStepNew X used w) : u ∉ used :=
  (mem_boxStepNew_iff.mp hu).2.1

/-- `boxStepNew` is closed under the `w`-complement involution. -/
lemma boxStepNew_psub_mem {X used : Finset P3} {w u : P3}
    (hu : u ∈ boxStepNew X used w) : psub w u ∈ boxStepNew X used w := by
  obtain ⟨hbox, hnotu, hnotv, hunl⟩ := mem_boxStepNew_iff.mp hu
  have hvbox : psub w u ∈ boxRest w := boxRest_psub_mem hbox
  have hinvol : psub w (psub w u) = u := psub_boxRest_invol hbox
  refine mem_boxStepNew_iff.mpr ⟨hvbox, hnotv, ?_, ?_⟩
  · rw [hinvol]; exact hnotu
  · rw [hinvol]; exact hunl.symm

/-- Every element newly added at a corner step is a vertex of `X`. -/
lemma boxStepNew_mem_verts {X : Finset P3} (hX : IsDivset X) {used : Finset P3} {w u : P3}
    (hw : w ∈ corners X) (hu : u ∈ boxStepNew X used w) : u ∈ verts X := by
  have hbox := boxStepNew_subset_boxRest X used w hu
  exact box_mem_verts hX hw (mem_boxRest.mp hbox).1 (mem_boxRest.mp hbox).2.1
    (mem_boxRest.mp hbox).2.2

/-- A fixed point of the complement involution is looped, hence never added
as a new pair endpoint. -/
lemma boxStepNew_psub_ne {X : Finset P3} (hX : IsDivset X) {used : Finset P3} {w u : P3}
    (hw : w ∈ corners X) (hu : u ∈ boxStepNew X used w) : psub w u ≠ u := by
  intro hfix
  have hverts : u ∈ verts X := boxStepNew_mem_verts hX hw hu
  have hbox := boxStepNew_subset_boxRest X used w hu
  have hsumX : padd u u ∈ X := by
    have hple : ple u w := boxRest_ple hbox
    have := padd_psub hple
    rw [hfix] at this
    rw [this]
    exact (mem_corners.mp hw).1
  have hloop : u ∈ loopSet X := (mem_loopSet_iff hverts).mpr hsumX
  have hunl := (mem_boxStepNew_iff.mp hu).2.2.2
  rcases hunl with h | h
  · exact (mem_unlooped.mp h).2 hloop
  · rw [hfix] at h
    exact (mem_unlooped.mp h).2 hloop

/-- One state of the engine: the set of already used vertices together with
the recorded partner map. -/
abbrev EngineState := Finset P3 × (P3 → P3)

/-- One engine step at corner `w`: add all pairs from `boxStepNew`, recording
partner `w-u` on the newly covered vertices. -/
def engineStep (X : Finset P3) (st : EngineState) (w : P3) : EngineState :=
  let new := boxStepNew X st.1 w
  (st.1 ∪ new, fun u => if u ∈ new then psub w u else st.2 u)

/-- The initial engine state: nothing used, no partners. -/
def engineInit : EngineState := (∅, fun _ => pzero)

/-- Run the engine over a list of corners. -/
def engineRun (X : Finset P3) (l : List P3) : EngineState :=
  l.foldl (engineStep X) engineInit

/-- The used set grows monotonically when running the engine over a list. -/
lemma foldl_used_ge (X : Finset P3) (l : List P3) (st : EngineState) :
    st.1 ⊆ (l.foldl (engineStep X) st).1 := by
  induction l generalizing st with
  | nil => simp
  | cons w rest ih =>
      simp only [List.foldl_cons]
      have h1 : st.1 ⊆ (engineStep X st w).1 := by
        simp only [engineStep]
        exact Finset.subset_union_left
      exact Finset.Subset.trans h1 (ih (engineStep X st w))

/-- Engine state invariant: used vertices are vertices of `X`, the partner
map stays in the used set, is an involution, and pairs sum into `X`. -/
structure EngineInv (X : Finset P3) (st : EngineState) : Prop where
  used_verts : st.1 ⊆ verts X
  partner_mem : ∀ u ∈ st.1, st.2 u ∈ st.1
  partner_invol : ∀ u ∈ st.1, st.2 (st.2 u) = u
  partner_sum : ∀ u ∈ st.1, padd u (st.2 u) ∈ X

/-- The initial state satisfies the engine invariant. -/
lemma engineInit_inv (X : Finset P3) : EngineInv X engineInit where
  used_verts := by simp [engineInit]
  partner_mem := by simp [engineInit]
  partner_invol := by simp [engineInit]
  partner_sum := by simp [engineInit]

/-- Every new element is disjoint from the previously used set. -/
lemma boxStepNew_disjoint_used (X used : Finset P3) (w : P3) :
    Disjoint (boxStepNew X used w) used := by
  rw [Finset.disjoint_left]
  intro u hu hused
  exact (mem_boxStepNew_iff.mp hu).2.1 hused

/-- One engine step preserves the invariant, provided the corner belongs to
`corners X`. -/
lemma engineStep_inv {X : Finset P3} (hX : IsDivset X) {w : P3}
    (hw : w ∈ corners X) {st : EngineState} (hinv : EngineInv X st) :
    EngineInv X (engineStep X st w) := by
  classical
  -- unfold the step
  simp only [engineStep]
  set new := boxStepNew X st.1 w with hnew
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- used set is a union of old vertices and new vertices
    intro u hu
    rcases Finset.mem_union.mp hu with huold | hunew
    · exact hinv.used_verts huold
    · exact boxStepNew_mem_verts hX hw hunew
  · -- partner of a used vertex remains used
    intro u hu
    by_cases hunew : u ∈ new
    · change (if u ∈ new then psub w u else st.2 u) ∈ st.1 ∪ new
      have hp : (if u ∈ new then psub w u else st.2 u) = psub w u := by simp [hunew]
      rw [hp]
      exact Finset.mem_union_right _ (boxStepNew_psub_mem hunew)
    · change (if u ∈ new then psub w u else st.2 u) ∈ st.1 ∪ new
      have hp : (if u ∈ new then psub w u else st.2 u) = st.2 u := by simp [hunew]
      rw [hp]
      rcases Finset.mem_union.mp hu with huold | hunew'
      · exact Finset.mem_union_left _ (hinv.partner_mem u huold)
      · exact absurd hunew' hunew
  · -- involution
    intro u hu
    change (if (if u ∈ new then psub w u else st.2 u) ∈ new
        then psub w (if u ∈ new then psub w u else st.2 u)
        else st.2 (if u ∈ new then psub w u else st.2 u)) = u
    by_cases hunew : u ∈ new
    · have hp : (if u ∈ new then psub w u else st.2 u) = psub w u := by simp [hunew]
      have hvnew : psub w u ∈ new := boxStepNew_psub_mem hunew
      have hpv : (if psub w u ∈ new then psub w (psub w u) else st.2 (psub w u))
          = psub w (psub w u) := by simp [hvnew]
      rw [hp, hpv]
      exact psub_boxRest_invol (boxStepNew_subset_boxRest X st.1 w hunew)
    · have hp : (if u ∈ new then psub w u else st.2 u) = st.2 u := by simp [hunew]
      rw [hp]
      rcases Finset.mem_union.mp hu with huold | hunew'
      · have hmem_old : st.2 u ∈ st.1 := hinv.partner_mem u huold
        have hnotnew : st.2 u ∉ new := fun h => (boxStepNew_not_mem_used h) hmem_old
        have hp2 : (if st.2 u ∈ new then psub w (st.2 u) else st.2 (st.2 u))
            = st.2 (st.2 u) := by simp [hnotnew]
        rw [hp2, hinv.partner_invol u huold]
      · exact absurd hunew' hunew
  · -- the sum of a partner pair lies in `X`
    intro u hu
    change padd u (if u ∈ new then psub w u else st.2 u) ∈ X
    by_cases hunew : u ∈ new
    · have hp : (if u ∈ new then psub w u else st.2 u) = psub w u := by simp [hunew]
      rw [hp]
      have hbox := boxStepNew_subset_boxRest X st.1 w hunew
      have hple : ple u w := boxRest_ple hbox
      rw [padd_psub hple]
      exact (mem_corners.mp hw).1
    · have hp : (if u ∈ new then psub w u else st.2 u) = st.2 u := by simp [hunew]
      rw [hp]
      rcases Finset.mem_union.mp hu with huold | hunew'
      · exact hinv.partner_sum u huold
      · exact absurd hunew' hunew

lemma engineFold_inv {X : Finset P3} (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) (st : EngineState)
    (hinv : EngineInv X st) :
    EngineInv X (l.foldl (engineStep X) st) := by
  induction l generalizing st with
  | nil => simpa using hinv
  | cons w rest ih =>
      simp only [List.foldl_cons]
      have hw : w ∈ corners X := hl w (List.mem_cons_self ..)
      have hrest : ∀ u ∈ rest, u ∈ corners X := by
        intro u hu
        exact hl u (List.mem_cons_of_mem w hu)
      exact ih hrest (engineStep X st w) (engineStep_inv hX hw hinv)

/-- The engine run from the initial state satisfies the invariant. -/
lemma engineRun_inv {X : Finset P3} (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) :
    EngineInv X (engineRun X l) :=
  engineFold_inv hX l hl engineInit (engineInit_inv X)

/-! ## The final matching and its coverage -/

/-- The loop-completed matching produced by the engine run over `l`. -/
def boxEngineMatching (X : Finset P3) (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) : LoopyMatching X where
  S := (engineRun X l).1 ∪ loopSet X
  partner := fun u =>
    if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u
  hS := by
    intro u hu
    rcases Finset.mem_union.mp hu with huused | huloop
    · exact verts_subset_X X ((engineRun_inv hX l hl).used_verts huused)
    · exact verts_subset_X X (loopSet_subset_verts X huloop)
  hS0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with huused | huloop
    · exact (mem_verts.mp ((engineRun_inv hX l hl).used_verts huused)).2.1
    · exact (mem_verts.mp (loopSet_subset_verts X huloop)).2.1
  hpartner := by
    intro u hu
    by_cases huused : u ∈ (engineRun X l).1
    · have hp : (if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u)
          = (engineRun X l).2 u := by simp [huused]
      rw [hp]
      exact Finset.mem_union_left _ ((engineRun_inv hX l hl).partner_mem u huused)
    · have hp : (if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u) = u := by
        simp [huused]
      rw [hp]
      rcases Finset.mem_union.mp hu with h | h
      · exact absurd h huused
      · exact Finset.mem_union_right _ h
  hinvol := by
    intro u hu
    by_cases huused : u ∈ (engineRun X l).1
    · have hp : (if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u)
          = (engineRun X l).2 u := by simp [huused]
      have hpmem : (engineRun X l).2 u ∈ (engineRun X l).1 :=
        (engineRun_inv hX l hl).partner_mem u huused
      have hp2 : (if (engineRun X l).2 u ∈ (engineRun X l).1
            then (engineRun X l).2 ((engineRun X l).2 u) else (engineRun X l).2 u)
          = (engineRun X l).2 ((engineRun X l).2 u) := by simp [hpmem]
      rw [hp, hp2, (engineRun_inv hX l hl).partner_invol u huused]
    · have hp : (if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u) = u := by
        simp [huused]
      rw [hp, hp]
  hsum := by
    intro u hu
    by_cases huused : u ∈ (engineRun X l).1
    · have hp : (if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u)
          = (engineRun X l).2 u := by simp [huused]
      rw [hp]
      exact (engineRun_inv hX l hl).partner_sum u huused
    · have hp : (if u ∈ (engineRun X l).1 then (engineRun X l).2 u else u) = u := by
        simp [huused]
      rw [hp]
      rcases Finset.mem_union.mp hu with h | h
      · exact absurd h huused
      · exact (mem_loopSet_iff (loopSet_subset_verts X h)).mp h

/-- The coverage `LBS(π) = |L| + |used \ L|` of the engine. -/
def LBS (X : Finset P3) (l : List P3) : ℕ :=
  (loopSet X).card + ((engineRun X l).1 \ loopSet X).card

/-- The engine matching set has cardinality exactly `LBS`. -/
lemma boxEngineMatching_card (X : Finset P3) (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) :
    (boxEngineMatching X hX l hl).S.card = LBS X l := by
  classical
  have hset : (engineRun X l).1 ∪ loopSet X = loopSet X ∪ ((engineRun X l).1 \ loopSet X) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  show ((engineRun X l).1 ∪ loopSet X).card = LBS X l
  rw [hset, Finset.card_union_of_disjoint]
  · rfl
  · rw [Finset.disjoint_left]
    intro u hu hdu
    exact (Finset.mem_sdiff.mp hdu).2 hu

/-- The same coverage expressed with the fcUnlooped vertex set `U`. -/
lemma LBS_eq_loop_add_unlooped (X : Finset P3) (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) :
    LBS X l = (loopSet X).card +
      (((engineRun X l).1 ∩ fcUnlooped X).card) := by
  classical
  unfold LBS
  congr 1
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_unlooped]
  constructor
  · intro ⟨hu, hnot⟩
    refine ⟨hu, ?_, hnot⟩
    exact (engineRun_inv hX l hl).used_verts hu
  · rintro ⟨hu, _, hnot⟩
    exact ⟨hu, hnot⟩

/-! ## The two-box lower bound from the first two corners -/

/-- The two-box bound `LB2(i,j) = |B_{w_i}| - 2 + |L \ B_{w_i}| + |E(i,j)|`. -/
def LB2Value (X : Finset P3) (wi wj : P3) : ℕ :=
  (box wi).card - 2 + ((loopSet X) \ box wi).card + (Eset X wi wj).card

/-- The engine coverage dominates `LB2(wi,wj)` whenever the first two corners
are `wi, wj`.  This is the second assertion of Lemma `lem:boxengine`. -/
theorem boxEngine_ge_LB2 (X : Finset P3) (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) (wi wj : P3) (rest : List P3)
    (hstart : l = wi :: wj :: rest)
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) :
    LB2Value X wi wj ≤ LBS X l := by
  classical
  rw [hstart] at hl ⊢
  -- abbreviations for the two first states and the final used set
  set st0 : EngineState := engineInit with hst0
  set st1 : EngineState := engineStep X st0 wi with hst1
  set st2 : EngineState := engineStep X st1 wj with hst2
  set stF : EngineState := engineRun X (wi :: wj :: rest) with hstF
  -- note `engineRun X (wi :: wj :: rest) = rest.foldl ... st2`
  have hfold : stF = rest.foldl (engineStep X) st2 := by
    rw [hstF]
    simp only [engineRun, List.foldl_cons, hst1, hst2, hst0]
  -- used sets after the first two steps
  have hused1 : st1.1 = boxStepNew X ∅ wi := by
    rw [hst1]
    simp [engineStep, st0, hst0, engineInit]
  have hused2 : st2.1 = st1.1 ∪ boxStepNew X st1.1 wj := by
    rw [hst2]
    simp [engineStep]
  -- monotonicity
  have hmono12 : st1.1 ⊆ st2.1 := by
    rw [hused2]; exact Finset.subset_union_left
  have hmono2F : st2.1 ⊆ stF.1 := by
    rw [hfold]; exact foldl_used_ge X rest st2
  have hmono1F : st1.1 ⊆ stF.1 := Finset.Subset.trans hmono12 hmono2F
  have hmono12F : st1.1 ∪ boxStepNew X st1.1 wj ⊆ stF.1 := by
    rw [← hused2]; exact hmono2F
  -- Part A: every fcUnlooped vertex of `box wi` is covered by the first step.
  have hA_sub : (box wi).filter (fun u => u ∈ fcUnlooped X) ⊆ stF.1 \ loopSet X := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨hubox, huunl⟩ := hu
    have huverts : u ∈ verts X := (mem_unlooped.mp huunl).1
    have hu0 : u ≠ pzero := (mem_verts.mp huverts).2.1
    have huw : u ≠ wi := verts_ne_corner hX huverts hwi
    have huboxRest : u ∈ boxRest wi :=
      mem_boxRest.mpr ⟨hubox, hu0, huw⟩
    have hpsub_unused : psub wi u ∉ (∅ : Finset P3) := by simp
    have hu_new : u ∈ boxStepNew X ∅ wi := by
      refine mem_boxStepNew_iff.mpr ⟨huboxRest, by simp, hpsub_unused, ?_⟩
      exact Or.inl huunl
    have hu_st1 : u ∈ st1.1 := by rw [hused1]; exact hu_new
    refine Finset.mem_sdiff.mpr ⟨hmono1F hu_st1, (mem_unlooped.mp huunl).2⟩
  -- Part B: every vertex of `E(i,j)` is covered by the second step.
  have hB_sub : Eset X wi wj ⊆ stF.1 \ loopSet X := by
    intro u hu
    -- E(i,j) = S2 \ L
    have hu_sdiff : u ∈ S2 wi wj \ loopSet X := by
      rwa [← Eset_eq_sdiff hX hwi hwj]
    obtain ⟨huS2, huNotL⟩ := Finset.mem_sdiff.mp hu_sdiff
    have hu_verts : u ∈ verts X := S2_vertices hX hwi hwj huS2
    have hu_boxj : u ∈ box wj := S2_subset_boxj huS2
    have hu_notboxi : u ∉ box wi := S2_not_boxi huS2
    have hpuS2 : psub wj u ∈ S2 wi wj := S2_psub_mem huS2
    have hpu_notboxi : psub wj u ∉ box wi := S2_not_boxi hpuS2
    have hu0 : u ≠ pzero := (mem_verts.mp hu_verts).2.1
    have huwj : u ≠ wj := by
      intro hEq
      have hz : psub wj u = pzero := by
        subst hEq; apply P3.ext' <;> simp [psub, pzero]
      exact S2_psub_not_boxi huS2 (by rw [hz]; exact pzero_mem_box wi)
    have hu_boxRestj : u ∈ boxRest wj := mem_boxRest.mpr ⟨hu_boxj, hu0, huwj⟩
    have hpu_boxRestj : psub wj u ∈ boxRest wj := boxRest_psub_mem hu_boxRestj
    -- both endpoints are outside box wi, hence outside st1
    have hst1_sub_boxi : st1.1 ⊆ box wi := by
      rw [hused1]
      intro x hx
      exact (mem_boxRest.mp (boxStepNew_subset_boxRest X ∅ wi hx)).1
    have hu_notst1 : u ∉ st1.1 := fun h => hu_notboxi (hst1_sub_boxi h)
    have hpu_notst1 : psub wj u ∉ st1.1 := fun h => hpu_notboxi (hst1_sub_boxi h)
    -- so `u` enters at the second step
    have hu_new2 : u ∈ boxStepNew X st1.1 wj := by
      refine mem_boxStepNew_iff.mpr ⟨hu_boxRestj, hu_notst1, hpu_notst1, ?_⟩
      refine Or.inl ?_
      rw [mem_unlooped]
      exact ⟨hu_verts, huNotL⟩
    have hu_st2 : u ∈ st2.1 := by
      rw [hused2]; exact Finset.mem_union_right _ hu_new2
    exact Finset.mem_sdiff.mpr ⟨hmono2F hu_st2, huNotL⟩
  -- Part C: the two subsets are disjoint and disjoint from `loopSet`.
  set A : Finset P3 := (box wi).filter (fun u => u ∈ fcUnlooped X) with hAdef
  set B : Finset P3 := Eset X wi wj with hBdef
  have hA_sub' : A ⊆ stF.1 \ loopSet X := by simpa [hAdef] using hA_sub
  have hB_sub' : B ⊆ stF.1 \ loopSet X := by simpa [hBdef] using hB_sub
  have hABdisj' : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u hA hB
    rw [hAdef, Finset.mem_filter] at hA
    have hB_sdiff : u ∈ S2 wi wj \ loopSet X := by
      have hB' : u ∈ Eset X wi wj := by rwa [hBdef] at hB
      rwa [Eset_eq_sdiff hX hwi hwj] at hB'
    exact S2_not_boxi (Finset.mem_sdiff.mp hB_sdiff).1 hA.1
  have hcard_le : A.card + B.card ≤ (stF.1 \ loopSet X).card := by
    have hunion_sub : A ∪ B ⊆ stF.1 \ loopSet X := Finset.union_subset hA_sub' hB_sub'
    have hcardu : (A ∪ B).card = A.card + B.card :=
      Finset.card_union_of_disjoint hABdisj'
    rw [← hcardu]
    exact Finset.card_le_card hunion_sub
  -- Part D: cardinal bookkeeping for the first box.
  have hbox_split : (box wi).card - 2 =
      ((box wi) ∩ loopSet X).card + A.card := by
    classical
    -- boxRest wi is the disjoint union of looped and fcUnlooped points
    have hboxRest_eq : boxRest wi =
        ((box wi) ∩ loopSet X) ∪ A := by
      ext u
      simp only [hAdef, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        mem_boxRest]
      constructor
      · rintro ⟨hubox, hu0, huw⟩
        have huverts : u ∈ verts X :=
          box_mem_verts hX hwi hubox hu0 huw
        by_cases hul : u ∈ loopSet X
        · exact Or.inl ⟨hubox, hul⟩
        · exact Or.inr ⟨hubox, (mem_unlooped.mpr ⟨huverts, hul⟩)⟩
      · rintro (⟨hubox, hul⟩ | ⟨hubox, huunl⟩)
        · have huverts := loopSet_subset_verts X hul
          exact ⟨hubox, (mem_verts.mp huverts).2.1,
            verts_ne_corner hX huverts hwi⟩
        · have huverts := (mem_unlooped.mp huunl).1
          exact ⟨hubox, (mem_verts.mp huverts).2.1,
            verts_ne_corner hX huverts hwi⟩
    have hdisj : Disjoint ((box wi) ∩ loopSet X) A := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      rw [hAdef, Finset.mem_filter] at h2
      have huL := (Finset.mem_inter.mp h1).2
      exact (mem_unlooped.mp h2.2).2 huL
    have hcard := congrArg Finset.card hboxRest_eq
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hbr := boxRest_card (mem_corners.mp hwi).2.1
    omega
  -- Part E: splitting `L` by `box wi`.
  have hL_split : (loopSet X).card =
      ((box wi) ∩ loopSet X).card + ((loopSet X) \ box wi).card := by
    have hEq : loopSet X = ((box wi) ∩ loopSet X) ∪ ((loopSet X) \ box wi) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint ((box wi) ∩ loopSet X) ((loopSet X) \ box wi) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hc := congrArg Finset.card hEq
    rw [Finset.card_union_of_disjoint hdisj] at hc
    exact hc
  -- combine
  have hLB2eq : LB2Value X wi wj =
      ((box wi).card - 2) + ((loopSet X) \ box wi).card + B.card := by
    rw [LB2Value, hBdef]
  have hLBS : LBS X (wi :: wj :: rest) = (loopSet X).card + (stF.1 \ loopSet X).card := by
    simp only [LBS]
    rw [hstF]
  -- finish by linear arithmetic
  have hmain : LB2Value X wi wj ≤ (loopSet X).card + (A.card + B.card) := by
    rw [hLB2eq, hbox_split, hL_split]
    omega
  have hfin : (loopSet X).card + (A.card + B.card) ≤ LBS X (wi :: wj :: rest) := by
    rw [hLBS]
    omega
  exact le_trans hmain hfin

/-- Corollary: the engine gives a valid matching whose cardinality dominates
`LB2(wi,wj)`, hence so does `vm`. -/
theorem boxEngine_vm_ge_LB2 (X : Finset P3) (hX : IsDivset X) (l : List P3)
    (hl : ∀ w ∈ l, w ∈ corners X) (wi wj : P3) (rest : List P3)
    (hstart : l = wi :: wj :: rest)
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) :
    LB2Value X wi wj ≤ vm X := by
  have h1 := boxEngine_ge_LB2 X hX l hl wi wj rest hstart hwi hwj
  have h2 : (boxEngineMatching X hX l hl).S.card ≤ vm X :=
    le_vm (boxEngineMatching X hX l hl)
  rw [boxEngineMatching_card X hX l hl] at h2
  exact le_trans h1 h2

end

end NumericalSemigroup.Paper33
