import NumericalSemigroup.Paper32Graph
import NumericalSemigroup.Paper32Core

/-!
# Paper 32: agreement of `vmG` with the core matching number

`Paper32Graph.lean` defines the Eliahou graph matching number as `vmG S`
on the vertex subtype `GV S`, while `Paper32Core.lean` defines `vm S` as the
maximum covered vertex count over matchings of `EdgeFinset S`.  This module
proves `vmG S = Paper32.vm S` and transfers the graph-section statements to
the canonical `Paper32.vm` definition.
-/

namespace NumericalSemigroup
namespace Paper32

open Classical
open Paper28MatchingBound

lemma graph_X_eq_Xap (S : NS) : X S = Xap S := by
  unfold X Xap Paper28MatchingBound.Xstar
  rfl

lemma graph_XD_eq_XcapD (S : NS) : XD S = XcapD S := by
  ext x
  rw [mem_XD, mem_XcapD]
  constructor
  · rintro ⟨hxX, hdec⟩
    exact ⟨by simpa [graph_X_eq_Xap S] using hxX, hdec⟩
  · rintro ⟨hxX, hdec⟩
    refine ⟨?_, hdec⟩
    simpa [graph_X_eq_Xap S] using hxX

/-! ## Endpoint values of `pairOf` -/

lemma mem_endpts_pairOf (S : NS) (e : GV S × GV S) {x : ℕ} :
    x ∈ Paper28MatchingBound.endpts (pairOf S e) ↔
      x = e.1.val ∨ x = e.2.val := by
  unfold pairOf Paper28MatchingBound.endpts
  by_cases h : e.1.val ≤ e.2.val
  · rw [min_eq_left h, max_eq_right h]
    simp [Finset.mem_insert, Finset.mem_singleton]
  · have h' : e.2.val ≤ e.1.val := Nat.le_of_not_le h
    rw [min_eq_right h', max_eq_left h']
    simp [Finset.mem_insert, Finset.mem_singleton, or_comm]

/-! ## From a loopy matching on `GV S` to a core matching -/

lemma covered_image_pairOf (S : NS) {N : Finset (GV S × GV S)}
    (_hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N) :
    Paper32.covered (N.image (pairOf S)) = Paper28Loopy.covered N := by
  classical
  unfold Paper32.covered Paper28Loopy.covered
  have hunion : (N.image (pairOf S)).biUnion Paper28MatchingBound.endpts =
      (N.biUnion Paper28Loopy.endpts).image (fun u : GV S => u.val) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      rw [Finset.mem_image] at hp
      obtain ⟨e, heN, rfl⟩ := hp
      rw [mem_endpts_pairOf S e] at hxp
      rcases hxp with rfl | rfl
      · exact Finset.mem_image.mpr
          ⟨e.1, Finset.mem_biUnion.mpr ⟨e, heN, by simp [Paper28Loopy.endpts]⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨e.2, Finset.mem_biUnion.mpr ⟨e, heN, by simp [Paper28Loopy.endpts]⟩, rfl⟩
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [Finset.mem_biUnion] at hu
      obtain ⟨e, heN, hune⟩ := hu
      have hmem : u.val ∈ Paper28MatchingBound.endpts (pairOf S e) := by
        rw [mem_endpts_pairOf S e]
        simp only [Paper28Loopy.endpts, Finset.mem_insert, Finset.mem_singleton] at hune
        rcases hune with rfl | rfl
        · left; rfl
        · right; rfl
      exact Finset.mem_biUnion.mpr
        ⟨pairOf S e, Finset.mem_image.mpr ⟨e, heN, rfl⟩, hmem⟩
  rw [hunion]
  have hinj : Set.InjOn (fun u : GV S => u.val)
      ↑(N.biUnion Paper28Loopy.endpts) := by
    intro a _ b _ h
    exact Subtype.ext h
  exact Finset.card_image_of_injOn hinj

lemma isMatching_image_pairOf (S : NS) {N : Finset (GV S × GV S)}
    (hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N) :
    Paper32.IsMatching S (N.image (pairOf S)) := by
  classical
  constructor
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨e, heN, rfl⟩ := hp
    exact pairOf_mem_EdgeFinset S hN heN
  · intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_image] at hp1 hp2
    obtain ⟨e1, he1, rfl⟩ := hp1
    obtain ⟨e2, he2, rfl⟩ := hp2
    have hene : e1 ≠ e2 := by
      intro h; apply hne; rw [h]
    have hdisj := hN.2 e1 he1 e2 he2 hene
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx1 hx2
    rw [mem_endpts_pairOf S e1] at hx1
    rw [mem_endpts_pairOf S e2] at hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2
    · have hmem1 : e1.1 ∈ Paper28Loopy.endpts e1 := by simp [Paper28Loopy.endpts]
      have hmem2 : e1.1 ∈ Paper28Loopy.endpts e2 := by
        have hsub : e1.1 = e2.1 := Subtype.ext hx2
        rw [hsub]; simp [Paper28Loopy.endpts]
      exact hdisj hmem1 hmem2
    · have hmem1 : e1.1 ∈ Paper28Loopy.endpts e1 := by simp [Paper28Loopy.endpts]
      have hmem2 : e1.1 ∈ Paper28Loopy.endpts e2 := by
        have hsub : e1.1 = e2.2 := Subtype.ext hx2
        rw [hsub]; simp [Paper28Loopy.endpts]
      exact hdisj hmem1 hmem2
    · have hmem1 : e1.2 ∈ Paper28Loopy.endpts e1 := by simp [Paper28Loopy.endpts]
      have hmem2 : e1.2 ∈ Paper28Loopy.endpts e2 := by
        have hsub : e1.2 = e2.1 := Subtype.ext hx2
        rw [hsub]; simp [Paper28Loopy.endpts]
      exact hdisj hmem1 hmem2
    · have hmem1 : e1.2 ∈ Paper28Loopy.endpts e1 := by simp [Paper28Loopy.endpts]
      have hmem2 : e1.2 ∈ Paper28Loopy.endpts e2 := by
        have hsub : e1.2 = e2.2 := Subtype.ext hx2
        rw [hsub]; simp [Paper28Loopy.endpts]
      exact hdisj hmem1 hmem2

lemma covered_le_core_vm (S : NS) {M : Finset (ℕ × ℕ)}
    (hM : Paper32.IsMatching S M) : Paper32.covered M ≤ Paper32.vm S := by
  unfold Paper32.vm
  have hmem : M ∈ (Paper28MatchingBound.EdgeFinset S).powerset :=
    Finset.mem_powerset.mpr hM.1
  have h := Finset.le_sup (s := (Paper28MatchingBound.EdgeFinset S).powerset)
    (f := fun M : Finset (ℕ × ℕ) =>
      if Paper32.IsMatching S M then Paper32.covered M else 0) hmem
  simpa [hM] using h

lemma vmG_le_core_vm (S : NS) : vmG S ≤ Paper32.vm S := by
  classical
  apply vm_le_of_forall
  intro N hN
  have hM := isMatching_image_pairOf S hN
  have hle := covered_le_core_vm S hM
  rwa [covered_image_pairOf S hN] at hle

/-! ## From a core matching to a loopy matching on `GV S` -/

noncomputable def edgeToGVAt (S : NS) (p : ℕ × ℕ)
    (hp : p ∈ Paper28MatchingBound.EdgeFinset S) : GV S × GV S :=
  (⟨p.1, by
      have hv := (Paper28MatchingBound.edge_endpts_subset_V S hp).1
      rwa [Vfinset_eq_V S] at hv⟩,
   ⟨p.2, by
      have hv := (Paper28MatchingBound.edge_endpts_subset_V S hp).2
      rwa [Vfinset_eq_V S] at hv⟩)

lemma edgeToGVAt_fst_val (S : NS) (p : ℕ × ℕ)
    (hp : p ∈ Paper28MatchingBound.EdgeFinset S) :
    (edgeToGVAt S p hp).1.val = p.1 := rfl

lemma edgeToGVAt_snd_val (S : NS) (p : ℕ × ℕ)
    (hp : p ∈ Paper28MatchingBound.EdgeFinset S) :
    (edgeToGVAt S p hp).2.val = p.2 := rfl

lemma edgeToGVAt_inj {S : NS} {p q : ℕ × ℕ}
    (hp : p ∈ Paper28MatchingBound.EdgeFinset S)
    (hq : q ∈ Paper28MatchingBound.EdgeFinset S)
    (h : edgeToGVAt S p hp = edgeToGVAt S q hq) : p = q := by
  have h1 := congrArg (fun e : GV S × GV S => e.1.val) h
  have h2 := congrArg (fun e : GV S × GV S => e.2.val) h
  simp only [edgeToGVAt_fst_val, edgeToGVAt_snd_val] at h1 h2
  exact Prod.ext h1 h2

lemma isLoopyMatching_image_edgeToGVAt (S : NS) {M : Finset (ℕ × ℕ)}
    (hM : Paper32.IsMatching S M) :
    Paper28Loopy.IsLoopyMatching (adjW S) (loopW S)
      (M.attach.image (fun q : {p // p ∈ M} => edgeToGVAt S q.1 (hM.1 q.2))) := by
  classical
  constructor
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨q, hq, rfl⟩ := he
    set p := q.1
    have hpM : p ∈ M := q.2
    have hE := hM.1 hpM
    have hstar := (Paper28MatchingBound.mem_EdgeFinset S).mp hE
    obtain ⟨hxX, hyX, hle, hsum⟩ := hstar
    have hX1 : p.1 ∈ X S := by rw [graph_X_eq_Xap S]; exact hxX
    have hX2 : p.2 ∈ X S := by rw [graph_X_eq_Xap S]; exact hyX
    have h1pos : 0 < p.1 := X_pos S hX1
    have h2pos : 0 < p.2 := X_pos S hX2
    have hXsum : p.1 + p.2 ∈ X S := by
      refine (mem_X S).mpr ⟨hsum, ?_⟩
      omega
    by_cases hpp : p.1 = p.2
    · left
      refine ⟨?_, ?_⟩
      · apply Subtype.ext
        simp only [edgeToGVAt_fst_val, edgeToGVAt_snd_val]
        exact hpp
      · unfold loopW
        rw [edgeToGVAt_fst_val]
        have htwo : 2 * p.1 = p.1 + p.2 := by rw [hpp]; omega
        rw [htwo]
        exact hXsum
    · right
      have hlt12 : p.1 < p.2 := by omega
      refine ⟨?_, ?_⟩
      · change p.1 < p.2
        exact hlt12
      · change p.1 ≠ p.2 ∧ p.1 + p.2 ∈ X S
        exact ⟨hpp, hXsum⟩
  · intro e1 he1 e2 he2 hne
    rw [Finset.mem_image] at he1 he2
    obtain ⟨q1, hq1, rfl⟩ := he1
    obtain ⟨q2, hq2, rfl⟩ := he2
    have hqne : q1 ≠ q2 := by
      intro h; apply hne; rw [h]
    have hpne : q1.1 ≠ q2.1 := by
      intro h; apply hqne; exact Subtype.ext h
    have hdisj := hM.2 q1.1 q1.2 q2.1 q2.2 hpne
    rw [Finset.disjoint_left] at hdisj ⊢
    intro u hu1 hu2
    simp only [Paper28Loopy.endpts, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    have hu1' : u.val = q1.1.1 ∨ u.val = q1.1.2 := by
      rcases hu1 with rfl | rfl
      · left; exact edgeToGVAt_fst_val S q1.1 (hM.1 q1.2)
      · right; exact edgeToGVAt_snd_val S q1.1 (hM.1 q1.2)
    have hu2' : u.val = q2.1.1 ∨ u.val = q2.1.2 := by
      rcases hu2 with rfl | rfl
      · left; exact edgeToGVAt_fst_val S q2.1 (hM.1 q2.2)
      · right; exact edgeToGVAt_snd_val S q2.1 (hM.1 q2.2)
    have hmem1 : u.val ∈ Paper28MatchingBound.endpts q1.1 := by
      exact Paper28MatchingBound.mem_endpts.mpr hu1'
    have hmem2 : u.val ∈ Paper28MatchingBound.endpts q2.1 := by
      exact Paper28MatchingBound.mem_endpts.mpr hu2'
    exact hdisj hmem1 hmem2

lemma covered_image_edgeToGVAt (S : NS) {M : Finset (ℕ × ℕ)}
    (hM : Paper32.IsMatching S M) :
    Paper28Loopy.covered
        (M.attach.image (fun q : {p // p ∈ M} => edgeToGVAt S q.1 (hM.1 q.2))) =
      Paper32.covered M := by
  classical
  unfold Paper28Loopy.covered Paper32.covered
  have hmap : ((M.attach.image (fun q : {p // p ∈ M} =>
        edgeToGVAt S q.1 (hM.1 q.2))).biUnion Paper28Loopy.endpts).image
        (fun u : GV S => u.val) =
      M.biUnion Paper28MatchingBound.endpts := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [Finset.mem_biUnion] at hu
      obtain ⟨e, he, hue⟩ := hu
      rw [Finset.mem_image] at he
      obtain ⟨q, hq, rfl⟩ := he
      simp only [Paper28Loopy.endpts, Finset.mem_insert, Finset.mem_singleton] at hue
      have hxmem : u.val = q.1.1 ∨ u.val = q.1.2 := by
        rcases hue with rfl | rfl
        · left; exact edgeToGVAt_fst_val S q.1 (hM.1 q.2)
        · right; exact edgeToGVAt_snd_val S q.1 (hM.1 q.2)
      exact Finset.mem_biUnion.mpr
        ⟨q.1, q.2, Paper28MatchingBound.mem_endpts.mpr hxmem⟩
    · intro hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨p, hpM, hxp⟩ := hx
      rw [Paper28MatchingBound.mem_endpts] at hxp
      let q : {p // p ∈ M} := ⟨p, hpM⟩
      have hqmem : q ∈ M.attach := Finset.mem_attach M q
      let e := edgeToGVAt S p (hM.1 hpM)
      have he : e ∈ M.attach.image (fun q : {p // p ∈ M} =>
          edgeToGVAt S q.1 (hM.1 q.2)) :=
        Finset.mem_image.mpr ⟨q, hqmem, rfl⟩
      have hxe : x = e.1.val ∨ x = e.2.val := by
        rcases hxp with rfl | rfl
        · left; exact (edgeToGVAt_fst_val S p (hM.1 hpM)).symm
        · right; exact (edgeToGVAt_snd_val S p (hM.1 hpM)).symm
      have hxend : x ∈ (Paper28Loopy.endpts e).image (fun u : GV S => u.val) := by
        rw [Finset.mem_image]
        rcases hxe with h | h
        · exact ⟨e.1, by simp [Paper28Loopy.endpts], h.symm⟩
        · exact ⟨e.2, by simp [Paper28Loopy.endpts], h.symm⟩
      rw [Finset.mem_image] at hxend
      obtain ⟨u, hue, rfl⟩ := hxend
      exact Finset.mem_image.mpr
        ⟨u, Finset.mem_biUnion.mpr ⟨e, he, hue⟩, rfl⟩
  rw [← hmap]
  have hinj : Set.InjOn (fun u : GV S => u.val)
      ↑((M.attach.image (fun q : {p // p ∈ M} =>
        edgeToGVAt S q.1 (hM.1 q.2))).biUnion Paper28Loopy.endpts) := by
    intro a _ b _ h
    exact Subtype.ext h
  rw [Finset.card_image_of_injOn hinj]

lemma core_vm_le_vmG (S : NS) : Paper32.vm S ≤ vmG S := by
  classical
  unfold Paper32.vm
  apply Finset.sup_le
  intro M _
  by_cases hM : Paper32.IsMatching S M
  · let N : Finset (GV S × GV S) :=
      M.attach.image (fun q : {p // p ∈ M} => edgeToGVAt S q.1 (hM.1 q.2))
    have hN : Paper28Loopy.IsLoopyMatching (adjW S) (loopW S) N :=
      isLoopyMatching_image_edgeToGVAt S hM
    have hcov : Paper28Loopy.covered N = Paper32.covered M :=
      covered_image_edgeToGVAt S hM
    have hge := vm_ge_of_matching S hN
    rw [hcov] at hge
    simpa [hM] using hge
  · simp [hM]

theorem vmG_eq_core_vm (S : NS) : vmG S = Paper32.vm S :=
  le_antisymm (vmG_le_core_vm S) (core_vm_le_vmG S)

/-! ## Transferred statements with the canonical `vm` -/

theorem thm_vm_le2_core (S : NS) (hvm : Paper32.vm S ≤ 2) :
    2 * (XcapD S).card ≤ S.embeddingDim * Paper32.vm S := by
  rw [← vmG_eq_core_vm S] at hvm ⊢
  rw [← graph_XD_eq_XcapD S] at ⊢
  exact thm_vm_le2 S hvm

theorem prop_vm_le2_equality_core (S : NS) (hvm : Paper32.vm S ≤ 2) :
    S.embeddingDim * Paper32.vm S = 2 * (XcapD S).card ↔
      (XcapD S).card = 0 ∨
      (S.mult = 3 ∧ S.embeddingDim = 2 ∧ (XcapD S).card = 1 ∧
        Paper32.vm S = 1 ∧ IsSingleLoopType S) ∨
      (∃ c : GV S, IsLoopedStarType S c ∧
        S.embeddingDim = (XcapD S).card ∧
        ((V S) ∩ XcapD S = {2 * c.1}) ∧ (V S ∪ XcapD S = X S)) := by
  rw [← vmG_eq_core_vm S] at hvm ⊢
  rw [← graph_XD_eq_XcapD S] at ⊢
  exact prop_vm_le2_equality S hvm

theorem cor_vm_le2_wilf_core (S : NS) (hρ : S.rho = 0)
    (hvm : Paper32.vm S ≤ 2) : 0 ≤ S.W := by
  rw [← vmG_eq_core_vm S] at hvm
  exact cor_vm_le2_wilf S hρ hvm

end Paper32
end NumericalSemigroup
