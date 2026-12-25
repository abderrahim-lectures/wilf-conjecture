import NumericalSemigroup.Basic

/-!
# Loopy matching identity (Paper 28, Proposition `prop:loopyidentity`)

For a finite simple graph `H` on a finite linearly ordered type `V` (adjacency
`adj`, symmetric, irreflexive) with a distinguished set `L0` of loopy vertices,
the loopy graph `G` has all simple edges of `H` plus one loop at each
`v ∈ L0`.  A matching of `G` is a set of pairwise endpoint-disjoint loops or
edges, and `vm(G)` is the maximum number of covered vertices.  We prove
`vm(G) = |L0| + max_M ∑_{uv∈M} ([u∉L0] + [v∉L0])`
over matchings `M` of `H`.
-/

namespace Paper28Loopy

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Endpoints of an oriented edge `(u,v)`. -/
def endpts (e : V × V) : Finset V := {e.1, e.2}

/-- The union of two biUnions is the biUnion of the union. -/
lemma biUnion_union_eq {α β : Type*} [DecidableEq β]
    (s t : Finset α) (f : α → Finset β) :
    (s ∪ t).biUnion f = s.biUnion f ∪ t.biUnion f := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨a, ha | ha, hx⟩
    · exact Or.inl ⟨a, ha, hx⟩
    · exact Or.inr ⟨a, ha, hx⟩
  · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
    · exact ⟨a, Or.inl ha, hx⟩
    · exact ⟨a, Or.inr ha, hx⟩

/-- A matching of the simple graph `H` (edges oriented `u < v`). -/
def IsSimpleMatching (adj : V → V → Prop) [DecidableRel adj] (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 < e.2 ∧ adj e.1 e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (endpts e₁) (endpts e₂))

/-- A matching of the loopy graph `G` (loops allowed at `v` with `loop v`). -/
def IsLoopyMatching (adj : V → V → Prop) [DecidableRel adj]
    (loop : V → Prop) [DecidablePred loop] (N : Finset (V × V)) : Prop :=
  (∀ e ∈ N, (e.1 = e.2 ∧ loop e.1) ∨ (e.1 < e.2 ∧ adj e.1 e.2)) ∧
  (∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ → Disjoint (endpts e₁) (endpts e₂))

/-- Vertices covered by a matching. -/
def covered (N : Finset (V × V)) : ℕ :=
  (N.biUnion endpts).card

/-- Loop vertices. -/
def loopSet (loop : V → Prop) [DecidablePred loop] : Finset V :=
  Finset.univ.filter loop

/-- The weight gain of a simple matching: number of covered non-loopy vertices. -/
def gain (loop : V → Prop) [DecidablePred loop] (M : Finset (V × V)) : ℕ :=
  ((M.biUnion endpts).filter (fun v => ¬ loop v)).card

/-- Maximum covered vertices by a loopy matching. -/
noncomputable def vmLoopy (adj : V → V → Prop) [DecidableRel adj]
    (loop : V → Prop) [DecidablePred loop] : ℕ :=
  Finset.univ.sup (fun N : Finset (V × V) =>
    if IsLoopyMatching adj loop N then covered N else 0)

/-- Maximum gain over simple matchings. -/
noncomputable def maxGain (adj : V → V → Prop) [DecidableRel adj]
    (loop : V → Prop) [DecidablePred loop] : ℕ :=
  Finset.univ.sup (fun M : Finset (V × V) =>
    if IsSimpleMatching adj M then gain loop M else 0)

/-- Every loopy matching has an underlying simple matching on its true edges. -/
def trueEdges (N : Finset (V × V)) : Finset (V × V) :=
  N.filter (fun e => e.1 < e.2)

/-- Loop edges of a loopy matching. -/
def loopEdges (N : Finset (V × V)) : Finset (V × V) :=
  N.filter (fun e => e.1 = e.2)

lemma trueEdges_simple {adj : V → V → Prop} [DecidableRel adj]
    {loop : V → Prop} [DecidablePred loop] {N : Finset (V × V)}
    (hN : IsLoopyMatching adj loop N) :
    IsSimpleMatching adj (trueEdges N) := by
  constructor
  · intro e he
    have heN : e ∈ N := (Finset.mem_filter.mp he).1
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    rcases hN.1 e heN with h | h
    · have := h.1
      rw [this] at hlt
      exact absurd hlt (lt_irrefl e.2)
    · exact h
  · intro e₁ he₁ e₂ he₂ hne
    exact hN.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
      (fun h => hne (h ▸ rfl))

/-- Key cardinality identity for finite sets `T, L`. -/
lemma card_add_sdiff (T L : Finset V) :
    T.card + (L \ T).card = L.card + (T \ L).card := by
  have h1 : T.card + (L \ T).card = (T ∪ L).card := by
    have hdisj : Disjoint T (L \ T) := by
      rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_sdiff.mp hx').2 hx
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h2 : L.card + (T \ L).card = (L ∪ T).card := by
    have hdisj : Disjoint L (T \ L) := by
      rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_sdiff.mp hx').2 hx
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [h1, h2, Finset.union_comm]

lemma gain_eq_sdiff (loop : V → Prop) [DecidablePred loop] (T : Finset V) :
    (T.filter (fun v => ¬ loop v)).card = (T \ loopSet loop).card := by
  congr 1
  ext x
  simp [loopSet, Finset.mem_sdiff]

/-- Loopy matchings are bounded by `|L0| + maxGain`. -/
lemma loopy_le (adj : V → V → Prop) [DecidableRel adj]
    (loop : V → Prop) [DecidablePred loop] :
    vmLoopy adj loop ≤ (loopSet loop).card + maxGain adj loop := by
  classical
  unfold vmLoopy
  refine Finset.sup_le ?_
  intro N _
  by_cases hN : IsLoopyMatching adj loop N
  · rw [if_pos hN]
    let M := trueEdges N
    have hM : IsSimpleMatching adj M := trueEdges_simple hN
    let D := loopEdges N
    have hDsubset : D.biUnion endpts ⊆ loopSet loop := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨e, he, hxe⟩ := hx
      have heN : e ∈ N := (Finset.mem_filter.mp he).1
      have hdiag : e.1 = e.2 := (Finset.mem_filter.mp he).2
      rcases hN.1 e heN with h | h
      · have hxe' : x = e.1 ∨ x = e.2 := by simpa [endpts] using hxe
        have hloop : loop x := by
          rcases hxe' with rfl | rfl
          · exact h.2
          · rw [← hdiag]; exact h.2
        simp [loopSet, hloop]
      · exact absurd hdiag (ne_of_lt h.1)
    have hNMD : N = M ∪ D := by
      ext e
      simp only [M, D, trueEdges, loopEdges, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        by_cases hlt : e.1 < e.2
        · exact Or.inl ⟨he, hlt⟩
        · have heq : e.1 = e.2 := by
            rcases hN.1 e he with h | h
            · exact h.1
            · exact absurd h.1 hlt
          exact Or.inr ⟨he, heq⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hunion : (M ∪ D).biUnion endpts = M.biUnion endpts ∪ D.biUnion endpts := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨a, ha | ha, hx⟩
        · exact Or.inl ⟨a, ha, hx⟩
        · exact Or.inr ⟨a, ha, hx⟩
      · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
        · exact ⟨a, Or.inl ha, hx⟩
        · exact ⟨a, Or.inr ha, hx⟩
    have hcover_eq : covered N = (M.biUnion endpts ∪ D.biUnion endpts).card := by
      unfold covered
      rw [hNMD, hunion]
    have hMD : Disjoint (M.biUnion endpts) (D.biUnion endpts) := by
      rw [Finset.disjoint_left]
      intro x hxM hxD
      rw [Finset.mem_biUnion] at hxM hxD
      obtain ⟨e, heM, hxe⟩ := hxM
      obtain ⟨f, hfD, hxf⟩ := hxD
      have heN : e ∈ N := (Finset.mem_filter.mp heM).1
      have hfN : f ∈ N := (Finset.mem_filter.mp hfD).1
      have hne : e ≠ f := by
        intro hef; subst hef
        have h1 : e.1 < e.2 := (Finset.mem_filter.mp heM).2
        have h2 : e.1 = e.2 := (Finset.mem_filter.mp hfD).2
        exact (ne_of_lt h1) h2
      exact Finset.disjoint_left.mp (hN.2 e heN f hfN hne) hxe hxf
    have hcov : covered N = (M.biUnion endpts).card + (D.biUnion endpts).card := by
      rw [hcover_eq, Finset.card_union_of_disjoint hMD]
    have hgain : gain loop M = ((M.biUnion endpts) \ loopSet loop).card := by
      unfold gain
      exact gain_eq_sdiff loop (M.biUnion endpts)
    have hgain_le : gain loop M ≤ maxGain adj loop := by
      unfold maxGain
      have hmem : M ∈ (Finset.univ : Finset (Finset (V × V))) := Finset.mem_univ _
      have := Finset.le_sup (s := (Finset.univ : Finset (Finset (V × V))))
        (f := fun M : Finset (V × V) =>
          if IsSimpleMatching adj M then gain loop M else 0) hmem
      simpa [hM] using this
    have hD_le : (D.biUnion endpts).card ≤ (loopSet loop \ (M.biUnion endpts)).card := by
      refine Finset.card_le_card ?_
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨hDsubset hx, fun hxM => Finset.disjoint_left.mp hMD hxM hx⟩
    have hcardid := card_add_sdiff (M.biUnion endpts) (loopSet loop)
    calc covered N = (M.biUnion endpts).card + (D.biUnion endpts).card := hcov
      _ ≤ (M.biUnion endpts).card +
          (loopSet loop \ (M.biUnion endpts)).card := Nat.add_le_add_left hD_le _
      _ = (loopSet loop).card + ((M.biUnion endpts) \ loopSet loop).card := hcardid
      _ = (loopSet loop).card + gain loop M := by rw [hgain]
      _ ≤ (loopSet loop).card + maxGain adj loop := Nat.add_le_add_left hgain_le _
  · rw [if_neg hN]
    exact Nat.zero_le _

/-- Every simple matching is realized by a loopy matching with gain. -/
lemma le_loopy (adj : V → V → Prop) [DecidableRel adj]
    (loop : V → Prop) [DecidablePred loop] :
    (loopSet loop).card + maxGain adj loop ≤ vmLoopy adj loop := by
  classical
  -- pointwise: each simple matching gives a loopy matching covering L0 plus its gain
  have hpoint : ∀ M, IsSimpleMatching adj M →
      (loopSet loop).card + gain loop M ≤ vmLoopy adj loop := by
    intro M hM
    let T := M.biUnion endpts
    let extraLoops : Finset (V × V) :=
      ((loopSet loop) \ T).image (fun v => (v, v))
    have hdisj_img : Set.InjOn (fun v : V => (v, v))
        (((loopSet loop) \ T : Finset V) : Set V) := by
      intro a _ b _ h; simpa using congrArg Prod.fst h
    have hN : IsLoopyMatching adj loop (M ∪ extraLoops) := by
      constructor
      · intro e he
        rcases Finset.mem_union.mp he with heM | heE
        · exact Or.inr (hM.1 e heM)
        · rw [Finset.mem_image] at heE
          obtain ⟨v, hv, rfl⟩ := heE
          exact Or.inl ⟨rfl, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2⟩
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_union.mp he₁ with h1M | h1E <;>
        rcases Finset.mem_union.mp he₂ with h2M | h2E
        · exact hM.2 e₁ h1M e₂ h2M hne
        · rw [Finset.mem_image] at h2E
          obtain ⟨v, hv, rfl⟩ := h2E
          have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxT : x ∈ T := Finset.mem_biUnion.mpr ⟨e₁, h1M, hx1⟩
          have hxv : x = v := by
            have hx2' : x = v ∨ x = v := by simpa [endpts] using hx2
            exact hx2'.elim id id
          exact hvT (hxv ▸ hxT)
        · rw [Finset.mem_image] at h1E
          obtain ⟨v, hv, rfl⟩ := h1E
          have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxT : x ∈ T := Finset.mem_biUnion.mpr ⟨e₂, h2M, hx2⟩
          have hxv : x = v := by
            have hx1' : x = v ∨ x = v := by simpa [endpts] using hx1
            exact hx1'.elim id id
          exact hvT (hxv ▸ hxT)
        · rw [Finset.mem_image] at h1E h2E
          obtain ⟨v, hv, rfl⟩ := h1E
          obtain ⟨w, hw, hwe⟩ := h2E
          rw [← hwe]
          by_cases hvw : v = w
          · subst hvw
            exact absurd hwe hne
          · rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hx1' : x = v ∨ x = v := by simpa [endpts] using hx1
            have hx2' : x = w ∨ x = w := by simpa [endpts] using hx2
            exact hvw ((hx1'.elim id id).symm.trans (hx2'.elim id id))
    have hMN : Disjoint T (extraLoops.biUnion endpts) := by
      rw [Finset.disjoint_left]
      intro x hxT hxE
      rw [Finset.mem_biUnion] at hxE
      obtain ⟨e, he, hxe⟩ := hxE
      rw [Finset.mem_image] at he
      obtain ⟨v, hv, rfl⟩ := he
      have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
      have hxv : x = v := by simpa [endpts] using hxe
      exact hvT (hxv ▸ hxT)
    have hcovN : covered (M ∪ extraLoops) = (loopSet loop).card + gain loop M := by
      have hunion : (M ∪ extraLoops).biUnion endpts =
          M.biUnion endpts ∪ extraLoops.biUnion endpts := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro ⟨a, ha | ha, hx⟩
          · exact Or.inl ⟨a, ha, hx⟩
          · exact Or.inr ⟨a, ha, hx⟩
        · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
          · exact ⟨a, Or.inl ha, hx⟩
          · exact ⟨a, Or.inr ha, hx⟩
      unfold covered
      rw [hunion]
      have hextraset : extraLoops.biUnion endpts = (loopSet loop) \ T := by
        ext x
        simp only [Finset.mem_biUnion, extraLoops, Finset.mem_image, endpts,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨e, ⟨v, hv, rfl⟩, hx⟩
          rw [Finset.mem_sdiff]
          rcases hx with hxv | hxv <;> subst hxv
          · exact ⟨(Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
          · exact ⟨(Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
        · intro hx
          refine ⟨(x, x), ?_, Or.inl rfl⟩
          refine ⟨x, ?_, rfl⟩
          rw [Finset.mem_sdiff]
          exact ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have hMN' : Disjoint (M.biUnion endpts) ((loopSet loop) \ T) := by
        rw [← hextraset]; exact hMN
      rw [hextraset, Finset.card_union_of_disjoint hMN']
      have hTgain : gain loop M = (T \ loopSet loop).card := by
        unfold gain
        exact gain_eq_sdiff loop T
      have hcardid := card_add_sdiff T (loopSet loop)
      rw [hTgain]
      exact hcardid
    -- `M ∪ extraLoops` is a candidate in the sup defining `vmLoopy`
    have hle : covered (M ∪ extraLoops) ≤ vmLoopy adj loop := by
      unfold vmLoopy
      have hmem : (M ∪ extraLoops) ∈ (Finset.univ : Finset (Finset (V × V))) :=
        Finset.mem_univ _
      have := Finset.le_sup (s := (Finset.univ : Finset (Finset (V × V))))
        (f := fun N : Finset (V × V) =>
          if IsLoopyMatching adj loop N then covered N else 0) hmem
      simpa [hN] using this
    omega
  -- now take the maximum over simple matchings
  have hL : (loopSet loop).card ≤ vmLoopy adj loop := by
    have h0 : IsSimpleMatching adj (∅ : Finset (V × V)) := by
      constructor <;> simp
    have := hpoint ∅ h0
    simpa [gain] using this
  have hmax : maxGain adj loop ≤ vmLoopy adj loop - (loopSet loop).card := by
    unfold maxGain
    rw [Finset.sup_le_iff]
    intro M _
    by_cases hM : IsSimpleMatching adj M
    · rw [if_pos hM]
      have := hpoint M hM
      omega
    · rw [if_neg hM]
      exact Nat.zero_le _
  omega

/-- Paper 28, Proposition `prop:loopyidentity`. -/
theorem loopy_identity (adj : V → V → Prop) [DecidableRel adj]
    (loop : V → Prop) [DecidablePred loop] :
    vmLoopy adj loop = (loopSet loop).card + maxGain adj loop :=
  le_antisymm (loopy_le adj loop) (le_loopy adj loop)

end Paper28Loopy

/-! ## Axiom audit -/

#print axioms Paper28Loopy.loopy_identity
#print axioms Paper28Loopy.vmLoopy
