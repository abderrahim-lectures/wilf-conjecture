import NumericalSemigroup.Paper33CylindersB

/-!
# Paper 33, Wave-2 workstream `cylinders`: cylinders, pair sets and layer lifts

This module sets up the 3D cylinder `cyl Y c = Y × [0,c]` as a `P3` divset,
proves its cardinality and degree-partition facts, and packages the
layer-pair matching construction used in `thm:oddcylinders`,
`prop:evencylinders` and `thm:evencylinders`.

Main contents:
* `cyl`, `mem_cyl`, `card_cyl`, `isDivset_cyl`, `Dcount_cyl_of_n1`;
* `PairSet`: a finite family of disjoint valid pairs/loops producing a
  `LoopyMatching` covering twice its edge count (loops included);
* lifts of 2D bipartite matchings `BMatch`, `BMatchB` and 2D loopy
  matchings `LoopyMatching2` to cylinder layers.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

namespace Cyl

open FiniteClaims2

/-! ## Existence of an optimal `B'(Y)` matching -/

/-- `ν(B'(Y))` is attained by an explicit matching. -/
lemma exists_betaB_matching (Y : Finset P2) :
    ∃ M : BMatchB Y, M.E.card = betaB Y := by
  classical
  unfold betaB
  have hP0 : (fun k => ∃ M : BMatchB Y, M.E.card = k) 0 :=
    ⟨⟨∅, by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : BMatchB Y, M.E.card = k)
    (Nat.zero_le Y.card) hP0

/-! ## The cylinder `Y × [0,c]` -/

/-- The 3D cylinder `X = Y × [0,c]` over a 2D downset `Y`. -/
def cyl (Y : Finset P2) (c : ℕ) : Finset P3 :=
  (Y.product (Finset.range (c + 1))).image
    (fun q => (⟨q.1.1, q.1.2, q.2⟩ : P3))

lemma mem_cyl {Y : Finset P2} {c : ℕ} {u : P3} :
    u ∈ cyl Y c ↔ (u.x, u.y) ∈ Y ∧ u.z ≤ c := by
  unfold cyl
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
    have hq' : q.1 ∈ Y ∧ q.2 ∈ Finset.range (c + 1) := by
      simpa using (Finset.mem_product.mp hq)
    exact ⟨hq'.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hq'.2)⟩
  · rintro ⟨hxy, hz⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨((u.x, u.y), u.z), ?_, ?_⟩
    · have : ((u.x, u.y), u.z) ∈ Y ×ˢ Finset.range (c + 1) :=
        Finset.mem_product.mpr
          ⟨hxy, Finset.mem_range.mpr (Nat.lt_succ_of_le hz)⟩
      simpa using this
    · cases u
      rfl

/-- The cylinder has `(c+1) |Y|` points. -/
lemma card_cyl (Y : Finset P2) (c : ℕ) : (cyl Y c).card = Y.card * (c + 1) := by
  classical
  unfold cyl
  rw [Finset.card_image_of_injective _ ?_]
  simp [Finset.card_product]
  intro q1 q2 h
  have hx : q1.1.1 = q2.1.1 := by simpa using congrArg P3.x h
  have hy : q1.1.2 = q2.1.2 := by simpa using congrArg P3.y h
  have hz : q1.2 = q2.2 := by simpa using congrArg P3.z h
  exact Prod.ext (Prod.ext hx hy) hz

/-- A cylinder over a 2D downset is a 3D divset. -/
lemma isDivset_cyl {Y : Finset P2} (hY : IsDivset2 Y) (c : ℕ) :
    IsDivset (cyl Y c) := by
  constructor
  · rw [mem_cyl]
    exact ⟨hY.1, Nat.zero_le c⟩
  · intro u hu v hv
    rw [mem_cyl] at hu ⊢
    constructor
    · exact hY.2 (u.x, u.y) hu.1 (v.x, v.y) hv.1 hv.2.1
    · exact le_trans hv.2.2 hu.2

/-- When `|X_1| = 3`, the cylinders's degree count is `|X| - 4`. -/
lemma Dcount_cyl_of_n1 {Y : Finset P2} (hY : IsDivset2 Y) (c : ℕ)
    (hn1 : n1 (cyl Y c) = 3) :
    Dcount (cyl Y c) = (cyl Y c).card - 4 := by
  have hpart := card_degree_partition (isDivset_cyl hY c)
  omega

/-! ## Pair sets and the induced loopy matching -/

/-- A finite set of pairwise disjoint valid pairs of nonzero vertices of a
3D divset `X`, where the two sides are disjoint (this excludes a vertex
being used as both a first and a second endpoint; fixed points are handled
separately by the middle-layer lift). -/
structure PairSet (X : Finset P3) where
  /-- The set of ordered pairs of endpoints. -/
  E : Finset (P3 × P3)
  /-- Both endpoints are in `X \ {1}` and their sum lies in `X`. -/
  hmem : ∀ e ∈ E, e.1 ∈ X ∧ e.1 ≠ pzero ∧ e.2 ∈ X ∧ e.2 ≠ pzero ∧
    padd e.1 e.2 ∈ X
  /-- The two endpoints of each pair are distinct. -/
  hne : ∀ e ∈ E, e.1 ≠ e.2
  /-- Left endpoints are pairwise distinct. -/
  hL : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.1 = e2.1 → e1 = e2
  /-- Right endpoints are pairwise distinct. -/
  hR : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.2 = e2.2 → e1 = e2
  /-- Left and right endpoint sets are disjoint. -/
  hdisj : ∀ e1 ∈ E, ∀ e2 ∈ E, e1.1 ≠ e2.2

/-- A `PairSet` induces a `LoopyMatching` covering exactly twice its edge
count. -/
lemma pairSet_loopyMatching {X : Finset P3} (P : PairSet X) :
    ∃ M : LoopyMatching X,
      M.S = P.E.image Prod.fst ∪ P.E.image Prod.snd ∧
      M.S.card = 2 * P.E.card := by
  classical
  let leftImg : Finset P3 := P.E.image Prod.fst
  let rightImg : Finset P3 := P.E.image Prod.snd
  let S : Finset P3 := leftImg ∪ rightImg
  have hleftcard : leftImg.card = P.E.card := by
    apply Finset.card_image_of_injOn
    intro e1 h1 e2 h2 h
    exact P.hL e1 h1 e2 h2 h
  have hrightcard : rightImg.card = P.E.card := by
    apply Finset.card_image_of_injOn
    intro e1 h1 e2 h2 h
    exact P.hR e1 h1 e2 h2 h
  have hdisjimg : Disjoint leftImg rightImg := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rcases Finset.mem_image.mp hu with ⟨e1, he1, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨e2, he2, heq⟩
    exact P.hdisj e1 he1 e2 he2 heq.symm
  have hScard : S.card = 2 * P.E.card := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisjimg, hleftcard, hrightcard]
    omega
  -- partner function: search the edge with the given left or right endpoint
  let partner : P3 → P3 := fun u =>
    if h : ∃ e ∈ P.E, e.1 = u then (Classical.choose h).2
    else if h2 : ∃ e ∈ P.E, e.2 = u then (Classical.choose h2).1
    else u
  have hpartner_left : ∀ e ∈ P.E, partner e.1 = e.2 := by
    intro e he
    have h : ∃ e' ∈ P.E, e'.1 = e.1 := ⟨e, he, rfl⟩
    dsimp [partner]
    rw [dif_pos h]
    rcases Classical.choose_spec h with ⟨he', heq⟩
    have : Classical.choose h = e := P.hL _ he' e he heq
    rw [this]
  have hpartner_right : ∀ e ∈ P.E, partner e.2 = e.1 := by
    intro e he
    have hnot : ¬ ∃ e' ∈ P.E, e'.1 = e.2 := by
      intro h
      rcases h with ⟨e', he', heq⟩
      exact P.hdisj e' he' e he heq
    have h2 : ∃ e' ∈ P.E, e'.2 = e.2 := ⟨e, he, rfl⟩
    dsimp [partner]
    rw [dif_neg hnot, dif_pos h2]
    rcases Classical.choose_spec h2 with ⟨he', heq⟩
    have : Classical.choose h2 = e := P.hR _ he' e he heq
    rw [this]
  have hS_mem_left : ∀ e ∈ P.E, e.1 ∈ S := by
    intro e he; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have hS_mem_right : ∀ e ∈ P.E, e.2 ∈ S := by
    intro e he; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have hS_cases : ∀ u ∈ S, (∃ e ∈ P.E, u = e.1) ∨ (∃ e ∈ P.E, u = e.2) := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
      exact Or.inr ⟨e, he, rfl⟩
  let M : LoopyMatching X :=
    { S := S
      partner := partner
      hS := by
        intro u hu
        rcases hS_cases u hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · exact (P.hmem e he).1
        · exact (P.hmem e he).2.2.1
      hS0 := by
        intro u hu
        rcases hS_cases u hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · exact (P.hmem e he).2.1
        · exact (P.hmem e he).2.2.2.1
      hpartner := by
        intro u hu
        rcases hS_cases u hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · rw [hpartner_left e he]
          exact hS_mem_right e he
        · rw [hpartner_right e he]
          exact hS_mem_left e he
      hinvol := by
        intro u hu
        rcases hS_cases u hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · rw [hpartner_left e he, hpartner_right e he]
        · rw [hpartner_right e he, hpartner_left e he]
      hsum := by
        intro u hu
        rcases hS_cases u hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · rw [hpartner_left e he]
          exact (P.hmem e he).2.2.2.2
        · rw [hpartner_right e he, padd_comm]
          exact (P.hmem e he).2.2.2.2 }
  refine ⟨M, ?_, hScard⟩
  rfl

/-! ## Lifting 2D edges to cylinder layers -/

/-- The point of `ℕ³` at 2D position `p` and layer `k`. -/
def liftPt (p : P2) (k : ℕ) : P3 := ⟨p.1, p.2, k⟩

/-- Lift a set of 2D ordered pairs to a pair of layers `(k,l)`. -/
def liftEdges (E2 : Finset (P2 × P2)) (k l : ℕ) : Finset (P3 × P3) :=
  E2.image (fun e => (liftPt e.1 k, liftPt e.2 l))

lemma mem_liftEdges {E2 : Finset (P2 × P2)} {k l : ℕ} {e : P3 × P3} :
    e ∈ liftEdges E2 k l ↔
      ∃ x ∈ E2, e = (liftPt x.1 k, liftPt x.2 l) := by
  unfold liftEdges
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨x, hx, hxe⟩
    exact ⟨x, hx, hxe.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma liftPt_inj {p q : P2} {k l : ℕ} (h : liftPt p k = liftPt q l) :
    p = q ∧ k = l := by
  have hx : p.1 = q.1 := by simpa [liftPt] using congrArg P3.x h
  have hy : p.2 = q.2 := by simpa [liftPt] using congrArg P3.y h
  have hz : k = l := by simpa [liftPt] using congrArg P3.z h
  exact ⟨Prod.ext hx hy, hz⟩

/-- Lift a `B(Y)`-matching to two distinct nonzero layers `k,l > 0` with
`k + l ≤ c`. -/
noncomputable def lift_BMatch_pairSet {Y : Finset P2} (hY : IsDivset2 Y) {c : ℕ}
    (M : BMatch Y) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k + l ≤ c)
    (hkl_ne : k ≠ l) :
    PairSet (cyl Y c) := by
  classical
  let E := liftEdges M.E k l
  refine
    { E := E
      hmem := ?_
      hne := ?_
      hL := ?_
      hR := ?_
      hdisj := ?_ }
  · intro e he
    rw [mem_liftEdges] at he
    rcases he with ⟨x, hxM, rfl⟩
    have hxmem := M.hmem x hxM
    have hxsum := M.hsum x hxM
    have h1mem : liftPt x.1 k ∈ cyl Y c := by
      rw [mem_cyl]
      exact ⟨hxmem.1, by show k ≤ c; omega⟩
    have h2mem : liftPt x.2 l ∈ cyl Y c := by
      rw [mem_cyl]
      exact ⟨hxmem.2, by show l ≤ c; omega⟩
    have h1ne : liftPt x.1 k ≠ pzero := by
      intro h
      have hz : k = 0 := by simpa [liftPt, pzero] using congrArg P3.z h
      omega
    have h2ne : liftPt x.2 l ≠ pzero := by
      intro h
      have hz : l = 0 := by simpa [liftPt, pzero] using congrArg P3.z h
      omega
    have hsum : padd (liftPt x.1 k) (liftPt x.2 l) ∈ cyl Y c := by
      rw [mem_cyl]
      exact ⟨by simpa [liftPt, padd] using hxsum, by simpa [liftPt, padd] using hkl⟩
    exact ⟨h1mem, h1ne, h2mem, h2ne, hsum⟩
  · intro e he
    rw [mem_liftEdges] at he
    rcases he with ⟨x, _, rfl⟩
    intro heq
    have hz : k = l := (liftPt_inj heq).2
    exact hkl_ne hz
  · intro e1 h1 e2 h2 heq
    rw [mem_liftEdges] at h1 h2
    rcases h1 with ⟨x1, hx1, rfl⟩
    rcases h2 with ⟨x2, hx2, rfl⟩
    have h11 : liftPt x1.1 k = liftPt x2.1 k := by simpa using heq
    have hxeq : x1.1 = x2.1 := (liftPt_inj h11).1
    have := M.hL x1 hx1 x2 hx2 hxeq
    subst this
    rfl
  · intro e1 h1 e2 h2 heq
    rw [mem_liftEdges] at h1 h2
    rcases h1 with ⟨x1, hx1, rfl⟩
    rcases h2 with ⟨x2, hx2, rfl⟩
    have h22 : liftPt x1.2 l = liftPt x2.2 l := by simpa using heq
    have hxeq : x1.2 = x2.2 := (liftPt_inj h22).1
    have := M.hR x1 hx1 x2 hx2 hxeq
    subst this
    rfl
  · intro e1 h1 e2 h2 heq
    rw [mem_liftEdges] at h1 h2
    rcases h1 with ⟨x1, _, rfl⟩
    rcases h2 with ⟨x2, _, rfl⟩
    have hz : k = l := by
      have := congrArg P3.z heq
      simpa [liftPt] using this
    omega

/-- Lift a `B'(Y)`-matching to the outer layer pair `(0,c)` (with `c > 0`). -/
noncomputable def lift_BMatchB_outer_pairSet {Y : Finset P2} (hY : IsDivset2 Y) {c : ℕ}
    (hc : 0 < c) (M : BMatchB Y) :
    PairSet (cyl Y c) := by
  classical
  let E := liftEdges M.E 0 c
  refine
    { E := E
      hmem := ?_
      hne := ?_
      hL := ?_
      hR := ?_
      hdisj := ?_ }
  · intro e he
    rw [mem_liftEdges] at he
    rcases he with ⟨x, hxM, rfl⟩
    have hxL := M.hmemL x hxM
    have hxR := M.hmemR x hxM
    have hxsum := M.hsum x hxM
    have h1mem : liftPt x.1 0 ∈ cyl Y c := by
      rw [mem_cyl]; exact ⟨hxL.1, Nat.zero_le c⟩
    have h2mem : liftPt x.2 c ∈ cyl Y c := by
      rw [mem_cyl]; exact ⟨hxR.1, le_rfl⟩
    have h1ne : liftPt x.1 0 ≠ pzero := by
      intro h
      have h1 : x.1.1 = 0 := by simpa [liftPt, pzero] using congrArg P3.x h
      have h2 : x.1.2 = 0 := by simpa [liftPt, pzero] using congrArg P3.y h
      exact hxL.2 (Prod.ext h1 h2)
    have h2ne : liftPt x.2 c ≠ pzero := by
      intro h
      have hz : c = 0 := by simpa [liftPt, pzero] using congrArg P3.z h
      omega
    have hsum : padd (liftPt x.1 0) (liftPt x.2 c) ∈ cyl Y c := by
      rw [mem_cyl]
      exact ⟨by simpa [liftPt, padd] using hxsum, by simp [liftPt, padd]⟩
    exact ⟨h1mem, h1ne, h2mem, h2ne, hsum⟩
  · intro e he
    rw [mem_liftEdges] at he
    rcases he with ⟨x, _, rfl⟩
    intro heq
    have hz : 0 = c := (liftPt_inj heq).2
    omega
  · intro e1 h1 e2 h2 heq
    rw [mem_liftEdges] at h1 h2
    rcases h1 with ⟨x1, hx1, rfl⟩
    rcases h2 with ⟨x2, hx2, rfl⟩
    have h11 : liftPt x1.1 0 = liftPt x2.1 0 := by simpa using heq
    have hxeq : x1.1 = x2.1 := (liftPt_inj h11).1
    have := M.hL x1 hx1 x2 hx2 hxeq
    subst this
    rfl
  · intro e1 h1 e2 h2 heq
    rw [mem_liftEdges] at h1 h2
    rcases h1 with ⟨x1, hx1, rfl⟩
    rcases h2 with ⟨x2, hx2, rfl⟩
    have h22 : liftPt x1.2 c = liftPt x2.2 c := by simpa using heq
    have hxeq : x1.2 = x2.2 := (liftPt_inj h22).1
    have := M.hR x1 hx1 x2 hx2 hxeq
    subst this
    rfl
  · intro e1 h1 e2 h2 heq
    rw [mem_liftEdges] at h1 h2
    rcases h1 with ⟨x1, _, rfl⟩
    rcases h2 with ⟨x2, _, rfl⟩
    have hz : 0 = c := by
      have := congrArg P3.z heq
      simpa [liftPt] using this
    omega

/-- Lift a 2D loopy matching `M` of `G₂(Y)` to a single layer `k > 0` of
the cylinder `Y × [0,c]`, when `2k ≤ c`. -/
lemma lift_middleLayer {Y : Finset P2} (hY : IsDivset2 Y) {c : ℕ}
    (M : LoopyMatching2 Y) {k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ c) :
    ∃ L : LoopyMatching (cyl Y c),
      L.S = M.S.image (fun p => liftPt p k) ∧ L.S.card = M.S.card := by
  classical
  let lift : P2 → P3 := fun p => liftPt p k
  let S : Finset P3 := M.S.image lift
  have hliftinj : Function.Injective lift := by
    intro p q h
    exact (liftPt_inj h).1
  have hScard : S.card = M.S.card := by
    dsimp [S]
    exact Finset.card_image_of_injective M.S hliftinj
  let partner : P3 → P3 := fun u =>
    if h : ∃ p ∈ M.S, lift p = u then lift (M.partner (Classical.choose h)) else u
  have hpartner_mem : ∀ p ∈ M.S, partner (lift p) = lift (M.partner p) := by
    intro p hp
    have h : ∃ p' ∈ M.S, lift p' = lift p := ⟨p, hp, rfl⟩
    dsimp [partner]
    rw [dif_pos h]
    rcases Classical.choose_spec h with ⟨hp', hpeq⟩
    have hpp : Classical.choose h = p := hliftinj hpeq
    rw [hpp]
  let L : LoopyMatching (cyl Y c) :=
    { S := S
      partner := partner
      hS := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        rw [mem_cyl]
        exact ⟨M.hS p hp, by show k ≤ c; omega⟩
      hS0 := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        intro hzero
        have hz : k = 0 := by simpa [lift, liftPt, pzero] using congrArg P3.z hzero
        omega
      hpartner := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        rw [hpartner_mem p hp]
        exact Finset.mem_image.mpr ⟨M.partner p, M.hpartner p hp, rfl⟩
      hinvol := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        rw [hpartner_mem p hp, hpartner_mem (M.partner p) (M.hpartner p hp)]
        rw [M.hinvol p hp]
      hsum := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        rw [hpartner_mem p hp]
        rw [mem_cyl]
        refine ⟨?_, ?_⟩
        · simpa [lift, liftPt, padd] using M.hsum p hp
        · simp [lift, liftPt, padd]; omega }
  refine ⟨L, ?_, hScard⟩
  rfl

end Cyl

end NumericalSemigroup.Paper33
