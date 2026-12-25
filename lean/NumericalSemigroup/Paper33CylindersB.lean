import NumericalSemigroup.Paper33CylindersA

/-!
# Paper 33, Wave-2 workstream `cylinders`: Hall defect form and `thm:sumgraphmatching`

This module derives Theorem `thm:sumgraphmatching` from the row-threshold
estimate of `Paper33CylindersA` via Hall's theorem in defect form.
It also exposes the boundary corollary `ν(B'(Y)) ≥ β(Y) - 1`.

The main labelled declarations live in `namespace NumericalSemigroup.Paper33`:
* `thm_sumgraphmatching`
* `cor_sumgraphmatching_boundary`
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

namespace Cyl

open FiniteClaims2

/-! ## Neighbourhoods in the bipartite sum graph -/

/-- The neighbourhood of a left vertex `u` in `B(Y)`: right vertices `v ∈ Y`
with `u + v ∈ Y`. -/
def bNbr (Y : Finset P2) (u : P2) : Finset P2 :=
  Y.filter (fun v => (u.1 + v.1, u.2 + v.2) ∈ Y)

/-- The union of neighbourhoods of a set `S ⊆ Y`. -/
def bNbrs (Y S : Finset P2) : Finset P2 :=
  S.biUnion (bNbr Y)

lemma mem_bNbrs {Y S : Finset P2} {v : P2} :
    v ∈ bNbrs Y S ↔ ∃ u ∈ S, v ∈ Y ∧ (u.1 + v.1, u.2 + v.2) ∈ Y := by
  simp [bNbrs, bNbr]

/-! ## Hall's theorem in defect form -/

/-- If every `S ⊆ Y` satisfies `|N(S)| ≥ |S| - d`, then `B(Y)` has a
matching with at least `|Y| - d` edges.  Proof: add `d` dummy right
vertices adjacent to every left vertex and apply Hall's theorem. -/
lemma exists_bmatch_of_defect (Y : Finset P2) (d : ℕ)
    (hdef : ∀ S : Finset P2, S ⊆ Y → S.card ≤ (bNbrs Y S).card + d) :
    ∃ M : BMatch Y, Y.card ≤ M.E.card + d := by
  classical
  let D : Finset (Fin d) := Finset.univ
  let t : Y → Finset (P2 ⊕ Fin d) := fun u =>
    ((bNbr Y u.val).image Sum.inl) ∪ (D.image Sum.inr)
  -- Hall condition for the augmented family
  have hhall : ∀ s : Finset Y, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let S : Finset P2 := s.image Subtype.val
      have hScard : S.card = s.card := by
        dsimp [S]
        rw [Finset.card_image_of_injective s Subtype.val_injective]
      have hSsub : S ⊆ Y := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨u0, _, rfl⟩
        exact u0.2
      -- the augmented neighbourhood union is `N(S) ⊔ dummies`
      have hunion : s.biUnion t =
          (bNbrs Y S).image Sum.inl ∪ (D.image Sum.inr) := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩
          dsimp [t] at hzu
          rw [Finset.mem_union] at hzu
          rcases hzu with h1 | h2
          · rw [Finset.mem_union]
            left
            rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
            exact Finset.mem_image.mpr
              ⟨v, (by
                rw [bNbrs, Finset.mem_biUnion]
                exact ⟨u.val, Finset.mem_image.mpr ⟨u, hu, rfl⟩, hv⟩), rfl⟩
          · rw [Finset.mem_union]
            right
            exact h2
        · intro hz
          rcases Finset.mem_union.mp hz with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
            rw [mem_bNbrs] at hv
            rcases hv with ⟨u0, hu0, hv0⟩
            rcases Finset.mem_image.mp hu0 with ⟨u, hu, rfl⟩
            rw [Finset.mem_biUnion]
            refine ⟨u, hu, ?_⟩
            dsimp [t]
            rw [Finset.mem_union]
            left
            exact Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨hv0.1, hv0.2⟩, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨j, hj, hjz⟩
            rcases hs with ⟨u0, hu0⟩
            rw [Finset.mem_biUnion]
            refine ⟨u0, hu0, ?_⟩
            dsimp [t]
            rw [Finset.mem_union]
            right
            rw [← hjz]
            exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      have hdisj : Disjoint ((bNbrs Y S).image Sum.inl) (D.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, hj, hjz⟩
        exact absurd hjz (by simp)
      have hcardN : ((bNbrs Y S).image (Sum.inl : P2 → P2 ⊕ Fin d)).card =
          (bNbrs Y S).card :=
        Finset.card_image_of_injective _ (Sum.inl_injective (α := P2) (β := Fin d))
      have hcardD : (D.image (Sum.inr : Fin d → P2 ⊕ Fin d)).card = d := by
        rw [Finset.card_image_of_injective D
          (Sum.inr_injective (α := P2) (β := Fin d))]
        dsimp [D]
        simp
      have hcard : (s.biUnion t).card = (bNbrs Y S).card + d := by
        rw [hunion, Finset.card_union_of_disjoint hdisj, hcardN, hcardD]
      rw [hcard, ← hScard]
      exact hdef S hSsub
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  -- apply Hall's theorem to the augmented family
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  -- real part of a chosen right vertex
  let realVal : P2 ⊕ Fin d → P2 := fun z =>
    match z with
    | Sum.inl v => v
    | Sum.inr _ => z2
  -- left vertices matched to a real right vertex
  let U : Finset Y :=
    Finset.univ.filter (fun u : Y => ∃ v : P2, f u = Sum.inl v)
  have hUreal : ∀ u ∈ U, f u = Sum.inl (realVal (f u)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with ⟨v, hv⟩
    simp [realVal, hv]
  -- for `u ∈ U`, the real partner lies in `bNbr Y u`
  have hUnbr : ∀ u ∈ U, realVal (f u) ∈ bNbr Y u.val := by
    intro u hu
    have hfm := hf_mem u
    have hreal := hUreal u hu
    have hmem' : Sum.inl (realVal (f u)) ∈ t u := by
      rw [← hreal]
      exact hfm
    dsimp [t] at hmem'
    rw [Finset.mem_union] at hmem'
    rcases hmem' with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, hv_eq⟩
      have hveq : v = realVal (f u) := by simpa using hv_eq
      rwa [← hveq]
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, hj_eq⟩
      exact absurd hj_eq (by simp)
  -- build the real matching from `U`
  let E : Finset (P2 × P2) := U.image (fun u : Y => (u.val, realVal (f u)))
  have hEinj : Set.InjOn (fun u : Y => (u.val, realVal (f u))) (U : Set Y) := by
    intro u1 h1 u2 h2 heq
    have hv : u1.val = u2.val := by
      simpa using congrArg (fun p : P2 × P2 => p.1) heq
    exact Subtype.ext hv
  have hEcard : E.card = U.card := Finset.card_image_of_injOn hEinj
  let M : BMatch Y :=
    { E := E
      hmem := by
        intro e he
        dsimp [E] at he
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        constructor
        · exact u.2
        · exact (Finset.mem_filter.mp (hUnbr u hu)).1
      hsum := by
        intro e he
        dsimp [E] at he
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp (hUnbr u hu)).2
      hL := by
        intro e1 h1 e2 h2 heq
        dsimp [E] at h1 h2
        rcases Finset.mem_image.mp h1 with ⟨u1, hu1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨u2, hu2, rfl⟩
        have hval : u1.val = u2.val := by simpa using heq
        have hu : u1 = u2 := Subtype.ext hval
        subst hu
        rfl
      hR := by
        intro e1 h1 e2 h2 heq
        dsimp [E] at h1 h2
        rcases Finset.mem_image.mp h1 with ⟨u1, hu1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨u2, hu2, rfl⟩
        have hval2 : realVal (f u1) = realVal (f u2) := by simpa using heq
        have hf_eq : f u1 = f u2 := by
          rw [hUreal u1 hu1, hUreal u2 hu2, hval2]
        have huval : u1.val = u2.val := congrArg Subtype.val (hf_inj hf_eq)
        have hu : u1 = u2 := Subtype.ext huval
        subst hu
        rfl }
  have hMEcard : M.E.card = U.card := hEcard
  -- the complement of `U` injects into the `d` dummy vertices
  have hinr : ∀ u : Y, u ∉ U → ∃ j : Fin d, f u = Sum.inr j := by
    intro u hu
    have hfm := hf_mem u
    have hnotinl : ∀ v : P2, f u ≠ Sum.inl v := by
      intro v hv
      apply hu
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨v, hv⟩⟩
    dsimp [t] at hfm
    rw [Finset.mem_union] at hfm
    rcases hfm with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, hv_eq⟩
      exact absurd hv_eq.symm (hnotinl v)
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, hj_eq⟩
      exact ⟨j, hj_eq.symm⟩
  let Uc : Finset Y := Finset.univ \ U
  have hUc_le : Uc.card ≤ d := by
    let g : {u : Y // u ∈ Uc} → Fin d := fun u =>
      Classical.choose (hinr u.1 (by
        have hu := u.2
        rw [Finset.mem_sdiff] at hu
        exact hu.2))
    have hginj : Function.Injective g := by
      intro u1 u2 heq
      have hs1 := Classical.choose_spec (hinr u1.1 (by
        have hu := u1.2
        rw [Finset.mem_sdiff] at hu
        exact hu.2))
      have hs2 := Classical.choose_spec (hinr u2.1 (by
        have hu := u2.2
        rw [Finset.mem_sdiff] at hu
        exact hu.2))
      have hfeq : f u1.1 = f u2.1 := by
        rw [hs1, hs2]
        exact congrArg Sum.inr heq
      have hval := hf_inj hfeq
      exact Subtype.ext hval
    have hcard := Fintype.card_le_of_injective g hginj
    simpa using hcard
  have hsplitU : U.card + Uc.card = Y.card := by
    have hsub : U ⊆ (Finset.univ : Finset Y) := Finset.subset_univ U
    have h := Finset.card_sdiff_add_card_eq_card hsub
    have hu : (Finset.univ : Finset Y).card = Y.card := by simp
    rw [hu] at h
    dsimp [Uc]
    rw [add_comm]
    exact h
  refine ⟨M, ?_⟩
  rw [hMEcard]
  omega

end Cyl

open FiniteClaims2 Cyl

/-! ## `thm:sumgraphmatching` -/

/-- **Theorem `thm:sumgraphmatching`** (Paper 33 v4):
for every nonempty finite 2D downset `Y` of size `n`, the bipartite sum
graph `B(Y)` has matching number `β(Y) ≥ ⌊n/2⌋ + 1`. -/
theorem thm_sumgraphmatching (Y : Finset P2) (hY : IsDivset2 Y) :
    Y.card / 2 + 1 ≤ beta Y := by
  classical
  let q := Y.card / 2 + 1
  let d := Y.card - q
  have hq : q ≤ Y.card := by
    have hpos : 0 < Y.card := Finset.card_pos.mpr ⟨z2, hY.1⟩
    omega
  -- every `S ⊆ Y` satisfies the Hall defect inequality
  have hdef : ∀ S : Finset P2, S ⊆ Y → S.card ≤ (bNbrs Y S).card + d := by
    intro S hS
    let N := bNbrs Y S
    let T := Y \ N
    have hNsub : N ⊆ Y := by
      intro v hv
      rw [mem_bNbrs] at hv
      rcases hv with ⟨u, hu, hvY, hsum⟩
      exact hvY
    have hno : ∀ u ∈ S, ∀ v ∈ T, (u.1 + v.1, u.2 + v.2) ∉ Y := by
      intro u hu v hv hsum
      have hvT := Finset.mem_sdiff.mp hv
      have hmemN : v ∈ N := by
        rw [mem_bNbrs]
        exact ⟨u, hu, hvT.1, hsum⟩
      exact hvT.2 hmemN
    have hTsub : T ⊆ Y := by
      intro v hv
      exact (Finset.mem_sdiff.mp hv).1
    have hthr := threshold_sum_ge hY hS hTsub hno
    -- row-wise cardinality bounds
    have hSb : S.card ≤ ∑ i ∈ Finset.range (height2 Y),
        (rowW Y i - rowThresh Y S i) := by
      rw [card_eq_sum_rowF_inter hS]
      exact Finset.sum_le_sum (fun i hi => rowF_inter_card_le hY S hS i)
    have hTb : T.card ≤ ∑ i ∈ Finset.range (height2 Y),
        (rowW Y i - rowThresh Y T i) := by
      rw [card_eq_sum_rowF_inter hTsub]
      exact Finset.sum_le_sum (fun i hi => rowF_inter_card_le hY T hTsub i)
    have hsum_le : S.card + T.card ≤
        ∑ i ∈ Finset.range (height2 Y),
          ((rowW Y i - rowThresh Y S i) + (rowW Y i - rowThresh Y T i)) := by
      calc S.card + T.card
          ≤ (∑ i ∈ Finset.range (height2 Y), (rowW Y i - rowThresh Y S i)) +
            (∑ i ∈ Finset.range (height2 Y), (rowW Y i - rowThresh Y T i)) :=
              Nat.add_le_add hSb hTb
        _ = ∑ i ∈ Finset.range (height2 Y),
              ((rowW Y i - rowThresh Y S i) + (rowW Y i - rowThresh Y T i)) := by
              rw [Finset.sum_add_distrib]
    have hterm : ∀ i,
        (rowW Y i - rowThresh Y S i) + (rowW Y i - rowThresh Y T i) =
          2 * rowW Y i - (rowThresh Y S i + rowThresh Y T i) := by
      intro i
      have h1 := rowThresh_le_width hY S i
      have h2 := rowThresh_le_width hY T i
      omega
    have hsum_le' : S.card + T.card ≤
        ∑ i ∈ Finset.range (height2 Y),
          (2 * rowW Y i - (rowThresh Y S i + rowThresh Y T i)) := by
      refine le_trans hsum_le ?_
      apply Finset.sum_le_sum
      intro i hi
      exact le_of_eq (hterm i)
    have hfg : ∀ i ∈ Finset.range (height2 Y),
        rowThresh Y S i + rowThresh Y T i ≤ 2 * rowW Y i := by
      intro i hi
      have h1 := rowThresh_le_width hY S i
      have h2 := rowThresh_le_width hY T i
      omega
    have htsub : ∑ i ∈ Finset.range (height2 Y),
        (2 * rowW Y i - (rowThresh Y S i + rowThresh Y T i)) =
        2 * Y.card -
          ∑ i ∈ Finset.range (height2 Y),
            (rowThresh Y S i + rowThresh Y T i) := by
      rw [Finset.sum_tsub_distrib (s := Finset.range (height2 Y)) hfg]
      have h2 : ∑ i ∈ Finset.range (height2 Y), 2 * rowW Y i =
          2 * ∑ i ∈ Finset.range (height2 Y), rowW Y i :=
        (Finset.mul_sum _ _ _).symm
      rw [h2, ← card_eq_sum_rowW]
    have hST : S.card + T.card ≤ 2 * Y.card - q := by
      have hsubn : 2 * Y.card -
          (∑ i ∈ Finset.range (height2 Y),
            (rowThresh Y S i + rowThresh Y T i)) ≤ 2 * Y.card - q :=
        Nat.sub_le_sub_left hthr (2 * Y.card)
      calc S.card + T.card
          ≤ 2 * Y.card -
              ∑ i ∈ Finset.range (height2 Y),
                (rowThresh Y S i + rowThresh Y T i) := by
                rw [← htsub]; exact hsum_le'
        _ ≤ 2 * Y.card - q := hsubn
    have hsplitTN : T.card + N.card = Y.card := by
      have h := Finset.card_sdiff_add_card_eq_card hNsub
      exact h
    change S.card ≤ N.card + d
    omega
  obtain ⟨M, hM⟩ := exists_bmatch_of_defect Y d hdef
  have hMle : M.E.card ≤ beta Y := le_beta M
  change Y.card / 2 + 1 ≤ beta Y
  dsimp [q, d] at hM hq
  omega

/-- **Boundary corollary** (part of the proof of Theorem `thm:sumgraphmatching`):
the graph `B'(Y)` obtained by restricting the left copy to `Y \ {0}` and
the right copy to `Y \ Corners(Y)` has matching number at least `β(Y) - 1`. -/
theorem cor_sumgraphmatching_boundary (Y : Finset P2) (hY : IsDivset2 Y) :
    beta Y ≤ betaB Y + 1 :=
  beta_le_betaB_add_one Y hY


end NumericalSemigroup.Paper33
