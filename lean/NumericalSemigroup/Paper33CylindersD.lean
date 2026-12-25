import NumericalSemigroup.Paper33CylindersC

/-!
# Paper 33, Wave-2 workstream `cylinders`: union lemmas and `thm:oddcylinders`

This module proves the odd-cylinder matching theorem `thm:oddcylinders`
of Paper 33 v4, together with the general union lemmas for separated
`PairSet`s and for loopy matchings on disjoint vertex sets.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

namespace Cyl

open FiniteClaims2

/-! ## Unions of loopy matchings and separated pair sets -/

/-- Union of two loopy matchings on disjoint vertex sets. -/
lemma loopyMatching_union {X : Finset P3} (M1 M2 : LoopyMatching X)
    (hdisj : Disjoint M1.S M2.S) :
    ∃ M : LoopyMatching X,
      M.S = M1.S ∪ M2.S ∧ M.S.card = M1.S.card + M2.S.card := by
  classical
  let partner : P3 → P3 := fun u =>
    if u ∈ M1.S then M1.partner u else M2.partner u
  have hnot12 : ∀ u ∈ M1.S, u ∉ M2.S := fun u hu h2 =>
    (Finset.disjoint_left.mp hdisj) hu h2
  have hnot21 : ∀ u ∈ M2.S, u ∉ M1.S := fun u hu h1 =>
    (Finset.disjoint_left.mp hdisj) h1 hu
  refine ⟨{
    S := M1.S ∪ M2.S
    partner := partner
    hS := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact M1.hS u h1
      · exact M2.hS u h2
    hS0 := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact M1.hS0 u h1
      · exact M2.hS0 u h2
    hpartner := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · have hp1 := M1.hpartner u h1
        have hpnot2 : M1.partner u ∉ M2.S := hnot12 _ hp1
        rw [Finset.mem_union]
        left
        dsimp [partner]
        rw [if_pos h1]
        exact hp1
      · have hp2 := M2.hpartner u h2
        rw [Finset.mem_union]
        right
        dsimp [partner]
        rw [if_neg (hnot21 u h2)]
        exact hp2
    hinvol := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · have hp1 := M1.hpartner u h1
        have hpnot2 : M1.partner u ∉ M2.S := hnot12 _ hp1
        dsimp [partner]
        rw [if_pos h1, if_pos hp1]
        exact M1.hinvol u h1
      · have hp2 := M2.hpartner u h2
        have hnot1 : u ∉ M1.S := hnot21 u h2
        have hpnot1 : M2.partner u ∉ M1.S := by
          intro hmem
          exact hnot21 _ hp2 hmem
        dsimp [partner]
        rw [if_neg hnot1, if_neg hpnot1]
        exact M2.hinvol u h2
    hsum := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · dsimp [partner]
        rw [if_pos h1]
        exact M1.hsum u h1
      · dsimp [partner]
        rw [if_neg (hnot21 u h2)]
        exact M2.hsum u h2 }, rfl, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj]

/-- Union of a family of `PairSet`s indexed by `I`, when all first endpoints
have `z ≤ h`, all second endpoints have `z > h`, and distinct indices use
distinct left and right layers. -/
noncomputable def pairSet_biUnion_sep {X : Finset P3} {h : ℕ} {ι : Type*}
    (I : Finset ι) (P : ι → PairSet X)
    (hLsep : ∀ i ∈ I, ∀ e ∈ (P i).E, e.1.z ≤ h)
    (hRsep : ∀ i ∈ I, ∀ e ∈ (P i).E, h < e.2.z)
    (hLz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ e1 ∈ (P i).E, ∀ e2 ∈ (P j).E, e1.1.z ≠ e2.1.z)
    (hRz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ e1 ∈ (P i).E, ∀ e2 ∈ (P j).E, e1.2.z ≠ e2.2.z) :
    PairSet X := by
  classical
  refine
    { E := I.biUnion (fun i => (P i).E)
      hmem := ?_
      hne := ?_
      hL := ?_
      hR := ?_
      hdisj := ?_ }
  · intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, hi, hei⟩
    exact (P i).hmem e hei
  · intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, hi, hei⟩
    intro heq
    have hz : e.1.z = e.2.z := congrArg P3.z heq
    have h1 := hLsep i hi e hei
    have h2 := hRsep i hi e hei
    omega
  · intro e1 h1 e2 h2 heq
    rw [Finset.mem_biUnion] at h1 h2
    rcases h1 with ⟨i, hi, he1⟩
    rcases h2 with ⟨j, hj, he2⟩
    by_cases hij : i = j
    · subst hij
      exact (P i).hL e1 he1 e2 he2 heq
    · exfalso
      exact hLz i hi j hj hij e1 he1 e2 he2 (by rw [heq])
  · intro e1 h1 e2 h2 heq
    rw [Finset.mem_biUnion] at h1 h2
    rcases h1 with ⟨i, hi, he1⟩
    rcases h2 with ⟨j, hj, he2⟩
    by_cases hij : i = j
    · subst hij
      exact (P i).hR e1 he1 e2 he2 heq
    · exfalso
      exact hRz i hi j hj hij e1 he1 e2 he2 (by rw [heq])
  · intro e1 h1 e2 h2 heq
    rw [Finset.mem_biUnion] at h1 h2
    rcases h1 with ⟨i, hi, he1⟩
    rcases h2 with ⟨j, hj, he2⟩
    have hz1 := hLsep i hi e1 he1
    have hz2 := hRsep j hj e2 he2
    have hzeq : e1.1.z = e2.2.z := congrArg P3.z heq
    omega

/-- Union of two separated `PairSet`s with disjoint left and right layers. -/
noncomputable def pairSet_union_two_sep {X : Finset P3} {h : ℕ}
    (P Q : PairSet X)
    (hPL : ∀ e ∈ P.E, e.1.z ≤ h) (hPR : ∀ e ∈ P.E, h < e.2.z)
    (hQL : ∀ e ∈ Q.E, e.1.z ≤ h) (hQR : ∀ e ∈ Q.E, h < e.2.z)
    (hLz : ∀ e1 ∈ P.E, ∀ e2 ∈ Q.E, e1.1.z ≠ e2.1.z)
    (hRz : ∀ e1 ∈ P.E, ∀ e2 ∈ Q.E, e1.2.z ≠ e2.2.z) :
    PairSet X := by
  classical
  refine
    { E := P.E ∪ Q.E
      hmem := ?_
      hne := ?_
      hL := ?_
      hR := ?_
      hdisj := ?_ }
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact P.hmem e h1
    · exact Q.hmem e h2
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · intro heq
      have hz := congrArg P3.z heq
      have := hPL e h1; have := hPR e h1; omega
    · intro heq
      have hz := congrArg P3.z heq
      have := hQL e h2; have := hQR e h2; omega
  · intro e1 h1 e2 h2 heq
    rcases Finset.mem_union.mp h1 with h1P | h1Q
    · rcases Finset.mem_union.mp h2 with h2P | h2Q
      · exact P.hL e1 h1P e2 h2P heq
      · exfalso; exact hLz e1 h1P e2 h2Q (by rw [heq])
    · rcases Finset.mem_union.mp h2 with h2P | h2Q
      · exfalso; exact hLz e2 h2P e1 h1Q (by rw [heq])
      · exact Q.hL e1 h1Q e2 h2Q heq
  · intro e1 h1 e2 h2 heq
    rcases Finset.mem_union.mp h1 with h1P | h1Q
    · rcases Finset.mem_union.mp h2 with h2P | h2Q
      · exact P.hR e1 h1P e2 h2P heq
      · exfalso; exact hRz e1 h1P e2 h2Q (by rw [heq])
    · rcases Finset.mem_union.mp h2 with h2P | h2Q
      · exfalso; exact hRz e2 h2P e1 h1Q (by rw [heq])
      · exact Q.hR e1 h1Q e2 h2Q heq
  · intro e1 h1 e2 h2 heq
    rcases Finset.mem_union.mp h1 with h1P | h1Q
    · rcases Finset.mem_union.mp h2 with h2P | h2Q
      · have := hPL e1 h1P; have := hPR e2 h2P
        have hz := congrArg P3.z heq
        omega
      · have := hPL e1 h1P; have := hQR e2 h2Q
        have hz := congrArg P3.z heq
        omega
    · rcases Finset.mem_union.mp h2 with h2P | h2Q
      · have := hQL e1 h1Q; have := hPR e2 h2P
        have hz := congrArg P3.z heq
        omega
      · have := hQL e1 h1Q; have := hQR e2 h2Q
        have hz := congrArg P3.z heq
        omega

/-! ## Layer coordinates and cardinality of lifted edge sets -/

lemma liftEdges_fst_z {E2 : Finset (P2 × P2)} {k l : ℕ} {e : P3 × P3}
    (he : e ∈ liftEdges E2 k l) : e.1.z = k := by
  rw [mem_liftEdges] at he
  rcases he with ⟨x, _, rfl⟩
  rfl

lemma liftEdges_snd_z {E2 : Finset (P2 × P2)} {k l : ℕ} {e : P3 × P3}
    (he : e ∈ liftEdges E2 k l) : e.2.z = l := by
  rw [mem_liftEdges] at he
  rcases he with ⟨x, _, rfl⟩
  rfl

/-- Lifting edges to fixed layers preserves the cardinality. -/
lemma card_liftEdges (E2 : Finset (P2 × P2)) (k l : ℕ) :
    (liftEdges E2 k l).card = E2.card := by
  unfold liftEdges
  apply Finset.card_image_of_injOn
  intro e1 h1 e2 h2 heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hf, hs⟩ := heq
  have h1' : e1.1 = e2.1 := (liftPt_inj hf).1
  have h2' : e1.2 = e2.2 := (liftPt_inj hs).1
  exact Prod.ext h1' h2'

/-- Cardinality of a disjoint union of lifted edge sets over an index set,
with pairwise distinct first layers. -/
lemma card_biUnion_liftEdges {ι : Type*} (E2 : Finset (P2 × P2))
    (K : Finset ι) (f g : ι → ℕ)
    (hf : ∀ i ∈ K, ∀ j ∈ K, f i = f j → i = j) :
    (K.biUnion (fun i => liftEdges E2 (f i) (g i))).card = K.card * E2.card := by
  classical
  rw [Finset.card_biUnion]
  · have hsum : ∑ i ∈ K, (liftEdges E2 (f i) (g i)).card =
        ∑ i ∈ K, E2.card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact card_liftEdges E2 (f i) (g i)
    rw [hsum, Finset.sum_const, smul_eq_mul]
  · intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro e hei hej
    have hzi : e.1.z = f i := liftEdges_fst_z hei
    have hzj : e.1.z = f j := liftEdges_fst_z hej
    exact hij (hf i hi j hj (hzi.symm.trans hzj))

/-! ### Projection lemmas for lifted pair sets -/

@[simp] lemma lift_BMatch_pairSet_E {Y : Finset P2} (hY : IsDivset2 Y) {c : ℕ}
    (M : BMatch Y) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k + l ≤ c)
    (hne : k ≠ l) :
    (lift_BMatch_pairSet hY M hk hl hkl hne).E = liftEdges M.E k l := by
  simp [lift_BMatch_pairSet]

@[simp] lemma lift_BMatchB_outer_pairSet_E {Y : Finset P2} (hY : IsDivset2 Y) {c : ℕ}
    (hc : 0 < c) (M : BMatchB Y) :
    (lift_BMatchB_outer_pairSet hY hc M).E = liftEdges M.E 0 c := by
  simp [lift_BMatchB_outer_pairSet]

@[simp] lemma pairSet_biUnion_sep_E {X : Finset P3} {h : ℕ} {ι : Type*}
    (I : Finset ι) (P : ι → PairSet X)
    (hLsep : ∀ i ∈ I, ∀ e ∈ (P i).E, e.1.z ≤ h)
    (hRsep : ∀ i ∈ I, ∀ e ∈ (P i).E, h < e.2.z)
    (hLz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ e1 ∈ (P i).E, ∀ e2 ∈ (P j).E, e1.1.z ≠ e2.1.z)
    (hRz : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ e1 ∈ (P i).E, ∀ e2 ∈ (P j).E, e1.2.z ≠ e2.2.z) :
    (pairSet_biUnion_sep I P hLsep hRsep hLz hRz).E =
      I.biUnion (fun i => (P i).E) := by
  simp [pairSet_biUnion_sep]

@[simp] lemma pairSet_union_two_sep_E {X : Finset P3} {h : ℕ}
    (P Q : PairSet X)
    (hPL : ∀ e ∈ P.E, e.1.z ≤ h) (hPR : ∀ e ∈ P.E, h < e.2.z)
    (hQL : ∀ e ∈ Q.E, e.1.z ≤ h) (hQR : ∀ e ∈ Q.E, h < e.2.z)
    (hLz : ∀ e1 ∈ P.E, ∀ e2 ∈ Q.E, e1.1.z ≠ e2.1.z)
    (hRz : ∀ e1 ∈ P.E, ∀ e2 ∈ Q.E, e1.2.z ≠ e2.2.z) :
    (pairSet_union_two_sep P Q hPL hPR hQL hQR hLz hRz).E = P.E ∪ Q.E := by
  simp [pairSet_union_two_sep]

/-! ## `thm:oddcylinders` -/

/-- **Theorem `thm:oddcylinders`** (matching bound and margin, Paper 33 v4):
for `X = Y × [0, 2h+1]` with `|X_1| = 3`,
`vm(G(X)) ≥ 2(h+1) β(Y) - 2`. -/
theorem vm_cyl_odd (Y : Finset P2) (hY : IsDivset2 Y) (h : ℕ)
    (hn1 : n1 (cyl Y (2 * h + 1)) = 3) :
    2 * (h + 1) * beta Y - 2 ≤ vm (cyl Y (2 * h + 1)) := by
  classical
  set c := 2 * h + 1 with hcdef
  obtain ⟨M, hM⟩ := exists_beta_matching Y
  obtain ⟨MB, hMB⟩ := exists_betaB_matching Y
  -- interior layer pairs `{k+1, c-(k+1)}`, `0 ≤ k < h`
  let Pint : Fin h → PairSet (cyl Y c) := fun k =>
    lift_BMatch_pairSet hY (c := c) M
      (k := (k : ℕ) + 1) (l := c - ((k : ℕ) + 1))
      (by have := k.isLt; omega)
      (by have := k.isLt; omega)
      (by have := k.isLt; omega)
      (by have := k.isLt; omega)
  have hPintL : ∀ i ∈ (Finset.univ : Finset (Fin h)), ∀ e ∈ (Pint i).E, e.1.z ≤ h := by
    intro i _ e he
    have hz : e.1.z = (i : ℕ) + 1 := by
      exact liftEdges_fst_z (E2 := M.E) (k := (i : ℕ) + 1)
        (l := c - ((i : ℕ) + 1)) (e := e) (by simpa [Pint] using he)
    have := i.isLt
    omega
  have hPintR : ∀ i ∈ (Finset.univ : Finset (Fin h)), ∀ e ∈ (Pint i).E, h < e.2.z := by
    intro i _ e he
    have hz : e.2.z = c - ((i : ℕ) + 1) := by
      exact liftEdges_snd_z (E2 := M.E) (k := (i : ℕ) + 1)
        (l := c - ((i : ℕ) + 1)) (e := e) (by simpa [Pint] using he)
    have := i.isLt
    omega
  have hPintLz : ∀ i ∈ (Finset.univ : Finset (Fin h)),
      ∀ j ∈ (Finset.univ : Finset (Fin h)), i ≠ j →
      ∀ e1 ∈ (Pint i).E, ∀ e2 ∈ (Pint j).E, e1.1.z ≠ e2.1.z := by
    intro i _ j _ hij e1 h1 e2 h2 hz
    have hz1 : e1.1.z = (i : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using h1)
    have hz2 : e2.1.z = (j : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using h2)
    have hval : (i : ℕ) = (j : ℕ) := by omega
    exact hij (Fin.ext hval)
  have hPintRz : ∀ i ∈ (Finset.univ : Finset (Fin h)),
      ∀ j ∈ (Finset.univ : Finset (Fin h)), i ≠ j →
      ∀ e1 ∈ (Pint i).E, ∀ e2 ∈ (Pint j).E, e1.2.z ≠ e2.2.z := by
    intro i _ j _ hij e1 h1 e2 h2 hz
    have hz1 : e1.2.z = c - ((i : ℕ) + 1) := liftEdges_snd_z (by simpa [Pint] using h1)
    have hz2 : e2.2.z = c - ((j : ℕ) + 1) := liftEdges_snd_z (by simpa [Pint] using h2)
    have hval : (i : ℕ) = (j : ℕ) := by omega
    exact hij (Fin.ext hval)
  let IU : PairSet (cyl Y c) :=
    pairSet_biUnion_sep (I := (Finset.univ : Finset (Fin h))) Pint
      hPintL hPintR hPintLz hPintRz
  -- outer layer pair `{0,c}` from `B'(Y)`
  let O : PairSet (cyl Y c) :=
    lift_BMatchB_outer_pairSet hY (c := c) (by omega) MB
  have hOL : ∀ e ∈ O.E, e.1.z ≤ h := by
    intro e he
    have hz : e.1.z = 0 :=
      liftEdges_fst_z (E2 := MB.E) (k := 0) (l := c) (e := e) (by simpa [O] using he)
    omega
  have hOR : ∀ e ∈ O.E, h < e.2.z := by
    intro e he
    have hz : e.2.z = c :=
      liftEdges_snd_z (E2 := MB.E) (k := 0) (l := c) (e := e) (by simpa [O] using he)
    omega
  have hIUL : ∀ e ∈ IU.E, e.1.z ≤ h := by
    intro e he
    rw [show IU.E = (Finset.univ : Finset (Fin h)).biUnion
      (fun i => (Pint i).E) from rfl] at he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, hi, hei⟩
    exact hPintL i hi e hei
  have hIUR : ∀ e ∈ IU.E, h < e.2.z := by
    intro e he
    rw [show IU.E = (Finset.univ : Finset (Fin h)).biUnion
      (fun i => (Pint i).E) from rfl] at he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, hi, hei⟩
    exact hPintR i hi e hei
  have hOI_Lz : ∀ e1 ∈ O.E, ∀ e2 ∈ IU.E, e1.1.z ≠ e2.1.z := by
    intro e1 h1 e2 h2 hz
    have hz1 : e1.1.z = 0 :=
      liftEdges_fst_z (E2 := MB.E) (k := 0) (l := c) (e := e1) (by simpa [O] using h1)
    have hz2 := hIUL e2 h2
    -- `e2.1.z` is at least `1` as it equals `i+1`
    rw [show IU.E = (Finset.univ : Finset (Fin h)).biUnion
      (fun i => (Pint i).E) from rfl] at h2
    rw [Finset.mem_biUnion] at h2
    rcases h2 with ⟨i, _, hi⟩
    have hzi : e2.1.z = (i : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using hi)
    omega
  have hOI_Rz : ∀ e1 ∈ O.E, ∀ e2 ∈ IU.E, e1.2.z ≠ e2.2.z := by
    intro e1 h1 e2 h2 hz
    have hz1 : e1.2.z = c :=
      liftEdges_snd_z (E2 := MB.E) (k := 0) (l := c) (e := e1) (by simpa [O] using h1)
    rw [show IU.E = (Finset.univ : Finset (Fin h)).biUnion
      (fun i => (Pint i).E) from rfl] at h2
    rw [Finset.mem_biUnion] at h2
    rcases h2 with ⟨i, _, hi⟩
    have hzi : e2.2.z = c - ((i : ℕ) + 1) := liftEdges_snd_z (by simpa [Pint] using hi)
    have := i.isLt
    omega
  let Pall : PairSet (cyl Y c) :=
    pairSet_union_two_sep O IU hOL hOR hIUL hIUR hOI_Lz hOI_Rz
  -- cardinalities
  have hOcard : O.E.card = betaB Y := by
    have hEq : O.E = liftEdges MB.E 0 c := rfl
    rw [hEq, card_liftEdges, hMB]
  have hIUcard : IU.E.card = h * beta Y := by
    have hEq : IU.E = (Finset.univ : Finset (Fin h)).biUnion
        (fun i : Fin h => liftEdges M.E ((i : ℕ) + 1) (c - ((i : ℕ) + 1))) := rfl
    rw [hEq, card_biUnion_liftEdges M.E (Finset.univ : Finset (Fin h))
      (fun i : Fin h => (i : ℕ) + 1) (fun i : Fin h => c - ((i : ℕ) + 1)) ?_]
    · simp [hM]
    · intro i _ j _ hij
      have : (i : ℕ) = (j : ℕ) := by omega
      exact Fin.ext this
  have hdisjOI : Disjoint O.E IU.E := by
    rw [Finset.disjoint_left]
    intro e hO hI
    exact hOI_Lz e hO e hI rfl
  have hPallcard : Pall.E.card = betaB Y + h * beta Y := by
    have hEq : Pall.E = O.E ∪ IU.E := rfl
    rw [hEq, Finset.card_union_of_disjoint hdisjOI, hOcard, hIUcard]
  -- induced loopy matching and its size
  obtain ⟨L, hLS, hLScard⟩ := pairSet_loopyMatching Pall
  have hvmmem : L.S.card ≤ vm (cyl Y c) := le_vm L
  have hbeta1 : 1 ≤ beta Y := by
    have := thm_sumgraphmatching Y hY
    omega
  have hbetaBge : beta Y - 1 ≤ betaB Y := by
    have := beta_le_betaB_add_one Y hY
    omega
  have hcardge : (h + 1) * beta Y - 1 ≤ betaB Y + h * beta Y := by
    have hmul : (h + 1) * beta Y = h * beta Y + beta Y := by
      rw [Nat.add_mul, one_mul]
    omega
  have hxpos : 1 ≤ (h + 1) * beta Y := by
    have hpos : 0 < beta Y := by omega
    exact Nat.mul_pos (Nat.succ_pos h) hpos
  have hstep1 : 2 * ((h + 1) * beta Y - 1) ≤ 2 * (betaB Y + h * beta Y) :=
    Nat.mul_le_mul_left 2 hcardge
  have hstep2 : 2 * (h + 1) * beta Y - 2 ≤ 2 * (betaB Y + h * beta Y) := by
    have h2eq : 2 * ((h + 1) * beta Y - 1) = 2 * (h + 1) * beta Y - 2 := by
      have hassoc : 2 * (h + 1) * beta Y = 2 * ((h + 1) * beta Y) := by ring
      omega
    rw [← h2eq]
    exact hstep1
  have hLSval : L.S.card = 2 * (betaB Y + h * beta Y) := by
    rw [hLScard, hPallcard]
  omega

end Cyl

end NumericalSemigroup.Paper33
