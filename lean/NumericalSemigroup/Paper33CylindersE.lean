import NumericalSemigroup.Paper33CylindersD

/-!
# Paper 33, Wave-2 workstream `cylinders`: odd-cylinder margins and even reduction

This module contains:
* the optimal `γ(Y)` matching interface from `FiniteClaims2`;
* the margin lower bound from a matching lower bound `vm ≥ v`;
* the full statement of `thm:oddcylinders` (matching number, exact margin
  lower bound and the two parity cases);
* the reduction `prop:evencylinders`: `vm(G(Y × [0,2h])) ≥ 2h β(Y) - 2 + γ(Y)`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

namespace Cyl

open FiniteClaims2

/-! ## The 2D loopy matching number `γ(Y)` -/

/-- Every `G₂(Y)`-matching has at most `γ(Y)` covered vertices. -/
lemma le_gamma2 {Y : Finset FCP2} (M : LoopyMatching2 Y) : M.S.card ≤ gamma2 Y := by
  classical
  unfold gamma2
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : LoopyMatching2 Y, M.S.card = k) Y.card <
      M.S.card := Nat.lt_of_not_ge hnot
  have hcard : M.S.card ≤ Y.card := Finset.card_le_card (fun u hu => M.hS u hu)
  exact Nat.findGreatest_is_greatest hlt hcard ⟨M, rfl⟩

/-- `γ(Y)` is attained by an explicit 2D loopy matching. -/
lemma exists_gamma2_matching (Y : Finset FCP2) :
    ∃ M : LoopyMatching2 Y, M.S.card = gamma2 Y := by
  classical
  unfold gamma2
  have hP0 : (fun k => ∃ M : LoopyMatching2 Y, M.S.card = k) 0 :=
    ⟨{ S := ∅
       partner := fun _ => (0, 0)
       hS := by simp
       hpartner := by simp
       hinvol := by simp
       hsum := by simp }, by simp⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : LoopyMatching2 Y, M.S.card = k)
    (Nat.zero_le Y.card) hP0

/-! ## Margin from a matching lower bound when `|X₁| = 3` -/

/-- If `X` is a divset with `|X₁| = 3` and `v ≤ vm(G(X))`, then
`M(X) ≥ 4v - 2(|X| - 4)`. -/
lemma margin_ge_of_vm {X : Finset P3} (hX : IsDivset X) (hn1 : n1 X = 3)
    {v : ℕ} (hv : v ≤ vm X) :
    4 * (v : ℤ) - 2 * ((X.card : ℤ) - 4) ≤ margin X := by
  unfold margin
  rw [hn1]
  have hpart := card_degree_partition hX
  have hDcount : Dcount X = X.card - 4 := by omega
  have h4 : 4 ≤ X.card := by omega
  have hDcast : ((Dcount X : ℕ) : ℤ) = (X.card : ℤ) - 4 := by
    rw [hDcount, Nat.cast_sub h4]
    norm_num
  have hvcast : (v : ℤ) ≤ (vm X : ℤ) := by exact_mod_cast hv
  rw [hDcast]
  push_cast
  nlinarith

/-! ## `thm:oddcylinders` with margin -/

/-- **Theorem `thm:oddcylinders`** (Paper 33 v4):
for `X = Y × [0, 2h+1]` with `|X₁| = 3`,
`vm(G(X)) ≥ 2(h+1) β(Y) - 2`,
`M(X) ≥ 4(h+1)(2β(Y) - |Y|)`,
and in particular `M(X) ≥ 8(h+1)` for even `|Y|` and `M(X) ≥ 4(h+1)` for
odd `|Y|`. -/
theorem thm_oddcylinders (Y : Finset P2) (hY : IsDivset2 Y) (h : ℕ)
    (hn1 : n1 (cyl Y (2 * h + 1)) = 3) :
    (2 * (h + 1) * beta Y - 2 ≤ vm (cyl Y (2 * h + 1))) ∧
    ((4 : ℤ) * ((h : ℤ) + 1) * (2 * (beta Y : ℤ) - (Y.card : ℤ)) ≤
      margin (cyl Y (2 * h + 1))) ∧
    (Y.card % 2 = 0 → (8 : ℤ) * ((h : ℤ) + 1) ≤ margin (cyl Y (2 * h + 1))) ∧
    (Y.card % 2 = 1 → (4 : ℤ) * ((h : ℤ) + 1) ≤ margin (cyl Y (2 * h + 1))) := by
  classical
  set c := 2 * h + 1 with hcdef
  set X := cyl Y c with hXdef
  have hvm : 2 * (h + 1) * beta Y - 2 ≤ vm X := vm_cyl_odd Y hY h hn1
  have hX : IsDivset X := isDivset_cyl hY c
  have hm : 4 * ((2 * (h + 1) * beta Y - 2 : ℕ) : ℤ) -
      2 * ((X.card : ℤ) - 4) ≤ margin X := margin_ge_of_vm hX hn1 hvm
  have hβ1 : 1 ≤ beta Y := by
    have := thm_sumgraphmatching Y hY
    omega
  -- cast the natural subtraction and the cylinder cardinality
  have hge2 : 2 ≤ 2 * (h + 1) * beta Y := by
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * (h + 1) * beta Y := Nat.mul_le_mul (by omega) hβ1
  have hcast_v : ((2 * (h + 1) * beta Y - 2 : ℕ) : ℤ) =
      2 * ((h : ℤ) + 1) * (beta Y : ℤ) - 2 := by
    rw [Nat.cast_sub hge2]
    push_cast
    ring
  have hcardX : ((X.card : ℕ) : ℤ) = (Y.card : ℤ) * (2 * ((h : ℤ) + 1)) := by
    have hc := card_cyl Y c
    have hceq : c + 1 = 2 * (h + 1) := by dsimp [c]; omega
    calc ((X.card : ℕ) : ℤ) = ((Y.card * (c + 1) : ℕ) : ℤ) := by
          rw [show X.card = Y.card * (c + 1) from hc]
      _ = (Y.card : ℤ) * ((c + 1 : ℕ) : ℤ) := by push_cast; ring
      _ = (Y.card : ℤ) * (2 * ((h : ℤ) + 1)) := by
          rw [hceq]; push_cast; ring
  have hmain : (4 : ℤ) * ((h : ℤ) + 1) * (2 * (beta Y : ℤ) - (Y.card : ℤ)) ≤
      margin X := by
    have hm2 := hm
    rw [hcast_v, hcardX] at hm2
    have heq : (4 : ℤ) * ((h : ℤ) + 1) * (2 * (beta Y : ℤ) - (Y.card : ℤ)) =
        4 * (2 * ((h : ℤ) + 1) * (beta Y : ℤ) - 2) -
          2 * ((Y.card : ℤ) * (2 * ((h : ℤ) + 1)) - 4) := by ring
    rw [← heq] at hm2
    exact hm2
  refine ⟨hvm, ?_, ?_, ?_⟩
  · show (4 : ℤ) * ((h : ℤ) + 1) * (2 * (beta Y : ℤ) - (Y.card : ℤ)) ≤ margin X
    exact hmain
  · intro hpar
    have hnat : Y.card = 2 * (Y.card / 2) := by
      have hdiv := Nat.div_add_mod Y.card 2
      have hmod := Nat.mod_lt Y.card (by norm_num : 0 < 2)
      omega
    have hn2 : (Y.card : ℤ) = 2 * ((Y.card / 2 : ℕ) : ℤ) := by exact_mod_cast hnat
    have hbZ : ((Y.card / 2 : ℕ) : ℤ) + 1 ≤ (beta Y : ℤ) := by
      have hb := thm_sumgraphmatching Y hY
      exact_mod_cast hb
    have hdiff : (2 : ℤ) ≤ 2 * (beta Y : ℤ) - (Y.card : ℤ) := by nlinarith
    have hh0 : (0 : ℤ) ≤ (h : ℤ) + 1 := by positivity
    show (8 : ℤ) * ((h : ℤ) + 1) ≤ margin (cyl Y (2 * h + 1))
    change (8 : ℤ) * ((h : ℤ) + 1) ≤ margin X
    nlinarith [hmain, hdiff, hh0]
  · intro hpar
    have hnat : Y.card = 2 * (Y.card / 2) + 1 := by
      have hdiv := Nat.div_add_mod Y.card 2
      have hmod := Nat.mod_lt Y.card (by norm_num : 0 < 2)
      omega
    have hn2 : (Y.card : ℤ) = 2 * ((Y.card / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hnat
    have hbZ : ((Y.card / 2 : ℕ) : ℤ) + 1 ≤ (beta Y : ℤ) := by
      have hb := thm_sumgraphmatching Y hY
      exact_mod_cast hb
    have hdiff : (1 : ℤ) ≤ 2 * (beta Y : ℤ) - (Y.card : ℤ) := by nlinarith
    have hh0 : (0 : ℤ) ≤ (h : ℤ) + 1 := by positivity
    show (4 : ℤ) * ((h : ℤ) + 1) ≤ margin (cyl Y (2 * h + 1))
    change (4 : ℤ) * ((h : ℤ) + 1) ≤ margin X
    nlinarith [hmain, hdiff, hh0]

/-! ## Even-cylinder reduction `prop:evencylinders` -/

/-- **Proposition `prop:evencylinders` (reduction)**:
for `X = Y × [0, 2h]` with `h ≥ 1`,
`vm(G(X)) ≥ 2h β(Y) - 2 + γ(Y)`. -/
theorem vm_cyl_even_reduction (Y : Finset P2) (hY : IsDivset2 Y) (h : ℕ) (hh : 1 ≤ h) :
    2 * h * beta Y - 2 + gamma2 Y ≤ vm (cyl Y (2 * h)) := by
  classical
  set c := 2 * h with hcdef
  obtain ⟨M, hM⟩ := exists_beta_matching Y
  obtain ⟨MB, hMB⟩ := exists_betaB_matching Y
  -- interior layer pairs `{k+1, c-(k+1)}`, `0 ≤ k < h-1`
  let Pint : Fin (h - 1) → PairSet (cyl Y c) := fun k =>
    let hklt : (k : ℕ) + 1 < h := by have := k.isLt; omega
    lift_BMatch_pairSet hY (c := c) M
      (k := (k : ℕ) + 1) (l := c - ((k : ℕ) + 1))
      (by omega) (by omega) (by omega) (by omega)
  have hPintL : ∀ i ∈ (Finset.univ : Finset (Fin (h - 1))),
      ∀ e ∈ (Pint i).E, e.1.z ≤ h := by
    intro i _ e he
    have hz : e.1.z = (i : ℕ) + 1 :=
      liftEdges_fst_z (by simpa [Pint] using he)
    have := i.isLt
    omega
  have hPintR : ∀ i ∈ (Finset.univ : Finset (Fin (h - 1))),
      ∀ e ∈ (Pint i).E, h < e.2.z := by
    intro i _ e he
    have hz : e.2.z = c - ((i : ℕ) + 1) :=
      liftEdges_snd_z (by simpa [Pint] using he)
    have := i.isLt
    omega
  have hPintLz : ∀ i ∈ (Finset.univ : Finset (Fin (h - 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (h - 1))), i ≠ j →
      ∀ e1 ∈ (Pint i).E, ∀ e2 ∈ (Pint j).E, e1.1.z ≠ e2.1.z := by
    intro i _ j _ hij e1 h1 e2 h2 hz
    have hz1 : e1.1.z = (i : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using h1)
    have hz2 : e2.1.z = (j : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using h2)
    have hval : (i : ℕ) = (j : ℕ) := by omega
    exact hij (Fin.ext hval)
  have hPintRz : ∀ i ∈ (Finset.univ : Finset (Fin (h - 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (h - 1))), i ≠ j →
      ∀ e1 ∈ (Pint i).E, ∀ e2 ∈ (Pint j).E, e1.2.z ≠ e2.2.z := by
    intro i _ j _ hij e1 h1 e2 h2 hz
    have hz1 : e1.2.z = c - ((i : ℕ) + 1) := liftEdges_snd_z (by simpa [Pint] using h1)
    have hz2 : e2.2.z = c - ((j : ℕ) + 1) := liftEdges_snd_z (by simpa [Pint] using h2)
    have hval : (i : ℕ) = (j : ℕ) := by omega
    exact hij (Fin.ext hval)
  let IU : PairSet (cyl Y c) :=
    pairSet_biUnion_sep (I := (Finset.univ : Finset (Fin (h - 1)))) Pint
      hPintL hPintR hPintLz hPintRz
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
    rw [show IU.E = (Finset.univ : Finset (Fin (h - 1))).biUnion
      (fun i => (Pint i).E) from rfl] at he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, hi, hei⟩
    exact hPintL i hi e hei
  have hIUR : ∀ e ∈ IU.E, h < e.2.z := by
    intro e he
    rw [show IU.E = (Finset.univ : Finset (Fin (h - 1))).biUnion
      (fun i => (Pint i).E) from rfl] at he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, hi, hei⟩
    exact hPintR i hi e hei
  have hOI_Lz : ∀ e1 ∈ O.E, ∀ e2 ∈ IU.E, e1.1.z ≠ e2.1.z := by
    intro e1 h1 e2 h2 hz
    have hz1 : e1.1.z = 0 :=
      liftEdges_fst_z (E2 := MB.E) (k := 0) (l := c) (e := e1) (by simpa [O] using h1)
    rw [show IU.E = (Finset.univ : Finset (Fin (h - 1))).biUnion
      (fun i => (Pint i).E) from rfl] at h2
    rw [Finset.mem_biUnion] at h2
    rcases h2 with ⟨i, _, hi⟩
    have hzi : e2.1.z = (i : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using hi)
    omega
  have hOI_Rz : ∀ e1 ∈ O.E, ∀ e2 ∈ IU.E, e1.2.z ≠ e2.2.z := by
    intro e1 h1 e2 h2 hz
    have hz1 : e1.2.z = c :=
      liftEdges_snd_z (E2 := MB.E) (k := 0) (l := c) (e := e1) (by simpa [O] using h1)
    rw [show IU.E = (Finset.univ : Finset (Fin (h - 1))).biUnion
      (fun i => (Pint i).E) from rfl] at h2
    rw [Finset.mem_biUnion] at h2
    rcases h2 with ⟨i, _, hi⟩
    have hzi : e2.2.z = c - ((i : ℕ) + 1) := liftEdges_snd_z (by simpa [Pint] using hi)
    have := i.isLt
    omega
  let Pall : PairSet (cyl Y c) :=
    pairSet_union_two_sep O IU hOL hOR hIUL hIUR hOI_Lz hOI_Rz
  -- cardinality of the pair collection
  have hOcard : O.E.card = betaB Y := by
    have hEq : O.E = liftEdges MB.E 0 c := rfl
    rw [hEq, card_liftEdges, hMB]
  have hIUcard : IU.E.card = (h - 1) * beta Y := by
    have hEq : IU.E = (Finset.univ : Finset (Fin (h - 1))).biUnion
        (fun i : Fin (h - 1) => liftEdges M.E ((i : ℕ) + 1) (c - ((i : ℕ) + 1))) := rfl
    rw [hEq, card_biUnion_liftEdges M.E (Finset.univ : Finset (Fin (h - 1)))
      (fun i : Fin (h - 1) => (i : ℕ) + 1) (fun i : Fin (h - 1) => c - ((i : ℕ) + 1)) ?_]
    · simp [hM]
    · intro i _ j _ hij
      have : (i : ℕ) = (j : ℕ) := by omega
      exact Fin.ext this
  have hdisjOI : Disjoint O.E IU.E := by
    rw [Finset.disjoint_left]
    intro e hO hI
    exact hOI_Lz e hO e hI rfl
  have hPallcard : Pall.E.card = betaB Y + (h - 1) * beta Y := by
    have hEq : Pall.E = O.E ∪ IU.E := by simp [Pall]
    rw [hEq, Finset.card_union_of_disjoint hdisjOI, hOcard, hIUcard]
  -- separation of pair endpoints from the middle layer `z = h`
  have hPallL : ∀ e ∈ Pall.E, e.1.z < h := by
    intro e he
    have hEq : Pall.E = O.E ∪ IU.E := by simp [Pall]
    rw [hEq] at he
    rcases Finset.mem_union.mp he with hO | hI
    · have hz : e.1.z = 0 :=
        liftEdges_fst_z (E2 := MB.E) (k := 0) (l := c) (e := e) (by simpa [O] using hO)
      omega
    · rw [show IU.E = (Finset.univ : Finset (Fin (h - 1))).biUnion
        (fun i => (Pint i).E) from rfl] at hI
      rw [Finset.mem_biUnion] at hI
      rcases hI with ⟨i, _, hi⟩
      have hz : e.1.z = (i : ℕ) + 1 := liftEdges_fst_z (by simpa [Pint] using hi)
      have := i.isLt
      omega
  have hPallR : ∀ e ∈ Pall.E, h < e.2.z := by
    intro e he
    have hEq : Pall.E = O.E ∪ IU.E := by simp [Pall]
    rw [hEq] at he
    rcases Finset.mem_union.mp he with hO | hI
    · exact hOR e hO
    · exact hIUR e hI
  -- induced loopy matching on the pair layers
  obtain ⟨Lpairs, hLS, hLScard⟩ := pairSet_loopyMatching Pall
  -- middle layer matching from `γ(Y)`
  obtain ⟨Mγ, hMγ⟩ := exists_gamma2_matching Y
  obtain ⟨Lmid, hLmidS, hLmidcard⟩ :=
    lift_middleLayer hY (c := c) Mγ (k := h) (by omega) (by dsimp [c]; omega)
  have hLmid_z : ∀ u ∈ Lmid.S, u.z = h := by
    intro u hu
    rw [hLmidS] at hu
    rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
    rfl
  have hdisjLM : Disjoint Lpairs.S Lmid.S := by
    rw [Finset.disjoint_left]
    intro u huP huM
    have hzM : u.z = h := hLmid_z u huM
    rw [hLS] at huP
    rcases Finset.mem_union.mp huP with huL | huR
    · rcases Finset.mem_image.mp huL with ⟨e, he, rfl⟩
      have hlt := hPallL e he
      omega
    · rcases Finset.mem_image.mp huR with ⟨e, he, rfl⟩
      have hgt := hPallR e he
      omega
  obtain ⟨L, hLunion, hLcard⟩ := loopyMatching_union Lpairs Lmid hdisjLM
  have hvmL : L.S.card ≤ vm (cyl Y c) := le_vm L
  have hLSval : L.S.card = 2 * (betaB Y + (h - 1) * beta Y) + gamma2 Y := by
    rw [hLcard, hLScard, hLmidcard, hMγ, hPallcard]
  rw [hLSval] at hvmL
  -- arithmetic: `β - 1 ≤ β'` and `(h-1)β + β = hβ`
  have hbeta1 : 1 ≤ beta Y := by
    have := thm_sumgraphmatching Y hY
    omega
  have hbetaBge : beta Y - 1 ≤ betaB Y := by
    have := beta_le_betaB_add_one Y hY
    omega
  have hmul : (h - 1) * beta Y + beta Y = h * beta Y := by
    calc (h - 1) * beta Y + beta Y = (h - 1) * beta Y + 1 * beta Y := by
          rw [one_mul]
      _ = ((h - 1) + 1) * beta Y := by rw [Nat.add_mul]
      _ = h * beta Y := by rw [Nat.sub_add_cancel hh]
  have hcardge : h * beta Y - 1 ≤ betaB Y + (h - 1) * beta Y := by
    omega
  have hstep : 2 * (h * beta Y - 1) + gamma2 Y ≤
      2 * (betaB Y + (h - 1) * beta Y) + gamma2 Y := by
    have := Nat.mul_le_mul_left 2 hcardge
    omega
  have hpos : 1 ≤ h * beta Y := by
    have : 0 < beta Y := by omega
    exact Nat.mul_pos (by omega) this
  have h2eq : 2 * (h * beta Y - 1) = 2 * h * beta Y - 2 := by
    have hassoc : 2 * h * beta Y = 2 * (h * beta Y) := by ring
    omega
  calc 2 * h * beta Y - 2 + gamma2 Y
      = 2 * (h * beta Y - 1) + gamma2 Y := by omega
    _ ≤ 2 * (betaB Y + (h - 1) * beta Y) + gamma2 Y := hstep
    _ ≤ vm (cyl Y c) := hvmL

end Cyl

end NumericalSemigroup.Paper33
