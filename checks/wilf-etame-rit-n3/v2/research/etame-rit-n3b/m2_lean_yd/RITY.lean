import Mathlib

/-!
# Formalization of analytic results for Residue-Injection Tameness (RIT)

This file contains kernel-checked Lean 4 proofs (no `sorry`, no `native_decide`) of:

* `cycle_boundary_ineq`: the cycle-boundary / carry inequality
  `gcd(m, a·α) ≤ #{u ∈ X : u+α ∉ X}` for any finite `X ⊂ ℤ³` and injective
  linear map `u ↦ a·u mod m` on `X` (Proposition 10 of the RIT report).
* `degree_bounded_matching_card`: the degree-bounded matching lemma for a finite
  simple graph with `Δ ≤ c` and no isolated vertices.
* `c_le_3_RIT` and `c_le_3_margin_nonneg`: injection-free RIT for three-variable
  divsets with `|X_1| = 3` and at most 3 maximal monomials (m3 Theorem 1).
* `bookP_card`, `bookP_injective`, `bookP_isDivset`, `bookP_n1`, `bookP_Dcount`,
  `bookP_corners`: the triangular book family `B_r` has size `r²`, is a divset,
  has `3` degree-one points, `r²-4` higher points, `2r-1` maximal monomials for
  `r ≥ 2`, and admits the injection `1·i + r·j + (r+1)·k mod r²`.

The file uses three concrete point types: `PtZ = ℤ³` for the cycle-boundary
statement, and `P3 = ℕ³` for divsets, loopy graphs, matchings and the book family.
-/

set_option linter.all false

noncomputable section

abbrev PtZ := ℤ × ℤ × ℤ

def linZ (a u : PtZ) : ℤ := a.1 * u.1 + a.2.1 * u.2.1 + a.2.2 * u.2.2

def shiftZ (u α : PtZ) : PtZ := (u.1 + α.1, u.2.1 + α.2.1, u.2.2 + α.2.2)

def smulPt (k : ℕ) (u : PtZ) : PtZ := (k * u.1, k * u.2.1, k * u.2.2)

lemma linZ_shift (a u α : PtZ) : linZ a (shiftZ u α) = linZ a u + linZ a α := by
  unfold linZ shiftZ; ring

lemma shift_add_smulPt (u α : PtZ) (k : ℕ) :
    shiftZ (u + smulPt k α) α = u + smulPt (k+1) α := by
  unfold shiftZ smulPt
  ext <;> simp <;> ring

lemma smulPt_eq_zero_iff {α : PtZ} {L : ℕ} (hL : 0 < L) :
    smulPt L α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have h1 : (L : ℤ) * α.1 = 0 := congrArg Prod.fst h
    have h2 : (L : ℤ) * α.2.1 = 0 := congrArg (fun p => p.2.1) h
    have h3 : (L : ℤ) * α.2.2 = 0 := congrArg (fun p => p.2.2) h
    have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
    ext
    · exact (mul_eq_zero.mp h1).resolve_left hL0
    · exact (mul_eq_zero.mp h2).resolve_left hL0
    · exact (mul_eq_zero.mp h3).resolve_left hL0
  · intro h; simp [h, smulPt]

lemma addOrderOf_intCast_zmod (d : ℤ) {m : ℕ} (hm : 0 < m) :
    addOrderOf (d : ZMod m) = m / Nat.gcd m d.natAbs := by
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  have h1 : (d : ZMod m) = d • (1 : ZMod m) := by
    rw [zsmul_eq_mul, mul_one]
  rw [h1, addOrderOf_zsmul, ZMod.addOrderOf_one, Nat.gcd_comm]

def phiEquiv (m : ℕ) (hm : 0 < m) (X : Finset PtZ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => (linZ a u : ZMod m)) (X : Set PtZ)) :
    X ≃ ZMod m := by
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  let f : X → ZMod m := fun u => (linZ a u.val : ZMod m)
  have hf : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (hinj (by simp) (by simp) huv)
  have hcard' : Fintype.card X = Fintype.card (ZMod m) := by
    rw [Fintype.card_coe, hcard, ZMod.card]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard'⟩)

lemma phiEquiv_apply (m : ℕ) (hm : 0 < m) (X : Finset PtZ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => (linZ a u : ZMod m)) (X : Set PtZ)) (u : X) :
    (phiEquiv m hm X hcard a hinj) u = (linZ a u.val : ZMod m) := rfl

lemma cycle_boundary_ineq
    (m : ℕ) (hm : 0 < m)
    (X : Finset PtZ) (hcard : X.card = m)
    (a α : PtZ) (hα : α ≠ 0)
    (hinj : Set.InjOn (fun u => (linZ a u : ZMod m)) (X : Set PtZ)) :
    Nat.gcd m (linZ a α).natAbs ≤
      (X.filter (fun u => shiftZ u α ∉ X)).card := by
  classical
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  let e : X ≃ ZMod m := phiEquiv m hm X hcard a hinj
  let d : ℤ := linZ a α
  let g : ℕ := Nat.gcd m d.natAbs
  let H : AddSubgroup (ZMod m) := AddSubgroup.zmultiples (d : ZMod m)
  let L : ℕ := addOrderOf (d : ZMod m)
  have hL_pos : 0 < L := addOrderOf_pos _
  have hL_eq : L = m / g := addOrderOf_intCast_zmod d hm
  let q : ZMod m → ZMod m ⧸ H := fun x => QuotientAddGroup.mk (s := H) x
  let D : Finset PtZ := X.filter (fun u => shiftZ u α ∉ X)
  have hmemH : ∀ k : ℕ, k • (d : ZMod m) ∈ H := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [succ_nsmul]
        exact H.add_mem ih (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
  have hhit : ∀ x : ZMod m, ∃ u : X, u.val ∈ D ∧ q (e u) = q x := by
    intro x
    by_contra hcon
    push Not at hcon
    have hqfun : ∀ k : ℕ, q (e (e.symm (x + k • (d : ZMod m)))) = q x := by
      intro k
      rw [e.apply_symm_apply]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have : (x + k • (d : ZMod m)) - x = k • (d : ZMod m) := by abel
      rw [this]
      exact hmemH k
    have hgood : ∀ k : ℕ, shiftZ (e.symm (x + k • (d : ZMod m))).val α ∈ X := by
      intro k
      by_contra hnot
      have hmemD : (e.symm (x + k • (d : ZMod m))).val ∈ D := by
        simp only [D, Finset.mem_filter]
        exact ⟨(e.symm (x + k • (d : ZMod m))).property, hnot⟩
      exact hcon (e.symm (x + k • (d : ZMod m))) hmemD (hqfun k)
    have hind : ∀ k : ℕ, (e.symm (x + k • (d : ZMod m))).val =
        (e.symm x).val + smulPt k α := by
      intro k
      induction k with
      | zero =>
          simp [smulPt]
      | succ k ih =>
          have hgk := hgood k
          set u : X := e.symm (x + k • (d : ZMod m)) with hu_def
          have hwmem : shiftZ u.val α ∈ X := hgk
          have heq : e ⟨shiftZ u.val α, hwmem⟩ = x + (k+1) • (d : ZMod m) := by
            rw [phiEquiv_apply]
            have hlin : (linZ a (shiftZ u.val α) : ZMod m) =
                (linZ a u.val : ZMod m) + (d : ZMod m) := by
              rw [linZ_shift]; unfold d; push_cast; ring
            rw [hlin, ← phiEquiv_apply m hm X hcard a hinj u]
            have : e u = x + k • (d : ZMod m) := by
              rw [hu_def, e.apply_symm_apply]
            rw [this, succ_nsmul]
            abel
          have hsym : (e.symm (x + (k+1) • (d : ZMod m))).val = shiftZ u.val α := by
            have := congrArg Subtype.val (e.symm_apply_eq.mpr heq.symm)
            exact this
          rw [hsym, ih]
          exact shift_add_smulPt (e.symm x).val α k
    have hLd : L • (d : ZMod m) = 0 := addOrderOf_nsmul_eq_zero (d : ZMod m)
    have hLval := hind L
    rw [hLd, add_zero] at hLval
    have hsm : smulPt L α = 0 := by
      have h' : (e.symm x).val + smulPt L α = (e.symm x).val := hLval.symm
      have h'' : (e.symm x).val + smulPt L α = (e.symm x).val + 0 := by simpa using h'
      exact add_left_cancel h''
    have hα0 : α = 0 := (smulPt_eq_zero_iff hL_pos).mp hsm
    exact hα hα0
  let D' : Finset (ZMod m) := D.image (fun u => if h : u ∈ X then e ⟨u, h⟩ else 0)
  have hD'card : D'.card = D.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    simp only [Finset.mem_coe, D, Finset.mem_filter] at hu hv
    have huX : u ∈ X := hu.1
    have hvX : v ∈ X := hv.1
    simp [huX, hvX] at huv
    exact huv
  have hsurj : D'.image q = (Finset.univ : Finset (ZMod m ⧸ H)) := by
    ext y
    constructor
    · intro hy; simp
    · intro hy
      obtain ⟨x, rfl⟩ : ∃ x : ZMod m, q x = y := by
        induction y using Quotient.inductionOn with
        | h x => exact ⟨x, rfl⟩
      obtain ⟨u, huD, hqu⟩ := hhit x
      refine Finset.mem_image.mpr ⟨e u, ?_, hqu⟩
      refine Finset.mem_image.mpr ⟨u.val, huD, ?_⟩
      have huX : u.val ∈ X := (Finset.mem_filter.mp huD).1
      have hsub : (⟨u.val, huX⟩ : X) = u := Subtype.ext rfl
      simpa [huX, hsub]
  have hcardquot : Nat.card (ZMod m ⧸ H) ≤ D.card := by
    have h1 : Nat.card (ZMod m ⧸ H) = (Finset.univ : Finset (ZMod m ⧸ H)).card := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    rw [h1, ← hsurj]
    exact (Finset.card_image_le).trans (le_of_eq hD'card)
  have hindex : H.index = Nat.card (ZMod m ⧸ H) := AddSubgroup.index_eq_card H
  have hHcard : Nat.card H = L := Nat.card_zmultiples (d : ZMod m)
  have hmul : H.index * L = m := by
    rw [← hHcard, AddSubgroup.index_mul_card H]
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hindex_eq : H.index = g := by
    have hgL : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m d.natAbs)
    rw [hL_eq] at hmul
    have h2 : H.index * (m / g) = g * (m / g) := by rw [hmul, hgL]
    exact Nat.mul_right_cancel (by rw [← hL_eq]; exact hL_pos) h2
  change g ≤ D.card
  rw [← hindex_eq, hindex]
  exact hcardquot
structure P3 where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq, Inhabited

@[ext] lemma P3.ext' {u v : P3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

def pzero : P3 := ⟨0, 0, 0⟩

def padd (u v : P3) : P3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def psub (u v : P3) : P3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def psmul (k : ℕ) (u : P3) : P3 := ⟨k * u.x, k * u.y, k * u.z⟩
def ple (u v : P3) : Prop := u.x ≤ v.x ∧ u.y ≤ v.y ∧ u.z ≤ v.z

@[simp] lemma padd_x (u v : P3) : (padd u v).x = u.x + v.x := rfl
@[simp] lemma padd_y (u v : P3) : (padd u v).y = u.y + v.y := rfl
@[simp] lemma padd_z (u v : P3) : (padd u v).z = u.z + v.z := rfl
@[simp] lemma psub_x (u v : P3) : (psub u v).x = u.x - v.x := rfl
@[simp] lemma psub_y (u v : P3) : (psub u v).y = u.y - v.y := rfl
@[simp] lemma psub_z (u v : P3) : (psub u v).z = u.z - v.z := rfl

lemma padd_comm (u v : P3) : padd u v = padd v u := by
  apply P3.ext' <;> simp <;> omega

lemma padd_zero_left (u : P3) : padd pzero u = u := by
  apply P3.ext' <;> simp [padd, pzero]

lemma padd_psub {u w : P3} (h : ple u w) : padd u (psub w u) = w := by
  apply P3.ext' <;> simp <;> unfold ple at h <;> omega

lemma psub_le_right {u w : P3} (h : ple u w) : ple (psub w u) w := by
  simp only [psub_x, psub_y, psub_z, ple] at h ⊢; omega

lemma psub_eq_zero {u w : P3} (h : ple u w) : psub w u = pzero ↔ w = u := by
  constructor
  · intro hz
    unfold psub pzero at hz
    have h1 : w.x - u.x = 0 := by simpa using congrArg P3.x hz
    have h2 : w.y - u.y = 0 := by simpa using congrArg P3.y hz
    have h3 : w.z - u.z = 0 := by simpa using congrArg P3.z hz
    apply P3.ext' <;> (unfold ple at h; omega)
  · rintro rfl; apply P3.ext' <;> simp [psub, pzero]

def IsDivset (X : Finset P3) : Prop :=
  pzero ∈ X ∧ ∀ u ∈ X, ∀ v : P3, ple v u → v ∈ X

def IsMaxIn (X : Finset P3) (u : P3) : Prop :=
  u ∈ X ∧ u ≠ pzero ∧ ∀ v ∈ X, ple u v → v = u

noncomputable def corners (X : Finset P3) : Finset P3 := by
  classical
  exact X.filter (fun u => u ≠ pzero ∧ ∀ v ∈ X, ple u v → v = u)

lemma mem_corners {X : Finset P3} {u : P3} :
    u ∈ corners X ↔ u ∈ X ∧ u ≠ pzero ∧ ∀ v ∈ X, ple u v → v = u := by
  classical
  simp [corners]

def isVertex (X : Finset P3) (u : P3) : Prop :=
  u ∈ X ∧ u ≠ pzero ∧ ∃ v ∈ X, v ≠ pzero ∧ padd u v ∈ X

lemma vertex_iff_not_max {X : Finset P3} (hX : IsDivset X) {u : P3}
    (hu : u ∈ X) (hu0 : u ≠ pzero) : isVertex X u ↔ ¬ (u ∈ corners X) := by
  constructor
  · intro hv hc
    rw [mem_corners] at hc
    rcases hv with ⟨_, _, v, hvX, hv0, hsum⟩
    have hle : ple u (padd u v) := by
      simp [ple, padd]
    have heq := hc.2.2 (padd u v) hsum hle
    have h1 : u.x + v.x = u.x := by simpa using congrArg P3.x heq
    have h2 : u.y + v.y = u.y := by simpa using congrArg P3.y heq
    have h3 : u.z + v.z = u.z := by simpa using congrArg P3.z heq
    have hvx : v.x = 0 := by omega
    have hvy : v.y = 0 := by omega
    have hvz : v.z = 0 := by omega
    apply hv0
    apply P3.ext' <;> simp [pzero] <;> omega
  · intro hnot
    rw [mem_corners] at hnot
    have hnotmax : ¬ (u ≠ pzero ∧ ∀ v ∈ X, ple u v → v = u) := by
      intro h; exact hnot ⟨hu, h⟩
    have hex : ∃ v ∈ X, ple u v ∧ v ≠ u := by
      by_contra h
      apply hnotmax
      constructor
      · exact hu0
      · intro v hvX hle
        by_contra hne
        exact h ⟨v, hvX, hle, hne⟩
    obtain ⟨v, hvX, hle, hne⟩ := hex
    have hwle : ple (psub v u) v := psub_le_right hle
    have hwX : psub v u ∈ X := hX.2 v hvX (psub v u) hwle
    have hw0 : psub v u ≠ pzero := by
      intro hz
      exact hne ((psub_eq_zero hle).mp hz)
    have hsum : padd u (psub v u) ∈ X := by rw [padd_psub hle]; exact hvX
    exact ⟨hu, hu0, psub v u, hwX, hw0, hsum⟩

noncomputable def verts (X : Finset P3) : Finset P3 := by
  classical
  exact X.filter (fun u => isVertex X u)

lemma mem_verts {X : Finset P3} {u : P3} : u ∈ verts X ↔ isVertex X u := by
  classical
  unfold verts
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma verts_card_add {X : Finset P3} (hX : IsDivset X) :
    (verts X).card + 1 + (corners X).card = X.card := by
  classical
  have hcover : verts X ∪ ({pzero} : Finset P3) ∪ corners X = X := by
    apply Finset.Subset.antisymm
    · intro u hu
      simp only [Finset.mem_union, Finset.mem_singleton, mem_verts, mem_corners] at hu
      rcases hu with (hv | hz) | hc
      · exact hv.1
      · subst hz; exact hX.1
      · exact hc.1
    · intro u hu
      by_cases h0 : u = pzero
      · subst h0; simp
      · by_cases hv : isVertex X u
        · simp [mem_verts, hv]
        · have hc : u ∈ corners X := by
            by_contra hc
            exact hv ((vertex_iff_not_max hX hu h0).mpr hc)
          simp [hc]
  have hAB : Disjoint (verts X) ({pzero} : Finset P3) := by
    rw [Finset.disjoint_singleton_right]
    intro h
    rw [mem_verts] at h
    exact h.2.1 rfl
  have hCB : Disjoint (corners X) ({pzero} : Finset P3) := by
    rw [Finset.disjoint_singleton_right]
    intro h
    rw [mem_corners] at h
    exact h.2.1 rfl
  have hAC : Disjoint (verts X) (corners X) := by
    rw [Finset.disjoint_left]
    intro u hu huC
    rw [mem_verts] at hu
    have huC' : u ∈ corners X := huC
    rw [mem_corners] at huC
    exact ((vertex_iff_not_max hX huC.1 huC.2.1).mp hu) huC'
  have hdisj1 : Disjoint (verts X ∪ ({pzero} : Finset P3)) (corners X) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC, hCB.symm⟩
  have hcard1 : (verts X ∪ ({pzero} : Finset P3)).card = (verts X).card + 1 := by
    rw [Finset.card_union_of_disjoint hAB, Finset.card_singleton]
  have hcard2 : (verts X ∪ ({pzero} : Finset P3) ∪ corners X).card =
      (verts X ∪ ({pzero} : Finset P3)).card + (corners X).card :=
    Finset.card_union_of_disjoint hdisj1
  rw [hcover] at hcard2
  omega

structure LoopyMatching (X : Finset P3) where
  S : Finset P3
  partner : P3 → P3
  hS : ∀ u ∈ S, u ∈ X
  hS0 : ∀ u ∈ S, u ≠ pzero
  hpartner : ∀ u ∈ S, partner u ∈ S
  hinvol : ∀ u ∈ S, partner (partner u) = u
  hsum : ∀ u ∈ S, padd u (partner u) ∈ X

lemma LoopyMatching.card_le {X : Finset P3} (M : LoopyMatching X) : M.S.card ≤ X.card :=
  Finset.card_le_card (fun u hu => M.hS u hu)

def emptyMatching (X : Finset P3) : LoopyMatching X where
  S := ∅
  partner := fun _ => pzero
  hS := by simp
  hS0 := by simp
  hpartner := by simp
  hinvol := by simp
  hsum := by simp

noncomputable def vm (X : Finset P3) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : LoopyMatching X, M.S.card = k) X.card

lemma le_vm {X : Finset P3} (M : LoopyMatching X) : M.S.card ≤ vm X := by
  classical
  unfold vm
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : LoopyMatching X, M.S.card = k) X.card < M.S.card :=
    Nat.lt_of_not_ge hnot
  have hle : M.S.card ≤ X.card := M.card_le
  exact Nat.findGreatest_is_greatest hlt hle ⟨M, rfl⟩

lemma exists_vm_matching (X : Finset P3) :
    ∃ M : LoopyMatching X, M.S.card = vm X := by
  classical
  unfold vm
  have hP0 : (fun k => ∃ M : LoopyMatching X, M.S.card = k) 0 :=
    ⟨emptyMatching X, by simp [emptyMatching]⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : LoopyMatching X, M.S.card = k) (Nat.zero_le X.card) hP0

lemma vm_le_of_forall {X : Finset P3} {K : ℕ} (h : ∀ M : LoopyMatching X, M.S.card ≤ K) :
    vm X ≤ K := by
  obtain ⟨M, hM⟩ := exists_vm_matching X
  rw [← hM]
  exact h M

noncomputable def n1 (X : Finset P3) : ℕ := by
  classical
  exact (X.filter (fun u => u.x + u.y + u.z = 1)).card

noncomputable def Dcount (X : Finset P3) : ℕ := by
  classical
  exact (X.filter (fun u => 2 ≤ u.x + u.y + u.z)).card

def margin (X : Finset P3) : ℤ :=
  ((n1 X + 1 : ℤ) * (vm X : ℤ) - 2 * (Dcount X : ℤ))

lemma pdeg_lt_of_ple_ne {a b : P3} (h : ple a b) (hne : a ≠ b) :
    a.x + a.y + a.z < b.x + b.y + b.z := by
  unfold ple at h
  by_contra hnot
  have hle : b.x + b.y + b.z ≤ a.x + a.y + a.z := Nat.le_of_not_lt hnot
  have hx : a.x = b.x := by omega
  have hy : a.y = b.y := by omega
  have hz : a.z = b.z := by omega
  exact hne (P3.ext' hx hy hz)

lemma exists_corner_ge {X : Finset P3} (hX : IsDivset X) {u : P3}
    (hu : u ∈ X) (hu0 : u ≠ pzero) : ∃ w ∈ corners X, ple u w := by
  classical
  let A : Finset P3 := X.filter (fun w => ple u w)
  have hA : A.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, by simp [ple]⟩⟩
  let deg : P3 → ℕ := fun w => w.x + w.y + w.z
  obtain ⟨w, hwA, hmax⟩ := Finset.exists_max_image A deg hA
  have hwX : w ∈ X := (Finset.mem_filter.mp hwA).1
  have huw : ple u w := (Finset.mem_filter.mp hwA).2
  have hw0 : w ≠ pzero := by
    intro hz
    have huw' := huw
    rw [hz] at huw'
    simp only [ple, pzero] at huw'
    apply hu0
    apply P3.ext' <;> simp [pzero] <;> omega
  have hwmax : w ∈ corners X := by
    rw [mem_corners]
    refine ⟨hwX, hw0, ?_⟩
    intro v hvX hwv
    by_contra hne
    have huv : ple u v := by
      unfold ple at huw hwv ⊢; omega
    have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hvX, huv⟩
    have hlt := pdeg_lt_of_ple_ne hwv (fun h => hne h.symm)
    have hle := hmax v hvA
    unfold deg at hle
    omega
  exact ⟨w, hwmax, huw⟩

def HEdge (X : Finset P3) (u v : P3) : Prop :=
  u ∈ verts X ∧ v ∈ verts X ∧ u ≠ v ∧ padd u v ∈ corners X

lemma HEdge_symm {X : Finset P3} {u v : P3} (h : HEdge X u v) : HEdge X v u := by
  rcases h with ⟨hu, hv, hne, hc⟩
  exact ⟨hv, hu, hne.symm, by rwa [padd_comm]⟩

lemma HEdge_irrefl {X : Finset P3} (u : P3) : ¬ HEdge X u u := by
  intro h; exact h.2.2.1 rfl

lemma exists_HEdge_of_unlooped {X : Finset P3} (hX : IsDivset X) {u : P3}
    (hu : u ∈ verts X) (hloop : padd u u ∉ X) : ∃ v, HEdge X u v := by
  have huX : u ∈ X := (mem_verts.mp hu).1
  have hu0 : u ≠ pzero := (mem_verts.mp hu).2.1
  have hnotc : u ∉ corners X := by
    intro hc
    have hv := mem_verts.mp hu
    exact ((vertex_iff_not_max hX huX hu0).mp hv) hc
  obtain ⟨w, hwC, huw⟩ := exists_corner_ge hX huX hu0
  have hwu : w ≠ u := by
    intro h; subst h; exact hnotc hwC
  let v := psub w u
  have hv_le : ple v w := psub_le_right huw
  have hwX : w ∈ X := (mem_corners.mp hwC).1
  have hvX : v ∈ X := hX.2 w hwX v hv_le
  have hv0 : v ≠ pzero := by
    intro hz
    exact hwu ((psub_eq_zero huw).mp hz)
  have hvV : v ∈ verts X := by
    rw [mem_verts]
    refine ⟨hvX, hv0, u, huX, hu0, ?_⟩
    change padd v u ∈ X
    rw [padd_comm, show v = psub w u from rfl, padd_psub huw]
    exact hwX
  have huv : u ≠ v := by
    intro h
    apply hloop
    have hpuv : padd u v = w := by
      rw [show v = psub w u from rfl, padd_psub huw]
    rw [congrArg (fun z => padd u z) h, hpuv]
    exact hwX
  refine ⟨v, hu, hvV, huv, ?_⟩
  show padd u v ∈ corners X
  rw [show v = psub w u from rfl, padd_psub huw]
  exact hwC

noncomputable def neighborSet (X : Finset P3) (u : P3) : Finset P3 := by
  classical
  exact (verts X).filter (fun v => HEdge X u v)

lemma neighborSet_card_le_corners (X : Finset P3) (u : P3) :
    (neighborSet X u).card ≤ (corners X).card := by
  classical
  have hmaps : Set.MapsTo (fun v => padd u v)
      ((neighborSet X u) : Set P3) (corners X : Set P3) := by
    intro v hv
    have hH : HEdge X u v := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact Finset.mem_coe.mpr hH.2.2.2
  have hinj : Set.InjOn (fun v => padd u v)
      ((neighborSet X u) : Set P3) := by
    intro a ha b hb h
    have hx : u.x + a.x = u.x + b.x := by simpa [padd] using congrArg P3.x h
    have hy : u.y + a.y = u.y + b.y := by simpa [padd] using congrArg P3.y h
    have hz : u.z + a.z = u.z + b.z := by simpa [padd] using congrArg P3.z h
    apply P3.ext' <;> omega
  exact Finset.card_le_card_of_injOn (fun v => padd u v) hmaps hinj

structure TrueMatching (V : Finset P3) (Adj : P3 → P3 → Prop) where
  S : Finset P3
  partner : P3 → P3
  hS : ∀ u ∈ S, u ∈ V
  hmem : ∀ u ∈ S, partner u ∈ S
  hinvol : ∀ u ∈ S, partner (partner u) = u
  hne : ∀ u ∈ S, partner u ≠ u
  hadj : ∀ u ∈ S, Adj u (partner u)

def emptyTM (V : Finset P3) (Adj : P3 → P3 → Prop) : TrueMatching V Adj where
  S := ∅
  partner := fun _ => pzero
  hS := by simp
  hmem := by simp
  hinvol := by simp
  hne := by simp
  hadj := by simp

lemma TrueMatching.card_le {V : Finset P3} {Adj : P3 → P3 → Prop}
    (M : TrueMatching V Adj) : M.S.card ≤ V.card :=
  Finset.card_le_card (fun u hu => M.hS u hu)

noncomputable def maxTM (V : Finset P3) (Adj : P3 → P3 → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : TrueMatching V Adj, M.S.card = k) V.card

lemma le_maxTM {V : Finset P3} {Adj : P3 → P3 → Prop} (M : TrueMatching V Adj) :
    M.S.card ≤ maxTM V Adj := by
  classical
  unfold maxTM
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : TrueMatching V Adj, M.S.card = k) V.card < M.S.card :=
    Nat.lt_of_not_ge hnot
  exact Nat.findGreatest_is_greatest hlt M.card_le ⟨M, rfl⟩

lemma exists_maxTM (V : Finset P3) (Adj : P3 → P3 → Prop) :
    ∃ M : TrueMatching V Adj, M.S.card = maxTM V Adj := by
  classical
  unfold maxTM
  have hP0 : (fun k => ∃ M : TrueMatching V Adj, M.S.card = k) 0 :=
    ⟨emptyTM V Adj, by simp [emptyTM]⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : TrueMatching V Adj, M.S.card = k)
    (Nat.zero_le V.card) hP0

noncomputable def TrueMatching.addPair {V : Finset P3} {Adj : P3 → P3 → Prop} (M : TrueMatching V Adj)
    {u v : P3} (huV : u ∈ V) (hvV : v ∈ V) (huS : u ∉ M.S) (hvS : v ∉ M.S)
    (huv_ne : u ≠ v) (hsym : ∀ a b, Adj a b → Adj b a) (huv : Adj u v) :
    TrueMatching V Adj where
  S := insert u (insert v M.S)
  partner := fun w => if w = u then v else if w = v then u else M.partner w
  hS := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact huV
    · exact hvV
    · exact M.hS w hw
  hmem := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw ⊢
    rcases hw with rfl | rfl | hw
    · simp [huv_ne]
    · simp [huv_ne.symm]
    · have hw_u : w ≠ u := fun h => huS (by rw [← h]; exact hw)
      have hw_v : w ≠ v := fun h => hvS (by rw [← h]; exact hw)
      have hp := M.hmem w hw
      have hp_u : M.partner w ≠ u := fun h => huS (by rw [← h]; exact hp)
      have hp_v : M.partner w ≠ v := fun h => hvS (by rw [← h]; exact hp)
      simp [hw_u, hw_v, hp_u, hp_v, hp]
  hinvol := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · simp [huv_ne, huv_ne.symm]
    · simp [huv_ne, huv_ne.symm]
    · have hw_u : w ≠ u := fun h => huS (by rw [← h]; exact hw)
      have hw_v : w ≠ v := fun h => hvS (by rw [← h]; exact hw)
      have hp := M.hmem w hw
      have hp_u : M.partner w ≠ u := fun h => huS (by rw [← h]; exact hp)
      have hp_v : M.partner w ≠ v := fun h => hvS (by rw [← h]; exact hp)
      simp [hw_u, hw_v, hp_u, hp_v]
      exact M.hinvol w hw
  hne := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu]
      simp [huv_ne, Ne.symm huv_ne]
    · rw [hwv]
      simp [huv_ne, Ne.symm huv_ne]
    · have hw_u : w ≠ u := fun h => huS (by rw [← h]; exact hw)
      have hw_v : w ≠ v := fun h => hvS (by rw [← h]; exact hw)
      simp [hw_u, hw_v]
      exact M.hne w hw
  hadj := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu]
      simp [huv]
    · rw [hwv]
      simp [huv_ne, Ne.symm huv_ne]
      exact hsym u v huv
    · have hw_u : w ≠ u := fun h => huS (by rw [← h]; exact hw)
      have hw_v : w ≠ v := fun h => hvS (by rw [← h]; exact hw)
      simp [hw_u, hw_v]
      exact M.hadj w hw

lemma TrueMatching.card_addPair {V : Finset P3} {Adj : P3 → P3 → Prop} (M : TrueMatching V Adj)
    {u v : P3} (huV : u ∈ V) (hvV : v ∈ V) (huS : u ∉ M.S) (hvS : v ∉ M.S)
    (huv_ne : u ≠ v) (hsym : ∀ a b, Adj a b → Adj b a) (huv : Adj u v) :
    (M.addPair huV hvV huS hvS huv_ne hsym huv).S.card = M.S.card + 2 := by
  change (insert u (insert v M.S)).card = M.S.card + 2
  have hu_not : u ∉ insert v M.S := by
    rw [Finset.mem_insert]
    push Not
    exact ⟨huv_ne, huS⟩
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hvS]

noncomputable def TrueMatching.augment {V : Finset P3} {Adj : P3 → P3 → Prop} (M : TrueMatching V Adj)
    {x y u v : P3} (hxS : x ∈ M.S) (hyx : M.partner x = y)
    (huV : u ∈ V) (hvV : v ∈ V) (huS : u ∉ M.S) (hvS : v ∉ M.S)
    (huv_ne : u ≠ v) (hsym : ∀ a b, Adj a b → Adj b a)
    (hux : Adj u x) (hvy : Adj v y) : TrueMatching V Adj := by
  classical
  have hyS : y ∈ M.S := by rw [← hyx]; exact M.hmem x hxS
  have hxy : x ≠ y := fun h => M.hne x hxS (by rw [hyx]; exact h.symm)
  have hxu : x ≠ u := fun h => huS (h ▸ hxS)
  have hxv : x ≠ v := fun h => hvS (h ▸ hxS)
  have hyu : y ≠ u := fun h => huS (h ▸ hyS)
  have hyv : y ≠ v := fun h => hvS (h ▸ hyS)
  have hux' : u ≠ x := hxu.symm
  have hvx : v ≠ x := hxv.symm
  have huv' : v ≠ u := huv_ne.symm
  have hvy' : v ≠ y := hyv.symm
  let P : P3 → P3 := fun w =>
    if w = x then u else if w = u then x else
    if w = y then v else if w = v then y else M.partner w
  have Px : P x = u := by simp [P]
  have Pu : P u = x := by simp [P, hux']
  have Py : P y = v := by simp [P, hxy.symm, hyu]
  have Pv : P v = y := by simp [P, hvx, huv', hvy']
  have Pw : ∀ w ∈ M.S, w ≠ x → w ≠ y → P w = M.partner w := by
    intro w hw hwx hwy
    have hwu : w ≠ u := fun h => huS (h ▸ hw)
    have hwv : w ≠ v := fun h => hvS (h ▸ hw)
    simp [P, hwx, hwu, hwy, hwv]
  refine {
    S := insert u (insert v M.S)
    partner := P
    hS := ?_
    hmem := ?_
    hinvol := ?_
    hne := ?_
    hadj := ?_ }
  · intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu]; exact huV
    · rw [hwv]; exact hvV
    · exact M.hS w hw
  · intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw ⊢
    rcases hw with hwu | hwv | hw
    · rw [hwu, Pu]
      exact Or.inr (Or.inr hxS)
    · rw [hwv, Pv]
      exact Or.inr (Or.inr hyS)
    · by_cases hwx : w = x
      · rw [hwx, Px]
        exact Or.inl rfl
      · by_cases hwy : w = y
        · rw [hwy, Py]
          exact Or.inr (Or.inl rfl)
        · have hpS : M.partner w ∈ M.S := M.hmem w hw
          have hp_x : M.partner w ≠ x := by
            intro h
            apply hwy
            calc w = M.partner (M.partner w) := (M.hinvol w hw).symm
                 _ = M.partner x := by rw [h]
                 _ = y := hyx
          have hp_y : M.partner w ≠ y := by
            intro h
            apply hwx
            have h' : M.partner w = M.partner x := by rw [hyx]; exact h
            calc w = M.partner (M.partner w) := (M.hinvol w hw).symm
                 _ = M.partner (M.partner x) := by rw [h']
                 _ = x := M.hinvol x hxS
          rw [Pw w hw hwx hwy]
          exact Or.inr (Or.inr hpS)
  · intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu, Pu, Px]
    · rw [hwv, Pv, Py]
    · by_cases hwx : w = x
      · rw [hwx, Px, Pu]
      · by_cases hwy : w = y
        · rw [hwy, Py, Pv]
        · have hpS : M.partner w ∈ M.S := M.hmem w hw
          have hp_x : M.partner w ≠ x := by
            intro h
            apply hwy
            calc w = M.partner (M.partner w) := (M.hinvol w hw).symm
                 _ = M.partner x := by rw [h]
                 _ = y := hyx
          have hp_y : M.partner w ≠ y := by
            intro h
            apply hwx
            have h' : M.partner w = M.partner x := by rw [hyx]; exact h
            calc w = M.partner (M.partner w) := (M.hinvol w hw).symm
                 _ = M.partner (M.partner x) := by rw [h']
                 _ = x := M.hinvol x hxS
          rw [Pw w hw hwx hwy, Pw (M.partner w) hpS hp_x hp_y]
          exact M.hinvol w hw
  · intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu, Pu]; exact hxu
    · rw [hwv, Pv]; exact hyv
    · by_cases hwx : w = x
      · rw [hwx, Px]; exact hux'
      · by_cases hwy : w = y
        · rw [hwy, Py]; exact hvy'
        · rw [Pw w hw hwx hwy]
          exact M.hne w hw
  · intro w hw
    rw [Finset.mem_insert, Finset.mem_insert] at hw
    rcases hw with hwu | hwv | hw
    · rw [hwu, Pu]; exact hux
    · rw [hwv, Pv]; exact hvy
    · by_cases hwx : w = x
      · rw [hwx, Px]; exact hsym u x hux
      · by_cases hwy : w = y
        · rw [hwy, Py]; exact hsym v y hvy
        · rw [Pw w hw hwx hwy]
          exact M.hadj w hw

def encP (u : P3) : ℕ := Nat.pair u.x (Nat.pair u.y u.z)

lemma encP_injective : Function.Injective encP := by
  intro a b h
  unfold encP at h
  have h1 := congrArg Nat.unpair h
  simp only [Nat.unpair_pair] at h1
  have h2 := congrArg Nat.unpair (congrArg Prod.snd h1)
  simp only [Nat.unpair_pair] at h2
  apply P3.ext'
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.fst h2
  · exact congrArg Prod.snd h2

lemma TrueMatching.card_augment {V : Finset P3} {Adj : P3 → P3 → Prop} (M : TrueMatching V Adj)
    {x y u v : P3} (hxS : x ∈ M.S) (hyx : M.partner x = y)
    (huV : u ∈ V) (hvV : v ∈ V) (huS : u ∉ M.S) (hvS : v ∉ M.S)
    (huv_ne : u ≠ v) (hsym : ∀ a b, Adj a b → Adj b a)
    (hux : Adj u x) (hvy : Adj v y) :
    (M.augment hxS hyx huV hvV huS hvS huv_ne hsym hux hvy).S.card = M.S.card + 2 := by
  change (insert u (insert v M.S)).card = M.S.card + 2
  have hu_not : u ∉ insert v M.S := by
    rw [Finset.mem_insert]
    push Not
    exact ⟨huv_ne, huS⟩
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hvS]

noncomputable def adjSet (V : Finset P3) (Adj : P3 → P3 → Prop) (u : P3) : Finset P3 := by
  classical
  exact V.filter (fun v => Adj u v)

lemma degree_bounded_matching_card
    (V : Finset P3) (Adj : P3 → P3 → Prop) (c : ℕ)
    (hsym : ∀ u v, Adj u v → Adj v u)
    (hirr : ∀ u, ¬ Adj u u)
    (hdeg : ∀ u ∈ V, (adjSet V Adj u).card ≤ c)
    (hnoniso : ∀ u ∈ V, ∃ v ∈ V, Adj u v) :
    ∃ M : TrueMatching V Adj, 2 * V.card ≤ (c + 1) * M.S.card := by
  classical
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    have hVempty : V = ∅ := by
      by_contra hne
      obtain ⟨u, huV⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨v, hvV, hadj⟩ := hnoniso u huV
      have hmem : v ∈ adjSet V Adj u := Finset.mem_filter.mpr ⟨hvV, hadj⟩
      have hpos : 0 < (adjSet V Adj u).card := Finset.card_pos.mpr ⟨v, hmem⟩
      have := hdeg u huV
      omega
    refine ⟨emptyTM V Adj, ?_⟩
    simp [hVempty, emptyTM]
  obtain ⟨M, hMcard⟩ := exists_maxTM V Adj
  let U0 : Finset P3 := V \ M.S
  have hMSsub : M.S ⊆ V := fun u hu => M.hS u hu
  have hVcard : V.card = M.S.card + U0.card := by
    have h := Finset.card_sdiff_add_card_eq_card hMSsub
    unfold U0
    omega
  have hindep : ∀ u ∈ U0, ∀ v ∈ U0, ¬ Adj u v := by
    intro u hu v hv hadj
    have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
    have huS : u ∉ M.S := (Finset.mem_sdiff.mp hu).2
    have hvS : v ∉ M.S := (Finset.mem_sdiff.mp hv).2
    have huvne : u ≠ v := by
      intro h
      exact hirr u (by have h' := hadj; rw [← h] at h'; exact h')
    let M' := M.addPair huV hvV huS hvS huvne hsym hadj
    have hcardM' : M'.S.card = M.S.card + 2 :=
      M.card_addPair huV hvV huS hvS huvne hsym hadj
    have hle : M'.S.card ≤ maxTM V Adj := le_maxTM M'
    rw [hcardM', hMcard] at hle
    omega
  have hexS : ∀ u ∈ U0, ∃ x ∈ M.S, Adj u x := by
    intro u hu
    have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
    obtain ⟨v, hvV, hadj⟩ := hnoniso u huV
    by_cases hvS : v ∈ M.S
    · exact ⟨v, hvS, hadj⟩
    · exfalso
      have hvU0 : v ∈ U0 := Finset.mem_sdiff.mpr ⟨hvV, hvS⟩
      exact hindep u hu v hvU0 hadj
  let f : P3 → P3 := fun u => if hu : u ∈ U0 then Classical.choose (hexS u hu) else pzero
  have hf_mem : ∀ u (hu : u ∈ U0), f u ∈ M.S := by
    intro u hu
    have hspec := Classical.choose_spec (hexS u hu)
    simp only [f, dif_pos hu]
    exact hspec.1
  have hf_adj : ∀ u (hu : u ∈ U0), Adj u (f u) := by
    intro u hu
    have hspec := Classical.choose_spec (hexS u hu)
    simp only [f, dif_pos hu]
    exact hspec.2
  let repOf : P3 → P3 := fun x => if encP x < encP (M.partner x) then x else M.partner x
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
  let B : Finset P3 := M.S.filter (fun x => ¬ encP x < encP (M.partner x))
  have hB_eq : B = M.S \ Rep := by
    ext x
    simp only [B, Rep, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxS, hnot⟩; exact ⟨hxS, fun h => hnot h.2⟩
    · rintro ⟨hxS, hnot⟩; exact ⟨hxS, fun hlt => hnot ⟨hxS, hlt⟩⟩
  have hrep_sub : Rep ⊆ M.S := fun x hx => (Finset.mem_filter.mp hx).1
  have hpartner_image : Rep.image M.partner = B := by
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
  have himgcard : B.card = Rep.card := by
    rw [← hpartner_image]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have haS : a ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hbS : b ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    calc a = M.partner (M.partner a) := (M.hinvol a haS).symm
         _ = M.partner (M.partner b) := by rw [hab]
         _ = b := M.hinvol b hbS
  have hMS_card : M.S.card = 2 * Rep.card := by
    have h := Finset.card_sdiff_add_card_eq_card hrep_sub
    rw [← hB_eq, himgcard] at h
    omega
  have hpair_bound : ∀ x ∈ M.S,
      (U0.filter (fun u => Adj u x ∨ Adj u (M.partner x))).card ≤ c - 1 := by
    intro x hxS
    let y : P3 := M.partner x
    have hyS : y ∈ M.S := M.hmem x hxS
    have hxV : x ∈ V := M.hS x hxS
    have hyV : y ∈ V := M.hS y hyS
    have hxy : x ≠ y := by
      intro h
      exact M.hne x hxS h.symm
    have hxadj_y : Adj x y := M.hadj x hxS
    let A : Finset P3 := U0.filter (fun u => Adj u x)
    let Bf : Finset P3 := U0.filter (fun u => Adj u y)
    let N : Finset P3 := U0.filter (fun u => Adj u x ∨ Adj u y)
    have hN_eq : N = A ∪ Bf := by
      ext u; simp only [N, A, Bf, Finset.mem_filter, Finset.mem_union]; tauto
    have hy_notA : y ∉ A := by
      intro hyA
      have hyU0 : y ∈ U0 := (Finset.mem_filter.mp hyA).1
      exact (Finset.mem_sdiff.mp hyU0).2 hyS
    have hAy_sub : insert y A ⊆ adjSet V Adj x := by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | huA
      · exact Finset.mem_filter.mpr ⟨hyV, hxadj_y⟩
      · have huU0 : u ∈ U0 := (Finset.mem_filter.mp huA).1
        have huV : u ∈ V := (Finset.mem_sdiff.mp huU0).1
        have hadj : Adj u x := (Finset.mem_filter.mp huA).2
        exact Finset.mem_filter.mpr ⟨huV, hsym u x hadj⟩
    have hAcard_le : A.card ≤ c - 1 := by
      have hcardins : (insert y A).card = A.card + 1 := by
        rw [Finset.card_insert_of_notMem hy_notA]
      have hle : (insert y A).card ≤ (adjSet V Adj x).card := Finset.card_le_card hAy_sub
      have hde := hdeg x hxV
      omega
    have hx_notB : x ∉ Bf := by
      intro hxB
      have hxU0 : x ∈ U0 := (Finset.mem_filter.mp hxB).1
      exact (Finset.mem_sdiff.mp hxU0).2 hxS
    have hBx_sub : insert x Bf ⊆ adjSet V Adj y := by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with huxu | huB
      · rw [huxu]; exact Finset.mem_filter.mpr ⟨hxV, hsym x y hxadj_y⟩
      · have huU0 : u ∈ U0 := (Finset.mem_filter.mp huB).1
        have huV : u ∈ V := (Finset.mem_sdiff.mp huU0).1
        have hadj : Adj u y := (Finset.mem_filter.mp huB).2
        exact Finset.mem_filter.mpr ⟨huV, hsym u y hadj⟩
    have hBcard_le : Bf.card ≤ c - 1 := by
      have hcardins : (insert x Bf).card = Bf.card + 1 := by
        rw [Finset.card_insert_of_notMem hx_notB]
      have hle : (insert x Bf).card ≤ (adjSet V Adj y).card := Finset.card_le_card hBx_sub
      have hde := hdeg y hyV
      omega
    rw [show U0.filter (fun u => Adj u x ∨ Adj u (M.partner x)) = N from rfl, hN_eq]
    by_contra hnot
    have hNge : c ≤ (A ∪ Bf).card := by omega
    have hnotAB : ¬ A ⊆ Bf := by
      intro hsub
      have : A ∪ Bf = Bf := Finset.union_eq_right.mpr hsub
      rw [this] at hNge
      omega
    have hnotBA : ¬ Bf ⊆ A := by
      intro hsub
      have : A ∪ Bf = A := Finset.union_eq_left.mpr hsub
      rw [this] at hNge
      omega
    have hex1 : ∃ u ∈ A, u ∉ Bf := by
      by_contra h
      apply hnotAB
      intro u huA
      by_contra hB
      exact h ⟨u, huA, hB⟩
    have hex2 : ∃ v ∈ Bf, v ∉ A := by
      by_contra h
      apply hnotBA
      intro v hvB
      by_contra hA
      exact h ⟨v, hvB, hA⟩
    obtain ⟨u, huA, huB⟩ := hex1
    obtain ⟨v, hvB, hvA⟩ := hex2
    have huU0 : u ∈ U0 := (Finset.mem_filter.mp huA).1
    have hvU0 : v ∈ U0 := (Finset.mem_filter.mp hvB).1
    have huV : u ∈ V := (Finset.mem_sdiff.mp huU0).1
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hvU0).1
    have huS : u ∉ M.S := (Finset.mem_sdiff.mp huU0).2
    have hvS : v ∉ M.S := (Finset.mem_sdiff.mp hvU0).2
    have hux : Adj u x := (Finset.mem_filter.mp huA).2
    have hvy : Adj v y := (Finset.mem_filter.mp hvB).2
    have huv_ne : u ≠ v := by
      intro h
      apply huB
      rw [h]
      exact hvB
    let M' := M.augment hxS rfl huV hvV huS hvS huv_ne hsym hux hvy
    have hcardM' : M'.S.card = M.S.card + 2 :=
      M.card_augment hxS rfl huV hvV huS hvS huv_ne hsym hux hvy
    have hle : M'.S.card ≤ maxTM V Adj := le_maxTM M'
    rw [hcardM', hMcard] at hle
    omega
  let rfun : P3 → P3 := fun u => repOf (f u)
  have hmaps : Set.MapsTo rfun (U0 : Set P3) (Rep : Set P3) := by
    intro u hu
    have hu0 : u ∈ U0 := Finset.mem_coe.mp hu
    exact Finset.mem_coe.mpr (hrepOf_mem (f u) (hf_mem u hu0))
  have hsum := Finset.card_eq_sum_card_fiberwise (s := U0) (t := Rep) (f := rfun) hmaps
  have hF_le : ∀ r ∈ Rep, (U0.filter (fun u => rfun u = r)).card ≤ c - 1 := by
    intro r hrRep
    have hrS : r ∈ M.S := (Finset.mem_filter.mp hrRep).1
    have hsub : (U0.filter (fun u => rfun u = r)) ⊆
        (U0.filter (fun u => Adj u r ∨ Adj u (M.partner r))) := by
      intro u huF
      rw [Finset.mem_filter] at huF ⊢
      obtain ⟨hu0, hru⟩ := huF
      have hxS : f u ∈ M.S := hf_mem u hu0
      have hxadj : Adj u (f u) := hf_adj u hu0
      have hcases : repOf (f u) = f u ∨ repOf (f u) = M.partner (f u) := by
        unfold repOf
        split_ifs <;> simp
      have hrep : repOf (f u) = r := by rw [← hru]
      refine ⟨hu0, ?_⟩
      rcases hcases with h1 | h2
      · left
        rw [← hrep, h1]
        exact hxadj
      · right
        have hpr : M.partner r = f u := by
          rw [← hrep, h2, M.hinvol (f u) hxS]
        rw [hpr]
        exact hxadj
    exact (Finset.card_le_card hsub).trans (hpair_bound r hrS)
  have hU0_le : U0.card ≤ Rep.card * (c - 1) := by
    rw [hsum]
    calc ∑ r ∈ Rep, (U0.filter (fun u => rfun u = r)).card
        ≤ ∑ r ∈ Rep, (c - 1) := Finset.sum_le_sum (fun r hr => hF_le r hr)
      _ = Rep.card * (c - 1) := by simp
  have hUleZ : (U0.card : ℤ) ≤ (Rep.card : ℤ) * ((c : ℤ) - 1) := by
    have hcast : (U0.card : ℤ) ≤ ((Rep.card * (c - 1) : ℕ) : ℤ) := by exact_mod_cast hU0_le
    have hcm1 : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
    push_cast at hcast
    rw [hcm1] at hcast
    exact hcast
  have hmZ : (M.S.card : ℤ) = 2 * (Rep.card : ℤ) := by exact_mod_cast hMS_card
  have hvZ : (V.card : ℤ) = (M.S.card : ℤ) + (U0.card : ℤ) := by exact_mod_cast hVcard
  have hgoalZ : ((2 * V.card : ℕ) : ℤ) ≤ (((c + 1) * M.S.card : ℕ) : ℤ) := by
    push_cast
    rw [hmZ, hvZ]
    nlinarith
  refine ⟨M, ?_⟩
  exact_mod_cast hgoalZ

noncomputable def nonisolated (X : Finset P3) : Finset P3 := by
  classical
  exact (verts X).filter (fun u => (neighborSet X u).Nonempty)

noncomputable def loopSet (X : Finset P3) : Finset P3 := by
  classical
  exact (verts X).filter (fun u => padd u u ∈ X)

lemma nonisolated_subset_verts (X : Finset P3) : nonisolated X ⊆ verts X :=
  fun u hu => (Finset.mem_filter.mp hu).1

lemma loop_of_isolated {X : Finset P3} (hX : IsDivset X) {u : P3}
    (hu : u ∈ verts X) (hnot : u ∉ nonisolated X) : padd u u ∈ X := by
  classical
  by_contra hloop
  obtain ⟨v, hv⟩ := exists_HEdge_of_unlooped hX hu hloop
  have hne : (neighborSet X u).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨hv.2.1, hv⟩⟩
  exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)

lemma nonisolated_matching (X : Finset P3) (c : ℕ) (hc : (corners X).card ≤ c) :
    ∃ M : TrueMatching (nonisolated X) (HEdge X),
      2 * (nonisolated X).card ≤ (c + 1) * M.S.card := by
  classical
  apply degree_bounded_matching_card
  · intro u v h; exact HEdge_symm h
  · intro u; exact HEdge_irrefl u
  · intro u hu
    have hsub : adjSet (nonisolated X) (HEdge X) u ⊆ neighborSet X u := by
      intro v hv
      rw [adjSet, Finset.mem_filter] at hv
      obtain ⟨hvV', hadj⟩ := hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvV').1, hadj⟩
    have h1 := Finset.card_le_card hsub
    have h2 := neighborSet_card_le_corners X u
    omega
  · intro u hu
    have hnon : (neighborSet X u).Nonempty := (Finset.mem_filter.mp hu).2
    obtain ⟨v, hv⟩ := hnon
    have hvH : HEdge X u v := (Finset.mem_filter.mp hv).2
    have humem : u ∈ verts X := (Finset.mem_filter.mp hu).1
    have hvV' : v ∈ nonisolated X := by
      refine Finset.mem_filter.mpr ⟨hvH.2.1, ?_⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨humem, HEdge_symm hvH⟩⟩
    exact ⟨v, hvV', hvH⟩

lemma loopyMatching_of_trueMatching {X : Finset P3}
    (M : TrueMatching (nonisolated X) (HEdge X)) :
    ∃ L : LoopyMatching X, L.S = M.S ∪ loopSet X := by
  classical
  let Sfinal : Finset P3 := M.S ∪ loopSet X
  let P : P3 → P3 := fun w => if w ∈ M.S then M.partner w else w
  have hP_memS : ∀ w ∈ M.S, P w = M.partner w := by
    intro w hw; simp [P, hw]
  have hP_notS : ∀ w, w ∉ M.S → P w = w := by
    intro w hw; simp [P, hw]
  have hMSsubV' : M.S ⊆ nonisolated X := fun w hw => M.hS w hw
  have hV'subVerts : nonisolated X ⊆ verts X := nonisolated_subset_verts X
  have hV'X : ∀ w ∈ nonisolated X, w ∈ X := by
    intro w hw
    exact (mem_verts.mp ((Finset.mem_filter.mp hw).1)).1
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
    · exact (mem_verts.mp ((Finset.mem_filter.mp (hMSsubV' h1)).1)).2.1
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

theorem c_le_3_matching_bound (X : Finset P3) (hX : IsDivset X)
    (hc : (corners X).card ≤ 3) :
    ∃ L : LoopyMatching X, (verts X).card ≤ 2 * L.S.card := by
  classical
  obtain ⟨M, hM⟩ := nonisolated_matching X 3 (by omega)
  obtain ⟨L, hLS⟩ := loopyMatching_of_trueMatching M
  have hV'card : 2 * (nonisolated X).card ≤ 4 * M.S.card := by
    simpa using hM
  have hV'le : (nonisolated X).card ≤ 2 * M.S.card := by omega
  have hMSsubLS : M.S ⊆ L.S := by
    intro w hw
    rw [hLS]
    exact Finset.mem_union_left _ hw
  have hDsub : verts X \ nonisolated X ⊆ L.S \ M.S := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    obtain ⟨hxVerts, hxNotV'⟩ := hx
    have hloop : padd x x ∈ X := loop_of_isolated hX hxVerts hxNotV'
    have hxLoopSet : x ∈ loopSet X := Finset.mem_filter.mpr ⟨hxVerts, hloop⟩
    have hxLS : x ∈ L.S := by
      rw [hLS]
      exact Finset.mem_union_right _ hxLoopSet
    have hxNotMS : x ∉ M.S := fun h => hxNotV' (M.hS x h)
    exact ⟨hxLS, hxNotMS⟩
  have hcardD := Finset.card_le_card hDsub
  have hcardSplit := Finset.card_sdiff_add_card_eq_card (nonisolated_subset_verts X)
  have hcardLSsplit := Finset.card_sdiff_add_card_eq_card hMSsubLS
  have hMSleLS : M.S.card ≤ L.S.card := Finset.card_le_card hMSsubLS
  have hDz : (((verts X \ nonisolated X).card : ℕ) : ℤ) ≤ (((L.S \ M.S).card : ℕ) : ℤ) := by
    exact_mod_cast hcardD
  have hSplitz : (((verts X \ nonisolated X).card : ℕ) : ℤ) + ((nonisolated X).card : ℤ) = (verts X).card := by
    exact_mod_cast hcardSplit
  have hLSz : (((L.S \ M.S).card : ℕ) : ℤ) + (M.S.card : ℤ) = (L.S.card : ℤ) := by
    exact_mod_cast hcardLSsplit
  have hV'lez : ((nonisolated X).card : ℤ) ≤ 2 * (M.S.card : ℤ) := by exact_mod_cast hV'le
  have hMSlez : (M.S.card : ℤ) ≤ (L.S.card : ℤ) := by exact_mod_cast hMSleLS
  have hgoalZ : ((verts X).card : ℤ) ≤ 2 * (L.S.card : ℤ) := by nlinarith
  refine ⟨L, ?_⟩
  exact_mod_cast hgoalZ

lemma card_degree_partition {X : Finset P3} (hX : IsDivset X) :
    Dcount X + n1 X + 1 = X.card := by
  classical
  let A : Finset P3 := X.filter (fun u => 2 ≤ u.x + u.y + u.z)
  let B : Finset P3 := X.filter (fun u => u.x + u.y + u.z = 1)
  let C : Finset P3 := X.filter (fun u => u.x + u.y + u.z = 0)
  have hC : C = {pzero} := by
    ext u
    rw [Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨huX, hdeg⟩ := Finset.mem_filter.mp hu
      apply P3.ext' <;> simp [pzero] <;> omega
    · intro hu
      rw [hu]
      refine Finset.mem_filter.mpr ⟨hX.1, ?_⟩
      simp [pzero]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u huA huB
    obtain ⟨_, hA⟩ := Finset.mem_filter.mp huA
    obtain ⟨_, hB⟩ := Finset.mem_filter.mp huB
    omega
  have hAB_C : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro u huAB huC
    obtain ⟨_, hCdeg⟩ := Finset.mem_filter.mp huC
    rcases Finset.mem_union.mp huAB with hA | hB
    · obtain ⟨_, hAdeg⟩ := Finset.mem_filter.mp hA; omega
    · obtain ⟨_, hBdeg⟩ := Finset.mem_filter.mp hB; omega
  have hcover : A ∪ B ∪ C = X := by
    apply Finset.Subset.antisymm
    · intro u hu
      rcases Finset.mem_union.mp hu with hABu | hCu
      · rcases Finset.mem_union.mp hABu with hAu | hBu
        · exact (Finset.mem_filter.mp hAu).1
        · exact (Finset.mem_filter.mp hBu).1
      · exact (Finset.mem_filter.mp hCu).1
    · intro u hu
      have hdeg : 2 ≤ u.x + u.y + u.z ∨ u.x + u.y + u.z = 1 ∨ u.x + u.y + u.z = 0 := by omega
      rcases hdeg with h2 | h1 | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h0⟩)
  have hcard1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hcard2 : (A ∪ B ∪ C).card = (A ∪ B).card + C.card := Finset.card_union_of_disjoint hAB_C
  have hXcard : X.card = A.card + B.card + 1 := by
    calc X.card = (A ∪ B ∪ C).card := by rw [hcover]
      _ = (A ∪ B).card + C.card := hcard2
      _ = A.card + B.card + 1 := by rw [hcard1, hC, Finset.card_singleton]
  have hA : Dcount X = A.card := by rfl
  have hB : n1 X = B.card := by rfl
  rw [hA, hB, hXcard]

theorem c_le_3_RIT (X : Finset P3) (hX : IsDivset X) (hn1 : n1 X = 3)
    (hc : (corners X).card ≤ 3) :
    4 * vm X ≥ 2 * Dcount X := by
  classical
  obtain ⟨L, hL⟩ := c_le_3_matching_bound X hX hc
  have hvm : L.S.card ≤ vm X := le_vm L
  have hverts : (verts X).card ≤ 2 * vm X := by omega
  have hpart := card_degree_partition hX
  have hvadd := verts_card_add hX
  omega

theorem c_le_3_margin_nonneg (X : Finset P3) (hX : IsDivset X) (hn1 : n1 X = 3)
    (hc : (corners X).card ≤ 3) : 0 ≤ margin X := by
  have h := c_le_3_RIT X hX hn1 hc
  have hZ : (4 : ℤ) * (vm X : ℤ) ≥ 2 * (Dcount X : ℤ) := by
    exact_mod_cast h
  unfold margin
  rw [hn1]
  push_cast
  omega

def page1P (r : ℕ) : Finset P3 :=
  (Finset.range r).biUnion (fun i => (Finset.range (r - i)).image (fun k => (⟨i, 0, k⟩ : P3)))

def page2P (r : ℕ) : Finset P3 :=
  (Finset.range r).biUnion (fun j => (Finset.range (r - j)).image (fun k => (⟨0, j, k⟩ : P3)))

def bookP (r : ℕ) : Finset P3 := page1P r ∪ page2P r

lemma mem_page1P {r : ℕ} {u : P3} :
    u ∈ page1P r ↔ ∃ i k, i < r ∧ k < r - i ∧ u = ⟨i, 0, k⟩ := by
  simp only [page1P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, k, hk, hku⟩
    exact ⟨i, k, hi, hk, hku.symm⟩
  · rintro ⟨i, k, hi, hk, hku⟩
    exact ⟨i, hi, k, hk, hku.symm⟩

lemma mem_page2P {r : ℕ} {u : P3} :
    u ∈ page2P r ↔ ∃ j k, j < r ∧ k < r - j ∧ u = ⟨0, j, k⟩ := by
  simp only [page2P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, k, hk, hku⟩
    exact ⟨j, k, hj, hk, hku.symm⟩
  · rintro ⟨j, k, hj, hk, hku⟩
    exact ⟨j, hj, k, hk, hku.symm⟩

def toSTP (u : P3) : ℕ × ℕ := (u.x + u.z, u.y + u.z)

def fromSTP (r : ℕ) (p : ℕ × ℕ) : P3 :=
  if p.2 ≤ p.1 then ⟨p.1 - p.2, 0, p.2⟩ else ⟨0, p.2 - p.1, p.1⟩

lemma toSTP_lt {r : ℕ} {u : P3} (hu : u ∈ bookP r) :
    (toSTP u).1 < r ∧ (toSTP u).2 < r := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    have hik : i + k < r := by omega
    have hk' : k < r := by omega
    change i + k < r ∧ 0 + k < r
    exact ⟨hik, by omega⟩
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    have hjk : j + k < r := by omega
    have hk' : k < r := by omega
    change 0 + k < r ∧ j + k < r
    exact ⟨by omega, hjk⟩

lemma toSTP_fromSTP {r : ℕ} {p : ℕ × ℕ} (h1 : p.1 < r) (h2 : p.2 < r) :
    toSTP (fromSTP r p) = p := by
  unfold fromSTP toSTP
  ext <;> simp
  · split_ifs with hle <;> simp <;> omega
  · split_ifs with hle <;> simp <;> omega

lemma fromSTP_mem_bookP {r : ℕ} {p : ℕ × ℕ} (h1 : p.1 < r) (h2 : p.2 < r) :
    fromSTP r p ∈ bookP r := by
  unfold fromSTP
  split_ifs with hle
  · apply Finset.mem_union_left
    apply mem_page1P.mpr
    refine ⟨p.1 - p.2, p.2, ?_, ?_, rfl⟩
    · omega
    · omega
  · apply Finset.mem_union_right
    apply mem_page2P.mpr
    refine ⟨p.2 - p.1, p.1, ?_, ?_, rfl⟩
    · omega
    · omega

lemma fromSTP_toSTP {r : ℕ} {u : P3} (hu : u ∈ bookP r) :
    fromSTP r (toSTP u) = u := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    dsimp only [fromSTP, toSTP]
    split_ifs with hle <;> apply P3.ext' <;> simp <;> omega
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    dsimp only [fromSTP, toSTP]
    split_ifs with hle <;> apply P3.ext' <;> simp <;> omega

def bookEquivP (r : ℕ) : bookP r ≃ Fin r × Fin r where
  toFun u := (⟨(toSTP u.val).1, (toSTP_lt u.property).1⟩,
              ⟨(toSTP u.val).2, (toSTP_lt u.property).2⟩)
  invFun p := ⟨fromSTP r (p.1.val, p.2.val), fromSTP_mem_bookP p.1.isLt p.2.isLt⟩
  left_inv u := by
    apply Subtype.ext
    exact fromSTP_toSTP u.property
  right_inv p := by
    have h := toSTP_fromSTP (r := r) (p := (p.1.val, p.2.val)) p.1.isLt p.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [h]

theorem bookP_card (r : ℕ) : (bookP r).card = r * r := by
  have h := Fintype.card_congr (bookEquivP r)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  exact h

lemma toSTP_injOn (r : ℕ) : Set.InjOn toSTP (bookP r : Set P3) := by
  intro u hu v hv huv
  have hu' : fromSTP r (toSTP u) = u := fromSTP_toSTP (Finset.mem_coe.mp hu)
  have hv' : fromSTP r (toSTP v) = v := fromSTP_toSTP (Finset.mem_coe.mp hv)
  rw [← hu', ← hv', huv]

def linModP (m : ℕ) (a u : P3) : ZMod m :=
  ((a.x * u.x + a.y * u.y + a.z * u.z : ℕ) : ZMod m)

lemma linModP_book (r : ℕ) (u : P3) :
    linModP (r * r) ⟨1, r, r + 1⟩ u =
      (((toSTP u).1 + r * (toSTP u).2 : ℕ) : ZMod (r * r)) := by
  unfold linModP toSTP
  push_cast
  ring

lemma base_r_digits {r s1 t1 s2 t2 : ℕ} (hr : 0 < r)
    (hs1 : s1 < r) (ht1 : t1 < r) (hs2 : s2 < r) (ht2 : t2 < r)
    (h : (s1 + r * t1) % (r * r) = (s2 + r * t2) % (r * r)) :
    s1 = s2 ∧ t1 = t2 := by
  have hlt1 : s1 + r * t1 < r * r := by nlinarith
  have hlt2 : s2 + r * t2 < r * r := by nlinarith
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
  have hmod1 : (s1 + r * t1) % r = s1 := by
    rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hs1
  have hmod2 : (s2 + r * t2) % r = s2 := by
    rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hs2
  have hs : s1 = s2 := by rw [← hmod1, h, hmod2]
  have ht : r * t1 = r * t2 := by omega
  have ht' : t1 = t2 := Nat.mul_left_cancel hr ht
  exact ⟨hs, ht'⟩

theorem bookP_injective (r : ℕ) (hr : 2 ≤ r) :
    Set.InjOn (fun u => linModP (r * r) ⟨1, r, r + 1⟩ u) (bookP r : Set P3) := by
  intro u hu v hv heq
  have huX : u ∈ bookP r := Finset.mem_coe.mp hu
  have hvX : v ∈ bookP r := Finset.mem_coe.mp hv
  have h1 := toSTP_lt huX
  have h2 := toSTP_lt hvX
  dsimp only at heq
  have hlinu := linModP_book r u
  have hlinv := linModP_book r v
  rw [hlinu, hlinv] at heq
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
  have hst := base_r_digits (by omega) h1.1 h1.2 h2.1 h2.2 hmod
  have hto : toSTP u = toSTP v := Prod.ext hst.1 hst.2
  exact toSTP_injOn r hu hv hto

lemma bookP_isDivset (r : ℕ) (hr : 1 ≤ r) : IsDivset (bookP r) := by
  constructor
  · apply Finset.mem_union_left
    rw [mem_page1P]
    exact ⟨0, 0, by omega, by omega, rfl⟩
  · intro u hu v hvle
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
      simp only [ple] at hvle
      rcases hvle with ⟨hx, hy, hz⟩
      have hvy : v.y = 0 := by omega
      have hvx : v.x < r := by omega
      have hsub : r - i ≤ r - v.x := by omega
      have hvz : v.z < r - v.x := by omega
      have hveq : v = ⟨v.x, 0, v.z⟩ := by apply P3.ext' <;> simp [hvy]
      rw [hveq]
      exact Finset.mem_union_left _ (mem_page1P.mpr ⟨v.x, v.z, hvx, hvz, rfl⟩)
    · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
      simp only [ple] at hvle
      rcases hvle with ⟨hx, hy, hz⟩
      have hvx : v.x = 0 := by omega
      have hvy : v.y < r := by omega
      have hsub : r - j ≤ r - v.y := by omega
      have hvz : v.z < r - v.y := by omega
      have hveq : v = ⟨0, v.y, v.z⟩ := by apply P3.ext' <;> simp [hvx]
      rw [hveq]
      exact Finset.mem_union_right _ (mem_page2P.mpr ⟨v.y, v.z, hvy, hvz, rfl⟩)

lemma bookP_n1 (r : ℕ) (hr : 2 ≤ r) : n1 (bookP r) = 3 := by
  classical
  let e1 : P3 := ⟨1, 0, 0⟩
  let e2 : P3 := ⟨0, 1, 0⟩
  let e3 : P3 := ⟨0, 0, 1⟩
  have he1 : e1 ∈ bookP r := by
    apply Finset.mem_union_left
    refine mem_page1P.mpr ⟨1, 0, by omega, ?_, rfl⟩
    simp; omega
  have he2 : e2 ∈ bookP r := by
    apply Finset.mem_union_right
    refine mem_page2P.mpr ⟨1, 0, by omega, ?_, rfl⟩
    simp; omega
  have he3 : e3 ∈ bookP r := by
    apply Finset.mem_union_left
    refine mem_page1P.mpr ⟨0, 1, by omega, ?_, rfl⟩
    simp; omega
  have hset : (bookP r).filter (fun u => u.x + u.y + u.z = 1) = {e1, e2, e3} := by
    ext u
    constructor
    · intro hu
      obtain ⟨huX, hdeg⟩ := Finset.mem_filter.mp hu
      have hcases : (u.x = 1 ∧ u.y = 0 ∧ u.z = 0) ∨ (u.x = 0 ∧ u.y = 1 ∧ u.z = 0) ∨
          (u.x = 0 ∧ u.y = 0 ∧ u.z = 1) := by omega
      rcases hcases with h | h | h
      · have hu' : u = e1 := by apply P3.ext' <;> simp [e1, h.1, h.2.1, h.2.2]
        simp [hu']
      · have hu' : u = e2 := by apply P3.ext' <;> simp [e2, h.1, h.2.1, h.2.2]
        simp [hu']
      · have hu' : u = e3 := by apply P3.ext' <;> simp [e3, h.1, h.2.1, h.2.2]
        simp [hu']
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he1, by simp [e1]⟩
      · exact Finset.mem_filter.mpr ⟨he2, by simp [e2]⟩
      · exact Finset.mem_filter.mpr ⟨he3, by simp [e3]⟩
  have hcard : ((bookP r).filter (fun u => u.x + u.y + u.z = 1)).card = 3 := by
    rw [hset]; simp [e1, e2, e3]
  simpa [n1] using hcard

lemma bookP_Dcount (r : ℕ) (hr : 2 ≤ r) : Dcount (bookP r) = r * r - 4 := by
  have hdiv := bookP_isDivset r (by omega)
  have hpart := card_degree_partition hdiv
  have hcard := bookP_card r
  have hn1 := bookP_n1 r hr
  omega

lemma bookP_deg_le {r : ℕ} {u : P3} (hu : u ∈ bookP r) :
    u.x + u.y + u.z ≤ r - 1 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    simp; omega
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    simp; omega

lemma bookP_exists_gt_of_deg_lt {r : ℕ} {u : P3} (hu : u ∈ bookP r)
    (hdeg : u.x + u.y + u.z < r - 1) :
    ∃ v ∈ bookP r, ple u v ∧ v ≠ u := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    have hik : i + k < r - 1 := by simpa using hdeg
    refine ⟨⟨i + 1, 0, k⟩, ?_, ?_, ?_⟩
    · apply Finset.mem_union_left
      refine mem_page1P.mpr ⟨i + 1, k, by omega, ?_, rfl⟩
      omega
    · simp [ple]
    · intro h; have := congrArg P3.x h; simp at this
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    have hjk : j + k < r - 1 := by simpa using hdeg
    refine ⟨⟨0, j + 1, k⟩, ?_, ?_, ?_⟩
    · apply Finset.mem_union_right
      refine mem_page2P.mpr ⟨j + 1, k, by omega, ?_, rfl⟩
      omega
    · simp [ple]
    · intro h; have := congrArg P3.y h; simp at this

lemma bookP_corners_iff {r : ℕ} (hr : 2 ≤ r) {u : P3} :
    u ∈ corners (bookP r) ↔ u ∈ bookP r ∧ u.x + u.y + u.z = r - 1 := by
  constructor
  · intro hc
    rw [mem_corners] at hc
    obtain ⟨huX, hu0, hmax⟩ := hc
    have hle := bookP_deg_le huX
    have hge : r - 1 ≤ u.x + u.y + u.z := by
      by_contra hnot
      have hlt : u.x + u.y + u.z < r - 1 := by omega
      obtain ⟨v, hvX, huv, hvne⟩ := bookP_exists_gt_of_deg_lt huX hlt
      exact hvne (hmax v hvX huv)
    exact ⟨huX, by omega⟩
  · rintro ⟨huX, hdeg⟩
    rw [mem_corners]
    have hle := bookP_deg_le huX
    have hu0 : u ≠ pzero := by
      intro h; rw [h] at hdeg; simp [pzero] at hdeg; omega
    refine ⟨huX, hu0, ?_⟩
    intro v hvX huv
    have hvle := bookP_deg_le hvX
    rcases huv with ⟨hx, hy, hz⟩
    apply P3.ext' <;> omega

lemma bookP_corners (r : ℕ) (hr : 2 ≤ r) : (corners (bookP r)).card = 2 * r - 1 := by
  classical
  let M1 : Finset P3 := (Finset.range r).image (fun i => (⟨i, 0, r - 1 - i⟩ : P3))
  let M2 : Finset P3 := (Finset.range r).image (fun j => (⟨0, j, r - 1 - j⟩ : P3))
  have hM1card : M1.card = r := by
    rw [show M1 = (Finset.range r).image (fun i => (⟨i, 0, r - 1 - i⟩ : P3)) from rfl]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      exact congrArg P3.x hab
  have hM2card : M2.card = r := by
    rw [show M2 = (Finset.range r).image (fun j => (⟨0, j, r - 1 - j⟩ : P3)) from rfl]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      exact congrArg P3.y hab
  have hinter : M1 ∩ M2 = {⟨0, 0, r - 1⟩} := by
    ext u
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Finset.mem_image] at h1 h2
      obtain ⟨i, hi, rfl⟩ := h1
      obtain ⟨j, hj, hji⟩ := h2
      have hix : i = 0 := by
        have := congrArg P3.x hji; simpa using this.symm
      subst hix
      have hjy : j = 0 := by
        have := congrArg P3.y hji; simpa using this
      subst hjy
      apply P3.ext' <;> simp
    · intro hu
      rw [hu]
      constructor
      · rw [Finset.mem_image]
        exact ⟨0, Finset.mem_range.mpr (by omega), by apply P3.ext' <;> simp⟩
      · rw [Finset.mem_image]
        exact ⟨0, Finset.mem_range.mpr (by omega), by apply P3.ext' <;> simp⟩
  have hcover : corners (bookP r) = M1 ∪ M2 := by
    ext u
    rw [bookP_corners_iff hr, Finset.mem_union]
    constructor
    · rintro ⟨huX, hdeg⟩
      rcases Finset.mem_union.mp huX with h1 | h2
      · left
        obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
        rw [Finset.mem_image]
        refine ⟨i, by simpa using hi, ?_⟩
        have hik : i + k = r - 1 := by simpa using hdeg
        have hk_eq : r - 1 - i = k := by omega
        apply P3.ext'
        · simp
        · simp
        · exact hk_eq
      · right
        obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
        rw [Finset.mem_image]
        refine ⟨j, by simpa using hj, ?_⟩
        have hjk : j + k = r - 1 := by simpa using hdeg
        have hk_eq : r - 1 - j = k := by omega
        apply P3.ext'
        · simp
        · simp
        · exact hk_eq
    · intro hu
      rcases hu with h1 | h2
      · rw [Finset.mem_image] at h1
        obtain ⟨i, hi, rfl⟩ := h1
        have hi' : i < r := by simpa using hi
        have hmem : (⟨i, 0, r - 1 - i⟩ : P3) ∈ bookP r := by
          apply Finset.mem_union_left
          refine mem_page1P.mpr ⟨i, r - 1 - i, hi', ?_, rfl⟩
          omega
        have hdeg : i + 0 + (r - 1 - i) = r - 1 := by omega
        exact ⟨hmem, by simpa using hdeg⟩
      · rw [Finset.mem_image] at h2
        obtain ⟨j, hj, rfl⟩ := h2
        have hj' : j < r := by simpa using hj
        have hmem : (⟨0, j, r - 1 - j⟩ : P3) ∈ bookP r := by
          apply Finset.mem_union_right
          refine mem_page2P.mpr ⟨j, r - 1 - j, hj', ?_, rfl⟩
          omega
        have hdeg : 0 + j + (r - 1 - j) = r - 1 := by omega
        exact ⟨hmem, by simpa using hdeg⟩
  have hunion := Finset.card_union_add_card_inter M1 M2
  rw [← hcover, hinter, Finset.card_singleton, hM1card, hM2card] at hunion
  omega

end


noncomputable section

/-! ## Infinite wild family Y_d = B_q ∪ {(1,1,0)} -/

def extraP : P3 := ⟨1, 1, 0⟩

def Yd (q : ℕ) : Finset P3 := bookP q ∪ {extraP}

lemma extraP_not_mem_bookP (q : ℕ) : extraP ∉ bookP q := by
  intro h
  rcases Finset.mem_union.mp h with h1 | h2
  · obtain ⟨i, k, hi, hk, heq⟩ := mem_page1P.mp h1
    have hy := congrArg P3.y heq
    simp [extraP] at hy
  · obtain ⟨j, k, hj, hk, heq⟩ := mem_page2P.mp h2
    have hx := congrArg P3.x heq
    simp [extraP] at hx

lemma Yd_card (q : ℕ) : (Yd q).card = q * q + 1 := by
  have hdisj : Disjoint (bookP q) ({extraP} : Finset P3) := by
    rw [Finset.disjoint_singleton_right]
    exact extraP_not_mem_bookP q
  rw [Yd, Finset.card_union_of_disjoint hdisj, bookP_card, Finset.card_singleton]

lemma pzero_mem_bookP (q : ℕ) (hq : 1 ≤ q) : pzero ∈ bookP q :=
  (bookP_isDivset q hq).1

lemma e1_mem_bookP (q : ℕ) (hq : 2 ≤ q) : (⟨1,0,0⟩ : P3) ∈ bookP q := by
  apply Finset.mem_union_left
  refine mem_page1P.mpr ⟨1, 0, by omega, ?_, rfl⟩
  omega

lemma e2_mem_bookP (q : ℕ) (hq : 2 ≤ q) : (⟨0,1,0⟩ : P3) ∈ bookP q := by
  apply Finset.mem_union_right
  refine mem_page2P.mpr ⟨1, 0, by omega, ?_, rfl⟩
  omega

lemma e3_mem_bookP (q : ℕ) (hq : 2 ≤ q) : (⟨0,0,1⟩ : P3) ∈ bookP q := by
  apply Finset.mem_union_left
  refine mem_page1P.mpr ⟨0, 1, by omega, ?_, rfl⟩
  omega

lemma Yd_isDivset (q : ℕ) (hq : 2 ≤ q) : IsDivset (Yd q) := by
  have hb : IsDivset (bookP q) := bookP_isDivset q (by omega)
  constructor
  · exact Finset.mem_union_left _ hb.1
  · intro u hu v hv
    rcases Finset.mem_union.mp hu with huB | huE
    · exact Finset.mem_union_left _ (hb.2 u huB v hv)
    · have hu_eq : u = extraP := Finset.mem_singleton.mp huE
      subst hu_eq
      simp only [extraP, ple] at hv
      rcases hv with ⟨hvx, hvy, hvz⟩
      have hvz0 : v.z = 0 := by omega
      by_cases hvx0 : v.x = 0
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine mem_page2P.mpr ⟨v.y, 0, by omega, ?_, ?_⟩
        · simp; omega
        · apply P3.ext' <;> simp [hvx0, hvz0]
      · have hvx1 : v.x = 1 := by omega
        by_cases hvy0 : v.y = 0
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          refine mem_page1P.mpr ⟨1, 0, by omega, ?_, ?_⟩
          · simp; omega
          · apply P3.ext' <;> simp [hvx1, hvy0, hvz0]
        · have hvy1 : v.y = 1 := by omega
          apply Finset.mem_union_right
          apply Finset.mem_singleton.mpr
          apply P3.ext' <;> simp [extraP, hvx1, hvy1, hvz0]

lemma Yd_n1 (q : ℕ) (hq : 2 ≤ q) : n1 (Yd q) = 3 := by
  have hset : (Yd q).filter (fun u => u.x + u.y + u.z = 1) =
      (bookP q).filter (fun u => u.x + u.y + u.z = 1) := by
    ext u
    constructor
    · intro hu
      obtain ⟨huY, hdeg⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp huY with hB | hE
      · exact Finset.mem_filter.mpr ⟨hB, hdeg⟩
      · have hEq : u = extraP := Finset.mem_singleton.mp hE
        rw [hEq] at hdeg
        simp [extraP] at hdeg
    · intro hu
      obtain ⟨hB, hdeg⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hB, hdeg⟩
  unfold n1
  rw [hset]
  exact bookP_n1 q hq

lemma Yd_Dcount (q : ℕ) (hq : 2 ≤ q) : Dcount (Yd q) = q * q - 3 := by
  have hdiv := Yd_isDivset q hq
  have hpart := card_degree_partition hdiv
  have hcard := Yd_card q
  have hn1 := Yd_n1 q hq
  omega

end

noncomputable section

/-! ### Degree bookkeeping and the low-degree set -/

lemma bookP_mono {r s : ℕ} (h : r ≤ s) : bookP r ⊆ bookP s := by
  intro u hu
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    exact Finset.mem_union_left _ (mem_page1P.mpr ⟨i, k, by omega, by omega, rfl⟩)
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    exact Finset.mem_union_right _ (mem_page2P.mpr ⟨j, k, by omega, by omega, rfl⟩)

lemma bookP_filter_deg_le (q r : ℕ) (hqr : r ≤ q) (hr : 1 ≤ r) :
    (bookP q).filter (fun u => u.x + u.y + u.z ≤ r - 1) = bookP r := by
  ext u
  constructor
  · intro hu
    obtain ⟨huB, hdeg⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp huB with h1 | h2
    · obtain ⟨i, kz, hi, hkz, rfl⟩ := mem_page1P.mp h1
      have hdeg' : i + kz ≤ r - 1 := by simpa using hdeg
      apply Finset.mem_union_left
      refine mem_page1P.mpr ⟨i, kz, by omega, by omega, rfl⟩
    · obtain ⟨j, kz, hj, hkz, rfl⟩ := mem_page2P.mp h2
      have hdeg' : j + kz ≤ r - 1 := by simpa using hdeg
      apply Finset.mem_union_right
      refine mem_page2P.mpr ⟨j, kz, by omega, by omega, rfl⟩
  · intro hu
    refine Finset.mem_filter.mpr ⟨bookP_mono hqr hu, ?_⟩
    exact bookP_deg_le hu

lemma bookP_ne_zero_deg_pos {q : ℕ} {u : P3} (hu : u ∈ bookP q) (hu0 : u ≠ pzero) :
    1 ≤ u.x + u.y + u.z := by
  by_contra h
  have hsum : u.x + u.y + u.z = 0 := by omega
  apply hu0
  apply P3.ext' <;> simp [pzero] <;> omega

lemma bookP_low_card (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    ((bookP q).filter (fun u => 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1)).card
      = k * k - 1 := by
  have hkq : k ≤ q := by omega
  let A : Finset P3 := (bookP q).filter (fun u => u.x + u.y + u.z ≤ k - 1)
  have hA : A = bookP k := bookP_filter_deg_le q k hkq (by omega)
  have hset : (bookP q).filter (fun u => 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1)
      = A.erase pzero := by
    ext u
    constructor
    · intro hu
      obtain ⟨huB, h1, h2⟩ := Finset.mem_filter.mp hu
      have huA : u ∈ A := Finset.mem_filter.mpr ⟨huB, h2⟩
      have hu0 : u ≠ pzero := by
        intro h; rw [h] at h1; simp [pzero] at h1
      exact Finset.mem_erase.mpr ⟨hu0, huA⟩
    · intro hu
      obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
      obtain ⟨huB, h2⟩ := Finset.mem_filter.mp huA
      exact Finset.mem_filter.mpr ⟨huB, bookP_ne_zero_deg_pos huB hu0, h2⟩
  have hp0A : pzero ∈ A := by
    rw [hA]
    exact pzero_mem_bookP k (by omega)
  rw [hset, Finset.card_erase_of_mem hp0A, hA, bookP_card]

end

noncomputable section

/-! ### The mate involution on the low-degree vertices -/

def mateP (q : ℕ) (u : P3) : P3 :=
  if u.y = 0 then ⟨u.x, 0, q - 1 - (u.x + u.y + u.z) - u.x⟩
  else ⟨0, u.y, q - 1 - (u.x + u.y + u.z) - u.y⟩

def lowP (q k : ℕ) : Finset P3 :=
  (bookP q).filter (fun u => 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1)

lemma bookP_x_eq_zero_of_y_ne {q : ℕ} {u : P3} (hu : u ∈ bookP q) (hy : u.y ≠ 0) : u.x = 0 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, kz, hi, hk, rfl⟩ := mem_page1P.mp h1
    simp at hy
  · obtain ⟨j, kz, hj, hk, rfl⟩ := mem_page2P.mp h2
    rfl

lemma bookP_y_eq_zero_of_x_ne {q : ℕ} {u : P3} (hu : u ∈ bookP q) (hx : u.x ≠ 0) : u.y = 0 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, kz, hi, hk, rfl⟩ := mem_page1P.mp h1
    rfl
  · obtain ⟨j, kz, hj, hk, rfl⟩ := mem_page2P.mp h2
    simp at hx

lemma mateP_mem_bookP (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    mateP q u ∈ bookP q := by
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  by_cases hy : u.y = 0
  · unfold mateP
    rw [if_pos hy]
    apply Finset.mem_union_left
    refine mem_page1P.mpr ⟨u.x, q - 1 - (u.x + u.y + u.z) - u.x, ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [hy]
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    unfold mateP
    rw [if_neg hy]
    apply Finset.mem_union_right
    refine mem_page2P.mpr ⟨u.y, q - 1 - (u.x + u.y + u.z) - u.y, ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [hxu0]

lemma mateP_deg (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    (mateP q u).x + (mateP q u).y + (mateP q u).z
      = q - 1 - (u.x + u.y + u.z) := by
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  by_cases hy : u.y = 0
  · unfold mateP
    rw [if_pos hy]
    simp only [hy] at *
    omega
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    unfold mateP
    rw [if_neg hy]
    simp only [hxu0] at *
    omega

lemma mateP_invol (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    mateP q (mateP q u) = u := by
  have hbmem := mateP_mem_bookP q k hq hk hu h2
  have hbdeg := mateP_deg q k hq hk hu h2
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  set v : P3 := mateP q u with hv
  have hvdeg : v.x + v.y + v.z = q - 1 - (u.x + u.y + u.z) := by
    rw [hv]; exact hbdeg
  change mateP q v = u
  by_cases hy : u.y = 0
  · have hvy : v.y = 0 := by rw [hv]; unfold mateP; rw [if_pos hy]
    have hvx : v.x = u.x := by rw [hv]; unfold mateP; rw [if_pos hy]
    have hz2 : (mateP q v).z = q - 1 - (v.x + v.y + v.z) - v.x := by
      unfold mateP; rw [if_pos hvy]
    apply P3.ext'
    · unfold mateP; rw [if_pos hvy, hvx]
    · unfold mateP; rw [if_pos hvy]; simp [hy]
    · rw [hz2, hvdeg, hvx]
      simp only [hy] at *
      omega
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    have hvy : v.y = u.y := by rw [hv]; unfold mateP; rw [if_neg hy]
    have hvyn : v.y ≠ 0 := by rw [hvy]; exact hy
    have hvx : v.x = 0 := by rw [hv]; unfold mateP; rw [if_neg hy]
    have hz2 : (mateP q v).z = q - 1 - (v.x + v.y + v.z) - v.y := by
      unfold mateP; rw [if_neg hvyn]
    apply P3.ext'
    · unfold mateP; rw [if_neg hvyn, hvx]
      simp [hxu0]
    · unfold mateP; rw [if_neg hvyn]
      exact hvy
    · rw [hz2, hvdeg, hvy]
      simp only [hxu0] at *
      omega

lemma mateP_not_low (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    mateP q u ∉ lowP q k := by
  intro hmem
  obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp hmem
  have hbd := mateP_deg q k hq hk hu h2
  omega

lemma mateP_sum_mem_bookP (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h1 : 1 ≤ u.x + u.y + u.z) (h2 : u.x + u.y + u.z ≤ k - 1) :
    padd u (mateP q u) ∈ bookP q := by
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  by_cases hy : u.y = 0
  · apply Finset.mem_union_left
    unfold mateP
    rw [if_pos hy]
    refine mem_page1P.mpr ⟨u.x + u.x, q - 1 - (u.x + u.x), ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [padd, hy] <;> omega
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    apply Finset.mem_union_right
    unfold mateP
    rw [if_neg hy]
    refine mem_page2P.mpr ⟨u.y + u.y, q - 1 - (u.y + u.y), ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [padd, hy, hxu0] <;> omega

end

noncomputable section

lemma lowP_props {q k : ℕ} {u : P3} (hu : u ∈ lowP q k) :
    u ∈ bookP q ∧ 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1 := by
  obtain ⟨hb, h1, h2⟩ := Finset.mem_filter.mp hu
  exact ⟨hb, h1, h2⟩

lemma mateP_mem_bookP_of_low (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ lowP q k) : mateP q u ∈ bookP q := by
  obtain ⟨hb, h1, h2⟩ := lowP_props hu
  exact mateP_mem_bookP q k hq hk hb h2

lemma mateP_deg_ge_of_low (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ lowP q k) : k ≤ (mateP q u).x + (mateP q u).y + (mateP q u).z := by
  obtain ⟨hb, h1, h2⟩ := lowP_props hu
  have hd := mateP_deg q k hq hk hb h2
  omega

lemma Yd_lower_matching (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    ∃ M : LoopyMatching (Yd q), M.S.card = 2 * (k * k - 1) := by
  classical
  let L : Finset P3 := lowP q k
  let T : Finset P3 := L.image (mateP q)
  have hLcard : L.card = k * k - 1 := bookP_low_card q k hq hk
  have hinj : Set.InjOn (mateP q) (L : Set P3) := by
    intro u hu v hv huv
    have huL : u ∈ lowP q k := Finset.mem_coe.mp hu
    have hvL : v ∈ lowP q k := Finset.mem_coe.mp hv
    obtain ⟨hub, _, h2u⟩ := lowP_props huL
    obtain ⟨hvb, _, h2v⟩ := lowP_props hvL
    have hiu := mateP_invol q k hq hk hub h2u
    have hiv := mateP_invol q k hq hk hvb h2v
    rw [← hiu, ← hiv, huv]
  have hTcard : T.card = L.card := Finset.card_image_of_injOn hinj
  have hdisj : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro u huL huT
    obtain ⟨v, hvL, hvu⟩ := Finset.mem_image.mp huT
    obtain ⟨hvb, _, h2v⟩ := lowP_props hvL
    have hnot := mateP_not_low q k hq hk hvb h2v
    rw [hvu] at hnot
    exact hnot huL
  let S : Finset P3 := L ∪ T
  have hScard : S.card = 2 * (k * k - 1) := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hLcard]
    omega
  have hSbook : ∀ w ∈ S, w ∈ bookP q := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact (lowP_props hwL).1
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      rw [← hvw]
      exact mateP_mem_bookP_of_low q k hq hk hvL
  have hSpos : ∀ w ∈ S, 1 ≤ w.x + w.y + w.z := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact (lowP_props hwL).2.1
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hge := mateP_deg_ge_of_low q k hq hk hvL
      rw [← hvw]
      omega
  have hS0 : ∀ w ∈ S, w ≠ pzero := by
    intro w hw hzero
    have hdeg := hSpos w hw
    rw [hzero] at hdeg
    simp [pzero] at hdeg
  have hpartner_mem : ∀ w ∈ S, mateP q w ∈ S := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨w, hwL, rfl⟩
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hinv := mateP_invol q k hq hk (lowP_props hvL).1 (lowP_props hvL).2.2
      apply Finset.mem_union_left
      rw [← hvw]
      rw [hinv]
      exact hvL
  have hinvol : ∀ w ∈ S, mateP q (mateP q w) = w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact mateP_invol q k hq hk (lowP_props hwL).1 (lowP_props hwL).2.2
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hinv := mateP_invol q k hq hk (lowP_props hvL).1 (lowP_props hvL).2.2
      rw [← hvw]
      rw [hinv]
  have hsum : ∀ w ∈ S, padd w (mateP q w) ∈ Yd q := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · have hwb := hSbook w hw
      have h1 := (lowP_props hwL).2.1
      have h2 := (lowP_props hwL).2.2
      have hsm := mateP_sum_mem_bookP q k hq hk hwb h1 h2
      exact Finset.mem_union_left _ hsm
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hinv := mateP_invol q k hq hk (lowP_props hvL).1 (lowP_props hvL).2.2
      have hmate : mateP q w = v := by
        rw [← hvw]
        exact hinv
      have hsm := mateP_sum_mem_bookP q k hq hk (lowP_props hvL).1
        (lowP_props hvL).2.1 (lowP_props hvL).2.2
      have heq : padd w (mateP q w) = padd v (mateP q v) := by
        rw [hmate]
        rw [← hvw]
        exact (padd_comm v (mateP q v)).symm
      rw [heq]
      exact Finset.mem_union_left _ hsm
  let M : LoopyMatching (Yd q) := {
    S := S
    partner := fun w => mateP q w
    hS := by
      intro w hw
      exact Finset.mem_union_left _ (hSbook w hw)
    hS0 := hS0
    hpartner := hpartner_mem
    hinvol := hinvol
    hsum := hsum }
  exact ⟨M, hScard⟩

end

noncomputable section

lemma bookP_add_eq_extraP {q : ℕ} {u v : P3}
    (hu : u ∈ bookP q) (hv : v ∈ bookP q) (h : padd u v = extraP) :
    (u = ⟨1,0,0⟩ ∧ v = ⟨0,1,0⟩) ∨ (u = ⟨0,1,0⟩ ∧ v = ⟨1,0,0⟩) := by
  have hx : u.x + v.x = 1 := by simpa [padd, extraP] using congrArg P3.x h
  have hy : u.y + v.y = 1 := by simpa [padd, extraP] using congrArg P3.y h
  have hz : u.z + v.z = 0 := by simpa [padd, extraP] using congrArg P3.z h
  have huz : u.z = 0 := by omega
  have hvz : v.z = 0 := by omega
  rcases Finset.mem_union.mp hu with hu1 | hu2
  · obtain ⟨i, kz, hi, hk, rfl⟩ := mem_page1P.mp hu1
    simp only [P3.x, P3.y, P3.z] at hx hy hz
    have hvy : v.y = 1 := by omega
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨i', kz', hi', hk', rfl⟩ := mem_page1P.mp hv1
      simp at hvy
    · obtain ⟨j', kz', hj', hk', rfl⟩ := mem_page2P.mp hv2
      simp only [P3.x, P3.y, P3.z] at hx hy hz
      left
      apply And.intro
      · apply P3.ext' <;> simp <;> omega
      · apply P3.ext' <;> simp <;> omega
  · obtain ⟨j, kz, hj, hk, rfl⟩ := mem_page2P.mp hu2
    simp only [P3.x, P3.y, P3.z] at hx hy hz
    have hvx : v.x = 1 := by omega
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨i', kz', hi', hk', rfl⟩ := mem_page1P.mp hv1
      simp only [P3.x, P3.y, P3.z] at hx hy hz
      right
      apply And.intro
      · apply P3.ext' <;> simp <;> omega
      · apply P3.ext' <;> simp <;> omega
    · obtain ⟨j', kz', hj', hk', rfl⟩ := mem_page2P.mp hv2
      simp at hvx

lemma LoopyMatching.mem_bookP_of_Yd {q : ℕ} (M : LoopyMatching (Yd q)) {u : P3}
    (hu : u ∈ M.S) : u ∈ bookP q := by
  rcases Finset.mem_union.mp (M.hS u hu) with hB | hE
  · exact hB
  · exfalso
    have hu_eq : u = extraP := Finset.mem_singleton.mp hE
    subst hu_eq
    set v : P3 := M.partner extraP with hv
    have hvS : v ∈ M.S := M.hpartner extraP hu
    have hv0 : v ≠ pzero := M.hS0 v hvS
    have hsumY : padd extraP v ∈ Yd q := M.hsum extraP hu
    rcases Finset.mem_union.mp hsumY with hsumB | hsumE
    · rcases Finset.mem_union.mp hsumB with h1 | h2
      · obtain ⟨i, kz, hi, hk, heq⟩ := mem_page1P.mp h1
        have hy := congrArg P3.y heq
        simp [padd, extraP] at hy
      · obtain ⟨j, kz, hj, hk, heq⟩ := mem_page2P.mp h2
        have hx := congrArg P3.x heq
        simp [padd, extraP] at hx
    · have heq : padd extraP v = extraP := Finset.mem_singleton.mp hsumE
      apply hv0
      apply P3.ext' <;> simp [pzero]
      · have := congrArg P3.x heq; simp [padd, extraP] at this; omega
      · have := congrArg P3.y heq; simp [padd, extraP] at this; omega
      · have := congrArg P3.z heq; simp [padd, extraP] at this; omega

lemma Yd_upper_bound (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k)
    (M : LoopyMatching (Yd q)) : M.S.card ≤ 2 * (k * k - 1) := by
  classical
  let SL : Finset P3 := M.S.filter (fun u => u.x + u.y + u.z ≤ k - 1)
  let SH : Finset P3 := M.S.filter (fun u => ¬ u.x + u.y + u.z ≤ k - 1)
  have hsplit : SL.card + SH.card = M.S.card := by
    dsimp [SL, SH]
    rw [Finset.card_filter_add_card_filter_not]
  have hSLlow : SL ⊆ lowP q k := by
    intro u hu
    obtain ⟨huS, hle⟩ := Finset.mem_filter.mp hu
    have hb := M.mem_bookP_of_Yd huS
    have hne0 : u ≠ pzero := M.hS0 u huS
    have hpos := bookP_ne_zero_deg_pos hb hne0
    exact Finset.mem_filter.mpr ⟨hb, hpos, hle⟩
  have hSLcard : SL.card ≤ k * k - 1 := by
    have h1 := Finset.card_le_card hSLlow
    have h2 : (lowP q k).card = k * k - 1 := bookP_low_card q k hq hk
    omega
  have hSH : ∀ u ∈ SH, k ≤ u.x + u.y + u.z := by
    intro u hu
    obtain ⟨huS, hnot⟩ := Finset.mem_filter.mp hu
    omega
  have hmaps : Set.MapsTo M.partner (SH : Set P3) (SL : Set P3) := by
    intro u hu
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have huk : k ≤ u.x + u.y + u.z := hSH u (Finset.mem_coe.mp hu)
    have hub := M.mem_bookP_of_Yd huS
    have hvb : M.partner u ∈ bookP q :=
      M.mem_bookP_of_Yd (M.hpartner u huS)
    have hvS : M.partner u ∈ M.S := M.hpartner u huS
    have hv0 : M.partner u ≠ pzero := M.hS0 _ hvS
    have hvpos := bookP_ne_zero_deg_pos hvb hv0
    have hsumY := M.hsum u huS
    have hdegadd : (padd u (M.partner u)).x + (padd u (M.partner u)).y
        + (padd u (M.partner u)).z
        = (u.x + u.y + u.z) + (M.partner u).x + (M.partner u).y + (M.partner u).z := by
      simp [padd]; omega
    have hvle : (M.partner u).x + (M.partner u).y + (M.partner u).z ≤ k - 1 := by
      rcases Finset.mem_union.mp hsumY with hsumB | hsumE
      · have hble := bookP_deg_le hsumB
        omega
      · have heq : padd u (M.partner u) = extraP := Finset.mem_singleton.mp hsumE
        rcases bookP_add_eq_extraP hub hvb heq with ⟨hu1, _⟩ | ⟨hu2, _⟩
        · rw [hu1] at huk; simp at huk; omega
        · rw [hu2] at huk; simp at huk; omega
    have hmem : M.partner u ∈ SL :=
      Finset.mem_filter.mpr ⟨hvS, hvle⟩
    exact Finset.mem_coe.mpr hmem
  have hinj : Set.InjOn M.partner (SH : Set P3) := by
    intro u hu v hv huv
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hvS : v ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    rw [← M.hinvol u huS, ← M.hinvol v hvS, huv]
  have hSHle : SH.card ≤ SL.card :=
    Finset.card_le_card_of_injOn M.partner hmaps hinj
  omega

end

noncomputable section

lemma two_k_sq_sub_four_div (k : ℕ) (hk : 1 ≤ k) :
    ((2 * k) * (2 * k) - 4) / 2 = 2 * (k * k - 1) := by
  have hkk : 1 ≤ k * k := by nlinarith
  have hdiv : (2 * k) * (2 * k) - 4 = 2 * (2 * (k * k - 1)) := by
    have h4 : (2 * k) * (2 * k) = 4 * (k * k) := by ring
    omega
  rw [hdiv]
  exact Nat.mul_div_cancel_left (2 * (k * k - 1)) (by norm_num : 0 < 2)

theorem Yd_vm (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    vm (Yd q) = (q * q - 4) / 2 := by
  have hlow := Yd_lower_matching q k hq hk
  obtain ⟨M, hM⟩ := hlow
  have hvm_ge : 2 * (k * k - 1) ≤ vm (Yd q) := by
    rw [← hM]
    exact le_vm M
  have hvm_le : vm (Yd q) ≤ 2 * (k * k - 1) := by
    apply vm_le_of_forall
    intro M
    exact Yd_upper_bound q k hq hk M
  have hvm_eq : vm (Yd q) = 2 * (k * k - 1) := le_antisymm hvm_le hvm_ge
  rw [hvm_eq]
  subst q
  exact (two_k_sq_sub_four_div k (by omega)).symm

theorem Yd_margin (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    margin (Yd q) = -2 := by
  subst q
  have hk1 : 2 ≤ 2 * k := by omega
  have hvm := Yd_vm (2 * k) k rfl hk
  unfold margin
  rw [Yd_n1 (2 * k) hk1, Yd_Dcount (2 * k) hk1, hvm]
  have hdiv : ((2 * k) * (2 * k) - 4) / 2 = 2 * (k * k - 1) :=
    two_k_sq_sub_four_div k (by omega)
  rw [hdiv]
  have h3 : 3 ≤ (2 * k) * (2 * k) := by nlinarith
  have hcastD : (((2 * k) * (2 * k) - 3 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) ^ 2 - 3 := by
    rw [Nat.cast_sub h3]
    push_cast
    ring
  rw [hcastD]
  have hkk : 1 ≤ k * k := by nlinarith
  have hcastV : ((2 * (k * k - 1) : ℕ) : ℤ) = 2 * ((k : ℤ) ^ 2 - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hkk]
    push_cast
    ring
  rw [hcastV]
  push_cast
  ring

end


noncomputable section

/-! ### Power sums and triangular sums over ℤ -/

lemma int_sum_range_id (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma int_sum_range_sq (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (i : ℤ) ^ 2)
      = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma int_sum_range_cube (n : ℕ) :
    4 * (∑ i ∈ Finset.range n, (i : ℤ) ^ 3)
      = ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

def triSum (n q : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range q,
    ∑ k ∈ Finset.range (q - i), (x * (i : ℤ) + y * (k : ℤ)) ^ n

lemma triSum_succ (n q : ℕ) (x y : ℤ) :
    triSum n (q + 1) x y
      = triSum n q x y
        + ∑ i ∈ Finset.range (q + 1),
            (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n := by
  unfold triSum
  have hsplit :
      (∑ i ∈ Finset.range (q + 1),
          ∑ k ∈ Finset.range (q + 1 - i), (x * (i : ℤ) + y * (k : ℤ)) ^ n)
        = (∑ i ∈ Finset.range q,
              ∑ k ∈ Finset.range (q - i), (x * (i : ℤ) + y * (k : ℤ)) ^ n)
          + (∑ i ∈ Finset.range q,
              (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n)
          + (x * (q : ℤ)) ^ n := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ k ∈ Finset.range (q + 1 - q), (x * (q : ℤ) + y * (k : ℤ)) ^ n)
        = (x * (q : ℤ)) ^ n := by
      rw [show q + 1 - q = 1 by omega, Finset.sum_range_one]
      simp
    rw [hlast]
    rw [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i < q := Finset.mem_range.mp hi
    rw [show q + 1 - i = (q - i) + 1 by omega, Finset.sum_range_succ]
    congr 1
    rw [Nat.cast_sub (le_of_lt hiq)]
  have hdiag :
      (∑ i ∈ Finset.range (q + 1),
          (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n)
        = (∑ i ∈ Finset.range q,
              (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n)
          + (x * (q : ℤ)) ^ n := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit, hdiag]
  ring

end


noncomputable section

lemma sum_range_affine_one (N : ℕ) (A B : ℤ) :
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B))
      = A * (∑ i ∈ Finset.range N, (i : ℤ)) + B * (N : ℤ) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

lemma sum_range_affine_sq (N : ℕ) (A B : ℤ) :
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 2)
      = A ^ 2 * (∑ i ∈ Finset.range N, (i : ℤ) ^ 2)
        + (2 * A * B) * (∑ i ∈ Finset.range N, (i : ℤ))
        + B ^ 2 * (N : ℤ) := by
  calc
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 2)
        = ∑ i ∈ Finset.range N,
            (A ^ 2 * (i : ℤ) ^ 2 + (2 * A * B) * (i : ℤ) + B ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i ∈ Finset.range N, A ^ 2 * (i : ℤ) ^ 2)
          + (∑ i ∈ Finset.range N, (2 * A * B) * (i : ℤ))
          + (∑ i ∈ Finset.range N, B ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring

lemma sum_range_affine_cube (N : ℕ) (A B : ℤ) :
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 3)
      = A ^ 3 * (∑ i ∈ Finset.range N, (i : ℤ) ^ 3)
        + (3 * A ^ 2 * B) * (∑ i ∈ Finset.range N, (i : ℤ) ^ 2)
        + (3 * A * B ^ 2) * (∑ i ∈ Finset.range N, (i : ℤ))
        + B ^ 3 * (N : ℤ) := by
  calc
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 3)
        = ∑ i ∈ Finset.range N,
            (A ^ 3 * (i : ℤ) ^ 3 + (3 * A ^ 2 * B) * (i : ℤ) ^ 2
              + (3 * A * B ^ 2) * (i : ℤ) + B ^ 3) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i ∈ Finset.range N, A ^ 3 * (i : ℤ) ^ 3)
          + (∑ i ∈ Finset.range N, (3 * A ^ 2 * B) * (i : ℤ) ^ 2)
          + (∑ i ∈ Finset.range N, (3 * A * B ^ 2) * (i : ℤ))
          + (∑ i ∈ Finset.range N, B ^ 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          ring

lemma diag_sum_one (q : ℕ) (x y : ℤ) :
    2 * (∑ i ∈ Finset.range (q + 1),
        (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 1)
      = (q : ℤ) * ((q : ℤ) + 1) * (x + y) := by
  have hterm : ∀ i : ℕ,
      (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 1
        = (x - y) * (i : ℤ) + (y * (q : ℤ)) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  rw [sum_range_affine_one]
  have hS := int_sum_range_id (q + 1)
  push_cast at hS ⊢
  linear_combination (x - y) * hS

lemma diag_sum_sq (q : ℕ) (x y : ℤ) :
    6 * (∑ i ∈ Finset.range (q + 1),
        (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 2)
      = (q : ℤ) * ((q : ℤ) + 1) *
          (2 * (q : ℤ) * x ^ 2 + 2 * (q : ℤ) * x * y + 2 * (q : ℤ) * y ^ 2
            + x ^ 2 - 2 * x * y + y ^ 2) := by
  have hterm : ∀ i : ℕ,
      (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 2
        = ((x - y) * (i : ℤ) + (y * (q : ℤ))) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  rw [sum_range_affine_sq]
  have hS1 := int_sum_range_id (q + 1)
  have hS2 := int_sum_range_sq (q + 1)
  push_cast at hS1 hS2 ⊢
  linear_combination
    ((x - y) ^ 2) * hS2 + (6 * (x - y) * (y * (q : ℤ))) * hS1

lemma diag_sum_cube (q : ℕ) (x y : ℤ) :
    4 * (∑ i ∈ Finset.range (q + 1),
        (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 3)
      = (q : ℤ) ^ 2 * ((q : ℤ) + 1) * (x + y) *
          ((q : ℤ) * x ^ 2 + (q : ℤ) * y ^ 2 + x ^ 2 - 2 * x * y + y ^ 2) := by
  have hterm : ∀ i : ℕ,
      (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 3
        = ((x - y) * (i : ℤ) + (y * (q : ℤ))) ^ 3 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  rw [sum_range_affine_cube]
  have hS1 := int_sum_range_id (q + 1)
  have hS2 := int_sum_range_sq (q + 1)
  have hS3 := int_sum_range_cube (q + 1)
  push_cast at hS1 hS2 hS3 ⊢
  linear_combination
    ((x - y) ^ 3) * hS3
    + (2 * (x - y) ^ 2 * (y * (q : ℤ))) * hS2
    + (6 * (x - y) * (y * (q : ℤ)) ^ 2) * hS1

end

noncomputable section

lemma triSum_one (q : ℕ) (x y : ℤ) :
    6 * triSum 1 q x y = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (x + y) := by
  induction q with
  | zero => simp [triSum]
  | succ q ih =>
      rw [triSum_succ, mul_add, ih]
      have hd := diag_sum_one q x y
      push_cast at hd ⊢
      linear_combination 3 * hd

lemma triSum_two (q : ℕ) (x y : ℤ) :
    12 * triSum 2 q x y
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1)
          * ((q : ℤ) * (x ^ 2 + x * y + y ^ 2) - 2 * x * y) := by
  induction q with
  | zero => simp [triSum]
  | succ q ih =>
      rw [triSum_succ, mul_add, ih]
      have hd := diag_sum_sq q x y
      push_cast at hd ⊢
      linear_combination 2 * hd

lemma triSum_three (q : ℕ) (x y : ℤ) :
    120 * triSum 3 q x y
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (x + y)
          * (6 * (q : ℤ) ^ 2 * (x ^ 2 + y ^ 2) - 4 * (x ^ 2 + y ^ 2)
            - 15 * (q : ℤ) * x * y + 10 * x * y) := by
  induction q with
  | zero => simp [triSum]
  | succ q ih =>
      rw [triSum_succ, mul_add, ih]
      have hd := diag_sum_cube q x y
      push_cast at hd ⊢
      linear_combination 30 * hd

end
