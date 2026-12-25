import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper33FiniteDefs

/-!
# Paper 33, Proposition `prop:reduction`

Reduction of three-variable residue-injection tameness to `|X₁| = 3`.
The cases `|X₁| = 0` and `|X₁| = 1` are proved unconditionally here
(univariate chains).  The case `|X₁| = 2` is the two-variable case of RIT,
which is formalized in Paper 32 (`NumericalSemigroup.Paper32.cor_rit_n2`,
`results/formalization-paper32.md`); here it enters as an explicit recalled
hypothesis `TwoVarRITOnP3` (never an axiom).

No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

/-- The three coordinate unit vectors. -/
def fe1 : P3 := ⟨1, 0, 0⟩
def fe2 : P3 := ⟨0, 1, 0⟩
def fe3 : P3 := ⟨0, 0, 1⟩

lemma mem_n1_iff {X : Finset P3} {u : P3} :
    u ∈ X ∧ u.x + u.y + u.z = 1 ↔ u ∈ X ∧ u ∈ ({fe1, fe2, fe3} : Finset P3) := by
  constructor
  · rintro ⟨huX, hu1⟩
    refine ⟨huX, ?_⟩
    have hcases : (u.x = 1 ∧ u.y = 0 ∧ u.z = 0) ∨
        (u.x = 0 ∧ u.y = 1 ∧ u.z = 0) ∨ (u.x = 0 ∧ u.y = 0 ∧ u.z = 1) := by omega
    rcases hcases with h | h | h
    · have : u = fe1 := by apply P3.ext' <;> simp [fe1, h.1, h.2.1, h.2.2]
      simp [this]
    · have : u = fe2 := by apply P3.ext' <;> simp [fe2, h.1, h.2.1, h.2.2]
      simp [this]
    · have : u = fe3 := by apply P3.ext' <;> simp [fe3, h.1, h.2.1, h.2.2]
      simp [this]
  · rintro ⟨huX, hu⟩
    refine ⟨huX, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [fe1, fe2, fe3]

/-- A concrete one-dimensional axis model inside `P3`. -/
structure AxisModel where
  coord : P3 → ℕ
  emb : ℕ → P3
  emb_inj : Function.Injective emb
  emb_coord : ∀ k, coord (emb k) = k
  emb_zero : emb 0 = pzero
  emb_add : ∀ a b, padd (emb a) (emb b) = emb (a + b)
  ple_iff : ∀ a b, ple (emb a) (emb b) ↔ a ≤ b
  coord_add : ∀ u v, coord (padd u v) = coord u + coord v
  emb_ne_zero : ∀ k, 1 ≤ k → emb k ≠ pzero

/-- The x-axis model `k ↦ (k,0,0)`. -/
def axisX : AxisModel where
  coord := fun u => u.x
  emb := fun k => ⟨k, 0, 0⟩
  emb_inj := by intro a b h; have := congrArg P3.x h; simpa using this
  emb_coord := by intro k; rfl
  emb_zero := rfl
  emb_add := by intro a b; apply P3.ext' <;> simp [padd]
  ple_iff := by intro a b; simp [ple]
  coord_add := by intro u v; simp [padd]
  emb_ne_zero := by intro k hk h; have := congrArg P3.x h; simp [pzero] at this; omega

/-- The y-axis model `k ↦ (0,k,0)`. -/
def axisY : AxisModel where
  coord := fun u => u.y
  emb := fun k => ⟨0, k, 0⟩
  emb_inj := by intro a b h; have := congrArg P3.y h; simpa using this
  emb_coord := by intro k; rfl
  emb_zero := rfl
  emb_add := by intro a b; apply P3.ext' <;> simp [padd]
  ple_iff := by intro a b; simp [ple]
  coord_add := by intro u v; simp [padd]
  emb_ne_zero := by intro k hk h; have := congrArg P3.y h; simp [pzero] at this; omega

/-- The z-axis model `k ↦ (0,0,k)`. -/
def axisZ : AxisModel where
  coord := fun u => u.z
  emb := fun k => ⟨0, 0, k⟩
  emb_inj := by intro a b h; have := congrArg P3.z h; simpa using this
  emb_coord := by intro k; rfl
  emb_zero := rfl
  emb_add := by intro a b; apply P3.ext' <;> simp [padd]
  ple_iff := by intro a b; simp [ple]
  coord_add := by intro u v; simp [padd]
  emb_ne_zero := by intro k hk h; have := congrArg P3.z h; simp [pzero] at this; omega

/-- A finite downward-closed subset of `ℕ` of cardinal `m` is `range m`. -/
lemma downclosed_eq_range {S : Finset ℕ} (hdown : ∀ k ∈ S, ∀ l, l ≤ k → l ∈ S) :
    S = Finset.range S.card := by
  have hmem : ∀ k ∈ S, k < S.card := by
    intro k hk
    have hsub : Finset.range (k + 1) ⊆ S := by
      intro l hl
      rw [Finset.mem_range] at hl
      exact hdown k hk l (by omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  ext k
  rw [Finset.mem_range]
  constructor
  · intro hk; exact hmem k hk
  · intro hk
    by_contra hnot
    have hsub : S ⊆ Finset.range k := by
      intro l hl
      rw [Finset.mem_range]
      by_contra hge
      exact hnot (hdown l hl k (by omega))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

/-- A one-dimensional chain `X` supported on the axis of `A` with `n1 X = 1`
satisfies `vm X = Dcount X` and the RIT equality for that chain. -/
lemma axis_chain_rit (A : AxisModel) (X : Finset P3) (hX : IsDivset X)
    (hsupp : ∀ u ∈ X, u = A.emb (A.coord u))
    (hn1 : n1 X = 1) :
    vm X = Dcount X ∧ (n1 X + 1) * vm X ≥ 2 * Dcount X := by
  classical
  let S : Finset ℕ := X.image A.coord
  have hS_card : S.card = X.card := by
    refine Finset.card_image_of_injOn ?_
    intro u hu v hv huv
    have huX : u ∈ X := Finset.mem_coe.mp hu
    have hvX : v ∈ X := Finset.mem_coe.mp hv
    have hu_eq : u = A.emb (A.coord u) := hsupp u huX
    have hv_eq : v = A.emb (A.coord v) := hsupp v hvX
    rw [hu_eq, hv_eq, huv]
  have hpcoord : ∀ u, u = A.emb 0 → A.coord u = 0 := by
    intro u hu
    rw [hu, A.emb_coord]
  have h0S : 0 ∈ S := by
    have hp0 : A.coord pzero = 0 := by
      rw [← A.emb_zero, A.emb_coord]
    exact Finset.mem_image.mpr ⟨pzero, hX.1, hp0⟩
  have hdownS : ∀ k ∈ S, ∀ l, l ≤ k → l ∈ S := by
    intro k hk l hl
    rcases Finset.mem_image.mp hk with ⟨u, huX, rfl⟩
    have hu_eq : u = A.emb (A.coord u) := hsupp u huX
    have hle : ple (A.emb l) u := by
      rw [hu_eq]; exact (A.ple_iff l (A.coord u)).2 hl
    have hmem : A.emb l ∈ X := hX.2 u huX (A.emb l) hle
    exact Finset.mem_image.mpr ⟨A.emb l, hmem, A.emb_coord l⟩
  have hS_range : S = Finset.range X.card := by
    rw [← hS_card]
    exact downclosed_eq_range hdownS
  have hX_eq : X = (Finset.range X.card).image A.emb := by
    ext u
    constructor
    · intro huX
      rw [hsupp u huX]
      rw [Finset.mem_image]
      refine ⟨A.coord u, ?_, rfl⟩
      rw [Finset.mem_range]
      have : A.coord u ∈ S := Finset.mem_image.mpr ⟨u, huX, rfl⟩
      rw [hS_range] at this
      exact Finset.mem_range.mp this
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hkS : k ∈ Finset.range X.card := Finset.mem_range.mpr hk
      rw [← hS_range] at hkS
      rcases Finset.mem_image.mp hkS with ⟨v, hvX, hvk⟩
      have : A.emb k = v := by rw [← hvk, ← hsupp v hvX]
      rw [this]; exact hvX
  have hmem_emb : ∀ k, A.emb k ∈ X ↔ k < X.card := by
    intro k
    conv_lhs => rw [hX_eq]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hjk⟩
      have := A.emb_inj hjk
      omega
    · intro hk; exact ⟨k, hk, rfl⟩
  have hm2 : 2 ≤ X.card := by
    have hpos : 0 < (X.filter (fun u => u.x + u.y + u.z = 1)).card := by
      rw [← n1, hn1]; norm_num
    rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
    rw [Finset.mem_filter] at hu
    have hne : u ≠ pzero := by
      intro h; rw [h] at hu; simp [pzero] at hu
    have huX : u ∈ X := hu.1
    have hsub : ({pzero, u} : Finset P3) ⊆ X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hX.1
      · exact huX
    have hcard := Finset.card_le_card hsub
    have h2 : ({pzero, u} : Finset P3).card = 2 := by
      rw [Finset.card_insert_of_notMem]
      · simp
      · intro h
        rw [Finset.mem_singleton] at h
        exact hne h.symm
    omega
  have hD : Dcount X = X.card - 2 := by
    have hpart := card_degree_partition hX
    rw [hn1] at hpart
    omega
  have hcoord_lt : ∀ u ∈ X, A.coord u < X.card := by
    intro u huX
    have : A.coord u ∈ Finset.range X.card := by
      rw [← hS_range]; exact Finset.mem_image.mpr ⟨u, huX, rfl⟩
    exact Finset.mem_range.mp this
  have hcorn : corners X = {A.emb (X.card - 1)} := by
    ext u
    rw [Finset.mem_singleton]
    constructor
    · intro hc
      rw [mem_corners] at hc
      obtain ⟨huX, hu0, hmax⟩ := hc
      have hu_eq : u = A.emb (A.coord u) := hsupp u huX
      have hlt := hcoord_lt u huX
      have hnotlt : ¬ A.coord u < X.card - 1 := by
        intro hlt'
        have hk : A.coord u + 1 < X.card := by omega
        have hvX : A.emb (A.coord u + 1) ∈ X := (hmem_emb _).2 hk
        have hle0 : ple (A.emb (A.coord u)) (A.emb (A.coord u + 1)) :=
          (A.ple_iff (A.coord u) (A.coord u + 1)).2 (Nat.le_succ _)
        have hle' : ple u (A.emb (A.coord u + 1)) :=
          (congrArg (fun x => ple x (A.emb (A.coord u + 1))) hu_eq).mpr hle0
        have heq := hmax _ hvX hle'
        have : A.coord u + 1 = A.coord u := by
          have h2 := congrArg A.coord heq
          rw [A.emb_coord, hu_eq, A.emb_coord] at h2
          exact h2
        omega
      have hce : A.coord u = X.card - 1 := by omega
      rw [hu_eq, hce]
    · intro hu
      subst hu
      rw [mem_corners]
      have hlt : X.card - 1 < X.card := by omega
      have hmemX : A.emb (X.card - 1) ∈ X := (hmem_emb _).2 hlt
      refine ⟨hmemX, A.emb_ne_zero _ (by omega), ?_⟩
      intro v hvX hle
      have hv_eq : v = A.emb (A.coord v) := hsupp v hvX
      have hltv := hcoord_lt v hvX
      have hge : X.card - 1 ≤ A.coord v := by
        have hple := hle
        rw [hv_eq] at hple
        exact (A.ple_iff _ _).1 hple
      have hce : A.coord v = X.card - 1 := by omega
      rw [hv_eq, hce]
  have hcorn_card : (corners X).card = 1 := by
    rw [hcorn]; simp
  have hverts_card : (verts X).card = X.card - 2 := by
    have hvadd := verts_card_add hX
    omega
  have hverts_iff : ∀ u, u ∈ verts X ↔ u = A.emb (A.coord u) ∧
      1 ≤ A.coord u ∧ A.coord u ≤ X.card - 2 := by
    intro u
    constructor
    · intro hv
      rw [mem_verts] at hv
      obtain ⟨huX, hu0, v, hvX, hv0, hsum⟩ := hv
      have hu_eq : u = A.emb (A.coord u) := hsupp u huX
      have hv_eq : v = A.emb (A.coord v) := hsupp v hvX
      have hk_lt := hcoord_lt u huX
      have hl_lt := hcoord_lt v hvX
      have hk0 : A.coord u ≠ 0 := by
        intro h; apply hu0; rw [hu_eq, h, A.emb_zero]
      have hl0 : A.coord v ≠ 0 := by
        intro h; apply hv0; rw [hv_eq, h, A.emb_zero]
      have hsum_lt := hcoord_lt (padd u v) hsum
      rw [A.coord_add, hu_eq, hv_eq, A.emb_coord, A.emb_coord] at hsum_lt
      exact ⟨hu_eq, by omega, by omega⟩
    · rintro ⟨hu_eq, hk1, hkle⟩
      rw [mem_verts]
      have hlt : A.coord u < X.card := by omega
      have hmemX : A.emb (A.coord u) ∈ X := (hmem_emb _).2 hlt
      refine ⟨by rw [hu_eq]; exact hmemX, ?_, A.emb 1, ?_, A.emb_ne_zero 1 (by norm_num), ?_⟩
      · intro h; have := congrArg A.coord h; rw [hu_eq, A.emb_coord] at this
        have hc0 : A.coord (pzero : P3) = 0 := by rw [← A.emb_zero, A.emb_coord]
        rw [hc0] at this; omega
      · exact (hmem_emb 1).2 (by omega)
      · rw [hu_eq, A.emb_add]
        exact (hmem_emb _).2 (by omega)
  let partner : P3 → P3 := fun u =>
    if u ∈ verts X then A.emb (X.card - 1 - A.coord u) else pzero
  have hpartner_mem : ∀ u ∈ verts X, partner u ∈ verts X := by
    intro u hu
    have hspec := (hverts_iff u).1 hu
    have hk1 : 1 ≤ A.coord u := hspec.2.1
    have hk2 : A.coord u ≤ X.card - 2 := hspec.2.2
    simp only [partner, if_pos hu]
    rw [hverts_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [A.emb_coord]
    · rw [A.emb_coord]; omega
    · rw [A.emb_coord]; omega
  have hpartner_invol : ∀ u ∈ verts X, partner (partner u) = u := by
    intro u hu
    have hspec := (hverts_iff u).1 hu
    have hk1 : 1 ≤ A.coord u := hspec.2.1
    have hk2 : A.coord u ≤ X.card - 2 := hspec.2.2
    have hmem' : partner u ∈ verts X := hpartner_mem u hu
    have hcoord' : A.coord (partner u) = X.card - 1 - A.coord u := by
      simp only [partner, if_pos hu]
      exact A.emb_coord _
    simp only [partner, if_pos hmem']
    rw [hcoord']
    have hsub : X.card - 1 - (X.card - 1 - A.coord u) = A.coord u := by omega
    rw [hsub, ← hspec.1]
  have hpartner_sum : ∀ u ∈ verts X, padd u (partner u) ∈ X := by
    intro u hu
    have hspec := (hverts_iff u).1 hu
    have hk1 : 1 ≤ A.coord u := hspec.2.1
    have hk2 : A.coord u ≤ X.card - 2 := hspec.2.2
    simp only [partner, if_pos hu]
    rw [hspec.1, A.emb_add, A.emb_coord]
    have hsub : A.coord u + (X.card - 1 - A.coord u) = X.card - 1 := by omega
    rw [hsub]
    have hlt : X.card - 1 < X.card := by omega
    exact (hmem_emb _).2 hlt
  let L : LoopyMatching X :=
    { S := verts X
      partner := partner
      hS := fun u hu => (mem_verts.mp hu).1
      hS0 := fun u hu => (mem_verts.mp hu).2.1
      hpartner := hpartner_mem
      hinvol := hpartner_invol
      hsum := hpartner_sum }
  have hvm_ge : X.card - 2 ≤ vm X := by
    have h := le_vm L
    change (verts X).card ≤ vm X at h
    omega
  have hvm_le : vm X ≤ X.card - 2 := by
    apply vm_le_of_forall
    intro M
    have hsub : M.S ⊆ verts X := by
      intro u hu
      rw [mem_verts]
      refine ⟨M.hS u hu, M.hS0 u hu, M.partner u, ?_, ?_, M.hsum u hu⟩
      · exact M.hS _ (M.hpartner u hu)
      · exact M.hS0 _ (M.hpartner u hu)
    have hcard := Finset.card_le_card hsub
    omega
  have hvm_eq : vm X = X.card - 2 := le_antisymm hvm_le hvm_ge
  refine ⟨by rw [hvm_eq, hD], ?_⟩
  rw [hn1, hvm_eq, hD]

/-- When `n1 X = 1`, exactly one of `fe1,fe2,fe3` belongs to `X`. -/
lemma n1_eq_one_cases {X : Finset P3} (hn1 : n1 X = 1) :
    (fe1 ∈ X ∧ fe2 ∉ X ∧ fe3 ∉ X) ∨
    (fe2 ∈ X ∧ fe1 ∉ X ∧ fe3 ∉ X) ∨
    (fe3 ∈ X ∧ fe1 ∉ X ∧ fe2 ∉ X) := by
  classical
  have hcard : (X.filter (fun u => u.x + u.y + u.z = 1)).card = 1 := hn1
  have hfilter : X.filter (fun u => u.x + u.y + u.z = 1) = {u | u ∈ X ∧ u.x + u.y + u.z = 1} := by
    ext u; simp
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have humem : u ∈ X ∧ u.x + u.y + u.z = 1 := by
    have : u ∈ X.filter (fun u => u.x + u.y + u.z = 1) := by rw [hu]; simp
    exact Finset.mem_filter.mp this
  have huunit := (mem_n1_iff).1 humem
  have hnotmem : ∀ x : P3, x.x + x.y + x.z = 1 → x ≠ u → x ∉ X := by
    intro x hx hne hxX
    have hxmem : x ∈ X.filter (fun u => u.x + u.y + u.z = 1) :=
      Finset.mem_filter.mpr ⟨hxX, hx⟩
    rw [hu] at hxmem
    rw [Finset.mem_singleton] at hxmem
    exact hne hxmem
  have hucases : u = fe1 ∨ u = fe2 ∨ u = fe3 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using huunit.2
  rcases hucases with h | h | h
  · subst h
    left
    refine ⟨humem.1, ?_, ?_⟩
    · apply hnotmem fe2 <;> simp [fe2, fe1]
    · apply hnotmem fe3 <;> simp [fe3, fe1]
  · subst h
    right; left
    refine ⟨humem.1, ?_, ?_⟩
    · apply hnotmem fe1 <;> simp [fe1, fe2]
    · apply hnotmem fe3 <;> simp [fe3, fe2]
  · subst h
    right; right
    refine ⟨humem.1, ?_, ?_⟩
    · apply hnotmem fe1 <;> simp [fe1, fe3]
    · apply hnotmem fe2 <;> simp [fe2, fe3]

/-- The two-variable case of RIT on three-variable plane divsets.  This is
Paper 32, Corollary `cor:rit-n2` (`NumericalSemigroup.Paper32.cor_rit_n2`),
transported from `Mon2` to the coordinate planes of `P3`.  It enters
`prop:reduction` as an explicit recalled hypothesis. -/
def TwoVarRITOnP3 : Prop :=
  ∀ X : Finset P3, IsDivset X → n1 X = 2 → 3 * vm X ≥ 2 * Dcount X

/-- Paper 33, Proposition `prop:reduction`: if `X` admits a linear residue
injection modulo `|X|` and `|X₁| ≤ 2`, then `(|X₁|+1) vm(G(X)) ≥ 2 |D(X)|`. -/
theorem prop_reduction (h2 : TwoVarRITOnP3) (X : Finset P3) (hX : IsDivset X)
    (m : ℕ) (hm : X.card = m) (a : P3) (hinj : faInjOnLin m a X)
    (hn1 : n1 X ≤ 2) :
    (n1 X + 1) * vm X ≥ 2 * Dcount X := by
  classical
  by_cases h0 : n1 X = 0
  · -- |X₁| = 0: X = {0}.
    have hXeq : X = {pzero} := by
      ext u
      constructor
      · intro huX
        by_contra hne
        rw [Finset.mem_singleton] at hne
        have hpos : 0 < u.x + u.y + u.z := by
          by_contra hle
          have hz : u.x = 0 ∧ u.y = 0 ∧ u.z = 0 := by omega
          exact hne (by apply P3.ext' <;> simp [pzero, hz.1, hz.2.1, hz.2.2])
        have hunit : ∃ v ∈ ({fe1, fe2, fe3} : Finset P3), v ∈ X := by
          have : 0 < u.x ∨ 0 < u.y ∨ 0 < u.z := by omega
          rcases this with hx | hy | hz
          · exact ⟨fe1, by simp [fe1], hX.2 u huX fe1 (by simp [ple, fe1]; omega)⟩
          · exact ⟨fe2, by simp [fe2], hX.2 u huX fe2 (by simp [ple, fe2]; omega)⟩
          · exact ⟨fe3, by simp [fe3], hX.2 u huX fe3 (by simp [ple, fe3]; omega)⟩
        obtain ⟨v, hvset, hvX⟩ := hunit
        have hvdeg : v.x + v.y + v.z = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvset
          rcases hvset with rfl | rfl | rfl <;> simp [fe1, fe2, fe3]
        have hposn1 : 0 < n1 X := by
          unfold n1
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvX, hvdeg⟩⟩
        omega
      · intro hu
        rw [Finset.mem_singleton] at hu
        rw [hu]; exact hX.1
    have hD0 : Dcount X = 0 := by
      unfold Dcount
      have : X.filter (fun u => 2 ≤ u.x + u.y + u.z) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h
        have h1 := h.1
        rw [hXeq] at h1
        rw [Finset.mem_singleton] at h1
        rw [h1] at h
        simp [pzero] at h
      rw [this]; simp
    have hvm0 : vm X = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply vm_le_of_forall
      intro M
      have hS : M.S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro u hu
        have hmem : u ∈ X := M.hS u hu
        rw [hXeq] at hmem
        rw [Finset.mem_singleton] at hmem
        exact M.hS0 u hu hmem
      simp [hS]
    rw [h0, hvm0, hD0]
  · by_cases h1 : n1 X = 1
    · -- |X₁| = 1: univariate chain.
      rcases n1_eq_one_cases h1 with hpat | hpat | hpat
      · have hsuppX : ∀ u ∈ X, u = axisX.emb (axisX.coord u) := by
          intro u huX
          have hy : u.y = 0 := by
            by_contra hy
            have : 1 ≤ u.y := by omega
            have he2 : fe2 ∈ X := by
              apply hX.2 u huX fe2
              simp [ple, fe2]; omega
            exact hpat.2.1 he2
          have hz : u.z = 0 := by
            by_contra hz
            have : 1 ≤ u.z := by omega
            have he3 : fe3 ∈ X := by
              apply hX.2 u huX fe3
              simp [ple, fe3]; omega
            exact hpat.2.2 he3
          apply P3.ext' <;> simp [axisX, hy, hz]
        exact (axis_chain_rit axisX X hX hsuppX h1).2
      · have hsuppY : ∀ u ∈ X, u = axisY.emb (axisY.coord u) := by
          intro u huX
          have hx : u.x = 0 := by
            by_contra hx
            have : 1 ≤ u.x := by omega
            have he1 : fe1 ∈ X := by
              apply hX.2 u huX fe1
              simp [ple, fe1]; omega
            exact hpat.2.1 he1
          have hz : u.z = 0 := by
            by_contra hz
            have : 1 ≤ u.z := by omega
            have he3 : fe3 ∈ X := by
              apply hX.2 u huX fe3
              simp [ple, fe3]; omega
            exact hpat.2.2 he3
          apply P3.ext' <;> simp [axisY, hx, hz]
        exact (axis_chain_rit axisY X hX hsuppY h1).2
      · have hsuppZ : ∀ u ∈ X, u = axisZ.emb (axisZ.coord u) := by
          intro u huX
          have hx : u.x = 0 := by
            by_contra hx
            have : 1 ≤ u.x := by omega
            have he1 : fe1 ∈ X := by
              apply hX.2 u huX fe1
              simp [ple, fe1]; omega
            exact hpat.2.1 he1
          have hy : u.y = 0 := by
            by_contra hy
            have : 1 ≤ u.y := by omega
            have he2 : fe2 ∈ X := by
              apply hX.2 u huX fe2
              simp [ple, fe2]; omega
            exact hpat.2.2 he2
          apply P3.ext' <;> simp [axisZ, hx, hy]
        exact (axis_chain_rit axisZ X hX hsuppZ h1).2
    · -- |X₁| = 2: the recalled two-variable case of RIT.
      have hn2 : n1 X = 2 := by omega
      have h := h2 X hX hn2
      rw [hn2]
      exact h

end NumericalSemigroup.Paper33
