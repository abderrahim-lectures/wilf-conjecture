import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper33MarginExact
import NumericalSemigroup.Paper33SimplexVolume

/-!
# Paper 33 v4 — the generalized Minkowski obstruction for the simplex

This helper module isolates the analytic heart of `thm:simplex` and of the
window part of `thm:ritmsimplices`: for `d ≥ 6` and any modulus `M` with
`m_d ≤ M ≤ m_d + 3` (where `m_d = binom(d+3,3)`), no linear residue map
`u ↦ a·u mod M` is injective on the simplex `S_d`.

It reuses the volume computation `SimplexVol.bdD_volume` from
`SimplexVolume.lean` (the wave-1 simplex partial) and Mathlib's Minkowski
convex-body theorem.  The only additional point compared with the partial
`Paper33Simplex.lean` is that the modulus `M` need not equal `m_d`: an
injection of the `m_d` points of `S_d` into `ZMod M` with `M ≤ m_d+3`
forces the linear form to be surjective (a proper subgroup of `ZMod M` has
at most `M/2` elements, while `m_d > M/2`), hence the kernel lattice has
index `M`, and `8M < 10d³/3` for `d ≥ 6`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators ENNReal

noncomputable section

/-- The cardinality of the simplex `S_d`, written as a named binomial. -/
def simplexCard (d : ℕ) : ℕ := Nat.choose (d + 3) 3

/-- The simplex `Δ_D` has `binom(D+3,3)` points (restatement of
`simplex_card` of `Paper33MarginExact` using the local `simplexCard`). -/
lemma card_simplex_eq_simplexCard (d : ℕ) : (simplex d).card = simplexCard d :=
  simplex_card d

/-- `m_d = binom(d+3,3)` is positive. -/
lemma simplexCard_pos (d : ℕ) : 0 < simplexCard d := by
  unfold simplexCard
  exact Nat.choose_pos (by omega)

/-- For `d ≥ 6`, `m_d > 3` (in fact `m_d ≥ 84`). -/
lemma three_lt_simplexCard (d : ℕ) (hd : 6 ≤ d) : 3 < simplexCard d := by
  -- Use `6 * binom(d+3,3) = (d+3)(d+2)(d+1)` and the lower bound `9*8*7`.
  have h6 := six_mul_choose3 (d + 3) (by omega)
  have hd1 : 7 ≤ d + 1 := by omega
  have hd2 : 8 ≤ d + 2 := by omega
  have hd3 : 9 ≤ d + 3 := by omega
  have hprod : 9 * 8 * 7 ≤ (d + 3) * (d + 2) * (d + 1) := by
    have h12 : 9 * 8 ≤ (d + 3) * (d + 2) := Nat.mul_le_mul hd3 hd2
    exact Nat.mul_le_mul h12 hd1
  -- Multiply out: `6 * binom d+3 3 ≥ 9*8*7 = 504`, hence `binom ≥ 84 > 3`.
  have hc : 504 ≤ 6 * Nat.choose (d + 3) 3 := by
    rw [h6]
    exact hprod
  have h84 : 84 ≤ Nat.choose (d + 3) 3 := by omega
  unfold simplexCard
  omega

/-- The numeric inequality `8(m_d + 3) < 10d³/3` for `d ≥ 6`, in real
arithmetic.  Equivalently `3d³ - 12d² - 22d - 48 > 0`. -/
lemma eight_mul_simplexCard_add_three_lt (d : ℕ) (hd : 6 ≤ d) :
    (8 * (simplexCard d + 3) : ℝ) < 10 / 3 * (d : ℝ) ^ 3 := by
  -- Express `6 * m_d` as a polynomial in `d`.
  have h6 : 6 * (simplexCard d : ℝ) = ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) := by
    have h := six_mul_choose3 (d + 3) (by omega)
    -- Convert the natural-number identity to real arithmetic.
    have hcast : ((6 * Nat.choose (d + 3) 3 : ℕ) : ℝ)
        = (((d + 3) * (d + 2) * (d + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    -- Reorder `(d+3)(d+2)(d+1)` into `(d+1)(d+2)(d+3)`.
    rw [show ((d : ℝ) + 3) * ((d : ℝ) + 2) * ((d : ℝ) + 1)
        = ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) by ring] at hcast
    simpa [simplexCard] using hcast
  -- The polynomial `3d³ - 12d² - 22d - 48` is positive for `d ≥ 6`:
  -- at `d = 6` it is `36`; its derivative `9d² - 24d - 22` is positive for `d ≥ 4`.
  have hpoly : 0 < 3 * (d : ℝ) ^ 3 - 12 * (d : ℝ) ^ 2 - 22 * (d : ℝ) - 48 := by
    have hdreal : (6 : ℝ) ≤ d := by exact_mod_cast hd
    set t : ℝ := (d : ℝ) - 6
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hsub : (d : ℝ) = t + 6 := by dsimp [t]; ring
    rw [hsub]
    nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, mul_nonneg ht (pow_nonneg ht 2)]
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  -- Combine `6 m_d = ∏(d+i)` with the positive polynomial.
  nlinarith [h6, hpoly, hd6]

section Minkowski

open MeasureTheory Set

/-- The integer vector associated with a point of `ℕ³`. -/
def toPtZ (u : P3) : PtZ := ((u.x : ℤ), (u.y : ℤ), (u.z : ℤ))

/-- The vector `(x,y,z) ∈ ℤ³` as an element of `Fin 3 → ℤ`. -/
def zOfP3 (u : P3) : Fin 3 → ℤ := ![(u.x : ℤ), (u.y : ℤ), (u.z : ℤ)]

/-- The linear form `a · z` on `Fin 3 → ℤ`. -/
def linFin3 (a : PtZ) (z : Fin 3 → ℤ) : ℤ :=
  a.1 * z 0 + a.2.1 * z 1 + a.2.2 * z 2

/-- The linear residue `a · z mod m`. -/
def phiMod (m : ℕ) (a : PtZ) (z : Fin 3 → ℤ) : ZMod m :=
  ((linFin3 a z : ℤ) : ZMod m)

/-- The linear residue of a point of `ℕ³` modulo `m`. -/
def linModZ (m : ℕ) (a : PtZ) (u : P3) : ZMod m :=
  phiMod m a (zOfP3 u)

/-- The additive homomorphism `z ↦ a·z mod m` on `ℤ³`. -/
def phiHom (m : ℕ) (a : PtZ) : (Fin 3 → ℤ) →+ ZMod m where
  toFun := phiMod m a
  map_zero' := by simp [phiMod, linFin3]
  map_add' := by
    intro x y
    simp only [phiMod, linFin3, Pi.add_apply]
    push_cast
    ring

/-- Casting an integer vector of `ℤ³` into `ℝ³`. -/
def castHom : (Fin 3 → ℤ) →+ SimplexVol.E3 where
  toFun := fun z i => (z i : ℝ)
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

/-- The half-open unit cube rooted at an integer vector. -/
def cubeAt (z : Fin 3 → ℤ) : Set SimplexVol.E3 :=
  Set.univ.pi fun i : Fin 3 => Set.Ico (z i : ℝ) ((z i : ℝ) + 1)

lemma mem_cubeAt {z : Fin 3 → ℤ} {x : SimplexVol.E3} :
    x ∈ cubeAt z ↔ ∀ i : Fin 3, (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1 := by
  simp [cubeAt]

lemma volume_cubeAt (z : Fin 3 → ℤ) : volume (cubeAt z) = 1 := by
  dsimp [cubeAt]
  rw [volume_pi_pi]
  apply Finset.prod_eq_one
  intro i _
  rw [Real.volume_Ico]
  norm_num

lemma measurableSet_cubeAt (z : Fin 3 → ℤ) : MeasurableSet (cubeAt z) := by
  dsimp [cubeAt]
  exact MeasurableSet.pi Set.countable_univ fun i _ => measurableSet_Ico

lemma int_toNat_cast_max (z : ℤ) : ((z.toNat : ℕ) : ℝ) = max (z : ℝ) 0 := by
  by_cases h : 0 ≤ z
  · have hz : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h
    have hzr : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hz
    have hnonneg : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
    rw [hzr, max_eq_left hnonneg]
  · have hz : z ≤ 0 := le_of_not_ge h
    have hz0 : z.toNat = 0 := Int.toNat_of_nonpos hz
    have hnonpos : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [hz0, max_eq_right hnonpos]
    simp

lemma int_eq_toNat_sub_toNat_neg (z : ℤ) :
    ((z.toNat : ℕ) : ℤ) - (((-z).toNat : ℕ) : ℤ) = z := by
  by_cases h : 0 ≤ z
  · have hz : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h
    have hneg : -z ≤ 0 := by omega
    have hz0 : ((-z).toNat : ℕ) = 0 := Int.toNat_of_nonpos hneg
    rw [hz, hz0]
    simp
  · have hz : z ≤ 0 := le_of_not_ge h
    have hz0 : z.toNat = 0 := Int.toNat_of_nonpos hz
    have hneg : 0 ≤ -z := by omega
    have hnegz : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg hneg
    rw [hz0, hnegz]
    simp

lemma max_add_le_real (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
  have hx : x ≤ max x 0 := le_max_left _ _
  have hy : y ≤ max y 0 := le_max_left _ _
  have h0 : 0 ≤ max x 0 := le_max_right _ _
  have h0' : 0 ≤ max y 0 := le_max_right _ _
  apply max_le
  · nlinarith
  · nlinarith

lemma bdD_convex (D : ℝ) : Convex ℝ (SimplexVol.bdD D) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  constructor
  · calc ∑ i : Fin 3, max ((a • x + b • y) i) 0
        = ∑ i : Fin 3, max (a * x i + b * y i) 0 := by
          apply Finset.sum_congr rfl
          intro i _
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ i : Fin 3, (a * max (x i) 0 + b * max (y i) 0) := by
          apply Finset.sum_le_sum
          intro i _
          exact max_add_le_real a b (x i) (y i) ha hb
      _ = a * (∑ i : Fin 3, max (x i) 0) + b * (∑ i : Fin 3, max (y i) 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * D + b * D := by gcongr
      _ = D := by rw [← add_mul, hab, one_mul]
  · calc ∑ i : Fin 3, max (-(a • x + b • y) i) 0
        = ∑ i : Fin 3, max (a * (-(x i)) + b * (-(y i))) 0 := by
          apply Finset.sum_congr rfl
          intro i _
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf
      _ ≤ ∑ i : Fin 3, (a * max (-(x i)) 0 + b * max (-(y i)) 0) := by
          apply Finset.sum_le_sum
          intro i _
          exact max_add_le_real a b (-(x i)) (-(y i)) ha hb
      _ = a * (∑ i : Fin 3, max (-(x i)) 0) + b * (∑ i : Fin 3, max (-(y i)) 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * D + b * D := by gcongr
      _ = D := by rw [← add_mul, hab, one_mul]

lemma bdD_symm (D : ℝ) : ∀ x ∈ SimplexVol.bdD D, -x ∈ SimplexVol.bdD D := by
  intro x hx
  rcases hx with ⟨hx1, hx2⟩
  constructor
  · have h : (∑ i : Fin 3, max ((-x) i) 0) = ∑ i : Fin 3, max (-(x i)) 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [h]
    exact hx2
  · have h : (∑ i : Fin 3, max (-(-x) i) 0) = ∑ i : Fin 3, max (x i) 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [h]
    exact hx1

end Minkowski

/-! ## Surjectivity from an injection of the `m_d` points into `ZMod M` -/

/-- If `d ≥ 6`, `m_d ≤ M ≤ m_d + 3`, and the linear residue map
`u ↦ a·u mod M` is injective on the simplex `S_d`, then the additive
homomorphism `phiHom M a : (Fin 3 → ℤ) →+ ZMod M` is surjective.

Proof: its image `H` is a subgroup of `ZMod M` containing the injective
image of `S_d`, so `m_d ≤ |H|`.  If `H` were proper, its index would be at
least `2`, giving `M = [ZMod M : H] · |H| ≥ 2 m_d`, contradicting
`M ≤ m_d + 3 < 2 m_d` (since `m_d > 3` for `d ≥ 6`). -/
lemma phiHom_surjective_of_inj
    (d M : ℕ) (hd : 6 ≤ d) (hMge : simplexCard d ≤ M)
    (hMle : M ≤ simplexCard d + 3) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linModZ M a u) (simplex d : Set P3)) :
    Function.Surjective (phiHom M a) := by
  classical
  -- Positivity of `M` (because `m_d > 0`) and the `NeZero` instance for `ZMod M`.
  have hmpos : 0 < simplexCard d := simplexCard_pos d
  have hMpos : 0 < M := lt_of_lt_of_le hmpos hMge
  haveI : NeZero M := ⟨hMpos.ne'⟩
  let phi : (Fin 3 → ℤ) →+ ZMod M := phiHom M a
  let H : AddSubgroup (ZMod M) := AddMonoidHom.range phi
  -- The restriction of `phi` to the simplex gives an injection into the image `H`.
  let f : simplex d → H := fun u =>
    ⟨phi (zOfP3 u.val), AddMonoidHom.mem_range.mpr ⟨zOfP3 u.val, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    -- Equality in `H` gives equality of the residue values, hence `u = v`.
    apply Subtype.ext
    apply hinj u.2 v.2
    have hv := congrArg (fun x : H => (x : ZMod M)) huv
    -- The coercion of `f u` is exactly `linModZ M a u`.
    change linModZ M a u.val = linModZ M a v.val
    change phi (zOfP3 u.val) = phi (zOfP3 v.val) at hv
    exact hv
  -- Cardinality inequality `m_d ≤ |H|`.
  have hcard_le : (simplex d).card ≤ Nat.card H := by
    have h1 := Fintype.card_le_of_injective f hf_inj
    simpa [Nat.card_eq_fintype_card] using h1
  have hcard_eq : (simplex d).card = simplexCard d := card_simplex_eq_simplexCard d
  -- Suppose `H` is proper: its index is at least 2, so `M ≥ 2 m_d`.
  by_contra hnot
  have hHne : H ≠ ⊤ := by
    intro htop
    apply hnot
    intro y
    have hy : y ∈ H := by rw [htop]; trivial
    rcases AddMonoidHom.mem_range.mp hy with ⟨x, hx⟩
    exact ⟨x, hx⟩
  have hindex : 2 ≤ H.index :=
    Nat.succ_le_of_lt (AddSubgroup.one_lt_index_of_ne_top hHne)
  have hmul : H.index * Nat.card H = M := by
    rw [AddSubgroup.index_mul_card, Nat.card_eq_fintype_card, ZMod.card]
  have hle : 2 * (simplex d).card ≤ M := by
    calc 2 * (simplex d).card ≤ H.index * Nat.card H :=
      Nat.mul_le_mul hindex hcard_le
      _ = M := hmul
  -- But `M ≤ m_d + 3 < 2 m_d = 2 |S_d|` since `m_d > 3`.
  have hmgt3 := three_lt_simplexCard d hd
  rw [hcard_eq] at hle
  omega

/-! ## The Minkowski obstruction for `m_d ≤ M ≤ m_d + 3` -/

section MinkowskiMain

open MeasureTheory Set

/-- For `d ≥ 6` and `m_d ≤ M ≤ m_d + 3`, there is no injective linear
residue map `Z³ → Z/M` on the simplex `S_d`. -/
theorem simplex_no_injection_window (d M : ℕ) (hd : 6 ≤ d)
    (hMge : simplexCard d ≤ M) (hMle : M ≤ simplexCard d + 3) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linModZ M a u) (simplex d : Set P3)) :
    False := by
  classical
  -- Positivity of `M` and the `NeZero`/finiteness instances for `ZMod M`.
  have hMpos : 0 < M := lt_of_lt_of_le (simplexCard_pos d) hMge
  haveI : NeZero M := ⟨hMpos.ne'⟩
  -- The injection hypothesis forces surjectivity of the linear form.
  have hsurj : Function.Surjective (phiHom M a) :=
    phiHom_surjective_of_inj d M hd hMge hMle a hinj
  let phi : (Fin 3 → ℤ) →+ ZMod M := phiHom M a
  let KZ : AddSubgroup (Fin 3 → ℤ) := AddMonoidHom.ker phi
  -- Choose a preimage of every residue, to build a fundamental domain.
  let rep : ZMod M → (Fin 3 → ℤ) := fun y => Classical.choose (hsurj y)
  have hrep : ∀ y : ZMod M, phi (rep y) = y := fun y => Classical.choose_spec (hsurj y)
  -- The kernel lattice in real space.
  let L : AddSubgroup SimplexVol.E3 := KZ.map castHom
  haveI hCountL : Countable ↥L := by
    let fL : ↥KZ → ↥L := fun k =>
      ⟨castHom k.val, AddSubgroup.mem_map.mpr ⟨k.val, k.2, rfl⟩⟩
    have hfL_surj : Function.Surjective fL := by
      intro x
      rcases AddSubgroup.mem_map.mp x.2 with ⟨z, hz, hzx⟩
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
    exact Function.Surjective.countable hfL_surj
  -- Fundamental domain: union of unit half-open cubes at the chosen representatives.
  let F : Set SimplexVol.E3 := ⋃ y : ZMod M, cubeAt (rep y)
  have hFmeas : MeasurableSet F := by
    dsimp [F]
    exact MeasurableSet.iUnion fun y => measurableSet_cubeAt (rep y)
  -- Its volume is at most `M`.
  have hFvol : volume F ≤ (M : ℝ≥0∞) := by
    dsimp [F]
    calc volume (⋃ y : ZMod M, cubeAt (rep y))
        = volume (⋃ y ∈ (Finset.univ : Finset (ZMod M)), cubeAt (rep y)) := by simp
      _ ≤ ∑ y ∈ Finset.univ, volume (cubeAt (rep y)) := measure_biUnion_finset_le _ _
      _ = ∑ _y : ZMod M, (1 : ℝ≥0∞) := by simp [volume_cubeAt]
      _ = (M : ℝ≥0∞) := by simp [ZMod.card]
  -- `F` is a measurable fundamental domain for `L`.
  have hfund : IsAddFundamentalDomain ↥L F volume := by
    apply IsAddFundamentalDomain.mk'
    · exact hFmeas.nullMeasurableSet
    · -- Every point is covered exactly once up to `L`-translation.
      intro x
      let zx : Fin 3 → ℤ := fun i => ⌊x i⌋
      have hzxle : ∀ i : Fin 3, (zx i : ℝ) ≤ x i := fun i => Int.floor_le (x i)
      have hzxlt : ∀ i : Fin 3, x i < (zx i : ℝ) + 1 := fun i => Int.lt_floor_add_one (x i)
      let y0 : ZMod M := phi zx
      let k0 : Fin 3 → ℤ := fun i => rep y0 i - zx i
      have hk0K : k0 ∈ KZ := by
        change phi k0 = 0
        have hk0eq : k0 = rep y0 - zx := rfl
        rw [hk0eq, map_sub, hrep y0]
        have hy0 : phi zx = y0 := rfl
        rw [hy0, sub_self]
      let g0 : ↥L := ⟨castHom k0, AddSubgroup.mem_map.mpr ⟨k0, hk0K, rfl⟩⟩
      refine ⟨g0, ?_, ?_⟩
      · -- `g0 + x` lands in the cube at `rep y0`.
        have hg0x : g0 +ᵥ x ∈ F := by
          have hg0x' : (g0 : SimplexVol.E3) + x ∈ F := by
            change (castHom k0 : SimplexVol.E3) + x ∈ ⋃ y : ZMod M, cubeAt (rep y)
            rw [Set.mem_iUnion]
            refine ⟨y0, ?_⟩
            rw [mem_cubeAt]
            intro i
            have hgi : ((castHom k0 : SimplexVol.E3) + x) i = (k0 i : ℝ) + x i := by
              simp [castHom]
            rw [hgi]
            have hk0i : (k0 i : ℝ) = (rep y0 i : ℝ) - (zx i : ℝ) := by
              simp [k0]
            rw [hk0i]
            constructor <;> linarith [hzxle i, hzxlt i]
          simpa [AddSubgroup.vadd_def, vadd_eq_add] using hg0x'
        exact hg0x
      · -- Uniqueness: any other translating lattice element must equal `g0`.
        intro g hg
        have hgx : (g : SimplexVol.E3) + x ∈ F := by
          simpa [AddSubgroup.vadd_def, vadd_eq_add] using hg
        rcases AddSubgroup.mem_map.mp g.2 with ⟨k, hkK, hkcast⟩
        have hkg : (g : SimplexVol.E3) = castHom k := hkcast.symm
        rcases Set.mem_iUnion.mp hgx with ⟨y', hy'⟩
        have hfloor : ∀ i : Fin 3, rep y' i = k i + zx i := by
          intro i
          have hle : (rep y' i : ℝ) ≤ (k i : ℝ) + x i := by
            have h := (mem_cubeAt.mp hy') i
            have hki : ((castHom k : SimplexVol.E3) + x) i = (k i : ℝ) + x i := by
              simp [castHom]
            rw [hkg, hki] at h
            exact h.1
          have hlt : (k i : ℝ) + x i < (rep y' i : ℝ) + 1 := by
            have h := (mem_cubeAt.mp hy') i
            have hki : ((castHom k : SimplexVol.E3) + x) i = (k i : ℝ) + x i := by
              simp [castHom]
            rw [hkg, hki] at h
            exact h.2
          have hfl : ⌊(k i : ℝ) + x i⌋ = rep y' i := Int.floor_eq_iff.mpr ⟨hle, hlt⟩
          have hfl2 : ⌊(k i : ℝ) + x i⌋ = zx i + k i := by
            rw [add_comm, Int.floor_add_intCast]
          rw [hfl2] at hfl
          omega
        have hy'eq : y' = y0 := by
          have hrep_eq : rep y' = fun i => k i + zx i := by
            funext i
            exact hfloor i
          have hkzero : phi k = 0 := by
            have hkK' : k ∈ AddMonoidHom.ker phi := hkK
            simpa [KZ] using hkK'
          calc y' = phi (rep y') := (hrep y').symm
            _ = phi (fun i => k i + zx i) := by rw [hrep_eq]
            _ = phi k + phi zx := by
                  rw [show (fun i => k i + zx i) = k + zx from rfl, map_add]
            _ = 0 + y0 := by rw [hkzero]
            _ = y0 := zero_add y0
        have hk_eq_k0 : k = k0 := by
          funext i
          have h := hfloor i
          rw [hy'eq] at h
          have hk0i : k0 i = rep y0 i - zx i := rfl
          omega
        apply Subtype.ext
        rw [hkg]
        change castHom k = castHom k0
        rw [hk_eq_k0]
  -- Dimension of the ambient real space is `3`.
  have hfin : Module.finrank ℝ SimplexVol.E3 = 3 := by
    dsimp [SimplexVol.E3]
    exact Module.finrank_fin_fun ℝ
  -- Minkowski volume hypothesis `2^3 * vol(F) < vol(B_d)`.
  have hvol : volume F * 2 ^ Module.finrank ℝ SimplexVol.E3
      < volume (SimplexVol.bdD (d : ℝ)) := by
    rw [hfin, SimplexVol.bdD_volume (d : ℝ) (by positivity)]
    have h8 : (2 : ℝ≥0∞) ^ 3 = 8 := by norm_num
    rw [h8]
    -- Rewrite `M * 8` as the natural number `8 * M`.
    have hmul8 : (M : ℝ≥0∞) * 8 = ((8 * M : ℕ) : ℝ≥0∞) := by
      rw [show (8 : ℝ≥0∞) = ((8 : ℕ) : ℝ≥0∞) by norm_num]
      rw [← Nat.cast_mul]
      congr 1
      ring
    -- It remains to check the real inequality `8 * M < 10/3 * d^3`.
    have hlt : ((8 * M : ℕ) : ℝ≥0∞) < ENNReal.ofReal (10 / 3 * (d : ℝ) ^ 3) := by
      rw [← ENNReal.ofReal_natCast]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      have hcast8 : ((8 * M : ℕ) : ℝ) = 8 * (M : ℝ) := by push_cast; ring
      rw [hcast8]
      have hMleR : (M : ℝ) ≤ (simplexCard d + 3 : ℕ) := by exact_mod_cast hMle
      have hstep : 8 * (M : ℝ) ≤ 8 * ((simplexCard d + 3 : ℕ) : ℝ) := by nlinarith
      have hstrict := eight_mul_simplexCard_add_three_lt d hd
      push_cast at hstep
      exact lt_of_le_of_lt hstep hstrict
    have hle : volume F * 8 ≤ ((8 * M : ℕ) : ℝ≥0∞) := by
      calc volume F * 8 ≤ (M : ℝ≥0∞) * 8 := by gcongr
        _ = ((8 * M : ℕ) : ℝ≥0∞) := hmul8
    exact lt_of_le_of_lt hle hlt
  -- Apply Minkowski's convex body theorem.
  obtain ⟨xL, hxLne, hxLmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (μ := (volume : Measure SimplexVol.E3)) (L := L) (F := F)
    (s := SimplexVol.bdD (d : ℝ)) hfund (bdD_symm (d : ℝ)) (bdD_convex (d : ℝ)) hvol
  -- Extract the nonzero kernel vector `k` from the lattice point.
  rcases AddSubgroup.mem_map.mp xL.2 with ⟨k, hkK, hkcast⟩
  have hkzero : phi k = 0 := by
    have hkK' : k ∈ AddMonoidHom.ker phi := hkK
    simpa [KZ] using hkK'
  have hkne : k ≠ 0 := by
    intro hk0
    apply hxLne
    apply Subtype.ext
    rw [← hkcast]
    change castHom k = 0
    ext i
    simp [castHom, hk0]
  -- Decompose `k` as `zOfP3 u - zOfP3 v` with `u, v ∈ S_d`.
  have hxLmem' : castHom k ∈ SimplexVol.bdD (d : ℝ) := by
    simpa [← hkcast] using hxLmem
  let u : P3 := ⟨(k 0).toNat, (k 1).toNat, (k 2).toNat⟩
  let v : P3 := ⟨(-(k 0)).toNat, (-(k 1)).toNat, (-(k 2)).toNat⟩
  have hsum_k : (∑ i : Fin 3, max ((castHom k : SimplexVol.E3) i) 0)
      = max (k 0 : ℝ) 0 + max (k 1 : ℝ) 0 + max (k 2 : ℝ) 0 := by
    rw [Fin.sum_univ_three]
    simp [castHom]
  have hu_sum_real : ((u.x + u.y + u.z : ℕ) : ℝ)
      = max (k 0 : ℝ) 0 + max (k 1 : ℝ) 0 + max (k 2 : ℝ) 0 := by
    simp only [u, P3.x, P3.y, P3.z, Nat.cast_add]
    rw [int_toNat_cast_max (k 0), int_toNat_cast_max (k 1), int_toNat_cast_max (k 2)]
  have hu : u ∈ simplex d := by
    rw [mem_simplex]
    have hreal : ((u.x + u.y + u.z : ℕ) : ℝ) ≤ (d : ℝ) := by
      rw [hu_sum_real, ← hsum_k]
      exact hxLmem'.1
    exact_mod_cast hreal
  have hsum_nk : (∑ i : Fin 3, max (-(castHom k : SimplexVol.E3) i) 0)
      = max (-(k 0) : ℝ) 0 + max (-(k 1) : ℝ) 0 + max (-(k 2) : ℝ) 0 := by
    rw [Fin.sum_univ_three]
    simp [castHom]
  have hv_sum_real : ((v.x + v.y + v.z : ℕ) : ℝ)
      = max (-(k 0) : ℝ) 0 + max (-(k 1) : ℝ) 0 + max (-(k 2) : ℝ) 0 := by
    simp only [v, P3.x, P3.y, P3.z, Nat.cast_add]
    rw [int_toNat_cast_max (-(k 0)), int_toNat_cast_max (-(k 1)),
      int_toNat_cast_max (-(k 2))]
    simp only [Int.cast_neg]
  have hv : v ∈ simplex d := by
    rw [mem_simplex]
    have hreal : ((v.x + v.y + v.z : ℕ) : ℝ) ≤ (d : ℝ) := by
      rw [hv_sum_real, ← hsum_nk]
      exact hxLmem'.2
    exact_mod_cast hreal
  have hk_eq_uv : k = zOfP3 u - zOfP3 v := by
    funext i
    fin_cases i
    · have h := int_eq_toNat_sub_toNat_neg (k 0)
      simpa [zOfP3, u, v] using h.symm
    · have h := int_eq_toNat_sub_toNat_neg (k 1)
      simpa [zOfP3, u, v] using h.symm
    · have h := int_eq_toNat_sub_toNat_neg (k 2)
      simpa [zOfP3, u, v] using h.symm
  have hphi_sub : phi (zOfP3 u) - phi (zOfP3 v) = 0 := by
    rw [← map_sub]
    have hvec : zOfP3 u - zOfP3 v = k := hk_eq_uv.symm
    rw [hvec]
    exact hkzero
  have hphi_eq : linModZ M a u = linModZ M a v := by
    change phi (zOfP3 u) = phi (zOfP3 v)
    exact sub_eq_zero.mp hphi_sub
  have huv : u = v := hinj hu hv hphi_eq
  have hk0 : k = 0 := by
    rw [hk_eq_uv, huv]
    simp
  exact hkne hk0

end MinkowskiMain

end

end NumericalSemigroup.Paper33
