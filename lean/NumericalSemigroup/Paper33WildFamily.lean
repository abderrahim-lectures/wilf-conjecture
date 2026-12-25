import NumericalSemigroup.Paper33Yd
import NumericalSemigroup.Paper33Wild

/-!
# Paper 33, Section 5: the infinite wild family and the cycle-boundary inequality

This file formalizes `thm:wildfamily` and `prop:cycleboundary` of
`papers/wilf-etame-rit-n3.tex` (v4).  The family is
`Y_d = B_q ∪ {(1,1,0)}` with `q = d + 1`, for odd `d ≥ 3` (so `q` is even
and `q ≥ 4`), and `m = q^2 + 1`.

* `prop:cycleboundary` is proved unconditionally from the base lemma
  `cycle_boundary_ineq`.
* For `thm:wildfamily`, the counts, matching number and margin already come
  from `Paper33Yd`.  The only missing ingredient is non-injectivity of any
  linear map `(i,j,k) ↦ a i + b j + c k mod m` on `Y_d`.  We prove this from
  the three moment congruences; the only arithmetic input left over is that
  `q^2 + 1` is never a power of `5` for even `q ≥ 4`.  That statement is
  isolated in the explicit `Prop` `FivePowNoSolution` below (see REPORT.md).
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-! ## Integer linear forms and the residue-injection predicate -/

/-- The canonical embedding of `P3 = ℕ × ℕ × ℕ` into `PtZ = ℤ × ℤ × ℤ`. -/
def p3toZ (u : P3) : PtZ := ((u.x : ℤ), (u.y : ℤ), (u.z : ℤ))

/-- `p3toZ` is injective. -/
lemma p3toZ_injective : Function.Injective p3toZ := by
  intro u v h
  have hx : (u.x : ℤ) = (v.x : ℤ) := congrArg Prod.fst h
  have hy : (u.y : ℤ) = (v.y : ℤ) := congrArg (fun p => p.2.1) h
  have hz : (u.z : ℤ) = (v.z : ℤ) := congrArg (fun p => p.2.2) h
  have hx' : u.x = v.x := by exact_mod_cast hx
  have hy' : u.y = v.y := by exact_mod_cast hy
  have hz' : u.z = v.z := by exact_mod_cast hz
  exact P3.ext' hx' hy' hz'

/-- The integer value of a linear form `a` on a point `u : P3`. -/
def linI (a : PtZ) (u : P3) : ℤ :=
  a.1 * (u.x : ℤ) + a.2.1 * (u.y : ℤ) + a.2.2 * (u.z : ℤ)

/-- `linI` agrees with the base integer linear form `linZ` on embedded points. -/
lemma linZ_p3toZ (a : PtZ) (u : P3) : linZ a (p3toZ u) = linI a u := by
  unfold linZ linI p3toZ
  ring

/-- The linear form reduced modulo `m`. -/
def linMod3 (m : ℕ) (a : PtZ) (u : P3) : ZMod m :=
  ((linI a u : ℤ) : ZMod m)

lemma linMod3_eq_linZ (m : ℕ) (a : PtZ) (u : P3) :
    linMod3 m a u = (linZ a (p3toZ u) : ZMod m) := by
  unfold linMod3
  rw [linZ_p3toZ]

/-- `ResidueInj q` says that modulo `q^2 + 1` there is an injective linear
residue map on `Y_d` (with `q = d + 1`). -/
def ResidueInj (q : ℕ) : Prop :=
  ∃ a : PtZ, Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)

/-- The boundary count `b_α = #{u ∈ X : u + α ∉ X}` for a divset `X ⊆ ℕ³`
and `α ∈ ℤ³`, where `u + α` is tested after embedding into `ℤ³`. -/
def bAlpha (X : Finset P3) (α : PtZ) : ℕ :=
  (X.filter (fun u : P3 => shiftZ (p3toZ u) α ∉ X.image p3toZ)).card

/-! ## Proposition `prop:cycleboundary` (cycle-boundary inequality) -/

/-- The cycle-boundary inequality for divsets: if `X ⊆ ℕ³` is a divset of
cardinality `m` and `a` is injective on `X` modulo `m`, then every nonzero
`α ∈ ℤ³` satisfies `gcd(φ_a(α), m) ≤ b_α`. -/
theorem prop_cycleboundary
    (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hm : X.card = m)
    (a α : PtZ) (hα : α ≠ 0)
    (hinj : Set.InjOn (fun u : P3 => linMod3 m a u) (X : Set P3)) :
    Nat.gcd m (linZ a α).natAbs ≤ bAlpha X α := by
  classical
  -- `m` is positive because the divset `X` contains the origin.
  have hmpos : 0 < m := by
    rw [← hm]
    exact Finset.card_pos.mpr ⟨pzero, hX.1⟩
  -- Embed `X` into `ℤ³`.
  let XZ : Finset PtZ := X.image p3toZ
  have hcardZ : XZ.card = m := by
    dsimp [XZ]
    rw [Finset.card_image_of_injOn p3toZ_injective.injOn, hm]
  -- Transfer injectivity of `linMod3` to injectivity of `linZ` on `XZ`.
  have hinjZ : Set.InjOn (fun u : PtZ => (linZ a u : ZMod m)) (XZ : Set PtZ) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hxy' : linMod3 m a u = linMod3 m a v := by
      unfold linMod3
      rw [← linZ_p3toZ a u, ← linZ_p3toZ a v]
      exact hxy
    have huv : u = v := hinj hu hv hxy'
    rw [huv]
  -- Apply the base cycle-boundary inequality on `XZ`.
  have hbase := cycle_boundary_ineq m hmpos XZ hcardZ a α hα hinjZ
  -- The two boundary filters are in bijection via `p3toZ`.
  have himg : (X.filter (fun u => shiftZ (p3toZ u) α ∉ XZ)).image p3toZ
      = XZ.filter (fun z => shiftZ z α ∉ XZ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨huX, hnot⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, huX, rfl⟩, hnot⟩
    · intro hz
      obtain ⟨hzXZ, hnot⟩ := Finset.mem_filter.mp hz
      obtain ⟨u, huX, rfl⟩ := Finset.mem_image.mp hzXZ
      exact Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨huX, hnot⟩, rfl⟩
  have hcardD :
      (X.filter (fun u => shiftZ (p3toZ u) α ∉ XZ)).card
        = (XZ.filter (fun z => shiftZ z α ∉ XZ)).card := by
    rw [← himg, Finset.card_image_of_injOn p3toZ_injective.injOn]
  -- Identify `bAlpha X α` with the base boundary cardinality.
  unfold bAlpha
  dsimp [XZ] at hcardD
  rw [hcardD]
  exact hbase


/-! ## Moment sums over the family `Y_d` -/

/-- The intersection of the two pages is the `z`-axis limited by `q`. -/
lemma page1P_inter_page2P (q : ℕ) :
    page1P q ∩ page2P q
      = (Finset.range q).image (fun k => (⟨0, 0, k⟩ : P3)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hu
    obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    obtain ⟨j, k', hj, hk', heq⟩ := mem_page2P.mp h2
    have hix : i = 0 := by
      have := congrArg P3.x heq
      simp at this
      omega
    have hkz : k = k' := by
      have := congrArg P3.z heq
      simp at this
      omega
    subst hix
    subst hkz
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · intro hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    have hkq : k < q := Finset.mem_range.mp hk
    apply Finset.mem_inter.mpr
    constructor
    · exact mem_page1P.mpr ⟨0, k, by omega, by omega, rfl⟩
    · exact mem_page2P.mpr ⟨0, k, by omega, by omega, rfl⟩

/-- Sum of a power of `x*i + y*k` over page 1 equals the triangular sum
`triSum` from `Paper33Yd`. -/
lemma sum_page1P_pow (n q : ℕ) (x y : ℤ) :
    (∑ u ∈ page1P q, (x * (u.x : ℤ) + y * (u.z : ℤ)) ^ n)
      = triSum n q x y := by
  unfold page1P triSum
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_image (by
      intro k hk l hl hkl
      exact congrArg P3.z hkl)]
  · refine Finset.pairwiseDisjoint_iff.mpr ?_
    intro i hi j hj hne
    rcases hne with ⟨u, hu⟩
    obtain ⟨hui, huj⟩ := Finset.mem_inter.mp hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hui
    obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp huj
    have hx : i = j := by
      have h := congrArg P3.x heq
      simp at h
      omega
    exact hx

/-- Sum of a power of `x*j + y*k` over page 2 equals the triangular sum
`triSum` from `Paper33Yd`. -/
lemma sum_page2P_pow (n q : ℕ) (x y : ℤ) :
    (∑ u ∈ page2P q, (x * (u.y : ℤ) + y * (u.z : ℤ)) ^ n)
      = triSum n q x y := by
  unfold page2P triSum
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_image (by
      intro k hk l hl hkl
      exact congrArg P3.z hkl)]
  · refine Finset.pairwiseDisjoint_iff.mpr ?_
    intro i hi j hj hne
    rcases hne with ⟨u, hu⟩
    obtain ⟨hui, huj⟩ := Finset.mem_inter.mp hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hui
    obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp huj
    have hy : i = j := by
      have h := congrArg P3.y heq
      simp at h
      omega
    exact hy

/-- Sum of a power of `x*i + y*k` over the common `z`-axis. -/
lemma sum_intersection_pow (n q : ℕ) (x y : ℤ) :
    (∑ u ∈ page1P q ∩ page2P q,
        (x * (u.x : ℤ) + y * (u.z : ℤ)) ^ n)
      = ∑ k ∈ Finset.range q, (y * (k : ℤ)) ^ n := by
  rw [page1P_inter_page2P, Finset.sum_image (by
    intro k hk l hl hkl
    exact congrArg P3.z hkl)]
  apply Finset.sum_congr rfl
  intro k hk
  simp

/-- Moment sum of `linI a` to the `n`-th power over the triangular book `B_q`. -/
lemma sum_bookP_linI_pow (n q : ℕ) (a : PtZ) :
    (∑ u ∈ bookP q, (linI a u) ^ n)
      = triSum n q a.1 a.2.2 + triSum n q a.2.1 a.2.2
        - ∑ k ∈ Finset.range q, (a.2.2 * (k : ℤ)) ^ n := by
  classical
  let A : Finset P3 := page1P q
  let B : Finset P3 := page2P q
  let f : P3 → ℤ := fun u => (linI a u) ^ n
  have hbook : bookP q = A ∪ (B \ A) := by
    dsimp [A, B, bookP]
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hsum_book : (∑ u ∈ bookP q, f u)
      = (∑ u ∈ A, f u) + (∑ u ∈ B \ A, f u) := by
    rw [hbook, Finset.sum_union Finset.disjoint_sdiff]
  have hpage1 : (∑ u ∈ A, f u) = triSum n q a.1 a.2.2 := by
    dsimp [A, f]
    calc
      (∑ u ∈ page1P q, (linI a u) ^ n)
          = ∑ u ∈ page1P q,
              (a.1 * (u.x : ℤ) + a.2.2 * (u.z : ℤ)) ^ n := by
            apply Finset.sum_congr rfl
            intro u hu
            obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp hu
            simp [linI]
      _ = triSum n q a.1 a.2.2 := sum_page1P_pow n q a.1 a.2.2
  have hpage2 : (∑ u ∈ B, f u) = triSum n q a.2.1 a.2.2 := by
    dsimp [B, f]
    calc
      (∑ u ∈ page2P q, (linI a u) ^ n)
          = ∑ u ∈ page2P q,
              (a.2.1 * (u.y : ℤ) + a.2.2 * (u.z : ℤ)) ^ n := by
            apply Finset.sum_congr rfl
            intro u hu
            obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp hu
            simp [linI]
      _ = triSum n q a.2.1 a.2.2 := sum_page2P_pow n q a.2.1 a.2.2
  have hinter : (∑ u ∈ A ∩ B, f u)
      = ∑ k ∈ Finset.range q, (a.2.2 * (k : ℤ)) ^ n := by
    dsimp [A, B, f]
    calc
      (∑ u ∈ page1P q ∩ page2P q, (linI a u) ^ n)
          = ∑ u ∈ page1P q ∩ page2P q,
              (a.1 * (u.x : ℤ) + a.2.2 * (u.z : ℤ)) ^ n := by
            apply Finset.sum_congr rfl
            intro u hu
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hu
            obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
            simp [linI]
      _ = ∑ k ∈ Finset.range q, (a.2.2 * (k : ℤ)) ^ n :=
            sum_intersection_pow n q a.1 a.2.2
  have hBsplit : (∑ u ∈ B \ A, f u) + (∑ u ∈ A ∩ B, f u) = ∑ u ∈ B, f u := by
    have hsub : A ∩ B ⊆ B := Finset.inter_subset_right
    have h := Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := B) hsub (f := f)
    have heq : B \ A = B \ (A ∩ B) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rwa [heq]
  have hdiff : (∑ u ∈ B \ A, f u) = (∑ u ∈ B, f u) - (∑ u ∈ A ∩ B, f u) := by
    linarith
  rw [hsum_book, hpage1, hdiff, hpage2, hinter]
  ring

/-- Moment sum of `linI a` to the `n`-th power over `Y_d`. -/
lemma sum_Yd_linI_pow (n q : ℕ) (a : PtZ) :
    (∑ u ∈ Yd q, (linI a u) ^ n)
      = triSum n q a.1 a.2.2 + triSum n q a.2.1 a.2.2
        - ∑ k ∈ Finset.range q, (a.2.2 * (k : ℤ)) ^ n
        + (a.1 + a.2.1) ^ n := by
  classical
  have hdisj : Disjoint (bookP q) ({extraP} : Finset P3) := by
    rw [Finset.disjoint_singleton_right]
    exact extraP_not_mem_bookP q
  rw [Yd, Finset.sum_union hdisj, sum_bookP_linI_pow, Finset.sum_singleton]
  have hextra : linI a extraP = a.1 + a.2.1 := by
    simp [linI, extraP]
  rw [hextra]


/-! ## Vanishing of the target power sums in `ZMod m` -/

/-- Sum over `ZMod m` of the `n`-th powers equals the sum over the canonical
range representatives `0, …, m-1`. -/
lemma sum_ZMod_pow_eq_sum_range (m n : ℕ) [NeZero m] :
    (∑ x : ZMod m, x ^ n)
      = ∑ r ∈ Finset.range m, (((r : ℕ) : ZMod m) ^ n) := by
  symm
  -- Reindex the range by the injective map `r ↦ r mod m`.
  refine Finset.sum_nbij (fun r : ℕ => ((r : ℕ) : ZMod m)) ?_ ?_ ?_ ?_
  · intro r hr
    simp
  · intro r hr s hs h
    have hr' : r < m := Finset.mem_range.mp hr
    have hs' : s < m := Finset.mem_range.mp hs
    have hv : ZMod.val (((r : ℕ) : ZMod m)) = ZMod.val (((s : ℕ) : ZMod m)) :=
      congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hr', ZMod.val_cast_of_lt hs'] at hv
    exact hv
  · intro x hx
    refine ⟨x.val, Finset.mem_range.mpr ?_, ?_⟩
    · exact ZMod.val_lt x
    · exact ZMod.natCast_zmod_val x
  · intro r hr
    rfl

/-- The sum of all elements of `ZMod m`, multiplied by `6`, is zero. -/
lemma six_mul_zmod_sum (m : ℕ) [NeZero m] :
    (6 * ∑ x : ZMod m, x) = 0 := by
  have h := sum_ZMod_pow_eq_sum_range m 1
  simp only [pow_one] at h
  rw [h]
  have hcast : (∑ r ∈ Finset.range m, ((r : ℕ) : ZMod m))
      = ((∑ r ∈ Finset.range m, (r : ℤ) : ℤ) : ZMod m) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro r hr
    norm_num
  rw [hcast]
  have h6 : (6 : ZMod m) = ((6 : ℤ) : ZMod m) := by norm_num
  rw [h6, ← Int.cast_mul]
  have hdiv : ((m : ℤ) ∣ 6 * (∑ r ∈ Finset.range m, (r : ℤ))) := by
    refine ⟨3 * ((m : ℤ) - 1), ?_⟩
    linear_combination 3 * int_sum_range_id m
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdiv

/-- The sum of all squares of elements of `ZMod m`, multiplied by `12`, is zero. -/
lemma twelve_mul_zmod_sum_sq (m : ℕ) [NeZero m] :
    (12 * ∑ x : ZMod m, x ^ 2) = 0 := by
  rw [sum_ZMod_pow_eq_sum_range m 2]
  have hcast : (∑ r ∈ Finset.range m, (((r : ℕ) : ZMod m) ^ 2))
      = ((∑ r ∈ Finset.range m, ((r : ℤ) ^ 2) : ℤ) : ZMod m) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro r hr
    norm_num
  rw [hcast]
  have h12 : (12 : ZMod m) = ((12 : ℤ) : ZMod m) := by norm_num
  rw [h12, ← Int.cast_mul]
  have hdiv : ((m : ℤ) ∣ 12 * (∑ r ∈ Finset.range m, (r : ℤ) ^ 2)) := by
    refine ⟨2 * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1), ?_⟩
    linear_combination 2 * int_sum_range_sq m
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdiv

/-- The sum of all cubes of elements of `ZMod m`, multiplied by `120`, is zero. -/
lemma hundredtwenty_mul_zmod_sum_cube (m : ℕ) [NeZero m] :
    (120 * ∑ x : ZMod m, x ^ 3) = 0 := by
  rw [sum_ZMod_pow_eq_sum_range m 3]
  have hcast : (∑ r ∈ Finset.range m, (((r : ℕ) : ZMod m) ^ 3))
      = ((∑ r ∈ Finset.range m, ((r : ℤ) ^ 3) : ℤ) : ZMod m) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro r hr
    norm_num
  rw [hcast]
  have h120 : (120 : ZMod m) = ((120 : ℤ) : ZMod m) := by norm_num
  rw [h120, ← Int.cast_mul]
  have hdiv : ((m : ℤ) ∣ 120 * (∑ r ∈ Finset.range m, (r : ℤ) ^ 3)) := by
    refine ⟨30 * (m : ℤ) * ((m : ℤ) - 1) ^ 2, ?_⟩
    linear_combination 30 * int_sum_range_cube m
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdiv

/-- A power of `linMod3` is the cast of the corresponding power of `linI`. -/
lemma linMod3_pow_cast (m : ℕ) (a : PtZ) (u : P3) (n : ℕ) :
    (linMod3 m a u) ^ n = (((linI a u) ^ n : ℤ) : ZMod m) := by
  unfold linMod3
  rw [Int.cast_pow]

/-- The sum of the `n`-th powers of `linI` over `Y_d` cast to `ZMod m`
equals the sum of the `n`-th powers of `linMod3`. -/
lemma cast_sum_Yd_pow (q n : ℕ) (a : PtZ) :
    ((∑ u ∈ Yd q, (linI a u) ^ n : ℤ) : ZMod (q * q + 1))
      = ∑ u ∈ Yd q, (linMod3 (q * q + 1) a u) ^ n := by
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  exact (linMod3_pow_cast (q * q + 1) a u n).symm

/-- If `linMod3` is injective on `Y_d`, then it is bijective onto `ZMod m`
(since both sets have cardinality `m`), and therefore the power sums over
`Y_d` agree with the power sums over all residues. -/
lemma sum_Yd_mod_pow_eq_ZMod (q n : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    (∑ u ∈ Yd q, (linMod3 (q * q + 1) a u) ^ n)
      = ∑ x : ZMod (q * q + 1), x ^ n := by
  classical
  haveI : NeZero (q * q + 1) := ⟨by omega⟩
  let m : ℕ := q * q + 1
  let f : P3 → ZMod m := fun u => linMod3 m a u
  -- Injectivity of `f` as a map on the subtype `Yd q`.
  have hinj' : Function.Injective (fun u : Yd q => f u.val) := by
    intro u v huv
    exact Subtype.ext (hinj (by simp) (by simp) huv)
  have hcard : Fintype.card (Yd q) = Fintype.card (ZMod m) := by
    rw [Fintype.card_coe, Yd_card, ZMod.card]
  have hbij := (Fintype.bijective_iff_injective_and_card (fun u : Yd q => f u.val)).mpr
    ⟨hinj', hcard⟩
  have hsurj : Function.Surjective (fun u : Yd q => f u.val) := hbij.2
  have himg : (Yd q).image f = (Finset.univ : Finset (ZMod m)) := by
    ext x
    constructor
    · intro hx; simp
    · intro hx
      obtain ⟨u, hu⟩ := hsurj x
      exact Finset.mem_image.mpr ⟨u.val, u.property, hu⟩
  calc
    (∑ u ∈ Yd q, (linMod3 m a u) ^ n)
        = ∑ u ∈ Yd q, (f u) ^ n := rfl
    _ = ∑ x ∈ (Yd q).image f, x ^ n := by
          rw [Finset.sum_image hinj]
    _ = ∑ x ∈ (Finset.univ : Finset (ZMod m)), x ^ n := by rw [himg]
    _ = ∑ x : ZMod m, x ^ n := rfl


/-! ## Exact first, second and third moment formulas -/

/-- Exact integer numerator of the first moment over `Y_d`. -/
lemma T1_formula (q : ℕ) (a : PtZ) :
    6 * (∑ u ∈ Yd q, linI a u)
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (a.1 + a.2.2)
        + (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (a.2.1 + a.2.2)
        - 3 * a.2.2 * (q : ℤ) * ((q : ℤ) - 1)
        + 6 * (a.1 + a.2.1) := by
  have hY := sum_Yd_linI_pow 1 q a
  simp only [pow_one] at hY
  rw [hY]
  have hsumk : (∑ k ∈ Finset.range q, a.2.2 * (k : ℤ))
      = a.2.2 * (∑ k ∈ Finset.range q, (k : ℤ)) := by
    rw [Finset.mul_sum]
  rw [hsumk]
  have ht1 := triSum_one q a.1 a.2.2
  have ht2 := triSum_one q a.2.1 a.2.2
  have hk := int_sum_range_id q
  linear_combination ht1 + ht2 - 3 * a.2.2 * hk

/-- Exact integer numerator of the second moment over `Y_d`. -/
lemma T2_formula (q : ℕ) (a : PtZ) :
    12 * (∑ u ∈ Yd q, (linI a u) ^ 2)
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1)
          * ((q : ℤ) * (a.1 ^ 2 + a.1 * a.2.2 + a.2.2 ^ 2) - 2 * a.1 * a.2.2)
        + (q : ℤ) * ((q : ℤ) ^ 2 - 1)
          * ((q : ℤ) * (a.2.1 ^ 2 + a.2.1 * a.2.2 + a.2.2 ^ 2) - 2 * a.2.1 * a.2.2)
        - 2 * a.2.2 ^ 2 * (q : ℤ) * ((q : ℤ) - 1) * (2 * (q : ℤ) - 1)
        + 12 * (a.1 + a.2.1) ^ 2 := by
  have hY := sum_Yd_linI_pow 2 q a
  rw [hY]
  have hsumk : (∑ k ∈ Finset.range q, (a.2.2 * (k : ℤ)) ^ 2)
      = a.2.2 ^ 2 * (∑ k ∈ Finset.range q, (k : ℤ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hsumk]
  have ht1 := triSum_two q a.1 a.2.2
  have ht2 := triSum_two q a.2.1 a.2.2
  have hsq := int_sum_range_sq q
  linear_combination ht1 + ht2 - 2 * a.2.2 ^ 2 * hsq

/-- Exact integer numerator of the third moment over `Y_d`. -/
lemma T3_formula (q : ℕ) (a : PtZ) :
    120 * (∑ u ∈ Yd q, (linI a u) ^ 3)
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (a.1 + a.2.2)
          * (6 * (q : ℤ) ^ 2 * (a.1 ^ 2 + a.2.2 ^ 2)
              - 4 * (a.1 ^ 2 + a.2.2 ^ 2)
              - 15 * (q : ℤ) * a.1 * a.2.2 + 10 * a.1 * a.2.2)
        + (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (a.2.1 + a.2.2)
          * (6 * (q : ℤ) ^ 2 * (a.2.1 ^ 2 + a.2.2 ^ 2)
              - 4 * (a.2.1 ^ 2 + a.2.2 ^ 2)
              - 15 * (q : ℤ) * a.2.1 * a.2.2 + 10 * a.2.1 * a.2.2)
        - 30 * a.2.2 ^ 3 * (q : ℤ) ^ 2 * ((q : ℤ) - 1) ^ 2
        + 120 * (a.1 + a.2.1) ^ 3 := by
  have hY := sum_Yd_linI_pow 3 q a
  rw [hY]
  have hsumk : (∑ k ∈ Finset.range q, (a.2.2 * (k : ℤ)) ^ 3)
      = a.2.2 ^ 3 * (∑ k ∈ Finset.range q, (k : ℤ) ^ 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hsumk]
  have ht1 := triSum_three q a.1 a.2.2
  have ht2 := triSum_three q a.2.1 a.2.2
  have hcube := int_sum_range_cube q
  linear_combination ht1 + ht2 - 30 * a.2.2 ^ 3 * hcube


/-! ## The three residues `L_0, Q_0, C_0` of the paper and their divisibility -/

/-- The residue numerator `L_0 = -(q-3)(2s+c)` from the proof of
`thm:wildfamily`. -/
def momL (q s c : ℤ) : ℤ := -(q - 3) * (2 * s + c)

/-- The residue numerator `Q_0 = 2(7s²-2P+(2q+1)cs+(q-1)c²)`. -/
def momQ (q s P c : ℤ) : ℤ :=
  2 * (7 * s ^ 2 - 2 * P + (2 * q + 1) * c * s + (q - 1) * c ^ 2)

/-- The residue numerator `C_0` (the whole bracket is multiplied by `10`). -/
def momC (q s P c : ℤ) : ℤ :=
  10 * (2 * q * (s ^ 3 - 3 * P * s - c ^ 3)
        + 12 * (s ^ 3 - 3 * P * s) + 36 * P * s
        - 3 * c * (s ^ 2 - 2 * P) - 3 * c ^ 2 * s)

/-- Quotient in the first moment congruence. -/
def quo1 (q s c : ℤ) : ℤ := 2 * c * q - 3 * c + q * s

/-- Quotient in the second moment congruence. -/
def quo2 (q s P c : ℤ) : ℤ :=
  2 * c ^ 2 * q ^ 2 - 4 * c ^ 2 * q + 2 * c ^ 2
    + s ^ 2 * (q ^ 2 - 2)
    + s * (c * q ^ 2 - 2 * c * q - 2 * c)
    + P * (4 - 2 * q ^ 2)

/-- Quotient in the third moment congruence. -/
def quo3 (q s P c : ℤ) : ℤ :=
  12 * c ^ 3 * q ^ 3 - 30 * c ^ 3 * q ^ 2 + 28 * c ^ 3 * q
    + s ^ 3 * (6 * q ^ 3 - 16 * q)
    + s ^ 2 * (6 * c * q ^ 3 - 15 * c * q ^ 2 - 6 * c * q + 30 * c)
    + s * P * (-18 * q ^ 3 + 48 * q)
    + s * (6 * c ^ 2 * q ^ 3 - 15 * c ^ 2 * q ^ 2 - 6 * c ^ 2 * q + 30 * c ^ 2)
    + P * (-12 * c * q ^ 3 + 30 * c * q ^ 2 + 12 * c * q - 60 * c)

/-- Exact first moment congruence: `6 ∑ φ ≡ L_0 mod q²+1`. -/
lemma T1_sub_momL (q : ℕ) (a : PtZ) :
    6 * (∑ u ∈ Yd q, linI a u)
        - momL (q : ℤ) (a.1 + a.2.1) a.2.2
      = ((q : ℤ) ^ 2 + 1) * quo1 (q : ℤ) (a.1 + a.2.1) a.2.2 := by
  rw [T1_formula]
  unfold momL quo1
  ring

/-- Exact second moment congruence: `12 ∑ φ² ≡ Q_0 mod q²+1`. -/
lemma T2_sub_momQ (q : ℕ) (a : PtZ) :
    12 * (∑ u ∈ Yd q, (linI a u) ^ 2)
        - momQ (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2
      = ((q : ℤ) ^ 2 + 1)
          * quo2 (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 := by
  rw [T2_formula]
  unfold momQ quo2
  ring

/-- Exact third moment congruence: `120 ∑ φ³ ≡ C_0 mod q²+1`. -/
lemma T3_sub_momC (q : ℕ) (a : PtZ) :
    120 * (∑ u ∈ Yd q, (linI a u) ^ 3)
        - momC (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2
      = ((q : ℤ) ^ 2 + 1)
          * quo3 (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 := by
  rw [T3_formula]
  unfold momC quo3
  ring

/-- Divisibility of the first moment numerator induced by injectivity. -/
lemma six_mul_sum_Yd_dvd (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ((q * q + 1 : ℕ) : ℤ) ∣ 6 * (∑ u ∈ Yd q, linI a u) := by
  haveI : NeZero (q * q + 1) := ⟨by omega⟩
  have hsum := sum_Yd_mod_pow_eq_ZMod q 1 a hinj
  simp only [pow_one] at hsum
  have hcast : ((∑ u ∈ Yd q, linI a u : ℤ) : ZMod (q * q + 1))
      = ∑ u ∈ Yd q, linMod3 (q * q + 1) a u := by
    have h := cast_sum_Yd_pow q 1 a
    simpa using h
  have hz : ((6 * (∑ u ∈ Yd q, linI a u) : ℤ) : ZMod (q * q + 1)) = 0 := by
    rw [Int.cast_mul]
    have h6 : ((6 : ℤ) : ZMod (q * q + 1)) = 6 := by norm_num
    rw [h6, hcast, hsum]
    exact six_mul_zmod_sum (q * q + 1)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * q + 1)).mp hz

/-- Divisibility of the second moment numerator induced by injectivity. -/
lemma twelve_mul_sum_Yd_sq_dvd (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ((q * q + 1 : ℕ) : ℤ) ∣ 12 * (∑ u ∈ Yd q, (linI a u) ^ 2) := by
  haveI : NeZero (q * q + 1) := ⟨by omega⟩
  have hsum := sum_Yd_mod_pow_eq_ZMod q 2 a hinj
  have hcast : ((∑ u ∈ Yd q, (linI a u) ^ 2 : ℤ) : ZMod (q * q + 1))
      = ∑ u ∈ Yd q, (linMod3 (q * q + 1) a u) ^ 2 :=
    cast_sum_Yd_pow q 2 a
  have hz : ((12 * (∑ u ∈ Yd q, (linI a u) ^ 2) : ℤ) : ZMod (q * q + 1)) = 0 := by
    rw [Int.cast_mul]
    have h12 : ((12 : ℤ) : ZMod (q * q + 1)) = 12 := by norm_num
    rw [h12, hcast, hsum]
    exact twelve_mul_zmod_sum_sq (q * q + 1)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * q + 1)).mp hz

/-- Divisibility of the third moment numerator induced by injectivity. -/
lemma hundredtwenty_mul_sum_Yd_cube_dvd (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ((q * q + 1 : ℕ) : ℤ) ∣ 120 * (∑ u ∈ Yd q, (linI a u) ^ 3) := by
  haveI : NeZero (q * q + 1) := ⟨by omega⟩
  have hsum := sum_Yd_mod_pow_eq_ZMod q 3 a hinj
  have hcast : ((∑ u ∈ Yd q, (linI a u) ^ 3 : ℤ) : ZMod (q * q + 1))
      = ∑ u ∈ Yd q, (linMod3 (q * q + 1) a u) ^ 3 :=
    cast_sum_Yd_pow q 3 a
  have hz : ((120 * (∑ u ∈ Yd q, (linI a u) ^ 3) : ℤ) : ZMod (q * q + 1)) = 0 := by
    rw [Int.cast_mul]
    have h120 : ((120 : ℤ) : ZMod (q * q + 1)) = 120 := by norm_num
    rw [h120, hcast, hsum]
    exact hundredtwenty_mul_zmod_sum_cube (q * q + 1)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * q + 1)).mp hz

/-- The first residue numerator `L_0` is divisible by `q²+1`. -/
lemma momL_dvd (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ((q * q + 1 : ℕ) : ℤ) ∣
      momL (q : ℤ) (a.1 + a.2.1) a.2.2 := by
  have h6 := six_mul_sum_Yd_dvd q a hinj
  have hmcast : ((q * q + 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + 1 := by push_cast; ring
  have hdiff := T1_sub_momL q a
  rw [hmcast] at h6
  have hd : ((q : ℤ) ^ 2 + 1) ∣
      6 * (∑ u ∈ Yd q, linI a u)
        - momL (q : ℤ) (a.1 + a.2.1) a.2.2 :=
    ⟨quo1 (q : ℤ) (a.1 + a.2.1) a.2.2, hdiff⟩
  have hres := dvd_sub h6 hd
  have heq : 6 * (∑ u ∈ Yd q, linI a u)
      - (6 * (∑ u ∈ Yd q, linI a u)
          - momL (q : ℤ) (a.1 + a.2.1) a.2.2)
      = momL (q : ℤ) (a.1 + a.2.1) a.2.2 := by ring
  rw [hmcast, ← heq]
  exact hres

/-- The second residue numerator `Q_0` is divisible by `q²+1`. -/
lemma momQ_dvd (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ((q * q + 1 : ℕ) : ℤ) ∣
      momQ (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 := by
  have h12 := twelve_mul_sum_Yd_sq_dvd q a hinj
  have hmcast : ((q * q + 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + 1 := by push_cast; ring
  have hdiff := T2_sub_momQ q a
  rw [hmcast] at h12
  have hd : ((q : ℤ) ^ 2 + 1) ∣
      12 * (∑ u ∈ Yd q, (linI a u) ^ 2)
        - momQ (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 :=
    ⟨quo2 (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2, hdiff⟩
  have hres := dvd_sub h12 hd
  have heq : 12 * (∑ u ∈ Yd q, (linI a u) ^ 2)
      - (12 * (∑ u ∈ Yd q, (linI a u) ^ 2)
          - momQ (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2)
      = momQ (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 := by ring
  rw [hmcast, ← heq]
  exact hres

/-- The third residue numerator `C_0` is divisible by `q²+1`. -/
lemma momC_dvd (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ((q * q + 1 : ℕ) : ℤ) ∣
      momC (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 := by
  have h120 := hundredtwenty_mul_sum_Yd_cube_dvd q a hinj
  have hmcast : ((q * q + 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + 1 := by push_cast; ring
  have hdiff := T3_sub_momC q a
  rw [hmcast] at h120
  have hd : ((q : ℤ) ^ 2 + 1) ∣
      120 * (∑ u ∈ Yd q, (linI a u) ^ 3)
        - momC (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 :=
    ⟨quo3 (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2, hdiff⟩
  have hres := dvd_sub h120 hd
  have heq : 120 * (∑ u ∈ Yd q, (linI a u) ^ 3)
      - (120 * (∑ u ∈ Yd q, (linI a u) ^ 3)
          - momC (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2)
      = momC (q : ℤ) (a.1 + a.2.1) (a.1 * a.2.1) a.2.2 := by ring
  rw [hmcast, ← heq]
  exact hres


/-! ## Prime-divisor reduction for the wildness proof -/

/-- `3` never divides `q^2 + 1`. -/
lemma three_not_dvd_sq_add_one (q : ℕ) : ¬ 3 ∣ q * q + 1 := by
  intro h
  have hz : ((q * q + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hq : ((q : ZMod 3) ^ 2 + 1) = 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, pow_two] using hz
  -- The finite check in `ZMod 3` is kernel computation.
  have hne : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide
  exact hne (q : ZMod 3) hq

/-- For even `q`, `2` does not divide `q^2 + 1`. -/
lemma two_not_dvd_sq_add_one_of_even (q : ℕ) (hq : Even q) : ¬ 2 ∣ q * q + 1 := by
  rcases hq with ⟨k, rfl⟩
  intro h
  have hz : (((k + k) * (k + k) + 1 : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hq0 : ((k + k : ℕ) : ZMod 2) = 0 := by
    rw [show k + k = 2 * k by omega]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
    rw [h20, zero_mul]
  have h1 : ((1 : ℕ) : ZMod 2) = 0 := by
    have hs : (((k + k) * (k + k) + 1 : ℕ) : ZMod 2)
        = (((k + k : ℕ) : ZMod 2) ^ 2 + 1) := by push_cast; ring
    rw [hs, hq0] at hz
    simpa using hz
  have h21 : (2 : ℕ) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 2).mp h1
  omega

/-- The algebraic core of the moment argument, stated over an arbitrary
field.  From the three residue equations for `L_0`, `Q_0`, `C_0` and the
nonvanishing of `q-3, 2, 10, 15, q` one gets `s = P = c = 0`. -/
lemma moment_algebra_zero {F : Type*} [Field F] (q s P c : F)
    (hL : (q - 3) * (2 * s + c) = 0)
    (hQ : 2 * (7 * s ^ 2 - 2 * P + (2 * q + 1) * c * s + (q - 1) * c ^ 2) = 0)
    (hC : 10 * (2 * q * (s ^ 3 - 3 * P * s - c ^ 3)
        + 12 * (s ^ 3 - 3 * P * s) + 36 * P * s
        - 3 * c * (s ^ 2 - 2 * P) - 3 * c ^ 2 * s) = 0)
    (hq3 : q - 3 ≠ 0) (h2 : (2 : F) ≠ 0) (h10 : (10 : F) ≠ 0)
    (h15 : (15 : F) ≠ 0) (hq : q ≠ 0) :
    s = 0 ∧ P = 0 ∧ c = 0 := by
  -- `L_0 = 0` first yields `c = -2s`.
  have hsc : 2 * s + c = 0 := by
    rcases mul_eq_zero.mp hL with h | h
    · exact absurd h hq3
    · exact h
  have hc : c = -2 * s := by linear_combination hsc
  -- Substituting into `Q_0 = 0` yields `2s² = 2P`, i.e. `s² - 2P = 0`.
  have hQb : 7 * s ^ 2 - 2 * P + (2 * q + 1) * c * s + (q - 1) * c ^ 2 = 0 := by
    rcases mul_eq_zero.mp hQ with h | h
    · exact absurd h h2
    · exact h
  have hP : s ^ 2 - 2 * P = 0 := by
    have hsub := hQb
    rw [hc] at hsub
    ring_nf at hsub
    simpa [mul_comm] using hsub
  -- Substituting both into the bracket of `C_0` produces `15 q s^3 = 0`.
  have hCb : 2 * q * (s ^ 3 - 3 * P * s - c ^ 3)
        + 12 * (s ^ 3 - 3 * P * s) + 36 * P * s
        - 3 * c * (s ^ 2 - 2 * P) - 3 * c ^ 2 * s = 0 := by
    rcases mul_eq_zero.mp hC with h | h
    · exact absurd h h10
    · exact h
  have htarget : (15 : F) * q * s ^ 3 = 0 := by
    have hsub := hCb
    rw [hc] at hsub
    linear_combination hsub - 3 * s * (q + 2) * hP
  have h15q : (15 : F) * q ≠ 0 := mul_ne_zero h15 hq
  have hs3 : s ^ 3 = 0 := (mul_eq_zero.mp htarget).resolve_left h15q
  have hs : s = 0 := by
    rw [pow_succ] at hs3
    rcases mul_eq_zero.mp hs3 with h | h
    · have h2z : s ^ 2 = 0 := h
      rw [sq] at h2z
      rcases mul_eq_zero.mp h2z with h' | h'
      · exact h'
      · exact h'
    · exact h
  have hP0 : P = 0 := by
    have h := hP
    rw [hs] at h
    have hneg : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
    have h' : (-2 : F) * P = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hneg
  have hc0 : c = 0 := by rw [hc, hs]; ring
  exact ⟨hs, hP0, hc0⟩

/-- Surjectivity of `linMod3` on `Y_d` when it is injective, by cardinality. -/
lemma linMod3_surjective_of_inj (q : ℕ) (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    Function.Surjective (fun u : Yd q => linMod3 (q * q + 1) a u.val) := by
  classical
  let m : ℕ := q * q + 1
  have hcard : Fintype.card (Yd q) = Fintype.card (ZMod m) := by
    rw [Fintype.card_coe, Yd_card, ZMod.card]
  have hinj' : Function.Injective (fun u : Yd q => linMod3 m a u.val) := by
    intro u v huv
    exact Subtype.ext (hinj (by simp) (by simp) huv)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj', hcard⟩ |>.2

/-- No prime `p ≥ 7` can divide `q²+1` when a residue injection on `Y_d`
exists. -/
lemma prime_ge_seven_contra (q : ℕ) (hq4 : 4 ≤ q) (a : PtZ) (p : ℕ)
    (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hpm : p ∣ q * q + 1)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    False := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let m : ℕ := q * q + 1
  -- Reduce the defining equation of `m` modulo `p`.
  have hmz : ((m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
  have hq2 : ((q : ZMod p) ^ 2 + 1) = 0 := by
    have hcast : ((m : ℕ) : ZMod p) = ((q : ZMod p) ^ 2 + 1) := by
      dsimp [m]
      push_cast
      ring
    rwa [hcast] at hmz
  -- Nonvanishing of the numbers that occur in the moment argument.
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hp10 : ¬ p ∣ 10 := by
    intro h
    have h' : p ∣ 2 * 5 := by simpa using h
    rcases hp.dvd_mul.mp h' with h2 | h5
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have hp15 : ¬ p ∣ 15 := by
    intro h
    have h' : p ∣ 3 * 5 := by simpa using h
    rcases hp.dvd_mul.mp h' with h3 | h5
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have hp1 : ¬ p ∣ 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h => hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h10ne : (10 : ZMod p) ≠ 0 := fun h => hp10 ((ZMod.natCast_eq_zero_iff 10 p).mp h)
  have h15ne : (15 : ZMod p) ≠ 0 := fun h => hp15 ((ZMod.natCast_eq_zero_iff 15 p).mp h)
  have hqne : (q : ZMod p) ≠ 0 := by
    intro hq0
    have h1z : ((1 : ℕ) : ZMod p) = 0 := by
      have h := hq2
      rw [hq0] at h
      simpa using h
    exact hp1 ((ZMod.natCast_eq_zero_iff 1 p).mp h1z)
  have hq3ne : (q : ZMod p) - 3 ≠ 0 := by
    intro h0
    have hqeq : (q : ZMod p) = 3 := sub_eq_zero.mp h0
    have h10z : ((10 : ℕ) : ZMod p) = 0 := by
      have h := hq2
      rw [hqeq] at h
      have h' : ((3 : ZMod p) ^ 2 + 1) = ((10 : ℕ) : ZMod p) := by norm_num
      rw [h'] at h
      exact h
    exact hp10 ((ZMod.natCast_eq_zero_iff 10 p).mp h10z)
  -- The three moment divisibilities, transported to `ZMod p`.
  let sZ : ℤ := a.1 + a.2.1
  let PZ : ℤ := a.1 * a.2.1
  let cZ : ℤ := a.2.2
  let sF : ZMod p := (sZ : ZMod p)
  let PF : ZMod p := (PZ : ZMod p)
  let cF : ZMod p := (cZ : ZMod p)
  have hpmZ : (p : ℤ) ∣ ((q * q + 1 : ℕ) : ℤ) := by exact_mod_cast hpm
  have hL0 : ((momL (q : ℤ) sZ cZ : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_trans hpmZ (momL_dvd q a hinj))
  have hQ0 : ((momQ (q : ℤ) sZ PZ cZ : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_trans hpmZ (momQ_dvd q a hinj))
  have hC0 : ((momC (q : ℤ) sZ PZ cZ : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (dvd_trans hpmZ (momC_dvd q a hinj))
  have hL : ((q : ZMod p) - 3) * (2 * sF + cF) = 0 := by
    have hcast : ((momL (q : ℤ) sZ cZ : ℤ) : ZMod p)
        = -(((q : ZMod p) - 3) * (2 * sF + cF)) := by
      dsimp [momL, sF, sZ, cF, cZ]
      push_cast
      ring
    rw [hcast] at hL0
    exact neg_eq_zero.mp hL0
  have hQ : 2 * (7 * sF ^ 2 - 2 * PF + (2 * (q : ZMod p) + 1) * cF * sF
      + ((q : ZMod p) - 1) * cF ^ 2) = 0 := by
    have hcast : ((momQ (q : ℤ) sZ PZ cZ : ℤ) : ZMod p)
        = 2 * (7 * sF ^ 2 - 2 * PF + (2 * (q : ZMod p) + 1) * cF * sF
            + ((q : ZMod p) - 1) * cF ^ 2) := by
      dsimp [momQ, sF, sZ, PF, PZ, cF, cZ]
      push_cast
      ring
    rwa [hcast] at hQ0
  have hC : 10 * (2 * (q : ZMod p) * (sF ^ 3 - 3 * PF * sF - cF ^ 3)
        + 12 * (sF ^ 3 - 3 * PF * sF) + 36 * PF * sF
        - 3 * cF * (sF ^ 2 - 2 * PF) - 3 * cF ^ 2 * sF) = 0 := by
    have hcast : ((momC (q : ℤ) sZ PZ cZ : ℤ) : ZMod p)
        = 10 * (2 * (q : ZMod p) * (sF ^ 3 - 3 * PF * sF - cF ^ 3)
            + 12 * (sF ^ 3 - 3 * PF * sF) + 36 * PF * sF
            - 3 * cF * (sF ^ 2 - 2 * PF) - 3 * cF ^ 2 * sF) := by
      dsimp [momC, sF, sZ, PF, PZ, cF, cZ]
      push_cast
      ring
    rwa [hcast] at hC0
  -- Field algebra: all three linear invariants vanish.
  have hzero := moment_algebra_zero (q : ZMod p) sF PF cF hL hQ hC
    hq3ne h2ne h10ne h15ne hqne
  -- Hence the coefficients `a₁, a₂, a₃` are all `0` in `ZMod p`.
  let AF : ZMod p := (a.1 : ZMod p)
  let BF : ZMod p := (a.2.1 : ZMod p)
  let CF : ZMod p := (a.2.2 : ZMod p)
  have hsAB : AF + BF = 0 := by
    have h := hzero.1
    simpa [sF, sZ, AF, BF] using h
  have hPab : AF * BF = 0 := by
    have h := hzero.2.1
    simpa [PF, PZ, AF, BF] using h
  have hCF : CF = 0 := by
    have h := hzero.2.2
    simpa [cF, cZ, CF] using h
  have hBF : BF = -AF := by linear_combination hsAB
  have hAsq : AF ^ 2 = 0 := by
    have h := hPab
    rw [hBF] at h
    have h' : AF * (-AF) = -(AF ^ 2) := by ring
    rw [h'] at h
    exact neg_eq_zero.mp h
  have hAF : AF = 0 := by
    have h := hAsq
    rw [pow_two] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact h'
  have hBF0 : BF = 0 := by rw [hBF, hAF]; ring
  have hpa : (p : ℤ) ∣ a.1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a.1 p).mp (by simpa [AF] using hAF)
  have hpb : (p : ℤ) ∣ a.2.1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a.2.1 p).mp (by simpa [BF] using hBF0)
  have hpc : (p : ℤ) ∣ a.2.2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a.2.2 p).mp (by simpa [CF] using hCF)
  -- Surjectivity supplies a point `U ∈ Y_d` with `φ_a(U) = 1 mod m`.
  obtain ⟨u, hu⟩ := linMod3_surjective_of_inj q a hinj (1 : ZMod (q * q + 1))
  let U : P3 := u.val
  have hu' : ((linI a U : ℤ) : ZMod (q * q + 1)) = 1 := by
    simpa [linMod3, U] using hu
  have hlin_dvd : (p : ℤ) ∣ linI a U := by
    unfold linI
    apply dvd_add
    · apply dvd_add
      · exact dvd_mul_of_dvd_left hpa (U.x : ℤ)
      · exact dvd_mul_of_dvd_left hpb (U.y : ℤ)
    · exact dvd_mul_of_dvd_left hpc (U.z : ℤ)
  obtain ⟨k, hk⟩ := hlin_dvd
  have hmodp : ((((p : ℤ) * k : ℤ)) : ZMod (q * q + 1)) = 1 := by
    rw [← hk]
    exact hu'
  have hzeroM : ((((p : ℤ) * k - 1 : ℤ)) : ZMod (q * q + 1)) = 0 := by
    rw [Int.cast_sub, hmodp]
    ring
  have hmdvd : ((q * q + 1 : ℕ) : ℤ) ∣ ((p : ℤ) * k - 1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * q + 1)).mp hzeroM
  -- Reducing this divisibility modulo `p` gives `-1 = 0` in `ZMod p`.
  have hm0p : (((q * q + 1 : ℕ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpmZ
  have hmul0 : ((((p : ℤ) * k - 1 : ℤ)) : ZMod p) = 0 := by
    rcases hmdvd with ⟨t, ht⟩
    rw [ht, Int.cast_mul, hm0p, zero_mul]
  have hleft : ((((p : ℤ) * k - 1 : ℤ)) : ZMod p) = -1 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_one]
    have hpz : ((p : ℤ) : ZMod p) = 0 := by
      have hnat : ((p : ℤ) : ZMod p) = (p : ZMod p) := by norm_num
      rw [hnat, ZMod.natCast_self]
    rw [hpz, zero_mul, zero_sub]
  have hneg1 : (-1 : ZMod p) = 0 := by rw [← hleft, hmul0]
  have h1z : ((1 : ℕ) : ZMod p) = 0 := by
    simpa using congrArg Neg.neg hneg1
  exact hp1 ((ZMod.natCast_eq_zero_iff 1 p).mp h1z)


/-! ## The arithmetic bridge and the main wild-family theorem -/

/-- Explicit arithmetic bridge: `q^2+1` is not a power of `5` for even
`q ≥ 4`.  This is the elementary Gaussian-integer step at the end of the
proof of `thm:wildfamily`; it is isolated here as a named `Prop`. -/
def FivePowNoSolution : Prop :=
  ∀ q e : ℕ, 4 ≤ q → Even q → q * q + 1 = 5 ^ e → False

/-- Every prime divisor of `q^2+1` must be `5`, assuming a residue injection
on `Y_d` exists and `q ≥ 4` is even. -/
lemma prime_dvd_sq_add_one_eq_five (q : ℕ) (hq4 : 4 ≤ q) (hqeven : Even q)
    (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3))
    {p : ℕ} (hp : Nat.Prime p) (hpm : p ∣ q * q + 1) : p = 5 := by
  classical
  by_contra hne5
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpm
    exact two_not_dvd_sq_add_one_of_even q hqeven hpm
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hpm
    exact three_not_dvd_sq_add_one q hpm
  have hp_ge7 : 7 ≤ p := by
    by_contra hlt
    have hp2le : 2 ≤ p := hp.two_le
    have hle : p ≤ 6 := by omega
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hp
    · exact hne5 rfl
    · norm_num at hp
  exact prime_ge_seven_contra q hq4 a p hp hp_ge7 hpm hinj

/-- If a residue injection on `Y_d` exists (with `q ≥ 4` even), then
`q^2+1` is a power of `5`. -/
lemma sq_add_one_eq_five_pow_of_inj (q : ℕ) (hq4 : 4 ≤ q) (hqeven : Even q)
    (a : PtZ)
    (hinj : Set.InjOn (fun u : P3 => linMod3 (q * q + 1) a u) (Yd q : Set P3)) :
    ∃ e : ℕ, q * q + 1 = 5 ^ e := by
  classical
  let m : ℕ := q * q + 1
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hall : ∀ {d : ℕ}, Nat.Prime d → d ∣ m → d = 5 := by
    intro d hd hdm
    exact prime_dvd_sq_add_one_eq_five q hq4 hqeven a hinj hd hdm
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (n := m) (p := 5) hm0 hall
  exact ⟨m.primeFactorsList.length, by simpa [m] using hpow⟩

/-- Non-injectivity of `Y_d` modulo `q^2+1` for even `q ≥ 4`, conditional
on the explicit arithmetic bridge `FivePowNoSolution`. -/
theorem Yd_no_residue_injection (hbridge : FivePowNoSolution) (q : ℕ)
    (hqeven : Even q) (hq4 : 4 ≤ q) : ¬ ResidueInj q := by
  rintro ⟨a, hinj⟩
  obtain ⟨e, he⟩ := sq_add_one_eq_five_pow_of_inj q hq4 hqeven a hinj
  exact hbridge q e hq4 hqeven he

/-- Theorem `thm:wildfamily` of Paper 33 v4.

For every odd `d ≥ 3`, putting `q = d+1` and `m = q^2+1`, the set
`Y_d = B_q ∪ {(1,1,0)}` has size `m`, three degree-one points, `m-4`
higher-degree points, matching number `(q^2-4)/2`, margin `-2`, is wild,
and admits no linear residue injection modulo `m`. -/
theorem thm_wildfamily (hbridge : FivePowNoSolution) (d : ℕ)
    (hd : Odd d) (hd3 : 3 ≤ d) :
    let q := d + 1
    let m := q * q + 1
    (Yd q).card = m ∧
    n1 (Yd q) = 3 ∧
    Dcount (Yd q) = m - 4 ∧
    vm (Yd q) = (q * q - 4) / 2 ∧
    margin (Yd q) = -2 ∧
    Wild (Yd q) ∧
    ¬ ResidueInj q := by
  -- Write `d = 2k+1`; then `q = d+1 = 2(k+1)` is even and at least `4`.
  obtain ⟨k, hk⟩ := hd
  have hqeq : d + 1 = (k + 1) + (k + 1) := by omega
  have hq4 : 4 ≤ d + 1 := by omega
  have hqeven : Even (d + 1) := ⟨k + 1, hqeq⟩
  have hq2le : 2 ≤ d + 1 := by omega
  have hqk : d + 1 = 2 * (k + 1) := by omega
  have hk2 : 2 ≤ k + 1 := by omega
  -- Cardinality, degree-one count and higher-degree count.
  have hcard : (Yd (d + 1)).card = (d + 1) * (d + 1) + 1 := by
    rw [Yd_card]
  have hn1 : n1 (Yd (d + 1)) = 3 := Yd_n1 (d + 1) hq2le
  have hD : Dcount (Yd (d + 1)) = ((d + 1) * (d + 1) + 1) - 4 := by
    rw [Yd_Dcount (d + 1) hq2le]
    have hsq : 16 ≤ (d + 1) * (d + 1) := by
      have : 4 * 4 ≤ (d + 1) * (d + 1) := Nat.mul_le_mul hq4 hq4
      norm_num at this ⊢
      omega
    omega
  -- Matching number and margin from `Paper33Yd`.
  have hvm : vm (Yd (d + 1)) =
      ((d + 1) * (d + 1) - 4) / 2 :=
    Yd_vm (d + 1) (k + 1) hqk hk2
  have hmargin : margin (Yd (d + 1)) = -2 :=
    Yd_margin (d + 1) (k + 1) hqk hk2
  have hwild : Wild (Yd (d + 1)) := by
    unfold Wild
    rw [hmargin]
    norm_num
  have hnoinj : ¬ ResidueInj (d + 1) :=
    Yd_no_residue_injection hbridge (d + 1) hqeven hq4
  exact ⟨hcard, hn1, hD, hvm, hmargin, hwild, hnoinj⟩

end

end NumericalSemigroup.Paper33
