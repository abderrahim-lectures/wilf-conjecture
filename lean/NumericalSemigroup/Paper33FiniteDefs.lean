import NumericalSemigroup.Paper33Base

/-!
# Paper 33 finite-audit definitions

This module collects the exact combinatorial definitions used to state the
finite enumeration results of Paper 33 (`results/formalization-paper33.md`).
All sets are finite subsets of `P3 = ℕ × ℕ × ℕ` (monomial exponent vectors).
The definitions mirror the exact enumerators of the campaign verifiers in
`research/etame-rit-n3/`, `research/etame-rit-n3b/` and `research/etame-rit-n3c/`.
No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

/-! ## Elementary monomial helpers -/

/-- Total degree of a three-variable monomial. -/
def faDeg3 (u : P3) : ℕ := u.x + u.y + u.z

/-- Coordinatewise order on monomials as a boolean test. -/
def faLeP3b (u v : P3) : Bool :=
  decide (u.x ≤ v.x) && decide (u.y ≤ v.y) && decide (u.z ≤ v.z)

/-- `u ≤ v` in the monomial order. -/
def faLeP3 (u v : P3) : Prop := ple u v

/-- The box `[0,a] × [0,b] × [0,c]` of monomials. -/
def faBox3 (a b c : ℕ) : Finset P3 :=
  (Finset.range (a + 1)).biUnion fun i =>
    (Finset.range (b + 1)).biUnion fun j =>
      (Finset.range (c + 1)).image fun k => (⟨i, j, k⟩ : P3)

lemma faMemBox3 {a b c : ℕ} {u : P3} :
    u ∈ faBox3 a b c ↔ u.x ≤ a ∧ u.y ≤ b ∧ u.z ≤ c := by
  simp only [faBox3, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, rfl⟩
    exact ⟨Nat.lt_succ_iff.mp hi, Nat.lt_succ_iff.mp hj, Nat.lt_succ_iff.mp hk⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨u.x, Nat.lt_succ_of_le hx, u.y, Nat.lt_succ_of_le hy,
      u.z, Nat.lt_succ_of_le hz, rfl⟩

/-- The full degree-`≤ d` simplex `S_d` (also written `Δ_d` in the paper). -/
def faSimplex3 (d : ℕ) : Finset P3 :=
  (faBox3 d d d).filter fun u => faDeg3 u ≤ d

lemma faMemSimplex3 {d : ℕ} {u : P3} :
    u ∈ faSimplex3 d ↔ faDeg3 u ≤ d := by
  classical
  unfold faSimplex3
  rw [Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    rw [faMemBox3]
    unfold faDeg3 at h
    exact ⟨by omega, by omega, by omega⟩

/-- The boundary simplex `B_d`: monomials of degree `≤ d` supported on a
coordinate plane (at least one coordinate zero). -/
def faBoundary3 (d : ℕ) : Finset P3 :=
  (faSimplex3 d).filter fun u => u.x = 0 ∨ u.y = 0 ∨ u.z = 0

lemma faMemBoundary3 {d : ℕ} {u : P3} :
    u ∈ faBoundary3 d ↔ faDeg3 u ≤ d ∧ (u.x = 0 ∨ u.y = 0 ∨ u.z = 0) := by
  simp only [faBoundary3, Finset.mem_filter, faMemSimplex3]

/-- All nonempty three-variable divsets contained in a finite ambient box `B`:
the powerset of `B` filtered by divisor-closure (`IsDivset` already includes
`0 ∈ X`, hence nonemptiness). -/
noncomputable def faDownsetsIn (B : Finset P3) : Finset (Finset P3) := by
  classical
  exact B.powerset.filter fun X => IsDivset X

/-- Every downset of size at most `N` is contained in the box
`[0,N] × [0,N] × [0,N]`; this finite set is the exact enumeration universe of
the size-bounded walls. -/
noncomputable def faDownsetsLE (N : ℕ) : Finset (Finset P3) := by
  classical
  exact (faDownsetsIn (faBox3 N N N)).filter fun X => X.card ≤ N

/-- Downsets in the box `[0,a] × [0,b] × [0,c]`. -/
noncomputable def faDownsetsBox (a b c : ℕ) : Finset (Finset P3) :=
  faDownsetsIn (faBox3 a b c)

/-- Downsets of maximal degree at most `d` (contained in the simplex `S_d`). -/
noncomputable def faDownsetsDegLE (d : ℕ) : Finset (Finset P3) :=
  faDownsetsIn (faSimplex3 d)

/-! ## Linear residue maps, wildness, RIT and RIT_m -/

/-- Injectivity of the linear map `u ↦ a·u mod M` on the finite set `X`. -/
def faInjOnLin (M : ℕ) (a : P3) (X : Finset P3) : Prop :=
  Set.InjOn (fun u : P3 => linModP M a u) (X : Set P3)

/-- Existence of a linear residue injection modulo `M` on `X`. -/
def faHasInjectionMod (X : Finset P3) (M : ℕ) : Prop :=
  ∃ a : P3, faInjOnLin M a X

/-- Existence of a linear residue injection modulo `|X|` (the RIT modulus). -/
def faHasInjection (X : Finset P3) : Prop :=
  faHasInjectionMod X X.card

/-- A divset is wild when its RIT margin `(|X₁|+1) vm - 2|D|` is negative. -/
def faIsWild (X : Finset P3) : Prop := margin X < 0

/-- The RIT inequality `(n1+1) vm ≥ 2 D` for a divset. -/
def faRITHolds (X : Finset P3) : Prop :=
  (n1 X + 1) * vm X ≥ 2 * Dcount X

/-- The generalized inequality `RIT_M` at modulus `M ≥ |X|`:
`(|X₁|+1 + (M-|X|)) vm ≥ 2 |D|`. -/
def faRITmHolds (X : Finset P3) (M : ℕ) : Prop :=
  (n1 X + 1 + (M - X.card)) * vm X ≥ 2 * Dcount X

/-- `M` is the least modulus `≥ |X|` at which `X` admits a linear residue
injection. -/
def faIsLeastInjectiveMod (X : Finset P3) (M : ℕ) : Prop :=
  X.card ≤ M ∧ faHasInjectionMod X M ∧
    ∀ k, X.card ≤ k → k < M → ¬ faHasInjectionMod X k

/-! ## Coordinate permutations (the `S₃` action on `ℕ³`) -/

/-- Convert a triple to a `Fin 3 → ℕ` vector. -/
def faToVec3 (u : P3) : Fin 3 → ℕ := ![u.x, u.y, u.z]

/-- Convert a `Fin 3 → ℕ` vector back to a triple. -/
def faOfVec3 (v : Fin 3 → ℕ) : P3 := ⟨v 0, v 1, v 2⟩

lemma toVec3_ofVec3 (v : Fin 3 → ℕ) : faToVec3 (faOfVec3 v) = v := by
  funext i; fin_cases i <;> simp [faToVec3, faOfVec3]

lemma ofVec3_toVec3 (u : P3) : faOfVec3 (faToVec3 u) = u := by
  cases u; simp [faOfVec3, faToVec3]

/-- Coordinate permutation action on monomials: the `i`-th coordinate of
`faPermP3 σ u` is the `σ⁻¹(i)`-th coordinate of `u`. -/
def faPermP3 (σ : Equiv.Perm (Fin 3)) (u : P3) : P3 :=
  faOfVec3 fun i => faToVec3 u (σ.symm i)

lemma toVec3_permP3 (σ : Equiv.Perm (Fin 3)) (u : P3) (i : Fin 3) :
    faToVec3 (faPermP3 σ u) i = faToVec3 u (σ.symm i) := by
  simp [faPermP3, toVec3_ofVec3]

lemma permP3_one (u : P3) : faPermP3 1 u = u := by
  have h : (1 : Equiv.Perm (Fin 3)).symm = 1 := rfl
  apply P3.ext'
  · change faToVec3 (faPermP3 1 u) 0 = faToVec3 u 0
    rw [toVec3_permP3]; simp [h, faToVec3]
  · change faToVec3 (faPermP3 1 u) 1 = faToVec3 u 1
    rw [toVec3_permP3]; simp [h, faToVec3]
  · change faToVec3 (faPermP3 1 u) 2 = faToVec3 u 2
    rw [toVec3_permP3]; simp [h, faToVec3]

lemma index_comp (σ τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    τ.symm (σ.symm i) = (σ * τ).symm i := rfl

lemma permP3_mul (σ τ : Equiv.Perm (Fin 3)) (u : P3) :
    faPermP3 σ (faPermP3 τ u) = faPermP3 (σ * τ) u := by
  apply P3.ext'
  · change faToVec3 (faPermP3 σ (faPermP3 τ u)) 0 = faToVec3 (faPermP3 (σ * τ) u) 0
    rw [toVec3_permP3, toVec3_permP3, toVec3_permP3]
    rw [index_comp]
  · change faToVec3 (faPermP3 σ (faPermP3 τ u)) 1 = faToVec3 (faPermP3 (σ * τ) u) 1
    rw [toVec3_permP3, toVec3_permP3, toVec3_permP3]
    rw [index_comp]
  · change faToVec3 (faPermP3 σ (faPermP3 τ u)) 2 = faToVec3 (faPermP3 (σ * τ) u) 2
    rw [toVec3_permP3, toVec3_permP3, toVec3_permP3]
    rw [index_comp]

lemma permP3_inj (σ : Equiv.Perm (Fin 3)) : Function.Injective (faPermP3 σ) := by
  intro u v h
  have h2 := congrArg (faPermP3 σ⁻¹) h
  have h3 : faPermP3 σ⁻¹ (faPermP3 σ u) = u := by
    rw [permP3_mul]
    have : (σ⁻¹ * σ : Equiv.Perm (Fin 3)) = 1 := by simp
    rw [this, permP3_one]
  have h4 : faPermP3 σ⁻¹ (faPermP3 σ v) = v := by
    rw [permP3_mul]
    have : (σ⁻¹ * σ : Equiv.Perm (Fin 3)) = 1 := by simp
    rw [this, permP3_one]
  rw [h3, h4] at h2
  exact h2

/-- Image of a finite set under a coordinate permutation. -/
def faPermFinset (σ : Equiv.Perm (Fin 3)) (X : Finset P3) : Finset P3 :=
  X.image (faPermP3 σ)

lemma card_permFinset (σ : Equiv.Perm (Fin 3)) (X : Finset P3) :
    (faPermFinset σ X).card = X.card :=
  Finset.card_image_of_injective X (permP3_inj σ)

lemma permFinset_comp (σ τ : Equiv.Perm (Fin 3)) (X : Finset P3) :
    faPermFinset σ (faPermFinset τ X) = faPermFinset (σ * τ) X := by
  ext u
  simp only [faPermFinset, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (permP3_mul σ τ w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨faPermP3 τ w, ⟨w, hw, rfl⟩, permP3_mul σ τ w⟩

/-- `Y` is a coordinate permutation of `X`. -/
def faIsCoordPerm (X Y : Finset P3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), faPermFinset σ X = Y

lemma faIsCoordPerm_equiv : Equivalence faIsCoordPerm := by
  constructor
  · intro X
    refine ⟨1, ?_⟩
    ext u; simp [faPermFinset, permP3_one]
  · intro X Y h
    rcases h with ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    have h2 := permFinset_comp σ⁻¹ σ X
    have hm : (σ⁻¹ * σ : Equiv.Perm (Fin 3)) = 1 := by simp
    rw [hm] at h2
    have h3 : faPermFinset (1 : Equiv.Perm (Fin 3)) X = X := by
      ext u; simp [faPermFinset, permP3_one]
    rw [h3] at h2
    rw [← hσ]
    exact h2
  · intro X Y Z hXY hYZ
    rcases hXY with ⟨σ, hσ⟩
    rcases hYZ with ⟨τ, hτ⟩
    refine ⟨τ * σ, ?_⟩
    have h2 := permFinset_comp τ σ X
    rw [hσ, hτ] at h2
    exact h2.symm

/-- Equivalence relation "same `S₃` orbit" on a finite family of shapes. -/
def faOrbitSetoid (S : Finset (Finset P3)) : Setoid {X : Finset P3 // X ∈ S} where
  r X Y := faIsCoordPerm X.1 Y.1
  iseqv := ⟨fun X => faIsCoordPerm_equiv.refl X.1,
    fun h => faIsCoordPerm_equiv.symm h,
    fun h1 h2 => faIsCoordPerm_equiv.trans h1 h2⟩

/-- Number of coordinate-permutation orbits of the shapes in `S`. -/
noncomputable def faOrbitCount (S : Finset (Finset P3)) : ℕ :=
  Nat.card (Quotient (faOrbitSetoid S))

/-! ## Counting helpers and concrete audit quantities -/

/-- Number of elements of a finite family satisfying a predicate. -/
noncomputable def faCountWhere (S : Finset (Finset P3)) (p : Finset P3 → Prop) : ℕ := by
  classical
  exact (S.filter p).card

/-- RIT margin `(|X₁|+1) vm - 2|D|` as an integer (same as `margin`). -/
noncomputable def faRitMargin (X : Finset P3) : ℤ := margin X

/-- General `RIT_M` margin `(|X₁|+1+(M-|X|)) vm - 2|D|` as an integer. -/
noncomputable def faRitmMargin (X : Finset P3) (M : ℕ) : ℤ :=
  ((n1 X + 1 + (M - X.card) : ℕ) : ℤ) * (vm X : ℤ) - 2 * (Dcount X : ℤ)

/-- A high-corner shape violating the corner bound `C ≤ floor(2√m-1)`, written
without square roots as `4m < (C+1)^2`. -/
def faHighCorner (X : Finset P3) : Prop :=
  4 * X.card < ((corners X).card + 1) ^ 2

/-- Forbidden-window length of a wild shape: the smallest `s` with
`(n1+1+s) vm ≥ 2|D|` (defined as `0` if none exists). -/
noncomputable def faWindowLength (X : Finset P3) : ℕ := by
  classical
  exact if h : ∃ s : ℕ, (n1 X + 1 + s) * vm X ≥ 2 * Dcount X then Nat.find h else 0

/-- `T₃`, the unique minimal two-dimensional wild shape of area `10`, embedded
in the `z = 0` plane: `{(i,j,0) : i+j ≤ 3}`. -/
def faT3shape : Finset P3 :=
  (faBox3 3 3 0).filter fun u => faDeg3 u ≤ 3

/-- True-edge count of `G(X)` (unordered pairs of distinct vertices with sum
in `X`, ordered by the injective encoding `encP`). -/
noncomputable def faTrueEdgeCount (X : Finset P3) : ℕ := by
  classical
  exact (((verts X).product (verts X)).filter fun uv =>
    encP uv.1 < encP uv.2 ∧ padd uv.1 uv.2 ∈ X).card

/-- Looped-vertex count of `G(X)`. -/
noncomputable def faLoopCount (X : Finset P3) : ℕ := (loopSet X).card

end NumericalSemigroup.Paper33
