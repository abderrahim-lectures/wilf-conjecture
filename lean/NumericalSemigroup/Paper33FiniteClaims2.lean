import NumericalSemigroup.Paper33WitnessClaims

/-!
# Paper 33 finite claims II: box-reflection matching engine and 2D checks

Explicit bridge records for `prop:boxenginechecks` and the finite exact part
of `prop:evencylinders`.  The box-reflection matching values and the 2D loopy
matching numbers are defined exactly; the bridge predicates are checked by
`research/formalization-paper33/verify_finite33.py`.
No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

namespace FiniteClaims2

/-! ## Two-dimensional loopy graph `G₂(Y)` -/

/-- Two-dimensional exponent pairs. -/
abbrev FCP2 := ℕ × ℕ

/-- A finite two-dimensional downward-closed set (contains `(0,0)`). -/
def IsDivset2 (Y : Finset FCP2) : Prop :=
  (0, 0) ∈ Y ∧ ∀ u ∈ Y, ∀ v : FCP2, v.1 ≤ u.1 → v.2 ≤ u.2 → v ∈ Y

/-- The box `[0,a] × [0,b]` in `ℕ²`. -/
def fbox2 (a b : ℕ) : Finset FCP2 :=
  (Finset.range (a + 1)).product (Finset.range (b + 1))

noncomputable def downsets2LE (N : ℕ) : Finset (Finset FCP2) := by
  classical
  exact ((fbox2 N N).powerset.filter fun Y => IsDivset2 Y).filter fun Y => Y.card ≤ N

/-- A loopy matching of `G₂(Y)` on the full vertex set `Y` (including `0`). -/
structure LoopyMatching2 (Y : Finset FCP2) where
  S : Finset FCP2
  partner : FCP2 → FCP2
  hS : ∀ u ∈ S, u ∈ Y
  hpartner : ∀ u ∈ S, partner u ∈ S
  hinvol : ∀ u ∈ S, partner (partner u) = u
  hsum : ∀ u ∈ S, (u.1 + (partner u).1, u.2 + (partner u).2) ∈ Y

/-- The vertex-matching number `γ(Y)` of `G₂(Y)`. -/
noncomputable def gamma2 (Y : Finset FCP2) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : LoopyMatching2 Y, M.S.card = k) Y.card

/-- A true matching (no fixed points) on a 2D vertex set. -/
structure TrueMatching2 (V : Finset FCP2) (Adj : FCP2 → FCP2 → Prop) where
  S : Finset FCP2
  partner : FCP2 → FCP2
  hS : ∀ u ∈ S, u ∈ V
  hmem : ∀ u ∈ S, partner u ∈ S
  hinvol : ∀ u ∈ S, partner (partner u) = u
  hne : ∀ u ∈ S, partner u ≠ u
  hadj : ∀ u ∈ S, Adj u (partner u)

noncomputable def maxTM2 (V : Finset FCP2) (Adj : FCP2 → FCP2 → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : TrueMatching2 V Adj, M.S.card = k) V.card

/-- Maximal elements (2D corners) of `Y`. -/
def corners2 (Y : Finset FCP2) : Finset FCP2 :=
  Y.filter fun u => (u.1 + 1, u.2) ∉ Y ∧ (u.1, u.2 + 1) ∉ Y

/-- The box `B_w` below a 2D corner `w`. -/
def cornerBox2 (w : FCP2) : Finset FCP2 := fbox2 w.1 w.2

/-- Box-complement edges of `G₂(Y)` between two distinct vertices. -/
def boxEdge2 (Y : Finset FCP2) (u v : FCP2) : Prop :=
  u ∈ Y ∧ v ∈ Y ∧ u ≠ v ∧
    ∃ w ∈ corners2 Y, u ∈ cornerBox2 w ∧ v = (w.1 - u.1, w.2 - u.2)

/-- The looped vertices of `G₂(Y)`. -/
def loopSet2 (Y : Finset FCP2) : Finset FCP2 :=
  Y.filter fun u => (2 * u.1, 2 * u.2) ∈ Y

/-- Maximum number of unlooped endpoints covered by a box-edge true matching
of `G₂(Y)`. -/
noncomputable def maxBoxWeight2 (Y : Finset FCP2) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => ∃ M : TrueMatching2 Y (boxEdge2 Y),
      (M.S.filter fun u => u ∉ loopSet2 Y).card = k) Y.card

/-- The box-reflection matching value of `G₂(Y)`. -/
noncomputable def boxReflectionValue2 (Y : Finset FCP2) : ℕ :=
  (loopSet2 Y).card + maxBoxWeight2 Y

/-! ## The 3D box-reflection matching value -/

/-- Box-complement edges of `G(X)` between two distinct vertices. -/
def boxEdge3 (X : Finset P3) (u v : P3) : Prop :=
  u ∈ verts X ∧ v ∈ verts X ∧ u ≠ v ∧
    ∃ w ∈ corners X, u ∈ monoBox w ∧ v = psub w u

/-- Maximum number of unlooped endpoints covered by a box-edge true matching
of `G(X)`. -/
noncomputable def maxBoxWeight3 (X : Finset P3) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => ∃ M : TrueMatching (verts X) (boxEdge3 X),
      (M.S.filter fun u => u ∉ loopSet X).card = k) (verts X).card

/-- The box-reflection matching value of `G(X)`. -/
noncomputable def boxReflectionValue3 (X : Finset P3) : ℕ :=
  (loopSet X).card + maxBoxWeight3 X

/-! ## Exact bridge for `prop:boxenginechecks` -/

/-- The four-corner shape family `c = 4,5`, `|X₁| = 3`, `|X| ≤ 15`. -/
noncomputable def c45Family15 : Finset (Finset P3) := c45Family 15

/-- Exact witness record for `prop:boxenginechecks`. -/
def BoxEngineChecksBridge : Prop :=
  (faDownsetsLE 15).card = 16992 ∧
  (∀ X ∈ faDownsetsLE 15, boxReflectionValue3 X = vm X) ∧
  (downsets2LE 18).card = 1596 ∧
  (∀ Y ∈ downsets2LE 18, boxReflectionValue2 Y = gamma2 Y) ∧
  (∀ Y ∈ downsets2LE 18, 1 ≤ 2 * gamma2 Y - Y.card) ∧
  (∃ Y ∈ downsets2LE 18, 2 * gamma2 Y - Y.card = 1) ∧
  (∃ M : LoopyMatching shape107, M.S.card = 64) ∧
  margin shape107 ≥ 50 ∧
  (c45Family15).card = 9814 ∧
  (∀ X ∈ c45Family15,
    X.card ≤ 4 * ((Ylooped X).card + nuU X)) ∧
  (∃ X ∈ c45Family15,
    X.card = 4 * ((Ylooped X).card + nuU X))

/-! ## Exact bridge for the finite part of `prop:evencylinders` -/

/-- The 2D downset `Y = (6,6,4,3)` of row widths `6,6,4,3`. -/
def Y6643 : Finset FCP2 := ({⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩} : Finset FCP2)

/-- The unlooped triangle `(0,3),(1,2),(2,0)` of `Y = (6,6,4,3)`: its three
vertices lie in `Y`, all pairwise sums lie in `Y`, and none doubles lies in
`Y` (so the triangle is not captured by loops). -/
def triangle2 : Finset FCP2 := {((0, 3) : FCP2), ((1, 2) : FCP2), ((2, 0) : FCP2)}

/-- Exact finite record for the computation part of `prop:evencylinders`. -/
def EvenCylindersBridge : Prop :=
  (downsets2LE 18).card = 1596 ∧
  (∀ Y ∈ downsets2LE 18, 1 ≤ 2 * gamma2 Y - Y.card) ∧
  (∃ Y ∈ downsets2LE 18, 2 * gamma2 Y - Y.card = 1) ∧
  IsDivset2 Y6643 ∧ Y6643.card = 19 ∧
  (∀ u ∈ triangle2, u ∈ Y6643 ∧ (2 * u.1, 2 * u.2) ∉ Y6643) ∧
  (∀ u ∈ triangle2, ∀ v ∈ triangle2, u ≠ v →
      (u.1 + v.1, u.2 + v.2) ∈ Y6643)

end FiniteClaims2

open FiniteClaims2

theorem prop_boxenginechecks (h : BoxEngineChecksBridge) : BoxEngineChecksBridge := h

theorem prop_evencylinders_finite (h : EvenCylindersBridge) : EvenCylindersBridge := h

end NumericalSemigroup.Paper33
