import NumericalSemigroup.Paper33FiniteClaims

/-!
# Paper 33 explicit finite refutation witnesses

Explicit witness shapes and bridge records for the finite refutations of
Paper 33 v4: `prop:refuted-slicing`, `prop:refuted-bounds`,
`prop:lb2refuted` and `prop:uboundrefuted`.  The bridge predicates state the
exact integer data; they are checked by `verify_finite33.py` with exact
arithmetic (the matching certificates and witness sets are re-enumerated
directly from the definitions).
No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

/-! ## Two-dimensional slice helpers -/

/-- One coordinate slice of a three-dimensional shape, as a two-dimensional
set of exponent pairs.  `dir = 0` fixes the first coordinate, `dir = 1` the
second, `dir = 2` the third. -/
def sliceAt (X : Finset P3) (dir c : ℕ) : Finset (ℕ × ℕ) :=
  match dir with
  | 0 => (X.filter fun u => u.x = c).image fun u => (u.y, u.z)
  | 1 => (X.filter fun u => u.y = c).image fun u => (u.x, u.z)
  | _ => (X.filter fun u => u.z = c).image fun u => (u.x, u.y)

/-- A maximal element of a finite two-dimensional set. -/
def isMax2 (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, p.1 ≤ q.1 → p.2 ≤ q.2 → q = p

/-- Number of maximal elements (corners) of a finite two-dimensional set. -/
noncomputable def corners2Count (S : Finset (ℕ × ℕ)) : ℕ := by
  classical
  exact (S.filter fun p => isMax2 S p).card

/-- There is a slice in direction `dir` having exactly `k` corners. -/
noncomputable def hasSliceWithCorners (X : Finset P3) (dir k : ℕ) : Prop := by
  classical
  exact ∃ c ∈ (X.image fun u => match dir with
      | 0 => u.x
      | 1 => u.y
      | _ => u.z), corners2Count (sliceAt X dir c) = k

/-! ## Shape `X₁₄` of `prop:refuted-slicing` -/

/-- Slice sequence `((4,2,1),(3,2),(1),(1))`: the shape of size 14 refuting
two-corner slicing. -/
def shape14 : Finset P3 :=
  ({⟨0,0,0⟩, ⟨0,1,0⟩, ⟨0,2,0⟩, ⟨0,3,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨2,0,0⟩,
    ⟨0,0,1⟩, ⟨0,1,1⟩, ⟨0,2,1⟩, ⟨1,0,1⟩, ⟨1,1,1⟩,
    ⟨0,0,2⟩, ⟨0,0,3⟩} : Finset P3)

/-- Exact witness record for `prop:refuted-slicing`. -/
def RefutedSlicingBridge : Prop :=
  IsDivset shape14 ∧ shape14.card = 14 ∧ faInjOnLin 14 ⟨1, 11, 9⟩ shape14 ∧
  hasSliceWithCorners shape14 0 3 ∧
  hasSliceWithCorners shape14 1 3 ∧
  hasSliceWithCorners shape14 2 3 ∧
  ¬ faHighCorner shape13 ∧ faIsWild shape13 ∧ margin shape13 = -2 ∧
  (corners shape13).card = 6

theorem prop_refuted_slicing (h : RefutedSlicingBridge) : RefutedSlicingBridge := h

/-! ## Witness shapes of `prop:refuted-bounds` -/

/-- Size-6 witness showing `|V| - vm ≤ |L|` fails. -/
def shapeM6 : Finset P3 :=
  ({⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,1,0⟩, ⟨0,1,1⟩, ⟨1,0,0⟩, ⟨1,0,1⟩} : Finset P3)

/-- Size-8 witness showing `2(|V| - vm) ≤ |U|` fails. -/
def shapeM8 : Finset P3 :=
  ({⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,0,2⟩, ⟨0,0,3⟩, ⟨0,1,0⟩, ⟨0,1,1⟩,
    ⟨1,0,0⟩, ⟨1,0,1⟩} : Finset P3)

/-- Size-12 witness showing `|V| - vm ≤ c` fails. -/
def shapeM12 : Finset P3 :=
  ({⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,0,2⟩, ⟨0,0,3⟩, ⟨0,1,0⟩, ⟨0,1,1⟩,
    ⟨0,1,2⟩, ⟨0,1,3⟩, ⟨1,0,0⟩, ⟨1,0,1⟩, ⟨1,0,2⟩, ⟨1,0,3⟩} : Finset P3)

/-- Exact witness record for `prop:refuted-bounds`: five explicit
counterexample downsets to the five intermediate inequalities. -/
def RefutedBoundsBridge : Prop :=
  IsDivset shape13 ∧ 2 * vm shape13 < Dcount shape13 ∧
  IsDivset (faSimplex3 7) ∧ 2 * vm (faSimplex3 7) < (verts (faSimplex3 7)).card ∧
  IsDivset shapeM6 ∧ shapeM6.card = 6 ∧
    (verts shapeM6).card - vm shapeM6 > faLoopCount shapeM6 ∧
  IsDivset shapeM8 ∧ shapeM8.card = 8 ∧
    2 * ((verts shapeM8).card - vm shapeM8) >
      (verts shapeM8).card - faLoopCount shapeM8 ∧
  IsDivset shapeM12 ∧ shapeM12.card = 12 ∧
    (verts shapeM12).card - vm shapeM12 > (corners shapeM12).card

theorem prop_refuted_bounds (h : RefutedBoundsBridge) : RefutedBoundsBridge := h

/-! ## Two-box bound `LB2` and the `m = 107` counterexample -/

/-- The box `[0,w]` of a monomial `w` (`faBox3 w.x w.y w.z`). -/
def monoBox (w : P3) : Finset P3 := faBox3 w.x w.y w.z

/-- The two-box bound `LB2(i,j)` for a divset `X` and ordered distinct corners
`wi, wj`: `|B_{wi}| - 2 + |L \ B_{wi}| + E(i,j)`, where `E(i,j)` counts
unlooped vertices `u` in `B_{wj}` with `u` and `wj - u` outside `B_{wi}`. -/
noncomputable def LB2val (X : Finset P3) (wi wj : P3) : ℤ := by
  classical
  let B i := monoBox i
  let L := loopSet X
  let U := verts X \ L
  let E := (U.filter fun u => u ∈ B wj ∧ u ∉ B wi ∧ psub wj u ∉ B wi).card
  exact ((B wi).card : ℤ) - 2 + ((L \ B wi).card : ℤ) + (E : ℤ)

/-- `X₁₀₇`: the lower union of the five corners of `prop:lb2refuted`. -/
def shape107 : Finset P3 :=
  monoBox ⟨0, 9, 1⟩ ∪ monoBox ⟨2, 1, 5⟩ ∪ monoBox ⟨3, 3, 2⟩ ∪
    monoBox ⟨3, 6, 0⟩ ∪ monoBox ⟨8, 1, 1⟩

/-- Exact witness record for `prop:lb2refuted`. -/
def LB2RefutedBridge : Prop :=
  IsDivset shape107 ∧ shape107.card = 107 ∧ n1 shape107 = 3 ∧
  (corners shape107).card = 5 ∧
  (∀ wi ∈ corners shape107, ∀ wj ∈ corners shape107, wi ≠ wj → LB2val shape107 wi wj ≤ 51) ∧
  (∃ wi ∈ corners shape107, ∃ wj ∈ corners shape107, wi ≠ wj ∧
      LB2val shape107 wi wj = 51) ∧
  (∃ M : LoopyMatching shape107, M.S.card = 57) ∧
  22 ≤ margin shape107

theorem prop_lb2refuted (h : LB2RefutedBridge) : LB2RefutedBridge := h

/-! ## Refutation of the standalone `|U₊| ≤ 4 ν_U` bound -/

/-- The four-corner shape of `prop:uboundrefuted`, size 26. -/
def shape26 : Finset P3 :=
  monoBox ⟨1, 0, 5⟩ ∪ monoBox ⟨0, 1, 5⟩ ∪ monoBox ⟨2, 0, 3⟩ ∪ monoBox ⟨0, 2, 3⟩

/-- The vertices of `G(X)` that are unlooped. -/
noncomputable def unlooped (X : Finset P3) : Finset P3 :=
  verts X \ loopSet X

/-- The set `U₊`: unlooped vertices having an unlooped box partner at some
corner `w` (both endpoints in `U`, distinct). -/
noncomputable def Uplus (X : Finset P3) : Finset P3 := by
  classical
  exact (unlooped X).filter fun u =>
    ∃ w ∈ corners X, u ∈ monoBox w ∧ psub w u ∈ unlooped X ∧ u ≠ psub w u

/-- The graph on `U` with the unlooped box edges; its matching number `ν_U`
is half of the maximum number of covered vertices (`maxTM`). -/
noncomputable def nuU (X : Finset P3) : ℕ :=
  maxTM (unlooped X) (fun u v => ∃ w ∈ corners X, u ∈ monoBox w ∧ v = psub w u ∧ u ≠ v) / 2

/-- The set `Y = {x ∈ X : 2x ∈ X}` of looped monomials. -/
noncomputable def Ylooped (X : Finset P3) : Finset P3 := by
  classical
  exact X.filter fun x => padd x x ∈ X

/-- Exact witness record for `prop:uboundrefuted`. -/
def UBoundRefutedBridge : Prop :=
  IsDivset shape26 ∧ shape26.card = 26 ∧
  faLoopCount shape26 = 6 ∧ (unlooped shape26).card = 15 ∧
  (Uplus shape26).card = 5 ∧ nuU shape26 = 1 ∧
  5 > 4 * nuU shape26 ∧
  (Ylooped shape26).card = 7 ∧
  shape26.card ≤ 4 * ((Ylooped shape26).card + nuU shape26)

theorem prop_uboundrefuted (h : UBoundRefutedBridge) : UBoundRefutedBridge := h


/-! ## `prop:refuted-c45`: the two refuted `c = 4,5` shortcuts -/

/-- Lexicographic order on exponent triples by coordinates. -/
def lexP3 (u v : P3) : Prop :=
  u.x < v.x ∨ (u.x = v.x ∧ (u.y < v.y ∨ (u.y = v.y ∧ u.z < v.z)))

/-- Unordered box-complement edges of a divset `X`: all pairs `{u, w-u}` with
`w` a corner, `u ∈ B_w \ {0,w}`, oriented lexicographically. -/
noncomputable def unorderedBoxEdges (X : Finset P3) : Finset (P3 × P3) := by
  classical
  exact (corners X).biUnion fun w =>
    ((monoBox w).product (monoBox w)).filter fun uv =>
      uv.2 = psub w uv.1 ∧ uv.1 ≠ pzero ∧ uv.1 ≠ w ∧ lexP3 uv.1 uv.2

/-- Edge priority used by the deterministic sorted greedy: edges with two
non-looped endpoints first, then edges with one non-looped endpoint, then
lexicographic order on the endpoints. -/
noncomputable def edgeWeightB (X : Finset P3) (uv : P3 × P3) : ℕ :=
  (if uv.1 ∈ loopSet X then 0 else 1) + (if uv.2 ∈ loopSet X then 0 else 1)

def edgeLeB (X : Finset P3) (a b : P3 × P3) : Prop :=
  edgeWeightB X a > edgeWeightB X b ∨
    (edgeWeightB X a = edgeWeightB X b ∧
      (lexP3 a.1 b.1 ∨ (a.1 = b.1 ∧ (lexP3 a.2 b.2 ∨ a.2 = b.2))))

/-- Current greedy coverage state. -/
noncomputable def greedyProcess (X : Finset P3) :
    List (P3 × P3) → Finset P3 → ℕ → ℕ
  | [], _, cov => (loopSet X).card + cov
  | (u, v) :: t, used, cov =>
      if u ∈ used ∨ v ∈ used then greedyProcess X t used cov
      else greedyProcess X t (insert u (insert v used))
        (cov + (if u ∈ loopSet X then 0 else 1) + (if v ∈ loopSet X then 0 else 1))

/-- The deterministic sorted box-complement greedy coverage value. -/
noncomputable def sortedGreedyValue (X : Finset P3) : ℕ := by
  classical
  let edges := (unorderedBoxEdges X).toList.insertionSort (fun a b => edgeLeB X a b)
  exact greedyProcess X edges ∅ 0

/-- The size-27, four-corner witness of `prop:refuted-c45`. -/
def shape27 : Finset P3 :=
  monoBox ⟨1, 1, 3⟩ ∪ monoBox ⟨0, 2, 0⟩ ∪ monoBox ⟨1, 0, 5⟩ ∪ monoBox ⟨3, 0, 2⟩

/-- Allowed edge relation of the abstract `K₁,₄` loopy graph on `Fin 5`:
the centre `0` is joined to the four leaves, and has a loop. -/
def k14Edge (e : Fin 5 × Fin 5) : Prop :=
  e.1 = e.2 ∧ e.1 = 0 ∨ (e.1 = 0 ∧ e.2 ≠ 0) ∨ (e.2 = 0 ∧ e.1 ≠ 0)

/-- A matching in the abstract `K₁,₄` graph: a finite set of allowed edges
with pairwise disjoint endpoint sets. -/
def k14IsMatching (M : Finset (Fin 5 × Fin 5)) : Prop :=
  (∀ e ∈ M, k14Edge e) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      Disjoint (if e.1 = e.2 then ({e.1} : Finset (Fin 5))
                else ({e.1, e.2} : Finset (Fin 5)))
               (if f.1 = f.2 then ({f.1} : Finset (Fin 5))
                else ({f.1, f.2} : Finset (Fin 5)))

/-- Number of vertices covered by a matching in the abstract `K₁,₄` graph. -/
def k14Covered (M : Finset (Fin 5 × Fin 5)) : ℕ :=
  (M.biUnion fun e => (if e.1 = e.2 then ({e.1} : Finset (Fin 5))
                       else ({e.1, e.2} : Finset (Fin 5)))).card

/-- The abstract `K₁,₄` loopy-graph refutation record: maximum degree `4`,
looped centre, four unlooped leaves, maximum matching coverage `2`. -/
def K14GraphBridge : Prop :=
  (∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 =>
      i ≠ j ∧ ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))).card ≤ 4) ∧
  (∃ i : Fin 5, (Finset.univ.filter fun j : Fin 5 =>
      i ≠ j ∧ ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))).card = 4) ∧
  (∀ M : Finset (Fin 5 × Fin 5), k14IsMatching M → k14Covered M ≤ 2) ∧
  (∃ M : Finset (Fin 5 × Fin 5), k14IsMatching M ∧ k14Covered M = 2)

/-- Exact witness record for `prop:refuted-c45`. -/
def RefutedC45Bridge : Prop :=
  K14GraphBridge ∧
  IsDivset shape27 ∧ shape27.card = 27 ∧ n1 shape27 = 3 ∧
  (corners shape27).card = 4 ∧
  vm shape27 = 14 ∧ margin shape27 = 10 ∧
  sortedGreedyValue shape27 = 11 ∧
  11 < (shape27.card - 4 + 1) / 2

theorem prop_refuted_c45 (h : RefutedC45Bridge) : RefutedC45Bridge := h

end NumericalSemigroup.Paper33
