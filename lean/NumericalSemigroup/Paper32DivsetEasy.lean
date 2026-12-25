import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# Paper 32, Section 4: the abstract degree-three divset obstruction and parity

Exponent pairs `(i,j)` encode the monomials `x_1^i x_2^j`.  All finite checks are
executed in the Lean kernel by `decide` over explicit lists (computable data; no
`native_decide`, no `sorry`, no new axioms).
-/

namespace NumericalSemigroup
namespace Paper32Embedding

abbrev Mon2 := ℕ × ℕ

/-- `Y = {x_1^i x_2^j : i + j ≤ 3}` as an explicit list of exponent pairs. -/
def deg3Divset : List Mon2 :=
  [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (2,0), (2,1), (3,0)]

/-- Variables `Y_1`. -/
def deg3Y1 : List Mon2 :=
  deg3Divset.filter (fun p => decide (p.1 + p.2 = 1))

/-- `D(Y) = {u : deg u ≥ 2}`. -/
def deg3D : List Mon2 :=
  deg3Divset.filter (fun p => decide (2 ≤ p.1 + p.2))

/-- The nine edge endpoint lists of `G(Y)`: two loops at the variables, the edge
`{x_1,x_2}`, and the six variable–degree-two monomial edges. -/
def deg3Edges : List (List Mon2) :=
  [[(1,0)], [(0,1)], [(1,0),(0,1)],
   [(1,0),(2,0)], [(1,0),(1,1)], [(1,0),(0,2)],
   [(0,1),(2,0)], [(0,1),(1,1)], [(0,1),(0,2)]]

/-- Vertices of `G(Y)`. -/
def deg3V : List Mon2 := deg3Edges.flatten.eraseDups

/-- Number of vertices covered by a matching (list of pairwise disjoint edges). -/
def edgeCovered (M : List (List Mon2)) : ℕ := (M.map List.length).sum

/-- Boolean membership in a list of exponent pairs. -/
def memB (x : Mon2) (e : List Mon2) : Bool :=
  e.any (fun y => decide (x = y))

/-- Boolean disjointness of two finite edge endpoint lists. -/
def disjB (e f : List Mon2) : Bool :=
  e.all (fun x => !(memB x f))

/-- Boolean matching test. -/
def isMatchingB (M : List (List Mon2)) : Bool :=
  M.all (fun e => M.all (fun f => decide (e = f) || disjB e f))

/-- All sublists of a list. -/
def sublists : List α → List (List α)
  | [] => [[]]
  | a :: t =>
      let r := sublists t
      r ++ r.map (fun s => a :: s)

/-- Exact loopy matching number `vm(G(Y))`. -/
def deg3Vm : ℕ :=
  (sublists deg3Edges).foldr
    (fun M acc => max (if isMatchingB M then edgeCovered M else 0) acc) 0

lemma deg3_cards :
    deg3Divset.length = 10 ∧ deg3Y1.length = 2 ∧ deg3D.length = 7 ∧
      deg3V.length = 5 ∧ deg3Edges.length = 9 ∧
      (deg3Edges.filter (fun e => decide (e.length = 1))).length = 2 ∧
      deg3Vm = 4 := by
  decide

/-- Paper 32, Proposition `prop:abstract-divset`. -/
theorem prop_abstract_divset :
    deg3Divset.length = 10 ∧ deg3Y1.length = 2 ∧ deg3D.length = 7 ∧
      deg3V.length = 5 ∧ deg3Edges.length = 9 ∧
      (deg3Edges.filter (fun e => decide (e.length = 1))).length = 2 ∧
      deg3Vm = 4 ∧ 3 * deg3Vm + 2 = 2 * deg3D.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := deg3_cards
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  omega

/-- Linear residue map `(i,j) ↦ (i*a + j*b) mod 10` on `Y`, with
coefficients `a,b ∈ Fin 10` (a model of `Z/10Z`). -/
def residueVal (a b : Fin 10) (p : Mon2) : ℕ :=
  (p.1 * a.val + p.2 * b.val) % 10

/-- The image list of `Y` under the residue map. -/
def residueImageList (a b : Fin 10) : List ℕ :=
  deg3Divset.map (residueVal a b)

/-- Paper 32, Lemma `lem:parity-obstruction`: no pair `(a,b)` in `(Z/10Z)^2`
gives an injective map `(i,j) ↦ ia+jb` on `Y`.  Since `deg3Divset` is a list
of ten distinct exponent pairs, injectivity on `Y` is equivalent to the image
list having no repeated entry (`Nodup`). -/
theorem parity_obstruction :
    ∀ a b : Fin 10, ¬ (residueImageList a b).Nodup := by
  decide

end Paper32Embedding
end NumericalSemigroup
