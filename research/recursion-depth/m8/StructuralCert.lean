import Mathlib

/-!
Native certificate for the structural depth-q report.  All finite snapshots
are recomputed from the generators, not from a table of Apéry elements.
-/
namespace StructuralCert

abbrev Gens := List Nat

def closureBelow (gens : Gens) (c : Nat) : List Bool :=
  (List.range c).foldl (fun acc x =>
    let b := x == 0 || gens.contains x ||
      gens.any (fun a => 0 < a && a ≤ x && acc.getD (x - a) false)
    acc ++ [b]) []

structure Ctx where
  gens : Gens
  m : Nat
  c : Nat
  below : List Bool

def mkCtx (gens : Gens) (m c : Nat) : Ctx :=
  ⟨gens, m, c, closureBelow gens c⟩

def Ctx.mem (s : Ctx) (x : Nat) : Bool :=
  s.c ≤ x || s.below.getD x false

def Ctx.decomposable (s : Ctx) (x : Nat) : Bool :=
  s.mem x && (List.range (x + 1)).any (fun a =>
    0 < a && a < x && s.mem a && s.mem (x - a))

def Ctx.primitive (s : Ctx) (x : Nat) : Bool :=
  0 < x && s.mem x && !s.decomposable x

def Ctx.apery (s : Ctx) : List Nat :=
  (List.range (s.c + s.m)).filter (fun x =>
    s.mem x && (x < s.m || !s.mem (x - s.m)))

def inInterval (m rho j x : Nat) : Bool :=
  j * m - rho ≤ x && x < (j + 1) * m - rho

structure Snapshot where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  nLeft : Nat
  lLen : Nat
  dq : Nat
  profile : List Nat
  alphas : List Nat
  w0 : Int
  valid : Bool
  deriving DecidableEq, Repr

def analyze (gens : Gens) (m c : Nat) : Snapshot :=
  let s := mkCtx gens m c
  let q := (c + m - 1) / m
  let rho := q * m - c
  let ap := s.apery
  let leftP := (List.range c).filter s.primitive
  let alphas := (List.range (q + 1)).map (fun j =>
    (ap.filter (fun x => inInterval m rho j x &&
      (j < q || s.decomposable x))).length)
  let dq := ((List.range m).map (fun k => c + k)).filter s.decomposable |>.length
  let profile := (List.range (q - 1)).map (fun j =>
    (leftP.filter (fun x => inInterval m rho (j + 1) x)).length)
  let n := leftP.length
  let ell := ((List.range c).filter s.mem).length
  let w0 : Int := (n * ell : Nat) - (q * dq : Nat) + (rho : Int)
  let lFormula := ((List.range q).map (fun j =>
    (q - j) * alphas.getD j 0)).sum
  let valid := 0 < m && 0 < c && q * m == c + rho && rho < m &&
    (c + m - 1) / m == q && !s.mem (c - 1) && s.mem m &&
    ((List.range m).all (fun x => x == 0 || !s.mem x)) &&
    ap.length == m && dq == alphas.sum && lFormula == ell && n == profile.sum
  ⟨m, c, q, rho, n, ell, dq, profile, alphas, w0, valid⟩

/-- Exact and cumulative sumsets, used for the degree-five blindness check. -/
def exactSums : Nat -> Gens -> List Nat
  | 0, _ => [0]
  | k + 1, A => ((exactSums k A).flatMap (fun x => A.map (fun a => x + a))).eraseDups

def cumulativeSums (k : Nat) (A : Gens) : List Nat :=
  ((List.range (k + 1)).flatMap (fun j => exactSums j A)).eraseDups

def cumulativeHilbert (gens : Gens) (m c : Nat) : List Nat :=
  let s := mkCtx gens m c
  let q := (c + m - 1) / m
  let rho := q * m - c
  let ap := s.apery
  let A := (List.range c).filter s.primitive
  [1] ++ (List.range q).map (fun j =>
    let k := j + 1
    let previous := cumulativeSums j A
    (ap.filter (fun x => inInterval m rho k x &&
      (exactSums k A).contains x && !previous.contains x)).length)

/-- The shifted B-polynomial.  For q>=4 the sum index is r=2,...,q-2. -/
def phi (q n : Nat) : Int :=
  (n : Int) * (n - 1) * (q - 1) +
    ((List.range (q - 3)).map (fun t =>
      let r := t + 2
      ((n : Int) * (q - r - 1) - q) *
        (Nat.choose (n + r - 2) r : Int))).sum -
    q * (Nat.choose (n + q - 3) (q - 1) : Int)

theorem q5_n3 : analyze [19,26,27] 19 90 =
    ⟨19,90,5,5,3,23,15,[3,0,0,0],[1,2,0,3,4,5],-1,true⟩ := by
  native_decide

theorem q5_n3_refutes_naive :
    (analyze [19,26,27] 19 90).w0 < -(Nat.choose 3 4 : Int) := by
  native_decide

theorem q5_n4 : analyze [59,78,82,83] 59 274 =
    ⟨59,274,5,21,4,39,35,[4,0,0,0],[1,3,0,6,10,15],2,true⟩ := by
  native_decide

theorem q5_n5 : analyze [163,198,210,218,219] 163 722 =
    ⟨163,722,5,93,5,61,70,[5,0,0,0],[1,4,0,10,20,35],48,true⟩ := by
  native_decide

theorem q6_n2 : analyze [7,9] 7 39 =
    ⟨7,39,6,3,2,17,6,[2,0,0,0,0],[1,1,0,1,1,1,1],1,true⟩ := by
  native_decide

theorem q6_n3 : analyze [30,38,39] 30 166 =
    ⟨30,166,6,14,3,38,21,[3,0,0,0,0],[1,2,0,3,4,5,6],2,true⟩ := by
  native_decide

theorem q6_n4 : analyze [108,133,138,139] 108 590 =
    ⟨108,590,6,58,4,74,56,[4,0,0,0,0],[1,3,0,6,10,15,21],18,true⟩ := by
  native_decide

theorem q7_n3 : analyze [39,44,46] 39 244 =
    ⟨39,244,7,29,3,59,28,[3,0,0,0,0,0],[1,2,0,3,4,5,6,7],10,true⟩ := by
  native_decide

theorem phi_witnesses :
    phi 4 4 = -4 ∧ phi 5 2 = -1 ∧ phi 5 3 = -6 ∧ phi 5 4 = -19 ∧
    phi 5 5 = -45 ∧ phi 6 2 = -2 ∧ phi 6 3 = -12 ∧ phi 6 4 = -40 ∧
    phi 7 3 = -19 := by native_decide

/-- The shifted polynomial is deliberately restricted to q>=4 in the report. -/
theorem q3_phi_exception : analyze [13,14,17] 13 39 =
    ⟨13,39,3,0,3,10,10,[3,0],[1,2,3,4],0,true⟩ := by
  native_decide

theorem q3_phi_exception_value :
    (analyze [13,14,17] 13 39).w0 - (analyze [13,14,17] 13 39).rho < phi 3 3 := by
  native_decide

/-- Obstruction 1: the second profile elimination has remainder -6. -/
theorem obstruction_one_T : analyze [13,16,17] 13 42 =
    ⟨13,42,4,10,3,11,10,[1,2,0],[1,0,2,3,4],3,true⟩ := by
  native_decide

theorem obstruction_one_U : analyze [13] 13 42 =
    ⟨13,42,4,10,1,4,1,[1,0,0],[1,0,0,0,0],10,true⟩ := by
  native_decide

theorem obstruction_one_remainder :
    (analyze [13,16,17] 13 42).w0 - (analyze [13] 13 42).w0 +
      Nat.choose 3 3 - Nat.choose 1 3 = -6 := by native_decide

/-- Obstructions 2 and 3, directly from the generators. -/
theorem obstruction_two : analyze [5,7] 5 24 =
    ⟨5,24,5,1,2,12,5,[2,0,0,0],[1,1,0,1,1,1],0,true⟩ := by
  native_decide

theorem obstruction_three_hilbert :
    cumulativeHilbert [5,7] 5 24 = [1,1,0,0,0,0] := by native_decide

theorem obstruction_three_length :
    ((mkCtx [5,7] 5 24).apery.filter (fun x => inInterval 5 1 5 x)) = [28] ∧
    (exactSums 4 [5,7]).contains 28 = true ∧
    (exactSums 5 [5,7]).contains 28 = false := by native_decide

#print axioms q5_n3
#print axioms q5_n3_refutes_naive
#print axioms q5_n4
#print axioms q5_n5
#print axioms q6_n2
#print axioms q6_n3
#print axioms q6_n4
#print axioms q7_n3
#print axioms phi_witnesses
#print axioms q3_phi_exception
#print axioms q3_phi_exception_value
#print axioms obstruction_one_T
#print axioms obstruction_one_U
#print axioms obstruction_one_remainder
#print axioms obstruction_two
#print axioms obstruction_three_hilbert
#print axioms obstruction_three_length

end StructuralCert
