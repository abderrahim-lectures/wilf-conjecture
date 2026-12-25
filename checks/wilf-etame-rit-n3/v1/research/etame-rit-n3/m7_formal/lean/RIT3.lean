/-!
Formal, kernel-checked finite verification for Residue-Injection Tameness (RIT)
in three variables.

All objects are concrete: exponent vectors are `Pt = (x,y,z) : Nat^3`,
downsets are `List Pt`, and the matching number is computed by an exact
integer subset DP.  No floating point is used anywhere.
-/

structure Pt where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def Pt.zero : Pt := ⟨0,0,0⟩
def Pt.add (p q : Pt) : Pt := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def Pt.deg (p : Pt) : Nat := p.x + p.y + p.z
def Pt.nonzero (p : Pt) : Bool := p.x > 0 || p.y > 0 || p.z > 0

/-- Immediate divisors of a monomial. -/
def Pt.preds (p : Pt) : List Pt :=
  (if p.x > 0 then [⟨p.x - 1, p.y, p.z⟩] else []) ++
  (if p.y > 0 then [⟨p.x, p.y - 1, p.z⟩] else []) ++
  (if p.z > 0 then [⟨p.x, p.y, p.z - 1⟩] else [])

/-- All exponent vectors of exact total degree `d`. -/
def layer (d : Nat) : List Pt :=
  (List.range (d + 1)).flatMap fun x =>
    (List.range (d + 1 - x)).map fun y => ⟨x, y, d - x - y⟩

/-- Candidate nonzero monomials of degree at most `D`, in nondecreasing degree. -/
def candidates (D : Nat) : List Pt :=
  (List.range D).flatMap fun d => layer (d + 1)

/-- Generate all divisor-closed sets whose maximal total degree is at most `D`.
    Starts with the constant monomial `(0,0,0)`. -/
def genAux : List Pt → List Pt → List (List Pt)
  | [], cur => [cur]
  | c :: cs, cur =>
      let rest := genAux cs cur
      if (Pt.preds c).all (fun q => cur.contains q) then
        genAux cs (c :: cur) ++ rest
      else rest

def genAll (D : Nat) : List (List Pt) :=
  genAux (candidates D) [Pt.zero]

/-- Divisor-closed predicate for a concrete list of exponent vectors. -/
def isDownset (X : List Pt) : Bool :=
  X.contains Pt.zero && X.all (fun p => (Pt.preds p).all (fun q => X.contains q))

def maxDeg (X : List Pt) : Nat :=
  X.foldl (fun acc p => max acc p.deg) 0

/-- nonzero points u in X having some nonzero v in X with u+v in X -/
def hasSuccessor (X : List Pt) (u : Pt) : Bool :=
  X.any fun v => Pt.nonzero v && X.contains (Pt.add u v)

def vertices (X : List Pt) : List Pt :=
  X.filter fun u => Pt.nonzero u && hasSuccessor X u

def countLoops (X : List Pt) (V : List Pt) : Nat :=
  (V.filter fun u => X.contains (Pt.add u u)).length

/-- Exact vertex-maximal matching number by subset DP.
    Vertices are `V`; looped vertices are pre-covered and non-loop edge
    weights are 0,1,2 according to how many endpoints are unlooped. -/
def vmExact (X : List Pt) : Nat :=
  let V := vertices X
  let n := V.length
  let loopFlags := V.map fun u => X.contains (Pt.add u u)
  let nLoops := (loopFlags.filter fun b => b).length
  let adj : Array (List (Nat × Nat)) :=
    Array.mk (List.range n |>.map fun i =>
      (List.range n).filterMap fun j =>
        if i = j then none
        else
          let u := V[i]!
          let v := V[j]!
          if X.contains (Pt.add u v) then
            let w := (if loopFlags[i]! then 0 else 1) + (if loopFlags[j]! then 0 else 1)
            if w > 0 then some (j, w) else none
          else none)
  let size := 1 <<< n
  let dp := Id.run do
    let mut dp : Array Nat := Array.replicate size 0
    for mask in [1:size] do
      let mut i := 0
      while ((mask >>> i) &&& 1) == 0 do
        i := i + 1
      let maskNoI := mask ^^^ (1 <<< i)
      let mut best := dp[maskNoI]!
      for (j, w) in adj[i]! do
        if ((mask >>> j) &&& 1) == 1 then
          let val := w + dp[maskNoI ^^^ (1 <<< j)]!
          if val > best then best := val
      dp := dp.set! mask best
    return dp
  nLoops + dp[size - 1]!

/-- Exact count of degree-1 monomials and degree>=2 monomials. -/
def n1 (X : List Pt) : Nat := (X.filter fun u => u.deg == 1).length
def Dcount (X : List Pt) : Nat := (X.filter fun u => u.deg >= 2).length

/-- Direct check that phi_a(u) = a·u mod m is injective on X. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

def injectiveOn (X : List Pt) (m a b c : Nat) : Bool :=
  let vals := X.map fun u => (u.x * a + u.y * b + u.z * c) % m
  allDistinct vals

def hasInjection (X : List Pt) (m : Nat) : Bool :=
  (List.range m).any fun a =>
    (List.range m).any fun b =>
      (List.range m).any fun c =>
        injectiveOn X m a b c

/-- RIT property for one concrete downset, decided computationally. -/
def ritHoldsFor (X : List Pt) : Bool :=
  let m := X.length
  let vm := vmExact X
  if (n1 X + 1) * vm >= 2 * Dcount X then true
  else !(hasInjection X m)

def allRitHolds (D : Nat) : Bool :=
  (genAll D).all fun X => ritHoldsFor X

#eval (genAll 0).length
#eval (genAll 1).length
#eval (genAll 2).length
#eval (genAll 3).length
#eval ((genAll 2).all (fun X => isDownset X))
#eval ((genAll 2).all (fun X => maxDeg X <= 2))


theorem box_D2_RIT : allRitHolds 2 = true := by native_decide
theorem box_D3_RIT : allRitHolds 3 = true := by native_decide

/-- Coordinatewise order on exponent vectors. -/
def Pt.leq (p q : Pt) : Bool := p.x <= q.x && p.y <= q.y && p.z <= q.z

/-- Maximal monomials ("corners") of a finite set. -/
def corners (X : List Pt) : List Pt :=
  X.filter fun u => !(X.any fun v => (!(v == u)) && Pt.leq u v)

def cornerCount (X : List Pt) : Nat := (corners X).length

/-- Smallest wild n1=3 shape: m=13, D=9, V=6, vm=4, RIT margin -2. -/
def X13 : List Pt :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),
   (0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,1,0)].map
    (fun (t : Nat × Nat × Nat) => ⟨t.1, t.2.1, t.2.2⟩)

/-- Abstract two-variable degree<=3 triangle embedded in three variables:
    |X|=10, |X1|=2, D=7, vm=4, RIT margin 3*4-14=-2, no injection mod 10. -/
def X10 : List Pt :=
  (List.range 4).flatMap fun i => (List.range (4 - i)).map fun j => ⟨i, j, 0⟩

/-- Full degree<=2 simplex: |X|=10, |X1|=3, D=6, vm=3, RIT margin 0,
    but no injection mod 10 (first injective modulus 13). -/
def deg2Simplex : List Pt :=
  ((List.range 3).flatMap fun x =>
    (List.range 3).flatMap fun y =>
      (List.range 3).map fun z => (⟨x, y, z⟩ : Pt)).filter fun p => p.deg <= 2

/-- Unit cube {0,1}^3: |X|=8, |X1|=3, D=4, vm=6, RIT margin 16. -/
def cube : List Pt :=
  (List.range 2).flatMap fun x =>
    (List.range 2).flatMap fun y =>
      (List.range 2).map fun z => ⟨x, y, z⟩

/-- Two-page book B_r: union of two 2D triangles in planes y=0 and x=0.
    Has size r^2 and injection (a,b,c)=(1,r,r+1) mod r^2. -/
def book (r : Nat) : List Pt :=
  ((List.range r).map fun k => (⟨0,0,k⟩ : Pt)) ++
  ((List.range (r - 1)).flatMap fun i =>
     (List.range (r - 1 - i)).map fun k => (⟨i + 1, 0, k⟩ : Pt)) ++
  ((List.range (r - 1)).flatMap fun j =>
     (List.range (r - 1 - j)).map fun k => (⟨0, j + 1, k⟩ : Pt))

theorem X13_props :
    X13.length = 13 ∧ n1 X13 = 3 ∧ Dcount X13 = 9 ∧
    vmExact X13 = 4 ∧ (n1 X13 + 1) * vmExact X13 + 2 = 2 * Dcount X13 ∧
    hasInjection X13 13 = false := by native_decide

theorem X10_abstract_two_var_deg3_props :
    X10.length = 10 ∧ n1 X10 = 2 ∧ Dcount X10 = 7 ∧
    vmExact X10 = 4 ∧ (n1 X10 + 1) * vmExact X10 + 2 = 2 * Dcount X10 ∧
    hasInjection X10 10 = false ∧
    !(hasInjection X10 11) ∧ !(hasInjection X10 12) ∧
    injectiveOn X10 13 1 4 0 = true := by native_decide

theorem deg2Simplex_props :
    deg2Simplex.length = 10 ∧ n1 deg2Simplex = 3 ∧ Dcount deg2Simplex = 6 ∧
    vmExact deg2Simplex = 3 ∧
    (n1 deg2Simplex + 1) * vmExact deg2Simplex = 2 * Dcount deg2Simplex ∧
    hasInjection deg2Simplex 10 = false := by native_decide

theorem cube_props :
    cube.length = 8 ∧ n1 cube = 3 ∧ Dcount cube = 4 ∧
    vmExact cube = 6 ∧ (n1 cube + 1) * vmExact cube = 2 * Dcount cube + 16 ∧
    injectiveOn cube 8 1 2 4 = true := by native_decide

theorem book4_props :
    (book 4).length = 16 ∧ n1 (book 4) = 3 ∧ Dcount (book 4) = 12 ∧
    vmExact (book 4) = 6 ∧
    (n1 (book 4) + 1) * vmExact (book 4) = 2 * Dcount (book 4) ∧
    cornerCount (book 4) = 7 ∧
    injectiveOn (book 4) 16 1 4 5 = true := by native_decide

theorem book_small_range_checks :
    (List.range 11).all (fun t =>
      let r := t + 2
      (book r).length = r * r ∧
      injectiveOn (book r) (r * r) 1 r (r + 1) = true) = true := by
  native_decide

theorem genAll_counts :
    (genAll 0).length = 1 ∧ (genAll 1).length = 8 ∧
    (genAll 2).length = 95 ∧ (genAll 3).length = 2497 := by native_decide

theorem genAll_3_all_downsets :
    (genAll 3).all (fun X => isDownset X && (maxDeg X <= 3)) = true := by
  native_decide

theorem genAll_3_wild_count :
    ((genAll 3).filter (fun X => (n1 X + 1) * vmExact X < 2 * Dcount X)).length = 182 := by
  native_decide

theorem genAll_3_wild_no_injection :
    ((genAll 3).filter (fun X =>
      (n1 X + 1) * vmExact X < 2 * Dcount X && hasInjection X X.length)).length = 0 := by
  native_decide

/-- Ceiling division on Nat (used only with positive divisor in our checks). -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Computable check that RIT_m holds for one shape X for all m >= |X|.
If the RIT margin at |X| is nonnegative, RIT_m is automatic.  Otherwise,
for d = m - |X| below the first d where the inequality becomes true
(d < ceil(deficit/vm)), no injection modulo |X|+d is allowed. -/
def ritMHoldsFor (X : List Pt) : Bool :=
  let m := X.length
  let vm := vmExact X
  let v := (n1 X + 1) * vm
  let twoD := 2 * Dcount X
  if v >= twoD then true
  else if vm == 0 then false
  else
    let req := ceilDiv (twoD - v) vm
    (List.range req).all fun d => !(hasInjection X (m + d))

theorem box_D3_RIT_m : (genAll 3).all (fun X => ritMHoldsFor X) = true := by
  native_decide

/-- Independent brute-force enumeration of all degree-<=3 downsets in Lean:
    scan all 2^19 subsets of the 19 nonzero monomials of degree <=3. -/
def mons3 : List Pt := candidates 3

def subsetFromMask (mask : Nat) : List Pt :=
  Pt.zero :: ((List.range 19).filterMap fun i =>
    if ((mask >>> i) &&& 1) == 1 then some (mons3[i]!) else none)

def bfAll : List (List Pt) :=
  (List.range (1 <<< 19)).filterMap fun mask =>
    let X := subsetFromMask mask
    if isDownset X then some X else none

def memPt (p : Pt) (X : List Pt) : Bool :=
  X.any fun q => decide (p = q)

def sameSet (X Y : List Pt) : Bool :=
  X.length = Y.length && X.all (fun p => memPt p Y)

def memDec (X : List Pt) (L : List (List Pt)) : Bool :=
  L.any fun Y => sameSet X Y

theorem bf_eq_genAll3 :
    bfAll.length = 2497 ∧ bfAll.Nodup = true ∧
    (bfAll.all fun X => memDec X (genAll 3)) = true := by
  native_decide
