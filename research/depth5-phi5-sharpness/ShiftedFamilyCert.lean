import Mathlib

/-!
Native exact certificates for new shifted depth-five equality examples.
Everything below is recomputed from the generators and the prescribed tail.
`primitive` uses that an element of a generated semigroup is decomposable iff
one of the supplied generators can be subtracted and leaves a semigroup element.
-/

namespace ShiftedFamilyCert

abbrev Gens := List Nat

def reach (A : Gens) (c m : Nat) : Array Bool := Id.run do
  let cap := c+m
  let mut r := Array.replicate cap false
  if cap>0 then r:=r.set! 0 true
  for v in [0:cap] do
    if r[v]! then
      for a in A do
        if v+a<cap then r:=r.set! (v+a) true
  return r

def inS (r : Array Bool) (c x : Nat) : Bool := c≤x || r[x]!

def primitive (r : Array Bool) (A : Gens) (m c x : Nat) : Bool :=
  inS r c x && decide (m≤x) &&
    !(A.any (fun a => decide (a<x) && inS r c (x-a)))

def apery (r : Array Bool) (m c x : Nat) : Bool :=
  inS r c x && (decide (x < m) || !inS r c (x-m))

def inI (m rho j x : Nat) : Bool :=
  decide (j*m-rho≤x) && decide (x<(j+1)*m-rho)

structure Rec where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  n : Nat
  ell : Nat
  dq : Nat
  e : Nat
  pq : Nat
  profile : List Nat
  alphas : List Nat
  w0 : Int
  w : Int
  deriving DecidableEq, Repr

def analyze? (A : Gens) (m c : Nat) : Option Rec := Id.run do
  let cap:=c+m
  let r:=reach A c m
  let q:=(c+m-1)/m
  let rho:=q*m-c
  let P := (List.range cap).filter (fun x => primitive r A m c x)
  let X := (List.range cap).filter (fun x => apery r m c x)
  let lp := (List.range c).filter (fun x => primitive r A m c x)
  let ell := (List.range c).countP (fun x => inS r c x)
  let profile := (List.range 4).map (fun t =>
    lp.countP (fun x => inI m rho (t+1) x))
  let alphas := (List.range 6).map (fun j => X.countP (fun x =>
    inI m rho j x && (decide (j<5) || !primitive r A m c x)))
  let dq := (List.range m).countP (fun k =>
    let x:=c+k; inS r c x && !primitive r A m c x)
  let pq := P.countP (fun x => inI m rho 5 x)
  let n:=lp.length;let e:=P.length
  let w0:Int:=n*ell-5*dq+rho
  let w:Int:=e*ell-c
  let lFormula := ((List.range 5).map (fun j => (5-j)*alphas[j]!)).sum
  let valid := decide (0 < m) && decide (0 < c) && q==5 && q*m==c+rho && decide (rho < m) &&
    A.all (fun a => decide (0 < a)) && A.all (fun a => decide (m ≤ a)) && A.contains m &&
    !inS r c (c-1) && inS r c m &&
    (List.range m).all (fun x => x==0 || !inS r c x) &&
    X.length==m && dq==alphas.sum && ell==lFormula && n==profile.sum &&
    w==w0+pq*(ell-5)
  if !valid then return none
  return some ⟨m,c,q,rho,n,ell,dq,e,pq,profile,alphas,w0,w⟩

/-- n=5, using the minimum-diameter B4 set {0,1,11,15} found by
exact exhaustive search through diameter 100. -/
theorem n5 : analyze? [215,292,293,303,307] 215 1014 =
    some ⟨215,1014,5,61,5,61,70,150,145,[5,0,0,0],
      [1,4,0,10,20,35],16,8136⟩ := by native_decide

/-- n=6, using the minimum-diameter B4 set {0,1,24,37,41} found by
exact exhaustive search through diameter 100. -/
theorem n6 : analyze? [579,786,787,810,823,827] 579 2730 =
    some ⟨579,2730,5,165,6,90,126,459,453,[6,0,0,0],
      [1,5,0,15,35,70],75,38580⟩ := by native_decide

/-- A new n=7 member of the uniform base-five construction. -/
theorem n7 : analyze? [8755,11882,11883,11887,11907,12007,12507] 8755 41274 =
    some ⟨8755,41274,5,2501,7,127,210,8552,8545,[7,0,0,0],
      [1,6,0,21,56,126],2340,1044830⟩ := by native_decide

/-- A single-P2 augmentation. Together with theorem `n6` this gives
new-left count 98-90=8 but new-D5 count 148-126=22. -/
theorem augmentation_n6 : analyze? [579,786,787,810,823,827,1458] 579 2730 =
    some ⟨579,2730,5,165,7,98,148,438,431,[6,1,0,0],
      [1,5,1,15,40,86],111,40194⟩ := by native_decide

/-- Explicit failure of x |-> x-m as a map from new D5 to new left elements.
2916=2*1458 is primitive in the unaugmented semigroup, decomposable in the
augmented one, but 2916-579=2337 is not even in the augmented semigroup. -/
theorem apery_map_failure :
    primitive (reach [579,786,787,810,823,827] 2730 579)
      [579,786,787,810,823,827] 579 2730 2916 = true ∧
    inS (reach [579,786,787,810,823,827,1458] 2730 579) 2730 2916 = true ∧
    primitive (reach [579,786,787,810,823,827,1458] 2730 579)
      [579,786,787,810,823,827,1458] 579 2730 2916 = false ∧
    inS (reach [579,786,787,810,823,827,1458] 2730 579) 2730 2337 = false := by
  native_decide

theorem n5_sharp : (16 : Int) - 61 = -45 := by norm_num
theorem n6_sharp : (75 : Int) - 165 = -90 := by norm_num
theorem n7_sharp : (2340 : Int) - 2501 = -161 := by norm_num

#print axioms n5
#print axioms augmentation_n6
#print axioms apery_map_failure
#print axioms n6
#print axioms n7
#print axioms n5_sharp
#print axioms n6_sharp
#print axioms n7_sharp

end ShiftedFamilyCert
