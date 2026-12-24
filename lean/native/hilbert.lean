-- Independent native check of the cumulative Apery algebra Hilbert function
-- and the inequalities closing the overlap gap (q = 4, profile (k,0,0)).

def dedup (l : List Nat) : List Nat := l.eraseDups

def mem (x : Nat) (l : List Nat) : Bool := l.any (fun y => y == x)

def sumset (xs ys : List Nat) : List Nat :=
  dedup (xs.flatMap fun x => ys.map fun y => x + y)

def sumsetPow (A : List Nat) : Nat → List Nat
  | 0 => [0]
  | j + 1 => sumset (sumsetPow A j) A

def comb3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def reach (A : List Nat) (N : Nat) : Array Bool :=
  let init : Array Bool := (List.replicate (N + 1) false).toArray
  let init := init.set! 0 true
  let rec go : Nat → Nat → Array Bool → Array Bool
    | 0, _, arr => arr
    | fuel + 1, i, arr =>
      if i > N then arr
      else
        let arr :=
          if arr.getD i false then
            A.foldl (fun (acc : Array Bool) (a : Nat) =>
              if i + a ≤ N then acc.set! (i + a) true else acc) arr
          else arr
        go fuel (i + 1) arr
  go (N + 1) 0 init

structure SG where
  m : Nat
  rho : Nat
  x1 : List Nat

def SG.c (s : SG) : Nat := 4 * s.m - s.rho
def SG.e0 (s : SG) : Nat := s.m - s.rho
def SG.A (s : SG) : List Nat := dedup (s.m :: s.x1)
def SG.At (s : SG) : List Nat := dedup (0 :: s.A)
def SG.reachArr (s : SG) : Array Bool := reach s.A s.c

def SG.inS (s : SG) (arr : Array Bool) (x : Nat) : Bool :=
  if x ≥ s.c then true else arr.getD x false

def SG.apery (s : SG) (arr : Array Bool) : List Nat :=
  let bound := s.c + s.m
  let elems := dedup ((List.range (bound + 1)).filter (fun x => s.inS arr x))
  let rec collect (r : Nat) (acc : List Nat) : List Nat :=
    if r ≥ s.m then acc
    else
      let xs := elems.filter (fun x => x % s.m == r)
      match xs with
      | [] => collect (r + 1) acc
      | x :: _ => collect (r + 1) (x :: acc)
  collect 0 []

def SG.inI (s : SG) (j x : Nat) : Bool :=
  j * s.m ≤ x + s.rho && x + s.rho < (j + 1) * s.m

def SG.Xj (s : SG) (arr : Array Bool) (j : Nat) : List Nat :=
  (s.apery arr).filter (fun x => s.inI j x)

def SG.X4D (s : SG) (arr : Array Bool) : List Nat :=
  (s.Xj arr 4).filter fun w =>
    (List.range w).any fun a => 0 < a && s.inS arr a && s.inS arr (w - a)

def inter (l1 l2 : List Nat) : List Nat := dedup (l1.filter (fun x => mem x l2))

structure WRes where
  k : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  o3 : Nat
  o4 : Nat
  r : Nat
  q0 : Nat
  profOK : Bool
  hilb : List Nat
  hilbOK : Bool
  lem3 : Bool
  TT : Bool
deriving Repr

def SG.hilbAt (s : SG) (arr : Array Bool) (j : Nat) : Nat :=
  let At := s.At
  let A := s.A
  let inS := s.inS arr
  let js := sumsetPow At j
  let prev := match j with | 0 => [] | k + 1 => sumsetPow At k
  let surv := js.filter fun nu =>
    let inU := mem nu prev
    let inJap := nu ≥ s.m && inS (nu - s.m)
    let inJhi := (List.range j).any fun i0 =>
      let i := i0 + 1
      (sumsetPow A i).any fun mu =>
        mu ≥ i * s.m + s.e0 && nu ≥ mu && mem (nu - mu) (sumsetPow At (j - i))
    !inU && !inJap && !inJhi
  surv.length

def SG.res (s : SG) : WRes :=
  let arr := s.reachArr
  let A := s.A
  let k := A.length
  let inS := s.inS arr
  let X1 := s.x1
  let X2 := s.Xj arr 2
  let X3 := s.Xj arr 3
  let X4D := s.X4D arr
  let S2X1 := sumset X1 X1
  let S3X1 := sumset S2X1 X1
  let S4X1 := sumset S2X1 S2X1
  let u := (inter X3 S2X1).length
  let v := (inter X3 S3X1).length
  let o3 := (inter (inter X3 S2X1) S3X1).length
  let o4 := (inter (inter X4D S3X1) S4X1).length
  let r := v - o3
  let q0 := (inter X4D S4X1).length - o4
  let prim := (List.range s.c).filter fun x =>
    x > 0 && inS x && !((List.range x).any fun a => 0 < a && a < x && inS a && inS (x - a))
  let profOK := A.all (fun x => mem x prim) && prim.all (fun x => mem x A) && prim.length == A.length && s.x1.all (fun x => s.inI 1 x && x > s.m)
  let hilb := (List.range 7).map fun j => s.hilbAt arr j
  let expected := [1, k - 1, X2.length, r, q0, 0, 0]
  let hilbOK := hilb == expected
  let a2 := X2.length
  let a3 := u + v - o3
  let a4 := X4D.length
  let lem3 := 4 * q0 ≤ k * (a2 + r)
  let R := 3 * k * (k - 1) + comb3 k
  let TT := 4 * a4 ≤ R + (2 * k - 4) * a2 + (k - 4) * a3
  { k := k, a2 := a2, a3 := a3, a4 := a4, o3 := o3, o4 := o4, r := r, q0 := q0,
    profOK := profOK, hilb := hilb, hilbOK := hilbOK, lem3 := lem3, TT := TT }

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let s := subsets xs; s ++ s.map (fun t => x :: t)

def nextRand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def pickDistinct (st : Nat) (len size : Nat) : List Nat × Nat :=
  let rec go (fuel : Nat) (st : Nat) (taken : List Nat) (acc : List Nat) : List Nat × Nat :=
    match fuel with
    | 0 => (acc, st)
    | f + 1 =>
      if taken.length ≥ size then (acc, st)
      else
        let st1 := nextRand st
        let idx := st1 % len
        if taken.any (fun t => t == idx) then go f st1 taken acc
        else go f st1 (idx :: taken) (idx :: acc)
  go (size * 20 + 20) st [] []

def report (name : String) (s : SG) (st : Nat × Nat × Nat × Nat) : IO (Nat × Nat × Nat × Nat) := do
  let r := s.res
  if !r.profOK then return st
  else
    let (n, bad, o3pos, o4pos) := st
    let ok := r.hilbOK && r.lem3 && r.TT
    if !ok then
      IO.println s!"FAIL {name}: m={s.m} rho={s.rho} x1={s.x1} k={r.k} hilb={r.hilb} a2={r.a2} a3={r.a3} a4={r.a4} r={r.r} q0={r.q0} o3={r.o3} o4={r.o4} lem3={r.lem3} T={r.TT}"
    return (n + 1, if ok then bad else bad + 1,
      if r.o3 > 0 then o3pos + 1 else o3pos,
      if r.o4 > 0 then o4pos + 1 else o4pos)

def main : IO Unit := do
  let mut st : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
  st ← report "ex14" { m := 14, rho := 0, x1 := [22, 23] } st
  st ← report "ex60" { m := 60, rho := 0, x1 := [91, 94, 98] } st
  for m in [4,5,6,7,8,9,10] do
    for rho in List.range m do
      let cands := (List.range (m - rho - 1)).map (fun i => m + 1 + i)
      let ss := if cands.length ≤ 8 then subsets cands
                else (List.range 150).map (fun i =>
                  let (idxs, _) := pickDistinct (i * 7919 + m * 104729 + rho * 1299721 + 1) cands.length (min cands.length (i % 6 + 1))
                  dedup (idxs.map (fun idx => cands[idx]!)))
      for x1 in ss do
        let s : SG := { m := m, rho := rho, x1 := dedup x1 }
        st ← report "small" s st
  IO.println s!"small done n={st.1} bad={st.2.1} o3>0={st.2.2.1} o4>0={st.2.2.2}"
  let mut seed := 12345
  for m in [11,12,13,14,15,17,20,24,30,40] do
    for _t in List.range 30 do
      seed := nextRand seed
      let rho := seed % m
      let len := m - rho
      let cands := (List.range len).map (fun i => m + 1 + i)
      seed := nextRand seed
      let size := min len (seed % (min len 14) + 1)
      seed := nextRand seed
      let (idxs, seed') := pickDistinct seed len size
      seed := seed'
      let x1 := dedup (idxs.map (fun idx => cands[idx]!))
      st ← report "rand" { m := m, rho := rho, x1 := x1 } st
  IO.println s!"random done n={st.1} bad={st.2.1} o3>0={st.2.2.1} o4>0={st.2.2.2}"
  for m in [30, 36, 45, 50, 60, 72, 80] do
    for _t in List.range 20 do
      seed := nextRand seed
      let cands := (List.range (m - 1)).map (fun i => m + 1 + i)
      seed := nextRand seed
      let size := 8 + seed % 9
      seed := nextRand seed
      let (idxs, seed') := pickDistinct seed (m - 1) size
      seed := seed'
      let x1 := dedup (idxs.map (fun idx => cands[idx]!))
      st ← report "highk" { m := m, rho := 0, x1 := x1 } st
  IO.println s!"TOTAL n={st.1} bad={st.2.1} o3>0={st.2.2.1} o4>0={st.2.2.2}"
  if st.2.1 == 0 then IO.println "ALL PASS" else IO.println "FAILURES FOUND"
