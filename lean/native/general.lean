-- Search and checks for general profiles at q = 4 (Eliahou-Fromentin Conjecture 4.2).

def dedup (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
    let N := l.foldl (fun m x => max m x) 0
    let arr := l.foldl (fun (a : Array Bool) x => a.set! x true) ((List.replicate (N + 1) false).toArray)
    (List.range (N + 1)).filter (fun i => arr.getD i false)
def mem (x : Nat) (l : List Nat) : Bool := l.any (fun y => y == x)

def sumset (xs ys : List Nat) : List Nat :=
  dedup (xs.flatMap fun x => ys.map fun y => x + y)

def sumsetPow (A : List Nat) : Nat → List Nat
  | 0 => [0]
  | j + 1 => sumset (sumsetPow A j) A

def comb2 (n : Nat) : Nat := n * (n - 1) / 2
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

structure SG2 where
  m : Nat
  rho : Nat
  gens : List Nat

def SG2.c (s : SG2) : Nat := 4 * s.m - s.rho
def SG2.e0 (s : SG2) : Nat := s.m - s.rho
def SG2.arr (s : SG2) : Array Bool := reach s.gens s.c

def SG2.inS (s : SG2) (arr : Array Bool) (x : Nat) : Bool :=
  if x ≥ s.c then true else arr.getD x false

def SG2.inI (s : SG2) (j x : Nat) : Bool :=
  j * s.m ≤ x + s.rho && x + s.rho < (j + 1) * s.m

def SG2.decomp (s : SG2) (arr : Array Bool) (x : Nat) : Bool :=
  (List.range x).any fun a => 0 < a && s.inS arr a && s.inS arr (x - a)

def SG2.prim (s : SG2) (arr : Array Bool) : List Nat :=
  (List.range s.c).filter fun x => x > 0 && s.inS arr x && !(s.decomp arr x)

def SG2.apery (s : SG2) (arr : Array Bool) : List Nat :=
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

def inter (l1 l2 : List Nat) : List Nat := dedup (l1.filter (fun x => mem x l2))

def SG2.hilbAt (s : SG2) (arr : Array Bool) (A : List Nat) (j : Nat) : Nat :=
  let At := dedup (0 :: A)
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

structure GRes where
  ok : Bool          -- q = 4, c = 4m - rho, conductor exactly c
  p1 : Nat
  p2 : Nat
  p3 : Nat
  n : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  Lsize : Nat
  d4 : Nat
  d4formula : Bool
  Lformula : Bool
  c42 : Bool          -- W0 >= -C(n,3)
  hilbGen : List Nat
  hilbIncl : Bool     -- cumulative Hilbert function (1, a1, a2-p2, h3, q0', 0, 0)
  macaulay : Bool     -- 4 q0' <= p1 (h2 + h3) for p1 >= 2
deriving Repr

def SG2.res (s : SG2) : GRes :=
  let arr := s.arr
  let inS := s.inS arr
  let G := dedup s.gens
  let prim := s.prim arr
  let ap := s.apery arr
  let Xj := fun j => ap.filter (fun x => s.inI j x)
  let X1 := Xj 1
  let X2 := Xj 2
  let X3 := Xj 3
  let X4 := Xj 4
  let X4D := X4.filter (fun w => s.decomp arr w)
  let a1 := X1.length
  let a2 := X2.length
  let a3 := X3.length
  let a4 := X4D.length
  let Pj := fun j => prim.filter (fun x => s.inI j x)
  let p1 := (Pj 1).length
  let p2 := (Pj 2).length
  let p3 := (Pj 3).length
  let n := prim.length
  let Lsize := ((List.range s.c).filter (fun x => inS x)).length
  let d4 := ((List.range s.m).map (fun i => s.c + i)).filter (fun x => inS x && s.decomp arr x) |>.length
  let condOK := s.m > 0 && s.rho < s.m && !(inS (s.c - 1)) && G.all (fun g => g ≥ s.m && g < s.c) && mem s.m G
  let d4formula := d4 == 1 + a1 + a2 + a3 + a4
  let Lformula := Lsize == 4 + 3 * a1 + 2 * a2 + a3
  let c42 := true
  let hilbGen := (List.range 6).map (fun j => s.hilbAt arr prim j)
  let A := prim
  let At := dedup (0 :: A)
  let h3exp := (X3.filter (fun ν => mem ν (sumsetPow A 3) && !mem ν (sumsetPow At 2))).length
  let q0exp := ((X4.filter (fun x => !mem x prim)).filter (fun ν =>
      mem ν (sumsetPow A 4) && !mem ν (sumsetPow At 3))).length
  let hilbIncl := hilbGen == [1, a1, a2 - p2, h3exp, q0exp, 0]
  let macaulay := p1 < 2 || 4 * q0exp ≤ p1 * ((a2 - p2) + h3exp)
  { ok := condOK, p1 := p1, p2 := p2, p3 := p3, n := n, a1 := a1, a2 := a2, a3 := a3, a4 := a4,
    Lsize := Lsize, d4 := d4, d4formula := d4formula, Lformula := Lformula, c42 := c42,
    hilbGen := hilbGen, hilbIncl := hilbIncl, macaulay := macaulay }

def nextRand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def pickDistinct (st : Nat) (len size : Nat) : List Nat × Nat :=
  if len = 0 then ([], st) else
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

structure Stats where
  total : Nat
  good : Nat      -- profile (p1,p2,p3) with p2+p3 > 0 and ok
  bad : Nat       -- failures of c42 / formulas / hilbIncl / macaulay
  c42bad : Nat
  minSlack : Int
  p2pos : Nat
  p3pos : Nat
  hilbbad : Nat
  macbad : Nat
deriving Repr

def runSet (s : SG2) (st : Stats) : Stats :=
  let r := s.res
  if !r.ok then st
  else
    let tot := st.total + 1
    let slack : Int := (r.n * r.Lsize : Int) - 4 * (r.d4 : Int) + (s.rho : Int) + (comb3 r.n : Int)
    let c42ok := slack ≥ 0
    let formok := r.d4formula && r.Lformula
    let good := c42ok && formok && r.hilbIncl && r.macaulay
    { total := tot,
      good := st.good + 1,
      bad := st.bad + (if good then 0 else 1),
      c42bad := st.c42bad + (if c42ok then 0 else 1),
      minSlack := min st.minSlack slack,
      p2pos := st.p2pos + (if r.p2 > 0 then 1 else 0),
      p3pos := st.p3pos + (if r.p3 > 0 then 1 else 0),
      hilbbad := st.hilbbad + (if r.hilbIncl then 0 else 1),
      macbad := st.macbad + (if r.macaulay then 0 else 1) }

def printBad (s : SG2) : IO Unit := do
  let r := s.res
  if r.ok then
    let slack : Int := (r.n * r.Lsize : Int) - 4 * (r.d4 : Int) + (s.rho : Int) + (comb3 r.n : Int)
    if slack < 0 || !(r.d4formula && r.Lformula && r.hilbIncl && r.macaulay) then
      IO.println s!"BAD m={s.m} rho={s.rho} gens={s.gens} p=({r.p1},{r.p2},{r.p3}) n={r.n} a=({r.a1},{r.a2},{r.a3},{r.a4}) L={r.Lsize} d4={r.d4} slack={slack} hilb={r.hilbGen} incl={r.hilbIncl} mac={r.macaulay} form={r.d4formula && r.Lformula}"
  else pure ()

def main : IO Unit := do
  IO.println "START"
  let mut st : Stats := { total := 0, good := 0, bad := 0, c42bad := 0, minSlack := 1000000,
                          p2pos := 0, p3pos := 0, hilbbad := 0, macbad := 0 }
  let mut seed := 987654321
  -- Random search: m in 5..30, random generator sets mixing intervals
  for m in [5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,25,28,30] do
    for _t in List.range 60 do
      seed := nextRand seed
      let rho := seed % m
      let c := 4 * m - rho
      -- candidate pool: [m+1, c-1], size c-1-m = 3m - rho - 1
      let poolLen := c - 1 - m
      if poolLen > 0 then
        seed := nextRand seed
        let size := 1 + seed % (min poolLen 5)
        seed := nextRand seed
        let (idxs, seed') := pickDistinct seed poolLen size
        seed := seed'
        let gens := m :: (idxs.map (fun i => m + 1 + i))
        let s : SG2 := { m := m, rho := rho, gens := dedup gens }
        let r := s.res
        if r.ok then
          st := runSet s st
          printBad s
    IO.println s!"m={m} total={st.total} bad={st.bad}"
  IO.println s!"random done: {repr st}"
  -- Structured: profile (p,0,0)-like plus one generator in I_2 or I_3
  for m in [6,8,10,12,14,16,18,20] do
    for _t in List.range 60 do
      seed := nextRand seed
      let rho := seed % m
      let c := 4 * m - rho
      -- X1 in (m, 2m-rho), size up to 6
      let l1 := m - rho - 1
      seed := nextRand seed
      let s1 := 1 + seed % (min l1 3)
      seed := nextRand seed
      let (i1, seed') := pickDistinct seed l1 s1
      seed := seed'
      let x1 := i1.map (fun i => m + 1 + i)
      -- optional P2 (0 or 1..2 elements) and P3 (0 or 1 element)
      seed := nextRand seed
      let b := seed % 2
      seed := nextRand seed
      let d := seed % 2
      let l2 := m
      let l3 := m
      seed := nextRand seed
      let (i2, seed') := pickDistinct seed l2 (min l2 b)
      seed := seed'
      let p2 := i2.map (fun i => 2 * m - rho + i)
      seed := nextRand seed
      let (i3, seed') := pickDistinct seed l3 (min l3 d)
      seed := seed'
      let p3 := i3.map (fun i => 3 * m - rho + i)
      let s : SG2 := { m := m, rho := rho, gens := dedup (m :: x1 ++ p2 ++ p3) }
      let r := s.res
      if r.ok then
        st := runSet s st
        printBad s
  IO.println s!"structured done: {repr st}"
  IO.println s!"TOTAL={st.total} bad={st.bad} c42bad={st.c42bad} minSlack={st.minSlack} p2>0={st.p2pos} p3>0={st.p3pos} hilbbad={st.hilbbad} macbad={st.macbad}"
