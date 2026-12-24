-- Depth-5 concentrated profiles: exact enumeration of W0 + C(n,4) for small m.

def dedup (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
    let N := l.foldl (fun m x => max m x) 0
    let arr := l.foldl (fun (a : Array Bool) x => a.set! x true) ((List.replicate (N + 1) false).toArray)
    (List.range (N + 1)).filter (fun i => arr.getD i false)

def mem (x : Nat) (l : List Nat) : Bool := l.any (fun y => y == x)
def comb3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6
def comb4 (n : Nat) : Nat := n * (n - 1) * (n - 2) * (n - 3) / 24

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

structure SG5 where
  m : Nat
  rho : Nat
  gens : List Nat

def SG5.c (s : SG5) : Nat := 5 * s.m - s.rho
def SG5.arr (s : SG5) : Array Bool := reach s.gens s.c

def SG5.inS (s : SG5) (arr : Array Bool) (x : Nat) : Bool :=
  if x ≥ s.c then true else arr.getD x false

def SG5.decomp (s : SG5) (arr : Array Bool) (x : Nat) : Bool :=
  (List.range x).any fun a => 0 < a && s.inS arr a && s.inS arr (x - a)

def SG5.inI (s : SG5) (j x : Nat) : Bool :=
  j * s.m ≤ x + s.rho && x + s.rho < (j + 1) * s.m

structure R5 where
  ok : Bool
  n : Nat
  L : Nat
  d : Nat
  W0 : Int
  slack : Int      -- W0 + C(n,4)
  slackRho : Int   -- W0 - rho + C(n,4)
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
deriving Repr

def SG5.res (s : SG5) : R5 :=
  let arr := s.arr
  let inS := s.inS arr
  let prim := ((List.range s.c).filter fun x => x > 0 && inS x && !(s.decomp arr x))
  let n := prim.length
  -- build Apery: first element in each residue
  let rec collect (r : Nat) (acc : List Nat) : List Nat :=
    if r ≥ s.m then acc
    else
      let xs := (List.range (s.c + s.m + 1)).filter (fun x => x % s.m == r && inS x)
      match xs with
      | [] => collect (r + 1) acc
      | x :: _ => collect (r + 1) (x :: acc)
  let apery := collect 0 []
  let Xj := fun j => apery.filter (fun x => s.inI j x)
  let X5 := Xj 5
  let a1 := (Xj 1).length
  let a2 := (Xj 2).length
  let a3 := (Xj 3).length
  let a4 := (Xj 4).length
  let a5 := (X5.filter (fun x => s.decomp arr x)).length
  let L := (List.range s.c).filter (fun x => inS x) |>.length
  let d := ((List.range s.m).map (fun i => s.c + i)).filter (fun x => inS x && s.decomp arr x) |>.length
  let Lf := 5 + 4 * a1 + 3 * a2 + 2 * a3 + a4
  let df := 1 + a1 + a2 + a3 + a4 + a5
  let W0 : Int := (n * L : Int) - 5 * (d : Int) + (s.rho : Int)
  let condOK := s.m > 0 && s.rho < s.m && !(inS (s.c - 1)) && s.gens.all (fun g => g ≥ s.m && g < s.c) && mem s.m s.gens && L == Lf && d == df
  { ok := condOK, n := n, L := L, d := d, W0 := W0,
    slack := W0 + (comb4 n : Int), slackRho := W0 - (s.rho : Int) + (comb4 n : Int),
    a1 := a1, a2 := a2, a3 := a3, a4 := a4, a5 := a5 }

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let s := subsets xs; s ++ s.map (fun t => x :: t)

def nextRand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

structure St5 where
  total : Nat
  bad : Nat
  minSlack : Int
  minSlackRho : Int
  argmin : List Nat
deriving Repr

def main : IO Unit := do
  let mut st : St5 := { total := 0, bad := 0, minSlack := 1000000, minSlackRho := 1000000, argmin := [] }
  -- key example <5,7> u [24,inf): m=5, rho=1, gens=[5,7]
  let ex : SG5 := { m := 5, rho := 1, gens := [5, 7] }
  let rex := ex.res
  IO.println s!"example <5,7>_24: ok={rex.ok} n={rex.n} L={rex.L} d={rex.d} W0={rex.W0} slack={rex.slack} slackRho={rex.slackRho} a=({rex.a1},{rex.a2},{rex.a3},{rex.a4},{rex.a5})"
  -- exhaustive m = 4..9, all rho, all subsets X1 of (m, 2m-rho) of size <= 4 (or all if small)
  for m in [4,5,6,7,8,9] do
    for rho in List.range m do
      let cands := (List.range (m - rho - 1)).map (fun i => m + 1 + i)
      let ss := if cands.length ≤ 8 then subsets cands
                else (List.range 400).map fun i =>
                  let idxs := (let rec pick (fuel st : Nat) (taken acc : List Nat) : List Nat :=
                    match fuel with
                    | 0 => acc
                    | f + 1 =>
                      if taken.length ≥ (min cands.length (i % 5 + 1)) then acc
                      else
                        let st1 := nextRand st
                        let idx := st1 % cands.length
                        if taken.any (fun t => t == idx) then pick f st1 taken acc
                        else pick f st1 (idx :: taken) (idx :: acc)
                  pick 200 (i * 7919 + m * 104729 + rho * 1299721 + 1) [] [])
                  dedup (idxs.map (fun idx => cands[idx]!))
      for x1 in ss do
        let s : SG5 := { m := m, rho := rho, gens := dedup (m :: x1) }
        -- require concentrated profile: primitives below c all in I_1
        let arr := s.arr
        let prim := ((List.range s.c).filter fun x => x > 0 && s.inS arr x && !(s.decomp arr x))
        let conc := prim.all (fun x => s.inI 1 x)
        if conc then
          let r := s.res
          if r.ok then
            st := { total := st.total + 1,
                    bad := st.bad + (if r.slack ≥ 0 then 0 else 1),
                    minSlack := min st.minSlack r.slack,
                    minSlackRho := min st.minSlackRho r.slackRho,
                    argmin := if r.slack < st.minSlack then [m, rho] ++ x1 ++ [r.n, r.L, r.d] else st.argmin }
            if r.slack < 0 then
              IO.println s!"NEG SLACK m={m} rho={rho} x1={x1} n={r.n} W0={r.W0} slack={r.slack}"
  IO.println s!"TOTAL concentrated depth-5: {st.total} bad(slack<0)={st.bad} minSlack={st.minSlack} minSlackRho={st.minSlackRho} argmin={st.argmin}"
