-- Native Lean check of the OMM depth-5 witnesses (recursion-depth.md).
-- Computes from generators only: conductor, q, rho, |L|, n, d_q, W0, W, alpha.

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

def binom (n k : Nat) : Nat :=
  if k = 0 then 1
  else if k = 1 then n
  else if k = 2 then n * (n - 1) / 2
  else if k = 3 then n * (n - 1) * (n - 2) / 6
  else if k = 4 then n * (n - 1) * (n - 2) * (n - 3) / 24
  else 0

structure Info where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  e : Nat
  n : Nat
  L : Nat
  d : Nat
  W0 : Int
  W : Int
  gens : List Nat
  alpha : List Nat
deriving Repr

-- N must exceed the conductor plus m.
def analyze (gens : List Nat) (N : Nat) : Info :=
  let arr := reach gens N
  let inS : Nat → Bool := fun x => if x ≥ N then false else arr.getD x false
  -- conductor: smallest x with inS x and all y in [x, N] true
  let c := (List.range N).find? (fun x =>
    inS x && (List.range (N - x)).all (fun d => inS (x + d))) |>.getD 0
  let m := (List.range (c + 1)).find? (fun x => x > 0 && inS x) |>.getD 1
  let q := (c + m - 1) / m
  let rho := q * m - c
  -- primitive generators up to c + m
  let prim : List Nat := (List.range (c + m)).filter fun x =>
    x > 0 && inS x && !((List.range (x - 1)).any fun a => a ≥ 1 && inS a && inS (x - a))
  let L := 1 + ((List.range c).filter (fun x => x > 0 && inS x)).length
  let n := (prim.filter (fun x => x < c)).length
  let d := ((List.range m).filter (fun t => let x := c + t; x < N && inS x && !(prim.contains x))).length
  let e := prim.length
  let W0 : Int := (n * L : Int) - (q * d : Int) + (rho : Int)
  let W : Int := (e * L : Int) - (c : Int)
  -- Apéry set: first S-element in each residue mod m
  let apery : List Nat := (List.range m).filterMap fun r =>
    (List.range (c + m)).find? (fun x => x % m == r && inS x)
  let alpha : List Nat := (List.range q).map fun j0 =>
    let j := j0 + 1
    if j < q then
      (apery.filter (fun x => j * m ≤ x + rho && x + rho < (j + 1) * m)).length
    else
      (apery.filter (fun x => j * m ≤ x + rho && x + rho < (j + 1) * m && !(prim.contains x))).length
  { m := m, c := c, q := q, rho := rho, e := e, n := n, L := L, d := d,
    W0 := W0, W := W, gens := prim, alpha := alpha }

def check (name : String) (gens : List Nat) (expect : Info → Bool) : IO Unit := do
  let info := analyze gens 3000
  IO.println s!"{name}: {if expect info then "OK" else "FAIL"}  W0={info.W0} W={info.W} n={info.n} m={info.m} c={info.c} q={info.q} rho={info.rho} L={info.L} d={info.d} e={info.e} alpha={info.alpha} gens={info.gens}"

def padTo (gens : List Nat) (c : Nat) : List Nat := gens ++ (List.range 2).map (fun i => c + i)

def main : IO Unit := do
  -- 1. The depth-5 counterexample to W0 >= -C(n,4)
  check "S=<19,26,27>U[90,inf)" ([19,26,27] ++ (List.range 19).map (90 + ·))
    (fun i => i.m == 19 && i.c == 90 && i.q == 5 && i.rho == 5 && i.n == 3 &&
      i.L == 23 && i.d == 15 && i.W0 == -1 && i.W == 71 &&
      i.alpha == [2,0,3,4,5] && i.gens == [19,26,27,93,94,96,101] &&
      i.W0 + (binom i.n 4 : Int) < 0)
  -- 2. Infinite family: odd m in [19,41], x=(3m-5)/2
  for m in [19,21,23,25,27,29,31,33,35,37,39,41] do
    let x := (3 * m - 5) / 2
    check s!"family m={m}" ([m, x, x + 1] ++ (List.range m).map (5 * m - 5 + ·))
      (fun i => i.m == m && i.c == 5 * m - 5 && i.q == 5 && i.rho == 5 && i.n == 3 &&
        i.L == 23 && i.d == 15 && i.W0 == -1 && i.W == 18 * m - 271 &&
        i.alpha == [2,0,3,4,5])
  -- 3. Two-band non-uniqueness pair (recursion-depth.md 4.2)
  check "S1=<39,72,76>U[195,inf)" ([39,72,76] ++ (List.range 39).map (195 + ·))
    (fun i => i.m == 39 && i.c == 195 && i.q == 5 && i.rho == 0 && i.n == 3 &&
      i.L == 19 && i.W0 == 12 && i.alpha == [2,0,3,0,3])
  check "S2=<37,65,70>U[185,inf)" ([37,65,70] ++ (List.range 37).map (185 + ·))
    (fun i => i.m == 37 && i.c == 185 && i.q == 5 && i.rho == 0 && i.n == 3 &&
      i.L == 19 && i.W0 == 7 && i.alpha == [2,0,3,0,4])
  -- 4. W0 - rho strengthened bound fails at <5,7>_24
  check "S=<5,7>U[24,inf)" ([5,7] ++ (List.range 5).map (24 + ·))
    (fun i => i.m == 5 && i.c == 24 && i.q == 5 && i.rho == 1 && i.n == 2 &&
      i.L == 12 && i.d == 5 && i.W0 == 0 && i.W0 - (i.rho : Int) == -1 &&
      i.alpha == [1,0,1,1,1])
  -- 5. Iteration obstruction at q=4: S_m=<m,m+3,m+4>_{3m+3}, T_m=<m>U[3m+3,inf)
  check "S_13=<13,16,17>U[42,inf)" ([13,16,17] ++ (List.range 13).map (42 + ·))
    (fun i => i.m == 13 && i.c == 42 && i.q == 4 && i.rho == 10 && i.n == 3 &&
      i.L == 11 && i.d == 10 && i.W0 == 3 && i.alpha == [0,2,3,4])
  check "T_13=<13>U[42,inf)" ([13] ++ (List.range 13).map (42 + ·))
    (fun i => i.m == 13 && i.c == 42 && i.q == 4 && i.rho == 10 && i.n == 1 &&
      i.L == 4 && i.d == 1 && i.W0 == 10 && i.alpha == [0,0,0,0])
  -- 6. Smallest depth-lowering loss: S=<3,8>_14 -> T=<3,8>_11
  check "S=<3,8>U[14,inf)" ([3,8] ++ (List.range 3).map (14 + ·))
    (fun i => i.m == 3 && i.c == 14 && i.q == 5 && i.rho == 1 && i.n == 2 &&
      i.L == 7 && i.d == 3 && i.W0 == 0)
  check "T=<3,8>U[11,inf)" ([3,8] ++ (List.range 3).map (11 + ·))
    (fun i => i.m == 3 && i.c == 11 && i.q == 4 && i.rho == 1 && i.n == 2 &&
      i.L == 5 && i.d == 2 && i.W0 == 3)
