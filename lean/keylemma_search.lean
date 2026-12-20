-- Corrected Key Lemma search: all concentrated semigroups S = <{m} u {m+b : b in B}> u [c, inf),
-- with c = q m - rho, c - 1 not generated, B subset [1, m - rho). Exhaustive over subsets B for m <= M.

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => if n < k + 1 then 0 else binom n k * (n - k) / (k + 1)

def phiSum (q n : Nat) : Nat := Id.run do
  let mut acc := 0
  for t in [:q] do
    let r := t + 4
    if r < q then
      acc := acc + binom (n + r - 2) r
  return acc

def phi (q n : Nat) : Int := -((binom n 3 + phiSum q n : Nat) : Int)

def apery (m : Nat) (gens : Array Nat) : Array Nat :=
  Id.run do
    let mut dist : Array Nat := (List.replicate m (1000000000 : Nat)).toArray
    dist := dist.set! 0 0
    let mut vis : Array Bool := (List.replicate m false).toArray
    for _ in [:m] do
      let mut u := 0
      let mut best := 1000000000
      for i in [:m] do
        let di := dist.getD i 0
        if !(vis.getD i false) && di < best then
          best := di; u := i
      vis := vis.set! u true
      for g in gens do
        let v := (u + g) % m
        let cand := best + g
        if cand < dist.getD v 0 then
          dist := dist.set! v cand
    return dist

structure Stat where
  cfgs : Nat := 0
  bad : Nat := 0
  eq : Nat := 0
  badId : Nat := 0
  minSlack : Int := 1000000000000000000
  eqList : List (Nat × Nat × Nat × Nat × Nat) := []
  eqBig : List (Nat × Nat × Nat × Nat × Nat) := []
  argList : List (Nat × Nat × Nat × Nat × Nat) := []
deriving Repr

def analyzeGap (m : Nat) (gens : Array Nat) (distT : Array Nat) (c : Nat) (st : Stat) : Stat :=
  Id.run do
    let q := (c + m - 1) / m
    if q < 4 then
      return st
    let rho := q * m - c
    -- concentrated check: every generator g < c satisfies g < 2m - rho
    let conc := gens.all fun g => g = m || g ≥ c || g < 2 * m - rho
    if !conc then
      return st
    -- Apéry set of S = T u [c, inf)
    let cm := c % m
    let w (r : Nat) : Nat :=
      let d := (r + m - cm) % m
      let ray := c + d
      if distT.getD r 0 < ray then distT.getD r 0 else ray
    let n := 1 + (gens.filter fun g => g > m && g < c).size
    let mut L := 0
    for r in [:m] do
      let wr := w r
      if wr < c then
        L := L + (c - 1 - wr) / m + 1
    let mut dq := 0
    for t in [:m] do
      let x := c + t
      let dec := gens.any fun g => g < x && (x - g) ≥ w ((x - g) % m)
      if dec then
        dq := dq + 1
    let pq := m - dq
    let W0 : Int := (n * L : Int) - (q * dq : Int) + (rho : Int)
    let W : Int := ((n + pq) * L : Int) - (c : Int)
    let idOK := W = W0 + (pq : Int) * ((L : Int) - (q : Int))
    let ph := phi q n
    let slack := W0 - (rho : Int) - ph
    let st := { st with cfgs := st.cfgs + 1 }
    let st := if !idOK then { st with badId := st.badId + 1 } else st
    if slack < 0 then
      return { st with bad := st.bad + 1, minSlack := min st.minSlack slack }
    if slack = 0 then
      let eqList := if st.eqList.length < 40 then st.eqList ++ [(m, q, rho, n, L)] else st.eqList
      let eqBig := if n ≥ 3 && st.eqBig.length < 4000 then st.eqBig ++ [(m, q, rho, n, L)] else st.eqBig
      return { st with eq := st.eq + 1, eqList := eqList, eqBig := eqBig, minSlack := min st.minSlack 0 }
    let argList := if slack ≤ 1 && st.argList.length < 12 then st.argList ++ [(m, q, rho, n, L)] else st.argList
    let st := { st with argList := argList }
    return { st with minSlack := min st.minSlack slack }

def runM (m : Nat) : Stat :=
  Id.run do
    let bits := m - 1
    let tot := 1 <<< bits
    let mut st : Stat := {}
    for mask in [:tot] do
      let mut gens : Array Nat := #[m]
      for b in [:bits] do
        if (mask >>> b) % 2 = 1 then
          gens := gens.push (m + b + 1)
      let distT := apery m gens
      if distT.any (fun d => d ≥ 1000000000) then
        continue
      let maxd := distT.foldl (fun a x => max a x) 0
      let fmax := maxd - m  -- Frobenius number of T
      -- candidate c = gap + 1 for gaps x ∈ [m, fmax]
      for t in [:fmax + 1 - m] do
        let x := m + t       -- c - 1
        if x < distT.getD (x % m) 0 then
          st := analyzeGap m gens distT (x + 1) st
    return st

def mergeStat (a b : Stat) : Stat :=
  { cfgs := a.cfgs + b.cfgs, bad := a.bad + b.bad, eq := a.eq + b.eq, badId := a.badId + b.badId,
    minSlack := min a.minSlack b.minSlack, eqList := a.eqList ++ b.eqList, eqBig := a.eqBig ++ b.eqBig, argList := a.argList ++ b.argList }

def bump (q n : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [(q, n, 1)]
  | (a, b, c) :: rest =>
      if a = q && b = n then (a, b, c + 1) :: rest else (a, b, c) :: bump q n rest

def main (args : List String) : IO Unit := do
  let M := (args.headD "14").toNat!
  let mut tot : Stat := {}
  for m in List.range (M - 1) do
    let m := m + 2
    let st := runM m
    IO.println s!"m={m} cfgs={st.cfgs} bad={st.bad} eq={st.eq} badId={st.badId} minSlack={st.minSlack} eqN={st.eqList.length} arg={st.argList.take 3}"
    tot := mergeStat tot st
  IO.println s!"TOTAL cfgs={tot.cfgs} bad={tot.bad} eq={tot.eq} badId={tot.badId} minSlack={tot.minSlack}"
  let mut byQN : List (Nat × Nat × Nat) := []
  for t in tot.eqBig do
    let (_, q, _, n, _) := t
    byQN := bump q n byQN
  IO.println s!"EQn>=3 by (q,n): {byQN}"
  IO.println s!"EQn>=3 sample: {tot.eqBig.take 15}"
