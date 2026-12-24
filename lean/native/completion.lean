-- Native Lean check of the completion inequality (Key Lemma B), Wilf, and Phi_q over small Kunz vectors.

def listRange (a b : Nat) : List Nat := (List.range (b - a)).map (· + a)

def kvecs : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | r + 1, K => (listRange 1 (K + 1)).flatMap fun x => (kvecs r K).map (x :: ·)

def getK (ks : List Nat) (i : Nat) : Nat :=
  if i = 0 then 0 else (ks[i - 1]?).getD 0

def kunzOK (m : Nat) (ks : List Nat) : Bool :=
  (listRange 1 m).all fun i =>
    (listRange 1 m).all fun j =>
      let s := getK ks i + getK ks j
      if i + j < m then s ≥ getK ks (i + j) else s + 1 ≥ getK ks (i + j - m)

def binom : Nat → Nat → Nat
  | n, 0 => 1
  | n, 1 => n
  | n, 2 => n * (n - 1) / 2
  | n, 3 => n * (n - 1) * (n - 2) / 6
  | n, 4 => n * (n - 1) * (n - 2) * (n - 3) / 24
  | n, 5 => n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120
  | n, k + 1 => binom n k * (n - k) / (k + 1)

def phiSum (q : Nat) : Nat → Nat → Nat
  | r, acc => if r ≥ q then acc else phiSum q (r + 1) (acc + binom 0 0 * 0 + binom (0 + r - 2 + 2) r * 0 + 0)

-- Phi_q(n) as an Int: -C(n,3) - sum_{r=4}^{q-1} C(n+r-2, r)
def phiAux (q : Nat) (n : Nat) : Nat → Nat → Nat
  | r, acc => if r ≥ q then acc else phiAux q n (r + 1) (acc + binom (n + r - 2) r)

def phi (q n : Nat) : Int := -((binom n 3 + phiAux q n 4 0 : Nat) : Int)

structure Stat where
  badB : Nat
  badW : Nat
  badW0 : Nat
  badId : Nat
  cnt : Nat
  cntQ4 : Nat
  minPhiSlack : Int
deriving Repr

def Stat.zero : Stat := ⟨0, 0, 0, 0, 0, 0, 1000000⟩

def analyze (m : Nat) (ks : List Nat) (st : Stat) : Stat :=
  let w (i : Nat) : Nat := i + m * getK ks i
  let wmax := (listRange 0 m).foldl (fun a i => max a (w i)) 0
  let c := wmax - m + 1
  let q := (c + m - 1) / m
  let rho := q * m - c
  let inS (x : Nat) : Bool := x ≥ w (x % m)
  let bound := c + m
  let decomp (x : Nat) : Bool := (listRange 1 x).any fun a => inS a && inS (x - a)
  let prep (x : Nat) : Bool := x > 0 && inS x && !(decomp x)
  let L := 1 + ((listRange 1 c).filter inS).length
  let n := ((listRange 1 c).filter prep).length
  let pq := ((listRange c bound).filter prep).length
  let dq := ((listRange c bound).filter decomp).length
  let e := n + pq
  let W0 : Int := (n * L : Int) - (q * dq : Int) + (rho : Int)
  let W : Int := (e * L : Int) - (c : Int)
  let ph := phi q n
  let rhs := (L : Int) * W0 + ((L : Int) - (q : Int)) * ((c : Int) - (n * L : Int))
  let idOK := rhs = (q : Int) * W
  let cnt := st.cnt + 1
  let cntQ4 := if q ≥ 4 then st.cntQ4 + 1 else st.cntQ4
  let badW := if W < 0 then st.badW + 1 else st.badW
  let badId := if !idOK then st.badId + 1 else st.badId
  let badB := if q ≥ 4 && (n * L < c) then
      let lhs := (L : Int) * ph + ((L : Int) - (q : Int)) * ((c : Int) - (n * L : Int))
      if lhs < 0 then st.badB + 1 else st.badB
    else st.badB
  let badW0 := if q ≥ 4 && W0 < ph then st.badW0 + 1 else st.badW0
  let slack := W0 - ph
  let mp := if q ≥ 4 && slack < st.minPhiSlack then slack else st.minPhiSlack
  ⟨badB, badW, badW0, badId, cnt, cntQ4, mp⟩

def run (m K : Nat) : Stat :=
  let vs := (kvecs (m - 1) K).filter (kunzOK m)
  vs.foldl (fun st ks => analyze m ks st) Stat.zero

def main : IO Unit := do
  let mut tot : Stat := Stat.zero
  for m in [2, 3, 4, 5, 6] do
    let K := if m ≤ 4 then 14 else if m = 5 then 10 else 8
    let st := run m K
    IO.println s!"m={m} K={K} semigroups={st.cnt} q>=4={st.cntQ4} badB={st.badB} badW={st.badW} badW0={st.badW0} badId={st.badId} minPhiSlack={st.minPhiSlack}"
    tot := ⟨tot.badB + st.badB, tot.badW + st.badW, tot.badW0 + st.badW0, tot.badId + st.badId,
            tot.cnt + st.cnt, tot.cntQ4 + st.cntQ4, min tot.minPhiSlack st.minPhiSlack⟩
  IO.println s!"TOTAL {tot.cnt} q>=4={tot.cntQ4} badB={tot.badB} badW={tot.badW} badW0={tot.badW0} badId={tot.badId}"
