import Lean

/-!
# Exact Lean 4 verifier for the dual-certificate format

Independent exact-arithmetic implementation (no Python, no floating point)
of the LP-model construction and dual-feasibility check for the
corrected-depth-5/6 certificate format (free and cell modes).

The model rows are represented implicitly:
* `cap ti`: variables of type `ti` (a contiguous block in the `j`-range);
* `rsum r`: all variables whose type has row-parameter `r`;
* `h (w,r)`: level-prefix rows from the H-recurrence, with at most two
  coefficient components `(rb, cut, coef)` acting on variables with
  row-parameter `rb` and level `j <= cut`.

This mirrors the row order of `verify_certs.py` exactly (needed because the
certificates address rows by index).  All comparisons use arbitrary-precision
`Int`/`Nat`.
-/

namespace CertCheck

open Lean

/-! ## Small integer tables and parsing helpers -/

def buildBinom (N : Nat) : Array (Array Nat) := Id.run do
  let mut rows : Array (Array Nat) := #[]
  let mut row0 := Array.replicate N 0
  row0 := row0.set! 0 1
  rows := rows.push row0
  for n in [1:N] do
    let prev := rows[n-1]!
    let mut row := Array.replicate N 0
    row := row.set! 0 1
    for k in [1:n] do
      row := row.set! k ((prev.getD (k - 1) 0) + prev.getD k 0)
    row := row.set! n 1
    rows := rows.push row
  return rows

@[inline] def bchoose (tab : Array (Array Nat)) (n k : Nat) : Nat :=
  if n < tab.size then
    let row := tab[n]!
    if k < row.size then row[k]! else 0
  else 0

def jget (j : Json) (k : String) : Except String Json := j.getObjVal? k

def jnat (j : Json) (k : String) : Except String Nat := do
  let v ← jget j k
  v.getNat?

def jint (j : Json) (k : String) : Except String Int := do
  let v ← jget j k
  v.getInt?

def jstr (j : Json) (k : String) : Except String String := do
  let v ← jget j k
  match v with
  | .str s => pure s
  | _ => throw s!"field {k} is not a string"

def jarr (j : Json) (k : String) : Except String (Array Json) := do
  let v ← jget j k
  v.getArr?

def parseNatArray (a : Array Json) : Except String (Array Nat) :=
  a.mapM (fun x => x.getNat?)

def parseFrac (s : String) : Except String (Nat × Nat) :=
  match s.splitOn "/" with
  | [a] =>
    match a.toNat? with
    | some n => pure (n, 1)
    | none => throw s!"bad fraction {s}"
  | [a, b] =>
    match a.toNat?, b.toNat? with
    | some n, some d =>
      if d == 0 then throw s!"zero denominator in {s}"
      else
        let g := Nat.gcd n d
        pure (n / g, d / g)
    | _, _ => throw s!"bad fraction {s}"
  | _ => throw s!"bad fraction {s}"

/-! ## Model data -/

structure TypeInfo where
  r : Nat
  lo : Nat
  hi : Nat
  cap : Nat
  deriving Inhabited

structure Cand where
  r : Nat
  cap : Nat
  S : Nat
  c1 : Int
  deriving Inhabited

structure HComp where
  rb : Nat
  cut : Nat
  coef : Int
  deriving Inhabited

inductive RowKind where
  | cap (ti : Nat)
  | rsum (r : Nat)
  | h (comps : Array HComp)
  deriving Inhabited

structure RowMeta where
  kind : RowKind
  ub : Int
  deriving Inhabited

structure CellParams where
  ln : Nat
  ld : Nat
  mn : Nat
  md : Nat
  op : Bool

/-! ## Candidate / type enumeration -/

partial def enumRec (q : Nat) (tab : Array (Array Nat)) (supp : Array (Nat × Nat))
    (r Smax : Nat) (idx rem S : Nat) (cnt : Array Nat) (acc : Array Cand) : Array Cand :=
  if rem == 0 then Id.run do
    let n1 := if supp.size > 0 && supp[0]!.1 == 1 then cnt.getD 0 0 else 0
    let c1 : Int := (n1 : Int) + 1 - (r : Int)
    let mut cap := 1
    for i in [0:supp.size] do
      let k := cnt.getD i 0
      if k > 0 then
        let b := supp[i]!.2
        cap := cap * bchoose tab (b + k - 1) k
    return acc.push { r := r, cap := cap, S := S, c1 := c1 }
  else if idx >= supp.size then acc
  else
    let u := supp[idx]!.1
    if S + rem * u > Smax then acc
    else Id.run do
      let nxt := if idx + 1 < supp.size then supp[idx + 1]!.1 else 1
      let mut acc2 := acc
      let mut k := 0
      while k <= rem do
        let cnt2 := if k > 0 then cnt.set! idx k else cnt
        let S2 := S + u * k
        if S2 + (rem - k) * nxt <= Smax then
          acc2 := enumRec q tab supp r Smax (idx + 1) (rem - k) S2 cnt2 acc2
        k := k + 1
      return acc2

@[inline] def floorMul (ln ld : Nat) (x : Int) : Int :=
  (x * (ln : Int)) / (ld : Int)

@[inline] def ceilDiv (a : Int) (b : Nat) : Int :=
  -((-a) / (b : Int))

def enumTypes (q : Nat) (p : Array Nat) (tab : Array (Array Nat))
    (cell : Option CellParams) : Array TypeInfo := Id.run do
  let mut supp : Array (Nat × Nat) := #[]
  for j in [1:q-1] do
    let bj : Nat := if j == 1 then p.getD 0 0 - 1 else p.getD (j - 1) 0
    if bj > 0 then supp := supp.push (j, bj)
  let mut cands : Array Cand := #[]
  for r in [2:q+1] do
    let Smax := q + r - 1
    let cnt := Array.replicate supp.size 0
    cands := enumRec q tab supp r Smax 0 r 0 cnt cands
  let mut types : Array TypeInfo := #[]
  for c in cands do
    let (loI, hiI) : Int × Int :=
      match cell with
      | none =>
        let loI : Int := max (max (c.r : Int) ((c.S : Int) + min 0 c.c1)) 2
        let hiI : Int := min (q : Int) ((c.S + c.r - 1 : Nat) : Int)
        (loI, hiI)
      | some cp =>
        let fl : Int :=
          if c.c1 >= 0 then floorMul cp.ln cp.ld c.c1
          else floorMul cp.mn cp.md c.c1
        let tmin : Int := (c.S : Int) + fl
        let tmaxAdd : Int :=
          ceilDiv ((c.r : Int) * (cp.ld : Int) - ((c.r - 1 : Nat) : Int) * (cp.ln : Int)) cp.ld - 1
        let tmax : Int := (c.S : Int) + tmaxAdd
        let loI : Int := max (max (c.r : Int) tmin) 2
        let hiI : Int := min (q : Int) tmax
        (loI, hiI)
    if loI <= hiI then
      types := types.push { r := c.r, lo := loI.toNat, hi := hiI.toNat, cap := c.cap }
  return types

/-! ## Row metadata in the exact `verify_certs.py` order -/

def buildRows (q n : Nat) (p : Array Nat) (tab : Array (Array Nat)) (types : Array TypeInfo) :
    Array RowMeta := Id.run do
  let mut rows : Array RowMeta := #[]
  -- cap rows: one per type, in type order
  for ti in [0:types.size] do
    rows := rows.push { kind := .cap ti, ub := (types[ti]!.cap : Int) }
  -- rsum rows: ascending r for r appearing in types
  let mut first := true
  let mut prevr := 0
  for ti in [0:types.size] do
    let r := types[ti]!.r
    if first || r != prevr then
      rows := rows.push { kind := .rsum r, ub := (bchoose tab (n + r - 2) r : Int) }
      prevr := r
      first := false
  -- min lower level per r-block
  let mut minLo := Array.replicate (q + 2) (q + 10)
  for ti in [0:types.size] do
    let t := types[ti]!
    if t.lo < minLo.getD t.r (q + 10) then
      minLo := minLo.set! t.r t.lo
  -- prefix sums of p for h1(w)
  let mut pref := Array.replicate (q + 2) 0
  for i in [0:p.size] do
    pref := pref.set! (i + 1) (pref.getD i 0 + p.getD i 0)
  for w in [1:q+1] do
    let m := min w (q - 2)
    let H1 : Int := (pref.getD m 0 : Int) - 1
    for r in [2:q+1] do
      if r == 2 then
        let cut := min (w + 1) q
        if minLo.getD 2 (q + 10) <= cut then
          rows := rows.push
            { kind := .h #[{ rb := 2, cut := cut, coef := 2 }], ub := (H1 + 1) * H1 }
      else
        let cut1 := min (w + r - 1) q
        let cut2 := min (w + r - 2) q
        let mut comps : Array HComp := #[]
        if minLo.getD r (q + 10) <= cut1 then
          comps := comps.push { rb := r, cut := cut1, coef := (r : Int) }
        if minLo.getD (r - 1) (q + 10) <= cut2 then
          comps := comps.push { rb := r - 1, cut := cut2, coef := -(H1 + (r : Int) - 1) }
        if comps.size > 0 then
          rows := rows.push { kind := .h comps, ub := 0 }
  return rows

/-! ## Arithmetic functions -/

def Kfun (tab : Array (Array Nat)) (q n : Nat) : Int :=
  (n * (n - 1) * (q - 1) : Nat) + bchoose tab (n + q - 2) (q - 1) - (n * n : Nat)

def PhiFun (tab : Array (Array Nat)) (q n : Nat) : Int :=
  (n * n : Int) - (bchoose tab (n + q - 2) (q - 1) : Int)

def Bfun (tab : Array (Array Nat)) (q n : Nat) : Int :=
  Id.run do
    let mut best : Int := 0
    let mut first := true
    for k in [1:q+1] do
      let term : Int := ((q - k : Nat) : Int) *
        ((n * n : Int) - (bchoose tab (n + k - 1) k : Int))
      if first then
        best := term
        first := false
      else if term < best then
        best := term
    return best

/-! ## Dual accumulation and feasibility -/

def accumulate (q : Nat) (T : Nat) (rows : Array RowMeta)
    (weights : Array (Nat × Int)) :
    Except String (Array Int × Array Int × Array Int × Int) := do
  let mut typeSum := Array.replicate T 0
  let mut rSum := Array.replicate (q + 1) 0
  let mut hCut := Array.replicate ((q + 1) * (q + 1)) 0
  let mut dobjNum : Int := 0
  for (ri, w) in weights do
    if ri >= rows.size then
      throw s!"row index out of range: {ri} >= {rows.size}"
    let rm := rows[ri]!
    dobjNum := dobjNum + w * rm.ub
    match rm.kind with
    | .cap ti =>
      typeSum := typeSum.set! ti (typeSum.getD ti 0 + w)
    | .rsum r =>
      rSum := rSum.set! r (rSum.getD r 0 + w)
    | .h comps =>
      for c in comps do
        let idx := c.rb * (q + 1) + c.cut
        hCut := hCut.set! idx (hCut.getD idx 0 + w * c.coef)
  pure (typeSum, rSum, hCut, dobjNum)

def suffixTable (q : Nat) (hCut : Array Int) : Array Int := Id.run do
  let mut suff := Array.replicate ((q + 1) * (q + 1)) 0
  for rb in [0:q+1] do
    let mut s : Int := 0
    let mut j := q
    while j >= 1 do
      s := s + hCut.getD (rb * (q + 1) + j) 0
      suff := suff.set! (rb * (q + 1) + j) s
      j := j - 1
  return suff

def checkFeas (q n : Nat) (types : Array TypeInfo)
    (typeSum rSum suff : Array Int)
    (lhsMul rhsScale rhsExtra : Int) : Except String Unit := do
  for ti in [0:types.size] do
    let t := types[ti]!
    let base := typeSum.getD ti 0 + rSum.getD t.r 0
    for j in [t.lo:t.hi+1] do
      let acc := base + suff.getD (t.r * (q + 1) + j) 0
      let intPart : Int := Int.ofNat (n * (q - j)) - (q : Int)
      if lhsMul * acc > rhsScale * intPart + rhsExtra then
        throw s!"dual infeasible: type {ti} r={t.r} level {j} acc={acc} rhs={rhsScale * intPart + rhsExtra}"
  pure ()

/-! ## Record checking -/

structure RecOut where
  mode : String
  pkey : String
  rows : Nat
  ny : Nat
  lbNum : Int
  lbDen : Nat

def checkRecord (q : Nat) (tab : Array (Array Nat)) (line : String) :
    Except String RecOut := do
  let j ← Json.parse line
  let qrec ← jnat j "q"
  if qrec != q then throw s!"q mismatch {qrec} != {q}"
  let n ← jnat j "n"
  let pa ← jarr j "p"
  let p ← parseNatArray pa
  if p.size != q - 2 then throw s!"p length {p.size} != {q-2}"
  if p.getD 0 0 == 0 then throw "p1 = 0"
  let psum := p.foldl (fun a b => a + b) 0
  if psum != n then throw s!"sum p = {psum} != n = {n}"
  let mode ← jstr j "mode"
  let ya ← jarr j "y"
  let lp : Int := Id.run do
    let mut s := 0
    for i in [0:p.size] do
      s := s + (i : Int) * (p.getD i 0 : Int)
    return s
  let pkey := String.intercalate "," (p.toList.map toString)
  match mode with
  | "free" =>
    let D ← jnat j "D"
    if D == 0 then throw "D = 0"
    let types := enumTypes q p tab none
    let rows := buildRows q n p tab types
    let mut seen := Array.replicate rows.size false
    let mut weights : Array (Nat × Int) := #[]
    for entry in ya do
      let a ← entry.getArr?
      if a.size != 2 then throw "free y entry not pair"
      let ri ← a[0]!.getNat?
      let num ← a[1]!.getInt?
      if ri >= rows.size then throw s!"row index {ri} >= {rows.size}"
      if seen.getD ri false then throw s!"duplicate row index {ri}"
      if num > 0 then throw s!"positive multiplier {num}"
      seen := seen.set! ri true
      weights := weights.push (ri, num)
    let (typeSum, rSum, hCut, dobjNum) ← accumulate q types.size rows weights
    let suff := suffixTable q hCut
    checkFeas q n types typeSum rSum suff 1 (D : Int) 0
    let const := Kfun tab q n - (n : Int) * lp
    let shift := PhiFun tab q n - Bfun tab q n
    let LB_num := const * (D : Int) + dobjNum + shift * (D : Int)
    let LB_den := D
    if LB_num <= -((LB_den : Nat) : Int) then
      throw s!"LB <= -1: {LB_num}/{LB_den}"
    -- stored lb consistency (if present)
    match j.getObjVal? "lb" with
    | .ok lbj =>
      let a ← lbj.getArr?
      if a.size != 2 then throw "lb not pair"
      let la ← a[0]!.getInt?
      let lb ← a[1]!.getNat?
      if la * (LB_den : Int) != LB_num * (lb : Int) then
        throw s!"stored lb mismatch: stored {la}/{lb}, computed {LB_num}/{LB_den}"
    | .error _ => pure ()
    pure { mode := mode, pkey := pkey, rows := rows.size, ny := ya.size,
           lbNum := LB_num, lbDen := LB_den }
  | "cell" =>
    let lamS ← jstr j "lam"
    let muS ← jstr j "mu"
    let (ln, ld) ← parseFrac lamS
    let (mn, md) ← parseFrac muS
    let opN ← jnat j "op"
    let op := opN != 0
    let cp : CellParams := { ln := ln, ld := ld, mn := mn, md := md, op := op }
    let types := enumTypes q p tab (some cp)
    let rows := buildRows q n p tab types
    -- parse y once, compute lcm L
    let mut ys : Array (Nat × Int × Nat) := #[]
    let mut seen := Array.replicate rows.size false
    let mut L : Nat := 1
    for entry in ya do
      let a ← entry.getArr?
      if a.size != 3 then throw "cell y entry not triple"
      let ri ← a[0]!.getNat?
      let num ← a[1]!.getInt?
      let den ← a[2]!.getNat?
      if ri >= rows.size then throw s!"row index {ri} >= {rows.size}"
      if seen.getD ri false then throw s!"duplicate row index {ri}"
      if den == 0 then throw "zero denominator in y"
      if num > 0 then throw s!"positive multiplier {num}"
      seen := seen.set! ri true
      ys := ys.push (ri, num, den)
      let g := Nat.gcd L den
      L := (L / g) * den
    let mut weights : Array (Nat × Int) := #[]
    for (ri, num, den) in ys do
      let w : Int := num * ((L / den : Nat) : Int)
      weights := weights.push (ri, w)
    let (typeSum, rSum, hCut, dobjNum) ← accumulate q types.size rows weights
    let suff := suffixTable q hCut
    let Lint : Int := L
    let lhsMul : Int := (ld : Int)
    let rhsScale : Int := Lint * (ld : Int)
    let rhsExtra : Int := Lint * (ln : Int)
    checkFeas q n types typeSum rSum suff lhsMul rhsScale rhsExtra
    let constInt := Kfun tab q n - (n : Int) * lp
    let extra : Int := if op then (if ln == 0 then (ld : Int) else 1) else 0
    let constNum : Int := constInt * (ld : Int) + (ln : Int) * (n : Int) + extra
    let shift := PhiFun tab q n - Bfun tab q n
    let LB_num : Int := constNum * Lint + dobjNum * (ld : Int)
      + shift * (ld : Int) * Lint
    let LB_den : Nat := ld * L
    if LB_num <= -((LB_den : Nat) : Int) then
      throw s!"LB <= -1: {LB_num}/{LB_den}"
    match j.getObjVal? "lb" with
    | .ok lbj =>
      let a ← lbj.getArr?
      if a.size != 2 then throw "lb not pair"
      let la ← a[0]!.getInt?
      let lb ← a[1]!.getNat?
      if la * (LB_den : Int) != LB_num * (lb : Int) then
        throw s!"stored lb mismatch: stored {la}/{lb}, computed {LB_num}/{LB_den}"
    | .error _ => pure ()
    pure { mode := mode, pkey := pkey, rows := rows.size, ny := ya.size,
           lbNum := LB_num, lbDen := LB_den }
  | _ => throw s!"unknown mode {mode}"

/-! ## Depth-28 v2 certified/open/kept coverage check -/

def pkeyOf (p : Array Nat) : String :=
  String.intercalate "," (p.toList.map toString)

structure Frac where
  n : Nat
  d : Nat
  deriving Inhabited

def fracLt (a b : Frac) : Bool := a.n * b.d < b.n * a.d

def makeBps (q : Nat) : Array Frac := Id.run do
  let mut l : Array Frac := #[]
  for b in [1:q] do
    for a in [0:b+1] do
      if Nat.gcd a b == 1 then
        l := l.push { n := a, d := b }
  let mut sorted : Array Frac := #[]
  for x in l do
    let mut out : Array Frac := #[]
    let mut inserted := false
    for y in sorted do
      if !inserted && fracLt x y then
        out := out.push x
        inserted := true
      out := out.push y
    if !inserted then out := out.push x
    sorted := out
  return sorted

def fracStr (f : Frac) : String := if f.d == 1 then toString f.n else s!"{f.n}/{f.d}"

def makeCellKeys (q : Nat) : Array String := Id.run do
  let B := makeBps q
  let mut out : Array String := #[]
  for i in [0:B.size - 1] do
    let a := B[i]!
    let b := B[i+1]!
    out := out.push s!"{fracStr a}|{fracStr a}|0"
    out := out.push s!"{fracStr a}|{fracStr b}|1"
  return out

def canonFracStr (s : String) : Except String String := do
  let (n, d) ← parseFrac s
  pure (if d == 1 then toString n else s!"{n}/{d}")

structure V2Stat where
  freeCount : Nat := 0
  cells : Array String := #[]

def v2CoverMain (q : Nat) (certfn openfn keptfn : String) : IO Unit := do
  if q != 28 then
    IO.eprintln "v2coverage only implemented for q=28"
    IO.Process.exit 2
  let tab := buildBinom 128
  let expCells := makeCellKeys q
  let mut expCellSet : Std.HashSet String := {}
  for c in expCells do expCellSet := expCellSet.insert c
  let certContent ← IO.FS.readFile certfn
  let mut mp : Std.HashMap String V2Stat := {}
  let mut certKeys : Array String := #[]
  let mut nRec := 0
  let mut nFreeRec := 0
  let mut nCellRec := 0
  let mut bad := 0
  for line in certContent.splitOn "\n" do
    if line.trimAscii.toString.length > 0 then
      match checkRecord q tab line with
      | .error e =>
        bad := bad + 1
        if bad <= 5 then IO.eprintln s!"cert error: {e}"
      | .ok r =>
        nRec := nRec + 1
        if r.mode == "free" then nFreeRec := nFreeRec + 1 else nCellRec := nCellRec + 1
        match Json.parse line with
        | .error _ => bad := bad + 1
        | .ok j =>
          match jarr j "p", jstr j "mode" with
          | .ok pa, .ok mode =>
            match parseNatArray pa with
            | .error _ => bad := bad + 1
            | .ok p =>
              let pk := pkeyOf p
              if !mp.contains pk then certKeys := certKeys.push pk
              let st := mp.getD pk {}
              if mode == "free" then
                mp := mp.insert pk { st with freeCount := st.freeCount + 1 }
              else if mode == "cell" then
                match jstr j "lam", jstr j "mu", jnat j "op" with
                | .ok lam, .ok mu, .ok op =>
                  match canonFracStr lam, canonFracStr mu with
                  | .ok lc, .ok mc =>
                    if op > 1 then bad := bad + 1
                    else
                      let key := s!"{lc}|{mc}|{op}"
                      mp := mp.insert pk { st with cells := st.cells.push key }
                  | _, _ => bad := bad + 1
                | _, _, _ => bad := bad + 1
              else bad := bad + 1
          | _, _ => bad := bad + 1
  let mut nFreeProf := 0
  let mut nCellProf := 0
  let mut covBad := 0
  for pk in certKeys do
    let st := mp.getD pk {}
    if st.freeCount == 1 && st.cells.size == 0 then
      nFreeProf := nFreeProf + 1
    else if st.freeCount == 0 && st.cells.size == expCells.size then
      let mut seen : Std.HashSet String := {}
      let mut ok := true
      for k in st.cells do
        if !expCellSet.contains k then ok := false
        seen := seen.insert k
      if ok && seen.size == expCells.size then nCellProf := nCellProf + 1
      else covBad := covBad + 1
    else covBad := covBad + 1
  -- open list (JSON array of p arrays)
  let openStr ← IO.FS.readFile openfn
  let openJson ← match Json.parse openStr with
    | .ok j => pure j
    | .error e => IO.eprintln s!"open parse error {e}"; IO.Process.exit 2
  let openArr ← match openJson.getArr? with
    | .ok a => pure a
    | .error _ => IO.eprintln "open list is not an array"; IO.Process.exit 2
  let mut openSet : Std.HashSet String := {}
  let mut openKeys : Array String := #[]
  let mut openCount := 0
  let mut openN10 := 0
  let mut openN14 := 0
  let mut openBad := 0
  for el in openArr do
    match el.getArr? with
    | .error _ => openBad := openBad + 1
    | .ok pa =>
      match parseNatArray pa with
      | .error _ => openBad := openBad + 1
      | .ok p =>
        openCount := openCount + 1
        if p.size != q - 2 then openBad := openBad + 1
        if p.getD 0 0 == 0 then openBad := openBad + 1
        let n := p.foldl (· + ·) 0
        if n == 10 then openN10 := openN10 + 1
        else if n == 14 then openN14 := openN14 + 1
        else openBad := openBad + 1
        let pk := pkeyOf p
        if openSet.contains pk then openBad := openBad + 1
        else
          openSet := openSet.insert pk
          openKeys := openKeys.push pk
        if mp.contains pk then openBad := openBad + 1
  -- kept list after margin reduction
  let keptStr ← IO.FS.readFile keptfn
  let mut keptSet : Std.HashSet String := {}
  let mut keptKeys : Array String := #[]
  let mut keptCount := 0
  let mut keptBad := 0
  for line in keptStr.splitOn "\n" do
    if line.trimAscii.toString.length > 0 then
      match Json.parse line with
      | .error _ => keptBad := keptBad + 1
      | .ok j =>
        match jnat j "q", jnat j "n", jarr j "p" with
        | .ok qq, .ok nn, .ok pa =>
          match parseNatArray pa with
          | .error _ => keptBad := keptBad + 1
          | .ok p =>
            keptCount := keptCount + 1
            if qq != q || p.size != q - 2 then keptBad := keptBad + 1
            if p.foldl (· + ·) 0 != nn then keptBad := keptBad + 1
            let pk := pkeyOf p
            if keptSet.contains pk then keptBad := keptBad + 1
            else
              keptSet := keptSet.insert pk
              keptKeys := keptKeys.push pk
        | _, _, _ => keptBad := keptBad + 1
  let mut unionBad := 0
  for pk in certKeys do
    if !keptSet.contains pk then unionBad := unionBad + 1
  for pk in openKeys do
    if !keptSet.contains pk then unionBad := unionBad + 1
  for pk in keptKeys do
    if !mp.contains pk && !openSet.contains pk then unionBad := unionBad + 1
  IO.println s!"v2_records={nRec} free_records={nFreeRec} cell_records={nCellRec} certified_free_profiles={nFreeProf} certified_cell_profiles={nCellProf} certified_profiles={certKeys.size} open={openCount} open_n10={openN10} open_n14={openN14} kept={keptCount}"
  IO.println s!"exp_cells={expCells.size} bad={bad} cov_bad={covBad} open_bad={openBad} kept_bad={keptBad} union_bad={unionBad}"
  if nRec != 4092 || nFreeRec != 2252 || nCellRec != 1840
      || nFreeProf != 2252 || nCellProf != 4 || certKeys.size != 2256
      || expCells.size != 460 || openCount != 395 || openN10 != 75 || openN14 != 320
      || keptCount != 2651 || bad != 0 || covBad != 0 || openBad != 0
      || keptBad != 0 || unionBad != 0 then
    IO.eprintln "V2 COVERAGE CHECK FAILED"
    IO.Process.exit 1
  IO.println "LEAN V2 COVERAGE CHECK PASSED"

/-! ## CLI -/

def ratLess (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool :=
  a * (d : Int) < c * (b : Int)

def certMain (args : List String) : IO Unit := do
  match args with
  | ["v2coverage", qS, certfn, openfn, keptfn] =>
    let some q := qS.toNat? | IO.eprintln "bad q"; IO.Process.exit 2
    v2CoverMain q certfn openfn keptfn
  | [qS, fn] =>
    let some q := qS.toNat? | IO.eprintln "bad q"; IO.Process.exit 2
    let tab := buildBinom 128
    let content ← IO.FS.readFile fn
    let lines := content.splitOn "\n"
    let mut nrec := 0
    let mut nfree := 0
    let mut ncell := 0
    let mut maxRows := 0
    let mut maxNY := 0
    let mut minNum : Int := 0
    let mut minDen : Nat := 1
    let mut haveMin := false
    let mut profiles : Std.HashSet String := {}
    let mut bad := 0
    for line in lines do
      if line.trimAscii.toString.length > 0 then
        match checkRecord q tab line with
        | .ok r =>
          nrec := nrec + 1
          if r.mode == "free" then nfree := nfree + 1 else ncell := ncell + 1
          if r.rows > maxRows then maxRows := r.rows
          if r.ny > maxNY then maxNY := r.ny
          profiles := profiles.insert r.pkey
          if !haveMin || ratLess r.lbNum r.lbDen minNum minDen then
            minNum := r.lbNum; minDen := r.lbDen; haveMin := true
        | .error e =>
          bad := bad + 1
          if bad <= 5 then IO.eprintln s!"ERROR: {e}"
    IO.println s!"records={nrec} free={nfree} cell={ncell} distinct_profiles={profiles.size} bad={bad}"
    IO.println s!"maxRows={maxRows} maxNY={maxNY}"
    IO.println s!"minLB_num={minNum} minLB_den={minDen}"
    if bad > 0 then IO.Process.exit 1
  | _ =>
    IO.eprintln "usage: certcheck <q> <certfile.jsonl>"
    IO.Process.exit 2

end CertCheck

def main (args : List String) : IO Unit := CertCheck.certMain args
