import Lean

/-! # Exact Lean 4 package-coverage / margin verification for depth 27

Independently (no Python, exact `Nat`/`Int`/`Rat`) checks:
* the q=27 cap-table table -> expected residual profile set (4048 profiles);
* residual certificate profile/cell coverage: every expected profile is
  either certified (single free record, or exactly the 424 fine Farey cells)
  or margin-covered with exact `margin_J(27,n,Jmax) >= 0`;
* 1956 margin-covered profiles, 12 distinct (n,Jmax) cells, exact min margin;
* boundary coverage: 51 profiles x 4 coarse cells = 204 records.
-/

namespace PkgCheck

open Lean

/-! ## Binomial + parsing helpers -/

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

def fracCanon (n d : Nat) : String :=
  if d == 1 then toString n else s!"{n}/{d}"

def canonFromStr (s : String) : Except String String := do
  let (n, d) ← parseFrac s
  pure (fracCanon n d)

def pkeyOf (p : Array Nat) : String :=
  String.intercalate "," (p.toList.map toString)

/-! ## Exact margin arithmetic (port of chain_cap.py/margin.py) -/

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

def Delta (tab : Array (Array Nat)) (q n : Nat) : Int :=
  PhiFun tab q n - Bfun tab q n

def Slack (tab : Array (Array Nat)) (q n : Nat) : Int :=
  Delta tab q n - Delta tab (q - 1) n

def constTerm (tab : Array (Array Nat)) (q n : Nat) : Int :=
  -(((n - 1) * n : Nat) : Int) - (bchoose tab (n + q - 3) (q - 1) : Int)

def Br (tab : Array (Array Nat)) (n r : Nat) : Nat :=
  bchoose tab (n + r - 2) r

def ratOfInt (z : Int) : Rat := Rat.divInt z 1

structure ChainCell where
  gamma : Int
  cap : Rat
  deriving Inhabited

def chainCells (tab : Array (Array Nat)) (q n J : Nat) : Array ChainCell := Id.run do
  let mut out : Array ChainCell := #[]
  for r in [2:q+1] do
    let W := q + 1 - r
    let Brr : Int := (Br tab n r : Int)
    -- b cell
    let Pwb := if W < J then n - 1 else n
    let capb := Rat.divInt (bchoose tab (Pwb + r - 2) r : Int) (Brr)
    out := out.push { gamma := (q : Int) * Brr, cap := capb }
    -- a cell (skipped only when r == q)
    if r != q then
      let Wa := W - 1
      let Pwa := if Wa < J then n - 1 else n
      let capa := Rat.divInt (bchoose tab (Pwa + r - 2) r : Int) (Brr)
      out := out.push { gamma := -(((q + n - 1 : Nat) : Int)) * Brr, cap := capa }
  return out

def insertDesc (x : Rat) (l : List Rat) : List Rat :=
  match l with
  | [] => [x]
  | y :: ys =>
    if Rat.blt y x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Rat → List Rat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def dedup (l : List Rat) : List Rat :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def CHlayer (tab : Array (Array Nat)) (q n J : Nat) : Rat := Id.run do
  let cells := chainCells tab q n J
  let L := cells.size
  let mut S : Array Int := Array.replicate (L + 1) 0
  for i in [0:L] do
    S := S.set! (i + 1) (S.getD i 0 + cells[i]!.gamma)
  let mut m : Array Rat := Array.replicate L 0
  let mut cur : Rat := cells[0]!.cap
  for i in [0:L] do
    let c := cells[i]!.cap
    if Rat.blt c cur then cur := c
    m := m.set! i cur
  let mList := (List.range L).map (fun i => m.getD i 0)
  let bps := (sortDesc (dedup mList)) ++ [0]
  let mut tot : Rat := 0
  for idx in [0:bps.length - 1] do
    let hi := bps[idx]!
    let lo := bps[idx + 1]!
    -- K = max k in 1..L with m[k-1] >= hi
    let mut K := 0
    for k in [1:L+1] do
      if !Rat.blt (m.getD (k - 1) 0) hi then
        K := k
    let mut best : Int := 0
    for k in [1:K+1] do
      if S.getD k 0 > best then best := S.getD k 0
    let diff := Rat.sub hi lo
    tot := Rat.add tot (Rat.mul (ratOfInt best) diff)
  return Rat.add (ratOfInt (constTerm tab q n)) tot

def marginJ (tab : Array (Array Nat)) (q n Jp : Nat) : Rat := Id.run do
  let mut tot : Rat := 0
  for i in [Jp + 2 : q + 1] do
    let s := ratOfInt (Slack tab i n)
    let ch := CHlayer tab i n Jp
    tot := Rat.add tot (Rat.sub s ch)
  return tot

partial def compsFixed (total len : Nat) (p1min : Bool) : Array (Array Nat) := Id.run do
  let mut out : Array (Array Nat) := #[]
  if len == 1 then
    return #[#[total]]
  if !p1min then
    for v in [0:total+1] do
      for tail in compsFixed (total - v) (len - 1) false do
        out := out.push (#[v] ++ tail)
    return out
  else
    for p1 in [1:total+1] do
      for tail in compsFixed (total - p1) (len - 1) false do
        out := out.push (#[p1] ++ tail)
    return out

def layerCake (cells : Array ChainCell) : Rat := Id.run do
  let L := cells.size
  let mut S : Array Int := Array.replicate (L + 1) 0
  for i in [0:L] do
    S := S.set! (i + 1) (S.getD i 0 + cells[i]!.gamma)
  let mut m : Array Rat := Array.replicate L 0
  let mut cur : Rat := cells[0]!.cap
  for i in [0:L] do
    let c := cells[i]!.cap
    if Rat.blt c cur then cur := c
    m := m.set! i cur
  let mList := (List.range L).map (fun i => m.getD i 0)
  let bps := (sortDesc (dedup mList)) ++ [0]
  let mut tot : Rat := 0
  for idx in [0:bps.length - 1] do
    let hi := bps[idx]!
    let lo := bps[idx + 1]!
    let mut K := 0
    for k in [1:L+1] do
      if !Rat.blt (m.getD (k - 1) 0) hi then K := k
    let mut best : Int := 0
    for k in [1:K+1] do
      if S.getD k 0 > best then best := S.getD k 0
    let diff := Rat.sub hi lo
    tot := Rat.add tot (Rat.mul (ratOfInt best) diff)
  return tot

def chainCellsProfile (tab : Array (Array Nat)) (q n : Nat) (p : Array Nat) (P : Array Nat) :
    Array ChainCell := Id.run do
  let mut cells : Array ChainCell := #[]
  for r in [2:q+1] do
    let W := q + 1 - r
    let Brr : Int := (Br tab n r : Int)
    for wc in [(W, true), (W - 1, false)] do
      let (w, isB) := wc
      if isB || r != q then
        let Pw : Nat := if w < P.size then P.getD w 0 else n
        let cap := Rat.divInt (bchoose tab (Pw + r - 2) r : Int) Brr
        let gamma : Int := if isB then (q : Int) * Brr
          else -(((q + n - 1 : Nat) : Int)) * Brr
        cells := cells.push { gamma := gamma, cap := cap }
  return cells

def CHprofile (tab : Array (Array Nat)) (i : Nat) (p : Array Nat) : Rat := Id.run do
  let n := p.foldl (· + ·) 0
  let mut P : Array Nat := Array.replicate (i + 2) 0
  for j in [1:i+1] do
    let val := if j - 1 < p.size then p.getD (j - 1) 0 else 0
    P := P.set! j (P.getD (j - 1) 0 + val)
  let cells := chainCellsProfile tab i n p P
  return Rat.add (ratOfInt (constTerm tab i n)) (layerCake cells)

def marginProfile (tab : Array (Array Nat)) (q : Nat) (p : Array Nat) : Rat := Id.run do
  let n := p.foldl (· + ·) 0
  let mut Jp := 0
  for j in [1:p.size+1] do
    if p.getD (j - 1) 0 > 0 then Jp := j
  let mut tot : Rat := 0
  for i in [Jp + 2 : q + 1] do
    let s := ratOfInt (Slack tab i n)
    let ch := CHprofile tab i p
    tot := Rat.add tot (Rat.sub s ch)
  return tot

def JminOf (tab : Array (Array Nat)) (q n : Nat) : Nat := Id.run do
  let sl := Slack tab q n
  for J in [2:q] do
    if !Rat.blt (ratOfInt sl) (CHlayer tab q n J) then
      -- CHlayer <= Slack  <=> not (Slack < CHlayer)
      return J
  return 0

def residualProfiles (q n Jm : Nat) : Array (Array Nat) := Id.run do
  let mut out : Array (Array Nat) := #[]
  if Jm <= 2 then return out
  let L := Jm - 1
  for c in compsFixed n L true do
    if c.getD 0 0 != n then
      let padded := c ++ Array.replicate (q - 2 - L) 0
      out := out.push padded
  return out

/-! ## Residual profile enumeration from the cap table -/

def loadCapQ (fn : String) (q : Nat) : IO (Std.HashMap Nat Nat) := do
  let content ← IO.FS.readFile fn
  let mut mp : Std.HashMap Nat Nat := {}
  for line in content.splitOn "\n" do
    if line.trimAscii.toString.length > 0 then
      match Json.parse line with
      | .ok j =>
        match jnat j "q", jnat j "n", jnat j "J" with
        | .ok qq, .ok nn, .ok JJ => if qq == q then mp := mp.insert nn JJ
        | _, _, _ => pure ()
      | .error _ => pure ()
  return mp

def expectedResidual (q : Nat) (capq : Std.HashMap Nat Nat) : Array (Array Nat) := Id.run do
  let mut out : Array (Array Nat) := #[]
  for n in [3:q-1] do
    let J := capq.getD n 0
    if J > 2 then
      let L := J - 1
      for c in compsFixed n L true do
        if c.getD 0 0 != n then
          let padded := c ++ Array.replicate (q - 2 - L) 0
          out := out.push padded
  return out

/-! ## Farey cells -/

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

def makeCellsStr (q : Nat) : Array String := Id.run do
  let B := makeBps q
  let mut out : Array String := #[]
  for i in [0:B.size - 1] do
    let a := B[i]!
    let b := B[i+1]!
    out := out.push s!"{fracStr a}|{fracStr a}|0"
    out := out.push s!"{fracStr a}|{fracStr b}|1"
  return out

/-! ## Residual certificate coverage scan -/

structure ProfStat where
  freeCount : Nat := 0
  cells : Array String := #[]

def fracRat (f : Frac) : Rat := Rat.divInt (f.n : Int) (f.d : Int)

def makeFracCells (q : Nat) : Array (Frac × Frac × Bool) := Id.run do
  let B := makeBps q
  let mut out : Array (Frac × Frac × Bool) := #[]
  for i in [0:B.size - 1] do
    let a := B[i]!
    let b := B[i+1]!
    out := out.push (a, a, false)
    out := out.push (a, b, true)
  return out

def floorFracMul (ln ld : Nat) (x : Int) : Int :=
  (x * (ln : Int)) / (ld : Int)

def ceilDivI (a : Int) (b : Nat) : Int :=
  -((-a) / (b : Int))

def tminCoarse (c1 : Int) (lam mu : Frac) : Int :=
  if c1 >= 0 then floorFracMul lam.n lam.d c1
  else floorFracMul mu.n mu.d c1

def tmaxAddCoarse (r : Nat) (lam : Frac) : Int :=
  ceilDivI ((r : Int) * (lam.d : Int) - ((r - 1 : Nat) : Int) * (lam.n : Int)) lam.d - 1

def coarseOf (lam mu : Frac) (op : Bool) : Frac × Frac × Bool :=
  if !op && lam.n == 0 then ({ n := 0, d := 1 }, { n := 0, d := 1 }, false)
  else if !op && lam.n == 1 && lam.d == 2 then
    ({ n := 1, d := 2 }, { n := 1, d := 2 }, false)
  else if !Rat.blt (fracRat lam) (Rat.divInt 1 2) then
    ({ n := 1, d := 2 }, { n := 1, d := 1 }, true)
  else
    ({ n := 0, d := 1 }, { n := 1, d := 2 }, true)

def extraOf (lam : Frac) (op : Bool) : Rat :=
  if op then (if lam.n == 0 then (1 : Rat) else Rat.divInt 1 (lam.d : Int))
  else 0

structure PkgResult where
  total := 0
  nFree := 0
  nCell := 0
  nMargin := 0
  bad := 0
  marginCells := 0
  minMarginNum : Int := 0
  minMarginDen : Nat := 1
  bdTotal := 0
  bdProfiles := 0
  coarseCells := 0
  coarseOk := true

def getRatPair (j : Json) (k : String) : Except String Rat := do
  let a ← jarr j k
  if a.size != 2 then throw s!"{k} not pair"
  let n ← a[0]!.getInt?
  let d ← a[1]!.getNat?
  if d == 0 then throw s!"{k} zero den"
  pure (Rat.divInt n (d : Int))

def q28Main (q : Nat) (sumfn : String) (keptfn : String) : IO Unit := do
  let tab := buildBinom 128
  -- read summary JSON
  let sumStr ← IO.FS.readFile sumfn
  let sumJson ← match Json.parse sumStr with
    | .ok j => pure j
    | .error e => IO.eprintln s!"summary parse error {e}"; IO.Process.exit 2
  let mut bad := 0
  let mut grandTotal := 0
  let mut grandKept := 0
  let mut expectedKept : Std.HashMap String (Nat × Nat × Rat × Rat) := {}
  let mut minM1 : Rat := 0
  let mut maxM2 : Rat := 0
  let mut haveM1 := false
  let mut haveM2 := false
  -- iterate n=3..q-2 (n is the profile size)
  for nn in [3:q-1] do
    let Jm := JminOf tab q nn
    if Jm > 2 then
      let rp := residualProfiles q nn Jm
      let mut tot := 0
      let mut covJ := 0
      let mut covP := 0
      let mut kept := 0
      for p in rp do
        tot := tot + 1
        let mut Jp := 0
        for j in [1:p.size+1] do
          if p.getD (j-1) 0 > 0 then Jp := j
        let m1 := marginJ tab q nn Jp
        if !Rat.blt m1 0 then
          covJ := covJ + 1
        else
          let m2 := marginProfile tab q p
          if !Rat.blt m2 0 then
            covP := covP + 1
          else
            kept := kept + 1
            let pk := pkeyOf p
            expectedKept := expectedKept.insert pk (nn, Jp, m1, m2)
            if !haveM1 || Rat.blt m1 minM1 then minM1 := m1; haveM1 := true
            if !haveM2 || Rat.blt maxM2 m2 then maxM2 := m2; haveM2 := true
      grandTotal := grandTotal + tot
      grandKept := grandKept + kept
      -- compare with summary entry
      match sumJson.getObjVal? "summary" with
      | .ok sj =>
        match sj.getObjVal? (toString nn) with
        | .ok entry =>
          match jnat entry "Jmin", jnat entry "total", jnat entry "covJ", jnat entry "covP", jnat entry "kept" with
          | .ok sJ, .ok sTot, .ok sCJ, .ok sCP, .ok sK =>
            if sJ != Jm || sTot != tot || sCJ != covJ || sCP != covP || sK != kept then
              bad := bad + 1
              IO.eprintln s!"summary mismatch n={nn}: lean J={Jm} tot={tot} cJ={covJ} cP={covP} kept={kept} vs summary J={sJ} tot={sTot} cJ={sCJ} cP={sCP} kept={sK}"
          | _, _, _, _, _ => bad := bad + 1
        | .error _ =>
          bad := bad + 1
          IO.eprintln s!"missing summary entry n={nn}"
      | .error _ => bad := bad + 1
    else
      -- summary should not have a positive entry for this n
      match sumJson.getObjVal? "summary" with
      | .ok sj =>
        match sj.getObjVal? (toString nn) with
        | .ok _ => IO.eprintln s!"unexpected summary entry for n={nn} Jmin={Jm}"
        | .error _ => pure ()
      | .error _ => pure ()
  -- parse kept file and cross-check against expected kept set
  let keptStr ← IO.FS.readFile keptfn
  let mut nKeptRec := 0
  let mut badKept := 0
  let mut seenPk : Std.HashSet String := {}
  for line in keptStr.splitOn "\n" do
    if line.trimAscii.toString.length > 0 then
      match Json.parse line with
      | .error _ => badKept := badKept + 1
      | .ok j =>
        match jnat j "q", jnat j "n", jarr j "p", jnat j "Jmax", jnat j "Jmin" with
        | .ok qq, .ok nn, .ok pa, .ok jm, .ok ji =>
          match parseNatArray pa with
          | .ok p =>
            nKeptRec := nKeptRec + 1
            let pk := pkeyOf p
            if seenPk.contains pk then badKept := badKept + 1
            seenPk := seenPk.insert pk
            if !expectedKept.contains pk then
              badKept := badKept + 1
            else
              let (en, eJp, em1, em2) := expectedKept.getD pk (0,0,0,0)
              let mut Jp := 0
              for jj in [1:p.size+1] do
                if p.getD (jj-1) 0 > 0 then Jp := jj
              if nn != en || jm != Jp || ji != JminOf tab q nn || Jp != eJp then
                badKept := badKept + 1
              -- compare stored margins
              let okm := match getRatPair j "margin_J", getRatPair j "margin_profile" with
                | .ok r1, .ok r2 => r1 == em1 && r2 == em2
                | _, _ => false
              if !okm then badKept := badKept + 1
          | .error _ => badKept := badKept + 1
        | _, _, _, _, _ => badKept := badKept + 1
  match sumJson.getObjVal? "kept_total" with
  | .ok kj =>
    match kj.getNat? with
    | .ok kk => if kk != grandKept then bad := bad + 1
    | .error _ => bad := bad + 1
  | .error _ => bad := bad + 1
  IO.println s!"q28_total={grandTotal} expected_kept={grandKept} expected_kept_cells={expectedKept.size} kept_records={nKeptRec} bad={bad + badKept}"
  IO.println s!"q28_min_margin_J_num={minM1.num} q28_min_margin_J_den={minM1.den} q28_max_margin_profile_num={maxM2.num} q28_max_margin_profile_den={maxM2.den}"
  if bad != 0 || badKept != 0 || grandTotal != 4984 || grandKept != 2651 || nKeptRec != 2651 then
    IO.eprintln "Q28 MARGIN CHECK FAILED"
    IO.Process.exit 1
  IO.println "LEAN Q28 MARGIN REDUCTION CHECK PASSED"

def pkg27Dispatch (args : List String) : IO Unit := do
  match args with
  | [qS, capfn, resfn, bdfn] =>
    let some q := qS.toNat? | IO.eprintln "bad q"; IO.Process.exit 2
    let tab := buildBinom 128
    let capq ← loadCapQ capfn q
    let expected := expectedResidual q capq
    let mut expectedSet : Std.HashSet String := {}
    for p in expected do expectedSet := expectedSet.insert (pkeyOf p)
    let expCells := makeCellsStr q
    let mut expCellSet : Std.HashSet String := {}
    for c in expCells do expCellSet := expCellSet.insert c
    -- parse residual certificates
    let content ← IO.FS.readFile resfn
    let mut mp : Std.HashMap String ProfStat := {}
    let mut total := 0
    let mut extra := 0
    let mut parseBad := 0
    for line in content.splitOn "\n" do
      if line.trimAscii.toString.length > 0 then
        match Json.parse line with
        | .error _ => parseBad := parseBad + 1
        | .ok j =>
          match jnat j "q", jnat j "n", jarr j "p", jstr j "mode" with
          | .ok qq, .ok nn, .ok pa, .ok mode =>
            match parseNatArray pa with
            | .error _ => parseBad := parseBad + 1
            | .ok p =>
              total := total + 1
              let pk := pkeyOf p
              if !expectedSet.contains pk then extra := extra + 1
              let st := mp.getD pk {}
              if mode == "free" then
                mp := mp.insert pk { st with freeCount := st.freeCount + 1 }
              else if mode == "cell" then
                match jstr j "lam", jstr j "mu", jnat j "op" with
                | .ok lam, .ok mu, .ok op =>
                  match canonFromStr lam, canonFromStr mu with
                  | .ok lc, .ok mc =>
                    let key := s!"{lc}|{mc}|{op}"
                    mp := mp.insert pk { st with cells := st.cells.push key }
                  | _, _ => parseBad := parseBad + 1
                | _, _, _ => parseBad := parseBad + 1
              else parseBad := parseBad + 1
          | _, _, _, _ => parseBad := parseBad + 1
    -- coverage
    let mut nFree := 0
    let mut nCell := 0
    let mut nMargin := 0
    let mut bad := 0
    let mut marginCellsMap : Std.HashMap String Rat := {}
    let mut minMargin : Rat := 0
    let mut haveMin := false
    for p in expected do
      let pk := pkeyOf p
      if mp.contains pk then
        let st := mp.getD pk {}
        if st.freeCount == 1 && st.cells.size == 0 then
          nFree := nFree + 1
        else if st.freeCount == 0 && st.cells.size == expCells.size then
          let mut seenSet : Std.HashSet String := {}
          let mut ok := true
          for k in st.cells do
            if !expCellSet.contains k then ok := false
            seenSet := seenSet.insert k
          if ok && seenSet.size == expCells.size then nCell := nCell + 1
          else
            bad := bad + 1
            if bad <= 5 then IO.eprintln s!"bad cell coverage profile {pk}"
        else
          bad := bad + 1
          if bad <= 5 then IO.eprintln s!"bad mode coverage profile {pk} free={st.freeCount} cells={st.cells.size}"
      else
        let n := p.foldl (· + ·) 0
        let mut Jp := 0
        for j in [1:p.size+1] do
          if p.getD (j - 1) 0 > 0 then Jp := j
        let m := marginJ tab q n Jp
        if Rat.blt m 0 then
          bad := bad + 1
          if bad <= 5 then IO.eprintln s!"negative margin n={n} Jp={Jp}"
        else
          nMargin := nMargin + 1
          if !haveMin || Rat.blt m minMargin then
            minMargin := m
            haveMin := true
        marginCellsMap := marginCellsMap.insert s!"{n},{Jp}" m
    -- boundary
    let mut bexp : Array (Array Nat) := #[]
    for nn in [q-1:q+1] do
      for p2 in [1:nn] do
        let p := #[nn - p2, p2] ++ Array.replicate (q - 4) 0
        bexp := bexp.push p
    let mut bdSet : Std.HashSet String := {}
    for p in bexp do bdSet := bdSet.insert (pkeyOf p)
    let coarseList := #["0|0|0", "0|1/2|1", "1/2|1/2|0", "1/2|1|1"]
    let mut coarseSet : Std.HashSet String := {}
    for c in coarseList do coarseSet := coarseSet.insert c
    let bdContent ← IO.FS.readFile bdfn
    let mut bdMap : Std.HashMap String (Array String) := {}
    let mut bdTotal := 0
    let mut bdExtra := 0
    for line in bdContent.splitOn "\n" do
      if line.trimAscii.toString.length > 0 then
        match Json.parse line with
        | .error _ => parseBad := parseBad + 1
        | .ok j =>
          match jarr j "p", jstr j "mode" with
          | .ok pa, .ok mode =>
            match parseNatArray pa with
            | .ok p =>
              bdTotal := bdTotal + 1
              let pk := pkeyOf p
              if !bdSet.contains pk then bdExtra := bdExtra + 1
              if mode == "cell" then
                match jstr j "lam", jstr j "mu", jnat j "op" with
                | .ok lam, .ok mu, .ok op =>
                  match canonFromStr lam, canonFromStr mu with
                  | .ok lc, .ok mc =>
                    let key := s!"{lc}|{mc}|{op}"
                    let cur := bdMap.getD pk #[]
                    bdMap := bdMap.insert pk (cur.push key)
                  | _, _ => parseBad := parseBad + 1
                | _, _, _ => parseBad := parseBad + 1
              else parseBad := parseBad + 1
            | .error _ => parseBad := parseBad + 1
          | _, _ => parseBad := parseBad + 1
    let mut bdProfiles := 0
    let mut bdBad := bdExtra
    for p in bexp do
      let pk := pkeyOf p
      if bdMap.contains pk then
        let arr := bdMap.getD pk #[]
        let mut seen : Std.HashSet String := {}
        let mut ok := arr.size == 4
        for k in arr do
          if !coarseSet.contains k then ok := false
          seen := seen.insert k
        if seen.size != 4 then ok := false
        if ok then bdProfiles := bdProfiles + 1 else bdBad := bdBad + 1
      else bdBad := bdBad + 1
    -- coarse containment check over all fine Farey cells
    let fineCells := makeFracCells q
    let mut coarseOk := true
    for (fl, fm, fo) in fineCells do
      let (cl, cm, co) := coarseOf fl fm fo
      for r in [2:q+1] do
        let mut c1 : Int := 1 - (r : Int)
        while c1 <= 1 do
          if tminCoarse c1 cl cm > tminCoarse c1 fl fm then coarseOk := false
          if tmaxAddCoarse r cl < tmaxAddCoarse r fl then coarseOk := false
          c1 := c1 + 1
      for nn in [q-1:q+1] do
        let lhs := Rat.add (Rat.mul (fracRat cl) (ratOfInt (nn : Int))) (extraOf cl co)
        let rhs := Rat.add (Rat.mul (fracRat fl) (ratOfInt (nn : Int))) (extraOf fl fo)
        if Rat.blt rhs lhs then coarseOk := false
    -- report
    IO.println s!"cap_q={q} expected=4048 expected_actual={expected.size} cert_records={total} free_profiles={nFree} cell_profiles={nCell} margin_profiles={nMargin} extra={extra} bad={bad + parseBad + bdBad}"
    IO.println s!"margin_cells={marginCellsMap.size} min_margin_num={minMargin.num} min_margin_den={minMargin.den}"
    IO.println s!"boundary_records={bdTotal} boundary_profiles={bdProfiles} boundary_bad={bdBad}"
    IO.println s!"coarse_fine_cells={fineCells.size} coarse_ok={coarseOk} exp_cells={expCells.size}"
    if expected.size != 4048 || total != 4630 || nFree != 2086 || nCell != 6 || nMargin != 1956
        || extra != 0 || bad != 0 || parseBad != 0 || bdBad != 0
        || marginCellsMap.size != 12 || minMargin.num != 293317 || minMargin.den != 30030
        || bdTotal != 204 || bdProfiles != 51 || fineCells.size != 424 || !coarseOk
        || expCells.size != 424 then
      IO.eprintln "PACKAGE CHECK FAILED"
      IO.Process.exit 1
    IO.println "LEAN PACKAGE COVERAGE/MARGIN CHECK PASSED"
  | _ =>
    IO.eprintln "usage: pkgcheck <q> <cap_table.jsonl> <residual.jsonl> <boundary.jsonl>"
    IO.Process.exit 2

def q28BoundaryMain (q : Nat) (bdfn : String) : IO Unit := do
  if q != 28 then
    IO.eprintln "q28-boundary only implemented for q=28"
    IO.Process.exit 2
  let coarseList := #["0|0|0", "0|1/2|1", "1/2|1/2|0", "1/2|1|1"]
  let mut coarseSet : Std.HashSet String := {}
  for c in coarseList do coarseSet := coarseSet.insert c
  let mut bexp : Array (Array Nat) := #[]
  for nn in [q-1:q+1] do
    for p2 in [1:nn] do
      let p := #[nn - p2, p2] ++ Array.replicate (q - 4) 0
      bexp := bexp.push p
  let mut bdSet : Std.HashSet String := {}
  for p in bexp do bdSet := bdSet.insert (pkeyOf p)
  let bdContent ← IO.FS.readFile bdfn
  let mut bdMap : Std.HashMap String (Array String) := {}
  let mut bdTotal := 0
  let mut bdExtra := 0
  let mut parseBad := 0
  for line in bdContent.splitOn "\n" do
    if line.trimAscii.toString.length > 0 then
      match Json.parse line with
      | .error _ => parseBad := parseBad + 1
      | .ok j =>
        match jnat j "q", jnat j "n", jarr j "p", jstr j "mode" with
        | .ok qq, .ok nn, .ok pa, .ok mode =>
          match parseNatArray pa with
          | .error _ => parseBad := parseBad + 1
          | .ok p =>
            bdTotal := bdTotal + 1
            if qq != q || nn != p.foldl (· + ·) 0 || mode != "cell" then
              parseBad := parseBad + 1
            let pk := pkeyOf p
            if !bdSet.contains pk then bdExtra := bdExtra + 1
            match jstr j "lam", jstr j "mu", jnat j "op" with
            | .ok lam, .ok mu, .ok op =>
              match canonFromStr lam, canonFromStr mu with
              | .ok lc, .ok mc =>
                if op > 1 then parseBad := parseBad + 1
                else
                  let key := s!"{lc}|{mc}|{op}"
                  let cur := bdMap.getD pk #[]
                  bdMap := bdMap.insert pk (cur.push key)
              | _, _ => parseBad := parseBad + 1
            | _, _, _ => parseBad := parseBad + 1
        | _, _, _, _ => parseBad := parseBad + 1
  let mut bdProfiles := 0
  let mut bdBad := bdExtra
  for p in bexp do
    let pk := pkeyOf p
    if bdMap.contains pk then
      let arr := bdMap.getD pk #[]
      let mut seen : Std.HashSet String := {}
      let mut ok := arr.size == 4
      for k in arr do
        if !coarseSet.contains k then ok := false
        seen := seen.insert k
      if seen.size != 4 then ok := false
      if ok then bdProfiles := bdProfiles + 1 else bdBad := bdBad + 1
    else bdBad := bdBad + 1
  -- coarse containment check over all fine Farey cells
  let fineCells := makeFracCells q
  let mut coarseOk := true
  for (fl, fm, fo) in fineCells do
    let (cl, cm, co) := coarseOf fl fm fo
    for r in [2:q+1] do
      let mut c1 : Int := 1 - (r : Int)
      while c1 <= 1 do
        if tminCoarse c1 cl cm > tminCoarse c1 fl fm then coarseOk := false
        if tmaxAddCoarse r cl < tmaxAddCoarse r fl then coarseOk := false
        c1 := c1 + 1
    for nn in [q-1:q+1] do
      let lhs := Rat.add (Rat.mul (fracRat cl) (ratOfInt (nn : Int))) (extraOf cl co)
      let rhs := Rat.add (Rat.mul (fracRat fl) (ratOfInt (nn : Int))) (extraOf fl fo)
      if Rat.blt rhs lhs then coarseOk := false
  IO.println s!"q28_boundary_records={bdTotal} boundary_profiles={bdProfiles} expected_profiles={bexp.size} boundary_bad={bdBad} parse_bad={parseBad}"
  IO.println s!"q28_coarse_fine_cells={fineCells.size} q28_coarse_ok={coarseOk}"
  if bdTotal != 212 || bdProfiles != 53 || bexp.size != 53 || bdBad != 0
      || parseBad != 0 || fineCells.size != 460 || !coarseOk then
    IO.eprintln "LEAN Q28 BOUNDARY CHECK FAILED"
    IO.Process.exit 1
  IO.println "LEAN Q28 BOUNDARY COVERAGE/CONTAINMENT CHECK PASSED"

def pkgMain (args : List String) : IO Unit := do
  match args with
  | ["q28-margin", sumfn, keptfn, qS] =>
    let some qq := qS.toNat? | IO.eprintln "bad q"; IO.Process.exit 2
    q28Main qq sumfn keptfn
  | ["q28-boundary", qS, bdfn] =>
    let some qq := qS.toNat? | IO.eprintln "bad q"; IO.Process.exit 2
    q28BoundaryMain qq bdfn
  | _ => pkg27Dispatch args

end PkgCheck

def main (args : List String) : IO Unit := PkgCheck.pkgMain args
