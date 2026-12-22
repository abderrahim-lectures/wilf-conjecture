import DualCertificate

/-!
# Compact string encoding for exact dual certificates

`parseData` decodes a self-contained ASCII encoding of a sparse rational
model and its dual certificate.  `checkString` parses and checks it.
`checkString_sound` proves that a successful check yields the exact dual
lower bound for every feasible rational point of the decoded model.

Encoding: eight fields separated by `|`:
`N|rows|ubs|c|free|const|y|target`.
Rows are separated by `;`; each row has entries `k:num/den` separated by
`,`; `free` is a comma-separated list of naturals; `y` has entries
`rowIndex:num/den` separated by `,`.  An empty field denotes an empty list.
-/

open DualCertificate

namespace DualCertificateString

structure ModelData where
  N : ℕ
  rows : List (List (ℕ × ℚ))
  ubs : List ℚ
  c : List ℚ
  free : List ℕ
  const : ℚ
  y : List (ℕ × ℚ)
  target : ℚ

def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] =>
      match a.toInt? with
      | some z => some (z : ℚ)
      | none => none
  | [a, b] =>
      match a.toInt?, b.toNat? with
      | some z, some d => if d = 0 then none else some ((z : ℚ) / (d : ℚ))
      | _, _ => none
  | _ => none

def parseRatList (s : String) : Option (List ℚ) :=
  if s = "" then some []
  else (s.splitOn ",").mapM parseRat

def parseNatList (s : String) : Option (List ℕ) :=
  if s = "" then some []
  else (s.splitOn ",").mapM String.toNat?

def parsePair (s : String) : Option (ℕ × ℚ) :=
  match s.splitOn ":" with
  | [a, b] =>
      match a.toNat?, parseRat b with
      | some k, some v => some (k, v)
      | _, _ => none
  | _ => none

def parsePairs (s : String) : Option (List (ℕ × ℚ)) :=
  if s = "" then some []
  else (s.splitOn ",").mapM parsePair

def parseRows (s : String) : Option (List (List (ℕ × ℚ))) :=
  if s = "" then some []
  else (s.splitOn ";").mapM parsePairs

def parseData (s : String) : Option ModelData :=
  match s.splitOn "|" with
  | [nS, rowsS, ubsS, cS, freeS, constS, yS, targetS] => do
      let N ← nS.toNat?
      let rows ← parseRows rowsS
      let ubs ← parseRatList ubsS
      let c ← parseRatList cS
      let free ← parseNatList freeS
      let const ← parseRat constS
      let y ← parsePairs yS
      let target ← parseRat targetS
      pure { N := N, rows := rows, ubs := ubs, c := c,
             free := free, const := const, y := y, target := target }
  | _ => none

def checkString (s : String) : Bool :=
  match parseData s with
  | some d => checkDual d.N d.rows d.ubs d.c d.free d.const d.y d.target
  | none => false

theorem checkString_sound {s : String} (h : checkString s = true) :
    ∃ d : ModelData, parseData s = some d ∧
      ∀ x : ℕ → ℚ,
        (∀ k < d.N, k ∉ d.free → 0 ≤ x k) →
        (∀ ri < d.rows.length,
          rowEvalList x (d.rows.getD ri []) ≤ d.ubs.getD ri 0) →
        d.target < d.const + objEval d.N d.c x := by
  unfold checkString at h
  cases hp : parseData s with
  | none => simp [hp] at h
  | some d =>
      have h' : checkDual d.N d.rows d.ubs d.c d.free d.const d.y d.target = true := by
        simpa [hp] using h
      exact ⟨d, rfl, fun x hx hr => checkDual_sound h' x hx hr⟩

end DualCertificateString
