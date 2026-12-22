import PartnerBound
import Mathlib

/-!
# Certified finite Kunz-vector box check

A computable checker mirroring `verify_partner_bound.py` for all admissible
Kunz vectors with `2 ≤ m ≤ 6`, `1 ≤ q ≤ 6`, `0 ≤ rho < m`, and
`0 ≤ x_i ≤ q`.  The theorems `kunz_box_partner_bound` and
`kunz_box_count` are proved by `native_decide` (reflection).
-/

namespace PartnerBound

def epsB (m rho i : ℕ) : ℕ := if m ≤ i + rho then 1 else 0

def xval (x : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else x.getD (i - 1) 0

def admissibleB (m q rho : ℕ) (x : List ℕ) : Bool :=
  decide (2 ≤ m ∧ 1 ≤ q ∧ rho < m ∧ x.length = m - 1) &&
  (decide (xval x (m - 1 - rho) = q)) &&
  (List.range (m - 1)).all (fun k =>
    let i := k + 1
    let xi := x.getD k 0
    decide (1 ≤ xi ∧ xi + epsB m rho i ≤ q)) &&
  (List.range m).all (fun i =>
    (List.range m).all (fun j =>
      decide (xval x ((i + j) % m) ≤ xval x i + xval x j +
        (if m ≤ i + j then 1 else 0))))

def dAt (m q rho : ℕ) (x : List ℕ) (i : ℕ) : ℕ :=
  q - (xval x i + epsB m rho i)

def wAt (m : ℕ) (x : List ℕ) (i : ℕ) : ℕ :=
  i + m * xval x i

def isDecompB (m : ℕ) (x : List ℕ) (r : ℕ) : Bool :=
  (List.range (m - 1)).any (fun ku =>
    let u := ku + 1
    (List.range (m - 1)).any (fun kv =>
      let v := kv + 1
      wAt m x u + wAt m x v == wAt m x r))

def DcountB (m q rho : ℕ) (x : List ℕ) : ℕ :=
  ((List.range (m - 1)).filter (fun k => isDecompB m x (k + 1))).length

def largeIdx (m q rho : ℕ) (x : List ℕ) : List ℕ :=
  (List.range (m - 1)).filter (fun k =>
    decide (q - 1 ≤ 2 * dAt m q rho x (k + 1)))

def sigmaB (m q rho : ℕ) (x : List ℕ) : ℕ :=
  ((List.range (m - 1)).filter (fun k =>
      !(decide (q - 1 ≤ 2 * dAt m q rho x (k + 1))))).foldl
    (fun acc k => acc + dAt m q rho x (k + 1)) 0

def partnerBoundB (m q rho : ℕ) (x : List ℕ) : ℕ :=
  let L := largeIdx m q rho x
  let k := L.length
  let sig := sigmaB m q rho x
  k * (k + 1) / 2 +
    L.foldl (fun acc kk =>
      let u := kk + 1
      let Au := xval x u + epsB m rho u
      let t := if Au = 1 then sig else sig / (Au - 1)
      acc + t) 0

def checkOne (m q rho : ℕ) (x : List ℕ) : Bool :=
  if admissibleB m q rho x then
    decide (DcountB m q rho x ≤ partnerBoundB m q rho x)
  else true

def listsOfLen : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, q =>
      (List.range (q + 1)).flatMap (fun v =>
        (listsOfLen n q).map (fun rest => v :: rest))

def checkAll : Bool :=
  (List.range 5).all (fun mi =>
    let m := mi + 2
    (List.range 6).all (fun qi =>
      let q := qi + 1
      (List.range m).all (fun rho =>
        (listsOfLen (m - 1) q).all (fun x => checkOne m q rho x))))

def countAll : ℕ :=
  (List.range 5).foldl (fun acc mi =>
    let m := mi + 2
    (List.range 6).foldl (fun acc2 qi =>
      let q := qi + 1
      (List.range m).foldl (fun acc3 rho =>
        acc3 + ((listsOfLen (m - 1) q).filter
          (fun x => admissibleB m q rho x)).length) acc2) acc) 0

theorem kunz_box_partner_bound : checkAll = true := by native_decide

theorem kunz_box_count : countAll = 3495 := by native_decide

end PartnerBound
