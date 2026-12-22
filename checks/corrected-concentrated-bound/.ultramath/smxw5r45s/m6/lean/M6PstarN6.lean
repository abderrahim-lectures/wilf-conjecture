import Mathlib

/-!
# Lean 4 finite certificate for the q=12,n=6 P* witness

Witness: m = 10^7, rho = 7.5*10^6, c = 12m - rho = 112,500,000,
B = {m + t_i : i=1..5} with t = (2099886, 2114254, 2118565, 2150207, 2232556),
S = <{m} ∪ B> ∪ [c,infty).

The finite check enumerates all 3002 multiset sums of degrees 1..10 over B
and verifies: exact binomial counts, distinct residues mod m, the claimed
levels, all sums < c+m, and that (c-1) mod m is attained by none of them.
Since 11*min(B) > c+m and > c, these facts determine the Apéry set and
conductor exactly (the analytic bridge is recorded in the m6 report).
-/

namespace M6Audit

def pgen : List Nat := [12099886, 12114254, 12118565, 12150207, 12232556]
def pm : Nat := 10000000
def prho : Nat := 7500000
def pc : Nat := 112500000

/-- Sums of exactly `k` elements of `g` with repetition (nondecreasing). -/
def multiSums (g : List Nat) : Nat → List Nat
  | 0 => [0]
  | k + 1 =>
      (List.range g.length).flatMap (fun i =>
        (multiSums (g.drop i) k).map (fun z => g.getD i 0 + z))

def pAll : List (Nat × Nat) :=
  (List.range 10).flatMap (fun r0 =>
    let r := r0 + 1
    (multiSums pgen r).map (fun z => (r, z)))

def pLevel (z : Nat) : Nat := (z + prho) / pm
def pExpect (r : Nat) : Nat := if r = 1 then 1 else if r ≤ 5 then r + 1 else r + 2

theorem pstar_length : pAll.length = 3002 := by native_decide

theorem pstar_counts :
    ((List.range 10).all (fun r0 =>
      let r := r0 + 1
      (multiSums pgen r).length = Nat.choose (4 + r) r)) = true := by
  native_decide

theorem pstar_levels :
    (pAll.all (fun (r, z) => pLevel z == pExpect r)) = true := by
  native_decide

theorem pstar_bound : (pAll.all (fun (_, z) => z < pc + pm)) = true := by
  native_decide

theorem pstar_residues :
    (pAll.map (fun (_, z) => z % pm)).Nodup = true := by
  native_decide

theorem pstar_gap_residue :
    (pAll.map (fun (_, z) => z % pm)).contains ((pc - 1) % pm) = false := by
  native_decide

theorem pstar_degree11 :
    11 * pgen.head! > pc + pm ∧ 11 * pgen.head! > pc := by
  decide

/-- Level histogram of the 3002 multiset sums (levels 0..12);
level 12 contains all 1001 degree-10 sums. -/
def pLevelCount (j : Nat) : Nat :=
  (pAll.filter (fun (_, z) => pLevel z == j)).length

theorem pstar_level_histogram :
    (List.range 13).map pLevelCount = [0, 5, 0, 15, 35, 70, 126, 0, 210, 330, 495, 715, 1001] := by
  native_decide

/-! ## Arithmetic consequences -/

theorem pstar_dq_L :
    1 + pAll.length = 3003 ∧
    (12 * 1 + 11 * 5 + 9 * 15 + 8 * 35 + 7 * 70 + 6 * 126
       + 4 * 210 + 3 * 330 + 2 * 495 + 1 * 715 = 5263) := by
  constructor
  · rw [pstar_length]
  · norm_num

def Phi12 (n : Nat) : Int :=
  -((Nat.choose n 3 : Nat) : Int) -
    (((List.range 12).map (fun r =>
      if 4 ≤ r then (Nat.choose (n + r - 2) r : Int) else 0)).sum)

theorem pstar_Phi12_6 : Phi12 6 = -4332 := by native_decide

theorem pstar_gap_arithmetic :
    let W0 : Int := 6 * 5263 - 12 * 3003 + 7500000
    W0 - 7500000 = -4458 ∧ W0 - 7500000 - (-4332) = -126 := by
  norm_num

end M6Audit
