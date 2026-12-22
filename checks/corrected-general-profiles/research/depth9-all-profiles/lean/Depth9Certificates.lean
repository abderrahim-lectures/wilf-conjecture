set_option maxHeartbeats 4000000

namespace Depth9

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def phi9 (n : Nat) : Int :=
  (n : Int) * (n : Int) - (choose (n + 7) 8 : Int)

theorem phi9_values :
    phi9 1 = 0 ∧ phi9 2 = -5 ∧ phi9 3 = -36 ∧ phi9 4 = -149 ∧
    phi9 5 = -470 ∧ phi9 6 = -1251 ∧ phi9 7 = -2954 ∧
    phi9 8 = -6371 ∧ phi9 9 = -12789 ∧ phi9 10 = -24210 := by
  native_decide

theorem top_layer_gain (p : Nat) (hp : 1 ≤ p) :
    4 ≤ p * (3 * p + 1) := by
  have h3 : 3 ≤ 3 * p := by
    simpa using Nat.mul_le_mul_left 3 hp
  have hb : 4 ≤ 3 * p + 1 := Nat.succ_le_succ h3
  simpa using Nat.mul_le_mul hp hb

theorem profile_cell_counts :
    (choose 8 6 = 28) ∧ (choose 9 6 = 84) ∧ (choose 10 6 = 210) ∧
    (choose 11 6 = 462) ∧ (choose 12 6 = 924) ∧ (choose 13 6 = 1716) ∧
    (choose 14 6 = 3003) ∧
    (28 + 84 + 210 + 462 + 924 + 1716 + 3003 = 6427) ∧
    (6427 * 44 = 282788) ∧ (7 * 44 = 308) := by
  native_decide

def updateAcc (acc : List Int) (k : Nat) (v : Int) : List Int :=
  acc.set k (acc.getD k 0 + v)

def addRow (acc : List Int) (Y : Int) (row : List (Nat × Int)) : List Int :=
  row.foldl (fun a p => updateAcc a p.1 (Y * p.2)) acc

def dualAcc (N : Nat) (rows : List (List (Nat × Int))) (ys : List (Nat × Int)) : List Int :=
  ys.foldl (fun acc p => addRow acc p.2 (rows.getD p.1 [])) (List.replicate N 0)

def allLe (xs : List Int) (cs : List Int) : Bool :=
  (xs.zip cs).all (fun p => decide (p.1 ≤ p.2))

def dualObj (ubs : List Int) (ys : List (Nat × Int)) : Int :=
  (ys.map (fun p => p.2 * ubs.getD p.1 0)).sum

def checkDual (N : Nat) (rows : List (List (Nat × Int))) (ubs cs : List Int)
    (ys : List (Nat × Int)) (constD D : Int) : Bool :=
  ys.all (fun p => decide (p.2 ≤ 0)) &&
  allLe (dualAcc N rows ys) cs &&
  decide (constD + dualObj ubs ys > -D)

def rows : List (List (Nat × Int)) :=
  [[(0, 1)],
      [(0, 1)],
      [(0, 2)],
      [(0, -4)],
      [(0, 2)],
      [(0, -4)],
      [(0, 2)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 1)],
      [(0, 2)],
      [(0, 3)],
      [(0, 4)],
      [(0, 1)]]

def ubs : List Int := [1, 3, 6, 0, 6, 0, 6, 2, 2, 4, 2, 2, 4, 4, 5, 6, 7, 8, 9, 10, 5, 6, 7, 8, 9, 10, 7, 8, 9, 10, 9, 10, 2, 2, 6, 9, 12, 2]
def cs : List Int := [-17]
def ys : List (Nat × Int) := [(0, -17)]
def constD : Int := 111
def D : Int := 2

theorem linear_dual_certificate :
    checkDual 1 rows ubs cs ys constD D = true := by native_decide

end Depth9
