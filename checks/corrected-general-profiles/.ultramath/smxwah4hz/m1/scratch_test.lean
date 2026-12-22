def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def U (n k : Nat) : Nat := choose (n + k - 1) k

def Bband (q n : Nat) : Int :=
  (List.range q).map fun i =>
    let k := i + 1
    ((q : Int) - (k : Int)) * (((n : Int) * (n : Int)) - (U n k : Int))
#check Bband
