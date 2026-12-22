/-  D4Certificates.lean
    Self-contained Lean 4 checks for direction d4 (swarm smxwah4hz, member m1).
    No Mathlib import; every theorem is proved by native_decide over integers/lists.

    Components:
    1. binom/hockey-stick identity behind the corrected general-profile band bound.
    2. B_q(n) <= Phi_q(n) and B_q(n) >= C_q(n) on a finite grid.
    3. Exact sharpness witness <14,22,23> union [56,infty) at (q,n)=(4,3),
       reconstructed from its Kunz vector [4,3,3,3,4,4,4,1,1,4,4,4,4]:
       depth q=4, rho=0, n=3, profile (3,0,0), |L|=13, d_4=10, W0=-1,
       Phi_4(3)=-1, B_4(3)=-1.
-/

-- computable binomial coefficient
def choose (n k : Nat) : Nat :=
  if k > n then 0 else
    let k' : Nat := Nat.min k (n - k)
    (List.range k').foldl
      (fun (acc : Nat) (i : Nat) => acc * (n - k' + i + 1) / (i + 1)) 1

def minListInt : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl (fun a b => if b < a then b else a) x

def sumInt (l : List Int) : Int := l.foldl (· + ·) 0

-- B_q(n) = min_{1<=k<=q} (q-k)(n^2 - C(n+k-1,k))
def Bband (q n : Nat) : Int :=
  minListInt ((List.range q).map fun i =>
    let k : Nat := i + 1
    ((q : Int) - (k : Int)) *
      (((n : Int) * (n : Int)) - (choose (n + k - 1) k : Int)))

def Phi (q n : Nat) : Int :=
  ((n : Int) * (n : Int)) - (choose (n + q - 2) (q - 1) : Int)

def Cbound (q n : Nat) : Int :=
  ((n : Int) * (n : Int)) - (choose (n + q - 1) (q - 1) : Int)

/-- Algebraic identity used in Theorem A: for every k=1..q,
    n(n-1)(q-1) + sum_{r=2}^k B_r (n(k-r)-q) = (q-k)(n^2 - C(n+k-1,k)). -/
def algebraOK (q n k : Nat) : Bool :=
  let lhs : Int := (n : Int) * ((n : Int) - 1) * ((q : Int) - 1)
      + sumInt ((List.range (k - 1)).map fun ri =>
          let r : Nat := ri + 2
          (choose (n + r - 2) r : Int) *
            ((n : Int) * ((k : Int) - (r : Int)) - (q : Int)))
  let rhs : Int := ((q : Int) - (k : Int)) *
      (((n : Int) * (n : Int)) - (choose (n + k - 1) k : Int))
  lhs == rhs

theorem algebra_identity_grid :
    (List.range 9).all (fun qi =>
      let q : Nat := qi + 4
      (List.range 10).all (fun ni =>
        let n : Nat := ni + 1
        (List.range q).all (fun ki => algebraOK q n (ki + 1)))) = true := by
  native_decide

/-- Hockey-stick identities for sum_{r=2}^k B_r and sum_{r=2}^k r B_r. -/
def hockeyOK (n k : Nat) : Bool :=
  let U := choose (n + k - 1) k
  let s0 := sumInt ((List.range (k - 1)).map fun ri => (choose (n + (ri+2) - 2) (ri+2) : Int))
  let s1 := sumInt ((List.range (k - 1)).map fun ri =>
      ((ri+2 : Nat) : Int) * (choose (n + (ri+2) - 2) (ri+2) : Int))
  (s0 == (U : Int) - (n : Int)) &&
  (if n == 0 then true else
     s1 == ((n : Int) - 1) * (((k : Int) * (U : Int)) / (n : Int) - 1))

theorem hockey_stick_grid :
    (List.range 12).all (fun ni =>
      (List.range 12).all (fun ki => hockeyOK (ni + 1) (ki + 1))) = true := by
  native_decide

theorem band_vs_Phi_C_grid :
    (List.range 17).all (fun qi =>
      let q : Nat := qi + 4
      (List.range 20).all (fun ni =>
        let n : Nat := ni + 1
        decide (Bband q n ≤ Phi q n ∧ Bband q n ≥ Cbound q n))) = true := by
  native_decide

/-- For q>=7 and 2<=n<=q-1, B_q(n) < Phi_q(n) (strictness grid). -/
theorem strict_grid :
    (List.range 11).all (fun qi =>
      let q : Nat := qi + 7
      (List.range (q - 2)).all (fun ni =>
        let n : Nat := ni + 2
        decide (Bband q n < Phi q n))) = true := by
  native_decide

/-! ### Exact sharpness witness <14,22,23> union [56,infty) -/

def mW : Nat := 14
-- Kunz vector x_1,...,x_13
def xW : List Nat := [4,3,3,3,4,4,4,1,1,4,4,4,4]

def wOf (m : Nat) (x : List Nat) : List Nat :=
  (List.range (m - 1)).map fun i => (i + 1) + m * (x.getD i 0)

def wW : List Nat := wOf mW xW

def maxListNat : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (fun a b => if b > a then b else a) x

def conjW : Nat := maxListNat wW - mW + 1   -- conductor

def inSW (s : Nat) : Bool :=
  if s % mW == 0 then true
  else s ≥ (wW.getD (s % mW - 1) 0)

-- Apéry elements w_i (i>=1) that are NOT sums of two nonzero Apéry elements
def decomposableW (w : Nat) : Bool :=
  (List.range (mW - 1)).any fun i =>
    (List.range (mW - 1)).any fun j =>
      wW.getD i 0 + wW.getD j 0 == w

def PW : List Nat :=
  mW :: ((List.range (mW - 1)).filterMap fun i =>
    let w : Nat := wW.getD i 0
    if decomposableW w then none else some w)

def countLT (c : Nat) (l : List Nat) : Nat := (l.filter fun x => decide (x < c)).length
def countGE (c : Nat) (l : List Nat) : Nat := (l.filter fun x => decide (x ≥ c)).length

def Lcount : Nat :=
  (List.range conjW).foldl (fun acc s => if inSW s then acc + 1 else acc) 0

def nW : Nat := countLT conjW PW
def pqW : Nat := countGE conjW PW
def dqW : Nat := mW - pqW
def W0W : Int := (nW : Int) * (Lcount : Int) - 4 * (dqW : Int) + 0

-- levels of P cap L below c: I_j=[4m - rho, (j+1)m-rho), rho=0 here
def pW : List Nat :=
  [countLT (2 * mW) (PW.filter (· ≥ mW)),   -- level 1 [m,2m)
   countLT (3 * mW) (PW.filter (· ≥ 2 * mW)),
   countLT (4 * mW) (PW.filter (· ≥ 3 * mW))]

theorem witness_invariants :
    conjW = 56 ∧ nW = 3 ∧ pqW = 4 ∧ dqW = 10 ∧ Lcount = 13 ∧
    pW = [3,0,0] ∧ W0W = -1 ∧ Phi 4 3 = -1 ∧ Bband 4 3 = -1 := by
  native_decide

-- Explicitly check the Kunz inequalities for xW (so wW is a genuine Apéry set).
def kunzOK (m : Nat) (x : List Nat) : Bool :=
  (List.range (m - 1)).all fun i0 =>
    let i : Nat := i0 + 1
    let xi : Nat := x.getD (i - 1) 0
    (List.range (m - 1)).all fun j0 =>
      let j : Nat := j0 + 1
      let xj : Nat := x.getD (j - 1) 0
      if i + j < m then
        xi + xj ≥ x.getD (i + j - 1) 0
      else if i + j > m then
        xi + xj + 1 ≥ x.getD (i + j - m - 1) 0
      else true

theorem witness_kunz : kunzOK mW xW = true := by native_decide


/-! ### Finite Boolean staircase enumeration -/

def concatMapList {α β : Type} (g : α → List β) : List α → List β
  | [] => []
  | x :: xs => g x ++ concatMapList g xs

def seqs : Nat → (Nat → List Nat) → List (List Nat)
  | 0, _ => [[]]
  | l + 1, f =>
      concatMapList (fun x => (seqs l (fun i => f (i + 1))).map fun rest => x :: rest) (f 0)

def genT (q : Nat) : List (List Nat) :=
  seqs (q - 1) (fun i => List.range (q + 1 - (i + 2) + 1))

def feasibleAux : List Nat → Nat → Bool
  | [], _ => true
  | t :: rest, prev =>
      if t == 0 then rest.all (fun x => x == 0)
      else decide (t + 1 ≤ prev) && feasibleAux rest t

def objectiveT (q n : Nat) (ts : List Nat) : Int :=
  ((n : Int) * ((n : Int) - 1) * ((q : Int) - 1)) +
  sumInt ((List.range (q - 1)).map fun i =>
    let r : Nat := i + 2
    let t : Nat := ts.getD i 0
    if t == 0 then 0
    else (choose (n + r - 2) r : Int) *
         ((n : Int) * ((t : Int) - 1) - (q : Int)))

def booleanOK (q n : Nat) : Bool :=
  (genT q).all fun ts =>
    if feasibleAux ts (q + 2) then
      decide (objectiveT q n ts ≥ Bband q n)
    else true

theorem boolean_staircase_grid :
    (List.range 5).all (fun qi =>
      let q : Nat := qi + 4
      (List.range 8).all (fun ni => booleanOK q (ni + 1))) = true := by
  native_decide

#print axioms boolean_staircase_grid

#print axioms algebra_identity_grid
#print axioms hockey_stick_grid
#print axioms band_vs_Phi_C_grid
#print axioms strict_grid
#print axioms witness_invariants
#print axioms witness_kunz
