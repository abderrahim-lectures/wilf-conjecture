import Mathlib

/-!
Native exact certificates for depth-five examples:
* `S = <22,24,27> ∪ [90,∞)` refutes `W_0 - rho >= Phi_5(n)` in the
  non-concentrated `p_4 = 0` case (`n = 3`, `W_0 - rho - Phi_5(3) = -6`).
* `S = <25,30,31> ∪ [105,∞)` is the `n = 3` member of the base-five family
  with the same defect `-n(n-1) = -6`.
* `S = <93,114,115,119> ∪ [393,∞)` is the `n = 4` member with defect `-12`.
All data are recomputed from generator closure; nothing is assumed.
-/

namespace Depth5Witness

abbrev Gens := List Nat

def closureBelow (gens : Gens) (c : Nat) : List Bool :=
  (List.range c).foldl (fun acc x =>
    let b := x == 0 || gens.contains x ||
      gens.any (fun a => 0 < a && a ≤ x && acc.getD (x - a) false)
    acc ++ [b]) []

structure Ctx where
  gens : Gens
  m : Nat
  c : Nat
  below : List Bool

def mkCtx (gens : Gens) (m c : Nat) : Ctx :=
  ⟨gens, m, c, closureBelow gens c⟩

def Ctx.mem (s : Ctx) (x : Nat) : Bool :=
  s.c ≤ x || s.below.getD x false

def Ctx.decomposable (s : Ctx) (x : Nat) : Bool :=
  s.mem x && (List.range (x + 1)).any (fun a =>
    0 < a && a < x && s.mem a && s.mem (x - a))

def Ctx.primitive (s : Ctx) (x : Nat) : Bool :=
  0 < x && s.mem x && !s.decomposable x

def Ctx.apery (s : Ctx) : List Nat :=
  (List.range (s.c + s.m)).filter (fun x =>
    s.mem x && (x < s.m || !s.mem (x - s.m)))

def inInterval (m rho j x : Nat) : Bool :=
  j * m - rho ≤ x && x < (j + 1) * m - rho

structure Snapshot where
  m : Nat
  c : Nat
  q : Nat
  rho : Nat
  n : Nat
  lLen : Nat
  d5 : Nat
  profile : List Nat
  alphas : List Nat
  w0 : Int
  strongMargin : Int
  ordinaryMargin : Int
  valid : Bool
  deriving DecidableEq, Repr

def Phi5 (n : Nat) : Int :=
  -((Nat.choose n 4 : Int)) - (n : Int) * ((n : Int) - 1) * ((n : Int) - 1) / 2

def analyze (gens : Gens) (m c : Nat) : Snapshot :=
  let s := mkCtx gens m c
  let q := (c + m - 1) / m
  let rho := q * m - c
  let ap := s.apery
  let leftP := (List.range c).filter s.primitive
  let alphas := (List.range (q + 1)).map (fun j =>
    (ap.filter (fun x => inInterval m rho j x &&
      (j < q || s.decomposable x))).length)
  let d5 := ((List.range m).map (fun k => c + k)).filter s.decomposable |>.length
  let profile := (List.range (q - 1)).map (fun j =>
    (leftP.filter (fun x => inInterval m rho (j + 1) x)).length)
  let n := leftP.length
  let ell := ((List.range c).filter s.mem).length
  let w0 : Int := (n * ell : Nat) - (q * d5 : Nat) + (rho : Int)
  let phi := Phi5 n
  let valid := 0 < m && 0 < c && q == 5 && q * m == c + rho && rho < m &&
    (c + m - 1) / m == q && !s.mem (c - 1) && s.mem m &&
    ap.length == m && d5 == alphas.sum && n == profile.sum &&
    (n == 3 || n == 4)
  ⟨m, c, q, rho, n, ell, d5, profile, alphas, w0, w0 - (rho : Int) - phi,
    w0 - phi, valid⟩

-- S = <22,24,27> ∪ [90,∞): q=5, rho=20, profile (1,2,0,0), |L|=21, d5=15, W0=8.
theorem witness_22_24_27 :
    analyze [22, 24, 27] 22 90 =
      ⟨22, 90, 5, 20, 3, 21, 15, [1, 2, 0, 0], [1, 0, 2, 3, 4, 5],
        8, -6, 14, true⟩ := by
  native_decide

-- S = <25,30,31> ∪ [105,∞): n=3 base-five family member, strong margin -6.
theorem witness_25_30_31 :
    analyze [25, 30, 31] 25 105 =
      ⟨25, 105, 5, 20, 3, 21, 15, [1, 2, 0, 0], [1, 0, 2, 3, 4, 5],
        8, -6, 14, true⟩ := by
  native_decide

-- S = <93,114,115,119> ∪ [393,∞): n=4 member, strong margin -12.
theorem witness_93_114_115_119 :
    analyze [93, 114, 115, 119] 93 393 =
      ⟨93, 393, 5, 72, 4, 36, 35, [1, 3, 0, 0], [1, 0, 3, 6, 10, 15],
        41, -12, 60, true⟩ := by
  native_decide

end Depth5Witness
