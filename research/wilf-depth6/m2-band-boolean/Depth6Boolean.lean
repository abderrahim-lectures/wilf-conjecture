import Mathlib

-- Exact Boolean certificate for the normalized depth-6 band relaxation.
namespace Depth6Boolean

def b (m i : Nat) : Nat := if m.testBit i then 1 else 0
def x (m i : Nat) : Int := if m.testBit i then 1 else 0

def feasible (m : Nat) : Bool :=
  decide (b m 0 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 2 ≤ b m 3) &&
    decide (b m 3 ≤ b m 4) &&
    decide (b m 4 ≤ b m 4) &&
    decide (b m 5 ≤ b m 6) &&
    decide (b m 6 ≤ b m 7) &&
    decide (b m 8 ≤ b m 9) &&
    decide (b m 2 ≤ b m 0) &&
    decide (b m 3 ≤ b m 1) &&
    decide (b m 4 ≤ b m 1) &&
    decide (b m 4 ≤ b m 1) &&
    decide (b m 5 ≤ b m 2) &&
    decide (b m 6 ≤ b m 3) &&
    decide (b m 7 ≤ b m 4) &&
    decide (b m 8 ≤ b m 5) &&
    decide (b m 9 ≤ b m 6) &&
    decide (b m 10 ≤ b m 8)

/-- The feasible masks, in increasing order. -/
def maskOfId : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 18
  | 4 => 19
  | 5 => 26
  | 6 => 27
  | 7 => 31
  | 8 => 146
  | 9 => 147
  | 10 => 154
  | 11 => 155
  | 12 => 159
  | 13 => 218
  | 14 => 219
  | 15 => 223
  | 16 => 255
  | 17 => 730
  | 18 => 731
  | 19 => 735
  | 20 => 767
  | 21 => 1023
  | 22 => 2047
  | _ => 0

def certId (m : Nat) : Nat :=
  if m = 0 then 0 else
  if m = 2 then 1 else
  if m = 3 then 2 else
  if m = 18 then 3 else
  if m = 19 then 4 else
  if m = 26 then 5 else
  if m = 27 then 6 else
  if m = 31 then 7 else
  if m = 146 then 8 else
  if m = 147 then 9 else
  if m = 154 then 10 else
  if m = 155 then 11 else
  if m = 159 then 12 else
  if m = 218 then 13 else
  if m = 219 then 14 else
  if m = 223 then 15 else
  if m = 255 then 16 else
  if m = 730 then 17 else
  if m = 731 then 18 else
  if m = 735 then 19 else
  if m = 767 then 20 else
  if m = 1023 then 21 else
  if m = 2047 then 22 else
  23

theorem cert_complete (m : Nat) (hm : m < 2048) (hf : feasible m = true) :
    certId m < 23 ∧ maskOfId (certId m) = m := by native_decide +revert

def p2 (n : Int) : Int := n*(n-1)
def p3 (n : Int) : Int := n*(n-1)*(n+1)
def p4 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)
def p5 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)*(n+3)
def p6 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)*(n+3)*(n+4)

def phiScale (n : Int) : Int :=
  3600*n*(n-1) + (360)*p2 n*(n*(3)-6) + (120)*p3 n*(n*(2)-6) + (30)*p4 n*(n*(1)-6) + (6)*p5 n*(n*(0)-6)

def sourceScale (m : Nat) (n : Int) : Int :=
  3600*n*(n-1)
  + 360*p2 n*(1*n)*x m 0
  + 360*p2 n*(-6+3*n)*x m 1
  + 120*p3 n*(1*n)*x m 2
  + 120*p3 n*(1*n)*x m 3
  + 120*p3 n*(-6+1*n)*x m 4
  + 30*p4 n*(1*n)*x m 5
  + 30*p4 n*(1*n)*x m 6
  + 30*p4 n*(-6)*x m 7
  + 6*p5 n*(1*n)*x m 8
  + 6*p5 n*(-6)*x m 9
  + 1*p6 n*(-6)*x m 10

def gapSource (i : Nat) (n : Int) : Int := sourceScale (maskOfId i) n - phiScale n

def evalCert (t : Int) : List Nat → Int
  | [] => 0
  | c::cs => c + t * evalCert t cs

def coeffs : Nat → List Nat
  | 0 => [8640,14184,6360,930,120,6]
  | 1 => [8640,16344,9600,2010,120,6]
  | 2 => [10080,19224,11400,2370,120,6]
  | 3 => [5760,11784,8040,2250,240,6]
  | 4 => [7200,14664,9840,2610,240,6]
  | 5 => [7200,15144,10800,3210,360,6]
  | 6 => [8640,18024,12600,3570,360,6]
  | 7 => [10080,21384,15360,4530,480,6]
  | 8 => [1440,2784,1740,450,60,6]
  | 9 => [2880,5664,3540,810,60,6]
  | 10 => [2880,6144,4500,1410,180,6]
  | 11 => [4320,9024,6300,1770,180,6]
  | 12 => [5760,12384,9060,2730,300,6]
  | 13 => [4320,9864,8100,3060,540,36]
  | 14 => [5760,12744,9900,3420,540,36]
  | 15 => [7200,16104,12660,4380,660,36]
  | 16 => [8640,19824,16260,6030,1020,66]
  | 17 => [0]
  | 18 => [1440,2880,1800,360]
  | 19 => [2880,6240,4560,1320,120]
  | 20 => [4320,9960,8160,2970,480,30]
  | 21 => [5760,13968,12504,5340,1170,132,6]
  | 22 => [1440,3384,2760,930,120,6]
  | _ => [0]

def gapPoly (i : Nat) (n : Int) : Int := evalCert (n-2) (coeffs i)

theorem evalCert_nonneg {t : Int} (ht : 0 ≤ t) (cs : List Nat) : 0 ≤ evalCert t cs := by
  induction cs with
  | nil => simp [evalCert]
  | cons c cs ih => simp only [evalCert]; positivity

theorem gap_identity (i : Nat) (hi : i < 23) (n : Int) :
    gapSource i n = gapPoly i n := by
  interval_cases i <;> norm_num [gapSource, sourceScale, phiScale, maskOfId, gapPoly, coeffs, evalCert, x,p2, p3, p4, p5, p6, Nat.testBit] <;> ring

theorem boolean_gap_nonneg (m : Nat) (hm : m < 2048) (hf : feasible m = true)
    (n : Int) (hn : 2 ≤ n) : phiScale n ≤ sourceScale m n := by
  have hc := cert_complete m hm hf
  have hg := gap_identity (certId m) hc.1 n
  dsimp [gapSource] at hg
  rw [hc.2] at hg
  have ht : 0 ≤ n - 2 := by omega
  have hp : 0 ≤ gapPoly (certId m) n := evalCert_nonneg ht _
  omega

end Depth6Boolean
