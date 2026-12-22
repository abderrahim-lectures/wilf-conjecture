import Mathlib
set_option maxHeartbeats 4000000

/-! Exact Boolean band certificates for the depth-q truncation defect, q=6,7. -/
namespace GeneralProfilesBoolean

def b (m i : Nat) : Nat := if m.testBit i then 1 else 0
def x (m i : Nat) : Int := if m.testBit i then 1 else 0

namespace Q6

def feasible (m : Nat) : Bool :=
  decide (b m 0 ≤ b m 1)
  && decide (b m 1 ≤ b m 2)
  && decide (b m 2 ≤ b m 3)
  && decide (b m 3 ≤ b m 4)
  && decide (b m 5 ≤ b m 6)
  && decide (b m 6 ≤ b m 7)
  && decide (b m 7 ≤ b m 8)
  && decide (b m 9 ≤ b m 10)
  && decide (b m 10 ≤ b m 11)
  && decide (b m 12 ≤ b m 13)
  && decide (b m 5 ≤ b m 0)
  && decide (b m 6 ≤ b m 1)
  && decide (b m 7 ≤ b m 2)
  && decide (b m 8 ≤ b m 3)
  && decide (b m 9 ≤ b m 5)
  && decide (b m 10 ≤ b m 6)
  && decide (b m 11 ≤ b m 7)
  && decide (b m 12 ≤ b m 9)
  && decide (b m 13 ≤ b m 10)
  && decide (b m 14 ≤ b m 12)

def maskOfId : Nat → Nat
  | 0 => 0
  | 1 => 16
  | 2 => 24
  | 3 => 28
  | 4 => 30
  | 5 => 31
  | 6 => 280
  | 7 => 284
  | 8 => 286
  | 9 => 287
  | 10 => 412
  | 11 => 414
  | 12 => 415
  | 13 => 478
  | 14 => 479
  | 15 => 511
  | 16 => 2460
  | 17 => 2462
  | 18 => 2463
  | 19 => 2526
  | 20 => 2527
  | 21 => 2559
  | 22 => 3550
  | 23 => 3551
  | 24 => 3583
  | 25 => 4095
  | 26 => 11742
  | 27 => 11743
  | 28 => 11775
  | 29 => 12287
  | 30 => 16383
  | 31 => 32767
  | _ => 0

def certId (m : Nat) : Nat :=
  if m = 0 then 0 else
  if m = 16 then 1 else
  if m = 24 then 2 else
  if m = 28 then 3 else
  if m = 30 then 4 else
  if m = 31 then 5 else
  if m = 280 then 6 else
  if m = 284 then 7 else
  if m = 286 then 8 else
  if m = 287 then 9 else
  if m = 412 then 10 else
  if m = 414 then 11 else
  if m = 415 then 12 else
  if m = 478 then 13 else
  if m = 479 then 14 else
  if m = 511 then 15 else
  if m = 2460 then 16 else
  if m = 2462 then 17 else
  if m = 2463 then 18 else
  if m = 2526 then 19 else
  if m = 2527 then 20 else
  if m = 2559 then 21 else
  if m = 3550 then 22 else
  if m = 3551 then 23 else
  if m = 3583 then 24 else
  if m = 4095 then 25 else
  if m = 11742 then 26 else
  if m = 11743 then 27 else
  if m = 11775 then 28 else
  if m = 12287 then 29 else
  if m = 16383 then 30 else
  if m = 32767 then 31 else
  32

theorem cert_complete (m : Nat) (hm : m < 32768) (hf : feasible m = true) :
    certId m < 32 ∧ maskOfId (certId m) = m := by native_decide +revert

def p2 (n : Int) : Int := (n-1)*n
def p3 (n : Int) : Int := (n-1)*n*(n+1)
def p4 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)
def p5 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)*(n+3)
def p6 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)*(n+3)*(n+4)

def sourceScale (m : Nat) (n : Int) : Int :=
  -720*(n-1)*n - 6*p5 n
  + 2160*p2 n*x m 4
  - 360*p2 n*(n+5)*x m 3
  + 720*p3 n*x m 8
  - 120*p3 n*(n+5)*x m 7
  + 180*p4 n*x m 11
  - 30*p4 n*(n+5)*x m 10
  + 36*p5 n*x m 13
  - 6*p5 n*(n+5)*x m 12
  + 6*p6 n*x m 14

def evalCert (t : Int) : List Nat → Int
  | [] => 0
  | c::cs => c + t * evalCert t cs

def coeffs : Nat → List Nat
  | 0 => [211680,126504,30720,3810,240,6]
  | 1 => [120960,98424,28560,3810,240,6]
  | 2 => [302400,169704,37560,4170,240,6]
  | 3 => [302400,169704,37560,4170,240,6]
  | 4 => [302400,169704,37560,4170,240,6]
  | 5 => [302400,169704,37560,4170,240,6]
  | 6 => [60480,64584,22440,3450,240,6]
  | 7 => [60480,64584,22440,3450,240,6]
  | 8 => [60480,64584,22440,3450,240,6]
  | 9 => [60480,64584,22440,3450,240,6]
  | 10 => [544320,315144,70200,7410,360,6]
  | 11 => [544320,315144,70200,7410,360,6]
  | 12 => [544320,315144,70200,7410,360,6]
  | 13 => [544320,315144,70200,7410,360,6]
  | 14 => [544320,315144,70200,7410,360,6]
  | 15 => [544320,315144,70200,7410,360,6]
  | 16 => [0,18144,9900,2010,180,6]
  | 17 => [0,18144,9900,2010,180,6]
  | 18 => [0,18144,9900,2010,180,6]
  | 19 => [0,18144,9900,2010,180,6]
  | 20 => [0,18144,9900,2010,180,6]
  | 21 => [0,18144,9900,2010,180,6]
  | 22 => [1088640,702864,180000,22860,1440,36]
  | 23 => [1088640,702864,180000,22860,1440,36]
  | 24 => [1088640,702864,180000,22860,1440,36]
  | 25 => [1088640,702864,180000,22860,1440,36]
  | 26 => [0]
  | 27 => [0]
  | 28 => [0]
  | 29 => [0]
  | 30 => [2177280,1587168,477144,75720,6690,312,6]
  | 31 => [181440,117144,30000,3810,240,6]
  | _ => [0]

def gapPoly (i : Nat) (n : Int) : Int := evalCert (n - 7) (coeffs i)

theorem evalCert_nonneg {t : Int} (ht : 0 ≤ t) (cs : List Nat) : 0 ≤ evalCert t cs := by
  induction cs with
  | nil => simp [evalCert]
  | cons c cs ih => simp only [evalCert]; positivity

theorem gap_identity (i : Nat) (hi : i < 32) (n : Int) :
    -sourceScale (maskOfId i) n = gapPoly i n := by
  interval_cases i <;> norm_num [sourceScale, maskOfId, gapPoly, coeffs, evalCert, x, p2, p3, p4, p5, p6, Nat.testBit] <;> ring

theorem boolean_nonneg (m : Nat) (hm : m < 32768) (hf : feasible m = true)
    (n : Int) (hn : 7 ≤ n) : sourceScale m n ≤ 0 := by
  have hc := cert_complete m hm hf
  have hg := gap_identity (certId m) hc.1 n
  rw [hc.2] at hg
  have ht : 0 ≤ n - 7 := by omega
  have hp : 0 ≤ gapPoly (certId m) n := evalCert_nonneg ht _
  omega

end Q6

namespace Q7

def feasible (m : Nat) : Bool :=
  decide (b m 0 ≤ b m 1)
  && decide (b m 1 ≤ b m 2)
  && decide (b m 2 ≤ b m 3)
  && decide (b m 3 ≤ b m 4)
  && decide (b m 4 ≤ b m 5)
  && decide (b m 6 ≤ b m 7)
  && decide (b m 7 ≤ b m 8)
  && decide (b m 8 ≤ b m 9)
  && decide (b m 9 ≤ b m 10)
  && decide (b m 11 ≤ b m 12)
  && decide (b m 12 ≤ b m 13)
  && decide (b m 13 ≤ b m 14)
  && decide (b m 15 ≤ b m 16)
  && decide (b m 16 ≤ b m 17)
  && decide (b m 18 ≤ b m 19)
  && decide (b m 6 ≤ b m 0)
  && decide (b m 7 ≤ b m 1)
  && decide (b m 8 ≤ b m 2)
  && decide (b m 9 ≤ b m 3)
  && decide (b m 10 ≤ b m 4)
  && decide (b m 11 ≤ b m 6)
  && decide (b m 12 ≤ b m 7)
  && decide (b m 13 ≤ b m 8)
  && decide (b m 14 ≤ b m 9)
  && decide (b m 15 ≤ b m 11)
  && decide (b m 16 ≤ b m 12)
  && decide (b m 17 ≤ b m 13)
  && decide (b m 18 ≤ b m 15)
  && decide (b m 19 ≤ b m 16)
  && decide (b m 20 ≤ b m 18)

def maskOfId : Nat → Nat
  | 0 => 0
  | 1 => 32
  | 2 => 48
  | 3 => 56
  | 4 => 60
  | 5 => 62
  | 6 => 63
  | 7 => 1072
  | 8 => 1080
  | 9 => 1084
  | 10 => 1086
  | 11 => 1087
  | 12 => 1592
  | 13 => 1596
  | 14 => 1598
  | 15 => 1599
  | 16 => 1852
  | 17 => 1854
  | 18 => 1855
  | 19 => 1982
  | 20 => 1983
  | 21 => 2047
  | 22 => 17976
  | 23 => 17980
  | 24 => 17982
  | 25 => 17983
  | 26 => 18236
  | 27 => 18238
  | 28 => 18239
  | 29 => 18366
  | 30 => 18367
  | 31 => 18431
  | 32 => 26428
  | 33 => 26430
  | 34 => 26431
  | 35 => 26558
  | 36 => 26559
  | 37 => 26623
  | 38 => 30654
  | 39 => 30655
  | 40 => 30719
  | 41 => 32767
  | 42 => 157500
  | 43 => 157502
  | 44 => 157503
  | 45 => 157630
  | 46 => 157631
  | 47 => 157695
  | 48 => 161726
  | 49 => 161727
  | 50 => 161791
  | 51 => 163839
  | 52 => 227262
  | 53 => 227263
  | 54 => 227327
  | 55 => 229375
  | 56 => 262143
  | 57 => 751550
  | 58 => 751551
  | 59 => 751615
  | 60 => 753663
  | 61 => 786431
  | 62 => 1048575
  | 63 => 2097151
  | _ => 0

def certId (m : Nat) : Nat :=
  if m = 0 then 0 else
  if m = 32 then 1 else
  if m = 48 then 2 else
  if m = 56 then 3 else
  if m = 60 then 4 else
  if m = 62 then 5 else
  if m = 63 then 6 else
  if m = 1072 then 7 else
  if m = 1080 then 8 else
  if m = 1084 then 9 else
  if m = 1086 then 10 else
  if m = 1087 then 11 else
  if m = 1592 then 12 else
  if m = 1596 then 13 else
  if m = 1598 then 14 else
  if m = 1599 then 15 else
  if m = 1852 then 16 else
  if m = 1854 then 17 else
  if m = 1855 then 18 else
  if m = 1982 then 19 else
  if m = 1983 then 20 else
  if m = 2047 then 21 else
  if m = 17976 then 22 else
  if m = 17980 then 23 else
  if m = 17982 then 24 else
  if m = 17983 then 25 else
  if m = 18236 then 26 else
  if m = 18238 then 27 else
  if m = 18239 then 28 else
  if m = 18366 then 29 else
  if m = 18367 then 30 else
  if m = 18431 then 31 else
  if m = 26428 then 32 else
  if m = 26430 then 33 else
  if m = 26431 then 34 else
  if m = 26558 then 35 else
  if m = 26559 then 36 else
  if m = 26623 then 37 else
  if m = 30654 then 38 else
  if m = 30655 then 39 else
  if m = 30719 then 40 else
  if m = 32767 then 41 else
  if m = 157500 then 42 else
  if m = 157502 then 43 else
  if m = 157503 then 44 else
  if m = 157630 then 45 else
  if m = 157631 then 46 else
  if m = 157695 then 47 else
  if m = 161726 then 48 else
  if m = 161727 then 49 else
  if m = 161791 then 50 else
  if m = 163839 then 51 else
  if m = 227262 then 52 else
  if m = 227263 then 53 else
  if m = 227327 then 54 else
  if m = 229375 then 55 else
  if m = 262143 then 56 else
  if m = 751550 then 57 else
  if m = 751551 then 58 else
  if m = 751615 then 59 else
  if m = 753663 then 60 else
  if m = 786431 then 61 else
  if m = 1048575 then 62 else
  if m = 2097151 then 63 else
  64

theorem cert_complete (m : Nat) (hm : m < 2097152) (hf : feasible m = true) :
    certId m < 64 ∧ maskOfId (certId m) = m := by native_decide +revert

def p2 (n : Int) : Int := (n-1)*n
def p3 (n : Int) : Int := (n-1)*n*(n+1)
def p4 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)
def p5 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)*(n+3)
def p6 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)*(n+3)*(n+4)
def p7 (n : Int) : Int := (n-1)*n*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)

def sourceScale (m : Nat) (n : Int) : Int :=
  -5040*(n-1)*n - 7*p6 n
  + 17640*p2 n*x m 5
  - 2520*p2 n*(n+6)*x m 4
  + 5880*p3 n*x m 10
  - 840*p3 n*(n+6)*x m 9
  + 1470*p4 n*x m 14
  - 210*p4 n*(n+6)*x m 13
  + 294*p5 n*x m 17
  - 42*p5 n*(n+6)*x m 16
  + 49*p6 n*x m 19
  - 7*p6 n*(n+6)*x m 18
  + 7*p7 n*x m 20

def evalCert (t : Int) : List Nat → Int
  | [] => 0
  | c::cs => c + t * evalCert t cs

def coeffs : Nat → List Nat
  | 0 => [4939200,3117576,827218,117705,9415,399,7]
  | 1 => [3951360,2852976,809578,117705,9415,399,7]
  | 2 => [5927040,3523296,882658,120225,9415,399,7]
  | 3 => [5927040,3523296,882658,120225,9415,399,7]
  | 4 => [5927040,3523296,882658,120225,9415,399,7]
  | 5 => [5927040,3523296,882658,120225,9415,399,7]
  | 6 => [5927040,3523296,882658,120225,9415,399,7]
  | 7 => [2963520,2400216,741538,114345,9415,399,7]
  | 8 => [2963520,2400216,741538,114345,9415,399,7]
  | 9 => [2963520,2400216,741538,114345,9415,399,7]
  | 10 => [2963520,2400216,741538,114345,9415,399,7]
  | 11 => [2963520,2400216,741538,114345,9415,399,7]
  | 12 => [8890560,5069736,1184218,146265,10255,399,7]
  | 13 => [8890560,5069736,1184218,146265,10255,399,7]
  | 14 => [8890560,5069736,1184218,146265,10255,399,7]
  | 15 => [8890560,5069736,1184218,146265,10255,399,7]
  | 16 => [8890560,5069736,1184218,146265,10255,399,7]
  | 17 => [8890560,5069736,1184218,146265,10255,399,7]
  | 18 => [8890560,5069736,1184218,146265,10255,399,7]
  | 19 => [8890560,5069736,1184218,146265,10255,399,7]
  | 20 => [8890560,5069736,1184218,146265,10255,399,7]
  | 21 => [8890560,5069736,1184218,146265,10255,399,7]
  | 22 => [1481760,1521156,550648,96285,8785,399,7]
  | 23 => [1481760,1521156,550648,96285,8785,399,7]
  | 24 => [1481760,1521156,550648,96285,8785,399,7]
  | 25 => [1481760,1521156,550648,96285,8785,399,7]
  | 26 => [1481760,1521156,550648,96285,8785,399,7]
  | 27 => [1481760,1521156,550648,96285,8785,399,7]
  | 28 => [1481760,1521156,550648,96285,8785,399,7]
  | 29 => [1481760,1521156,550648,96285,8785,399,7]
  | 30 => [1481760,1521156,550648,96285,8785,399,7]
  | 31 => [1481760,1521156,550648,96285,8785,399,7]
  | 32 => [16299360,9676716,2324728,286755,18865,609,7]
  | 33 => [16299360,9676716,2324728,286755,18865,609,7]
  | 34 => [16299360,9676716,2324728,286755,18865,609,7]
  | 35 => [16299360,9676716,2324728,286755,18865,609,7]
  | 36 => [16299360,9676716,2324728,286755,18865,609,7]
  | 37 => [16299360,9676716,2324728,286755,18865,609,7]
  | 38 => [16299360,9676716,2324728,286755,18865,609,7]
  | 39 => [16299360,9676716,2324728,286755,18865,609,7]
  | 40 => [16299360,9676716,2324728,286755,18865,609,7]
  | 41 => [16299360,9676716,2324728,286755,18865,609,7]
  | 42 => [0,388080,221158,50085,5635,315,7]
  | 43 => [0,388080,221158,50085,5635,315,7]
  | 44 => [0,388080,221158,50085,5635,315,7]
  | 45 => [0,388080,221158,50085,5635,315,7]
  | 46 => [0,388080,221158,50085,5635,315,7]
  | 47 => [0,388080,221158,50085,5635,315,7]
  | 48 => [0,388080,221158,50085,5635,315,7]
  | 49 => [0,388080,221158,50085,5635,315,7]
  | 50 => [0,388080,221158,50085,5635,315,7]
  | 51 => [0,388080,221158,50085,5635,315,7]
  | 52 => [32598720,21293832,5755246,823935,65905,2793,49]
  | 53 => [32598720,21293832,5755246,823935,65905,2793,49]
  | 54 => [32598720,21293832,5755246,823935,65905,2793,49]
  | 55 => [32598720,21293832,5755246,823935,65905,2793,49]
  | 56 => [32598720,21293832,5755246,823935,65905,2793,49]
  | 57 => [0]
  | 58 => [0]
  | 59 => [0]
  | 60 => [0]
  | 61 => [0]
  | 62 => [65197440,47244624,14552468,2470048,249515,15001,497,7]
  | 63 => [4656960,3041976,822178,117705,9415,399,7]
  | _ => [0]

def gapPoly (i : Nat) (n : Int) : Int := evalCert (n - 8) (coeffs i)

theorem evalCert_nonneg {t : Int} (ht : 0 ≤ t) (cs : List Nat) : 0 ≤ evalCert t cs := by
  induction cs with
  | nil => simp [evalCert]
  | cons c cs ih => simp only [evalCert]; positivity

theorem gap_identity (i : Nat) (hi : i < 64) (n : Int) :
    -sourceScale (maskOfId i) n = gapPoly i n := by
  interval_cases i <;> norm_num [sourceScale, maskOfId, gapPoly, coeffs, evalCert, x, p2, p3, p4, p5, p6, p7, Nat.testBit] <;> ring

theorem boolean_nonneg (m : Nat) (hm : m < 2097152) (hf : feasible m = true)
    (n : Int) (hn : 8 ≤ n) : sourceScale m n ≤ 0 := by
  have hc := cert_complete m hm hf
  have hg := gap_identity (certId m) hc.1 n
  rw [hc.2] at hg
  have ht : 0 ≤ n - 8 := by omega
  have hp : 0 ≤ gapPoly (certId m) n := evalCert_nonneg ht _
  omega

end Q7

end GeneralProfilesBoolean

#print axioms GeneralProfilesBoolean.Q6.boolean_nonneg
#print axioms GeneralProfilesBoolean.Q7.boolean_nonneg
