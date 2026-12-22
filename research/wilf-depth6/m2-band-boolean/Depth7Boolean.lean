import Mathlib
set_option maxHeartbeats 4000000

-- Exact Boolean certificate for the normalized depth-7 band relaxation.
namespace Depth7Boolean

def b (m i : Nat) : Nat := if m.testBit i then 1 else 0
def x (m i : Nat) : Int := if m.testBit i then 1 else 0

def feasible (m : Nat) : Bool :=
  decide (b m 0 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 1 ≤ b m 1) &&
    decide (b m 2 ≤ b m 3) &&
    decide (b m 3 ≤ b m 4) &&
    decide (b m 4 ≤ b m 4) &&
    decide (b m 4 ≤ b m 4) &&
    decide (b m 5 ≤ b m 6) &&
    decide (b m 6 ≤ b m 7) &&
    decide (b m 7 ≤ b m 8) &&
    decide (b m 9 ≤ b m 10) &&
    decide (b m 10 ≤ b m 11) &&
    decide (b m 12 ≤ b m 13) &&
    decide (b m 2 ≤ b m 0) &&
    decide (b m 3 ≤ b m 1) &&
    decide (b m 4 ≤ b m 1) &&
    decide (b m 4 ≤ b m 1) &&
    decide (b m 4 ≤ b m 1) &&
    decide (b m 5 ≤ b m 2) &&
    decide (b m 6 ≤ b m 3) &&
    decide (b m 7 ≤ b m 4) &&
    decide (b m 8 ≤ b m 4) &&
    decide (b m 9 ≤ b m 5) &&
    decide (b m 10 ≤ b m 6) &&
    decide (b m 11 ≤ b m 7) &&
    decide (b m 12 ≤ b m 9) &&
    decide (b m 13 ≤ b m 10) &&
    decide (b m 14 ≤ b m 12)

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
  | 8 => 274
  | 9 => 275
  | 10 => 282
  | 11 => 283
  | 12 => 287
  | 13 => 402
  | 14 => 403
  | 15 => 410
  | 16 => 411
  | 17 => 415
  | 18 => 474
  | 19 => 475
  | 20 => 479
  | 21 => 511
  | 22 => 2450
  | 23 => 2451
  | 24 => 2458
  | 25 => 2459
  | 26 => 2463
  | 27 => 2522
  | 28 => 2523
  | 29 => 2527
  | 30 => 2559
  | 31 => 3546
  | 32 => 3547
  | 33 => 3551
  | 34 => 3583
  | 35 => 4095
  | 36 => 11738
  | 37 => 11739
  | 38 => 11743
  | 39 => 11775
  | 40 => 12287
  | 41 => 16383
  | 42 => 32767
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
  if m = 274 then 8 else
  if m = 275 then 9 else
  if m = 282 then 10 else
  if m = 283 then 11 else
  if m = 287 then 12 else
  if m = 402 then 13 else
  if m = 403 then 14 else
  if m = 410 then 15 else
  if m = 411 then 16 else
  if m = 415 then 17 else
  if m = 474 then 18 else
  if m = 475 then 19 else
  if m = 479 then 20 else
  if m = 511 then 21 else
  if m = 2450 then 22 else
  if m = 2451 then 23 else
  if m = 2458 then 24 else
  if m = 2459 then 25 else
  if m = 2463 then 26 else
  if m = 2522 then 27 else
  if m = 2523 then 28 else
  if m = 2527 then 29 else
  if m = 2559 then 30 else
  if m = 3546 then 31 else
  if m = 3547 then 32 else
  if m = 3551 then 33 else
  if m = 3583 then 34 else
  if m = 4095 then 35 else
  if m = 11738 then 36 else
  if m = 11739 then 37 else
  if m = 11743 then 38 else
  if m = 11775 then 39 else
  if m = 12287 then 40 else
  if m = 16383 then 41 else
  if m = 32767 then 42 else
  43

theorem cert_complete (m : Nat) (hm : m < 32768) (hf : feasible m = true) :
    certId m < 43 ∧ maskOfId (certId m) = m := by native_decide +revert

def p2 (n : Int) : Int := n*(n-1)
def p3 (n : Int) : Int := n*(n-1)*(n+1)
def p4 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)
def p5 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)*(n+3)
def p6 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)*(n+3)*(n+4)
def p7 (n : Int) : Int := n*(n-1)*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)

def phiScale (n : Int) : Int :=
  30240*n*(n-1) + (2520)*p2 n*(n*(4)-7) + (840)*p3 n*(n*(3)-7) + (210)*p4 n*(n*(2)-7) + (42)*p5 n*(n*(1)-7) + (7)*p6 n*(n*(0)-7)

def sourceScale (m : Nat) (n : Int) : Int :=
  30240*n*(n-1)
  + 2520*p2 n*(1*n)*x m 0
  + 2520*p2 n*(-7+4*n)*x m 1
  + 840*p3 n*(1*n)*x m 2
  + 840*p3 n*(1*n)*x m 3
  + 840*p3 n*(-7+2*n)*x m 4
  + 210*p4 n*(1*n)*x m 5
  + 210*p4 n*(1*n)*x m 6
  + 210*p4 n*(1*n)*x m 7
  + 210*p4 n*(-7)*x m 8
  + 42*p5 n*(1*n)*x m 9
  + 42*p5 n*(1*n)*x m 10
  + 42*p5 n*(-7)*x m 11
  + 7*p6 n*(1*n)*x m 12
  + 7*p6 n*(-7)*x m 13
  + 1*p7 n*(-7)*x m 14

def gapSource (i : Nat) (n : Int) : Int := sourceScale (maskOfId i) n - phiScale n

def evalCert (t : Int) : List Nat → Int
  | [] => 0
  | c::cs => c + t * evalCert t cs

def coeffs : Nat → List Nat
  | 0 => [75600,126756,60928,11655,2065,189,7]
  | 1 => [80640,154476,93688,21735,2065,189,7]
  | 2 => [90720,174636,106288,24255,2065,189,7]
  | 3 => [65520,136836,97048,29295,3745,189,7]
  | 4 => [75600,156996,109648,31815,3745,189,7]
  | 5 => [75600,160356,116368,36015,4585,189,7]
  | 6 => [85680,180516,128968,38535,4585,189,7]
  | 7 => [95760,204036,148288,45255,5425,189,7]
  | 8 => [30240,63336,45598,14595,2275,189,7]
  | 9 => [40320,83496,58198,17115,2275,189,7]
  | 10 => [40320,86856,64918,21315,3115,189,7]
  | 11 => [50400,107016,77518,23835,3115,189,7]
  | 12 => [60480,130536,96838,30555,3955,189,7]
  | 13 => [40320,89376,70798,26145,4795,399,7]
  | 14 => [50400,109536,83398,28665,4795,399,7]
  | 15 => [50400,112896,90118,32865,5635,399,7]
  | 16 => [60480,133056,102718,35385,5635,399,7]
  | 17 => [70560,156576,122038,42105,6475,399,7]
  | 18 => [60480,138936,115318,44415,8155,609,7]
  | 19 => [70560,159096,127918,46935,8155,609,7]
  | 20 => [80640,182616,147238,53655,8995,609,7]
  | 21 => [90720,208656,172438,65205,11515,819,7]
  | 22 => [5040,8820,4648,1155,385,105,7]
  | 23 => [15120,28980,17248,3675,385,105,7]
  | 24 => [15120,32340,23968,7875,1225,105,7]
  | 25 => [25200,52500,36568,10395,1225,105,7]
  | 26 => [35280,76020,55888,17115,2065,105,7]
  | 27 => [25200,58380,49168,19425,3745,315,7]
  | 28 => [35280,78540,61768,21945,3745,315,7]
  | 29 => [45360,102060,81088,28665,4585,315,7]
  | 30 => [55440,128100,106288,40215,7105,525,7]
  | 31 => [35280,86436,79576,36015,8575,1029,49]
  | 32 => [45360,106596,92176,38535,8575,1029,49]
  | 33 => [55440,130116,111496,45255,9415,1029,49]
  | 34 => [65520,156156,136696,56805,11935,1239,49]
  | 35 => [75600,184212,167104,73395,16765,1953,91]
  | 36 => [0]
  | 37 => [10080,20160,12600,2520]
  | 38 => [20160,43680,31920,9240,840]
  | 39 => [30240,69720,57120,20790,3360,210]
  | 40 => [40320,97776,87528,37380,8190,924,42]
  | 41 => [50400,127512,122612,59038,15785,2443,203,7]
  | 42 => [15120,36036,30688,11655,2065,189,7]
  | _ => [0]

def gapPoly (i : Nat) (n : Int) : Int := evalCert (n-2) (coeffs i)

theorem evalCert_nonneg {t : Int} (ht : 0 ≤ t) (cs : List Nat) : 0 ≤ evalCert t cs := by
  induction cs with
  | nil => simp [evalCert]
  | cons c cs ih => simp only [evalCert]; positivity

theorem gap_identity (i : Nat) (hi : i < 43) (n : Int) :
    gapSource i n = gapPoly i n := by
  interval_cases i <;> norm_num [gapSource, sourceScale, phiScale, maskOfId, gapPoly, coeffs, evalCert, x,p2, p3, p4, p5, p6, p7, Nat.testBit] <;> ring

theorem boolean_gap_nonneg (m : Nat) (hm : m < 32768) (hf : feasible m = true)
    (n : Int) (hn : 2 ≤ n) : phiScale n ≤ sourceScale m n := by
  have hc := cert_complete m hm hf
  have hg := gap_identity (certId m) hc.1 n
  dsimp [gapSource] at hg
  rw [hc.2] at hg
  have ht : 0 ≤ n - 2 := by omega
  have hp : 0 ≤ gapPoly (certId m) n := evalCert_nonneg ht _
  omega

end Depth7Boolean
