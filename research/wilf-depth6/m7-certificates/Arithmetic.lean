import Mathlib

/-! Exact arithmetic for the concentrated depth-six bound.
The numerical-semigroup input is stated and proved in `proof.md`; this file
kernel-checks the rational affine identities and the large-n coefficient signs.
No numerical semigroup or Macaulay theorem is asserted as a Lean axiom here. -/

namespace Depth6

def bi2 (n : ℚ) : ℚ := n*(n-1)/2
def bi3 (n : ℚ) : ℚ := (n+1)*n*(n-1)/6
def bi4 (n : ℚ) : ℚ := (n+2)*(n+1)*n*(n-1)/24
def bi5 (n : ℚ) : ℚ := (n+3)*(n+2)*(n+1)*n*(n-1)/120
def bi6 (n : ℚ) : ℚ := (n+4)*(n+3)*(n+2)*(n+1)*n*(n-1)/720

def Phi (n : ℚ) : ℚ :=
  5*n*(n-1)+(3*n-6)*bi2 n+(2*n-6)*bi3 n+(n-6)*bi4 n-6*bi5 n

def F (n a b c d e f g h i j k : ℚ) : ℚ :=
  5*n*(n-1)+(4*n-6)*a+(3*n-6)*(b+c)+(2*n-6)*(d+f)
    +(n-6)*(e+g+h)-6*(i+j+k)

def tt (n : ℚ) : ℚ := 3*(n-2)/(n+1)
def uu (n : ℚ) : ℚ := (2*n^2+5*n-24)/((n+1)*(n+2))
def vv (n : ℚ) : ℚ := (n+4*uu n)/(n+3)

theorem large_identity (n a b c d e f g h i j k : ℚ) (hn : 20 ≤ n) :
    F n a b c d e f g h i j k - Phi n =
      6*(bi4 n-f-g-i) + (6-5*vv n)*(bi5 n-h-j)
      + (4/5 : ℚ)*((n+3)*f-5*h) + ((n+4)*h-6*k)
      + tt n*((n+1)*(a+b)-3*(c+d))
      + uu n*((n+2)*(c+d)-4*(f+g))
      + vv n*((n+3)*(f+g)-5*(h+j))
      + n*a+n*c+(n-6)*e+((n-12)/5)*f := by
  have h1 : n+1 ≠ 0 := by linarith
  have h2 : n+2 ≠ 0 := by linarith
  have h3 : n+3 ≠ 0 := by linarith
  simp only [F, Phi, bi2, bi3, bi4, bi5, tt, uu, vv]
  field_simp [h1, h2, h3]
  ring

theorem large_v_formula (n : ℚ) (hn : 20 ≤ n) :
    vv n = (n-2)*(n^2+13*n+48)/((n+1)*(n+2)*(n+3)) := by
  have h1 : n+1 ≠ 0 := by linarith
  have h2 : n+2 ≠ 0 := by linarith
  have h3 : n+3 ≠ 0 := by linarith
  simp only [vv, uu]
  field_simp [h1, h2, h3]
  ring

theorem large_r_formula (n : ℚ) (hn : 20 ≤ n) :
    6-5*vv n = (n^3-19*n^2-44*n+516)/((n+1)*(n+2)*(n+3)) := by
  have h1 : n+1 ≠ 0 := by linarith
  have h2 : n+2 ≠ 0 := by linarith
  have h3 : n+3 ≠ 0 := by linarith
  simp only [vv, uu]
  field_simp [h1, h2, h3]
  ring

theorem large_coefficients_nonneg (n : ℚ) (hn : 20 ≤ n) :
    0 ≤ tt n ∧ 0 ≤ uu n ∧ 0 ≤ vv n ∧ 0 ≤ 6-5*vv n := by
  have hn0 : 0 ≤ n := by linarith
  have hn20 : 0 ≤ n-20 := by linarith
  have hden1 : 0 ≤ n+1 := by linarith
  have hden2 : 0 ≤ n+2 := by linarith
  have hden3 : 0 ≤ n+3 := by linarith
  have ht : 0 ≤ tt n := by
    simp only [tt]
    exact div_nonneg (by linarith) hden1
  have hu : 0 ≤ uu n := by
    simp only [uu]
    apply div_nonneg
    · nlinarith [sq_nonneg n]
    · positivity
  have hv : 0 ≤ vv n := by
    rw [large_v_formula n hn]
    apply div_nonneg
    · have hp : 0 ≤ n^2+13*n+48 := by nlinarith [sq_nonneg n]
      exact mul_nonneg (by linarith) hp
    · positivity
  have hr : 0 ≤ 6-5*vv n := by
    rw [large_r_formula n hn]
    apply div_nonneg
    · have hid : n^3-19*n^2-44*n+516 =
          36+(n-20)*(396+41*(n-20)+(n-20)^2) := by ring
      rw [hid]
      positivity
    · positivity
  exact ⟨ht, hu, hv, hr⟩

theorem small_2 (a b c d e f g h i j k : ℚ) :
    F 2 a b c d e f g h i j k - Phi 2 =
      (4 : ℚ)*(bi3 2-c-d-e)
      + (6 : ℚ)*(bi4 2-f-g-i)
      + (2 : ℚ)*(bi5 2-h-j)
      + (2/3 : ℚ)*((2+1)*a-3*c)
      + (1 : ℚ)*((2+2)*c-4*f)
      + (6/5 : ℚ)*((2+3)*f-5*h)
      + (4/3 : ℚ)*((2+4)*h-6*k)
      + (1/2 : ℚ)*((2+2)*(c+d)-4*(f+g))
      + (4/5 : ℚ)*((2+3)*(f+g)-5*(h+j))
      + (2 : ℚ)*k := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_3 (a b c d e f g h i j k : ℚ) :
    F 3 a b c d e f g h i j k - Phi 3 =
      (3/4 : ℚ)*(bi3 3-c-d-e)
      + (6 : ℚ)*(bi4 3-f-g-i)
      + (3/2 : ℚ)*(bi5 3-h-j)
      + (9/20 : ℚ)*((3+2)*c-4*f)
      + (4/5 : ℚ)*((3+3)*f-5*h)
      + (1 : ℚ)*((3+4)*h-6*k)
      + (3/5 : ℚ)*((3+2)*(c+d)-4*(f+g))
      + (9/10 : ℚ)*((3+3)*(f+g)-5*(h+j))
      + (3/4 : ℚ)*((3+1)*(a+b)-3*(c+d+e))
      + (3 : ℚ)*a
      + (3/4 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_4 (a b c d e f g h i j k : ℚ) :
    F 4 a b c d e f g h i j k - Phi 4 =
      (6 : ℚ)*(bi4 4-f-g-i)
      + (10/21 : ℚ)*(bi5 4-h-j)
      + (2/5 : ℚ)*((4+2)*c-4*f)
      + (4/5 : ℚ)*((4+3)*f-5*h)
      + (1 : ℚ)*((4+4)*h-6*k)
      + (14/15 : ℚ)*((4+2)*(c+d)-4*(f+g))
      + (116/105 : ℚ)*((4+3)*(f+g)-5*(h+j))
      + (6/5 : ℚ)*((4+1)*(a+b)-3*(c+d+e))
      + (4 : ℚ)*a
      + (8/5 : ℚ)*c
      + (8/5 : ℚ)*e := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_5 (a b c d e f g h i j k : ℚ) :
    F 5 a b c d e f g h i j k - Phi 5 =
      (201/35 : ℚ)*(bi4 5-f-g-i)
      + (7/20 : ℚ)*((5+2)*c-4*f)
      + (4/5 : ℚ)*((5+3)*f-5*h)
      + (1 : ℚ)*((5+4)*h-6*k)
      + (61/60 : ℚ)*((5+1)*(a+b)-3*(c+d))
      + (23/20 : ℚ)*((5+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((5+3)*(f+g)-5*(h+j))
      + (29/60 : ℚ)*((5+1)*(a+b)-3*(c+d+e))
      + (9/140 : ℚ)*((5+2)*(c+d+e)-4*(f+g+i))
      + (5 : ℚ)*a
      + (51/20 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_6 (a b c d e f g h i j k : ℚ) :
    F 6 a b c d e f g h i j k - Phi 6 =
      (183/35 : ℚ)*(bi4 6-f-g-i)
      + (3/10 : ℚ)*((6+2)*c-4*f)
      + (4/5 : ℚ)*((6+3)*f-5*h)
      + (1 : ℚ)*((6+4)*h-6*k)
      + (6/5 : ℚ)*((6+1)*(a+b)-3*(c+d))
      + (6/5 : ℚ)*((6+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((6+3)*(f+g)-5*(h+j))
      + (18/35 : ℚ)*((6+1)*(a+b)-3*(c+d+e))
      + (27/140 : ℚ)*((6+2)*(c+d+e)-4*(f+g+i))
      + (6 : ℚ)*a
      + (18/5 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_7 (a b c d e f g h i j k : ℚ) :
    F 7 a b c d e f g h i j k - Phi 7 =
      (89/18 : ℚ)*(bi4 7-f-g-i)
      + (1/4 : ℚ)*((7+2)*c-4*f)
      + (4/5 : ℚ)*((7+3)*f-5*h)
      + (1 : ℚ)*((7+4)*h-6*k)
      + (7/9 : ℚ)*((7+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((7+3)*(f+g)-5*(h+j))
      + (15/8 : ℚ)*((7+1)*(a+b)-3*(c+d+e))
      + (53/72 : ℚ)*((7+2)*(c+d+e)-4*(f+g+i))
      + (7 : ℚ)*a
      + (19/4 : ℚ)*c
      + (17/9 : ℚ)*i := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_8 (a b c d e f g h i j k : ℚ) :
    F 8 a b c d e f g h i j k - Phi 8 =
      (24/5 : ℚ)*(bi4 8-f-g-i)
      + (1/5 : ℚ)*((8+2)*c-4*f)
      + (4/5 : ℚ)*((8+3)*f-5*h)
      + (1 : ℚ)*((8+4)*h-6*k)
      + (5/3 : ℚ)*((8+1)*(a+b)-3*(c+d))
      + (13/10 : ℚ)*((8+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((8+3)*(f+g)-5*(h+j))
      + (1/3 : ℚ)*((8+1)*(a+b)-3*(c+d+e))
      + (3/10 : ℚ)*((8+2)*(c+d+e)-4*(f+g+i))
      + (8 : ℚ)*a
      + (6 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_9 (a b c d e f g h i j k : ℚ) :
    F 9 a b c d e f g h i j k - Phi 9 =
      (261/55 : ℚ)*(bi4 9-f-g-i)
      + (3/20 : ℚ)*((9+2)*c-4*f)
      + (4/5 : ℚ)*((9+3)*f-5*h)
      + (1 : ℚ)*((9+4)*h-6*k)
      + (27/20 : ℚ)*((9+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((9+3)*(f+g)-5*(h+j))
      + (21/10 : ℚ)*((9+1)*(a+b)-3*(c+d+e))
      + (69/220 : ℚ)*((9+2)*(c+d+e)-4*(f+g+i))
      + (9 : ℚ)*a
      + (147/20 : ℚ)*c
      + (117/20 : ℚ)*e := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_10 (a b c d e f g h i j k : ℚ) :
    F 10 a b c d e f g h i j k - Phi 10 =
      (82/33 : ℚ)*(bi4 10-f-g-i)
      + (34/39 : ℚ)*(bi5 10-h-j)
      + (1/10 : ℚ)*((10+2)*c-4*f)
      + (4/5 : ℚ)*((10+3)*f-5*h)
      + (1 : ℚ)*((10+4)*h-6*k)
      + (5/6 : ℚ)*((10+2)*(c+d)-4*(f+g))
      + (40/39 : ℚ)*((10+3)*(f+g)-5*(h+j))
      + (24/11 : ℚ)*((10+1)*(a+b)-3*(c+d+e))
      + (29/33 : ℚ)*((10+2)*(c+d+e)-4*(f+g+i))
      + (10 : ℚ)*a
      + (44/5 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_11 (a b c d e f g h i j k : ℚ) :
    F 11 a b c d e f g h i j k - Phi 11 =
      (31/13 : ℚ)*(bi4 11-f-g-i)
      + (157/182 : ℚ)*(bi5 11-h-j)
      + (1/20 : ℚ)*((11+2)*c-4*f)
      + (4/5 : ℚ)*((11+3)*f-5*h)
      + (1 : ℚ)*((11+4)*h-6*k)
      + (11/13 : ℚ)*((11+2)*(c+d)-4*(f+g))
      + (187/182 : ℚ)*((11+3)*(f+g)-5*(h+j))
      + (9/4 : ℚ)*((11+1)*(a+b)-3*(c+d+e))
      + (47/52 : ℚ)*((11+2)*(c+d+e)-4*(f+g+i))
      + (11 : ℚ)*a
      + (207/20 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_12 (a b c d e f g h i j k : ℚ) :
    F 12 a b c d e f g h i j k - Phi 12 =
      (30/13 : ℚ)*(bi4 12-f-g-i)
      + (6/7 : ℚ)*(bi5 12-h-j)
      + (4/5 : ℚ)*((12+3)*f-5*h)
      + (1 : ℚ)*((12+4)*h-6*k)
      + (6/7 : ℚ)*((12+2)*(c+d)-4*(f+g))
      + (36/35 : ℚ)*((12+3)*(f+g)-5*(h+j))
      + (30/13 : ℚ)*((12+1)*(a+b)-3*(c+d+e))
      + (12/13 : ℚ)*((12+2)*(c+d+e)-4*(f+g+i))
      + (12 : ℚ)*a
      + (12 : ℚ)*c := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_13 (a b c d e f g h i j k : ℚ) :
    F 13 a b c d e f g h i j k - Phi 13 =
      (236/105 : ℚ)*(bi4 13-f-g-i)
      + (41/48 : ℚ)*(bi5 13-h-j)
      + (4/5 : ℚ)*((13+3)*f-5*h)
      + (1 : ℚ)*((13+4)*h-6*k)
      + (13/15 : ℚ)*((13+2)*(c+d)-4*(f+g))
      + (247/240 : ℚ)*((13+3)*(f+g)-5*(h+j))
      + (33/14 : ℚ)*((13+1)*(a+b)-3*(c+d+e))
      + (197/210 : ℚ)*((13+2)*(c+d+e)-4*(f+g+i))
      + (13 : ℚ)*a
      + (13 : ℚ)*c
      + (1/5 : ℚ)*f := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_14 (a b c d e f g h i j k : ℚ) :
    F 14 a b c d e f g h i j k - Phi 14 =
      (11/5 : ℚ)*(bi4 14-f-g-i)
      + (29/34 : ℚ)*(bi5 14-h-j)
      + (4/5 : ℚ)*((14+3)*f-5*h)
      + (1 : ℚ)*((14+4)*h-6*k)
      + (7/8 : ℚ)*((14+2)*(c+d)-4*(f+g))
      + (35/34 : ℚ)*((14+3)*(f+g)-5*(h+j))
      + (12/5 : ℚ)*((14+1)*(a+b)-3*(c+d+e))
      + (19/20 : ℚ)*((14+2)*(c+d+e)-4*(f+g+i))
      + (14 : ℚ)*a
      + (14 : ℚ)*c
      + (2/5 : ℚ)*f := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_15 (a b c d e f g h i j k : ℚ) :
    F 15 a b c d e f g h i j k - Phi 15 =
      (147/68 : ℚ)*(bi4 15-f-g-i)
      + (29/34 : ℚ)*(bi5 15-h-j)
      + (4/5 : ℚ)*((15+3)*f-5*h)
      + (1 : ℚ)*((15+4)*h-6*k)
      + (15/17 : ℚ)*((15+2)*(c+d)-4*(f+g))
      + (35/34 : ℚ)*((15+3)*(f+g)-5*(h+j))
      + (39/16 : ℚ)*((15+1)*(a+b)-3*(c+d+e))
      + (261/272 : ℚ)*((15+2)*(c+d+e)-4*(f+g+i))
      + (15 : ℚ)*a
      + (15 : ℚ)*c
      + (3/5 : ℚ)*f := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_16 (a b c d e f g h i j k : ℚ) :
    F 16 a b c d e f g h i j k - Phi 16 =
      (4112/765 : ℚ)*(bi4 16-f-g-i)
      + (4/5 : ℚ)*((16+3)*f-5*h)
      + (1 : ℚ)*((16+4)*h-6*k)
      + (42/17 : ℚ)*((16+1)*(a+b)-3*(c+d))
      + (17/10 : ℚ)*((16+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((16+3)*(f+g)-5*(h+j))
      + (239/1530 : ℚ)*((16+2)*(c+d+e)-4*(f+g+i))
      + (16 : ℚ)*a
      + (16 : ℚ)*c
      + (611/85 : ℚ)*e
      + (4/5 : ℚ)*f := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_17 (a b c d e f g h i j k : ℚ) :
    F 17 a b c d e f g h i j k - Phi 17 =
      (105/19 : ℚ)*(bi4 17-f-g-i)
      + (17/20 : ℚ)*((17+3)*f-5*h)
      + (85/84 : ℚ)*((17+4)*h-6*k)
      + (5/2 : ℚ)*((17+1)*(a+b)-3*(c+d))
      + (7/4 : ℚ)*((17+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((17+3)*(f+g)-5*(h+j))
      + (9/76 : ℚ)*((17+2)*(c+d+e)-4*(f+g+i))
      + (17 : ℚ)*a
      + (17 : ℚ)*c
      + (35/4 : ℚ)*e
      + (1/14 : ℚ)*k := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_18 (a b c d e f g h i j k : ℚ) :
    F 18 a b c d e f g h i j k - Phi 18 =
      (108/19 : ℚ)*(bi4 18-f-g-i)
      + (6/7 : ℚ)*((18+3)*f-5*h)
      + (78/77 : ℚ)*((18+4)*h-6*k)
      + (48/19 : ℚ)*((18+1)*(a+b)-3*(c+d))
      + (9/5 : ℚ)*((18+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((18+3)*(f+g)-5*(h+j))
      + (3/38 : ℚ)*((18+2)*(c+d+e)-4*(f+g+i))
      + (18 : ℚ)*a
      + (18 : ℚ)*c
      + (198/19 : ℚ)*e
      + (6/77 : ℚ)*k := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

theorem small_19 (a b c d e f g h i j k : ℚ) :
    F 19 a b c d e f g h i j k - Phi 19 =
      (614/105 : ℚ)*(bi4 19-f-g-i)
      + (4/5 : ℚ)*((19+3)*f-5*h)
      + (1 : ℚ)*((19+4)*h-6*k)
      + (51/20 : ℚ)*((19+1)*(a+b)-3*(c+d))
      + (37/20 : ℚ)*((19+2)*(c+d)-4*(f+g))
      + (6/5 : ℚ)*((19+3)*(f+g)-5*(h+j))
      + (4/105 : ℚ)*((19+2)*(c+d+e)-4*(f+g+i))
      + (19 : ℚ)*a
      + (19 : ℚ)*c
      + (61/5 : ℚ)*e
      + (7/5 : ℚ)*f := by
  norm_num [F, Phi, bi2, bi3, bi4, bi5]
  ring

end Depth6
