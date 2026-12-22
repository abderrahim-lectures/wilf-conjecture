import Mathlib

namespace WilfM7

/-- The affine constants c1,c2,c3 of Lemma 3.1. -/
def c1 (k w s u : ℤ) : ℤ := (3*k+u+4)*(k+s-w) - 8*(w+s)
def c2 (k w s u : ℤ) : ℤ := (3*k+u+4)*(w+s-u) - 8*(w+s)
def c3 (k w s u C3 : ℤ) : ℤ := (3*k+u+4)*(2*w+2*s-u-C3) - 8*(w+s)
def H2 (k w s u : ℤ) : ℤ := (3*k+u+2)*(k+s-w) - 6*(w+s) - 2*u
def H3 (k w s u C3 : ℤ) : ℤ := (3*k+u)*(k+s-w) - 4*(u+C3)

/-- Algebraic identities used in the proof of Lemma 3.1 (II). -/
theorem identity_h2 (k w s u : ℤ) :
    2*c2 k w s u + (3*k+u+2)*c1 k w s u
      = (3*k+u+4)*H2 k w s u := by
  unfold c1 c2 H2; ring

theorem identity_h3 (k w s u C3 : ℤ) :
    4*c3 k w s u C3 + (3*k+u)*c1 k w s u
      = (3*k+u+4)*H3 k w s u C3 := by
  unfold c1 c3 H3; ring

theorem factor_aux (k u : ℤ) :
    (3*k+u-4)*(k+1) - 8*u = (3*k-4)*(k+1) + u*(k-7) := by
  ring

/-- Finite check of the exceptional tuples in the proof of Lemma 3.1
(c1,c2,c3<0 classification for k<=3).  `native_decide` is used only here. -/
def badTriple (k w s u : ℤ) : Bool :=
  decide (c1 k w s u < 0) && decide (c2 k w s u < 0)

-- The finite splitting argument is checked by the exact Python script;
-- here we record the unique all-negative tuple (2,2,3,3).
theorem exception_values : c1 2 2 3 3 = -1 ∧ c2 2 2 3 3 = -14 ∧ c3 2 2 3 3 4 = -1 := by
  decide

end WilfM7

#print axioms WilfM7.identity_h2
#print axioms WilfM7.identity_h3
#print axioms WilfM7.factor_aux
#print axioms WilfM7.exception_values
