import Mathlib

/-!
# Arithmetic of the semigroup-tree transfer identity (member m2, direction d7)

Purely integer (arithmetic) components of Theorems 2 and 3 of `proof.md`.
The identities are stated for the integer invariants
`e, L, c, W, r, delta` with `W = e*L - c`, `e' = e - 1 + r`,
`L' = L + delta`, `c' = c + delta + 1`.
-/

namespace TreeArithmetic

/-- Exact transfer identity for one edge `P -> S = P \ {x}` of the semigroup
tree: `W' = W + (r-1)*L + (e' - 1)*delta - 1`. -/
theorem transfer_identity (e L c r delta e' L' c' W W' : ℤ)
    (hW : W = e * L - c) (hW' : W' = e' * L' - c')
    (he : e' = e - 1 + r) (hL : L' = L + delta) (hc : c' = c + delta + 1) :
    W' = W + (r - 1) * L + (e' - 1) * delta - 1 := by
  subst he; subst hL; subst hc; subst hW; subst hW'
  ring

/-- Parent-variable form: `W' = W + (r-1)*L + (e + r - 2)*delta - 1`. -/
theorem transfer_identity_parent (e L c r delta e' L' c' W W' : ℤ)
    (hW : W = e * L - c) (hW' : W' = e' * L' - c')
    (he : e' = e - 1 + r) (hL : L' = L + delta) (hc : c' = c + delta + 1) :
    W' = W + (r - 1) * L + (e + r - 2) * delta - 1 := by
  subst he; subst hL; subst hc; subst hW; subst hW'
  ring

/-- If `r = 2` then `W' ≥ 0` whenever `W ≥ 0`, `e ≥ 1`, `L ≥ 1`, `delta ≥ 0`. -/
theorem r_two_nonneg (e L c delta e' L' c' W W' : ℤ)
    (hW : W = e * L - c) (hW' : W' = e' * L' - c')
    (he : e' = e - 1 + 2) (hL : L' = L + delta) (hc : c' = c + delta + 1)
    (hW0 : 0 ≤ W) (he1 : 1 ≤ e) (hL1 : 1 ≤ L) (hd : 0 ≤ delta) : 0 ≤ W' := by
  rw [transfer_identity_parent e L c 2 delta e' L' c' W W' hW hW' he hL hc]
  nlinarith

/-- Edge classification for a minimal counterexample: if `W ≥ 0`, `W' < 0`,
`2 ≤ e`, `1 ≤ L`, `0 ≤ delta`, `0 ≤ r ≤ 2`, and the transfer identity holds,
then either `r = 0` and `W ≤ L - (e-2)*delta`, or `r = 1`, `delta = 0`, `W = 0`. -/
theorem minimal_counterexample_edges (e L c r delta e' L' c' W W' : ℤ)
    (hW : W = e * L - c) (hW' : W' = e' * L' - c')
    (he : e' = e - 1 + r) (hL : L' = L + delta) (hc : c' = c + delta + 1)
    (hW0 : 0 ≤ W) (hneg : W' < 0) (he2 : 2 ≤ e) (hL1 : 1 ≤ L) (hd : 0 ≤ delta)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    (r = 0 ∧ W ≤ L - (e - 2) * delta) ∨ (r = 1 ∧ delta = 0 ∧ W = 0) := by
  have h := transfer_identity_parent e L c r delta e' L' c' W W' hW hW' he hL hc
  interval_cases r
  · left
    constructor
    · rfl
    · have h0 : W' = W - L + (e - 2) * delta - 1 := by rw [h]; ring
      omega
  · right
    constructor
    · rfl
    · have h1 : W' = W + (e - 1) * delta - 1 := by rw [h]; ring
      have hmul : 0 ≤ (e - 1) * delta := mul_nonneg (by omega) hd
      have hdel : delta ≤ (e - 1) * delta := by
        have : 0 ≤ (e - 2) * delta := mul_nonneg (by omega) hd
        nlinarith
      constructor
      · omega
      · omega
  · exfalso
    have h2 : W' = W + L + e * delta - 1 := by rw [h]; ring
    have hmul : 0 ≤ e * delta := mul_nonneg (by omega) hd
    linarith

end TreeArithmetic

#print axioms TreeArithmetic.transfer_identity
#print axioms TreeArithmetic.transfer_identity_parent
#print axioms TreeArithmetic.r_two_nonneg
#print axioms TreeArithmetic.minimal_counterexample_edges
