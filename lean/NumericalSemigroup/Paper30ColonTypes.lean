/-! Certificate data types for the Paper 30 `prop:colon-wall` scan. -/

namespace NumericalSemigroup
namespace Paper30ColonWall

/-- Certificate for one `(S,w,b)` case: generators of the colon ideal
`(I^(w) : y_b)` and bases of the two finite quotients.  Pairs are
`(degree, exponent)`. -/
structure CaseCert where
  b : Nat
  gensCol : List (Nat × Nat)
  basisLhs : List (Nat × Nat)
  basisRhs : List (Nat × Nat)
deriving DecidableEq, Repr, Inhabited

/-- Certificate for one `w` level: generators of `I^(w)`. -/
structure WCert where
  w : Nat
  gensI : List (Nat × Nat)
  cases : List CaseCert
deriving DecidableEq, Repr, Inhabited

/-- Certificate for one Kunz code `(m,k)`. -/
structure CodeCert where
  m : Nat
  k : List Nat
  ws : List WCert
deriving DecidableEq, Repr, Inhabited

end Paper30ColonWall
end NumericalSemigroup
