import NumericalSemigroup.Paper33LB2
import NumericalSemigroup.Paper33FiniteDefs

/-!
# Paper 33, Proposition `prop:lb2matching`

Packages the two-box complement matching inequality `LB2_bound` of
`Paper33LB2` into the exact Proposition statement of the paper, and proves
the RIT criterion when some ordered pair of corners reaches
`ceil((m-4)/2)`.  No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

/-- The box `B_w = {u : 0 ≤ u ≤ w}` of `Paper33LB2` equals the explicit
coordinate box `faBox3 w.x w.y w.z`. -/
lemma box_eq_box3 (w : P3) : box w = faBox3 w.x w.y w.z := by
  ext u
  rw [mem_box, faMemBox3]
  simp [ple]

/-- Paper 33, Proposition `prop:lb2matching`: the two-box complement matching
bound and the RIT criterion. -/
theorem prop_lb2matching (X : Finset P3) (hX : IsDivset X) {wi wj : P3}
    (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) (hne : wi ≠ wj) :
    (box wi).card - 2 + ((loopSet X) \ box wi).card + (Eset X wi wj).card ≤ vm X ∧
    (∀ (m : ℕ), X.card = m → n1 X = 3 →
      2 * ((box wi).card - 2 + ((loopSet X) \ box wi).card + (Eset X wi wj).card) ≥ m - 4 →
      4 * vm X ≥ 2 * Dcount X) := by
  constructor
  · exact LB2_bound X hX hwi hwj hne
  · intro m hm hn1 hlb
    have hbound := LB2_bound X hX hwi hwj hne
    have hpart := card_degree_partition hX
    have hD : Dcount X = m - 4 := by
      rw [hn1] at hpart
      omega
    omega

end NumericalSemigroup.Paper33
