import NumericalSemigroup.Paper28GoodDefs

namespace Wilf28
open NumericalSemigroup

/-- Gaps are precisely the natural numbers below the conductor not in `S`. -/
lemma NS_mem_gaps_iff (S : NumericalSemigroup.NS) {n : ℕ} :
    n ∈ S.gapsFinset ↔ n < S.conductor ∧ n ∉ S := by
  rw [S.mem_gapsFinset]
  constructor
  · intro hn
    refine ⟨?_, hn⟩
    have hle : n ≤ S.frob := S.le_frob hn
    unfold NumericalSemigroup.NS.conductor
    omega
  · intro h
    exact h.2

/-- `0` belongs to the left part `L = S ∩ [0,c)`. -/
lemma NS_zero_mem_L (S : NumericalSemigroup.NS) : (0 : ℕ) ∈ S.L := by
  rw [S.mem_L]
  exact ⟨S.zero_mem, S.conductor_pos⟩

/-- `genus(S) + |L(S)| = c(S)`. -/
theorem NS_genus_add_L_card (S : NumericalSemigroup.NS) :
    S.genus + S.L.card = S.conductor := by
  classical
  have hdisj : Disjoint S.L S.gapsFinset := by
    rw [Finset.disjoint_left]
    intro n hnL hnG
    have h1 := (S.mem_L).1 hnL
    have h2 := (S.mem_gapsFinset).1 hnG
    exact h2 h1.1
  have hunion : S.L ∪ S.gapsFinset = Finset.range S.conductor := by
    ext n
    rw [Finset.mem_union, S.mem_L, Finset.mem_range]
    constructor
    · rintro (⟨hn, hlt⟩ | hg)
      · exact hlt
      · have h := (NS_mem_gaps_iff S).1 hg
        exact h.1
    · intro hlt
      by_cases hn : n ∈ S
      · left; exact ⟨hn, hlt⟩
      · right; exact (NS_mem_gaps_iff S).2 ⟨hlt, hn⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hc
  unfold NumericalSemigroup.NS.genus
  omega

/-- `L.card = conductor - genus`. -/
lemma NS_L_card_eq (S : NumericalSemigroup.NS) :
    S.L.card = S.conductor - S.genus := by
  have h := NS_genus_add_L_card S
  omega

/-- Strong induction principle: every positive element of a numerical semigroup
is a finite sum of primitive elements.  We record the property with a list
certificate so it can be used without dependent choice on the expression tree. -/
def SumOfPrimitives (S : NumericalSemigroup.NS) (x : ℕ) : Prop :=
  x ∈ S ∧ 0 < x ∧ ∃ l : List ℕ, (∀ p ∈ l, p ∈ S.primitives) ∧ l.sum = x

lemma sumOfPrimitives_of_pos (S : NumericalSemigroup.NS) {x : ℕ}
    (hx : x ∈ S) (hpos : 0 < x) : SumOfPrimitives S x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
  by_cases hp : S.IsPrimitive x
  · refine ⟨hx, hpos, [x], ?_, by simp⟩
    intro p hp'
    simp at hp'
    subst hp'
    exact (S.mem_primitives).2 hp
  · have hnn : ¬ (∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z → x ≠ y + z) := by
      intro hall
      exact hp ⟨hx, hpos, hall⟩
    push_neg at hnn
    rcases hnn with ⟨y, z, hy, hz, hyp, hzp, hsum⟩
    have hyx : y < x := by omega
    have hzx : z < x := by omega
    obtain ⟨_, _, ly, hly, hsumy⟩ := ih y hyx hy hyp
    obtain ⟨_, _, lz, hlz, hsumz⟩ := ih z hzx hz hzp
    refine ⟨hx, hpos, ly ++ lz, ?_, ?_⟩
    · intro p hpmem
      rcases List.mem_append.mp hpmem with h | h
      · exact hly p h
      · exact hlz p h
    · simp [List.sum_append, hsumy, hsumz, hsum]

end Wilf28
