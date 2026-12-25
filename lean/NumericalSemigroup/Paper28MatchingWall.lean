import Mathlib

/-!
# Paper 28: the value-level bipartite matching wall

This file formalizes the bipartite `b`-matching relaxation of the sparse
range (`thm:matchingwall`).  It defines the source-pair capacities and
target-deficit capacities attached to a partition `λ`, the admissible
pair-to-deficit relation, and the maximum integer `b`-matching value
`B_match`.  It proves the two parameter families F1 and F2 for every
`q ≥ 26`, together with the sharp boundary at `q = 24,25`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper28

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Multiplicity of a part in the list `λ`. -/
def lamCount (lam : List ℕ) (a : ℕ) : ℕ := lam.count a

/-- Distinct unordered source pairs `(a,b)` (`a ≤ b`) occurring in `λ`. -/
def sourcePairs (lam : List ℕ) : Finset (ℕ × ℕ) :=
  ((lam.toFinset ×ˢ lam.toFinset).filter (fun p => p.1 ≤ p.2))

/-- Source capacity of pair `(a,b)`: `C(n_a+1,2)` for `a=b`, and
`n_a n_b` for `a<b`. -/
def sourceCap (lam : List ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 = p.2 then
    lamCount lam p.1 * (lamCount lam p.1 + 1) / 2
  else
    lamCount lam p.1 * lamCount lam p.2

/-- Total source capacity over all distinct source pairs. -/
def sumSourceCaps (lam : List ℕ) : ℕ :=
  ∑ p ∈ sourcePairs lam, sourceCap lam p

/-- Target deficits: the distinct positive parts of `λ`, together with `0`. -/
def targetSet (lam : List ℕ) : Finset ℕ := insert 0 lam.toFinset

/-- Target capacity: `n_c` for a positive part `c`, and `z = m-1-|λ|`
for the zero deficit, where `|λ|` is the length of the list. -/
def targetCap (m : ℕ) (lam : List ℕ) (c : ℕ) : ℕ :=
  if c = 0 then m - 1 - lam.length else lamCount lam c

/-- Admissibility of matching a source pair `(a,b)` to a target deficit `c`.
The paper's condition is `c ∈ {s0-1,s0,s0+1}` with `s0=a+b-q`, and the
upper neighbour `s0+1` is allowed only when `a,b ≤ q-2`. -/
def bAllowed (q : ℕ) (p : ℕ × ℕ) (c : ℕ) : Prop :=
  (c : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) - (q : ℤ) - 1 ∨
  (c : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) - (q : ℤ) ∨
  ((c : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) - (q : ℤ) + 1 ∧
    p.1 ≤ q - 2 ∧ p.2 ≤ q - 2)

/-- An integer feasible `b`-matching flow: zero outside source pairs,
targets and admissible arcs, with row and column capacity bounds. -/
def IsBFlow (q m : ℕ) (lam : List ℕ)
    (f : (ℕ × ℕ) → ℕ → ℕ) : Prop :=
  (∀ p c, (p ∉ sourcePairs lam ∨ c ∉ targetSet lam ∨ ¬ bAllowed q p c) →
      f p c = 0) ∧
  (∀ p ∈ sourcePairs lam,
      (∑ c ∈ targetSet lam, f p c) ≤ sourceCap lam p) ∧
  (∀ c ∈ targetSet lam,
      (∑ p ∈ sourcePairs lam, f p c) ≤ targetCap m lam c)

/-- Total value of a flow. -/
def bFlowValue (lam : List ℕ) (f : (ℕ × ℕ) → ℕ → ℕ) : ℕ :=
  ∑ p ∈ sourcePairs lam, ∑ c ∈ targetSet lam, f p c

/-- The maximum integer bipartite `b`-matching value `B_match`. -/
def BMatching (q m : ℕ) (lam : List ℕ) : ℕ :=
  Nat.findGreatest
    (fun v => ∃ f : (ℕ × ℕ) → ℕ → ℕ, IsBFlow q m lam f ∧ bFlowValue lam f = v)
    (sumSourceCaps lam)

lemma zero_flow_isBFlow (q m : ℕ) (lam : List ℕ) :
    IsBFlow q m lam (fun _ _ => 0) := by
  constructor
  · intro p c h; rfl
  · constructor
    · intro p hp; simp
    · intro c hc; simp

lemma BMatching_spec (q m : ℕ) (lam : List ℕ) :
    ∃ f : (ℕ × ℕ) → ℕ → ℕ,
      IsBFlow q m lam f ∧ bFlowValue lam f = BMatching q m lam := by
  classical
  let P : ℕ → Prop := fun v =>
    ∃ f : (ℕ × ℕ) → ℕ → ℕ, IsBFlow q m lam f ∧ bFlowValue lam f = v
  have hspec : P (Nat.findGreatest P (sumSourceCaps lam)) :=
    Nat.findGreatest_spec (m := 0) (n := sumSourceCaps lam) (Nat.zero_le _)
      (by
        refine ⟨fun _ _ => 0, zero_flow_isBFlow q m lam, ?_⟩
        simp [bFlowValue])
  simpa [P, BMatching] using hspec

lemma flowValue_le_sumSourceCaps {q m : ℕ} {lam : List ℕ}
    {f : (ℕ × ℕ) → ℕ → ℕ} (hf : IsBFlow q m lam f) :
    bFlowValue lam f ≤ sumSourceCaps lam := by
  unfold bFlowValue sumSourceCaps
  exact Finset.sum_le_sum (fun p hp => hf.2.1 p hp)

lemma flowValue_le_BMatching {q m : ℕ} {lam : List ℕ}
    {f : (ℕ × ℕ) → ℕ → ℕ} (hf : IsBFlow q m lam f) :
    bFlowValue lam f ≤ BMatching q m lam := by
  classical
  unfold BMatching
  exact Nat.le_findGreatest (flowValue_le_sumSourceCaps hf)
    ⟨f, hf, rfl⟩

lemma BMatching_le_of_bound {q m K : ℕ} {lam : List ℕ}
    (h : ∀ f, IsBFlow q m lam f → bFlowValue lam f ≤ K) :
    BMatching q m lam ≤ K := by
  rcases BMatching_spec q m lam with ⟨f, hf, hval⟩
  rw [← hval]
  exact h f hf

/-! ## The two families F1 and F2 -/

/-- F1 partition `(q-2,3^3,2^5,1^5)`. -/
def f1List (q : ℕ) : List ℕ :=
  [q-2, 3,3,3, 2,2,2,2,2, 1,1,1,1,1]

/-- F2 partition `(q-2,3^4,2^5,1^5)`. -/
def f2List (q : ℕ) : List ℕ :=
  [q-2, 3,3,3,3, 2,2,2,2,2, 1,1,1,1,1]

lemma f1_length (q : ℕ) : (f1List q).length = 14 := by rfl
lemma f2_length (q : ℕ) : (f2List q).length = 15 := by rfl

lemma f1_sum_Δ (q : ℕ) (hq : 2 ≤ q) : (f1List q).sum = q + 22 := by
  have hq2 : q - 2 + 2 = q := by omega
  simp [f1List]
  omega

lemma f2_sum_Δ (q : ℕ) (hq : 2 ≤ q) : (f2List q).sum = q + 25 := by
  have hq2 : q - 2 + 2 = q := by omega
  simp [f2List]
  omega

lemma f1_values (q : ℕ) :
    (f1List q).toFinset = {q-2, 3, 2, 1} := by
  ext x
  simp [f1List, or_left_comm, or_assoc]

lemma f2_values (q : ℕ) :
    (f2List q).toFinset = {q-2, 3, 2, 1} := by
  ext x
  simp [f2List, or_left_comm, or_assoc]

lemma sourcePairs_f1 (q : ℕ) (hq : 6 ≤ q) :
    sourcePairs (f1List q) =
      {(1,1),(1,2),(1,3),(1,q-2),(2,2),(2,3),(2,q-2),(3,3),(3,q-2),(q-2,q-2)} := by
  ext p
  rcases p with ⟨a,b⟩
  simp only [sourcePairs, Finset.mem_filter, Finset.mem_product, f1_values q,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hle⟩
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals
      first
      | omega
      | (simp only [true_or, or_true, or_false])
      | simp
      | (right; right; right; right; right; right; right; right; right; exact ⟨rfl, rfl⟩)
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl⟩
    all_goals
      refine ⟨⟨?_, ?_⟩, by omega⟩ <;> simp

lemma sourcePairs_f2 (q : ℕ) (hq : 6 ≤ q) :
    sourcePairs (f2List q) =
      {(1,1),(1,2),(1,3),(1,q-2),(2,2),(2,3),(2,q-2),(3,3),(3,q-2),(q-2,q-2)} := by
  ext p
  rcases p with ⟨a,b⟩
  simp only [sourcePairs, Finset.mem_filter, Finset.mem_product, f2_values q,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hle⟩
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals
      first
      | omega
      | simp
      | (right; right; right; right; right; right; right; right; right; exact ⟨rfl, rfl⟩)
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl⟩
    all_goals
      refine ⟨⟨?_, ?_⟩, by omega⟩ <;> simp

lemma targetSet_f1 (q : ℕ) :
    targetSet (f1List q) = {0,1,2,3,q-2} := by
  ext x
  simp only [targetSet, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
    f1List, List.mem_cons, List.not_mem_nil, or_false]
  tauto

lemma targetSet_f2 (q : ℕ) :
    targetSet (f2List q) = {0,1,2,3,q-2} := by
  ext x
  simp only [targetSet, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
    f2List, List.mem_cons, List.not_mem_nil, or_false]
  tauto

lemma count_f1_qm2 (q : ℕ) (hq : 24 ≤ q) : lamCount (f1List q) (q-2) = 1 := by
  unfold lamCount f1List
  have h1 : ¬ q - 2 = 3 := by omega
  have h2 : ¬ q - 2 = 2 := by omega
  have h3 : ¬ q - 2 = 1 := by omega
  have h1' : ¬ (1 : ℕ) = q - 2 := by omega
  have h2' : ¬ (2 : ℕ) = q - 2 := by omega
  have h3' : ¬ (3 : ℕ) = q - 2 := by omega
  simp only [List.count_cons]
  simp [h1, h2, h3, h1', h2', h3']

lemma count_f1_3 (q : ℕ) (hq : 24 ≤ q) : lamCount (f1List q) 3 = 3 := by
  unfold lamCount f1List
  have hq3 : ¬ q - 2 = 3 := by omega
  have h3q : ¬ (3 : ℕ) = q - 2 := by omega
  simp only [List.count_cons]
  simp [hq3, h3q]

lemma count_f1_2 (q : ℕ) (hq : 24 ≤ q) : lamCount (f1List q) 2 = 5 := by
  unfold lamCount f1List
  have hq2 : ¬ q - 2 = 2 := by omega
  have h2q : ¬ (2 : ℕ) = q - 2 := by omega
  have h23 : ¬ (2 : ℕ) = 3 := by omega
  have h32 : ¬ (3 : ℕ) = 2 := by omega
  simp only [List.count_cons]
  simp [hq2, h2q, h23, h32]

lemma count_f1_1 (q : ℕ) (hq : 24 ≤ q) : lamCount (f1List q) 1 = 5 := by
  unfold lamCount f1List
  have hq1 : ¬ q - 2 = 1 := by omega
  have h1q : ¬ (1 : ℕ) = q - 2 := by omega
  have h13 : ¬ (1 : ℕ) = 3 := by omega
  have h12 : ¬ (1 : ℕ) = 2 := by omega
  have h31 : ¬ (3 : ℕ) = 1 := by omega
  have h21 : ¬ (2 : ℕ) = 1 := by omega
  simp only [List.count_cons]
  simp [hq1, h1q, h13, h12, h31, h21]

lemma count_f2_qm2 (q : ℕ) (hq : 24 ≤ q) : lamCount (f2List q) (q-2) = 1 := by
  unfold lamCount f2List
  have h1 : ¬ q - 2 = 3 := by omega
  have h2 : ¬ q - 2 = 2 := by omega
  have h3 : ¬ q - 2 = 1 := by omega
  have h1' : ¬ (1 : ℕ) = q - 2 := by omega
  have h2' : ¬ (2 : ℕ) = q - 2 := by omega
  have h3' : ¬ (3 : ℕ) = q - 2 := by omega
  simp only [List.count_cons]
  simp [h1, h2, h3, h1', h2', h3']

lemma count_f2_3 (q : ℕ) (hq : 24 ≤ q) : lamCount (f2List q) 3 = 4 := by
  unfold lamCount f2List
  have hq3 : ¬ q - 2 = 3 := by omega
  have h3q : ¬ (3 : ℕ) = q - 2 := by omega
  simp only [List.count_cons]
  simp [hq3, h3q]

lemma count_f2_2 (q : ℕ) (hq : 24 ≤ q) : lamCount (f2List q) 2 = 5 := by
  unfold lamCount f2List
  have hq2 : ¬ q - 2 = 2 := by omega
  have h2q : ¬ (2 : ℕ) = q - 2 := by omega
  have h23 : ¬ (2 : ℕ) = 3 := by omega
  have h32 : ¬ (3 : ℕ) = 2 := by omega
  simp only [List.count_cons]
  simp [hq2, h2q, h23, h32]

lemma count_f2_1 (q : ℕ) (hq : 24 ≤ q) : lamCount (f2List q) 1 = 5 := by
  unfold lamCount f2List
  have hq1 : ¬ q - 2 = 1 := by omega
  have h1q : ¬ (1 : ℕ) = q - 2 := by omega
  have h13 : ¬ (1 : ℕ) = 3 := by omega
  have h12 : ¬ (1 : ℕ) = 2 := by omega
  have h31 : ¬ (3 : ℕ) = 1 := by omega
  have h21 : ¬ (2 : ℕ) = 1 := by omega
  simp only [List.count_cons]
  simp [hq1, h1q, h13, h12, h31, h21]


/-! ## Source capacities and non-admissible pairs -/

lemma sourceCap_f1_qm2_1 (q : ℕ) (hq : 24 ≤ q) :
    sourceCap (f1List q) (1,q-2) = 5 := by
  unfold sourceCap
  have hne : ¬ (1 : ℕ) = q - 2 := by omega
  rw [if_neg hne]
  change lamCount (f1List q) 1 * lamCount (f1List q) (q-2) = 5
  rw [count_f1_1 q hq, count_f1_qm2 q hq]

lemma sourceCap_f1_qm2_2 (q : ℕ) (hq : 24 ≤ q) :
    sourceCap (f1List q) (2,q-2) = 5 := by
  unfold sourceCap
  have hne : ¬ (2 : ℕ) = q - 2 := by omega
  rw [if_neg hne]
  change lamCount (f1List q) 2 * lamCount (f1List q) (q-2) = 5
  rw [count_f1_2 q hq, count_f1_qm2 q hq]

lemma sourceCap_f1_qm2_3 (q : ℕ) (hq : 24 ≤ q) :
    sourceCap (f1List q) (3,q-2) = 3 := by
  unfold sourceCap
  have hne : ¬ (3 : ℕ) = q - 2 := by omega
  rw [if_neg hne]
  change lamCount (f1List q) 3 * lamCount (f1List q) (q-2) = 3
  rw [count_f1_3 q hq, count_f1_qm2 q hq]

lemma sourceCap_f2_qm2_1 (q : ℕ) (hq : 24 ≤ q) :
    sourceCap (f2List q) (1,q-2) = 5 := by
  unfold sourceCap
  have hne : ¬ (1 : ℕ) = q - 2 := by omega
  rw [if_neg hne]
  change lamCount (f2List q) 1 * lamCount (f2List q) (q-2) = 5
  rw [count_f2_1 q hq, count_f2_qm2 q hq]

lemma sourceCap_f2_qm2_2 (q : ℕ) (hq : 24 ≤ q) :
    sourceCap (f2List q) (2,q-2) = 5 := by
  unfold sourceCap
  have hne : ¬ (2 : ℕ) = q - 2 := by omega
  rw [if_neg hne]
  change lamCount (f2List q) 2 * lamCount (f2List q) (q-2) = 5
  rw [count_f2_2 q hq, count_f2_qm2 q hq]

lemma sourceCap_f2_qm2_3 (q : ℕ) (hq : 24 ≤ q) :
    sourceCap (f2List q) (3,q-2) = 4 := by
  unfold sourceCap
  have hne : ¬ (3 : ℕ) = q - 2 := by omega
  rw [if_neg hne]
  change lamCount (f2List q) 3 * lamCount (f2List q) (q-2) = 4
  rw [count_f2_3 q hq, count_f2_qm2 q hq]

/-- Pairs other than `(1,q-2),(2,q-2),(3,q-2)` have no target in
`{0,1,2,3,q-2}` for `q ≥ 26`. -/
lemma f1_pair_no_target (q : ℕ) (hq : 24 ≤ q) {p : ℕ × ℕ}
    (hp : p ∈ sourcePairs (f1List q))
    (hgood : p ≠ (1,q-2) ∧ p ≠ (2,q-2) ∧ p ≠ (3,q-2))
    {c : ℕ} (hc : c ∈ targetSet (f1List q)) : ¬ bAllowed q p c := by
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  rcases p with ⟨a,b⟩
  rw [sourcePairs_f1 q (by omega)] at hp
  rw [targetSet_f1 q] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hc
  rcases hp with h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨rfl, rfl⟩
  all_goals
    rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (exfalso; apply hgood.1; rfl)
    | (exfalso; apply hgood.2.1; rfl)
    | (exfalso; apply hgood.2.2; rfl)
    | (
        intro hallow
        dsimp only [bAllowed] at hallow
        rcases hallow with h | h | ⟨h, -, -⟩
        · try rw [hsubcast] at h
          norm_num at h
          omega
        · try rw [hsubcast] at h
          norm_num at h
          omega
        · try rw [hsubcast] at h
          norm_num at h
          omega
      )

lemma f2_pair_no_target (q : ℕ) (hq : 24 ≤ q) {p : ℕ × ℕ}
    (hp : p ∈ sourcePairs (f2List q))
    (hgood : p ≠ (1,q-2) ∧ p ≠ (2,q-2) ∧ p ≠ (3,q-2))
    {c : ℕ} (hc : c ∈ targetSet (f2List q)) : ¬ bAllowed q p c := by
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  rcases p with ⟨a,b⟩
  rw [sourcePairs_f2 q (by omega)] at hp
  rw [targetSet_f2 q] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp hc
  rcases hp with h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨rfl, rfl⟩
  all_goals
    rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (exfalso; apply hgood.1; rfl)
    | (exfalso; apply hgood.2.1; rfl)
    | (exfalso; apply hgood.2.2; rfl)
    | (
        intro hallow
        dsimp only [bAllowed] at hallow
        rcases hallow with h | h | ⟨h, -, -⟩
        · try rw [hsubcast] at h
          norm_num at h
          omega
        · try rw [hsubcast] at h
          norm_num at h
          omega
        · try rw [hsubcast] at h
          norm_num at h
          omega
      )

/-- Upper bound `B_match ≤ 13` for F1. -/
lemma BMatching_f1_le (q : ℕ) (hq : 24 ≤ q) :
    BMatching q 20 (f1List q) ≤ 13 := by
  classical
  apply BMatching_le_of_bound
  intro f hf
  let S := sourcePairs (f1List q)
  let T := targetSet (f1List q)
  let good : Finset (ℕ × ℕ) := {(1,q-2),(2,q-2),(3,q-2)}
  have hgood_sub : good ⊆ S := by
    intro p hp
    simp only [good, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · dsimp only [S]; rw [sourcePairs_f1 q (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · dsimp only [S]; rw [sourcePairs_f1 q (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · dsimp only [S]; rw [sourcePairs_f1 q (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hsplit :
      bFlowValue (f1List q) f =
        (∑ p ∈ S.filter (fun p => p ∈ good), ∑ c ∈ T, f p c) +
        (∑ p ∈ S.filter (fun p => p ∉ good), ∑ c ∈ T, f p c) := by
    unfold bFlowValue
    exact (Finset.sum_filter_add_sum_filter_not (s := S) (p := fun p => p ∈ good)
      (f := fun p => ∑ c ∈ T, f p c)).symm
  have hfilter_good : S.filter (fun p => p ∈ good) = good := by
    ext p; simp only [Finset.mem_filter]
    constructor
    · intro h; exact h.2
    · intro hp; exact ⟨hgood_sub hp, hp⟩
  have hnon :
      (∑ p ∈ S.filter (fun p => p ∉ good), ∑ c ∈ T, f p c) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    apply Finset.sum_eq_zero
    intro c hc
    have hnot : ¬ bAllowed q p c := by
      apply f1_pair_no_target q hq hp.1
      · simp only [good, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
      · exact hc
    exact hf.1 p c (Or.inr (Or.inr hnot))
  have hgood_bound :
      (∑ p ∈ S.filter (fun p => p ∈ good), ∑ c ∈ T, f p c) ≤ 13 := by
    rw [hfilter_good]
    calc (∑ p ∈ good, ∑ c ∈ T, f p c)
        ≤ ∑ p ∈ good, sourceCap (f1List q) p := by
          apply Finset.sum_le_sum
          intro p hp
          exact hf.2.1 p (hgood_sub hp)
      _ = 13 := by
        have h12 : (1,q-2) ∉ ({(2,q-2),(3,q-2)} : Finset (ℕ × ℕ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
        have h23 : (2,q-2) ∉ ({(3,q-2)} : Finset (ℕ × ℕ)) := by
          simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
        dsimp only [good]
        rw [show ({(1,q-2),(2,q-2),(3,q-2)} : Finset (ℕ × ℕ)) =
            insert (1,q-2) (insert (2,q-2) {(3,q-2)}) from rfl]
        rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
        rw [sourceCap_f1_qm2_1 q hq, sourceCap_f1_qm2_2 q hq,
          sourceCap_f1_qm2_3 q hq]
        norm_num
  rw [hsplit, hnon]
  omega

/-- Upper bound `B_match ≤ 14` for F2. -/
lemma BMatching_f2_le (q : ℕ) (hq : 24 ≤ q) :
    BMatching q 21 (f2List q) ≤ 14 := by
  classical
  apply BMatching_le_of_bound
  intro f hf
  let S := sourcePairs (f2List q)
  let T := targetSet (f2List q)
  let good : Finset (ℕ × ℕ) := {(1,q-2),(2,q-2),(3,q-2)}
  have hgood_sub : good ⊆ S := by
    intro p hp
    simp only [good, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · dsimp only [S]; rw [sourcePairs_f2 q (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · dsimp only [S]; rw [sourcePairs_f2 q (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
    · dsimp only [S]; rw [sourcePairs_f2 q (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto
  have hsplit :
      bFlowValue (f2List q) f =
        (∑ p ∈ S.filter (fun p => p ∈ good), ∑ c ∈ T, f p c) +
        (∑ p ∈ S.filter (fun p => p ∉ good), ∑ c ∈ T, f p c) := by
    unfold bFlowValue
    exact (Finset.sum_filter_add_sum_filter_not (s := S) (p := fun p => p ∈ good)
      (f := fun p => ∑ c ∈ T, f p c)).symm
  have hfilter_good : S.filter (fun p => p ∈ good) = good := by
    ext p; simp only [Finset.mem_filter]
    constructor
    · intro h; exact h.2
    · intro hp; exact ⟨hgood_sub hp, hp⟩
  have hnon :
      (∑ p ∈ S.filter (fun p => p ∉ good), ∑ c ∈ T, f p c) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    apply Finset.sum_eq_zero
    intro c hc
    have hnot : ¬ bAllowed q p c := by
      apply f2_pair_no_target q hq hp.1
      · simp only [good, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
      · exact hc
    exact hf.1 p c (Or.inr (Or.inr hnot))
  have hgood_bound :
      (∑ p ∈ S.filter (fun p => p ∈ good), ∑ c ∈ T, f p c) ≤ 14 := by
    rw [hfilter_good]
    calc (∑ p ∈ good, ∑ c ∈ T, f p c)
        ≤ ∑ p ∈ good, sourceCap (f2List q) p := by
          apply Finset.sum_le_sum
          intro p hp
          exact hf.2.1 p (hgood_sub hp)
      _ = 14 := by
        have h12 : (1,q-2) ∉ ({(2,q-2),(3,q-2)} : Finset (ℕ × ℕ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
        have h23 : (2,q-2) ∉ ({(3,q-2)} : Finset (ℕ × ℕ)) := by
          simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
        dsimp only [good]
        rw [show ({(1,q-2),(2,q-2),(3,q-2)} : Finset (ℕ × ℕ)) =
            insert (1,q-2) (insert (2,q-2) {(3,q-2)}) from rfl]
        rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
        rw [sourceCap_f2_qm2_1 q hq, sourceCap_f2_qm2_2 q hq,
          sourceCap_f2_qm2_3 q hq]
        norm_num
  rw [hsplit, hnon]
  omega

/-! ## Explicit lower-bound flows -/

/-- Flow attaining value `13` for F1. -/
def lowerFlow1 (q : ℕ) : (ℕ × ℕ) → ℕ → ℕ := fun p c =>
  if p = (1,q-2) ∧ c = 0 then 5
  else if p = (2,q-2) ∧ c = 1 then 5
  else if p = (3,q-2) ∧ c = 2 then 3
  else 0

/-- Flow attaining value `14` for F2. -/
def lowerFlow2 (q : ℕ) : (ℕ × ℕ) → ℕ → ℕ := fun p c =>
  if p = (1,q-2) ∧ c = 0 then 5
  else if p = (2,q-2) ∧ c = 1 then 5
  else if p = (3,q-2) ∧ c = 2 then 4
  else 0


/-! ## Explicit lower-bound flows -/

lemma mem_target_zero_f1 (q : ℕ) : 0 ∈ targetSet (f1List q) := by
  rw [targetSet_f1 q]; simp
lemma mem_target_one_f1 (q : ℕ) : 1 ∈ targetSet (f1List q) := by
  rw [targetSet_f1 q]; simp
lemma mem_target_two_f1 (q : ℕ) : 2 ∈ targetSet (f1List q) := by
  rw [targetSet_f1 q]; simp

lemma mem_source_f1_1 (q : ℕ) (hq : 24 ≤ q) :
    (1,q-2) ∈ sourcePairs (f1List q) := by
  rw [sourcePairs_f1 q (by omega)]; simp
lemma mem_source_f1_2 (q : ℕ) (hq : 24 ≤ q) :
    (2,q-2) ∈ sourcePairs (f1List q) := by
  rw [sourcePairs_f1 q (by omega)]; simp
lemma mem_source_f1_3 (q : ℕ) (hq : 24 ≤ q) :
    (3,q-2) ∈ sourcePairs (f1List q) := by
  rw [sourcePairs_f1 q (by omega)]; simp

lemma bAllowed_f1_1 (q : ℕ) (hq : 24 ≤ q) : bAllowed q (1,q-2) 0 := by
  dsimp only [bAllowed]
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hsubcast]
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  omega
lemma bAllowed_f1_2 (q : ℕ) (hq : 24 ≤ q) : bAllowed q (2,q-2) 1 := by
  dsimp only [bAllowed]
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hsubcast]
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  omega
lemma bAllowed_f1_3 (q : ℕ) (hq : 24 ≤ q) : bAllowed q (3,q-2) 2 := by
  dsimp only [bAllowed]
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hsubcast]
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  omega

lemma row_lowerFlow1_1 (q : ℕ) (hq : 24 ≤ q) :
    (∑ c ∈ targetSet (f1List q), lowerFlow1 q (1,q-2) c) = 5 := by
  rw [targetSet_f1 q]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma row_lowerFlow1_2 (q : ℕ) (hq : 24 ≤ q) :
    (∑ c ∈ targetSet (f1List q), lowerFlow1 q (2,q-2) c) = 5 := by
  rw [targetSet_f1 q]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma row_lowerFlow1_3 (q : ℕ) (hq : 24 ≤ q) :
    (∑ c ∈ targetSet (f1List q), lowerFlow1 q (3,q-2) c) = 3 := by
  rw [targetSet_f1 q]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma col_lowerFlow1_0 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f1List q), lowerFlow1 q p 0) = 5 := by
  rw [sourcePairs_f1 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma col_lowerFlow1_1 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f1List q), lowerFlow1 q p 1) = 5 := by
  rw [sourcePairs_f1 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma col_lowerFlow1_2 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f1List q), lowerFlow1 q p 2) = 3 := by
  rw [sourcePairs_f1 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma col_lowerFlow1_3 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f1List q), lowerFlow1 q p 3) = 0 := by
  rw [sourcePairs_f1 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma col_lowerFlow1_qm2 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f1List q), lowerFlow1 q p (q-2)) = 0 := by
  rw [sourcePairs_f1 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow1, h0, h1, h2, h3]

lemma lowerFlow1_isBFlow (q : ℕ) (hq : 24 ≤ q) :
    IsBFlow q 20 (f1List q) (lowerFlow1 q) := by
  classical
  constructor
  · intro p c hbad
    by_cases h1 : p = (1,q-2) ∧ c = 0
    · rcases h1 with ⟨rfl, rfl⟩
      rcases hbad with hp | hc | hna
      · exact absurd (mem_source_f1_1 q hq) hp
      · exact absurd (mem_target_zero_f1 q) hc
      · exact absurd (bAllowed_f1_1 q hq) hna
    · by_cases h2 : p = (2,q-2) ∧ c = 1
      · rcases h2 with ⟨rfl, rfl⟩
        rcases hbad with hp | hc | hna
        · exact absurd (mem_source_f1_2 q hq) hp
        · exact absurd (mem_target_one_f1 q) hc
        · exact absurd (bAllowed_f1_2 q hq) hna
      · by_cases h3 : p = (3,q-2) ∧ c = 2
        · rcases h3 with ⟨rfl, rfl⟩
          rcases hbad with hp | hc | hna
          · exact absurd (mem_source_f1_3 q hq) hp
          · exact absurd (mem_target_two_f1 q) hc
          · exact absurd (bAllowed_f1_3 q hq) hna
        · simp [lowerFlow1, h1, h2, h3]
  · constructor
    · intro p hp
      by_cases hp1 : p = (1,q-2)
      · subst p
        rw [row_lowerFlow1_1 q hq, sourceCap_f1_qm2_1 q hq]
      · by_cases hp2 : p = (2,q-2)
        · subst p
          rw [row_lowerFlow1_2 q hq, sourceCap_f1_qm2_2 q hq]
        · by_cases hp3 : p = (3,q-2)
          · subst p
            rw [row_lowerFlow1_3 q hq, sourceCap_f1_qm2_3 q hq]
          · have hrow0 :
                (∑ c ∈ targetSet (f1List q), lowerFlow1 q p c) = 0 := by
              apply Finset.sum_eq_zero
              intro c hc
              simp [lowerFlow1, hp1, hp2, hp3]
            rw [hrow0]
            exact Nat.zero_le _
    · intro c hc
      rw [targetSet_f1 q] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [col_lowerFlow1_0 q hq]
        unfold targetCap
        simp [f1_length]
      · rw [col_lowerFlow1_1 q hq]
        unfold targetCap
        simp [count_f1_1 q hq]
      · rw [col_lowerFlow1_2 q hq]
        unfold targetCap
        have hc2 : (2:ℕ) = 0 ↔ False := by norm_num
        simp [hc2, count_f1_2 q hq]
      · rw [col_lowerFlow1_3 q hq]
        unfold targetCap
        simp [count_f1_3 q hq]
      · rw [col_lowerFlow1_qm2 q hq]
        unfold targetCap
        have hne0 : q - 2 ≠ 0 := by omega
        rw [if_neg hne0, count_f1_qm2 q hq]
        norm_num

lemma lowerFlow1_value (q : ℕ) (hq : 24 ≤ q) :
    bFlowValue (f1List q) (lowerFlow1 q) = 13 := by
  unfold bFlowValue
  have hinner : ∀ p : ℕ × ℕ,
      (∑ c ∈ targetSet (f1List q), lowerFlow1 q p c) =
        lowerFlow1 q p 0 + lowerFlow1 q p 1 + lowerFlow1 q p 2 +
          lowerFlow1 q p 3 + lowerFlow1 q p (q-2) := by
    intro p
    have h0 : (0 : ℕ) ∉ ({1,2,3,q-2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h1 : (1 : ℕ) ∉ ({2,3,q-2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : (2 : ℕ) ∉ ({3,q-2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h3 : (3 : ℕ) ∉ ({q-2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [targetSet_f1 q]
    rw [show ({0,1,2,3,q-2} : Finset ℕ) =
        insert 0 (insert 1 (insert 2 (insert 3 {q-2}))) from rfl]
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_singleton]
    ring
  simp_rw [hinner]
  simp only [Finset.sum_add_distrib]
  rw [col_lowerFlow1_0 q hq, col_lowerFlow1_1 q hq,
    col_lowerFlow1_2 q hq, col_lowerFlow1_3 q hq, col_lowerFlow1_qm2 q hq]

lemma mem_target_zero_f2 (q : ℕ) : 0 ∈ targetSet (f2List q) := by
  rw [targetSet_f2 q]; simp
lemma mem_target_one_f2 (q : ℕ) : 1 ∈ targetSet (f2List q) := by
  rw [targetSet_f2 q]; simp
lemma mem_target_two_f2 (q : ℕ) : 2 ∈ targetSet (f2List q) := by
  rw [targetSet_f2 q]; simp

lemma mem_source_f2_1 (q : ℕ) (hq : 24 ≤ q) :
    (1,q-2) ∈ sourcePairs (f2List q) := by
  rw [sourcePairs_f2 q (by omega)]; simp
lemma mem_source_f2_2 (q : ℕ) (hq : 24 ≤ q) :
    (2,q-2) ∈ sourcePairs (f2List q) := by
  rw [sourcePairs_f2 q (by omega)]; simp
lemma mem_source_f2_3 (q : ℕ) (hq : 24 ≤ q) :
    (3,q-2) ∈ sourcePairs (f2List q) := by
  rw [sourcePairs_f2 q (by omega)]; simp

lemma bAllowed_f2_1 (q : ℕ) (hq : 24 ≤ q) : bAllowed q (1,q-2) 0 := by
  dsimp only [bAllowed]
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hsubcast]
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  omega
lemma bAllowed_f2_2 (q : ℕ) (hq : 24 ≤ q) : bAllowed q (2,q-2) 1 := by
  dsimp only [bAllowed]
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hsubcast]
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  omega
lemma bAllowed_f2_3 (q : ℕ) (hq : 24 ≤ q) : bAllowed q (3,q-2) 2 := by
  dsimp only [bAllowed]
  have hsubcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 :=
    Nat.cast_sub (by omega : 2 ≤ q)
  rw [hsubcast]
  have hqZ : (24 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  omega

lemma row_lowerFlow2_1 (q : ℕ) (hq : 24 ≤ q) :
    (∑ c ∈ targetSet (f2List q), lowerFlow2 q (1,q-2) c) = 5 := by
  rw [targetSet_f2 q]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma row_lowerFlow2_2 (q : ℕ) (hq : 24 ≤ q) :
    (∑ c ∈ targetSet (f2List q), lowerFlow2 q (2,q-2) c) = 5 := by
  rw [targetSet_f2 q]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma row_lowerFlow2_3 (q : ℕ) (hq : 24 ≤ q) :
    (∑ c ∈ targetSet (f2List q), lowerFlow2 q (3,q-2) c) = 4 := by
  rw [targetSet_f2 q]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma col_lowerFlow2_0 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f2List q), lowerFlow2 q p 0) = 5 := by
  rw [sourcePairs_f2 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma col_lowerFlow2_1 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f2List q), lowerFlow2 q p 1) = 5 := by
  rw [sourcePairs_f2 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma col_lowerFlow2_2 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f2List q), lowerFlow2 q p 2) = 4 := by
  rw [sourcePairs_f2 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma col_lowerFlow2_3 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f2List q), lowerFlow2 q p 3) = 0 := by
  rw [sourcePairs_f2 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma col_lowerFlow2_qm2 (q : ℕ) (hq : 24 ≤ q) :
    (∑ p ∈ sourcePairs (f2List q), lowerFlow2 q p (q-2)) = 0 := by
  rw [sourcePairs_f2 q (by omega)]
  have h0 : q - 2 ≠ 0 := by omega
  have h1 : q - 2 ≠ 1 := by omega
  have h2 : q - 2 ≠ 2 := by omega
  have h3 : q - 2 ≠ 3 := by omega
  simp [lowerFlow2, h0, h1, h2, h3]

lemma lowerFlow2_isBFlow (q : ℕ) (hq : 24 ≤ q) :
    IsBFlow q 21 (f2List q) (lowerFlow2 q) := by
  classical
  constructor
  · intro p c hbad
    by_cases h1 : p = (1,q-2) ∧ c = 0
    · rcases h1 with ⟨rfl, rfl⟩
      rcases hbad with hp | hc | hna
      · exact absurd (mem_source_f2_1 q hq) hp
      · exact absurd (mem_target_zero_f2 q) hc
      · exact absurd (bAllowed_f2_1 q hq) hna
    · by_cases h2 : p = (2,q-2) ∧ c = 1
      · rcases h2 with ⟨rfl, rfl⟩
        rcases hbad with hp | hc | hna
        · exact absurd (mem_source_f2_2 q hq) hp
        · exact absurd (mem_target_one_f2 q) hc
        · exact absurd (bAllowed_f2_2 q hq) hna
      · by_cases h3 : p = (3,q-2) ∧ c = 2
        · rcases h3 with ⟨rfl, rfl⟩
          rcases hbad with hp | hc | hna
          · exact absurd (mem_source_f2_3 q hq) hp
          · exact absurd (mem_target_two_f2 q) hc
          · exact absurd (bAllowed_f2_3 q hq) hna
        · simp [lowerFlow2, h1, h2, h3]
  · constructor
    · intro p hp
      by_cases hp1 : p = (1,q-2)
      · subst p
        rw [row_lowerFlow2_1 q hq, sourceCap_f2_qm2_1 q hq]
      · by_cases hp2 : p = (2,q-2)
        · subst p
          rw [row_lowerFlow2_2 q hq, sourceCap_f2_qm2_2 q hq]
        · by_cases hp3 : p = (3,q-2)
          · subst p
            rw [row_lowerFlow2_3 q hq, sourceCap_f2_qm2_3 q hq]
          · have hrow0 :
                (∑ c ∈ targetSet (f2List q), lowerFlow2 q p c) = 0 := by
              apply Finset.sum_eq_zero
              intro c hc
              simp [lowerFlow2, hp1, hp2, hp3]
            rw [hrow0]
            exact Nat.zero_le _
    · intro c hc
      rw [targetSet_f2 q] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [col_lowerFlow2_0 q hq]
        unfold targetCap
        simp [f2_length]
      · rw [col_lowerFlow2_1 q hq]
        unfold targetCap
        simp [count_f2_1 q hq]
      · rw [col_lowerFlow2_2 q hq]
        unfold targetCap
        have hc2 : (2:ℕ) = 0 ↔ False := by norm_num
        simp [hc2, count_f2_2 q hq]
      · rw [col_lowerFlow2_3 q hq]
        unfold targetCap
        simp [count_f2_3 q hq]
      · rw [col_lowerFlow2_qm2 q hq]
        unfold targetCap
        have hne0 : q - 2 ≠ 0 := by omega
        rw [if_neg hne0, count_f2_qm2 q hq]
        norm_num

lemma lowerFlow2_value (q : ℕ) (hq : 24 ≤ q) :
    bFlowValue (f2List q) (lowerFlow2 q) = 14 := by
  unfold bFlowValue
  have hinner : ∀ p : ℕ × ℕ,
      (∑ c ∈ targetSet (f2List q), lowerFlow2 q p c) =
        lowerFlow2 q p 0 + lowerFlow2 q p 1 + lowerFlow2 q p 2 +
          lowerFlow2 q p 3 + lowerFlow2 q p (q-2) := by
    intro p
    have h0 : (0 : ℕ) ∉ ({1,2,3,q-2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h1 : (1 : ℕ) ∉ ({2,3,q-2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : (2 : ℕ) ∉ ({3,q-2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h3 : (3 : ℕ) ∉ ({q-2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [targetSet_f2 q]
    rw [show ({0,1,2,3,q-2} : Finset ℕ) =
        insert 0 (insert 1 (insert 2 (insert 3 {q-2}))) from rfl]
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_singleton]
    ring
  simp_rw [hinner]
  simp only [Finset.sum_add_distrib]
  rw [col_lowerFlow2_0 q hq, col_lowerFlow2_1 q hq,
    col_lowerFlow2_2 q hq, col_lowerFlow2_3 q hq, col_lowerFlow2_qm2 q hq]

/-- **Theorem `thm:matchingwall`.** For every `q ≥ 26`, the two families
F1 and F2 have matching values `13` and `14`, strictly above the floor
thresholds `12` and `13`.  At `q=24,25` both pairs attain the floor value. -/
theorem matchingwall :
    (∀ q : ℕ, 26 ≤ q →
      BMatching q 20 (f1List q) = 13 ∧
      (20 * (q + 22)) / (q + (q + 22)) ≤ 12) ∧
    (∀ q : ℕ, 26 ≤ q →
      BMatching q 21 (f2List q) = 14 ∧
      (21 * (q + 25)) / (q + (q + 25)) ≤ 13) ∧
    (∀ q : ℕ, (q = 24 ∨ q = 25) →
      BMatching q 20 (f1List q) = (20 * (q + 22)) / (q + (q + 22)) ∧
      BMatching q 21 (f2List q) = (21 * (q + 25)) / (q + (q + 25))) := by
  constructor
  · intro q hq
    have h24 : 24 ≤ q := by omega
    constructor
    · apply le_antisymm
      · exact BMatching_f1_le q h24
      · have hflow := lowerFlow1_isBFlow q h24
        have hval := lowerFlow1_value q h24
        have hle := flowValue_le_BMatching hflow
        omega
    · have hlt : (20 * (q + 22)) / (q + (q + 22)) < 13 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q + (q + 22))]
        nlinarith [hq]
      omega
  constructor
  · intro q hq
    have h24 : 24 ≤ q := by omega
    constructor
    · apply le_antisymm
      · exact BMatching_f2_le q h24
      · have hflow := lowerFlow2_isBFlow q h24
        have hval := lowerFlow2_value q h24
        have hle := flowValue_le_BMatching hflow
        omega
    · have hlt : (21 * (q + 25)) / (q + (q + 25)) < 14 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q + (q + 25))]
        nlinarith [hq]
      omega
  · intro q hq
    have f1_eq : ∀ q0 : ℕ, 24 ≤ q0 → BMatching q0 20 (f1List q0) = 13 := by
      intro q0 h0
      apply le_antisymm
      · exact BMatching_f1_le q0 h0
      · have hflow := lowerFlow1_isBFlow q0 h0
        have hval := lowerFlow1_value q0 h0
        have hle := flowValue_le_BMatching hflow
        omega
    have f2_eq : ∀ q0 : ℕ, 24 ≤ q0 → BMatching q0 21 (f2List q0) = 14 := by
      intro q0 h0
      apply le_antisymm
      · exact BMatching_f2_le q0 h0
      · have hflow := lowerFlow2_isBFlow q0 h0
        have hval := lowerFlow2_value q0 h0
        have hle := flowValue_le_BMatching hflow
        omega
    rcases hq with rfl | rfl
    · constructor
      · rw [f1_eq 24 (by norm_num)]
      · rw [f2_eq 24 (by norm_num)]
    · constructor
      · rw [f1_eq 25 (by norm_num)]
      · rw [f2_eq 25 (by norm_num)]

end

end Paper28
end NumericalSemigroup


