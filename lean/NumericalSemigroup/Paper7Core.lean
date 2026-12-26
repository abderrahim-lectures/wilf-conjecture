import NumericalSemigroup.Basic

/-!
# Paper 7 (`wilf-near-miss-truncation`, v2): core definitions

This file introduces the notation of Paper 7 that is not already present in
`Basic.lean`: the Apéry level sum `H = ∑_{i=0}^{q-1} α_i`, the set `D = S^* + S^*`
of decomposable elements, the top-box sets `W₀^{box}`, `A_i`, `C`, `P_q - q m`
used in the Gap-J principle, the paper's closed-form `Φ_q(n)`, and the
minimal-counterexample predicate.

All definitions below are on the project `NS` base and reuse the existing API
(`S.alpha`, `S.Xlevel`, `S.XqMinusP`, `S.Plevel`, `S.rho`, `S.mult`, `S.q`).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper7

/-! ## Basic derived invariants -/

/-- `H = ∑_{i=0}^{q-1} α_i(S)`, the total number of Apéry elements in
levels `0, ..., q-1` (Paper 7, Section 2). -/
noncomputable def H (S : NS) : ℕ :=
  ∑ i ∈ Finset.range S.q, S.alpha i

/-- `n = |P ∩ L|`, the number of left primitives. -/
noncomputable def n (S : NS) : ℕ := S.Pleft.card

/-- `e = |P|`, the embedding dimension. -/
noncomputable def e (S : NS) : ℕ := S.embeddingDim

/-- The set `D = S^* + S^*` of decomposable elements of `S`. -/
def Dset (S : NS) : Set ℕ :=
  {x | ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ x = a + b}

lemma mem_Dset {S : NS} {x : ℕ} :
    x ∈ Dset S ↔
      ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ x = a + b :=
  Iff.rfl

/-- For a positive element of `S`, being decomposable is equivalent to not
being primitive. -/
lemma mem_Dset_iff_not_isPrimitive {S : NS} {x : ℕ} (hxS : x ∈ S)
    (hxpos : 0 < x) :
    x ∈ Dset S ↔ ¬ S.IsPrimitive x := by
  constructor
  · rintro ⟨a, b, ha, hb, hap, hbp, rfl⟩ hprim
    exact hprim.2.2 a b ha hb hap hbp rfl
  · intro hnot
    unfold NS.IsPrimitive at hnot
    push Not at hnot
    -- `hnot : x ∈ S → 0 < x → ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z`
    obtain ⟨y, z, hy, hz, hyp, hzp, hxy⟩ := hnot hxS hxpos
    exact ⟨y, z, hy, hz, hyp, hzp, hxy⟩

/-- On the top level `I_q = [c, c+m)`, the decomposable elements of `S` are
exactly the non-primitive elements `Dq`. -/
lemma mem_Dq_iff_mem_Dset {S : NS} {x : ℕ}
    (hx : S.inLevel S.q x) :
    x ∈ S.Dq ↔ x ∈ Dset S := by
  rw [S.mem_Dq]
  have hge : S.conductor ≤ x := ((S.inLevel_q_iff).1 hx).1
  have hpos : 0 < x := lt_of_lt_of_le S.conductor_pos hge
  have hxS : x ∈ S := S.mem_of_conductor_le hge
  constructor
  · intro h
    have hxS' : x ∈ S := h.1
    have hnon : x ∉ S.primitives := h.2.2
    have hnotprim : ¬ S.IsPrimitive x := by
      intro hp
      exact hnon ((S.mem_primitives).2 hp)
    exact (mem_Dset_iff_not_isPrimitive hxS' hpos).2 hnotprim
  · intro hD
    refine ⟨hxS, hx, ?_⟩
    intro hprim
    have hp := (S.mem_primitives).1 hprim
    exact (mem_Dset_iff_not_isPrimitive hxS hpos).1 hD hp

/-- `X_q ∩ D` is exactly the set `XqMinusP` of top-level decomposable
Apéry elements. -/
lemma mem_XqMinusP_iff_Xlevel_inter_Dset {S : NS} {x : ℕ} :
    x ∈ S.XqMinusP ↔ x ∈ S.Xlevel S.q ∧ x ∈ Dset S := by
  unfold NS.XqMinusP
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hxX, hxnotprim⟩
    have hxX' := (S.mem_Xlevel).1 hxX
    have hxS : x ∈ S := (S.mem_apery).1 hxX'.1 |>.1
    have hge : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxX'.2).1
    have hpos : 0 < x := lt_of_lt_of_le S.conductor_pos hge
    have hnot : ¬ S.IsPrimitive x := by
      intro hp
      exact hxnotprim ((S.mem_primitives).2 hp)
    exact ⟨hxX, (mem_Dset_iff_not_isPrimitive hxS hpos).2 hnot⟩
  · rintro ⟨hxX, hxD⟩
    have hxX' := (S.mem_Xlevel).1 hxX
    have hxS : x ∈ S := (S.mem_apery).1 hxX'.1 |>.1
    have hge : S.conductor ≤ x := ((S.inLevel_q_iff).1 hxX'.2).1
    have hpos : 0 < x := lt_of_lt_of_le S.conductor_pos hge
    refine ⟨hxX, ?_⟩
    intro hprim
    exact (mem_Dset_iff_not_isPrimitive hxS hpos).1 hxD
      ((S.mem_primitives).1 hprim)

/-! ## Top-box sets for the Gap-J principle -/

/-- The integer window `W₀^{box} = [-ρ, m - ρ)`. -/
def W0box (S : NS) : Set ℤ :=
  {z | -((S.rho : ℤ)) ≤ z ∧ z < (S.mult : ℤ) - (S.rho : ℤ)}

/-- The shifted Apéry level `A_i = X_i - i m` as a subset of `ℤ`. -/
def Ashift (S : NS) (i : ℕ) : Set ℤ :=
  {z | ∃ x ∈ S.Xlevel i, z = (x : ℤ) - (i : ℤ) * (S.mult : ℤ)}

/-- The exceptional set `C = ⋃_{i=0}^{q-1} (X_i - i m) ∪ (X_q ∩ D - q m)`. -/
def Cset (S : NS) : Set ℤ :=
  {z | (∃ i ∈ Finset.range S.q, ∃ x ∈ S.Xlevel i,
        z = (x : ℤ) - (i : ℤ) * (S.mult : ℤ)) ∨
      (∃ x ∈ S.XqMinusP, z = (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ))}

/-- The shifted top primitive set `P_q - q m` as a subset of `ℤ`. -/
def Pqshift (S : NS) : Set ℤ :=
  {z | ∃ x ∈ S.Plevel S.q, z = (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ)}

lemma mem_Cset_iff {S : NS} {z : ℤ} :
    z ∈ Cset S ↔
      (∃ i ∈ Finset.range S.q, ∃ x ∈ S.Xlevel i,
        z = (x : ℤ) - (i : ℤ) * (S.mult : ℤ)) ∨
      (∃ x ∈ S.XqMinusP, z = (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ)) :=
  Iff.rfl

lemma mem_Pqshift_iff {S : NS} {z : ℤ} :
    z ∈ Pqshift S ↔
      ∃ x ∈ S.Plevel S.q, z = (x : ℤ) - (S.q : ℤ) * (S.mult : ℤ) :=
  Iff.rfl

/-! ## The paper's closed-form `Φ_q(n)` -/

/-- Paper 7's closed-form `Φ_q(n) = n^2 - binom(n+q-2, q-1)`. -/
noncomputable def paperPhi (q n : ℕ) : ℤ :=
  (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ)

/-- `F(S) = W_0(S) - ρ(S)` as used in Corollary `cor:conctrunc`. -/
noncomputable def F (S : NS) : ℤ := S.W0 - (S.rho : ℤ)

/-- `G_k(S) = F(S) - Φ_k(n(S))` of Corollary `cor:conctrunc`. -/
noncomputable def G (k : ℕ) (S : NS) : ℤ :=
  F S - paperPhi k S.Pleft.card

/-- The truncation defect `R_q` of Corollary `cor:conctrunc` (the concentrated
case of `truncDefect`). -/
noncomputable def R (S : NS) : ℤ :=
  ((S.Pleft.card : ℤ) - 1) * (H S : ℤ) +
    (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) -
    (S.q : ℤ) * (S.alpha S.q : ℤ)

/-! ## Minimal counterexamples -/

/-- `S` is a counterexample to Wilf's conjecture of minimal depth: `W(S) < 0`
and every counterexample `T` has `q(T) ≥ q(S)`. -/
def IsMinimalCounterexample (S : NS) : Prop :=
  S.W < 0 ∧ ∀ T : NS, T.W < 0 → S.q ≤ T.q

/-- The recalled Eliahou--Fromentin Theorem 1.3 input used in
`thm:topheavy`: at depth three, `W_0 ≥ 0`.  (The depths one and two are
proved in the project; depth three is the cited theorem.) -/
def RecQ3W0Nonneg : Prop :=
  ∀ S : NS, S.q = 3 → 0 ≤ S.W0

end Paper7
end NumericalSemigroup
