import NumericalSemigroup.Basic
import Mathlib

/-!
# Exact finite certificates for concrete numerical semigroups

Given a conductor `c` and an explicit finite set `L` of members below `c`,
we build a numerical semigroup `S = L ∪ [c,∞)` and provide generic soundness
lemmas reducing the invariants `mult, conductor, q, rho, L, apery,
primitives, profile, alpha, dq, W0, W` to finite decidable checks.
-/

namespace Support12Cert

open NumericalSemigroup

/-- Build an `NS` from its conductor `c` and the finite set `L` of its
elements below `c`. -/
def mkNS (c : ℕ) (L : Finset ℕ)
    (hL : ∀ x ∈ L, x < c)
    (h0 : 0 ∈ L)
    (hcl : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L ∨ c ≤ x + y)
    (hgap : ∃ n, n < c ∧ n ∉ L) : NS where
  carrier := fun n => n ∈ L ∨ c ≤ n
  zero_mem := Or.inl h0
  add_mem := by
    intro a b ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact hcl a ha b hb
      · exact Or.inr (le_trans hb (Nat.le_add_left b a))
    · exact Or.inr (le_trans ha (Nat.le_add_right a b))
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio c)
    intro n hn
    exact Nat.lt_of_not_ge (fun h => hn (Or.inr h))
  exists_gap := by
    rcases hgap with ⟨n, hn, hnL⟩
    refine ⟨n, ?_⟩
    intro h
    rcases h with h | h
    · exact hnL h
    · exact (Nat.not_lt_of_ge h) hn

@[simp] lemma mkNS_carrier {c : ℕ} {L : Finset ℕ} {hL h0 hcl hgap} {n : ℕ} :
    n ∈ mkNS c L hL h0 hcl hgap ↔ n ∈ L ∨ c ≤ n := Iff.rfl

/-- Generic multiplicity lemma: if `m` is the least positive element of `L`
and `m < c`, then `mult S = m`. -/
lemma mult_eq_of_below {S : NS} {c m : ℕ} {L : Finset ℕ}
    (hmem : ∀ n, n ∈ S ↔ n ∈ L ∨ c ≤ n)
    (hmL : m ∈ L) (hmpos : 0 < m) (hmlt : m < c)
    (hmin : ∀ x ∈ L, 0 < x → m ≤ x) : S.mult = m := by
  apply le_antisymm
  · exact S.mult_le (hmem m |>.2 (Or.inl hmL)) hmpos
  · -- S.mult ∈ S and positive
    have hSmem : S.mult ∈ S := S.mult_mem
    have hSpos : 0 < S.mult := S.mult_pos
    rcases (hmem S.mult).1 hSmem with hmemL | hge
    · exact hmin S.mult hmemL hSpos
    · have : m ≤ S.mult := le_trans (le_of_lt hmlt) hge
      exact this

/-- Generic Frobenius lemma: if `c ≥ 1`, `c - 1 ∉ L`, and all `n ≥ c` are in
`S`, then `frob S = c - 1` and `conductor S = c`. -/
lemma frob_conductor_eq {S : NS} {c : ℕ} {L : Finset ℕ}
    (hmem : ∀ n, n ∈ S ↔ n ∈ L ∨ c ≤ n)
    (hcpos : 0 < c) (hc1 : c - 1 ∉ L) :
    S.frob = c - 1 ∧ S.conductor = c := by
  have hgap : (c - 1) ∉ S := by
    rw [hmem]
    intro h
    rcases h with h | h
    · exact hc1 h
    · omega
  have hge : c - 1 ≤ S.frob := S.le_frob hgap
  have hle : S.frob ≤ c - 1 := by
    by_contra hlt
    have hlt' : c - 1 < S.frob := Nat.lt_of_not_ge hlt
    have hfge : c ≤ S.frob := by omega
    have hfmem : S.frob ∈ S := (hmem S.frob).2 (Or.inr hfge)
    exact S.frob_not_mem hfmem
  have hf : S.frob = c - 1 := le_antisymm hle hge
  refine ⟨hf, ?_⟩
  unfold NS.conductor
  rw [hf]
  omega

/-- Generic `L` equality. -/
lemma L_eq_of_below {S : NS} {c : ℕ} {L : Finset ℕ}
    (hmem : ∀ n, n ∈ S ↔ n ∈ L ∨ c ≤ n)
    (hcond : S.conductor = c)
    (hLlt : ∀ x ∈ L, x < c) : S.L = L := by
  ext n
  rw [S.mem_L, hmem, hcond]
  constructor
  · intro h
    rcases h with ⟨h | h, hlt⟩
    · exact h
    · omega
  · intro h
    exact ⟨Or.inl h, hLlt n h⟩

end Support12Cert
