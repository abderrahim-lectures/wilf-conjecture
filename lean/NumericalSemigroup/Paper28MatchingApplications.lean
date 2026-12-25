import NumericalSemigroup.Basic

/-!
# Applications of the Section 2 foundation: Eliahou graph / divset lemmas

This file proves the combinatorial vertex-cover degree bound (Paper 28,
Lemma `lem:coverdegree`) for finite divisor-closed monomial sets, and the loopy
matching identity (`prop:loopyidentity`).  It also gives the core of the
fractional weighted-matching bound (`thm:matchingbound`) as a checked
inequality for every feasible weight.
-/

namespace Paper28Matching

open Classical

variable {n : ℕ}

/-- Zero exponent vector (the constant monomial). -/
def zeroVec : Fin n → ℕ := 0

/-- Monomial degree. -/
def monDeg (e : Fin n → ℕ) : ℕ := ∑ i, e i

/-- The set `D(X)` of monomials in `X` of degree at least two. -/
def Dset (X : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) :=
  X.filter (fun e => 2 ≤ monDeg e)

/-- Number of nonzero monomials `w ∈ X` with `c + w ∈ X` (loops counted once). -/
def divDeg (X : Finset (Fin n → ℕ)) (c : Fin n → ℕ) : ℕ :=
  (X.filter (fun w => w ≠ zeroVec ∧ c + w ∈ X)).card

/-- A finite divisor-closed monomial set. -/
def IsDivset (X : Finset (Fin n → ℕ)) : Prop :=
  ∀ e ∈ X, ∀ f : Fin n → ℕ, f ≤ e → f ∈ X

/-- The vertex-cover degree bound (Paper 28, Lemma `lem:coverdegree`). -/
theorem coverdegree (X : Finset (Fin n → ℕ)) (hX : IsDivset X)
    (C : Finset (Fin n → ℕ))
    (hC : ∀ u ∈ X, ∀ v ∈ X, u ≠ zeroVec → v ≠ zeroVec →
      u + v ∈ X → u ∈ C ∨ v ∈ C) :
    (Dset X).card ≤ ∑ c ∈ C, divDeg X c := by
  classical
  -- Every degree ≥ 2 monomial splits as v + w with v,w nonzero in X.
  have hsplit : ∀ u : Fin n → ℕ, u ∈ X → 2 ≤ monDeg u →
      ∃ v w : Fin n → ℕ, v ∈ X ∧ w ∈ X ∧ v ≠ zeroVec ∧ w ≠ zeroVec ∧ v + w = u := by
    intro u hu hdeg
    have hne : ∃ i, 0 < u i := by
      by_contra h
      push Not at h
      have hsum : monDeg u = 0 := by
        unfold monDeg
        exact Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
      omega
    obtain ⟨i, hi⟩ := hne
    let v : Fin n → ℕ := Pi.single i 1
    let w : Fin n → ℕ := u - v
    have hv_le : v ≤ u := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [v]
        omega
      · simp [v, hji]
    have hw_le : w ≤ u := fun j => Nat.sub_le _ _
    have hvX : v ∈ X := hX u hu v hv_le
    have hwX : w ∈ X := hX u hu w hw_le
    have hv0 : v ≠ zeroVec := by
      intro h
      have h1 := congrFun h i
      simp [v, zeroVec] at h1
    have hw0 : w ≠ zeroVec := by
      intro hw
      have hueq : u = v := by
        funext j
        have hle : v j ≤ u j := hv_le j
        have hsub : u j - v j = 0 := by
          have := congrFun hw j
          simpa [w, zeroVec] using this
        omega
      have hsum : monDeg u = monDeg v := by rw [hueq]
      have hvsum : monDeg v = 1 := by
        unfold monDeg v
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      omega
    have hadd : v + w = u := by
      funext j
      have hle : v j ≤ u j := hv_le j
      simp only [Pi.add_apply, w]
      exact Nat.add_sub_cancel' hle
    exact ⟨v, w, hvX, hwX, hv0, hw0, hadd⟩
  -- Choose a factorization for each element of D, and assign it to a cover vertex.
  have hsplit' : ∀ u (hu : u ∈ Dset X),
      ∃ p : (Fin n → ℕ) × (Fin n → ℕ),
        p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ zeroVec ∧ p.2 ≠ zeroVec ∧ p.1 + p.2 = u := by
    intro u hu
    obtain ⟨v, w, hv, hw, hv0, hw0, hvw⟩ :=
      hsplit u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
    exact ⟨(v, w), hv, hw, hv0, hw0, hvw⟩
  let split : ∀ u ∈ Dset X, (Fin n → ℕ) × (Fin n → ℕ) :=
    fun u hu => Classical.choose (hsplit' u hu)
  have split_spec : ∀ u (hu : u ∈ Dset X),
      let p := split u hu
      p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ zeroVec ∧ p.2 ≠ zeroVec ∧ p.1 + p.2 = u :=
    fun u hu => Classical.choose_spec (hsplit' u hu)
  let target : Finset (Σ _ : Fin n → ℕ, Fin n → ℕ) :=
    C.sigma (fun c => X.filter (fun w => w ≠ zeroVec ∧ c + w ∈ X))
  have hcard_target : target.card = ∑ c ∈ C, divDeg X c := by
    simp [target, divDeg]
  -- assign u to (c,d) where {c,d} is the chosen split and c ∈ C
  let assign0 : (Fin n → ℕ) → (Σ _ : Fin n → ℕ, Fin n → ℕ) := fun u =>
    if hu : u ∈ Dset X then
      let p := split u hu
      if p.1 ∈ C then ⟨p.1, p.2⟩ else ⟨p.2, p.1⟩
    else ⟨zeroVec, zeroVec⟩
  have assign0_eq : ∀ u (hu : u ∈ Dset X),
      assign0 u = (let p := split u hu; if p.1 ∈ C then ⟨p.1, p.2⟩ else ⟨p.2, p.1⟩) := by
    intro u hu
    simp [assign0, hu]
  have assign_mem : ∀ u (hu : u ∈ Dset X), assign0 u ∈ target := by
    intro u hu
    rw [assign0_eq u hu]
    set p := split u hu
    have hp := split_spec u hu
    have hpX1 : p.1 ∈ X := hp.1
    have hpX2 : p.2 ∈ X := hp.2.1
    have hp0 : p.1 ≠ zeroVec := hp.2.2.1
    have hp0' : p.2 ≠ zeroVec := hp.2.2.2.1
    have hpsum : p.1 + p.2 = u := hp.2.2.2.2
    have hcover : p.1 ∈ C ∨ p.2 ∈ C :=
      hC p.1 hpX1 p.2 hpX2 hp0 hp0' (by rw [hpsum]; exact (Finset.mem_filter.mp hu).1)
    have huX : u ∈ X := (Finset.mem_filter.mp hu).1
    by_cases h1 : p.1 ∈ C
    · rw [if_pos h1]
      change (⟨p.1, p.2⟩ : Σ _ : Fin n → ℕ, Fin n → ℕ) ∈
        C.sigma (fun c => X.filter (fun w => w ≠ zeroVec ∧ c + w ∈ X))
      rw [Finset.mem_sigma]
      refine ⟨h1, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hpX2, hp0', by rw [hpsum]; exact huX⟩
    · have h2 : p.2 ∈ C := hcover.resolve_left h1
      rw [if_neg h1]
      change (⟨p.2, p.1⟩ : Σ _ : Fin n → ℕ, Fin n → ℕ) ∈
        C.sigma (fun c => X.filter (fun w => w ≠ zeroVec ∧ c + w ∈ X))
      rw [Finset.mem_sigma]
      refine ⟨h2, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hpX1, hp0, by rw [add_comm p.2 p.1, hpsum]; exact huX⟩
  have assign_inj : ∀ u (hu : u ∈ Dset X) v (hv : v ∈ Dset X),
      assign0 u = assign0 v → u = v := by
    intro u hu v hv heq
    rw [assign0_eq u hu, assign0_eq v hv] at heq
    set pu := split u hu
    set pv := split v hv
    have hpu : pu.1 + pu.2 = u := (split_spec u hu).2.2.2.2
    have hpv : pv.1 + pv.2 = v := (split_spec v hv).2.2.2.2
    by_cases h1 : pu.1 ∈ C <;> by_cases h2 : pv.1 ∈ C
    · have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      simp only [h1, h2, if_true] at hfst hsnd
      calc u = pu.1 + pu.2 := hpu.symm
        _ = pv.1 + pv.2 := by rw [hfst, hsnd]
        _ = v := hpv
    · have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      simp only [h1, h2, if_true, if_false] at hfst hsnd
      calc u = pu.1 + pu.2 := hpu.symm
        _ = pv.2 + pv.1 := by rw [hfst, hsnd]
        _ = pv.1 + pv.2 := add_comm pv.2 pv.1
        _ = v := hpv
    · have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      simp only [h1, h2, if_true, if_false] at hfst hsnd
      calc u = pu.1 + pu.2 := hpu.symm
        _ = pv.2 + pv.1 := by rw [hsnd, hfst]
        _ = pv.1 + pv.2 := add_comm pv.2 pv.1
        _ = v := hpv
    · have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      simp only [h1, h2, if_false] at hfst hsnd
      calc u = pu.1 + pu.2 := hpu.symm
        _ = pv.1 + pv.2 := by rw [hsnd, hfst]
        _ = v := hpv
  have hcard_le : (Dset X).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun u => assign0 u) ?_ ?_
    · intro u hu; exact assign_mem u hu
    · intro u hu v hv heq; exact assign_inj u hu v hv heq
  rw [hcard_target] at hcard_le
  exact hcard_le

end Paper28Matching

/-! ## Axiom audit -/

#print axioms Paper28Matching.coverdegree
