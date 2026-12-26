import NumericalSemigroup.Paper6Q8Feasible

/-!
# Profile-cell certificate interface for `lem:q8lp`

This module exposes the exact profile-cell predicate consumed by the
analytic dual-certificate packages of Paper 6:
* `prof6 S = [p_1,...,p_6]` for a depth-eight semigroup with `p_7 = 0`;
* `capProfile p τ` is the multiset capacity `c_τ` computed from the
  profile `p` alone;
* `ProfileCellCert p n c` is the existence of a compressed dual
  certificate on cell `c` with strict margin `> -1`;
* `Q8ProfileCertCoverage` demands `ProfileCellCert p n c` for every
  length-six profile `p` with `p_1 >= 1`, `3 <= sum p <= 8`, and every
  one of the `36` cells `c ∈ cells36`;
* `Q8CertCoverage` (semigroup form) is derived from profile coverage,
  and `lem_q8lp_of_profileCertCoverage` yields Paper 6's Lemma
  `lem:q8lp` (`W_0(S) >= Phi_8(n)` for `q=8`, `p_7=0`, `3<=n<=8`)
  conditional on the finite profile-cell certificate data.
-/

open scoped BigOperators
open NumericalSemigroup

namespace Q8LP

noncomputable section

/-- The six-entry left profile `[p_1,...,p_6]` of a depth-eight
semigroup with `p_7 = 0`. -/
def prof6 (S : NS) : List Nat :=
  [S.p 1, S.p 2, S.p 3, S.p 4, S.p 5, S.p 6]

/-- Profile function `j ↦ p_j` from a list `p = [p_1,...,p_6]`. -/
def pFun (p : List Nat) (j : Nat) : Nat := p.getD (j - 1) 0

/-- Level cardinality `b_u` computed from a length-six profile list. -/
def bProfile (p : List Nat) (u : Fin 6) : Nat :=
  if u.1 = 0 then p.getD 0 0 - 1 else p.getD u.1 0

/-- Multiset type capacity `c_τ` computed from a length-six profile. -/
def capProfile (p : List Nat) (τ : TypeIdx) : Nat :=
  ∏ u : Fin 6, Nat.choose (bProfile p u + cnt τ u - 1) (cnt τ u)

/-- `pFun (prof6 S)` agrees with `S.p` on levels `1..6`. -/
lemma pFun_prof6 (S : NS) {j : Nat} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    pFun (prof6 S) j = S.p j := by
  interval_cases j <;> simp [pFun, prof6]

/-- `bProfile (prof6 S) u = bOf S u`. -/
lemma bProfile_prof6 (S : NS) (u : Fin 6) :
    bProfile (prof6 S) u = bOf S u := by
  fin_cases u <;> simp [bProfile, bOf, prof6]

/-- `capOf S τ = capProfile (prof6 S) τ`. -/
lemma capOf_eq_capProfile (S : NS) (τ : TypeIdx) :
    capOf S τ = capProfile (prof6 S) τ := by
  unfold capOf capProfile
  apply Finset.prod_congr rfl
  intro u _
  rw [bProfile_prof6]

/-- The left profile of `S` has cardinality `Pleft.card` when `q=8`
and `p_7 = 0`. -/
lemma sum_prof6_eq_Pleft {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) :
    (prof6 S).sum = S.Pleft.card := by
  classical
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  rw [hq] at hcard
  have hI : (Finset.Icc 1 7 : Finset Nat) = Finset.Icc 1 6 ∪ {7} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint (Finset.Icc 1 6 : Finset Nat) ({7} : Finset Nat) := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hjs
    omega
  rw [hI, Finset.sum_union hdisj, Finset.sum_singleton, hp7, add_zero] at hcard
  -- Explicit sum of the six-entry profile list.
  have hsum6 : (∑ j ∈ (Finset.Icc 1 6 : Finset Nat), S.p j) = (prof6 S).sum := by
    have hI6 : (Finset.Icc 1 6 : Finset Nat) = ({1,2,3,4,5,6} : Finset Nat) := by
      decide
    rw [hI6]
    simp [prof6, Finset.sum_insert, add_comm, add_left_comm, add_assoc]
  rw [← hsum6]
  exact hcard.symm

/-- `prof6 S` has length six and starts with a positive entry. -/
lemma prof6_length_pos (S : NS) :
    (prof6 S).length = 6 ∧ 1 ≤ (prof6 S).getD 0 0 := by
  constructor
  · simp [prof6]
  · simp [prof6]
    exact GeneralProfileBands.p_one_pos (S := S)

/-- One profile-cell certificate: a compressed dual certificate on cell
`c` for profile `p` and total `n`, with strict margin `> -1`. -/
def ProfileCellCert (p : List Nat) (n : Nat) (c : Cell) : Prop :=
  ∃ (yType : TypeIdx → ℚ) (yR : Nat → ℚ) (yH : Nat → Nat → ℚ),
    DualFeasible n c rOf (loOf c) (hiOf c) (H1Of (pFun p)) yType yR yH ∧
    (-1 : ℚ) <
      linConst n (FinalConditional.Phi 8 n) (pFun p) c.lam +
        dualObj n rOf (capProfile p) (H1Of (pFun p)) yType yR yH + c.extra

/-- **Profile-cell certificate coverage** for `lem:q8lp`: every length-six
profile with `p_1 >= 1` and `3 <= n <= 8` has a strict-margin dual
certificate on each of the `36` cells. -/
def Q8ProfileCertCoverage : Prop :=
  ∀ (n : Nat), 3 ≤ n → n ≤ 8 →
    ∀ (p : List Nat), p.length = 6 → 1 ≤ p.getD 0 0 → p.sum = n →
      ∀ c ∈ cells36, ProfileCellCert p n c

/-- Profile-cell coverage implies the semigroup-level coverage predicate. -/
theorem certCoverage_of_profileCertCoverage
    (hcov : Q8ProfileCertCoverage) : Q8CertCoverage := by
  intro S hq hp7 hlo hhi
  -- Find the cell containing `α = ρ / m`.
  obtain ⟨c, hc, hcont⟩ := exists_cell_cells36 (alphaQ_nonneg S) (alphaQ_lt_one S)
  refine ⟨c, hc, hcont, ?_⟩
  -- Instantiate the profile certificate for `prof6 S`.
  have hp := prof6_length_pos S
  have hsum := sum_prof6_eq_Pleft hq hp7
  have hcert := hcov S.Pleft.card hlo hhi (prof6 S) hp.1 hp.2 (by rw [hsum])
    c hc
  rcases hcert with ⟨yType, yR, yH, hdual, hgt⟩
  refine ⟨yType, yR, yH, ?_, ?_⟩
  · -- Identify `pFun (prof6 S)` with `S.p` on the relevant range.
    have hH1 : H1Of (pFun (prof6 S)) = H1Of (fun j => S.p j) := by
      funext w
      unfold H1Of
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjw : j ≤ min w 6 := (Finset.mem_Icc.mp hj).2
      exact pFun_prof6 S hj1 (by omega)
    rw [← hH1]
    exact hdual
  · have hH1 : H1Of (pFun (prof6 S)) = H1Of (fun j => S.p j) := by
      funext w
      unfold H1Of
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjw : j ≤ min w 6 := (Finset.mem_Icc.mp hj).2
      exact pFun_prof6 S hj1 (by omega)
    have hLin : linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
        (fun j => S.p j) c.lam =
        linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
          (pFun (prof6 S)) c.lam := by
      unfold linConst
      have hs : (∑ j ∈ (Finset.Icc 1 6 : Finset Nat),
            (((j : ℚ) - 1) * (S.p j : ℚ))) =
          ∑ j ∈ (Finset.Icc 1 6 : Finset Nat),
            (((j : ℚ) - 1) * (pFun (prof6 S) j : ℚ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj6 : j ≤ 6 := (Finset.mem_Icc.mp hj).2
        rw [pFun_prof6 S hj1 hj6]
      rw [hs]
    have hObj : dualObj S.Pleft.card rOf (capOf S)
        (H1Of (fun j => S.p j)) yType yR yH =
        dualObj S.Pleft.card rOf (capProfile (prof6 S))
          (H1Of (pFun (prof6 S))) yType yR yH := by
      unfold dualObj
      have hcap : capOf S = capProfile (prof6 S) := by
        funext τ; exact capOf_eq_capProfile S τ
      rw [hcap, hH1]
    rw [hLin, hObj]
    exact hgt

/-- **Lemma `lem:q8lp` from profile-cell certificate coverage.**  For
every semigroup of depth eight with `p_7 = 0` and `3 <= n <= 8`,
`Phi_8(n) <= W_0(S)`. -/
theorem lem_q8lp_of_profileCertCoverage
    (hcov : Q8ProfileCertCoverage) :
    ∀ S : NS, S.q = 8 → S.p 7 = 0 →
      3 ≤ S.Pleft.card → S.Pleft.card ≤ 8 →
      FinalConditional.Phi 8 S.Pleft.card ≤ S.W0 :=
  lem_q8lp_of_certCoverage (certCoverage_of_profileCertCoverage hcov)

end
end Q8LP
