import NumericalSemigroup.Paper13Finite
import NumericalSemigroup.Paper13Residue

/-!
# Paper 13, Section 4: the cycle dynamic-programming finite bridge (`prop:dp`)

This module translates the exact cycle computation of
`.ultramath/smxwhtr8z/m3/residue_verify.cpp` into explicit Lean predicates and
proves the semantic bridge: every numerical semigroup realizing a failure
partition with the structural properties of `prop:failuretable` produces a
feasible cycle assignment whose cycle score is at least its number `s` of
decomposable nonzero Apéry elements.  Consequently `prop:dp` follows from the
explicit finite predicate `CycleDPFiniteCheck`.

The DP checks the Apéry-minimality inequalities `eta ≤ rhs` for both
directions in each cycle `{x, x+m/2}` and counts equality directions (`eta =
rhs` with positive source) as decomposable residues.  The external exact
checker is `residue_verify.cpp` run on the saved failure rows
`fp26.txt` … `fp40.txt`; its output is `residue_verify_q26_40.out`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Cycle data and the finite DP predicate -/

/-- The order bit `δ_t = 1` iff `t > r* = m-1-ρ`. -/
def cycleBit (m rho t : ℕ) : ℕ :=
  if m - 1 - rho < t then 1 else 0

/-- The forward Kunz inequality in a cycle `{x, x+m/2}`:
`d_x - d_y - A ≤ δ_y - δ_i - δ_x` (with `ε = 0`). -/
def cycleIneqXY (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) (x : ℕ) : Prop :=
  let i := m / 2
  let y := x + m / 2
  let A := q - maxPart lam
  d x = 0 ∨
    (d x : ℤ) - (d y : ℤ) - (A : ℤ) ≤
      (cycleBit m rho y : ℤ) - (cycleBit m rho i : ℤ) - (cycleBit m rho x : ℤ)

/-- The backward Kunz inequality in a cycle `{x, x+m/2}`:
`d_y - d_x - A ≤ 1 + δ_x - δ_i - δ_y` (with `ε = 1`). -/
def cycleIneqYX (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) (x : ℕ) : Prop :=
  let i := m / 2
  let y := x + m / 2
  let A := q - maxPart lam
  d y = 0 ∨
    (d y : ℤ) - (d x : ℤ) - (A : ℤ) ≤
      (1 : ℤ) + (cycleBit m rho x : ℤ) -
        (cycleBit m rho i : ℤ) - (cycleBit m rho y : ℤ)

/-- The forward equality indicator: source deficit positive and `η = rhs`. -/
def cycleEqXY (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) (x : ℕ) : Prop :=
  let i := m / 2
  let y := x + m / 2
  let A := q - maxPart lam
  d x ≠ 0 ∧
    (d x : ℤ) - (d y : ℤ) - (A : ℤ) =
      (cycleBit m rho y : ℤ) - (cycleBit m rho i : ℤ) - (cycleBit m rho x : ℤ)

/-- The backward equality indicator. -/
def cycleEqYX (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) (x : ℕ) : Prop :=
  let i := m / 2
  let y := x + m / 2
  let A := q - maxPart lam
  d y ≠ 0 ∧
    (d y : ℤ) - (d x : ℤ) - (A : ℤ) =
      (1 : ℤ) + (cycleBit m rho x : ℤ) -
        (cycleBit m rho i : ℤ) - (cycleBit m rho y : ℤ)

/-- Forward equality indicator as a natural number (`1` or `0`). -/
noncomputable def cycleIndXY (q m rho : ℕ) (lam : List ℕ)
    (d : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if cycleEqXY q m rho lam d x then 1 else 0

/-- Backward equality indicator as a natural number (`1` or `0`). -/
noncomputable def cycleIndYX (q m rho : ℕ) (lam : List ℕ)
    (d : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if cycleEqYX q m rho lam d x then 1 else 0

/-- Contribution of one cycle to the DP score. -/
noncomputable def cycleContribution (q m rho : ℕ) (lam : List ℕ)
    (d : ℕ → ℕ) : ℕ := by
  classical
  exact ∑ x ∈ Finset.Ico 1 (m / 2),
    (cycleIndXY q m rho lam d x + cycleIndYX q m rho lam d x)

/-- A cycle assignment is feasible if both Kunz inequalities hold in each
cycle `{x, x+m/2}`. -/
def IsCycleFeasible (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ x ∈ Finset.Ico 1 (m / 2),
    cycleIneqXY q m rho lam d x ∧ cycleIneqYX q m rho lam d x

/-- An assignment of the deficit multiset `λ ∪ {0}^{m-1-h}` to the nonzero
residues, with `a₁` fixed at `i = m/2`, a zero fixed at `r* = m-1-ρ`, and `m`
even. -/
noncomputable def IsCycleAssignment (q m rho : ℕ) (lam : List ℕ)
    (d : ℕ → ℕ) : Prop := by
  classical
  exact
    let i := m / 2
    let rstar := m - 1 - rho
    m = 2 * (m / 2) ∧
      rstar ≠ i ∧
      d 0 = 0 ∧
      d i = maxPart lam ∧
      d rstar = 0 ∧
      (maxPart lam = q - 1 → ¬ (rstar < i)) ∧
      (∀ v : ℕ, ((Finset.Icc 1 (m - 1)).filter (fun r => d r = v)).card =
        if v = 0 then m - 1 - lam.length else lam.count v)

/-- Explicit finite input for Proposition `prop:dp`: the exact cycle DP
bound for every failure partition with the structural properties. -/
noncomputable def CycleDPFiniteCheck : Prop := by
  classical
  exact ∀ (q m Delta : ℕ) (lam : List ℕ),
    26 ≤ q → q ≤ 40 → 20 ≤ m → 1 ≤ Delta → Delta ≤ 2 * q - 1 →
    Paper9.IsDeficitPartition q Delta lam → lam.length ≤ m - 2 →
    IsFailurePartition q m Delta lam → IsStructuralFailure q lam →
    ∀ rho, rho ≤ m - 2 → ∀ d : ℕ → ℕ,
      IsCycleAssignment q m rho lam d →
      IsCycleFeasible q m rho lam d →
      cycleContribution q m rho lam d ≤ m * Delta / (q + Delta)

/-! ## Bit and Kunz-coordinate bridges -/

/-- The DP bit `cycleBit` agrees with the Paper 9 order bit `deltaBit`. -/
lemma cycleBit_eq_deltaBit (S : NS) (t : ℕ) :
    cycleBit S.mult S.rho t = Paper9.deltaBit S t := by
  unfold cycleBit Paper9.deltaBit Paper9.rstar
  by_cases h : t ≤ S.mult - 1 - S.rho
  · have hnot : ¬ (S.mult - 1 - S.rho < t) := by omega
    simp [h, hnot]
  · have hlt : S.mult - 1 - S.rho < t := by omega
    simp [h, hlt]

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- The Kunz minimality inequality in deficit coordinates: if
`u + v = r + m ε` with nonzero residues `u,v,r`, then
`d_u + d_v - d_r ≤ q + ε + δ_r - δ_u - δ_v`.  This is the inequality tested
by `residue_verify.cpp` (`eta ≤ rhs`). -/
lemma kunz_deficit_le (S : NS) {u v r eps : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (huv : u + v = r + S.mult * eps) :
    (Paper9.deficit S u : ℤ) + (Paper9.deficit S v : ℤ) -
        (Paper9.deficit S r : ℤ) ≤
      (S.q : ℤ) + (eps : ℤ) + (Paper9.deltaBit S r : ℤ) -
        (Paper9.deltaBit S u : ℤ) - (Paper9.deltaBit S v : ℤ) := by
  classical
  have hsum_mem : Paper9.aperyW S u + Paper9.aperyW S v ∈ S :=
    S.add_mem (Paper9.aperyW_mem hum) (Paper9.aperyW_mem hvm)
  have hmod : (Paper9.aperyW S u + Paper9.aperyW S v) % S.mult = r := by
    calc
      (Paper9.aperyW S u + Paper9.aperyW S v) % S.mult
          = (Paper9.aperyW S u % S.mult + Paper9.aperyW S v % S.mult) % S.mult :=
            Nat.add_mod _ _ _
      _ = (u + v) % S.mult := by rw [Paper9.aperyW_mod hum, Paper9.aperyW_mod hvm]
      _ = (r + S.mult * eps) % S.mult := by rw [huv]
      _ = r % S.mult := Nat.add_mul_mod_self_left r S.mult eps
      _ = r := Nat.mod_eq_of_lt hrm
  have hwle : Paper9.aperyW S r ≤ Paper9.aperyW S u + Paper9.aperyW S v :=
    (Paper9.mem_iff_aperyW_le (S := S) (r := r) hrm hmod).mp hsum_mem
  have hwu := Paper9.aperyW_eq_residue_add_mul_kunzK (S := S) hum
  have hwv := Paper9.aperyW_eq_residue_add_mul_kunzK (S := S) hvm
  have hwr := Paper9.aperyW_eq_residue_add_mul_kunzK (S := S) hrm
  have hk : Paper9.kunzK S r ≤
      eps + Paper9.kunzK S u + Paper9.kunzK S v := by
    have hle' : r + S.mult * Paper9.kunzK S r ≤
        r + S.mult * (eps + Paper9.kunzK S u + Paper9.kunzK S v) := by
      calc
        r + S.mult * Paper9.kunzK S r = Paper9.aperyW S r := hwr.symm
        _ ≤ Paper9.aperyW S u + Paper9.aperyW S v := hwle
        _ = (u + S.mult * Paper9.kunzK S u) +
              (v + S.mult * Paper9.kunzK S v) := by rw [hwu, hwv]
        _ = (u + v) + S.mult * (Paper9.kunzK S u + Paper9.kunzK S v) := by ring
        _ = (r + S.mult * eps) +
              S.mult * (Paper9.kunzK S u + Paper9.kunzK S v) := by rw [huv]
        _ = r + S.mult * (eps + Paper9.kunzK S u + Paper9.kunzK S v) := by ring
    have hcancel : S.mult * Paper9.kunzK S r ≤
        S.mult * (eps + Paper9.kunzK S u + Paper9.kunzK S v) :=
      (Nat.add_le_add_iff_left).mp hle'
    exact Nat.le_of_mul_le_mul_left hcancel S.mult_pos
  -- Convert `b_r = k_r + d_r` and `b_r = q - δ_r` into integer identities.
  have hku := Paper9.kunzK_le_bcoef (S := S) hu1 hum
  have hkv := Paper9.kunzK_le_bcoef (S := S) hv1 hvm
  have hkr := Paper9.kunzK_le_bcoef (S := S) hr1 hrm
  have hbu : Paper9.bcoef S u = Paper9.kunzK S u + Paper9.deficit S u := by
    unfold Paper9.deficit; omega
  have hbv : Paper9.bcoef S v = Paper9.kunzK S v + Paper9.deficit S v := by
    unfold Paper9.deficit; omega
  have hbr : Paper9.bcoef S r = Paper9.kunzK S r + Paper9.deficit S r := by
    unfold Paper9.deficit; omega
  have hbu_q : (Paper9.bcoef S u : ℤ) = (S.q : ℤ) - (Paper9.deltaBit S u : ℤ) := by
    have h := Paper9.bcoef_eq_q_sub_deltaBit S u
    have hdel := Paper9.deltaBit_le_one S u
    have hq := S.q_pos
    have hcast : (Paper9.bcoef S u : ℤ) =
        ((S.q - Paper9.deltaBit S u : ℕ) : ℤ) := by exact_mod_cast h
    rw [hcast, Nat.cast_sub (by omega : Paper9.deltaBit S u ≤ S.q)]
  have hbv_q : (Paper9.bcoef S v : ℤ) = (S.q : ℤ) - (Paper9.deltaBit S v : ℤ) := by
    have h := Paper9.bcoef_eq_q_sub_deltaBit S v
    have hdel := Paper9.deltaBit_le_one S v
    have hq := S.q_pos
    have hcast : (Paper9.bcoef S v : ℤ) =
        ((S.q - Paper9.deltaBit S v : ℕ) : ℤ) := by exact_mod_cast h
    rw [hcast, Nat.cast_sub (by omega : Paper9.deltaBit S v ≤ S.q)]
  have hbr_q : (Paper9.bcoef S r : ℤ) = (S.q : ℤ) - (Paper9.deltaBit S r : ℤ) := by
    have h := Paper9.bcoef_eq_q_sub_deltaBit S r
    have hdel := Paper9.deltaBit_le_one S r
    have hq := S.q_pos
    have hcast : (Paper9.bcoef S r : ℤ) =
        ((S.q - Paper9.deltaBit S r : ℕ) : ℤ) := by exact_mod_cast h
    rw [hcast, Nat.cast_sub (by omega : Paper9.deltaBit S r ≤ S.q)]
  have hbuZ : (Paper9.bcoef S u : ℤ) =
      (Paper9.kunzK S u : ℤ) + (Paper9.deficit S u : ℤ) := by exact_mod_cast hbu
  have hbvZ : (Paper9.bcoef S v : ℤ) =
      (Paper9.kunzK S v : ℤ) + (Paper9.deficit S v : ℤ) := by exact_mod_cast hbv
  have hbrZ : (Paper9.bcoef S r : ℤ) =
      (Paper9.kunzK S r : ℤ) + (Paper9.deficit S r : ℤ) := by exact_mod_cast hbr
  have hkZ : (Paper9.kunzK S r : ℤ) ≤
      (eps : ℤ) + (Paper9.kunzK S u : ℤ) + (Paper9.kunzK S v : ℤ) := by
    exact_mod_cast hk
  linarith

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- For a realizing semigroup with `m = 2i`, the forward direction of each
cycle satisfies the Kunz inequality recorded by `cycleIneqXY`. -/
lemma cycleIneqXY_of_semigroup (S : NS) (hq : 26 ≤ S.q)
    {i x : ℕ} (hi1 : 1 ≤ i) (hmi : S.mult = 2 * i)
    (hdi : Paper9.deficit S i = a1 S)
    (hx1 : 1 ≤ x) (hxi : x < i) :
    let y := x + S.mult / 2
    let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
    cycleIneqXY S.q S.mult S.rho (Paper9.semigroupDeficitPartition S) d x := by
  classical
  intro y d
  have hmhalf : S.mult / 2 = i := by
    rw [hmi]
    exact Nat.mul_div_right i (by norm_num)
  have hy : y = x + i := by dsimp [y]; rw [hmhalf]
  have him : i < S.mult := by omega
  have hxm : x < S.mult := by omega
  have hy1 : 1 ≤ y := by omega
  have hym : y < S.mult := by omega
  have hq2 : 2 ≤ S.q := by omega
  have ha1_le : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have hA_cast : (a1 S : ℤ) = (S.q : ℤ) - ((S.q - a1 S : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : a1 S ≤ S.q)]
    ring
  have hdx : d x = Paper9.deficit S x := by simp [d, show x ≠ 0 by omega]
  have hdy : d y = Paper9.deficit S y := by simp [d, show y ≠ 0 by omega]
  unfold cycleIneqXY
  dsimp only
  rw [hdx, hdy]
  by_cases hzero : Paper9.deficit S x = 0
  · left; exact hzero
  · right
    have hkunz := kunz_deficit_le S hi1 him hx1 hxm hy1 hym
      (by rw [hy]; omega : i + x = y + S.mult * 0)
    rw [hdi] at hkunz
    have hmax_eq : maxPart (Paper9.semigroupDeficitPartition S) = a1 S := rfl
    rw [hmhalf, ← hy, hmax_eq, Nat.cast_sub (by omega : a1 S ≤ S.q)]
    rw [cycleBit_eq_deltaBit S y, cycleBit_eq_deltaBit S i,
      cycleBit_eq_deltaBit S x]
    simp only [Nat.cast_zero, add_zero] at hkunz
    linarith

/-- For a realizing semigroup with `m = 2i`, the backward direction of each
cycle satisfies the Kunz inequality recorded by `cycleIneqYX`. -/
lemma cycleIneqYX_of_semigroup (S : NS) (hq : 26 ≤ S.q)
    {i x : ℕ} (hi1 : 1 ≤ i) (hmi : S.mult = 2 * i)
    (hdi : Paper9.deficit S i = a1 S)
    (hx1 : 1 ≤ x) (hxi : x < i) :
    let y := x + S.mult / 2
    let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
    cycleIneqYX S.q S.mult S.rho (Paper9.semigroupDeficitPartition S) d x := by
  classical
  intro y d
  have hmhalf : S.mult / 2 = i := by
    rw [hmi]
    exact Nat.mul_div_right i (by norm_num)
  have hy : y = x + i := by dsimp [y]; rw [hmhalf]
  have him : i < S.mult := by omega
  have hxm : x < S.mult := by omega
  have hy1 : 1 ≤ y := by omega
  have hym : y < S.mult := by omega
  have hq2 : 2 ≤ S.q := by omega
  have ha1_le : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have hdx : d x = Paper9.deficit S x := by simp [d, show x ≠ 0 by omega]
  have hdy : d y = Paper9.deficit S y := by simp [d, show y ≠ 0 by omega]
  unfold cycleIneqYX
  dsimp only
  rw [hdx, hdy]
  by_cases hzero : Paper9.deficit S y = 0
  · left; exact hzero
  · right
    have huv : i + y = x + S.mult * 1 := by
      rw [hy, hmi]; ring
    have hkunz := kunz_deficit_le S hi1 him hy1 hym hx1 hxm huv
    rw [hdi] at hkunz
    have hmax_eq : maxPart (Paper9.semigroupDeficitPartition S) = a1 S := rfl
    rw [hmhalf, ← hy, hmax_eq, Nat.cast_sub (by omega : a1 S ≤ S.q)]
    rw [cycleBit_eq_deltaBit S x, cycleBit_eq_deltaBit S i,
      cycleBit_eq_deltaBit S y]
    simp only [Nat.cast_one] at hkunz
    linarith

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- Count of residues with a given assigned deficit value in terms of the
semigroup deficit partition. -/
lemma filter_count_deficit (S : NS) (v : ℕ) :
    ((Finset.Icc 1 (S.mult - 1)).filter
      (fun r => (if r = 0 then 0 else Paper9.deficit S r) = v)).card =
    if v = 0 then S.mult - 1 - (Paper9.semigroupDeficitPartition S).length
    else (Paper9.semigroupDeficitPartition S).count v := by
  classical
  by_cases hv : v = 0
  · subst v
    have hset : (Finset.Icc 1 (S.mult - 1)).filter
        (fun r => (if r = 0 then 0 else Paper9.deficit S r) = 0) =
        (Paper9.nonzeroResidues S).filter (fun r => Paper9.deficit S r = 0) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Paper9.nonzeroResidues]
      constructor
      · rintro ⟨hr, h0⟩
        have hr0 : r ≠ 0 := by omega
        have hd : Paper9.deficit S r = 0 := by simpa [hr0] using h0
        exact ⟨hr, hd⟩
      · rintro ⟨hr, hd⟩
        have hr0 : r ≠ 0 := by omega
        exact ⟨hr, by simp [hr0, hd]⟩
    rw [hset, if_pos rfl]
    exact Paper9.zero_deficit_card S
  · rw [if_neg hv]
    have hset : (Finset.Icc 1 (S.mult - 1)).filter
        (fun r => (if r = 0 then 0 else Paper9.deficit S r) = v) =
        (Paper9.positiveDeficitResidues S).filter
          (fun r => Paper9.deficit S r = v) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hr, h0⟩
        have hr0 : r ≠ 0 := by omega
        have hdv : Paper9.deficit S r = v := by simpa [hr0] using h0
        have hpos : 0 < Paper9.deficit S r := by
          rw [hdv]
          exact Nat.pos_of_ne_zero hv
        exact ⟨Paper9.mem_positiveDeficitResidues.mpr ⟨hr.1, by omega, hpos⟩, hdv⟩
      · rintro ⟨hrp, hdv⟩
        obtain ⟨hr1, hrm, _⟩ := Paper9.mem_positiveDeficitResidues.mp hrp
        refine ⟨⟨hr1, by omega⟩, ?_⟩
        have hr0 : r ≠ 0 := by omega
        simp [hr0, hdv]
    rw [hset, ← count_semigroupDeficitPartition_eq S v]

/-- From the structural failure properties of `S` with respect to its own
deficit partition, construct the realizing cycle assignment for
`ρ = S.rho` and prove feasibility. -/
lemma actual_cycle_data (S : NS) (hq : 26 ≤ S.q) (hm : 20 ≤ S.mult)
    (hstruct : IsStructuralFailure S.q (Paper9.semigroupDeficitPartition S)) :
    ∃ i : ℕ, 1 ≤ i ∧ i < S.mult ∧ Paper9.deficit S i = a1 S ∧
      2 * i % S.mult = 0 ∧ S.mult = 2 * i ∧
      let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
      IsCycleAssignment S.q S.mult S.rho (Paper9.semigroupDeficitPartition S) d ∧
      IsCycleFeasible S.q S.mult S.rho (Paper9.semigroupDeficitPartition S) d := by
  classical
  obtain ⟨hAmax, hcount1, hhalf, hdom⟩ := hstruct
  -- `a1` is attained and the deficit partition is nonempty.
  have hne : Paper9.semigroupDeficitPartition S ≠ [] := by
    intro hempty
    have hmem : maxPart (Paper9.semigroupDeficitPartition S) ∈
        Paper9.semigroupDeficitPartition S := by
      apply List.count_pos_iff.mp
      rw [hcount1]
      norm_num
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨i, hi1, him, hdi_a1, hpos⟩ := exists_deficit_eq_a1 S hne
  have hdi_max : Paper9.deficit S i =
      maxPart (Paper9.semigroupDeficitPartition S) := hdi_a1
  have hdom' : a2 S < S.q - 2 * (S.q - a1 S) - 2 := by
    simpa [a2, a1] using hdom
  obtain ⟨h2i, hm2, hihalf⟩ := cor_selfpair S hi1 him hdi_a1 hdom'
  have hrho_le : S.rho ≤ S.mult - 2 := Paper9.rho_le_mult_sub_two S
  have hrstar_pos : 1 ≤ S.mult - 1 - S.rho := by omega
  have hrstar_ne_i : S.mult - 1 - S.rho ≠ i := by
    intro heq
    have hdi0 : Paper9.deficit S i = 0 := by
      rw [← heq]
      exact Paper9.deficit_rstar S
    omega
  let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
  have hd0 : d 0 = 0 := by simp [d]
  have hdi_d : d i = maxPart (Paper9.semigroupDeficitPartition S) := by
    have hi0 : i ≠ 0 := by omega
    simp [d, hi0, hdi_max]
  have hrstar_d : d (S.mult - 1 - S.rho) = 0 := by
    have h0 : S.mult - 1 - S.rho ≠ 0 := by omega
    simp only [d, if_neg h0]
    change Paper9.deficit S (Paper9.rstar S) = 0
    exact Paper9.deficit_rstar S
  have hm_even : S.mult = 2 * (S.mult / 2) := by
    rw [← hihalf]
    exact hm2
  have hdelta_cond : maxPart (Paper9.semigroupDeficitPartition S) = S.q - 1 →
      ¬ (S.mult - 1 - S.rho < i) := by
    intro hmax hlt
    have hq2 : 2 ≤ S.q := by omega
    have hdi_top : Paper9.deficit S i = S.q - 1 := by
      rw [show Paper9.deficit S i = maxPart (Paper9.semigroupDeficitPartition S) from hdi_max]
      exact hmax
    have hbit0 : Paper9.deltaBit S i = 0 :=
      Paper9.deltaBit_eq_zero_of_deficit_top hi1 him hq2 hdi_top
    have hcyc0 : cycleBit S.mult S.rho i = 0 := by
      rw [cycleBit_eq_deltaBit]
      exact hbit0
    unfold cycleBit at hcyc0
    simp [hlt] at hcyc0
  have hassign : IsCycleAssignment S.q S.mult S.rho
      (Paper9.semigroupDeficitPartition S) d := by
    unfold IsCycleAssignment
    dsimp only
    have hrstar_ne_half : S.mult - 1 - S.rho ≠ S.mult / 2 := by
      rw [← hihalf]
      exact hrstar_ne_i
    have hdi_half : d (S.mult / 2) = maxPart (Paper9.semigroupDeficitPartition S) := by
      rw [← hihalf]
      exact hdi_d
    refine ⟨hm_even, hrstar_ne_half, hd0, hdi_half, hrstar_d, ?_, ?_⟩
    · rw [← hihalf]
      exact hdelta_cond
    · intro v
      simpa [d] using filter_count_deficit S v
  have hfeas : IsCycleFeasible S.q S.mult S.rho
      (Paper9.semigroupDeficitPartition S) d := by
    intro x hx
    rw [← hihalf] at hx
    obtain ⟨hx1, hxi⟩ := Finset.mem_Ico.mp hx
    constructor
    · exact cycleIneqXY_of_semigroup S hq hi1 hm2 hdi_a1 hx1 hxi
    · exact cycleIneqYX_of_semigroup S hq hi1 hm2 hdi_a1 hx1 hxi
  exact ⟨i, hi1, him, hdi_a1, h2i, hm2, hassign, hfeas⟩

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- Actual witness at a low target `x < i` gives the backward equality
indicator in the cycle `{x, x+i}`. -/
lemma cycleEqYX_of_actual_witness_low (S : NS) (hq : 26 ≤ S.q)
    {i x : ℕ} (hi1 : 1 ≤ i) (hmi : S.mult = 2 * i)
    (hdi : Paper9.deficit S i = a1 S)
    (hx1 : 1 ≤ x) (hxi : x < i)
    (hwit : witnessVia S i x) :
    let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
    cycleEqYX S.q S.mult S.rho (Paper9.semigroupDeficitPartition S) d x := by
  classical
  intro d
  have hq2 : 2 ≤ S.q := by omega
  have ha1_le : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have hmhalf : S.mult / 2 = i := by
    rw [hmi]; exact Nat.mul_div_right i (by norm_num)
  have him : i < S.mult := by omega
  have hxm : x < S.mult := by omega
  have hx0 : 0 < x := by omega
  obtain ⟨j, hj1, hjm, hsum⟩ := hwit
  have hmod : (i + j) % S.mult = x :=
    witnessVia_mod_eq S him hjm hxm hsum
  have hj_eq : j = x + i :=
    source_eq_low (m := S.mult) hmi hi1 hx0 hxi hj1 hjm hmod
  rw [hj_eq] at hsum
  have hy1 : 1 ≤ x + i := by omega
  have hym : x + i < S.mult := by omega
  have hsum' : Paper9.aperyW S i + Paper9.aperyW S (x + i) = Paper9.aperyW S x := hsum
  have hdecl := Paper9.lem_deficit S hi1 him hy1 hym hx1 hxm hsum'
  obtain ⟨hpos, hid, _himp⟩ := hdecl
  have hypos : 0 < Paper9.deficit S (x + i) := hpos.2
  have heps : (if S.mult ≤ i + (x + i) then 1 else 0) = 1 := by
    have : S.mult ≤ i + (x + i) := by omega
    simp [this]
  have hid' := hid.1
  rw [heps] at hid'
  simp only [Nat.cast_one] at hid'
  have hdx : d x = Paper9.deficit S x := by
    have hxne : x ≠ 0 := by omega
    change (if x = 0 then 0 else Paper9.deficit S x) = Paper9.deficit S x
    rw [if_neg hxne]
  have hdy : d (x + i) = Paper9.deficit S (x + i) := by
    have hyne : x + i ≠ 0 := by omega
    change (if x + i = 0 then 0 else Paper9.deficit S (x + i)) =
      Paper9.deficit S (x + i)
    rw [if_neg hyne]
  unfold cycleEqYX
  dsimp only
  rw [hmhalf]
  have hmax_eq : maxPart (Paper9.semigroupDeficitPartition S) = a1 S := rfl
  rw [hmax_eq]
  refine ⟨?_, ?_⟩
  · rw [hdy]
    exact Nat.pos_iff_ne_zero.mp hypos
  · rw [hdx, hdy, Nat.cast_sub (by omega : a1 S ≤ S.q)]
    change (Paper9.deficit S (x + i) : ℤ) - (Paper9.deficit S x : ℤ) -
        ((S.q : ℤ) - (a1 S : ℤ)) =
      (1 : ℤ) + (cycleBit S.mult S.rho x : ℤ) -
        (cycleBit S.mult S.rho i : ℤ) -
        (cycleBit S.mult S.rho (x + i) : ℤ)
    rw [cycleBit_eq_deltaBit S x, cycleBit_eq_deltaBit S i,
      cycleBit_eq_deltaBit S (x + i)]
    linarith

/-- Actual witness at a high target `x+i` gives the forward equality
indicator in the cycle `{x, x+i}`. -/
lemma cycleEqXY_of_actual_witness_high (S : NS) (hq : 26 ≤ S.q)
    {i x : ℕ} (hi1 : 1 ≤ i) (hmi : S.mult = 2 * i)
    (hdi : Paper9.deficit S i = a1 S)
    (hx1 : 1 ≤ x) (hxi : x < i)
    (hwit : witnessVia S i (x + i)) :
    let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
    cycleEqXY S.q S.mult S.rho (Paper9.semigroupDeficitPartition S) d x := by
  classical
  intro d
  have hq2 : 2 ≤ S.q := by omega
  have ha1_le : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have hmhalf : S.mult / 2 = i := by
    rw [hmi]; exact Nat.mul_div_right i (by norm_num)
  have him : i < S.mult := by omega
  have hxm : x < S.mult := by omega
  have hx0 : 0 < x := by omega
  have hy1 : 1 ≤ x + i := by omega
  have hym : x + i < S.mult := by omega
  obtain ⟨j, hj1, hjm, hsum⟩ := hwit
  have hmod : (i + j) % S.mult = x + i :=
    witnessVia_mod_eq S him hjm hym hsum
  have hj_eq : j = x :=
    source_eq_high (m := S.mult) hmi hi1 hx0 hxi hj1 hjm hmod
  rw [hj_eq] at hsum
  have hsum' : Paper9.aperyW S i + Paper9.aperyW S x = Paper9.aperyW S (x + i) := hsum
  have hdecl := Paper9.lem_deficit S hi1 him hx1 hxm hy1 hym hsum'
  obtain ⟨hpos, hid, _himp⟩ := hdecl
  have hxpos : 0 < Paper9.deficit S x := hpos.2
  have heps : (if S.mult ≤ i + x then 1 else 0) = 0 := by
    have : ¬ (S.mult ≤ i + x) := by omega
    simp [this]
  have hid' := hid.1
  rw [heps] at hid'
  simp only [Nat.cast_zero, add_zero] at hid'
  have hdx : d x = Paper9.deficit S x := by
    have hxne : x ≠ 0 := by omega
    change (if x = 0 then 0 else Paper9.deficit S x) = Paper9.deficit S x
    rw [if_neg hxne]
  have hdy : d (x + i) = Paper9.deficit S (x + i) := by
    have hyne : x + i ≠ 0 := by omega
    change (if x + i = 0 then 0 else Paper9.deficit S (x + i)) =
      Paper9.deficit S (x + i)
    rw [if_neg hyne]
  unfold cycleEqXY
  dsimp only
  rw [hmhalf]
  have hmax_eq : maxPart (Paper9.semigroupDeficitPartition S) = a1 S := rfl
  rw [hmax_eq]
  refine ⟨?_, ?_⟩
  · rw [hdx]
    exact Nat.pos_iff_ne_zero.mp hxpos
  · rw [hdx, hdy, Nat.cast_sub (by omega : a1 S ≤ S.q)]
    change (Paper9.deficit S x : ℤ) - (Paper9.deficit S (x + i) : ℤ) -
        ((S.q : ℤ) - (a1 S : ℤ)) =
      (cycleBit S.mult S.rho (x + i) : ℤ) -
        (cycleBit S.mult S.rho i : ℤ) - (cycleBit S.mult S.rho x : ℤ)
    rw [cycleBit_eq_deltaBit S (x + i), cycleBit_eq_deltaBit S i,
      cycleBit_eq_deltaBit S x]
    linarith

/-- In a structural failure, every decomposable residue has a witnessing
pair involving the maximal-deficit residue `i`. -/
lemma decomposable_witness_via_of_structural (S : NS) (hq : 26 ≤ S.q)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi_a1 : Paper9.deficit S i = a1 S)
    (hhalf : 2 * a2 S < S.q - 1) :
    ∀ r ∈ Paper9.decomposableResidues S, witnessVia S i r := by
  classical
  intro r hr
  obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hr
  obtain ⟨p, hp1, hple, hpm, hsum⟩ :=
    Paper9.exists_ordered_apery_witness (r := r) hr
  have hp1m : p.1 < S.mult := lt_of_le_of_lt hple hpm
  have hp2_1 : 1 ≤ p.2 := by omega
  by_cases hp1i : p.1 = i
  · refine ⟨p.2, hp2_1, hpm, ?_⟩
    rw [hp1i] at hsum
    exact hsum
  · by_cases hp2i : p.2 = i
    · refine ⟨p.1, hp1, hp1m, ?_⟩
      rw [hp2i] at hsum
      rw [Nat.add_comm]
      exact hsum
    · exfalso
      have hle1 : Paper9.deficit S p.1 ≤ a2 S :=
        deficit_le_a2_of_ne_a1 S hp1 hp1m hi1 him hp1i hdi_a1
      have hle2 : Paper9.deficit S p.2 ≤ a2 S :=
        deficit_le_a2_of_ne_a1 S hp2_1 hpm hi1 him hp2i hdi_a1
      have hpairs := lem_pairsumbound S hp1 hp1m hp2_1 hpm hr1 hrm hsum
      omega

/-- If every decomposable residue has a witnessing pair involving `i`, the
number `s` equals `s_i`. -/
lemma sparseDecomposableCard_eq_selfPairCount_of_all_witness (S : NS) {i : ℕ}
    (h : ∀ r ∈ Paper9.decomposableResidues S, witnessVia S i r) :
    sparseDecomposableCard S = selfPairCount S i := by
  classical
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hself : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  have hle : selfPairCount S i ≤ sparseDecomposableCard S := by
    rw [hself]
    unfold sparseDecomposableCard
    exact Finset.card_filter_le _ _
  have hge : sparseDecomposableCard S ≤ selfPairCount S i := by
    rw [hself]
    unfold sparseDecomposableCard
    apply Finset.card_le_card
    intro r hr
    exact Finset.mem_filter.mpr ⟨hr, h (r) hr⟩
  exact le_antisymm hge hle

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

lemma cycleIndXY_eq_one {q m rho : ℕ} {lam : List ℕ} {d : ℕ → ℕ} {x : ℕ}
    (h : cycleEqXY q m rho lam d x) : cycleIndXY q m rho lam d x = 1 := by
  classical
  unfold cycleIndXY
  exact if_pos h

lemma cycleIndYX_eq_one {q m rho : ℕ} {lam : List ℕ} {d : ℕ → ℕ} {x : ℕ}
    (h : cycleEqYX q m rho lam d x) : cycleIndYX q m rho lam d x = 1 := by
  classical
  unfold cycleIndYX
  exact if_pos h

lemma cycleIndXY_nonneg (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) (x : ℕ) :
    0 ≤ cycleIndXY q m rho lam d x := Nat.zero_le _

lemma cycleIndYX_nonneg (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) (x : ℕ) :
    0 ≤ cycleIndYX q m rho lam d x := Nat.zero_le _

/-- Unfold `cycleContribution` into its explicit sum of indicators. -/
lemma cycleContribution_eq_sum (q m rho : ℕ) (lam : List ℕ) (d : ℕ → ℕ) :
    cycleContribution q m rho lam d =
      ∑ x ∈ Finset.Ico 1 (m / 2),
        (cycleIndXY q m rho lam d x + cycleIndYX q m rho lam d x) := by
  classical
  unfold cycleContribution
  rfl

/-- For an actual semigroup with the structural failure data, the DP cycle
score dominates `s_i = s`. -/
lemma cycleContribution_ge_selfPairCount_actual (S : NS) (hq : 26 ≤ S.q)
    {i : ℕ} (hi1 : 1 ≤ i) (hmi : S.mult = 2 * i)
    (hdi : Paper9.deficit S i = a1 S)
    (hhalf : 2 * a2 S < S.q - 1) :
    let lam := Paper9.semigroupDeficitPartition S
    let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
    selfPairCount S i ≤ cycleContribution S.q S.mult S.rho lam d := by
  classical
  intro lam d
  have hmhalf : S.mult / 2 = i := by
    rw [hmi]; exact Nat.mul_div_right i (by norm_num)
  have him : i < S.mult := by omega
  have hi_pos : 0 < i := by omega
  let T : Finset ℕ := Finset.Ico 1 i
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hWcard : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  -- Every `r ∈ W` maps to a cycle index `r % i ∈ T`.
  have hmod_mem : ∀ r ∈ W, r % i ∈ T := by
    intro r hr
    obtain ⟨hrDec, hwit⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
    have hrne : r ≠ i := by
      intro hri
      rw [hri] at hwit
      rcases hwit with ⟨j, hj1, hjm, hsum⟩
      have hwj : 0 < Paper9.aperyW S j := aperyW_pos_of_pos S hj1 hjm
      have hwi : 0 < Paper9.aperyW S i := aperyW_pos_of_pos S hi1 him
      have hsum' : Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S i := by
        simpa using hsum
      omega
    have hrlt : r < 2 * i := by omega
    have hrpos : 0 < r := by omega
    have hmodpos : 1 ≤ r % i := mod_pos_of_lt_two_mul hi_pos hrpos hrlt hrne
    have hmodlt : r % i < i := Nat.mod_lt r hi_pos
    exact Finset.mem_Ico.mpr ⟨hmodpos, hmodlt⟩
  have hfiber := Finset.card_eq_sum_card_fiberwise (s := W) (t := T)
    (f := fun r => r % i) (fun r hr => hmod_mem r hr)
  -- Bound each fiber by the two indicators of its cycle.
  have hfiber_le : ∀ x ∈ T,
      (W.filter (fun r => r % i = x)).card ≤
        cycleIndXY S.q S.mult S.rho lam d x +
          cycleIndYX S.q S.mult S.rho lam d x := by
    intro x hxT
    obtain ⟨hx1, hxi⟩ := Finset.mem_Ico.mp hxT
    let F : Finset ℕ := W.filter (fun r => r % i = x)
    change F.card ≤ cycleIndXY S.q S.mult S.rho lam d x +
      cycleIndYX S.q S.mult S.rho lam d x
    have hsub : F ⊆ ({x, x + i} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrW, hrx⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrDec, hwit⟩ := Finset.mem_filter.mp hrW
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
      have hrne : r ≠ i := by
        intro hri
        rw [hri] at hwit
        rcases hwit with ⟨j, hj1, hjm, hsum⟩
        have hwj : 0 < Paper9.aperyW S j := aperyW_pos_of_pos S hj1 hjm
        have hwi : 0 < Paper9.aperyW S i := aperyW_pos_of_pos S hi1 him
        have hsum' : Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S i := by
          simpa using hsum
        omega
      have hrlt : r < 2 * i := by omega
      have hrepr := eq_mod_or_mod_add_of_lt_two_mul hi_pos hrlt
      rcases hrepr with hlow | hhigh
      · rw [hrx] at hlow
        rw [hlow]
        simp
      · rw [hrx] at hhigh
        rw [hhigh]
        simp
    -- Helper: membership of `x` or `x+i` in `F` yields the corresponding equality.
    have hlow_eq : x ∈ F → cycleEqYX S.q S.mult S.rho lam d x := by
      intro hxF
      have hwitx : witnessVia S i x := by
        have h := Finset.mem_filter.mp hxF
        have hW := Finset.mem_filter.mp h.1
        exact hW.2
      exact cycleEqYX_of_actual_witness_low S hq hi1 hmi hdi hx1 hxi hwitx
    have hhigh_eq : x + i ∈ F → cycleEqXY S.q S.mult S.rho lam d x := by
      intro hyF
      have hwity : witnessVia S i (x + i) := by
        have h := Finset.mem_filter.mp hyF
        have hW := Finset.mem_filter.mp h.1
        exact hW.2
      exact cycleEqXY_of_actual_witness_high S hq hi1 hmi hdi hx1 hxi hwity
    by_cases hxF : x ∈ F
    · by_cases hyF : x + i ∈ F
      · -- both members: card ≤ 2 and both indicators are 1
        have hsub2 : F ⊆ ({x, x + i} : Finset ℕ) := hsub
        have hcard : F.card ≤ 2 := by
          have hc := Finset.card_le_card hsub2
          have hxy : x ≠ x + i := by omega
          have hcardpair : ({x, x + i} : Finset ℕ).card = 2 := by
            rw [Finset.card_pair hxy]
          omega
        have hYX := hlow_eq hxF
        have hXY := hhigh_eq hyF
        have h1 : cycleIndYX S.q S.mult S.rho lam d x = 1 := cycleIndYX_eq_one hYX
        have h2 : cycleIndXY S.q S.mult S.rho lam d x = 1 := cycleIndXY_eq_one hXY
        omega
      · -- only `x`: card ≤ 1, backward indicator is 1
        have hsub1 : F ⊆ ({x} : Finset ℕ) := by
          intro r hr
          have hmem := hsub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · simp
          · exact absurd hr hyF
        have hcard : F.card ≤ 1 := by
          have hc := Finset.card_le_card hsub1
          simpa using hc
        have hYX := hlow_eq hxF
        have h1 : cycleIndYX S.q S.mult S.rho lam d x = 1 := cycleIndYX_eq_one hYX
        have h2 : 0 ≤ cycleIndXY S.q S.mult S.rho lam d x := cycleIndXY_nonneg _ _ _ _ _ _
        omega
    · by_cases hyF : x + i ∈ F
      · -- only `x+i`: card ≤ 1, forward indicator is 1
        have hsub1 : F ⊆ ({x + i} : Finset ℕ) := by
          intro r hr
          have hmem := hsub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact absurd hr hxF
          · simp
        have hcard : F.card ≤ 1 := by
          have hc := Finset.card_le_card hsub1
          simpa using hc
        have hXY := hhigh_eq hyF
        have h2 : cycleIndXY S.q S.mult S.rho lam d x = 1 := cycleIndXY_eq_one hXY
        have h1 : 0 ≤ cycleIndYX S.q S.mult S.rho lam d x := cycleIndYX_nonneg _ _ _ _ _ _
        omega
      · -- neither: `F` is empty
        have hFempty : F = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro r hr
          have hmem := hsub hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hxF hr
          · exact hyF hr
        rw [hFempty]
        simp
  -- Sum the fiber bounds.
  have hsum_le : (∑ x ∈ T, (W.filter (fun r => r % i = x)).card) ≤
      ∑ x ∈ T,
        (cycleIndXY S.q S.mult S.rho lam d x +
          cycleIndYX S.q S.mult S.rho lam d x) :=
    Finset.sum_le_sum hfiber_le
  have hIco : Finset.Ico 1 (S.mult / 2) = T := by
    rw [hmhalf]
  have hcontr : cycleContribution S.q S.mult S.rho lam d =
      ∑ x ∈ T,
        (cycleIndXY S.q S.mult S.rho lam d x +
          cycleIndYX S.q S.mult S.rho lam d x) := by
    rw [cycleContribution_eq_sum]
    rw [hIco]
  rw [hWcard, hfiber, hcontr]
  exact hsum_le

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- Semantic output of `prop:dp`: for every semigroup realizing a failure
partition with the structural properties, `s ≤ ⌊mΔ/(q+Δ)⌋`.  The paper's
"no semigroup realizes the partition" alternative is discharged by the
presence of `S`. -/
def PropDpBridge : Prop :=
  ∀ S : NS, 26 ≤ S.q → S.q ≤ 40 → 20 ≤ S.mult →
    1 ≤ sparseDelta S → sparseDelta S ≤ 2 * S.q - 1 →
    IsFailurePartition S.q S.mult (sparseDelta S)
      (Paper9.semigroupDeficitPartition S) →
    sparseDecomposableCard S ≤
      S.mult * sparseDelta S / (S.q + sparseDelta S)

/-- **Proposition `prop:dp`.**  Conditional on the structural failure check
(`prop:failuretable`) and the exact cycle DP check (`residue_verify.cpp`),
every numerical semigroup realizing a failure partition satisfies
`s ≤ ⌊mΔ/(q+Δ)⌋`. -/
theorem prop_dp (hstruct : FailureStructuralCheck)
    (hdp : CycleDPFiniteCheck) : PropDpBridge := by
  classical
  intro S hq26 hq40 hm20 hD1 hD2 hfail
  have hq2 : 2 ≤ S.q := by omega
  let lam : List ℕ := Paper9.semigroupDeficitPartition S
  let d : ℕ → ℕ := fun r => if r = 0 then 0 else Paper9.deficit S r
  have hpart : Paper9.IsDeficitPartition S.q (sparseDelta S) lam :=
    Paper9.semigroupDeficitPartition_isDeficitPartition S hq2
  have hlen : lam.length ≤ S.mult - 2 :=
    Paper9.semigroupDeficitPartition_length_le S
  have hstructS : IsStructuralFailure S.q lam :=
    hstruct S.q (sparseDelta S) S.mult lam hq26 hq40 hD1 hD2 hm20 hpart hlen hfail
  have hstructS' := hstructS
  obtain ⟨hAmax, hcount1, hhalf, hdom⟩ := hstructS'
  obtain ⟨i, hi1, him, hdi_a1, h2i, hm2, hassign, hfeas⟩ :=
    actual_cycle_data S hq26 hm20 hstructS
  have hwit_all := decomposable_witness_via_of_structural S hq26 hi1 him hdi_a1 hhalf
  have hs_eq : sparseDecomposableCard S = selfPairCount S i :=
    sparseDecomposableCard_eq_selfPairCount_of_all_witness S hwit_all
  have hcontr : selfPairCount S i ≤
      cycleContribution S.q S.mult S.rho lam d :=
    cycleContribution_ge_selfPairCount_actual S hq26 hi1 hm2 hdi_a1 hhalf
  have hrho_le : S.rho ≤ S.mult - 2 := Paper9.rho_le_mult_sub_two S
  have hdpval : cycleContribution S.q S.mult S.rho lam d ≤
      S.mult * sparseDelta S / (S.q + sparseDelta S) :=
    hdp S.q S.mult (sparseDelta S) lam hq26 hq40 hm20 hD1 hD2 hpart hlen hfail
      hstructS S.rho hrho_le d hassign hfeas
  calc
    sparseDecomposableCard S = selfPairCount S i := hs_eq
    _ ≤ cycleContribution S.q S.mult S.rho lam d := hcontr
    _ ≤ S.mult * sparseDelta S / (S.q + sparseDelta S) := hdpval

end

end Paper13
end NumericalSemigroup
