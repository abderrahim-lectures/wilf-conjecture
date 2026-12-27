import NumericalSemigroup.Paper10Core

/-!
# Paper 10: clean-allocation invariants and the case `K = 1`

This candidate isolates the exact level-count input needed by
`prop:cleaninv`.  The top-level condition `alpha_q = a_{r+1}` is the
decomposable-top fact used in the paper's top-strip calculation.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

/-- Split a sum over `range (2*r)` into its even and odd indices. -/
lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    (∑ i ∈ Finset.range (2 * r), f i) =
      (∑ i ∈ Finset.range r, f (2 * i)) +
        (∑ i ∈ Finset.range r, f (2 * i + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc
        (∑ i ∈ Finset.range (2 * (r + 1)), f i) =
            ∑ i ∈ Finset.range ((2 * r + 1) + 1), f i := by
              rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
        _ = (∑ i ∈ Finset.range (2 * r + 1), f i) + f (2 * r + 1) :=
              Finset.sum_range_succ f (2 * r + 1)
        _ = ((∑ i ∈ Finset.range (2 * r), f i) + f (2 * r)) + f (2 * r + 1) := by
              rw [Finset.sum_range_succ f (2 * r)]
        _ = ((∑ i ∈ Finset.range r, f (2 * i)) +
              (∑ i ∈ Finset.range r, f (2 * i + 1)) + f (2 * r)) +
              f (2 * r + 1) := by rw [ih]
        _ = (∑ i ∈ Finset.range (r + 1), f (2 * i)) +
              (∑ i ∈ Finset.range (r + 1), f (2 * i + 1)) := by
              rw [Finset.sum_range_succ (fun i => f (2 * i)) r,
                Finset.sum_range_succ (fun i => f (2 * i + 1)) r]
              ac_rfl

/-- Split a sum over `range (2*r+1)` into even and odd indices. -/
lemma sum_range_even_odd_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    (∑ i ∈ Finset.range (2 * r + 1), f i) =
      (∑ i ∈ Finset.range (r + 1), f (2 * i)) +
        (∑ i ∈ Finset.range r, f (2 * i + 1)) := by
  rw [Finset.sum_range_succ f (2 * r), sum_range_even_odd f r,
    Finset.sum_range_succ (fun i => f (2 * i)) r]
  ac_rfl

/-- The weighted odd-level sum `T`, with index `i+1` corresponding to `s`. -/
def cleanT (r : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (2 * r - 2 * (i + 1) + 1) * a (i + 1)

/-- The upper-level sum `A = ∑_{s=2}^{r+1} a_s`. -/
def cleanA (r : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, a (i + 2)

/-- The sum `∑_{s=1}^{r+1} a_s` occurring in the top-strip cardinality. -/
def cleanTotal (r : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), a (i + 1)

/-- Split the total level sum into its first term and `A`. -/
lemma cleanTotal_eq_add_cleanA (r : ℕ) (a : ℕ → ℕ) :
    cleanTotal r a = a 1 + cleanA r a := by
  induction r with
  | zero => simp [cleanTotal, cleanA]
  | succ r ih =>
      simp only [cleanTotal, cleanA, Finset.sum_range_succ] at ih ⊢
      rw [show r + 1 + 1 = r + 2 by omega]
      omega

/-- Exact level data supplied by the clean-strata theorem. -/
structure CleanInvariantData (S : NS) where
  /-- Half the even depth. -/
  r : ℕ
  /-- The cardinality of `Delta`. -/
  K : ℕ
  /-- The sumset cardinalities `a_s = |s Delta|`. -/
  a : ℕ → ℕ
  /-- Clean allocations have `r ≥ 1`. -/
  hr : 1 ≤ r
  /-- The depth is `q = 2r`. -/
  hq : S.q = 2 * r
  /-- The left primitives are `m` and the first Apéry level. -/
  hPleft : S.Pleft.card = K + 1
  /-- The first sumset has cardinality `K`. -/
  ha_one : a 1 = K
  /-- Odd levels below the top have cardinality `a_s`. -/
  hodd : ∀ s : ℕ, 1 ≤ s → s ≤ r → S.alpha (2 * s - 1) = a s
  /-- Positive even levels below the top are empty. -/
  heven : ∀ s : ℕ, 1 ≤ s → s ≤ r - 1 → S.alpha (2 * s) = 0
  /-- The decomposable top Apéry level has cardinality `a_{r+1}`. -/
  htop : S.alpha S.q = a (r + 1)

/-- The positive even-level terms vanish, leaving only level zero. -/
lemma clean_even_weighted (S : NS) (D : CleanInvariantData S) :
    (∑ i ∈ Finset.range D.r, (2 * D.r - 2 * i) * S.alpha (2 * i)) =
      2 * D.r := by
  have hr := D.hr
  have hq2 : 2 ≤ S.q := by rw [D.hq]; omega
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.mul_zero, Nat.sub_zero]
    rw [(Paper9.prop_45 S hq2).2.2]
    simp
  · intro i hi hi0
    have hir : i ≤ D.r - 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [D.heven i (by omega) hir, Nat.mul_zero]
  · intro h0
    exfalso
    apply h0
    exact Finset.mem_range.mpr (by omega)

/-- The positive even-level terms vanish in the unweighted sum as well. -/
lemma clean_even_unweighted (S : NS) (D : CleanInvariantData S) :
    (∑ i ∈ Finset.range D.r, S.alpha (2 * i)) = 1 := by
  have hr := D.hr
  have hq2 : 2 ≤ S.q := by rw [D.hq]; omega
  rw [Finset.sum_eq_single 0]
  · exact (Paper9.prop_45 S hq2).2.2
  · intro i hi hi0
    have hir : i ≤ D.r - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact D.heven i (by omega) hir
  · intro h0
    exfalso
    apply h0
    exact Finset.mem_range.mpr (by omega)

/-- Rewrite the weighted odd-level sum using `a_s`. -/
lemma clean_odd_weighted (S : NS) (D : CleanInvariantData S) :
    (∑ i ∈ Finset.range D.r,
      (2 * D.r - (2 * i + 1)) * S.alpha (2 * i + 1)) = cleanT D.r D.a := by
  unfold cleanT
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i < D.r := Finset.mem_range.mp hi
  have ha := D.hodd (i + 1) (by omega) (by omega)
  rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] at ha
  rw [ha]
  rw [show 2 * D.r - (2 * i + 1) =
    2 * D.r - 2 * (i + 1) + 1 by omega]

/-- Rewrite the unweighted odd-level sum using `a_s`. -/
lemma clean_odd_unweighted (S : NS) (D : CleanInvariantData S) :
    (∑ i ∈ Finset.range D.r, S.alpha (2 * i + 1)) =
      ∑ i ∈ Finset.range D.r, D.a (i + 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i < D.r := Finset.mem_range.mp hi
  rw [← D.hodd (i + 1) (by omega) (by omega)]
  congr 2

/-- The clean-allocation left-part formula `|L| = 2r + T`. -/
lemma clean_L_card (S : NS) (D : CleanInvariantData S) :
    S.L.card = 2 * D.r + cleanT D.r D.a := by
  have hr := D.hr
  have hq2 : 2 ≤ S.q := by rw [D.hq]; omega
  rw [(Paper9.prop_45 S hq2).2.1, D.hq,
    sum_range_even_odd]
  rw [clean_even_weighted S D, clean_odd_weighted S D]

/-- The clean-allocation top decomposable count `d_q = 1 + ∑ a_s`. -/
lemma clean_dq (S : NS) (D : CleanInvariantData S) :
    S.dq = 1 + cleanTotal D.r D.a := by
  have hr := D.hr
  have hq2 : 2 ≤ S.q := by rw [D.hq]; omega
  rw [(Paper9.prop_45 S hq2).1, D.hq]
  rw [show 2 * D.r + 1 = 2 * D.r + 1 by rfl,
    sum_range_even_odd_succ]
  rw [Finset.sum_range_succ (fun i => S.alpha (2 * i)) D.r,
    clean_even_unweighted S D, clean_odd_unweighted S D]
  have htop : S.alpha (2 * D.r) = D.a (D.r + 1) := by
    rw [← D.hq]
    exact D.htop
  rw [htop]
  unfold cleanTotal
  rw [Finset.sum_range_succ]
  omega

end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10

/-- **Paper 10, `prop:cleaninv`.**  All five clean-allocation invariant
formulas, derived from the exact odd/even/top level-count data. -/
theorem prop_cleaninv_of_data (S : NS) (D : CleanInvariantData S) :
    S.L.card = 2 * D.r + cleanT D.r D.a ∧
    S.p S.q = S.mult - 1 - cleanTotal D.r D.a ∧
    S.embeddingDim = D.K + 1 + S.p S.q ∧
    S.mult = 1 + D.K + cleanA D.r D.a + S.p S.q ∧
    S.W = ((D.K : ℤ) + 1 + (S.p S.q : ℤ)) * (cleanT D.r D.a : ℤ) -
      2 * (D.r : ℤ) * (cleanA D.r D.a : ℤ) + (S.rho : ℤ) := by
  have hL := clean_L_card S D
  have hdq := clean_dq S D
  have hpadd := S.p_q_add_dq
  have hp : S.p S.q = S.mult - 1 - cleanTotal D.r D.a := by
    omega
  have he : S.embeddingDim = D.K + 1 + S.p S.q := by
    rw [S.embeddingDim_eq_Pleft_add_pq, D.hPleft]
  have htotal := cleanTotal_eq_add_cleanA D.r D.a
  have hm : S.mult = 1 + D.K + cleanA D.r D.a + S.p S.q := by
    rw [hdq, htotal, D.ha_one] at hpadd
    omega
  refine ⟨hL, hp, he, hm, ?_⟩
  have hLZ : (S.L.card : ℤ) =
      2 * (D.r : ℤ) + (cleanT D.r D.a : ℤ) := by
    exact_mod_cast hL
  have heZ : (S.embeddingDim : ℤ) =
      (D.K : ℤ) + 1 + (S.p S.q : ℤ) := by
    exact_mod_cast he
  have hmZ : (S.mult : ℤ) =
      1 + (D.K : ℤ) + (cleanA D.r D.a : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast hm
  have hqZ : (S.q : ℤ) = 2 * (D.r : ℤ) := by
    exact_mod_cast D.hq
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  rw [hqZ, hmZ] at hcZ
  have hc : (S.conductor : ℤ) =
      2 * (D.r : ℤ) *
        (1 + (D.K : ℤ) + (cleanA D.r D.a : ℤ) + (S.p S.q : ℤ)) -
        (S.rho : ℤ) := by
    linarith
  unfold NS.W
  rw [heZ, hLZ, hc]
  ring

end Paper10
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10

/-- For a singleton `Delta`, the upper-level sum is `A = r`. -/
lemma cleanA_one (r : ℕ) : cleanA r (fun _ => 1) = r := by
  simp [cleanA]

/-- For a singleton `Delta`, the weighted odd-level sum is `T = r^2`. -/
lemma cleanT_one (r : ℕ) (hr : 1 ≤ r) : cleanT r (fun _ => 1) = r ^ 2 := by
  unfold cleanT
  simp only [Nat.mul_one]
  calc
    (∑ i ∈ Finset.range r, (2 * r - 2 * (i + 1) + 1)) =
        ∑ i ∈ Finset.range r, (2 * (r - 1 - i) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      omega
    _ = 2 * (∑ i ∈ Finset.range r, (r - 1 - i)) + r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ = 2 * (∑ i ∈ Finset.range r, i) + r := by
      rw [Finset.sum_range_reflect (fun i : ℕ => i) r]
    _ = (∑ i ∈ Finset.range r, i) * 2 + r := by ac_rfl
    _ = r * (r - 1) + r := by rw [Finset.sum_range_id_mul_two]
    _ = r * (r - 1) + r * 1 := by simp
    _ = r * ((r - 1) + 1) := by rw [Nat.mul_add]
    _ = r ^ 2 := by rw [Nat.sub_add_cancel hr, pow_two]

/-- **Paper 10, `prop:cleanK1`, corrected.**  A clean allocation with
singleton `Delta` has `W = r^2*p_q+rho`, and hence satisfies Wilf's inequality.
The paper prints `r^2*(1+p_q)+rho`; the next theorem records that erratum. -/
theorem prop_cleanK1_of_data (S : NS) (D : CleanInvariantData S) (hK : D.K = 1)
    (ha : ∀ s : ℕ, 1 ≤ s → D.a s = 1) :
    S.W = (D.r : ℤ) ^ 2 * (S.p S.q : ℤ) + (S.rho : ℤ) ∧
      0 ≤ S.W := by
  have hT : cleanT D.r D.a = D.r ^ 2 := by
    calc
      cleanT D.r D.a = cleanT D.r (fun _ => 1) := by
        unfold cleanT
        apply Finset.sum_congr rfl
        intro i hi
        rw [ha (i + 1) (by omega)]
      _ = D.r ^ 2 := cleanT_one D.r D.hr
  have hA : cleanA D.r D.a = D.r := by
    calc
      cleanA D.r D.a = cleanA D.r (fun _ => 1) := by
        unfold cleanA
        apply Finset.sum_congr rfl
        intro i hi
        rw [ha (i + 2) (by omega)]
      _ = D.r := cleanA_one D.r
  have hW := (prop_cleaninv_of_data S D).2.2.2.2
  have hW' : S.W = (D.r : ℤ) ^ 2 * (S.p S.q : ℤ) + (S.rho : ℤ) := by
    rw [hW, hK, hT, hA, Nat.cast_pow]
    ring
  refine ⟨hW', ?_⟩
  rw [hW']
  positivity

/-- The formula printed in `prop:cleanK1` is false for every clean allocation:
it exceeds the actual Wilf number by `r^2`, which is positive since `r ≥ 1`. -/
theorem prop_cleanK1_printed_formula_false (S : NS) (D : CleanInvariantData S)
    (hK : D.K = 1) (ha : ∀ s : ℕ, 1 ≤ s → D.a s = 1) :
    S.W ≠ (D.r : ℤ) ^ 2 * (1 + (S.p S.q : ℤ)) + (S.rho : ℤ) := by
  rw [(prop_cleanK1_of_data S D hK ha).1]
  intro h
  have hr : (0 : ℤ) < (D.r : ℤ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D.hr)
  have hr2 : (0 : ℤ) < (D.r : ℤ) ^ 2 := sq_pos_of_pos hr
  nlinarith

end Paper10
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper10

/-- Every iterated sumset of a singleton has cardinality one. -/
lemma card_sumSetN_singleton (d s : ℕ) :
    (Paper9.sumSetN ({d} : Finset ℕ) s).card = 1 := by
  rw [Paper9.card_sumSetN_of_injective (fun u v _ => Subsingleton.elim u v)]
  simp

/-- If `Delta` has cardinality one, all its positive iterated sumsets have
cardinality one; this discharges the arithmetic side condition of
`prop_cleanK1`. -/
lemma card_sumSetN_eq_one_of_card_eq_one {Δ : Finset ℕ} (hΔ : Δ.card = 1)
    (s : ℕ) : (Paper9.sumSetN Δ s).card = 1 := by
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hΔ
  exact card_sumSetN_singleton d s

end Paper10
end NumericalSemigroup

