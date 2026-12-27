import NumericalSemigroup.Paper8Free
import NumericalSemigroup.TopLayerGeneral

/-!
# Paper 8 (`wilf-corrected-general-profiles`, v2): the profile-free bound

This module formalizes Corollary `cor:free`:

for every numerical semigroup `S` of depth `q ≥ 5` and every
`n = |P ∩ L| ≥ 1`,
`W_0(S) ≥ C_q(n) = n^2 - C(n+q-1, q-1)`.

The proof is a strong induction on `n = |P ∩ L|` following the paper:

* if `p_{q-1} > 0`, the top-layer transfer `lem:toplayer` reduces to the
  cutoff semigroup `U = topNS S` with `n_U = n - p_{q-1} < n`, and the
  difference `C_q(m) - Phi_q(m) = -C(m+q-2,q-2)` is nonincreasing in `m`;
* if `p_{q-1} = 0`, then `L_p ≤ (q-3)(n-1)`, so the band bound
  `thm:band` and the binomial inequality `lem:binom` give the result.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.GeneralProfileBands

set_option maxHeartbeats 1000000

namespace NumericalSemigroup
namespace Paper8

/-! ## The difference `C_q - Phi_q` -/

/-- Exact difference: for `q ≥ 4`,
`C_q(m) - Phi_q(m) = -C(m+q-2, q-2)`. -/
lemma Cq_sub_Phi_eq (q m : ℕ) (hq : 4 ≤ q) :
    Cq q m - FinalConditional.Phi q m =
      -(Nat.choose (m + q - 2) (q - 2) : ℤ) := by
  unfold Cq
  rw [GeneralProfileBands.Phi_closed_form q m hq]
  -- Pascal: `C(m+q-1,q-1) = C(m+q-2,q-2) + C(m+q-2,q-1)`.
  have hp := Nat.choose_succ_succ (m + q - 2) (q - 2)
  simp only [Nat.succ_eq_add_one] at hp
  have hq1 : q - 2 + 1 = q - 1 := by omega
  have hm1 : m + q - 2 + 1 = m + q - 1 := by omega
  rw [hq1, hm1] at hp
  have hpZ : (Nat.choose (m + q - 1) (q - 1) : ℤ) =
      (Nat.choose (m + q - 2) (q - 2) : ℤ) +
        (Nat.choose (m + q - 2) (q - 1) : ℤ) := by exact_mod_cast hp
  rw [hpZ]
  ring

/-- For `k ≤ n`, `C_q(n) - Phi_q(n) ≤ C_q(k) - Phi_q(k)`: the negative
binomial term is larger (less negative) at the smaller argument `k`. -/
lemma Cq_sub_Phi_mono (q k n : ℕ) (hq : 4 ≤ q) (hkn : k ≤ n) :
    Cq q n - FinalConditional.Phi q n ≤
      Cq q k - FinalConditional.Phi q k := by
  rw [Cq_sub_Phi_eq q n hq, Cq_sub_Phi_eq q k hq]
  -- Monotonicity of `C(· + q - 2, q - 2)` in the top index.
  have hchoose : Nat.choose (k + q - 2) (q - 2) ≤
      Nat.choose (n + q - 2) (q - 2) :=
    Nat.choose_le_choose (q - 2) (by omega : k + q - 2 ≤ n + q - 2)
  have hchooseZ : (Nat.choose (k + q - 2) (q - 2) : ℤ) ≤
      (Nat.choose (n + q - 2) (q - 2) : ℤ) := by exact_mod_cast hchoose
  linarith

/-! ## The weight estimate when `p_{q-1} = 0` -/

/-- If `q ≥ 5` and `p_{q-1} = 0`, then `L_p ≤ (q-3)(n-1)`. -/
lemma Lp_le_of_last_zero (S : NS) (hq : 5 ≤ S.q) (hp : S.p (S.q - 1) = 0) :
    Lp S ≤ (S.q - 3) * (S.Pleft.card - 1) := by
  -- Rewrite `L_p` as a sum over `2 ≤ j ≤ q-2`; the `j=1` and `j=q-1`
  -- terms vanish.
  have hLp_eq : Lp S = ∑ j ∈ Finset.Icc 2 (S.q - 2), (j - 1) * S.p j := by
    unfold Lp
    -- Split off `j = 1` from `Icc 1 (q-1)`.
    have hsplit := GeneralProfileBands.sum_Icc_one_split
      (fun j => (j - 1) * S.p j) (by omega : 1 ≤ S.q - 1)
    rw [hsplit]
    have hzero1 : ((1 : ℕ) - 1) * S.p 1 = 0 := by norm_num
    rw [hzero1, zero_add]
    -- Split off `j = q-1` from `Icc 2 (q-1)`.
    have hI : Finset.Icc 2 (S.q - 1) =
        Finset.Icc 2 (S.q - 2) ∪ ({S.q - 1} : Finset ℕ) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 2 (S.q - 2)) ({S.q - 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_Icc] at hj
      simp only [Finset.mem_singleton] at hj'
      omega
    rw [hI, Finset.sum_union hdisj, Finset.sum_singleton]
    have hlast0 : ((S.q - 1) - 1) * S.p (S.q - 1) = 0 := by rw [hp, mul_zero]
    rw [hlast0, add_zero]
  -- Bound each coefficient by `q - 3`.
  have hstep : (∑ j ∈ Finset.Icc 2 (S.q - 2), (j - 1) * S.p j) ≤
      (S.q - 3) * ∑ j ∈ Finset.Icc 2 (S.q - 2), S.p j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjle : j - 1 ≤ S.q - 3 := by omega
    exact Nat.mul_le_mul_right (S.p j) hjle
  -- The remaining profile sum is `n - p_1 ≤ n - 1`.
  have hsum_le : (∑ j ∈ Finset.Icc 2 (S.q - 2), S.p j) ≤
      S.Pleft.card - 1 := by
    -- Decompose `|P ∩ L| = p_1 + ∑_{2..q-2} p_j + p_{q-1}`.
    have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
    have hI : Finset.Icc 1 (S.q - 1) =
        ({1} : Finset ℕ) ∪ Finset.Icc 2 (S.q - 2) ∪ ({S.q - 1} : Finset ℕ) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 2) := by simp
    have hnotlast : (S.q - 1 : ℕ) ∉ (Finset.Icc 2 (S.q - 2) ∪ ({1} : Finset ℕ)) := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega
    have hsumcomp : (∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j) =
        S.p 1 + ((∑ j ∈ Finset.Icc 2 (S.q - 2), S.p j) + S.p (S.q - 1)) := by
      have hdisj_top : Disjoint
          (({1} : Finset ℕ) ∪ Finset.Icc 2 (S.q - 2)) ({S.q - 1} : Finset ℕ) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj hj'
        omega
      have hdisj_one : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (S.q - 2)) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hj'
        omega
      rw [hI, Finset.sum_union hdisj_top, Finset.sum_union hdisj_one,
        Finset.sum_singleton, Finset.sum_singleton]
      ring
    rw [hsumcomp, hp, add_zero] at hcard
    have hp1 : 1 ≤ S.p 1 := GeneralProfileBands.p_one_pos (S := S)
    omega
  calc
    Lp S = ∑ j ∈ Finset.Icc 2 (S.q - 2), (j - 1) * S.p j := hLp_eq
    _ ≤ (S.q - 3) * ∑ j ∈ Finset.Icc 2 (S.q - 2), S.p j := hstep
    _ ≤ (S.q - 3) * (S.Pleft.card - 1) :=
        Nat.mul_le_mul_left (S.q - 3) hsum_le

/-! ## Band bound with the profile correction -/

/-- From `lem:binom`, the minimum summand satisfies
`C_q(n) + n(q-3)(n-1) ≤ B_q(n)`. -/
lemma Bq_ge_Cq_add (q n : ℕ) (hq : 5 ≤ q) (hn : 1 ≤ n) :
    Cq q n + (n : ℤ) * ((q - 3 : ℕ) : ℤ) * ((n : ℤ) - 1) ≤ Bq q n := by
  -- `B_q` is the infimum of the summands `bTerm q n k`.
  rw [Bq_eq_inf (by omega : 1 ≤ q)]
  apply Finset.le_inf'
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hb := lem_binom q n k hq hn hk.1 hk.2
  -- Rewrite `C_q q n` and `bTerm` as the binomial expressions used in `lem_binom`.
  unfold Cq bTerm
  linarith

/-! ## Corollary `cor:free` -/

/-- **Corollary `cor:free`** (Paper 8): for every numerical semigroup `S` of
depth `q ≥ 5` and `n = |P ∩ L| ≥ 1`,
`W_0(S) ≥ C_q(n) = n^2 - C(n+q-1, q-1)`. -/
theorem cor_free (S : NS) (hq : 5 ≤ S.q) (hn : 1 ≤ S.Pleft.card) :
    Cq S.q S.Pleft.card ≤ S.W0 := by
  -- Prove the statement at fixed depth `q = S.q` by strong induction on `n`.
  have hmain : ∀ n : ℕ, ∀ T : NS, T.q = S.q → T.Pleft.card = n →
      Cq T.q T.Pleft.card ≤ T.W0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTq hTn
      -- `T` has depth `S.q ≥ 5`, hence depth at least four.
      have hTq5 : 5 ≤ T.q := by omega
      have hTq4 : 4 ≤ T.q := by omega
      -- `n ≥ 1` always (the multiplicity lies in `P ∩ L`).
      have hnpos : 1 ≤ T.Pleft.card := by
        have hm : T.mult ∈ T.Pleft :=
          GeneralProfileBands.mult_mem_Pleft_gen (S := T) (by omega : 2 ≤ T.q)
        exact Finset.card_pos.mpr ⟨T.mult, hm⟩
      -- Split on whether the last level contains a primitive.
      by_cases hs : 0 < T.p (T.q - 1)
      · -- Top-layer case: pass to the cutoff semigroup `U = topNS T`.
        let U : NS := TopLayerGeneral.topNS T hTq4
        -- Read the transfer statement of `lem:toplayer`.
        have htr := TopLayerGeneral.toplayer_transfer T hTq4 hs
        -- Extract the invariants needed below.
        obtain ⟨_hmult, _hcond, hUq, _hrho, _hp_eq, _hp_last, hns, hUP, _htrans1, htrans2⟩ := htr
        -- Replace `lowPrims` by `U.Pleft.card` and `#T.Pleft` by `n` in the transfer.
        rw [← hUP, hTn] at htrans2
        -- `U` has the same depth and fewer left primitives.
        have hUk_lt : U.Pleft.card < n := by
          -- `T.Pleft.card = U.Pleft.card + s` with `s > 0`.
          have hcard := TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims T hTq4
          have hUP' : U.Pleft.card = (TopLayerGeneral.lowPrims T).card := hUP
          have hTcard := hTn
          omega
        -- Apply the strong induction hypothesis to `U`.
        have hUbound : Cq T.q U.Pleft.card ≤ U.W0 := by
          have hUqS : U.q = S.q := by rw [hUq, hTq]
          have h := ih U.Pleft.card hUk_lt U hUqS rfl
          rwa [hUq] at h
        -- Convert the rational transfer inequality to an integer one.
        have htransferZ : U.W0 + FinalConditional.Phi T.q n -
            FinalConditional.Phi T.q U.Pleft.card ≤ T.W0 := by
          -- `htrans2 : 2 ≤ (T.W0 - U.W0) + Phi(k) - Phi(n)` in `ℚ`.
          have hQ : (0 : ℚ) ≤
              ((T.W0 - U.W0 : ℤ) : ℚ) +
                ((FinalConditional.Phi T.q U.Pleft.card : ℤ) : ℚ) -
                ((FinalConditional.Phi T.q n : ℤ) : ℚ) := by
            dsimp [U]
            linarith
          have hZ : (0 : ℤ) ≤ (T.W0 - U.W0) +
              FinalConditional.Phi T.q U.Pleft.card -
              FinalConditional.Phi T.q n := by exact_mod_cast hQ
          linarith
        -- Monotonicity of `C_q - Phi_q`.
        have hmono := Cq_sub_Phi_mono T.q U.Pleft.card n hTq4 (by omega)
        -- Combine the inequalities.
        calc
          Cq T.q T.Pleft.card
              = (Cq T.q n - FinalConditional.Phi T.q n) +
                  FinalConditional.Phi T.q n := by
                rw [hTn]; ring
          _ ≤ (Cq T.q U.Pleft.card - FinalConditional.Phi T.q U.Pleft.card) +
                  FinalConditional.Phi T.q n := by linarith
          _ = Cq T.q U.Pleft.card + FinalConditional.Phi T.q n -
                  FinalConditional.Phi T.q U.Pleft.card := by ring
          _ ≤ U.W0 + FinalConditional.Phi T.q n -
                  FinalConditional.Phi T.q U.Pleft.card := by linarith
          _ ≤ T.W0 := htransferZ
      · -- No top-layer primitive: `p_{q-1} = 0`.
        have hplast : T.p (T.q - 1) = 0 := by omega
        -- The band bound `thm:band`.
        have hband := thm_band T hTq4 hnpos
        -- The profile weight estimate.
        have hLp := Lp_le_of_last_zero T hTq5 hplast
        -- The binomial consequence for `B_q`.
        have hBq := Bq_ge_Cq_add T.q T.Pleft.card hTq5 hnpos
        -- Cast the `L_p` bound to `ℤ`.
        have hLpZ : (T.Pleft.card : ℤ) * (Lp T : ℤ) ≤
            (T.Pleft.card : ℤ) * ((T.q - 3 : ℕ) : ℤ) *
              ((T.Pleft.card : ℤ) - 1) := by
          -- Multiply the natural inequality by `n` and cast.
          have hmul : T.Pleft.card * Lp T ≤
              T.Pleft.card * ((T.q - 3) * (T.Pleft.card - 1)) :=
            Nat.mul_le_mul_left T.Pleft.card hLp
          have hmulZ : ((T.Pleft.card * Lp T : ℕ) : ℤ) ≤
              ((T.Pleft.card * ((T.q - 3) * (T.Pleft.card - 1)) : ℕ) : ℤ) := by
            exact_mod_cast hmul
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hmulZ
          rw [Nat.cast_sub (by omega : 1 ≤ T.Pleft.card)] at hmulZ
          simpa [mul_assoc] using hmulZ
        -- Assemble: `W_0 ≥ B_q - n L_p ≥ B_q - n(q-3)(n-1) ≥ C_q`.
        have hW0 : Bq T.q T.Pleft.card - (T.Pleft.card : ℤ) * (Lp T : ℤ) ≤ T.W0 := by
          -- `W_0 - rho + n L_p ≥ B_q` and `rho ≥ 0`.
          have hrho : (0 : ℤ) ≤ (T.rho : ℤ) := by positivity
          linarith
        have hBadj : Cq T.q T.Pleft.card ≤
            Bq T.q T.Pleft.card -
              (T.Pleft.card : ℤ) * ((T.q - 3 : ℕ) : ℤ) *
                ((T.Pleft.card : ℤ) - 1) := by linarith
        linarith
  -- Apply the induction statement to `S` itself.
  exact hmain S.Pleft.card S rfl rfl

#print axioms Cq_sub_Phi_eq
#print axioms Cq_sub_Phi_mono
#print axioms Lp_le_of_last_zero
#print axioms Bq_ge_Cq_add
#print axioms cor_free

end Paper8
end NumericalSemigroup
