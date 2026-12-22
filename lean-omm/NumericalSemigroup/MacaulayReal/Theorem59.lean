import NumericalSemigroup.MacaulayReal.NatChooseReal
import NumericalSemigroup.MacaulayReal.Lovasz
import NumericalSemigroup.MacaulayReal.BinomRepBase

/-!
# Theorem 5.9 of Eliahou (2018): the Macaulay raise bound

For `a ≥ 0`, `i ≥ 1` and the unique real `x ≥ i-1` with
`a = C(x,i)` (Lemma 5.6), the `i`-th Macaulay raise satisfies
`a^{<i>} ≤ C(x+1, i+1)`.

We use the binomial representation and `macaulayRaise` of
`NumericalSemigroup.Macaulay` (`BinomialRep.lean`, d3/m1) for
Proposition 5.3, and the real-binomial analysis
(`RealChoose.lean`, `Lovasz.lean`, d2/m6).
-/

set_option maxHeartbeats 1000000

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose)
open NumericalSemigroup.Macaulay

lemma macaulayRaise_zero {k : ℕ} (hk : 1 ≤ k) : macaulayRaise k 0 = 0 := by
  rw [macaulayRaise_eq_sum _ (isBinomRep_zero k)]
  apply Finset.sum_eq_zero
  intro j _
  exact Nat.choose_eq_zero_of_lt (by omega : j.1 + 1 < j.1 + 2)

/-- Top term bound: `C(c,k+1) ≤ n` for `c = binomRep (k+1) n (last)`. -/
lemma binomRep_choose_le {k n : ℕ} :
    Nat.choose (binomRep (k + 1) n (Fin.last k)) (k + 1) ≤ n := by
  have hrep := isBinomRep_binomRep (k + 1) (by omega) n
  have hsingle := Finset.single_le_sum (f := fun j : Fin (k + 1) =>
      Nat.choose (binomRep (k + 1) n j) (j.1 + 1))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ (Fin.last k))
  simpa [Fin.val_last, hrep.2] using hsingle

/-- Strict maximality bound: `n < C(c+1,k+1)`. -/
lemma lt_choose_binomRep_last_succ {k n : ℕ} :
    n < Nat.choose (binomRep (k + 1) n (Fin.last k) + 1) (k + 1) := by
  have hrep := isBinomRep_binomRep (k + 1) (by omega) n
  have hinit := sum_choose_init_le hrep.1
  have hsum := hrep.2
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.val_castSucc, Fin.val_last] at hsum hinit
  have hpas := Nat.choose_succ_succ (binomRep (k + 1) n (Fin.last k)) k
  have htopge : k ≤ binomRep (k + 1) n (Fin.last k) := by
    simpa using le_of_strictMono_fin hrep.1 (Fin.last k)
  have hpos : 1 ≤ Nat.choose (binomRep (k + 1) n (Fin.last k)) k :=
    Nat.choose_pos htopge
  simp only [Nat.succ_eq_add_one] at hpas
  omega

/-- Remainder bound for the top term. -/
lemma sub_choose_binomRep_lt {k n : ℕ} :
    n - Nat.choose (binomRep (k + 1) n (Fin.last k)) (k + 1) <
      Nat.choose (binomRep (k + 1) n (Fin.last k)) k := by
  have h1 := binomRep_choose_le (k := k) (n := n)
  have h2 := lt_choose_binomRep_last_succ (k := k) (n := n)
  have hpas := Nat.choose_succ_succ (binomRep (k + 1) n (Fin.last k)) k
  simp only [Nat.succ_eq_add_one] at hpas
  omega

/-- Decomposition of `macaulayRaise (k+1) n` along the top term. -/
lemma macaulayRaise_succ_eq {k n : ℕ} :
    macaulayRaise (k + 1) n =
      Nat.choose (binomRep (k + 1) n (Fin.last k) + 1) (k + 2) +
        macaulayRaise k (n - Nat.choose (binomRep (k + 1) n (Fin.last k)) (k + 1)) := by
  have hrep := isBinomRep_binomRep (k + 1) (by omega) n
  rw [macaulayRaise_eq_sum _ hrep]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hinit := isBinomRep_init hrep
  have hinit_eq := macaulayRaise_eq_sum (k := k)
    (n := n - Nat.choose (binomRep (k + 1) n (Fin.last k)) (k + 1))
    (Fin.init (binomRep (k + 1) n)) hinit
  rw [hinit_eq]
  simp only [Fin.init]
  rw [add_comm]

/-- The top term is at least `k+1` when `n ≥ 1`. -/
lemma le_binomRep_last {k n : ℕ} (hn : 1 ≤ n) :
    k + 1 ≤ binomRep (k + 1) n (Fin.last k) := by
  have hrep := isBinomRep_binomRep (k + 1) (by omega) n
  by_contra hlt
  push Not at hlt
  have hzero : ∀ j : Fin (k + 1),
      Nat.choose (binomRep (k + 1) n j) (j.1 + 1) = 0 := by
    intro j
    have hle : j ≤ Fin.last k := Fin.le_last j
    have hinc := strictMono_add_le hrep.1 j (Fin.last k) hle
    simp only [Fin.val_last] at hinc
    rw [Nat.choose_eq_zero_iff]
    omega
  have hsum := hrep.2
  rw [Finset.sum_eq_zero (fun j _ => hzero j)] at hsum
  omega

/-- Theorem 5.9: `a^{<i>} ≤ C(x+1, i+1)` when `a = C(x,i)`, `x ≥ i-1`. -/
theorem theorem_5_9 : ∀ (i : ℕ), 1 ≤ i → ∀ (a : ℕ) (x : ℝ),
    ((i : ℝ) - 1 ≤ x) → ((a : ℝ) = realChoose x i) →
    ((macaulayRaise i a : ℝ) ≤ realChoose (x + 1) (i + 1)) := by
  intro i
  induction i with
  | zero => intro hi; omega
  | succ k ih =>
    intro hk a x hx ha
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · -- i = 1
      have hrep : IsBinomRep 1 a (binomRep 1 a) := isBinomRep_binomRep 1 (by omega) a
      have hr0 : binomRep 1 a 0 = a := by
        have h := hrep.2
        rw [Fin.sum_univ_one] at h
        simpa using h
      have hraise : macaulayRaise 1 a = Nat.choose (a + 1) 2 := by
        rw [macaulayRaise_eq_sum _ hrep, Fin.sum_univ_one]
        simp [hr0]
      rw [hraise]
      have hx' : x = (a : ℝ) := by
        rw [ha, GeneralQ4Infrastructure.realChoose_one]
      rw [hx']
      have hcast : (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, GeneralQ4Infrastructure.realChoose_two, Nat.cast_choose_two ℝ (a + 1)]
    · -- i = k+1 with k ≥ 1
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · -- a = 0
        have hraise0 : macaulayRaise (k + 1) 0 = 0 := macaulayRaise_zero (by omega)
        rw [hraise0, Nat.cast_zero]
        have hnonneg : 0 ≤ realChoose (x + 1) (k + 1 + 1) := by
          refine realChoose_nonneg (by omega) ?_
          have hx' : (k : ℝ) ≤ x := by
            have := hx; push_cast at this; linarith
          push_cast
          linarith
        exact hnonneg
      · -- a ≥ 1
        have hk1' : 1 ≤ k := hk1
        set r : Fin (k + 1) → ℕ := binomRep (k + 1) a with hrdef
        have hrep : IsBinomRep (k + 1) a r := isBinomRep_binomRep (k + 1) (by omega) a
        set c : ℕ := r (Fin.last k) with hcdef
        set b : ℕ := a - Nat.choose c (k + 1) with hbdef
        have hc_le : Nat.choose c (k + 1) ≤ a := by
          have := binomRep_choose_le (k := k) (n := a)
          simpa [hrdef, hcdef] using this
        have hb_lt : b < Nat.choose c k := by
          have := sub_choose_binomRep_lt (k := k) (n := a)
          simpa [hrdef, hcdef, hbdef] using this
        have hinit_rep : IsBinomRep k b (Fin.init r) := isBinomRep_init hrep
        have hcge : k + 1 ≤ c := by
          have := le_binomRep_last (k := k) (n := a) hapos
          simpa [hrdef, hcdef] using this
        have hdecomp : macaulayRaise (k + 1) a =
            Nat.choose (c + 1) (k + 2) + macaulayRaise k b := by
          have := macaulayRaise_succ_eq (k := k) (n := a)
          simpa [hrdef, hcdef, hbdef] using this
        -- c ≤ x in ℝ
        have hcx : (c : ℝ) ≤ x := by
          have hle : realChoose (c : ℝ) (k + 1) ≤ realChoose x (k + 1) := by
            rw [← natCast_choose_eq_realChoose c (k + 1), ← ha]
            exact_mod_cast hc_le
          have hcge' : ((k + 1 : ℕ) : ℝ) - 1 ≤ (c : ℝ) := by
            have : ((k + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcge
            linarith
          exact (realChoose_le_iff (by omega) hcge' hx).mp hle
        -- split b = 0
        by_cases hb0 : b = 0
        · -- b = 0: only the top term
          rw [hdecomp, hb0, macaulayRaise_zero hk1', add_zero]
          have hle : (Nat.choose (c + 1) (k + 2) : ℝ) ≤
              realChoose ((x + 1)) (k + 2) := by
            have hcast : ((Nat.choose (c + 1) (k + 2) : ℕ) : ℝ) =
                realChoose ((c : ℝ) + 1) (k + 2) := by
              rw [natCast_choose_eq_realChoose]
              push_cast
              ring
            rw [hcast]
            refine (realChoose_monoOn (by omega)) ?_ ?_ ?_
            · rw [Set.mem_Ici]
              have hc' : ((k + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcge
              push_cast at hc' ⊢
              linarith
            · rw [Set.mem_Ici]
              have hx' : (k : ℝ) ≤ x := by
                have := hx; push_cast at this; linarith
              push_cast
              linarith
            · linarith
          simpa [Nat.cast_add, Nat.cast_one] using hle
        · -- b ≥ 1
          have hbpos : 1 ≤ b := by omega
          obtain ⟨y, hy_ge, hy_eq⟩ := realChoose_surjOn (r := k) hk1'
            (Set.mem_Ici.mpr (by exact_mod_cast Nat.zero_le b : (0 : ℝ) ≤ (b : ℝ)))
          have hy_ge' : (k : ℝ) - 1 ≤ y := hy_ge
          have hy_eq' : realChoose y k = (b : ℝ) := hy_eq
          -- y ≥ k
          have hyk : (k : ℝ) ≤ y := by
            have hbk : (1 : ℝ) ≤ realChoose y k := by
              rw [hy_eq']; exact_mod_cast hbpos
            rw [← realChoose_self hk1'] at hbk
            exact (realChoose_le_iff hk1' (by push_cast; linarith) hy_ge').mp hbk
          -- b = C(y,k), and b < C(c,k) -> y < c
          have hyc : y ≤ (c : ℝ) := by
            have hlt : realChoose y k < realChoose (c : ℝ) k := by
              rw [hy_eq', ← natCast_choose_eq_realChoose c k]
              exact_mod_cast hb_lt
            have hcdom : ((k : ℝ) - 1) ≤ (c : ℝ) := by
              have : ((k : ℝ)) ≤ (c : ℝ) := by exact_mod_cast le_trans (Nat.le_succ k) hcge
              linarith
            exact (realChoose_le_iff hk1' hy_ge' hcdom).mp hlt.le
          -- induction hypothesis on b at index k
          have hih : (macaulayRaise k b : ℝ) ≤ realChoose (y + 1) (k + 1) :=
            ih hk1' b y hy_ge' hy_eq'.symm
          -- Proposition 5.8 at r = k+1
          have heq58 : realChoose x (k + 1) =
              realChoose (c : ℝ) (k + 1) + realChoose y k := by
            have ha' : (a : ℝ) = (Nat.choose c (k + 1) : ℝ) + (b : ℝ) := by
              have : a = Nat.choose c (k + 1) + b := by omega
              exact_mod_cast this
            have h1 : realChoose (c : ℝ) (k + 1) + (b : ℝ) = realChoose x (k + 1) := by
              rw [ha', natCast_choose_eq_realChoose c (k + 1)] at ha
              exact ha
            rw [← hy_eq'] at h1
            exact h1.symm
          have h58 := prop_5_8 (r := k + 1) (by omega) (u := x) (v := (c : ℝ)) (w := y)
            hcx hyc (by exact_mod_cast hcge)
            (by push_cast; linarith) heq58
          -- assemble
          have hcast_choose : ((Nat.choose (c + 1) (k + 2) : ℕ) : ℝ) =
              realChoose ((c : ℝ) + 1) (k + 2) := by
            rw [natCast_choose_eq_realChoose]
            push_cast
            ring
          have hsum : (macaulayRaise (k + 1) a : ℝ) =
              (Nat.choose (c + 1) (k + 2) : ℝ) + (macaulayRaise k b : ℝ) := by
            exact_mod_cast hdecomp
          rw [hsum, hcast_choose]
          have hx1 : x + 1 = (x : ℝ) + 1 := rfl
          rw [hx1]
          linarith

end MacaulayReal
