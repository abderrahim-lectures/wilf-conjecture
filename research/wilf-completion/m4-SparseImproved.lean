import Mathlib

/-!
# Arithmetic certificate for the improved sparse Wilf ranges

Member m4, swarm smxw0w1t5.

These theorems formalize the algebraic identity
`W = m*Delta + rho - D_Ap*(q+Delta)` and the final arithmetic step:
if `D_Ap <= P` and `P*(q+Delta) < 20*Delta` and `m >= 20`, then `W >= 0`.
They are conditional on the combinatorial partition bound `P <= ...`
(proved analytically in `proof.md`; checked exactly in `verify.py`).
-/

/-- Exact deficit form of the Wilf number. -/
theorem wilf_deficit_identity (m D q delta rho : Int) :
    (m - D) * (q + delta) - (q * m - rho) =
      m * delta + rho - D * (q + delta) := by
  ring

/-- Final arithmetic step: `D <= P`, `P*(q+Delta) < 20*Delta`, `m >= 20`
imply `W >= 0`. -/
theorem sparse_wilf_of_ratio (m D q delta rho P : Int)
    (hq0 : 0 ≤ q) (hrho : 0 ≤ rho) (hD : D ≤ P) (hm : 20 ≤ m) (hdelta : 1 ≤ delta)
    (hratio : P * (q + delta) < 20 * delta) :
    0 ≤ (m - D) * (q + delta) - (q * m - rho) := by
  rw [wilf_deficit_identity]
  have hmul : P * (q + delta) < m * delta := by nlinarith
  have hDmul : D * (q + delta) ≤ P * (q + delta) := by
    exact mul_le_mul_of_nonneg_right hD (by omega)
  nlinarith

/-- Arithmetic ratio bound: under the sharp partition-lemma hypotheses,
`P*(q+Delta) < 20*Delta` for `q >= 9` and `1 <= Delta <= q+7`. -/
theorem ratio_lt_twenty (q delta P : Int)
    (hq : 9 ≤ q) (hd1 : 1 ≤ delta) (hd2 : delta ≤ q + 7) (hP0 : 0 ≤ P)
    (hzero : 2 * delta < q - 1 → P = 0)
    (hsmall : delta ≤ q - 2 → P ≤ 1)
    (ht : delta = q - 1 → P ≤ 3)
    (hlarge : q ≤ delta → P ≤ delta - q + 3) :
    P * (q + delta) < 20 * delta := by
  by_cases hz : 2 * delta < q - 1
  · have hP : P = 0 := hzero hz
    rw [hP]
    nlinarith
  · have h2 : q - 1 ≤ 2 * delta := by omega
    by_cases hs : delta ≤ q - 2
    · have hP : P ≤ 1 := hsmall hs
      have hqle : q ≤ 2 * delta + 1 := by omega
      have hPnonneg : 0 ≤ P := hP0
      have hpq : P * (q + delta) ≤ 1 * (q + delta) := by
        exact mul_le_mul_of_nonneg_right hP (by nlinarith)
      nlinarith
    · have hqle_d : q - 2 < delta := by omega
      by_cases heq : delta = q - 1
      · have hP : P ≤ 3 := ht heq
        have hpq : P * (q + delta) ≤ 3 * (q + delta) := by
          exact mul_le_mul_of_nonneg_right hP (by nlinarith)
        nlinarith
      · have hge : q ≤ delta := by omega
        have hP : P ≤ delta - q + 3 := hlarge hge
        have hpq : P * (q + delta) ≤ (delta - q + 3) * (q + delta) := by
          exact mul_le_mul_of_nonneg_right hP (by nlinarith)
        set s := delta - q with hs_def
        have hs0 : 0 ≤ s := by omega
        have hs7 : s ≤ 7 := by omega
        have hdelta_eq : delta = q + s := by omega
        rw [hdelta_eq] at hpq ⊢
        have hdiff : ((s + 3) * (q + (q + s))) < 20 * (q + s) := by
          nlinarith [mul_nonneg (show (0:Int) ≤ q by omega) (show (0:Int) ≤ 14 - 2*s by omega),
                     mul_pos (show (0:Int) < s + 1 by omega) (show (0:Int) < 9 - s by omega)]
        have hpq' : P * (q + (q + s)) ≤ (s + 3) * (q + (q + s)) := by
          have : delta - q + 3 = s + 3 := by omega
          simpa [this] using hpq
        linarith

/-- Assembled conditional theorem: if the partition bound supplies the three
inequalities on `P`, then every numerical semigroup with `q >= 9`, `|L| <= 2q+7`
and multiplicity `m >= 20` satisfies Wilf's inequality.  (For `m <= 19` one
invokes Kliem--Stump.) -/
theorem uniform_sparse_wilf (m D q delta rho P : Int)
    (hq : 9 ≤ q) (hdelta0 : 0 ≤ delta) (hdelta2 : delta ≤ q + 7)
    (hP0 : 0 ≤ P) (hrho : 0 ≤ rho)
    (hm : 20 ≤ m) (hD : D ≤ P)
    (hzero : 2 * delta < q - 1 → P = 0)
    (hsmall : delta ≤ q - 2 → P ≤ 1)
    (ht : delta = q - 1 → P ≤ 3)
    (hlarge : q ≤ delta → P ≤ delta - q + 3) :
    0 ≤ (m - D) * (q + delta) - (q * m - rho) := by
  by_cases hd0 : delta = 0
  · have hPzero : P = 0 := hzero (by omega)
    have hDle : D ≤ 0 := by omega
    subst hd0
    rw [wilf_deficit_identity]
    nlinarith
  · have hd1 : 1 ≤ delta := by omega
    have hratio := ratio_lt_twenty q delta P hq hd1 hdelta2 hP0 hzero hsmall ht hlarge
    exact sparse_wilf_of_ratio m D q delta rho P (by omega) hrho hD hm hd1 hratio
