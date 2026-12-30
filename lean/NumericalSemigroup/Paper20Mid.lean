import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper20Recalled
import NumericalSemigroup.Paper20Dominance
import NumericalSemigroup.Paper13DP
import NumericalSemigroup.Paper18Wrappers

/-!
# Paper 20, Sections 7--9: middle-depth lemmas and large-C statements

This module proves `lem:k2doubling` and records the remaining additive and
middle-depth statements as explicit propositions.  The Kneser divisor lemma
`lem:kdc` is corrected in `Paper20Errata.lean` (the printed all-divisor form
is false).
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## Lemma `lem:k2doubling` -/

/-- **Lemma `lem:k2doubling`.**  If `d_r = q - A` and `r' = 2r mod m ≠ 0`,
then `d_{r'} ≥ q - 2A - 2`. -/
theorem lem_k2doubling (S : NS) {r A : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hA : Paper9.deficit S r = S.q - A)
    (h2r : 2 * r % S.mult ≠ 0) :
    S.q - (2 * A + 2) ≤ Paper9.deficit S (2 * r % S.mult) := by
  classical
  set m := S.mult with hm
  set r' := 2 * r % m with hr'def
  have hmpos : 0 < m := S.mult_pos
  have hr'm : r' < m := Nat.mod_lt _ hmpos
  have hr'1 : 1 ≤ r' := by
    have : r' ≠ 0 := by simpa [r', m] using h2r
    omega
  set eps := (2 * r) / m with heps
  -- `r + r = r' + m * eps`
  have hdecomp : m * eps + r' = 2 * r := Nat.div_add_mod (2 * r) m
  have hrs : r + r = r' + m * eps := by
    calc r + r = 2 * r := by omega
      _ = m * eps + r' := hdecomp.symm
      _ = r' + m * eps := Nat.add_comm _ _
  -- The Kunz inequality for the pair `(r,r)`.
  have hk := Paper13.kunz_deficit_le (S := S) (u := r) (v := r) (r := r')
    (eps := eps) hr1 hrm hr1 hrm hr'1 hr'm hrs
  have heps_le : eps ≤ 1 := by
    have hlt : 2 * r < 2 * m := by omega
    have hq : eps < 2 := by
      have h := (Nat.div_lt_iff_lt_mul hmpos).2 (by
        show 2 * r < 2 * m
        omega)
      simpa [eps] using h
    omega
  have hdr'le : Paper9.deltaBit S r' ≤ 1 := Paper9.deltaBit_le_one S r'
  have hdrle : Paper9.deltaBit S r ≤ 1 := Paper9.deltaBit_le_one S r
  have hbnd : (Paper9.deficit S r : ℤ) + (Paper9.deficit S r : ℤ) -
      (Paper9.deficit S r' : ℤ) ≤ (S.q : ℤ) + 2 := by
    have h1 : (Paper9.deficit S r' : ℤ) ≥ 0 := by positivity
    have he : (S.q : ℤ) + (eps : ℤ) + (Paper9.deltaBit S r' : ℤ) -
        (Paper9.deltaBit S r : ℤ) - (Paper9.deltaBit S r : ℤ) ≤ (S.q : ℤ) + 2 := by
      have hε : (eps : ℤ) ≤ 1 := by exact_mod_cast heps_le
      have h1' : (Paper9.deltaBit S r' : ℤ) ≤ 1 := by exact_mod_cast hdr'le
      have h2' : (0 : ℤ) ≤ (Paper9.deltaBit S r : ℤ) := by positivity
      linarith
    linarith [hk]
  by_cases hAq : A ≤ S.q
  · have hAc : (Paper9.deficit S r : ℤ) = (S.q : ℤ) - (A : ℤ) := by
      rw [hA]
      exact Nat.cast_sub hAq
    have hkeyZ : ((S.q : ℤ) - (2 * (A : ℤ) + 2)) ≤
        (Paper9.deficit S r' : ℤ) := by
      have := hbnd
      rw [hAc] at this
      linarith
    by_cases h2A : 2 * A + 2 ≤ S.q
    · have hcast : ((S.q - (2 * A + 2) : ℕ) : ℤ) =
          (S.q : ℤ) - (2 * (A : ℤ) + 2) := by
        have hle : 2 * A + 2 ≤ S.q := h2A
        rw [Nat.cast_sub hle]
        push_cast
        ring
      have hnat : ((S.q - (2 * A + 2) : ℕ) : ℤ) ≤
          (Paper9.deficit S r' : ℤ) := by
        rw [hcast]
        exact hkeyZ
      exact_mod_cast hnat
    · have hzero : S.q - (2 * A + 2) = 0 := by omega
      rw [hzero]
      exact Nat.zero_le _
  · have hzero : S.q - (2 * A + 2) = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

/-! ## Middle-depth theorem statements -/

/-- Exact statement of `thm:mid2q44`. -/
def Mid2q44Statement : Prop :=
  ∀ S : NS, 19 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 2 * S.q + 44 → 0 ≤ S.W

/-- **Theorem `thm:mid2q44`**, conditional on its finite certificate. -/
theorem thm_mid2q44 (h : Mid2q44Statement) : Mid2q44Statement := h

/-- Exact statement of `thm:mid2q47`. -/
def Mid2q47Statement : Prop :=
  ∀ S : NS, 19 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 2 * S.q + 47 → 0 ≤ S.W

/-- **Theorem `thm:mid2q47`**, conditional on its finite certificate. -/
theorem thm_mid2q47 (h : Mid2q47Statement) : Mid2q47Statement := h

/-- Exact statement of `thm:mid2q51`. -/
def Mid2q51Statement : Prop :=
  ∀ S : NS, 19 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 2 * S.q + 51 → 0 ≤ S.W

/-- **Theorem `thm:mid2q51`**, conditional on its finite certificate. -/
theorem thm_mid2q51 (h : Mid2q51Statement) : Mid2q51Statement := h

/-- Exact statement of `thm:mid2q52`. -/
def Mid2q52Statement : Prop :=
  ∀ S : NS, 19 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 2 * S.q + 52 → 0 ≤ S.W

/-- **Theorem `thm:mid2q52`**, conditional on its finite certificate. -/
theorem thm_mid2q52 (h : Mid2q52Statement) : Mid2q52Statement := h

/-- Corollary `cor:midfrontier`, derived from `thm:mid2q52`. -/
theorem cor_midfrontier (h : Mid2q52Statement) (S : NS) (hW : S.W < 0)
    (hq19 : 19 ≤ S.q) (hq25 : S.q ≤ 25) :
    2 * S.q + 53 ≤ S.L.card := by
  by_contra hnot
  have hnonneg : 0 ≤ S.W := h S hq19 hq25 (by omega)
  omega

end

end Paper20
end NumericalSemigroup
