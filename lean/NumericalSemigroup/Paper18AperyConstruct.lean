import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate

/-!
# Constructing a numerical semigroup from an Apéry table

A reusable constructor used by the top-fill and two-cluster arguments.
-/

open NumericalSemigroup
open AperyCertificate

namespace NumericalSemigroup.Paper18AperyConstruct

/-- The table-defined carrier `{n | w (n % m) ≤ n}`. -/
def tableSet (m : ℕ) (w : ℕ → ℕ) : Set ℕ :=
  {n | w (n % m) ≤ n}

/-- A function `w` satisfying the three table conditions and strict positivity
on nonzero residues defines a numerical semigroup with multiplicity `m`. -/
theorem exists_NS_of_table {m : ℕ} (w : ℕ → ℕ)
    (hm : 2 ≤ m)
    (hw0 : w 0 = 0)
    (hwmod : ∀ r < m, w r % m = r)
    (hwclosed : ∀ r < m, ∀ s < m, w ((r + s) % m) ≤ w r + w s)
    (hwpos : ∀ r < m, 0 < r → r < w r) :
    ∃ S : NS, S.mult = m ∧ (∀ n : ℕ, n ∈ S ↔ w (n % m) ≤ n) ∧
      IsAperyTable S w := by
  classical
  have hm0 : 0 < m := by omega
  -- finite bound on table values
  let B : ℕ := (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hm0⟩ w
  have hB : ∀ r < m, w r ≤ B := by
    intro r hr
    exact Finset.le_sup' w (Finset.mem_range.mpr hr)
  let S : NS :=
    { carrier := tableSet m w
      zero_mem := by
        change w (0 % m) ≤ 0
        simp [hw0]
      add_mem := by
        intro a b ha hb
        change w (a % m) ≤ a at ha
        change w (b % m) ≤ b at hb
        change w ((a + b) % m) ≤ a + b
        rw [Nat.add_mod]
        have hcl := hwclosed (a % m) (Nat.mod_lt _ hm0) (b % m) (Nat.mod_lt _ hm0)
        omega
      finite_compl := by
        apply Set.Finite.subset (Set.finite_le_nat B)
        intro n hn
        by_contra hgt
        have hlt : B < n := Nat.lt_of_not_le hgt
        have hle : w (n % m) ≤ n :=
          le_trans (hB (n % m) (Nat.mod_lt _ hm0)) (Nat.le_of_lt hlt)
        exact hn hle
      exists_gap := by
        refine ⟨1, ?_⟩
        change ¬ w (1 % m) ≤ 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
        have hp := hwpos 1 (by omega) (by decide)
        omega }
  have hmem : ∀ n : ℕ, n ∈ S ↔ w (n % m) ≤ n := fun n => Iff.rfl
  have hmult : S.mult = m := by
    apply le_antisymm
    · have hm_mem : m ∈ S := by
        rw [hmem]
        simp [hw0]
      exact S.mult_le hm_mem (by omega)
    · have hposS : 0 < S.mult := S.mult_pos
      have hmemS : S.mult ∈ S := S.mult_mem
      rw [hmem] at hmemS
      by_contra hnot
      have hlt : S.mult < m := Nat.lt_of_not_le hnot
      have hmod : S.mult % m = S.mult := Nat.mod_eq_of_lt hlt
      rw [hmod] at hmemS
      have hstrict := hwpos S.mult hlt hposS
      omega
  have htable : IsAperyTable S w := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [hmem]
      have hrmod : w r % m = r := hwmod r (by rwa [← hmult])
      -- membership of `w r` in the table carrier
      change w ((w r) % m) ≤ w r
      rw [hrmod]
    · intro r hr
      rw [hmult]
      exact hwmod r (by have h := hr; rw [hmult] at h; exact h)
    · intro r hr
      rw [hmult]
      by_cases hsmall : w r < m
      · exact Or.inl hsmall
      · right
        intro hmemSub
        rw [hmem] at hmemSub
        have hrmod : w r % m = r := hwmod r (by rwa [← hmult])
        have hge : m ≤ w r := Nat.le_of_not_gt hsmall
        have hdiv : m * (w r / m) + r = w r := by
          have h := Nat.div_add_mod (w r) m
          rwa [hrmod] at h
        have hqpos : 0 < w r / m := by
          by_contra hq
          have hq0 : w r / m = 0 := Nat.eq_zero_of_not_pos hq
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
          have hrm : r < m := by have h := hr; rw [hmult] at h; exact h
          omega
        have hqdecomp : w r / m = (w r / m - 1) + 1 := by omega
        have hsub : w r - m = m * (w r / m - 1) + r := by
          have h2 : m * ((w r / m - 1) + 1) + r = w r := by
            rw [← hqdecomp]
            exact hdiv
          rw [Nat.mul_succ] at h2
          omega
        have hmodsub : (w r - m) % m = r := by
          rw [hsub, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by rwa [hmult] at hr)
        rw [hmodsub] at hmemSub
        have hlt : w r - m < w r := Nat.sub_lt (by omega) hm0
        omega
  exact ⟨S, hmult, hmem, htable⟩

end NumericalSemigroup.Paper18AperyConstruct
