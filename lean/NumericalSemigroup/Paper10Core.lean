import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Paper9Profiles
import NumericalSemigroup.Paper9Depth4Bridge
import NumericalSemigroup.Paper9LevelPair2
import NumericalSemigroup.Paper9Mixed
import NumericalSemigroup.Q4Bands
import NumericalSemigroup.Paper31Core

/-!
# Paper 10 (`wilf-depth4-regionb`, v3): core definitions and recalled wrappers

This module packages, under stable `NumericalSemigroup.Paper10` names, the
sixteen recalled results cited by Paper 10 and the paper's basic notation for
depth-four concentrated semigroups, the clean region, Region B, and clean
allocations at even depth.  No new axiom is introduced: external sources
(Svoray 2026, Fröberg--Gottlieb--Häggkvist 1987) enter only as explicit
`Prop` predicates.

We also prove `lem:tau` (depth four gives `0 ≤ ρ ≤ m - 2`) and a corrected
form of `cor:levelpair`: the paper's sentence "for a concentrated profile
every element of `X_4 ∩ D` is a sum of two elements of `X_1`" is literally
false in general; the correct statement, proved from Paper 9's
`thm_levelpair`, is the level-pair conclusion, and when `X_2 = ∅` it gives
`X_4 ∩ D ⊆ X_1 + X_3`.  The corrected statement is recorded in the report.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5

/-! ## Recalled results (16 paper labels) -/

/-- Recalled `prop:45` (Eliahou 2018, Proposition 4.5): for depth `q ≥ 2`,
`d_q = ∑_{i=0}^q α_i`, `|L| = ∑_{i=0}^{q-1} (q-i) α_i`, and `α_0 = 1`. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 :=
  Paper9.prop_45 S hq

/-- Recalled `prop:22` (Eliahou--Fromentin 2019, Proposition 2.2):
`W(S) = W_0(S) + p_q (|L| - q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper9.prop_22 S

/-- Recalled `lem:alpha` (Eliahou 2018, Notation 4.4): if `q ≥ 2`, then
`α_0 = 1`, `α_1 = p_1 - 1`, and `p_i ≤ α_i` for `2 ≤ i ≤ q-1`. -/
theorem lem_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.alpha 0 = 1 ∧ S.alpha 1 = S.p 1 - 1 ∧
      ∀ i, 2 ≤ i → i ≤ S.q - 1 → S.p i ≤ S.alpha i :=
  Paper7.lem_alpha S hq

/-- Recalled `lem:trunc` (WilfNearMissTruncation Lemma 3.1): the conductor
truncation `T` of a depth `q ≥ 4` semigroup has depth `q-1`, the same `m`
and `ρ`, and the same primitive and Apéry levels in levels `0, ..., q-2`. -/
theorem lem_trunc (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) :=
  Paper9.lem_trunc S hq

/-- Recalled `lem:truncinv` (WilfNearMissTruncation Lemma 3.2): the five
invariant changes of the conductor truncation. -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - Paper7.H S ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    Paper7.n T = Paper7.n S - S.p (S.q - 1) :=
  Paper9.lem_truncinv S hq

/-- Recalled `lem:truncW` (WilfNearMissTruncation Lemma 3.3): the two exact
Wilf-number differences under conductor truncation. -/
theorem lem_truncW (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    S.W0 - T.W0 =
      (S.p (S.q - 1) : ℤ) * (S.L.card : ℤ) +
        ((S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) - 1) * (Paper7.H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (S.p (S.q - 1) : ℤ) ∧
    S.W - T.W =
      (S.embeddingDim : ℤ) * (Paper7.H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * (T.L.card : ℤ) :=
  Paper9.lem_truncW S hq

/-- Recalled `thm:topheavy` (WilfNearMissTruncation Theorem 4.1), conditional
on the explicit recalled depth-three input `Paper7.RecQ3W0Nonneg`
(Eliahou--Fromentin Theorem 1.3): a minimal-depth counterexample has `q ≥ 4`
and `α_q ≥ 1`. -/
theorem thm_topheavy (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    4 ≤ S.q ∧ 1 ≤ S.alpha S.q :=
  Paper9.thm_topheavy h3 S hmin

/-- Recalled `lem:topstrip` (WilfNearMissTruncation Lemma 6.1): `D ∩ I_q` is
the disjoint union of `X_q ∩ D` and the translated Apéry levels. -/
theorem lem_topstrip (S : NS) (hq : 2 ≤ S.q) :
    Paper7.Dset S ∩ {z | S.inLevel S.q z} = Paper7.topDecomp S ∧
      Disjoint {z | z ∈ S.XqMinusP}
        (⋃ i ∈ Finset.range S.q, Paper7.topTranslate S i) ∧
      ∀ i ∈ Finset.range S.q, ∀ j ∈ Finset.range S.q, i ≠ j →
        Disjoint (Paper7.topTranslate S i) (Paper7.topTranslate S j) :=
  Paper9.lem_topstrip S hq

/-- Recalled `thm:gapj` (WilfNearMissTruncation Theorem 6.2):
`P_q - q m = W_0^{box} \ C`. -/
theorem thm_gapj (S : NS) (hq : 2 ≤ S.q) :
    Paper7.Pqshift S = Paper7.W0box S \ Paper7.Cset S :=
  Paper7.thm_gapj S hq

/-- Recalled `cor:gapj` (WilfNearMissTruncation Corollary 6.3): every finite
set in the box disjoint from `C` lies in `P_q - q m` and has size at most
`p_q`. -/
theorem cor_gapj (S : NS) (hq : 2 ≤ S.q) (J : Finset ℤ)
    (hbox : ∀ z ∈ J, z ∈ Paper7.W0box S)
    (hdisj : ∀ z ∈ J, z ∉ Paper7.Cset S) :
    (∀ z ∈ J, z ∈ Paper7.Pqshift S) ∧ J.card ≤ S.p S.q :=
  Paper7.cor_gapj S hq J hbox hdisj

/-- Recalled `thm:B` (WilfTopheavySparse Theorem 4.6): the concentrated
depth-four profile `(3,0,0)` identity, inequality and equality case. -/
theorem thm_B (S : NS) (hprofile : Paper9.ConcentratedQ4N3 S) :
    S.W0 = (S.rho : ℤ) + 18 + 2 * (S.alpha 2 : ℤ) -
        (S.alpha 3 : ℤ) - 4 * (S.alpha 4 : ℤ) ∧
      4 * S.alpha 4 + S.alpha 3 ≤ 19 + 2 * S.alpha 2 ∧
      (4 * S.alpha 4 + S.alpha 3 = 19 + 2 * S.alpha 2 ↔
        (S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 4)) :=
  Paper9.thm_B hprofile

/-- Recalled `prop:profiles` (WilfTopheavySparse Proposition 4.9): the three
depth-four profiles with three left primitives. -/
theorem prop_profiles (S : NS) (a b : ℕ) (hq : S.q = 4)
    (hP : S.Pleft = {S.mult, a, b})
    (ham : a ≠ S.mult) (hbm : b ≠ S.mult) (hab : a ≠ b)
    (hcases : (a ∈ S.Xlevel 1 ∧ b ∈ S.Xlevel 3) ∨
      (a ∈ S.Xlevel 2 ∧ b ∈ S.Xlevel 3) ∨
      (a ∈ S.Xlevel 3 ∧ b ∈ S.Xlevel 3)) :
    (S.p 1 = 2 ∧ S.p 2 = 0 ∧ S.p 3 = 1 ∧
      S.alpha 1 = 1 ∧ S.alpha 2 ≤ 1 ∧ S.alpha 3 ≤ 2 ∧ S.alpha 4 ≤ 2 ∧
      3 + (S.rho : ℤ) ≤ S.W0 ∧ 3 ≤ S.W0) ∨
    (S.p 1 = 1 ∧ S.p 2 = 1 ∧ S.p 3 = 1 ∧
      S.alpha 1 = 0 ∧ S.alpha 2 = 1 ∧ S.alpha 3 ≤ 2 ∧ S.alpha 4 ≤ 2 ∧
      (S.rho : ℤ) ≤ S.W0 ∧ 0 ≤ S.W0) ∨
    (S.p 1 = 1 ∧ S.p 2 = 0 ∧ S.p 3 = 2 ∧
      S.alpha 1 = 0 ∧ S.alpha 2 = 0 ∧ S.alpha 4 = 0 ∧ S.alpha 3 = 2 ∧
      S.W0 = 6 + (S.rho : ℤ) ∧ 6 ≤ S.W0) :=
  Paper9.prop_profiles S a b hq hP ham hbm hab hcases

/-- Recalled `thm:C` (WilfDepth4Concentrated Theorem 5.4): for a concentrated
depth-four profile with `k ≥ 4` left primitives,
`4 α_4 ≤ R + (2k-4) α_2 + (k-4) α_3` with `R = 3k(k-1) + C(k,3)`,
equivalently `W_0 - ρ ≥ -C(k,3)`. -/
theorem thm_C (S : NS) (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S)
    (hk : 4 ≤ S.Pleft.card) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (Section5.R S.Pleft.card : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) ∧
      -((S.Pleft.card).choose 3 : ℤ) ≤ S.W0 - (S.rho : ℤ) :=
  ⟨Q4Bands.theorem_C_concentrated_unconditional S hq hconc hk,
    Q4Bands.theorem_C_W0_sub_rho_NSS S hq hconc hk⟩

/-- Recalled `prop:svoray` (Svoray 2026 Theorem A(3)): at most four minimal
generators below the conductor imply `W ≥ 0`.  The external theorem is the
explicit predicate `Paper31.RecSvoray`. -/
theorem prop_svoray (h : Paper31.RecSvoray) (S : NS)
    (hn : S.Pleft.card ≤ 4) : 0 ≤ S.W :=
  h S hn

/-- Explicit recalled predicate for `prop:fgh` (Fröberg--Gottlieb--Häggkvist
1987): embedding dimension at most three implies Wilf's inequality. -/
def RecFGH : Prop :=
  ∀ S : NS, S.embeddingDim ≤ 3 → 0 ≤ S.W

/-- `Paper31.RecKliem` implies `RecFGH` (its first disjunct). -/
theorem recFGH_of_recKliem (h : Paper31.RecKliem) : RecFGH :=
  fun S he => h S (Or.inl he)

/-- Recalled `prop:fgh` (Fröberg--Gottlieb--Häggkvist 1987): embedding
dimension at most three implies `W ≥ 0`, from the explicit `RecFGH` input. -/
theorem prop_fgh (h : RecFGH) (S : NS) (he : S.embeddingDim ≤ 3) : 0 ≤ S.W :=
  h S he

/-! ## Corrected `cor:levelpair` (proved from Paper 9's `thm_levelpair`) -/

/-- A nonempty shifted Apéry level `Alevel S i` (`i < q`) means `X_i` is
nonempty. -/
lemma nonempty_Xlevel_of_nonempty_Alevel {S : NS} {i : ℕ} (hi : i < S.q)
    (h : (Paper9.Alevel S i).Nonempty) : (S.Xlevel i).Nonempty := by
  rw [Paper9.Alevel, ite_eq_left hi] at h
  unfold Paper7.Ashift at h
  rcases h with ⟨z, x, hx, hz⟩
  exact ⟨x, hx⟩

/-- If `i < q`, a nonempty `Alevel S i` gives `1 ≤ α_i`. -/
lemma one_le_alpha_of_nonempty_Alevel {S : NS} {i : ℕ} (hi : i < S.q)
    (h : (Paper9.Alevel S i).Nonempty) : 1 ≤ S.alpha i := by
  obtain ⟨x, hx⟩ := nonempty_Xlevel_of_nonempty_Alevel hi h
  have hcard : 0 < (S.Xlevel i).card := Finset.card_pos.mpr ⟨x, hx⟩
  unfold NS.alpha
  rw [ite_eq_left hi]
  exact hcard

/-- Corrected `cor:levelpair`, part A: if `q = 4` and `α_4 > 0`, there are
levels `i, j ∈ {1,2,3}` with `α_i ≥ 1`, `α_j ≥ 1`, and `i + j ∈ {3,4,5}`. -/
theorem cor_levelpair_partA (S : NS) (hq : S.q = 4) (hα4 : 0 < S.alpha 4) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ 1 ≤ j ∧ j ≤ 3 ∧
      1 ≤ S.alpha i ∧ 1 ≤ S.alpha j ∧ (i + j = 3 ∨ i + j = 4 ∨ i + j = 5) := by
  have hcard : 0 < S.XqMinusP.card := by
    unfold NS.alpha at hα4
    rw [hq] at hα4
    simpa using hα4
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  have hxX : x ∈ S.Xlevel 4 := by
    have h := (Finset.mem_filter.mp hx).1
    simpa [hq] using h
  have hxnot : x ∉ S.primitives := (Finset.mem_filter.mp hx).2
  have hxS : x ∈ S := Paper9.Xlevel_subset_S hxX
  have hxpos : 0 < x := Paper9.Xlevel_pos_of_one_le (by norm_num : 1 ≤ 4) hxX
  have hxD : x ∈ Paper7.Dset S :=
    (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2 (by
      intro hp; exact hxnot ((S.mem_primitives).2 hp))
  let z : ℤ := (x : ℤ) - (4 : ℤ) * (S.mult : ℤ)
  have hxXq : x ∈ S.Xlevel S.q := by rw [hq]; exact hxX
  have hxq : x ∈ S.XqMinusP :=
    (Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset).2 ⟨hxXq, hxD⟩
  have hzAdec : z ∈ Paper9.Adec S 4 := by
    refine ⟨?_, ⟨x, hxX, hxD, by simp [z]⟩⟩
    have h4 : (4 : ℕ) = S.q := hq.symm
    rw [h4, Paper9.mem_Alevel_q]
    have h4z : (4 : ℤ) = (S.q : ℤ) := by exact_mod_cast h4
    exact ⟨x, hxq, by simp [z, h4z]⟩
  have hEq := (Paper9.thm_levelpair S (by omega)).1 4 (by omega) (by omega)
  have hLP : z ∈ {a : ℤ | Paper9.LevelPairTerm S 4 a ∧ a ∈ Paper9.Alevel S 4} := by
    rw [← hEq]; exact hzAdec
  rcases hLP.1 with
    ⟨i, j, hi1, hij, hj1, hji, b, hb, c, hc, hsum, hz⟩
  have hi3 : i ≤ 3 := by omega
  have hj3 : j ≤ 3 := by omega
  have hil : i < S.q := by omega
  have hjl : j < S.q := by omega
  have hbne : (Paper9.Alevel S i).Nonempty := ⟨b, hb⟩
  have hcne : (Paper9.Alevel S j).Nonempty := ⟨c, hc⟩
  have hαi : 1 ≤ S.alpha i := one_le_alpha_of_nonempty_Alevel hil hbne
  have hαj : 1 ≤ S.alpha j := one_le_alpha_of_nonempty_Alevel hjl hcne
  have hbw : b ∈ Paper7.W0box S := Paper9.Alevel_subset_W0box (by omega) hb
  have hcw : c ∈ Paper7.W0box S := Paper9.Alevel_subset_W0box (by omega) hc
  have hκ := Paper9.carry_mem hbw hcw
  refine ⟨i, j, hi1, hi3, hj1, hj3, hαi, hαj, ?_⟩
  rcases hκ with hκ | hκ | hκ
  · right; right; omega
  · right; left; omega
  · left; omega

/-- Corrected `cor:levelpair`, part B: for a depth-four concentrated profile
with `X_2 = ∅`, every element of `X_4 ∩ D` is a sum of one element of `X_1`
and one element of `X_3`. -/
theorem cor_levelpair_partB (S : NS) (hq : S.q = 4)
    (hX2 : S.Xlevel 2 = ∅) :
    ∀ x ∈ S.Xlevel 4, x ∉ S.primitives →
      ∃ a ∈ S.Xlevel 1, ∃ b ∈ S.Xlevel 3, x = a + b := by
  intro x hxX hxnot
  have hxS : x ∈ S := Paper9.Xlevel_subset_S hxX
  have hxpos : 0 < x := Paper9.Xlevel_pos_of_one_le (by norm_num : 1 ≤ 4) hxX
  have hxD : x ∈ Paper7.Dset S :=
    (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2 (by
      intro hp; exact hxnot ((S.mem_primitives).2 hp))
  let z : ℤ := (x : ℤ) - (4 : ℤ) * (S.mult : ℤ)
  have hxXq : x ∈ S.Xlevel S.q := by rw [hq]; exact hxX
  have hxq : x ∈ S.XqMinusP :=
    (Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset).2 ⟨hxXq, hxD⟩
  have hzAdec : z ∈ Paper9.Adec S 4 := by
    refine ⟨?_, ⟨x, hxX, hxD, by simp [z]⟩⟩
    have h4 : (4 : ℕ) = S.q := hq.symm
    rw [h4, Paper9.mem_Alevel_q]
    have h4z : (4 : ℤ) = (S.q : ℤ) := by exact_mod_cast h4
    exact ⟨x, hxq, by simp [z, h4z]⟩
  have hEq := (Paper9.thm_levelpair S (by omega)).1 4 (by omega) (by omega)
  have hLP : z ∈ {a : ℤ | Paper9.LevelPairTerm S 4 a ∧ a ∈ Paper9.Alevel S 4} := by
    rw [← hEq]; exact hzAdec
  rcases hLP.1 with
    ⟨i, j, hi1, hij, hj1, hji, b, hb, c, hc, hsum, hz⟩
  have hi3 : i ≤ 3 := by omega
  have hj3 : j ≤ 3 := by omega
  have hi_ne2 : i ≠ 2 := by
    intro hi2
    obtain ⟨y, hy⟩ := nonempty_Xlevel_of_nonempty_Alevel
      (S := S) (i := i) (by omega) ⟨b, hb⟩
    rw [hi2] at hy
    simp [hX2] at hy
  have hj_ne2 : j ≠ 2 := by
    intro hj2
    obtain ⟨y, hy⟩ := nonempty_Xlevel_of_nonempty_Alevel
      (S := S) (i := j) (by omega) ⟨c, hc⟩
    rw [hj2] at hy
    simp [hX2] at hy
  have hbw : b ∈ Paper7.W0box S := Paper9.Alevel_subset_W0box (by omega) hb
  have hcw : c ∈ Paper7.W0box S := Paper9.Alevel_subset_W0box (by omega) hc
  have hκ := Paper9.carry_mem hbw hcw
  have hκ0 : Paper9.boxCarry S b c = 0 := by
    rcases hκ with hκ | hκ | hκ
    · exfalso; omega
    · exact hκ
    · exfalso; omega
  have hij' : (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
    have hsum' : i + j = 4 := by omega
    have hi_cases : i = 1 ∨ i = 3 := by
      interval_cases i <;> simp_all
    rcases hi_cases with hi1' | hi3'
    · left; constructor <;> omega
    · right; constructor <;> omega
  -- Extract the actual witnesses from `b ∈ Alevel S i`, `c ∈ Alevel S j`.
  have hb' : ∃ y ∈ S.Xlevel i, b = (y : ℤ) - (i : ℤ) * (S.mult : ℤ) := by
    have := hb
    rw [Paper9.Alevel, ite_eq_left (by omega : i < S.q)] at this
    exact this
  have hc' : ∃ y ∈ S.Xlevel j, c = (y : ℤ) - (j : ℤ) * (S.mult : ℤ) := by
    have := hc
    rw [Paper9.Alevel, ite_eq_left (by omega : j < S.q)] at this
    exact this
  obtain ⟨y, hyX, hyb⟩ := hb'
  obtain ⟨w, hwX, hwc⟩ := hc'
  have hxeqZ : (x : ℤ) = (y : ℤ) + (w : ℤ) := by
    -- `z = boxCarryOp S b c = b + c - boxCarry * m`, while
    -- `(i:ℤ) + (j:ℤ) + boxCarry S b c = 4`.
    have hκeq : Paper9.boxCarry S b c = 4 - (i : ℤ) - (j : ℤ) := by omega
    have hzexp : z = (y : ℤ) + (w : ℤ) - (4 : ℤ) * (S.mult : ℤ) := by
      rw [hz, Paper9.boxCarryOp, hκeq, hyb, hwc]
      ring
    have hzdef : z = (x : ℤ) - (4 : ℤ) * (S.mult : ℤ) := rfl
    linarith
  have hxeq : x = y + w := by exact_mod_cast hxeqZ
  rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨y, hyX, w, hwX, hxeq⟩
  · exact ⟨w, hwX, y, hyX, by omega⟩

/-! ## Depth-four notation: τ, Δ, min/max, clean region, Region B -/

/-- `τ = m - ρ`. -/
noncomputable def tau (S : NS) : ℕ := S.mult - S.rho

/-- `Δ = {δ : m + δ ∈ X_1}` for a depth-four concentrated semigroup. -/
noncomputable def Delta (S : NS) : Finset ℕ :=
  (S.Xlevel 1).image (fun x => x - S.mult)

lemma mem_Delta {S : NS} {d : ℕ} :
    d ∈ Delta S ↔ S.mult + d ∈ S.Xlevel 1 := by
  constructor
  · intro hd
    rw [Delta, Finset.mem_image] at hd
    rcases hd with ⟨x, hx, rfl⟩
    have hge := Section5.Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx
    have hxeq : S.mult + (x - S.mult) = x := Nat.add_sub_cancel' hge
    rwa [hxeq]
  · intro h
    rw [Delta, Finset.mem_image]
    exact ⟨S.mult + d, h, by omega⟩

lemma delta_pos {S : NS} {d : ℕ} (hd : d ∈ Delta S) : 1 ≤ d := by
  rw [mem_Delta] at hd
  by_contra h
  have hd0 : d = 0 := by omega
  subst d
  have hmem : S.mult ∈ S.Xlevel 1 := by simpa using hd
  exact Section5.not_isApery_mult S (Section5.Xlevel_isApery hmem)

lemma delta_lt_tau {S : NS} {d : ℕ} (hd : d ∈ Delta S) : d < tau S := by
  rw [mem_Delta] at hd
  have hup := Section5.Xlevel_lt_upper hd
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  unfold tau
  omega

lemma Delta_subset_Icc {S : NS} {d : ℕ} (hd : d ∈ Delta S) :
    1 ≤ d ∧ d ≤ tau S - 1 := by
  have h1 := delta_pos hd
  have h2 := delta_lt_tau hd
  omega

/-- Minimum of a finite set of naturals, defaulting to `0` when empty. -/
noncomputable def minOf (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.min' h else 0

/-- Maximum of a finite set of naturals, defaulting to `0` when empty. -/
noncomputable def maxOf (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.max' h else 0

lemma minOf_le {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) : minOf A ≤ d := by
  have hne : A.Nonempty := ⟨d, hd⟩
  simp only [minOf, dif_pos hne]
  exact Finset.min'_le A d hd

lemma le_maxOf {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) : d ≤ maxOf A := by
  have hne : A.Nonempty := ⟨d, hd⟩
  simp only [maxOf, dif_pos hne]
  exact Finset.le_max' A d hd

lemma minOf_mem {A : Finset ℕ} (h : A.Nonempty) : minOf A ∈ A := by
  simp only [minOf, dif_pos h]
  exact Finset.min'_mem A h

lemma maxOf_mem {A : Finset ℕ} (h : A.Nonempty) : maxOf A ∈ A := by
  simp only [maxOf, dif_pos h]
  exact Finset.max'_mem A h

/-- Minimum of `Δ`. -/
noncomputable def alphaDelta (S : NS) : ℕ := minOf (Delta S)
/-- Maximum of `Δ`. -/
noncomputable def betaDelta (S : NS) : ℕ := maxOf (Delta S)

/-- A depth-four concentrated semigroup: `q = 4` and `P ∩ L = {m} ∪ X_1`. -/
def ConcentratedQ4 (S : NS) : Prop :=
  S.q = 4 ∧ S.Pleft = firstLevelPrims S

/-- The clean region for depth-four concentrated semigroups:
`2 α Δ ≥ τ` and `3 β Δ < m + τ`. -/
def CleanQ4 (S : NS) : Prop :=
  ConcentratedQ4 S ∧ 2 * alphaDelta S ≥ tau S ∧
    3 * betaDelta S < S.mult + tau S

/-- Region B for depth-four concentrated semigroups: `2 α ≥ m` and
`2 β ≥ m + α`. -/
def RegionBQ4 (S : NS) : Prop :=
  ConcentratedQ4 S ∧ 2 * alphaDelta S ≥ S.mult ∧
    2 * betaDelta S ≥ S.mult + alphaDelta S

/-- The residue set `r A mod m` of `r`-fold multiset sums. -/
noncomputable def sumMod (m : ℕ) (A : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (Paper9.sumSetN A r).image (fun x => x % m)

/-- `2Δ mod m`. -/
noncomputable def twoDeltaMod (S : NS) : Finset ℕ :=
  sumMod S.mult (Delta S) 2

/-- `3Δ mod m`. -/
noncomputable def threeDeltaMod (S : NS) : Finset ℕ :=
  sumMod S.mult (Delta S) 3

/-! ## Clean allocations at even depth -/

/-- The additive monoid generated by a finite set `G`. -/
def GenMonoid (G : Finset ℕ) (n : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ a ∈ l, a ∈ G) ∧ l.sum = n

lemma GenMonoid.zero (G : Finset ℕ) : GenMonoid G 0 :=
  ⟨[], by simp, rfl⟩

lemma GenMonoid.add {G : Finset ℕ} {a b : ℕ}
    (ha : GenMonoid G a) (hb : GenMonoid G b) : GenMonoid G (a + b) := by
  rcases ha with ⟨la, hla, rfl⟩
  rcases hb with ⟨lb, hlb, rfl⟩
  refine ⟨la ++ lb, ?_, by simp⟩
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hla g h
  · exact hlb g h

lemma GenMonoid.of_mem {G : Finset ℕ} {a : ℕ} (ha : a ∈ G) : GenMonoid G a :=
  ⟨[a], by simpa using ha, by simp⟩

lemma GenMonoid.mono {G H : Finset ℕ} (h : ∀ a ∈ G, a ∈ H) {n : ℕ}
    (hn : GenMonoid G n) : GenMonoid H n := by
  rcases hn with ⟨l, hl, rfl⟩
  exact ⟨l, fun a ha => h a (hl a ha), rfl⟩

lemma GenMonoid.sum_ge {G : Finset ℕ} {c : ℕ} (hc : ∀ a ∈ G, c ≤ a) {n : ℕ}
    (hn : GenMonoid G n) : n = 0 ∨ c ≤ n := by
  rcases hn with ⟨l, hl, rfl⟩
  cases l with
  | nil => exact Or.inl rfl
  | cons a t =>
      right
      have ha : c ≤ a := hc a (hl a (by simp))
      simp only [List.sum_cons]
      omega

/-- The generators `m` and `m + Δ` of `S_∞ = ⟨m⟩ + ⟨m+Δ⟩`. -/
noncomputable def cleanGens (m : ℕ) (Δ : Finset ℕ) : Finset ℕ :=
  insert m (Δ.image (fun d => m + d))

/-- `S_∞ = ⟨m⟩ + ⟨m + Δ⟩`. -/
def Sinf (m : ℕ) (Δ : Finset ℕ) (n : ℕ) : Prop :=
  GenMonoid (cleanGens m Δ) n

/-- The threshold `2 r m - ρ` of a clean allocation. -/
noncomputable def cleanThreshold (r m rho : ℕ) : ℕ :=
  2 * r * m - rho

/-- Conditions (A)--(D) of Paper 10, Section 6, for a clean allocation.
The inequalities are stated over `ℤ` as in the paper. -/
def CleanAlloc (r m rho : ℕ) (Δ : Finset ℕ) : Prop :=
  1 ≤ r ∧ 2 ≤ m ∧ rho ≤ m - 2 ∧ Δ.Nonempty ∧
  (∀ d ∈ Δ, 1 ≤ d ∧ d ≤ m - rho - 1) ∧
  -- (A)
  (∀ s : ℕ, 1 ≤ s → s ≤ r →
    ((s : ℤ) - 1) * (m : ℤ) - (rho : ℤ) ≤
      (s : ℤ) * (minOf Δ : ℤ)) ∧
  (∀ s : ℕ, 1 ≤ s → s ≤ r →
    (s : ℤ) * (maxOf Δ : ℤ) < (s : ℤ) * (m : ℤ) - (rho : ℤ)) ∧
  -- (B)
  (((r : ℤ) - 1) * (m : ℤ) - (rho : ℤ) ≤
    ((r : ℤ) + 1) * (minOf Δ : ℤ)) ∧
  (((r : ℤ) + 1) * (maxOf Δ : ℤ) < (r : ℤ) * (m : ℤ) - (rho : ℤ)) ∧
  -- (C) for every 1 ≤ s ≤ r+1 and every s-sum σ, (s-1)m + σ ∉ S_∞
  (∀ s : ℕ, 1 ≤ s → s ≤ r + 1 → ∀ σ : ℕ, σ ∈ Paper9.sumSetN Δ s →
    ¬ Sinf m Δ ((s - 1) * m + σ)) ∧
  -- (D)
  (¬ Sinf m Δ (2 * r * m - rho - 1))

/-- Carrier `S_∞ ∪ [2rm - ρ, ∞)` of the clean allocation. -/
def cleanCarrier (r m rho : ℕ) (Δ : Finset ℕ) : Set ℕ :=
  {n | Sinf m Δ n ∨ cleanThreshold r m rho ≤ n}

lemma cleanCarrier_zero (r m rho : ℕ) (Δ : Finset ℕ) :
    0 ∈ cleanCarrier r m rho Δ :=
  Or.inl (GenMonoid.zero _)

lemma cleanCarrier_add (r m rho : ℕ) (Δ : Finset ℕ) {a b : ℕ}
    (ha : a ∈ cleanCarrier r m rho Δ) (hb : b ∈ cleanCarrier r m rho Δ) :
    a + b ∈ cleanCarrier r m rho Δ := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (GenMonoid.add ha hb)
    · exact Or.inr (by unfold cleanThreshold at hb ⊢; omega)
  · exact Or.inr (by unfold cleanThreshold at ha ⊢; omega)

lemma cleanCarrier_finite_compl (r m rho : ℕ) (Δ : Finset ℕ) :
    {n : ℕ | n ∉ cleanCarrier r m rho Δ}.Finite := by
  apply Set.Finite.subset (s := Set.Iio (cleanThreshold r m rho)) (Set.finite_lt_nat _)
  intro n hn
  simp only [cleanCarrier, Set.mem_setOf_eq, not_or] at hn
  exact Nat.lt_of_not_ge hn.2

lemma one_not_cleanCarrier {r m rho : ℕ} {Δ : Finset ℕ}
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hrho : rho ≤ m - 2)
    (hΔ : ∀ d ∈ Δ, 1 ≤ d) : 1 ∉ cleanCarrier r m rho Δ := by
  intro h
  have hthr : 2 ≤ cleanThreshold r m rho := by
    have h1 : rho + 2 ≤ m := by omega
    have h2 : m ≤ 2 * r * m := by
      have h1r : 1 ≤ 2 * r := by omega
      calc m = 1 * m := by ring
        _ ≤ (2 * r) * m := Nat.mul_le_mul_right m h1r
    have h3 : rho + 2 ≤ 2 * r * m := le_trans h1 h2
    have hAle : rho ≤ 2 * r * m := by omega
    have hgoal : 2 + rho ≤ 2 * r * m := by omega
    rw [← Nat.sub_add_cancel hAle] at hgoal
    unfold cleanThreshold
    exact Nat.le_of_add_le_add_right hgoal
  rcases h with h | h
  · obtain ⟨l, hl, hsum⟩ := h
    have hge : ∀ a ∈ cleanGens m Δ, 2 ≤ a := by
      intro a ha
      rw [cleanGens] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hm
      · rw [Finset.mem_image] at ha'
        rcases ha' with ⟨d, hd, rfl⟩
        have := hΔ d hd
        omega
    rcases GenMonoid.sum_ge hge ⟨l, hl, hsum⟩ with h0 | h2
    · omega
    · omega
  · omega

/-- The numerical semigroup `S = S_∞ ∪ [2rm - ρ, ∞)` of a clean allocation. -/
noncomputable def cleanNS (r m rho : ℕ) (Δ : Finset ℕ)
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hrho : rho ≤ m - 2)
    (hΔ : ∀ d ∈ Δ, 1 ≤ d) : NS where
  carrier := cleanCarrier r m rho Δ
  zero_mem := cleanCarrier_zero _ _ _ _
  add_mem := fun ha hb => cleanCarrier_add _ _ _ _ ha hb
  finite_compl := cleanCarrier_finite_compl _ _ _ _
  exists_gap := ⟨1, one_not_cleanCarrier hr hm hrho hΔ⟩

/-! ## `lem:tau`: depth four gives `0 ≤ ρ ≤ m - 2` -/

/-- **Lemma `lem:tau`**: every numerical semigroup of depth `4` satisfies
`0 ≤ ρ ≤ m - 2`, i.e. `τ = m - ρ ≥ 2`. -/
theorem lem_tau (S : NS) (hq : S.q = 4) : S.rho ≤ S.mult - 2 := by
  have hdiv := S.conductor_add_mult_sub_one_eq
  rw [hq] at hdiv
  have hmod := Nat.mod_lt (S.conductor + S.mult - 1) S.mult_pos
  have hclow : 3 * S.mult + 1 ≤ S.conductor := by
    have hm := S.mult_pos
    omega
  have hcne : S.conductor ≠ 3 * S.mult + 1 := by
    intro hc
    have hfrob : S.frob = 3 * S.mult := by
      unfold NS.conductor at hc
      omega
    have hmem : 3 * S.mult ∈ S := by
      have h1 : S.mult + S.mult + S.mult = 3 * S.mult := by ring
      rw [← h1]
      exact S.add_mem (S.add_mem S.mult_mem S.mult_mem) S.mult_mem
    have hnot : S.frob ∉ S := S.frob_not_mem
    rw [hfrob] at hnot
    exact hnot hmem
  have hc : 3 * S.mult + 2 ≤ S.conductor := by omega
  have hc4 := S.conductor_add_rho
  rw [hq] at hc4
  omega

/-- `lem:tau` in the equivalent form `2 ≤ τ = m - ρ`. -/
theorem two_le_tau (S : NS) (hq : S.q = 4) : 2 ≤ tau S := by
  have h := lem_tau S hq
  have hm : 2 ≤ S.mult := Paper31.two_le_mult S
  unfold tau
  omega

end Paper10
end NumericalSemigroup
