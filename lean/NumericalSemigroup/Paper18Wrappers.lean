import Mathlib
import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper28SumsetsDefs
import NumericalSemigroup.Paper28CarryKunz
import NumericalSemigroup.Paper18Core
import NumericalSemigroup.Paper18Combinatorics
import NumericalSemigroup.Paper18Sumset
import NumericalSemigroup.Paper12Depth1012
import NumericalSemigroup.GeneralProfileBands

/-!
# Paper 18: elementary wrappers, prime/dichotomy cuts and the Kunz witness

This module proves the remaining short consequences of the carry-form layer:
`lem:sumset`, the prime and dichotomy level cuts, the profile-carry identity,
the recalled `Bq = Phi` wrapper, and the concrete witness refuting the
all-divisor Kneser screen (`lem:kneserfalse`).
-/

open scoped BigOperators Pointwise
open Finset

namespace NumericalSemigroup
namespace Paper18

noncomputable section

attribute [local instance] Classical.propDecidable

open Sumsets

/-! ## Level-sumset inclusion and cardinalities -/

/-- **Lemma `lem:sumset`**.  `L_a + L_b ⊆ L_{a+b+1}` in `Z/mZ`, including the
boundary case `a+b+1=q`, where `L_q` is the entire residue group. -/
theorem lem_sumset (S : NS) (a b : ℕ) (hab : a + b + 1 ≤ S.q) :
    sumsetMod S.mult (Lcum S a) (Lcum S b) ⊆ Lcum S (a + b + 1) := by
  by_cases hle : a + b + 1 ≤ S.q - 1
  · exact carrykunz_Lcum_subset S a b hle
  · have heq : a + b + 1 = S.q := by
      have hq := S.q_pos
      omega
    intro z hz
    rw [mem_sumsetMod] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [mem_Lcum]
    exact ⟨Nat.mod_lt _ S.mult_pos, by rw [heq]; exact ell_le_q S ((x + y) % S.mult)⟩

/-- If `r < q`, then `L_r` is a proper subset of the residue group, because
the maximal Apéry residue `r*` has level `q`. -/
lemma Lcum_card_lt_mult (S : NS) {r : ℕ} (hr : r < S.q) :
    (Lcum S r).card < S.mult := by
  have hsub : Lcum S r ⊆ Finset.range S.mult := by
    intro i hi
    exact Finset.mem_range.mpr ((mem_Lcum S r i).mp hi).1
  have hnot : rstar S ∉ Lcum S r := by
    intro h
    have h2 := (mem_Lcum S r (rstar S)).mp h
    have hℓ := ell_rstar S
    omega
  have hssub : Lcum S r ⊂ Finset.range S.mult := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    exact hnot (by rw [heq]; exact Finset.mem_range.mpr (rstar_lt_mult S))
  simpa using Finset.card_lt_card hssub

/-! ## Prime divisor and dichotomy cuts -/

/-- **Lemma `cor:prime`**: for prime multiplicity `m`,
`|L_{a+b+1}| ≥ |L_a| + |L_b| - 1`. -/
theorem cor_prime (S : NS) (hp : S.mult.Prime) {a b : ℕ}
    (hab : a + b + 1 ≤ S.q - 1) :
    (Lcum S a).card + (Lcum S b).card - 1 ≤ (Lcum S (a + b + 1)).card := by
  let A := castResidues S.mult (Lcum S a)
  let B := castResidues S.mult (Lcum S b)
  let C := castResidues S.mult (Lcum S (a + b + 1))
  have hXlt : ∀ x ∈ Lcum S a, x < S.mult :=
    fun x hx => ((mem_Lcum S a x).mp hx).1
  have hYlt : ∀ y ∈ Lcum S b, y < S.mult :=
    fun y hy => ((mem_Lcum S b y).mp hy).1
  have hZlt : ∀ z ∈ Lcum S (a + b + 1), z < S.mult :=
    fun z hz => ((mem_Lcum S (a + b + 1) z).mp hz).1
  have hAne : A.Nonempty := by
    refine ⟨(0 : ZMod S.mult), ?_⟩
    refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
    · rw [mem_Lcum]
      exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
    · simp
  have hBne : B.Nonempty := by
    refine ⟨(0 : ZMod S.mult), ?_⟩
    refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
    · rw [mem_Lcum]
      exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
    · simp
  have hsub : A + B ⊆ C := by
    rw [castResidues_add]
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    exact Finset.mem_image.mpr
      ⟨u, carrykunz_Lcum_subset S a b hab hu, rfl⟩
  have hCcard : C.card < S.mult := by
    have h : C.card = (Lcum S (a + b + 1)).card := card_castResidues hZlt
    rw [h]
    exact Lcum_card_lt_mult S (by omega)
  have hcut := Paper18Combinatorics.card_levelCut_of_prime hp hAne hBne hsub hCcard
  rwa [show A.card = (Lcum S a).card from card_castResidues hXlt,
    show B.card = (Lcum S b).card from card_castResidues hYlt,
    show C.card = (Lcum S (a + b + 1)).card from card_castResidues hZlt] at hcut

/-- **Corollary `cor:dichotomy`**: the sharp Cauchy--Davenport bound or the
smallest prime divisor of the multiplicity. -/
theorem cor_dichotomy (S : NS) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b + 1 ≤ S.q - 1) :
    min ((Lcum S a).card + (Lcum S b).card - 1) S.mult.minFac ≤
      (Lcum S (a + b + 1)).card := by
  let A := castResidues S.mult (Lcum S a)
  let B := castResidues S.mult (Lcum S b)
  let C := castResidues S.mult (Lcum S (a + b + 1))
  have hXlt : ∀ x ∈ Lcum S a, x < S.mult :=
    fun x hx => ((mem_Lcum S a x).mp hx).1
  have hYlt : ∀ y ∈ Lcum S b, y < S.mult :=
    fun y hy => ((mem_Lcum S b y).mp hy).1
  have hZlt : ∀ z ∈ Lcum S (a + b + 1), z < S.mult :=
    fun z hz => ((mem_Lcum S (a + b + 1) z).mp hz).1
  have hAne : A.Nonempty := by
    refine ⟨(0 : ZMod S.mult), ?_⟩
    refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
    · rw [mem_Lcum]
      exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
    · simp
  have hBne : B.Nonempty := by
    refine ⟨(0 : ZMod S.mult), ?_⟩
    refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
    · rw [mem_Lcum]
      exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
    · simp
  have hsub : A + B ⊆ C := by
    rw [castResidues_add]
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    exact Finset.mem_image.mpr
      ⟨u, carrykunz_Lcum_subset S a b hab hu, rfl⟩
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hcut := Paper18Combinatorics.card_levelCut_dichotomy
    (by omega : S.mult ≠ 0) (by omega : S.mult ≠ 1) hAne hBne hsub
  rwa [show A.card = (Lcum S a).card from card_castResidues hXlt,
    show B.card = (Lcum S b).card from card_castResidues hYlt,
    show C.card = (Lcum S (a + b + 1)).card from card_castResidues hZlt] at hcut

/-! ## Profile carry identity and recalled `Bq = Phi` -/

/-- **Lemma `thm:profilecarry`**: primitive counts in terms of level indices. -/
theorem thm_profilecarry (S : NS) (hq : 2 ≤ S.q) :
    S.p 1 = 1 + S.alpha 1 ∧
      (∀ j : ℕ, 2 ≤ j → j < S.q →
        S.p j =
          ((Finset.range S.mult).filter
            (fun i => Sumsets.ell S i = j ∧
              S.IsPrimitive (Sumsets.wRes S i))).card) := by
  refine ⟨?_, ?_⟩
  · simpa [Nat.add_comm] using GeneralProfileBands.p_one_eq_alpha_one_add_one S hq
  · intro j hj hjq
    exact p_eq_primitive_index_count S hj (by omega)

/-- **Recalled Lemma `lem:recBqPhi`**: for `n ≥ q`, the band minimum equals
the closed form `n^2 - C(n+q-2, q-1)`. -/
theorem lem_recBqPhi (q n : ℕ) (hq : 4 ≤ q) (hn : q ≤ n) :
    Paper6Corrected.Bq q n =
      (n : ℤ) ^ 2 - (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
  have hB := Paper12Depth1012.Bq_eq_Phi_of_ge q n hq hn
  have hPhi := GeneralProfileBands.Phi_closed_form q n hq
  exact hB.trans hPhi

/-! ## All-divisor Kneser screen is false: concrete witness -/

namespace KneserFalseWitness

/-- Apéry table `[0,17,6,19]` for `S = ⟨4,6,17,19⟩`, the second printed
example `x=(4,1,4)`.  (The first printed vector `x=(3,1,4)` has `L₃` of
size 3 and is not a counterexample; the statement of `lem:kneserfalse`
remains true and this witness proves it.) -/
def w : List ℕ := [0, 17, 6, 19]
def reps : List (List ℕ) := [[], [], [6], []]

/-- `S = ⟨4,6,17,19⟩ ∪ [16,∞)`. -/
def S : NS :=
  AperyCertificate.ofGenerators 4 (by norm_num) (by norm_num) [4, 6, 17, 19]
    (by decide) (by decide) 16 (by norm_num) (by norm_num)

lemma checkS : AperyCertificate.checkApery 4 [4, 6, 17, 19] 16 w reps = true := by
  decide

theorem aperyTableS : AperyCertificate.IsAperyTable S (fun r => w.getD r 0) :=
  AperyCertificate.checkApery_sound 4 (by norm_num) (by norm_num) [4, 6, 17, 19]
    (by decide) (by decide) 16 (by norm_num) (by norm_num) w reps checkS

lemma multS : S.mult = 4 :=
  AperyCertificate.mult_ofGenerators 4 (by norm_num) (by norm_num) [4, 6, 17, 19]
    (by decide) (by decide) 16 (by norm_num) (by norm_num)

lemma conductorS : S.conductor = 16 := by
  rw [AperyCertificate.conductor_eq_table_sup aperyTableS, multS]
  decide

lemma qS : S.q = 4 := by
  unfold NS.q
  rw [conductorS, multS]

lemma rhoS : S.rho = 0 := by
  unfold NS.rho
  rw [qS, multS, conductorS]

lemma wRes_eq_w {i : ℕ} (hi : i < S.mult) : Sumsets.wRes S i = w.getD i 0 := by
  rw [Sumsets.wRes_eq_aperyRep S hi]
  exact (AperyCertificate.aperyTable_eq_aperyRep aperyTableS hi).symm

lemma ell_eq_w {i : ℕ} (hi : i < S.mult) :
    Sumsets.ell S i = (w.getD i 0 + S.rho) / S.mult := by
  unfold Sumsets.ell
  rw [wRes_eq_w hi]

lemma Lcum_one_eq : Sumsets.Lcum S 1 = {0, 2} := by
  ext i
  rw [Sumsets.mem_Lcum]
  constructor
  · rintro ⟨hi, hℓ⟩
    have hi4 : i < 4 := by rwa [multS] at hi
    have hi0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi0123 with rfl | rfl | rfl | rfl
    · simp
    · exfalso
      have h := ell_eq_w (i := 1) (by rw [multS]; norm_num)
      rw [rhoS, multS] at h
      rw [h] at hℓ
      have hw1 : w[1]?.getD 0 = 17 := by decide
      norm_num [hw1] at hℓ
    · simp
    · exfalso
      have h := ell_eq_w (i := 3) (by rw [multS]; norm_num)
      rw [rhoS, multS] at h
      rw [h] at hℓ
      have hw3 : w[3]?.getD 0 = 19 := by decide
      norm_num [hw3] at hℓ
  · intro hi
    have hi' : i = 0 ∨ i = 2 := by simpa using hi
    rcases hi' with rfl | rfl
    · refine ⟨by rw [multS]; norm_num, by rw [ell_eq_w (by rw [multS]; norm_num), rhoS, multS]; norm_num [w]⟩
    · refine ⟨by rw [multS]; norm_num, by rw [ell_eq_w (by rw [multS]; norm_num), rhoS, multS]; norm_num [w]⟩

lemma Lcum_three_eq : Sumsets.Lcum S 3 = {0, 2} := by
  ext i
  rw [Sumsets.mem_Lcum]
  constructor
  · rintro ⟨hi, hℓ⟩
    have hi4 : i < 4 := by rwa [multS] at hi
    have hi0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi0123 with rfl | rfl | rfl | rfl
    · simp
    · exfalso
      have h := ell_eq_w (i := 1) (by rw [multS]; norm_num)
      rw [rhoS, multS] at h
      norm_num [w] at h
      omega
    · simp
    · exfalso
      have h := ell_eq_w (i := 3) (by rw [multS]; norm_num)
      rw [rhoS, multS] at h
      norm_num [w] at h
      omega
  · intro hi
    have hi' : i = 0 ∨ i = 2 := by simpa using hi
    rcases hi' with rfl | rfl
    · refine ⟨by rw [multS]; norm_num, by rw [ell_eq_w (by rw [multS]; norm_num), rhoS, multS]; norm_num [w]⟩
    · refine ⟨by rw [multS]; norm_num, by rw [ell_eq_w (by rw [multS]; norm_num), rhoS, multS]; norm_num [w]⟩

/-- The all-divisor form fails at `d = 1`: `1 ∣ 4`, `1 < 4`,
`4 ∤ r* = 3`, while `1(2⌈2/1⌉-1)=3>2=|L₃|`. -/
theorem not_all_divisor_screen :
    ¬ (∀ d : ℕ, d ∣ S.mult → d < S.mult →
        ¬ (S.mult / d) ∣ (S.mult - 1 - S.rho) →
        d * ((2 * (((Lcum S 1).card + d - 1) / d)) - (2 - 1)) ≤
          (Lcum S 3).card) := by
  intro h
  have hd := h 1 (one_dvd _) (by rw [multS]; norm_num)
    (by rw [multS, rhoS]; norm_num)
  rw [Lcum_one_eq, Lcum_three_eq] at hd
  norm_num at hd

end KneserFalseWitness

/-- **Lemma `lem:kneserfalse`**: asserting the Kneser inequality for every
admissible divisor (not only the actual stabilizer order) is false. -/
theorem lem_kneserfalse :
    ∃ S : NS, S.mult = 4 ∧ S.q = 4 ∧ S.rho = 0 ∧
      ¬ (∀ d : ℕ, d ∣ S.mult → d < S.mult →
          ¬ (S.mult / d) ∣ (S.mult - 1 - S.rho) →
          d * ((2 * (((Lcum S 1).card + d - 1) / d)) - (2 - 1)) ≤
            (Lcum S 3).card) :=
  ⟨KneserFalseWitness.S, KneserFalseWitness.multS,
    KneserFalseWitness.qS, KneserFalseWitness.rhoS,
    KneserFalseWitness.not_all_divisor_screen⟩

end

end Paper18
end NumericalSemigroup
