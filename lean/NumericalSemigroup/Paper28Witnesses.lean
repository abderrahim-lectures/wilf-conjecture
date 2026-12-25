import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28SumsetsDefs
import NumericalSemigroup.Paper28CarryKunz
import NumericalSemigroup.Paper28WitnessData

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-!
# Exact kernel-checked refutations (`prop:sumsetrefute`)

We verify the three witnesses of Paper 28, Proposition `prop:sumsetrefute`:

1. `S1 = ⟨26,34,47,72⟩`: `m=26`, `c=268`, `q=11`, `ρ=18`, `|L|=133`;
   the level-two residue set is `A_2^res = {8,21}`, its sumset is `{3,16}`
   of size `2 < 3 = min(26, 2+2-1)`;
2. `S2 = ⟨32,49,52,53⟩ ∪ [128,∞)`: `m=32`, `c=128`, `q=4`, `ρ=0`,
   `|L|=19`, `d_4=20`, so `|L| < d_4`;
3. `S3 = ⟨405,481,482,486,506⟩ ∪ [1772,∞)`: `m=405`, `c=1772`, `q=5`,
   `ρ=253`, `|L|=61`, `d_5=70`, so `|L| < d_5`.

The Apéry tables are checked by the reflection checker `checkApery` of
`NumericalSemigroup.AperyCertificate` (`by decide`, kernel reduction only).
The values `d_q` are recomputed from the explicit small-element list `L`:
for `x` in the last interval `I_q = [c,c+m)` decomposability is equivalent to
`x = y + z` with `0 < y,z ∈ L`, and the list of such sums is compared with an
explicit pair certificate.
-/

open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

namespace NumericalSemigroup
namespace Sumsets

/-! ## General table and decomposable-count lemmas -/

lemma wRes_eq_getD {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {i : ℕ} (hi : i < S.mult) :
    wRes S i = w.getD i 0 := by
  rw [wRes_eq_aperyRep S hi]
  exact (aperyTable_eq_aperyRep ht hi).symm

lemma ell_eq_getD {S : NS} {w : List ℕ}
    (ht : IsAperyTable S (fun r => w.getD r 0)) {i : ℕ} (hi : i < S.mult) :
    ell S i = (w.getD i 0 + S.rho) / S.mult := by
  unfold ell
  rw [wRes_eq_getD ht hi]

lemma mem_L_iff_table {S : NS} {w : ℕ → ℕ} (ht : IsAperyTable S w) (x : ℕ) :
    x ∈ S.L ↔ x < S.conductor ∧ w (x % S.mult) ≤ x := by
  rw [S.mem_L]
  constructor
  · rintro ⟨hS, hlt⟩; exact ⟨hlt, (mem_iff_table ht x).mp hS⟩
  · rintro ⟨hlt, hle⟩; exact ⟨(mem_iff_table ht x).mpr hle, hlt⟩

/-- The sums of two positive elements of `L` lying in the last level `I_q`. -/
noncomputable def LpairSums (S : NS) : Finset ℕ := by
  classical
  exact (Finset.Ico S.conductor (S.conductor + S.mult)).filter
    (fun x => ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ x = y + z)

lemma mem_Dq_iff_exists_L (S : NS) {x : ℕ} :
    x ∈ S.Dq ↔ x ∈ Finset.Ico S.conductor (S.conductor + S.mult) ∧
      ∃ y ∈ S.L, ∃ z ∈ S.L, 0 < y ∧ 0 < z ∧ x = y + z := by
  constructor
  · intro hx
    have hx' := (S.mem_Dq).mp hx
    rcases hx' with ⟨hxS, hxlev, hxnonprim⟩
    have hI : x ∈ Finset.Ico S.conductor (S.conductor + S.mult) := by
      rw [← S.levelFinset_q_eq]
      exact (S.mem_levelFinset).mpr ⟨hxS, hxlev⟩
    have hxpos : 0 < x := by
      have hge : S.conductor ≤ x := (S.inLevel_q_iff).mp hxlev |>.1
      exact lt_of_lt_of_le S.conductor_pos hge
    have hex : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra hno
      apply hxnonprim
      rw [S.mem_primitives]
      unfold NS.IsPrimitive
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hy0 hz0 heq
      exact hno ⟨y, z, hy, hz, hy0, hz0, heq⟩
    rcases hex with ⟨y, z, hyS, hzS, hy0, hz0, hxyz⟩
    have hI' := Finset.mem_Ico.mp hI
    have hy_lt : y < S.conductor := by
      have hzge : S.mult ≤ z := S.mult_le hzS hz0
      omega
    have hz_lt : z < S.conductor := by
      have hyge : S.mult ≤ y := S.mult_le hyS hy0
      omega
    exact ⟨hI, y, (S.mem_L).mpr ⟨hyS, hy_lt⟩, z, (S.mem_L).mpr ⟨hzS, hz_lt⟩,
      hy0, hz0, hxyz⟩
  · rintro ⟨hI, y, hyL, z, hzL, hy0, hz0, rfl⟩
    rw [S.mem_Dq]
    have hyS := ((S.mem_L).mp hyL).1
    have hzS := ((S.mem_L).mp hzL).1
    have hI' := Finset.mem_Ico.mp hI
    refine ⟨S.add_mem hyS hzS, (S.inLevel_q_iff).mpr ⟨hI'.1, hI'.2⟩, ?_⟩
    intro hp
    have hp' := (S.mem_primitives).mp hp
    exact hp'.2.2 y z hyS hzS hy0 hz0 rfl

lemma dq_eq_LpairSums_card (S : NS) : S.dq = (LpairSums S).card := by
  classical
  unfold NS.dq
  congr 1
  ext x
  rw [mem_Dq_iff_exists_L]
  unfold LpairSums
  rw [Finset.mem_filter]

/-- A generic certificate lemma: if the explicit pair list produces exactly
`sumList`, then `LpairSums S = sumList.toFinset`. -/
lemma LpairSums_eq_sumList (S : NS) (Llist : List ℕ) (pairList : List (ℕ × ℕ))
    (sumList : List ℕ)
    (hL : S.L = Llist.toFinset)
    (hpairs : ∀ p ∈ pairList,
      p.1 ∈ Llist ∧ p.2 ∈ Llist ∧ 0 < p.1 ∧ 0 < p.2 ∧
        S.conductor ≤ p.1 + p.2 ∧ p.1 + p.2 < S.conductor + S.mult)
    (hsum_eq : pairList.map (fun p => p.1 + p.2) = sumList)
    (hcover : ∀ y ∈ Llist, ∀ z ∈ Llist, 0 < y → 0 < z →
      S.conductor ≤ y + z → y + z < S.conductor + S.mult → y + z ∈ sumList) :
    LpairSums S = sumList.toFinset := by
  classical
  ext x
  constructor
  · intro hx
    unfold LpairSums at hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hI, y, hyL, z, hzL, hy0, hz0, rfl⟩
    rw [hL, List.mem_toFinset] at hyL hzL
    rw [List.mem_toFinset]
    exact hcover y hyL z hzL hy0 hz0 (Finset.mem_Ico.mp hI).1 (Finset.mem_Ico.mp hI).2
  · intro hx
    rw [List.mem_toFinset] at hx
    have hmem : x ∈ pairList.map (fun p => p.1 + p.2) := by
      rw [hsum_eq]; exact hx
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    have hp' := hpairs p hp
    unfold LpairSums
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Ico.mpr ⟨hp'.2.2.2.2.1, hp'.2.2.2.2.2⟩, p.1, ?_, p.2, ?_,
      hp'.2.2.1, hp'.2.2.2.1, rfl⟩
    · rw [hL, List.mem_toFinset]; exact hp'.1
    · rw [hL, List.mem_toFinset]; exact hp'.2.1

/-! ## Witness 1: `S1 = ⟨26,34,47,72⟩` -/

def S1 : NS :=
  ofGenerators 26 (by norm_num) (by norm_num) [26, 34, 47, 72]
    (by decide) (by decide) 268 (by norm_num) (by norm_num)

lemma ht1 : IsAperyTable S1 (fun r => wS1.getD r 0) :=
  checkApery_sound 26 (by norm_num) (by norm_num) [26, 34, 47, 72]
    (by decide) (by decide) 268 (by norm_num) (by norm_num)
    wS1 repsS1 (by decide)

lemma S1_mult : S1.mult = 26 :=
  mult_ofGenerators 26 (by norm_num) (by norm_num) [26, 34, 47, 72]
    (by decide) (by decide) 268 (by norm_num) (by norm_num)

lemma S1_conductor : S1.conductor = 268 := by
  rw [conductor_eq_table_sup ht1, S1_mult]
  decide

lemma S1_q : S1.q = 11 := by
  unfold NS.q
  rw [S1_conductor, S1_mult]

lemma S1_rho : S1.rho = 18 := by
  unfold NS.rho
  rw [S1_q, S1_mult, S1_conductor]

lemma S1_Lcard : S1.L.card = 133 := by
  rw [L_card_eq_table ht1, S1_mult, S1_conductor]
  decide

lemma S1_Ares_two : Ares S1 2 = ({8, 21} : Finset ℕ) := by
  unfold Ares
  rw [S1_mult]
  have hfilter : (Finset.range 26).filter (fun i => ell S1 i = 2) =
      (Finset.range 26).filter (fun i => (wS1.getD i 0 + 18) / 26 = 2) := by
    apply Finset.filter_congr
    intro i hi
    have hi26 : i < 26 := Finset.mem_range.mp hi
    have him : i < S1.mult := by rw [S1_mult]; exact hi26
    unfold ell
    rw [wRes_eq_getD ht1 him, S1_rho, S1_mult]
  rw [hfilter]
  decide

lemma S1_sumset_two :
    sumsetMod 26 (Ares S1 2) (Ares S1 2) = ({3, 16} : Finset ℕ) := by
  rw [S1_Ares_two]
  decide

/-- **Proposition `prop:sumsetrefute`, first witness**:
the level-two exact residue set of `⟨26,34,47,72⟩` refutes the `m`-free
Cauchy–Davenport inequality on exact levels. -/
theorem prop_sumsetrefute_1 :
    S1.mult = 26 ∧ S1.conductor = 268 ∧ S1.q = 11 ∧ S1.rho = 18 ∧
    S1.L.card = 133 ∧
    Ares S1 2 = ({8, 21} : Finset ℕ) ∧
    sumsetMod S1.mult (Ares S1 2) (Ares S1 2) = ({3, 16} : Finset ℕ) ∧
    (sumsetMod S1.mult (Ares S1 2) (Ares S1 2)).card = 2 ∧
    2 < min 26 (2 + 2 - 1) := by
  refine ⟨S1_mult, S1_conductor, S1_q, S1_rho, S1_Lcard, S1_Ares_two, ?_, ?_, ?_⟩
  · rw [S1_mult, S1_sumset_two]
  · rw [S1_mult, S1_sumset_two]
    decide
  · decide

/-! ## Witness 2: `S2 = ⟨32,49,52,53⟩ ∪ [128,∞)` -/

def S2 : NS :=
  ofGenerators 32 (by norm_num) (by norm_num) [32, 49, 52, 53]
    (by decide) (by decide) 128 (by norm_num) (by norm_num)

lemma ht2 : IsAperyTable S2 (fun r => wS2.getD r 0) :=
  checkApery_sound 32 (by norm_num) (by norm_num) [32, 49, 52, 53]
    (by decide) (by decide) 128 (by norm_num) (by norm_num)
    wS2 repsS2 (by decide)

lemma S2_mult : S2.mult = 32 :=
  mult_ofGenerators 32 (by norm_num) (by norm_num) [32, 49, 52, 53]
    (by decide) (by decide) 128 (by norm_num) (by norm_num)

lemma S2_conductor : S2.conductor = 128 := by
  rw [conductor_eq_table_sup ht2, S2_mult]
  decide

lemma S2_q : S2.q = 4 := by
  unfold NS.q
  rw [S2_conductor, S2_mult]

lemma S2_rho : S2.rho = 0 := by
  unfold NS.rho
  rw [S2_q, S2_mult, S2_conductor]

lemma S2_Lcard : S2.L.card = 19 := by
  rw [L_card_eq_table ht2, S2_mult, S2_conductor]
  decide

lemma S2_L_eq_list : S2.L = List.toFinset LS2list := by
  classical
  have hsub : List.toFinset LS2list ⊆ S2.L := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [mem_L_iff_table ht2 x, S2_conductor, S2_mult]
    have hmemS : (fun r => wS2.getD r 0) (x % 32) ≤ x := by
      have hcheck : LS2list.all (fun x => decide (wS2.getD (x % 32) 0 ≤ x)) = true := by
        decide
      exact of_decide_eq_true (List.all_eq_true.mp hcheck x hx)
    have hlt : x < 128 := by
      have hcheck : LS2list.all (fun x => decide (x < 128)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hcheck x hx)
    exact ⟨hlt, hmemS⟩
  have hcardlist : (List.toFinset LS2list).card = 19 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [S2_Lcard, hcardlist])).symm

lemma S2_Lpair_eq : LpairSums S2 = List.toFinset sumListS2 := by
  apply LpairSums_eq_sumList S2 LS2list pairListS2 sumListS2 S2_L_eq_list
  · rw [S2_conductor, S2_mult]
    decide
  · decide
  · rw [S2_conductor, S2_mult]
    decide

lemma S2_dq : S2.dq = 20 := by
  rw [dq_eq_LpairSums_card, S2_Lpair_eq]
  decide

/-- **Proposition `prop:sumsetrefute`, second witness**: `d_4 = 20 > 19 = |L|`. -/
theorem prop_sumsetrefute_2 :
    S2.mult = 32 ∧ S2.conductor = 128 ∧ S2.q = 4 ∧ S2.rho = 0 ∧
    S2.L.card = 19 ∧ S2.dq = 20 ∧ S2.L.card < S2.dq := by
  refine ⟨S2_mult, S2_conductor, S2_q, S2_rho, S2_Lcard, S2_dq, ?_⟩
  rw [S2_Lcard, S2_dq]
  decide

/-! ## Witness 3: `S3 = ⟨405,481,482,486,506⟩ ∪ [1772,∞)` -/

def S3 : NS :=
  ofGenerators 405 (by norm_num) (by norm_num) [405, 481, 482, 486, 506]
    (by decide) (by decide) 1772 (by norm_num) (by norm_num)

lemma ht3 : IsAperyTable S3 (fun r => wS3.getD r 0) :=
  checkApery_sound 405 (by norm_num) (by norm_num) [405, 481, 482, 486, 506]
    (by decide) (by decide) 1772 (by norm_num) (by norm_num)
    wS3 repsS3 (by decide)

lemma S3_mult : S3.mult = 405 :=
  mult_ofGenerators 405 (by norm_num) (by norm_num) [405, 481, 482, 486, 506]
    (by decide) (by decide) 1772 (by norm_num) (by norm_num)

lemma S3_conductor : S3.conductor = 1772 := by
  rw [conductor_eq_table_sup ht3, S3_mult]
  decide

lemma S3_q : S3.q = 5 := by
  unfold NS.q
  rw [S3_conductor, S3_mult]

lemma S3_rho : S3.rho = 253 := by
  unfold NS.rho
  rw [S3_q, S3_mult, S3_conductor]

lemma S3_Lcard : S3.L.card = 61 := by
  rw [L_card_eq_table ht3, S3_mult, S3_conductor]
  decide

lemma S3_L_eq_list : S3.L = List.toFinset LS3list := by
  classical
  have hsub : List.toFinset LS3list ⊆ S3.L := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [mem_L_iff_table ht3 x, S3_conductor, S3_mult]
    have hmemS : (fun r => wS3.getD r 0) (x % 405) ≤ x := by
      have hcheck : LS3list.all (fun x => decide (wS3.getD (x % 405) 0 ≤ x)) = true := by
        decide
      exact of_decide_eq_true (List.all_eq_true.mp hcheck x hx)
    have hlt : x < 1772 := by
      have hcheck : LS3list.all (fun x => decide (x < 1772)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hcheck x hx)
    exact ⟨hlt, hmemS⟩
  have hcardlist : (List.toFinset LS3list).card = 61 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [S3_Lcard, hcardlist])).symm

lemma S3_Lpair_eq : LpairSums S3 = List.toFinset sumListS3 := by
  apply LpairSums_eq_sumList S3 LS3list pairListS3 sumListS3 S3_L_eq_list
  · rw [S3_conductor, S3_mult]
    decide
  · decide
  · rw [S3_conductor, S3_mult]
    decide

lemma S3_dq : S3.dq = 70 := by
  rw [dq_eq_LpairSums_card, S3_Lpair_eq]
  decide

/-- **Proposition `prop:sumsetrefute`, third witness**: `d_5 = 70 > 61 = |L|`. -/
theorem prop_sumsetrefute_3 :
    S3.mult = 405 ∧ S3.conductor = 1772 ∧ S3.q = 5 ∧ S3.rho = 253 ∧
    S3.L.card = 61 ∧ S3.dq = 70 ∧ S3.L.card < S3.dq := by
  refine ⟨S3_mult, S3_conductor, S3_q, S3_rho, S3_Lcard, S3_dq, ?_⟩
  rw [S3_Lcard, S3_dq]
  decide

/-- **Proposition `prop:sumsetrefute`** assembled from its three witnesses. -/
theorem prop_sumsetrefute :
    (S1.mult = 26 ∧ S1.conductor = 268 ∧ S1.q = 11 ∧ S1.rho = 18 ∧
      S1.L.card = 133 ∧
      Ares S1 2 = ({8, 21} : Finset ℕ) ∧
      sumsetMod S1.mult (Ares S1 2) (Ares S1 2) = ({3, 16} : Finset ℕ) ∧
      (sumsetMod S1.mult (Ares S1 2) (Ares S1 2)).card = 2 ∧
      2 < min 26 (2 + 2 - 1)) ∧
    (S2.mult = 32 ∧ S2.conductor = 128 ∧ S2.q = 4 ∧ S2.rho = 0 ∧
      S2.L.card = 19 ∧ S2.dq = 20 ∧ S2.L.card < S2.dq) ∧
    (S3.mult = 405 ∧ S3.conductor = 1772 ∧ S3.q = 5 ∧ S3.rho = 253 ∧
      S3.L.card = 61 ∧ S3.dq = 70 ∧ S3.L.card < S3.dq) :=
  ⟨prop_sumsetrefute_1, prop_sumsetrefute_2, prop_sumsetrefute_3⟩

end Sumsets
end NumericalSemigroup
