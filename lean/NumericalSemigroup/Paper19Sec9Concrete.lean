import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28Infra
import NumericalSemigroup.Paper15Additive
import NumericalSemigroup.Paper7Core
import NumericalSemigroup.Paper16Recalled
import NumericalSemigroup.Paper17M1
import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.BoundedWilf
import NumericalSemigroup.Paper31Core
import NumericalSemigroup.Paper15Core

/-!
# Paper 19, Section 9: the literal `B_3` counterexample `prop:refuteef`

We build the concrete numerical semigroup `S = <11,17,18> ∪ [44,∞)`, certify
its Apéry table and invariants by exact computation, and verify that
`A = {17,18}` is a `B_3` set modulo `11` while `W_0(S) = 3` and `W(S) = 21`.
-/

open scoped BigOperators
open Finset

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace NumericalSemigroup
namespace Paper19

open AperyCertificate
open M15

attribute [local instance] Classical.propDecidable

noncomputable section

/-- `A` is a `B_3` set in `Z/mZ`: the multiset sums of three elements of `A`
are pairwise distinct modulo `m`. -/
def IsB3Mod (m : ℕ) (A : Finset ℕ) : Prop :=
  Set.InjOn (fun z : Sym ℕ 3 => (Paper15.tripleSum z) % m) (A.sym 3 : Set (Sym ℕ 3))

/-- The concrete two-element set `A = {17,18}` of `prop:refuteef`. -/
def refuteefA : Finset ℕ := {17, 18}

def refuteefGens : List ℕ := [11, 17, 18]
def refuteefW : List ℕ := [0, 34, 35, 36, 48, 49, 17, 18, 52, 53, 54]
def refuteefReps : List (List ℕ) :=
  [[], [17, 17], [17, 18], [18, 18], [], [], [17], [18], [], [], []]
def refuteefL : List ℕ := [0, 11, 17, 18, 22, 28, 29, 33, 34, 35, 36, 39, 40]
def refuteefMask : ℕ := 35168558828748800

/-- The semigroup `S = <11,17,18> ∪ [44,∞)` of `prop:refuteef`. -/
def NSRefuteEF : NS :=
  ofGenerators 11 (by decide) (by decide) refuteefGens (by decide) (by decide)
    44 (by decide) (by decide)

lemma refuteef_ht : IsAperyTable NSRefuteEF (fun r => refuteefW.getD r 0) := by
  have hc : checkApery 11 refuteefGens 44 refuteefW refuteefReps = true := by decide
  exact checkApery_sound 11 (by decide) (by decide) refuteefGens (by decide) (by decide)
    44 (by decide) (by decide) refuteefW refuteefReps hc

lemma refuteef_mult : NSRefuteEF.mult = 11 :=
  mult_ofGenerators 11 (by decide) (by decide) refuteefGens (by decide) (by decide)
    44 (by decide) (by decide)

lemma refuteef_c : NSRefuteEF.conductor = 44 := by
  rw [conductor_eq_table_sup refuteef_ht, refuteef_mult]
  decide

lemma refuteef_q : NSRefuteEF.q = 4 := by
  rw [NS.q, refuteef_c, refuteef_mult]

lemma refuteef_rho : NSRefuteEF.rho = 0 := by
  rw [NS.rho, refuteef_q, refuteef_mult, refuteef_c]

lemma refuteef_Lcard : NSRefuteEF.L.card = 13 := by
  rw [L_card_eq_table refuteef_ht, refuteef_mult, refuteef_c]
  decide

lemma refuteef_Lsub : ∀ x ∈ refuteefL, x < 44 ∧ memWB refuteefW 11 x = true := by
  have h : refuteefL.all (fun x => decide (x < 44) && memWB refuteefW 11 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma refuteef_Llist : refuteefL.toFinset = NSRefuteEF.L := by
  apply L_eq_list_of_card refuteef_ht refuteef_mult refuteef_c refuteefL (by decide) refuteef_Lsub
  exact refuteef_Lcard.symm

lemma refuteef_mask_eq : refuteefMask = sumMaskBounded (44 + 11) refuteefL := by decide

lemma refuteef_n : NSRefuteEF.Pleft.card = 3 := by
  rw [Pleft_card_eq_bits refuteef_ht refuteef_mult refuteef_c refuteefL (by decide)
    refuteef_Lsub refuteef_Llist (by decide : 44 ≤ 44 + 11)]
  rw [← refuteef_mask_eq]
  decide

lemma refuteef_dq : NSRefuteEF.dq = 9 := by
  rw [dq_eq_mask_count refuteef_ht refuteef_mult refuteef_c refuteefL (by decide)
    refuteef_Lsub refuteef_Llist]
  rw [← refuteef_mask_eq]
  decide

lemma refuteef_pq : NSRefuteEF.p NSRefuteEF.q = 2 := by
  have h := NS.p_q_add_dq NSRefuteEF
  rw [refuteef_q] at h
  rw [refuteef_dq, refuteef_mult] at h
  rw [refuteef_q]
  omega

lemma refuteef_e : NSRefuteEF.embeddingDim = 5 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, refuteef_n, refuteef_pq]

lemma refuteef_W0 : NSRefuteEF.W0 = 3 := by
  unfold NS.W0
  rw [refuteef_n, refuteef_Lcard, refuteef_q, refuteef_dq, refuteef_rho]
  norm_num

lemma refuteef_W : NSRefuteEF.W = 21 := by
  rw [NS.wilf_eq_pq_add_W0, refuteef_pq, refuteef_Lcard, refuteef_q, refuteef_W0]
  norm_num

/-- `A = {17,18}` is a literal `B_3` set modulo `11`. -/
lemma refuteef_b3 : IsB3Mod 11 refuteefA := by
  unfold IsB3Mod
  apply Finset.injOn_of_card_image_eq
  decide

/-- The collision `3 * 17 ≡ 18 (mod 11)` showing `A ∪ 2A ∪ 3A` are not
pairwise distinct modulo `11`. -/
lemma refuteef_collision : (3 * 17) % 11 = 18 % 11 := by decide

/-- **Paper 19, `prop:refuteef`.** The literal `B_3` reading of Proposition 3.3
of Eliahou--Fromentin fails: `m = 11`, `A = {17,18}` are admissible, `A` is a
`B_3` set modulo `11`, but `W_0(S) = 3 ≠ -1` and `W(S) = 21`. -/
theorem prop_refuteef :
    IsB3Mod 11 refuteefA ∧
    NSRefuteEF.W0 = 3 ∧ NSRefuteEF.W = 21 ∧
    (3 * 17) % 11 = 18 % 11 :=
  ⟨refuteef_b3, refuteef_W0, refuteef_W, refuteef_collision⟩


/-! ## Section 10: the setup lemma `lem:negativesetup` -/

/-- The multiplicity is a primitive element. -/
lemma isPrimitive_mult (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hym := S.mult_le hy hypos
  have hzm := S.mult_le hz hzpos
  omega

/-- When `q ≥ 2`, the conductor is strictly larger than the multiplicity. -/
lemma mult_lt_conductor_of_two_le_q (S : NS) (hq : 2 ≤ S.q) : S.mult < S.conductor := by
  have hc := S.conductor_eq_q_mul_sub_rho
  have hadd := S.conductor_add_rho
  have hr := S.rho_lt_mult
  have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  omega

/-- At depth one the left primitive set is empty. -/
lemma Pleft_card_eq_zero_of_q_eq_one (S : NS) (hq : S.q = 1) :
    S.Pleft.card = 0 := by
  have hc_le : S.conductor ≤ S.mult := by
    have h := S.conductor_le_q_mul
    rw [hq] at h
    simpa using h
  have hc_eq : S.conductor = S.mult :=
    le_antisymm hc_le (S.mult_le S.conductor_mem S.conductor_pos)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [S.mem_Pleft] at hx
  have hp := (S.mem_primitives).mp hx.1
  have hxS := hp.1
  have hxpos := hp.2.1
  have hxlt := hx.2
  have hmle := S.mult_le hxS hxpos
  omega

/-- If `c = m`, the last level contains no non-primitive element, so `d_q = 0`. -/
lemma dq_eq_zero_of_conductor_eq_mult (S : NS) (hc : S.conductor = S.mult) :
    S.dq = 0 := by
  have hempty : S.Dq = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [S.mem_Dq] at hx
    obtain ⟨hxS, hlev, hnotprim⟩ := hx
    rw [S.inLevel_q_iff] at hlev
    have hprim : S.IsPrimitive x := by
      refine ⟨hxS, by omega, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hym := S.mult_le hy hypos
      have hzm := S.mult_le hz hzpos
      omega
    exact hnotprim ((S.mem_primitives).mpr hprim)
  unfold NS.dq
  rw [hempty]
  simp

/-- **Paper 19, `lem:negativesetup`.** If `W_0(S) < 0`, then `n(S) ≥ 3` and
`c(S) ≤ (3 g(S) - 1)/2` (in integral form `2 c ≤ 3 g - 1`). -/
theorem lem_negativesetup (S : NS) (hW : S.W0 < 0) :
    3 ≤ S.Pleft.card ∧ 2 * S.conductor ≤ 3 * S.genus - 1 := by
  have hn3 : 3 ≤ S.Pleft.card := by
    by_contra hlt
    have hle : S.Pleft.card ≤ 2 := by omega
    interval_cases hcard : S.Pleft.card
    · -- n = 0
      have hc_le : S.conductor ≤ S.mult := by
        by_contra hle'
        have hgt : S.mult < S.conductor := Nat.lt_of_not_ge hle'
        have hmP : S.mult ∈ S.Pleft := by
          rw [S.mem_Pleft]
          exact ⟨(S.mem_primitives).mpr (isPrimitive_mult S), hgt⟩
        have hne : S.Pleft.card ≠ 0 := Finset.card_ne_zero.mpr ⟨S.mult, hmP⟩
        exact hne hcard
      have hc_eq : S.conductor = S.mult :=
        le_antisymm hc_le (S.mult_le S.conductor_mem S.conductor_pos)
      have hq1 : S.q = 1 := by
        have hadd := S.conductor_add_rho
        rw [hc_eq] at hadd
        have hr := S.rho_lt_mult
        have hqpos := S.q_pos
        by_contra hne
        have hq2 : 2 ≤ S.q := by omega
        have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq2
        omega
      have hdq0 : S.dq = 0 := dq_eq_zero_of_conductor_eq_mult S hc_eq
      have hrho0 : S.rho = 0 := by
        have hadd := S.conductor_add_rho
        rw [hc_eq, hq1] at hadd
        omega
      have hW0 : S.W0 = 0 := by
        unfold NS.W0
        rw [hcard, hdq0, hrho0]
        norm_num
      omega
    · -- n = 1
      have hqpos := S.q_pos
      have hq2 : 2 ≤ S.q := by
        by_contra hqnot
        have hq1 : S.q = 1 := by omega
        have hzero := Pleft_card_eq_zero_of_q_eq_one S hq1
        omega
      have hm_lt_c : S.mult < S.conductor := mult_lt_conductor_of_two_le_q S hq2
      -- every element of `L` is divisible by the multiplicity
      have hLdvd : ∀ x ∈ S.L, S.mult ∣ x := by
        intro x hx
        by_contra hnd
        classical
        let P : ℕ → Prop := fun y => y ∈ S.L ∧ ¬ S.mult ∣ y
        have hex : ∃ y, P y := ⟨x, hx, hnd⟩
        let x0 := Nat.find hex
        have hx0 : P x0 := Nat.find_spec hex
        have hx0L : x0 ∈ S.L := hx0.1
        have hx0nd : ¬ S.mult ∣ x0 := hx0.2
        have hx0S : x0 ∈ S := (S.mem_L.mp hx0L).1
        have hx0lt : x0 < S.conductor := (S.mem_L.mp hx0L).2
        have hx0pos : 0 < x0 := by
          by_contra hz
          have hx0z : x0 = 0 := by omega
          exact hx0nd (by rw [hx0z]; exact dvd_zero _)
        have hmin : ∀ y, y < x0 → y ∈ S.L → S.mult ∣ y := by
          intro y hy hyL
          by_contra hynd
          exact Nat.find_min hex hy ⟨hyL, hynd⟩
        have hprim : S.IsPrimitive x0 := by
          refine ⟨hx0S, hx0pos, ?_⟩
          intro y z hy hz hypos hzpos heq
          have hyge := S.mult_le hy hypos
          have hzge := S.mult_le hz hzpos
          have hyx : y < x0 := by omega
          have hzx : z < x0 := by omega
          have hyL : y ∈ S.L := S.mem_L.mpr ⟨hy, by omega⟩
          have hzL : z ∈ S.L := S.mem_L.mpr ⟨hz, by omega⟩
          have hydvd := hmin y hyx hyL
          have hzdvd := hmin z hzx hzL
          have hsumdvd : S.mult ∣ y + z := dvd_add hydvd hzdvd
          exact hx0nd (by rw [heq]; exact hsumdvd)
        have hmP : S.mult ∈ S.Pleft := by
          rw [S.mem_Pleft]
          exact ⟨(S.mem_primitives).mpr (isPrimitive_mult S), hm_lt_c⟩
        have hx0P : x0 ∈ S.Pleft := by
          rw [S.mem_Pleft]
          exact ⟨(S.mem_primitives).mpr hprim, hx0lt⟩
        have hne : S.mult ≠ x0 := by
          intro heq
          apply hx0nd
          rw [heq]
        have h2 : 1 < S.Pleft.card :=
          Finset.one_lt_card.mpr ⟨S.mult, hmP, x0, hx0P, hne⟩
        omega
      -- hence `L` consists of the first `q` multiples of `m`
      have hLimg : S.L = (Finset.range S.q).image (fun k => S.mult * k) := by
        ext x
        constructor
        · intro hx
          rcases hLdvd x hx with ⟨k, hk⟩
          refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hk.symm⟩
          by_contra hkq
          have hqk : S.q ≤ k := by omega
          have hqm : S.q * S.mult ≤ k * S.mult := Nat.mul_le_mul_right S.mult hqk
          have hqm' : S.q * S.mult ≤ S.mult * k := by
            simpa [Nat.mul_comm] using hqm
          have hxc : S.mult * k < S.conductor := by
            rw [hk] at hx
            exact (S.mem_L.mp hx).2
          have hc_le := S.conductor_le_q_mul
          omega
        · rw [Finset.mem_image]
          rintro ⟨k, hk, rfl⟩
          have hkq : k < S.q := Finset.mem_range.mp hk
          refine S.mem_L.mpr ⟨?_, ?_⟩
          · simpa [Nat.mul_comm] using S.mul_mult_mem k
          · have hk_le : k ≤ S.q - 1 := by omega
            have hstep : S.mult * k ≤ S.mult * (S.q - 1) :=
              Nat.mul_le_mul_left S.mult hk_le
            have hlt : S.mult * (S.q - 1) < S.conductor := by
              have hc_eq := S.conductor_eq_q_mul_sub_rho
              have hr := S.rho_lt_mult
              have hq1 := S.q_pos
              have hsubm : (S.q - 1) * S.mult = S.q * S.mult - S.mult :=
                Nat.sub_one_mul S.q S.mult
              have hcomm : S.mult * (S.q - 1) = (S.q - 1) * S.mult :=
                Nat.mul_comm _ _
              have hqmge : S.mult ≤ S.q * S.mult := by
                have h := Nat.mul_le_mul_right S.mult hq1
                simpa using h
              have hrhole : S.rho ≤ S.q * S.mult := le_of_lt (lt_of_lt_of_le hr hqmge)
              omega
            omega
      have hLcard : S.L.card = S.q := by
        rw [hLimg, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Nat.mul_left_cancel S.mult_pos hab
      -- `d_q ≤ 1`: any two elements of `D_q` are multiples of `m` in `I_q`
      have hdq1 : S.dq ≤ 1 := by
        change S.Dq.card ≤ 1
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [S.mem_Dq] at hx hy
        obtain ⟨hxS, hxlev, hxnp⟩ := hx
        obtain ⟨hyS, hylev, hynp⟩ := hy
        rw [S.inLevel_q_iff] at hxlev hylev
        have hdecomp_aux : ∀ z, z ∈ S → 0 < z → z ∉ S.primitives →
            ∃ u v, u ∈ S ∧ v ∈ S ∧ 0 < u ∧ 0 < v ∧ z = u + v := by
          intro z hz hzpos hznp
          by_contra hno
          apply hznp
          apply (S.mem_primitives).mpr
          refine ⟨hz, hzpos, ?_⟩
          intro u v hu hv hupos hvpos heq
          exact hno ⟨u, v, hu, hv, hupos, hvpos, heq⟩
        have hxdiv : S.mult ∣ x := by
          by_contra hnd
          rcases hdecomp_aux x hxS (by omega) hxnp with ⟨u, v, hu, hv, hupos, hvpos, heq⟩
          have huge := S.mult_le hu hupos
          have hvge := S.mult_le hv hvpos
          have huL : u ∈ S.L := S.mem_L.mpr ⟨hu, by omega⟩
          have hvL : v ∈ S.L := S.mem_L.mpr ⟨hv, by omega⟩
          have hsumdvd : S.mult ∣ u + v := dvd_add (hLdvd u huL) (hLdvd v hvL)
          exact hnd (by rw [heq]; exact hsumdvd)
        have hydiv : S.mult ∣ y := by
          by_contra hnd
          rcases hdecomp_aux y hyS (by omega) hynp with ⟨u, v, hu, hv, hupos, hvpos, heq⟩
          have huge := S.mult_le hu hupos
          have hvge := S.mult_le hv hvpos
          have huL : u ∈ S.L := S.mem_L.mpr ⟨hu, by omega⟩
          have hvL : v ∈ S.L := S.mem_L.mpr ⟨hv, by omega⟩
          have hsumdvd : S.mult ∣ u + v := dvd_add (hLdvd u huL) (hLdvd v hvL)
          exact hnd (by rw [heq]; exact hsumdvd)
        by_cases hxy : x = y
        · exact hxy
        · exfalso
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · have hsubdvd : S.mult ∣ y - x := Nat.dvd_sub hydiv hxdiv
            have hsubpos : 0 < y - x := Nat.sub_pos_of_lt hlt
            have hmle : S.mult ≤ y - x := by
              rcases hsubdvd with ⟨k, hk⟩
              have hkpos : 0 < k := by
                by_contra hk0
                have hkz : k = 0 := by omega
                rw [hkz, Nat.mul_zero] at hk
                omega
              calc S.mult = S.mult * 1 := (Nat.mul_one _).symm
                _ ≤ S.mult * k := Nat.mul_le_mul_left S.mult hkpos
                _ = y - x := hk.symm
            omega
          · have hsubdvd : S.mult ∣ x - y := Nat.dvd_sub hxdiv hydiv
            have hsubpos : 0 < x - y := Nat.sub_pos_of_lt hgt
            have hmle : S.mult ≤ x - y := by
              rcases hsubdvd with ⟨k, hk⟩
              have hkpos : 0 < k := by
                by_contra hk0
                have hkz : k = 0 := by omega
                rw [hkz, Nat.mul_zero] at hk
                omega
              calc S.mult = S.mult * 1 := (Nat.mul_one _).symm
                _ ≤ S.mult * k := Nat.mul_le_mul_left S.mult hkpos
                _ = x - y := hk.symm
            omega
      -- Conclude `W_0 ≥ 0` when `n = 1`
      have hW0nonneg : 0 ≤ S.W0 := by
        have hW0eq : S.W0 = (S.q : ℤ) * (1 - (S.dq : ℤ)) + (S.rho : ℤ) := by
          unfold NS.W0
          rw [hcard, hLcard]
          push_cast
          ring
        have hdqZ : (S.dq : ℤ) ≤ 1 := by exact_mod_cast hdq1
        have hqZ : (0 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast Nat.zero_le S.q
        have hrhoZ : (0 : ℤ) ≤ (S.rho : ℤ) := by exact_mod_cast Nat.zero_le S.rho
        have hmulnonneg : 0 ≤ (S.q : ℤ) * (1 - (S.dq : ℤ)) :=
          mul_nonneg hqZ (by omega)
        omega
      omega
    · -- n = 2
      have hq2 : 2 ≤ S.q := by
        by_contra hqnot
        have hqpos := S.q_pos
        have hq1 : S.q = 1 := by omega
        have hzero := Pleft_card_eq_zero_of_q_eq_one S hq1
        omega
      have hnonneg := Paper16.prop_n2W0 S hq2 hcard
      omega
  -- Now `n ≥ 3`.
  have hdq_le_m : S.dq ≤ S.mult := by
    change S.Dq.card ≤ S.mult
    calc S.Dq.card ≤ (S.levelFinset S.q).card := by
          apply Finset.card_le_card
          intro x hx
          rw [S.mem_Dq] at hx
          exact (S.mem_levelFinset).mpr ⟨hx.1, hx.2.1⟩
      _ = S.mult := S.levelFinset_q_card
  have hBound : (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) ≤ S.W0 := by
    unfold NS.W0
    have hqm : (S.q : ℤ) * (S.mult : ℤ) = (S.conductor : ℤ) + (S.rho : ℤ) := by
      exact_mod_cast (S.conductor_add_rho).symm
    have hdqZ : (S.dq : ℤ) ≤ (S.mult : ℤ) := by exact_mod_cast hdq_le_m
    have hqZ : (0 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast Nat.zero_le S.q
    have hmul : (S.q : ℤ) * (S.dq : ℤ) ≤ (S.q : ℤ) * (S.mult : ℤ) :=
      mul_le_mul_of_nonneg_left hdqZ hqZ
    linarith
  have hltZ : (S.Pleft.card : ℤ) * (S.L.card : ℤ) < (S.conductor : ℤ) := by
    linarith
  have hltNat : S.Pleft.card * S.L.card < S.conductor := by exact_mod_cast hltZ
  have h3L : 3 * S.L.card ≤ S.Pleft.card * S.L.card :=
    Nat.mul_le_mul_right S.L.card hn3
  have hcg : 3 * S.L.card < S.conductor := lt_of_le_of_lt h3L hltNat
  have hgenus : S.genus = S.conductor - S.L.card :=
    AperyCertificate.genus_eq_conductor_sub_L S
  have hL_le_c : S.L.card ≤ S.conductor := by
    calc S.L.card ≤ (Finset.range S.conductor).card := by
          apply Finset.card_le_card
          intro x hx
          exact Finset.mem_range.mpr (S.mem_L.mp hx).2
      _ = S.conductor := Finset.card_range _
  constructor
  · exact hn3
  · omega


/-! ## Section 11: Hilbert function of the Apéry algebra, genus and socle bounds -/

/-- `ord(x)`: the maximal length of a factorization of `x` into primitive
elements (`Paper17M1.m1Ord`). -/
noncomputable abbrev ord (S : NS) (x : ℕ) : ℕ := Paper17M1.m1Ord S x

/-- `H_k = #{x ∈ Ap(S,m) : ord(x) = k}`. -/
noncomputable def H (S : NS) (k : ℕ) : ℕ :=
  (S.apery.filter (fun x => ord S x = k)).card

/-- `s := max {k : H_k > 0}`, realized as the maximum order on the Apéry set. -/
noncomputable def ordMax (S : NS) : ℕ :=
  (S.apery.image (fun x => ord S x)).max' (by
    rcases S.apery_nonempty with ⟨x, hx⟩
    exact ⟨ord S x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)

lemma ord_le_ordMax (S : NS) {x : ℕ} (hx : x ∈ S.apery) : ord S x ≤ ordMax S := by
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma H_ordMax_pos (S : NS) : 0 < H S (ordMax S) := by
  unfold H
  apply Finset.card_pos.mpr
  have hne : (S.apery.image (fun x => ord S x)).Nonempty := by
    rcases S.apery_nonempty with ⟨x, hx⟩
    exact ⟨ord S x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hmem := Finset.max'_mem (S.apery.image (fun x => ord S x)) hne
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hord⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, hord⟩⟩

lemma H_eq_zero_of_gt {S : NS} {k : ℕ} (hk : ordMax S < k) : H S k = 0 := by
  unfold H
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [Finset.mem_filter] at hx
  have hle := ord_le_ordMax S hx.1
  omega

/-- The fibers of `ord` partition the Apéry set, so `∑_k H_k = m`. -/
lemma sum_H (S : NS) :
    ∑ k ∈ Finset.range (ordMax S + 1), H S k = S.mult := by
  rw [← S.apery_card]
  unfold H
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
    have := ord_le_ordMax S hx
    omega))

/-- There is a primitive factorization list of every exact-sumset member. -/
lemma exists_list_of_mem_sumExact {A : Finset ℕ} :
    ∀ {j x : ℕ}, x ∈ Section5.sumExact A j →
      ∃ l : List ℕ, (∀ a ∈ l, a ∈ A) ∧ l.length = j ∧ l.sum = x
  | 0, x, hx => by
      rw [Section5.mem_sumExact_zero] at hx
      exact ⟨[], by simp, rfl, hx.symm⟩
  | j + 1, x, hx => by
      rw [Section5.mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      rcases exists_list_of_mem_sumExact hy with ⟨l, hl, hlen, hsum⟩
      refine ⟨a :: l, ?_, by simp [hlen], by simp [hsum, Nat.add_comm]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hl b hb'

lemma list_sum_mem_NS (S : NS) {l : List ℕ} (hl : ∀ a ∈ l, a ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => simpa using S.zero_mem
  | cons a t ih =>
      rw [List.sum_cons]
      exact S.add_mem (hl a (by simp)) (ih (fun b hb => hl b (by simp [hb])))

lemma H_zero (S : NS) : H S 0 = 1 := by
  unfold H
  have hset : S.apery.filter (fun x => ord S x = 0) = {0} := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      have hxS := (S.mem_apery.mp hx.1).1
      have hfac := Paper17M1.m1Ord_spec hxS
      change Paper17M1.m1HasFactorization S x (ord S x) at hfac
      rw [hx.2] at hfac
      have hx0 : x = 0 := Section5.mem_sumExact_zero.mp hfac
      simp [hx0]
    · intro hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [Finset.mem_filter]
      exact ⟨(S.mem_apery).mpr S.isApery_zero, Paper17M1.m1Ord_zero S⟩
  rw [hset]
  simp

lemma H_one (S : NS) : H S 1 = S.embeddingDim - 1 := by
  unfold H NS.embeddingDim
  have hset : S.apery.filter (fun x => ord S x = 1) =
      S.primitives.erase S.mult := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      have hxS := (S.mem_apery.mp hx.1).1
      have hxprim : x ∈ S.primitives :=
        (Paper17M1.m1Ord_eq_one_iff hxS).mp hx.2
      rw [Finset.mem_erase]
      refine ⟨?_, hxprim⟩
      intro hxeq
      subst hxeq
      have hno : ¬ S.IsApery S.mult := by
        intro hap
        rcases hap.2 with hlt | hnot
        · omega
        · apply hnot
          rw [Nat.sub_self]
          exact S.zero_mem
      exact hno ((S.mem_apery).mp hx.1)
    · intro hx
      rw [Finset.mem_erase] at hx
      obtain ⟨hne, hprim⟩ := hx
      have hp := (S.mem_primitives).mp hprim
      have hxS := hp.1
      have hxpos := hp.2.1
      have hmle := S.mult_le hxS hxpos
      have hap : S.IsApery x := by
        refine ⟨hxS, Or.inr ?_⟩
        intro hsub
        have hxgt : S.mult < x := by
          by_contra hnot
          have hxeq : x = S.mult := by omega
          exact hne hxeq
        have hsubpos : 0 < x - S.mult := by omega
        exact hp.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hsubpos
          (Nat.add_sub_cancel' hmle).symm
      have hord : ord S x = 1 := (Paper17M1.m1Ord_eq_one_iff hxS).mpr hprim
      exact Finset.mem_filter.mpr ⟨(S.mem_apery).mpr hap, hord⟩
  rw [hset, Finset.card_erase_of_mem ((S.mem_primitives).mpr (isPrimitive_mult S))]

/-- The capacity `C(e+k-2,k)` for the number of multisets of `k` primitives
different from `m`. -/
def cap (e k : ℕ) : ℕ := Nat.choose (e + k - 2) k

lemma cap_eq (e k : ℕ) (he : 2 ≤ e) :
    cap e k = Nat.choose (k + (e - 2)) k := by
  unfold cap
  congr 1
  omega

/-- `H_k` is bounded by the number of multisets of `k` primitives from
`P \ {m}`. -/
lemma H_le_cap (S : NS) (k : ℕ) : H S k ≤ cap S.embeddingDim k := by
  have he : 2 ≤ S.embeddingDim := BoundedWilf.two_le_embeddingDim S
  by_cases hk0 : k = 0
  · subst hk0
    rw [H_zero]
    unfold cap
    have harg : S.embeddingDim + 0 - 2 = S.embeddingDim - 2 := by omega
    rw [harg, Nat.choose_zero_right]
  · have hkpos : 1 ≤ k := by omega
    classical
    let B : Finset ℕ := S.primitives.erase S.mult
    have hBcard : B.card = S.embeddingDim - 1 := by
      unfold B NS.embeddingDim
      rw [Finset.card_erase_of_mem ((S.mem_primitives).mpr (isPrimitive_mult S))]
    have hex : ∀ x ∈ S.apery.filter (fun x => ord S x = k),
        ∃ l : List ℕ, (∀ a ∈ l, a ∈ B) ∧ l.length = k ∧ l.sum = x := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxS := (S.mem_apery.mp hx.1).1
      have hfac := Paper17M1.m1Ord_spec hxS
      change Paper17M1.m1HasFactorization S x (ord S x) at hfac
      rw [hx.2] at hfac
      rcases exists_list_of_mem_sumExact hfac with ⟨l, hl, hlen, hsum⟩
      refine ⟨l, ?_, hlen, hsum⟩
      intro a ha
      rw [Finset.mem_erase]
      refine ⟨?_, hl a ha⟩
      intro ham
      subst ham
      have hmem : S.mult ∈ l := ha
      rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl_eq⟩
      have hrestS : (l1 ++ l2).sum ∈ S := by
        apply list_sum_mem_NS
        intro b hb
        rw [List.mem_append] at hb
        rcases hb with hb | hb
        · exact ((S.mem_primitives).mp (hl b (by rw [hl_eq]; simp [hb]))).1
        · exact ((S.mem_primitives).mp (hl b (by rw [hl_eq]; simp [hb]))).1
      have hxsub : x - S.mult ∈ S := by
        have hsuml : x = l.sum := hsum.symm
        have hsumsplit : l.sum = l1.sum + (S.mult + l2.sum) := by
          rw [hl_eq, List.sum_append, List.sum_cons]
        have hcancel : l1.sum + (S.mult + l2.sum) - S.mult = l1.sum + l2.sum := by
          omega
        rw [hsuml, hsumsplit, hcancel]
        simpa [List.sum_append] using hrestS
      have hap := S.mem_apery.mp hx.1
      have hxpos : 0 < x := by
        by_contra hz
        have hx0 : x = 0 := by omega
        have hord0 : ord S 0 = 0 := Paper17M1.m1Ord_zero S
        rw [hx0, hord0] at hx
        omega
      rcases hap.2 with hlt | hnot
      · have hmle := S.mult_le hap.1 hxpos
        omega
      · exact hnot hxsub
    have hne_sym : Nonempty (Sym ℕ k) :=
      ⟨Sym.mk (↑(List.replicate k 0) : Multiset ℕ) (by
        rw [Multiset.coe_card]
        simp)⟩
    let f : ℕ → Sym ℕ k := fun x =>
      if hx : x ∈ S.apery.filter (fun x => ord S x = k) then
        let l := Classical.choose (hex x hx)
        Sym.mk (↑l : Multiset ℕ) (by
          rw [Multiset.coe_card]
          exact (Classical.choose_spec (hex x hx)).2.1)
      else Classical.choice hne_sym
    have hmaps : Set.MapsTo f
        ↑(S.apery.filter (fun x => ord S x = k)) ↑(B.sym k) := by
      intro x hx
      have hx' : x ∈ S.apery.filter (fun x => ord S x = k) := hx
      simp only [f]
      rw [dif_pos hx']
      rw [Finset.mem_coe, Finset.mem_sym_iff]
      intro a ha
      exact (Classical.choose_spec (hex x hx')).1 a ha
    have hinj : Set.InjOn f ↑(S.apery.filter (fun x => ord S x = k)) := by
      intro x hx y hy hxy
      have hx' : x ∈ S.apery.filter (fun x => ord S x = k) := hx
      have hy' : y ∈ S.apery.filter (fun x => ord S x = k) := hy
      simp only [f] at hxy
      rw [dif_pos hx', dif_pos hy'] at hxy
      have hcoeeq : (↑(Classical.choose (hex x hx')) : Multiset ℕ) =
          (↑(Classical.choose (hex y hy')) : Multiset ℕ) := congrArg Subtype.val hxy
      have hxsum := (Classical.choose_spec (hex x hx')).2.2
      have hysum := (Classical.choose_spec (hex y hy')).2.2
      have hsum_eq : (↑(Classical.choose (hex x hx')) : Multiset ℕ).sum =
          (↑(Classical.choose (hex y hy')) : Multiset ℕ).sum := by rw [hcoeeq]
      rw [Multiset.sum_coe, Multiset.sum_coe, hxsum, hysum] at hsum_eq
      exact hsum_eq
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Paper15.card_sym_finset] at hle
    have harg : B.card + k - 1 = S.embeddingDim + k - 2 := by
      rw [hBcard]; omega
    rw [harg] at hle
    unfold H cap
    exact hle

/-- The genus is the sum of the Apéry exponents `⌊x/m⌋`. -/
lemma genus_eq_sum_apery_div (S : NS) :
    S.genus = ∑ x ∈ S.apery, x / S.mult := by
  rw [Paper17M1.m1_genus_eq_sum_nonzero_aperyExponents]
  rw [AperyCertificate.sum_apery_eq_sum_range (Paper17M1.m1IsAperyTable S)
    (fun x => x / S.mult)]
  simp only [Paper17M1.m1AperyExponent]
  have h0 : Paper17M1.m1AperyTable S 0 / S.mult = 0 := by
    rw [Paper17M1.m1AperyTable_zero]
    simp
  rw [← Finset.sum_erase_add (s := Finset.range S.mult)
    (f := fun r => Paper17M1.m1AperyTable S r / S.mult)
    (Finset.mem_range.mpr S.mult_pos)]
  simp [h0]

/-- The genus sum dominates the sum of the Apéry orders. -/
lemma sum_ord_le_genus (S : NS) :
    ∑ x ∈ S.apery, ord S x ≤ S.genus := by
  rw [genus_eq_sum_apery_div]
  apply Finset.sum_le_sum
  intro x hx
  have hxS := (S.mem_apery.mp hx).1
  have hle := Paper17M1.m1Ord_mul_mult_le (S := S) hxS
  exact (Nat.le_div_iff_mul_le S.mult_pos).2 (by simpa [ord] using hle)

/-- The weighted order sum equals `∑ k H_k`. -/
lemma sum_ord_eq_sum_H (S : NS) :
    ∑ x ∈ S.apery, ord S x =
      ∑ k ∈ Finset.range (ordMax S + 1), k * H S k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S.apery)
    (t := Finset.range (ordMax S + 1)) (g := fun x => ord S x)
    (f := fun x => ord S x) ?_]
  · apply Finset.sum_congr rfl
    intro k hk
    have hsum_const : ∑ x ∈ S.apery.filter (fun x => ord S x = k), ord S x =
        ∑ x ∈ S.apery.filter (fun x => ord S x = k), k := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    rw [hsum_const, Finset.sum_const, smul_eq_mul]
    unfold H
    rw [Nat.mul_comm]
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      have := ord_le_ordMax S hx
      omega))

/-- Every numerical semigroup has multiplicity at least two. -/
lemma two_le_mult (S : NS) : 2 ≤ S.mult := by
  have hpos := S.mult_pos
  by_contra h
  have h1 : S.mult = 1 := by omega
  rcases S.exists_gap with ⟨g, hg⟩
  apply hg
  have := S.mul_mult_mem g
  simpa [h1] using this

/-- **Paper 19, `cor:genuslinear`.** Every numerical semigroup satisfies
`g(S) ≥ 2m - e - 1`. -/
theorem cor_genuslinear (S : NS) :
    2 * S.mult - S.embeddingDim - 1 ≤ S.genus := by
  have h1 : ∑ x ∈ S.apery, ord S x ≤ S.genus := sum_ord_le_genus S
  rw [sum_ord_eq_sum_H] at h1
  have he : 2 ≤ S.embeddingDim := BoundedWilf.two_le_embeddingDim S
  have hK1 : 1 ≤ ordMax S := by
    have hsum := sum_H S
    have hmult2 : 2 ≤ S.mult := two_le_mult S
    by_contra hlt
    have hk0 : ordMax S = 0 := by omega
    rw [hk0] at hsum
    have hsum0 : H S 0 = S.mult := by simpa using hsum
    rw [H_zero] at hsum0
    omega
  let K := ordMax S
  have hsum : ∑ k ∈ Finset.range (K + 1), H S k = S.mult := by
    simpa [K] using sum_H S
  have hH0 := H_zero S
  have hH1 := H_one S
  have hlen : K + 1 = 2 + (K - 1) := by omega
  have hsum_split : ∑ k ∈ Finset.range (K + 1), H S k =
      (∑ k ∈ Finset.range 2, H S k) +
        ∑ x ∈ Finset.range (K - 1), H S (2 + x) := by
    rw [hlen, Finset.sum_range_add]
  have hfirstH : ∑ k ∈ Finset.range 2, H S k = S.embeddingDim := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hH0, hH1]
    omega
  have htailH : (∑ x ∈ Finset.range (K - 1), H S (2 + x)) =
      S.mult - S.embeddingDim := by
    rw [hfirstH] at hsum_split
    omega
  have he_le_m : S.embeddingDim ≤ S.mult := by omega
  have hweight_split : ∑ k ∈ Finset.range (K + 1), k * H S k =
      (∑ k ∈ Finset.range 2, k * H S k) +
        ∑ x ∈ Finset.range (K - 1), (2 + x) * H S (2 + x) := by
    rw [hlen, Finset.sum_range_add]
  have hfirstW : ∑ k ∈ Finset.range 2, k * H S k = S.embeddingDim - 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hH0, hH1]
    simp
  have htail_le : ∑ x ∈ Finset.range (K - 1), 2 * H S (2 + x) ≤
      ∑ x ∈ Finset.range (K - 1), (2 + x) * H S (2 + x) := by
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.mul_le_mul_right _ (by omega)
  have hweighted : 2 * S.mult - S.embeddingDim - 1 ≤
      ∑ k ∈ Finset.range (K + 1), k * H S k := by
    rw [hweight_split, hfirstW]
    have htail2 : ∑ x ∈ Finset.range (K - 1), 2 * H S (2 + x) =
        2 * ∑ x ∈ Finset.range (K - 1), H S (2 + x) := by
      rw [Finset.mul_sum]
    rw [htailH] at htail2
    have key : 2 * (S.mult - S.embeddingDim) ≤
        ∑ x ∈ Finset.range (K - 1), (2 + x) * H S (2 + x) := by
      rw [← htail2]
      exact htail_le
    omega
  have h1K : ∑ k ∈ Finset.range (K + 1), k * H S k ≤ S.genus := by
    simpa [K] using h1
  omega


end

end Paper19
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper19.prop_refuteef
#print axioms NumericalSemigroup.Paper19.lem_negativesetup
#print axioms NumericalSemigroup.Paper19.cor_genuslinear
