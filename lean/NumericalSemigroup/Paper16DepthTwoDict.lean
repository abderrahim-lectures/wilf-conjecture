import NumericalSemigroup.Paper16DepthTwoLabels

/-!
# Paper 16: the complete depth-two dictionary

This file proves the remaining semantic content of `thm:depth2dict`: the forward
extraction of `(N, rho, U)` and the Kunz vector from an arbitrary depth-two
semigroup `NS`, and the converse that every admissible subset `U` constructs a
depth-two semigroup with the stated parameters.  All statements concern actual
`NumericalSemigroup.NS` values, not only Kunz-list predicates.
-/

open NumericalSemigroup
open scoped BigOperators
open Finset
open _root_.Paper16
namespace NumericalSemigroup.Paper16
noncomputable section

lemma kunzCoord_le_q_general (S : NS) (r : Fin S.mult) : S.kunzCoord r ≤ S.q := by
  by_contra hnot
  have hk : S.q + 1 ≤ S.kunzCoord r := by omega
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  have hmem : S.aperyRep r ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
  have hle : S.aperyRep r ≤ S.apery.max' S.apery_nonempty :=
    Finset.le_max' S.apery (S.aperyRep r) hmem
  rw [S.apery_max] at hle
  have hmul : S.mult * (S.q + 1) ≤ S.mult * S.kunzCoord r :=
    Nat.mul_le_mul_left S.mult hk
  have hrep' : S.mult * S.kunzCoord r ≤ S.aperyRep r := by
    rw [hrep]; omega
  have hsum := S.conductor_add_rho
  have hcon : S.conductor = S.frob + 1 := rfl
  have hqmul : S.q * S.mult = S.frob + 1 + S.rho := by
    rw [← hsum, hcon]
  have hlt : S.frob + S.mult < S.mult * (S.q + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm S.mult S.q, hqmul]; omega
  omega

end
end NumericalSemigroup.Paper16
namespace NumericalSemigroup.Paper16
noncomputable section

lemma rho_le_mult_sub_two_of_q_eq_two (S : NS) (hq : S.q = 2) : S.rho ≤ S.mult - 2 := by
  have hrho_lt := S.rho_lt_mult
  have hcon := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hcon
  have hm2 := S.mult_ge_two
  by_contra hnot
  have hrho_eq : S.rho = S.mult - 1 := by omega
  have hc_eq : S.conductor = S.mult + 1 := by omega
  have hF : S.frob = S.mult := by
    have hc : S.conductor = S.frob + 1 := rfl
    omega
  exact S.frob_not_mem (by rw [hF]; exact S.mult_mem)

lemma apery_max_eq_q_two (S : NS) (hq : S.q = 2) :
    S.apery.max' S.apery_nonempty = 2 * S.mult + (S.mult - S.rho - 1) := by
  rw [S.apery_max]
  have hrho_le := rho_le_mult_sub_two_of_q_eq_two S hq
  have hcon := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hcon
  have hc : S.conductor = S.frob + 1 := rfl
  omega

end
end NumericalSemigroup.Paper16
namespace NumericalSemigroup.Paper16
noncomputable section

lemma kunzCoord_N_eq_two (S : NS) (hq : S.q = 2) :
    S.kunzCoord ⟨S.mult - S.rho - 1, by
      have hr := rho_le_mult_sub_two_of_q_eq_two S hq
      have hm2 := S.mult_ge_two
      omega⟩ = 2 := by
  set N := S.mult - S.rho - 1
  have hNlt : N < S.mult := by
    have hr := rho_le_mult_sub_two_of_q_eq_two S hq
    have hm2 := S.mult_ge_two
    omega
  let r : Fin S.mult := ⟨N, hNlt⟩
  have hmax := apery_max_eq_q_two S hq
  have hwm0 := Finset.max'_mem S.apery S.apery_nonempty
  have hwm : 2 * S.mult + N ∈ S.apery := by
    simpa [hmax, N] using hwm0
  have hmod : (2 * S.mult + N) % S.mult = N := by
    rw [show 2 * S.mult + N = N + 2 * S.mult by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hNlt
  have hidx : (⟨(2 * S.mult + N) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) = r := by
    apply Fin.ext
    exact hmod
  have huniq : 2 * S.mult + N = S.aperyRep r := by
    have h := S.eq_aperyRep_of_mem_apery hwm
    rwa [hidx] at h
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  have heq : N + 2 * S.mult = N + S.mult * S.kunzCoord r := by
    rw [show N + 2 * S.mult = 2 * S.mult + N by omega]
    exact huniq.trans hrep
  have heq2 : 2 * S.mult = S.mult * S.kunzCoord r := Nat.add_left_cancel heq
  have h2 : S.mult * 2 = S.mult * S.kunzCoord r := by
    rw [Nat.mul_comm S.mult 2]; exact heq2
  exact (Nat.eq_of_mul_eq_mul_left S.mult_pos h2).symm

end
end NumericalSemigroup.Paper16
namespace NumericalSemigroup.Paper16
noncomputable section

lemma kunzCoord_eq_one_of_gt_N (S : NS) (hq : S.q = 2)
    (i : ℕ) (hi : i < S.mult) (hgt : S.mult - S.rho - 1 < i) :
    S.kunzCoord ⟨i, hi⟩ = 1 := by
  let r : Fin S.mult := ⟨i, hi⟩
  have hk_le : S.kunzCoord r ≤ 2 := by
    have h := kunzCoord_le_q_general S r
    omega
  have hk_pos : 0 < S.kunzCoord r := by
    apply S.kunzCoord_pos_of_pos_residue r
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  have hmem : S.aperyRep r ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
  have hmaxle : S.aperyRep r ≤ S.apery.max' S.apery_nonempty :=
    Finset.le_max' S.apery (S.aperyRep r) hmem
  rw [apery_max_eq_q_two S hq] at hmaxle
  have hknot2 : S.kunzCoord r ≠ 2 := by
    intro hk2
    rw [hk2] at hrep
    have hmul2 : S.mult * 2 = 2 * S.mult := Nat.mul_comm _ _
    rw [hmul2] at hrep
    have hrep2 : S.aperyRep r = i + 2 * S.mult := by
      simpa [r] using hrep
    omega
  change S.kunzCoord r = 1
  omega

def depthTwoU (S : NS) : Finset ℕ :=
  (Finset.Icc 1 (S.mult - S.rho - 2)).filter
    (fun i => if h : i < S.mult then S.kunzCoord ⟨i, h⟩ = 1 else False)

lemma kunzCoord_eq_depthTwoX (S : NS) (hq : S.q = 2) (r : Fin S.mult) :
    S.kunzCoord r = depthTwoX (S.mult - S.rho - 1) (depthTwoU S) r.1 := by
  set N := S.mult - S.rho - 1
  set U := depthTwoU S
  rw [depthTwoX]
  by_cases h0 : r.1 = 0
  · rw [if_pos h0]
    have hr : r = ⟨0, S.mult_pos⟩ := Fin.ext h0
    rw [hr, S.kunzCoord_zero]
  rw [if_neg h0]
  have hi_pos : 0 < r.1 := Nat.pos_of_ne_zero h0
  have hk_le : S.kunzCoord r ≤ 2 := by
    have h := kunzCoord_le_q_general S r
    omega
  have hk_pos : 0 < S.kunzCoord r := S.kunzCoord_pos_of_pos_residue r hi_pos
  by_cases hEqN : r.1 = N
  · have hrEq : r = ⟨N, by
        have hr := rho_le_mult_sub_two_of_q_eq_two S hq
        have hm2 := S.mult_ge_two
        omega⟩ := Fin.ext hEqN
    have hk : S.kunzCoord r = 2 := by
      rw [hrEq]
      exact kunzCoord_N_eq_two S hq
    have hnotU : r.1 ∉ U := by
      unfold U depthTwoU
      rw [Finset.mem_filter, Finset.mem_Icc]
      intro h
      have hr := rho_le_mult_sub_two_of_q_eq_two S hq
      have hm2 := S.mult_ge_two
      omega
    rw [if_neg (by rintro (h | h); exact hnotU h; omega)]
    exact hk
  by_cases hgt : N < r.1
  · have hk : S.kunzCoord r = 1 := by
      exact kunzCoord_eq_one_of_gt_N S hq r.1 r.2 (by simpa [N] using hgt)
    rw [if_pos (Or.inr hgt)]
    exact hk
  · have hlt : r.1 < N := by omega
    have hmemU : r.1 ∈ U ↔ S.kunzCoord r = 1 := by
      unfold U depthTwoU
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, hk1⟩
        rw [dif_pos r.2] at hk1
        have hfin : (⟨r.1, r.2⟩ : Fin S.mult) = r := Fin.ext rfl
        simpa [hfin] using hk1
      · intro hk1
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [dif_pos r.2]
        have hfin : (⟨r.1, r.2⟩ : Fin S.mult) = r := Fin.ext rfl
        simpa [hfin] using hk1
    by_cases hinU : r.1 ∈ U
    · have hk : S.kunzCoord r = 1 := hmemU.mp hinU
      rw [if_pos (Or.inl hinU)]
      exact hk
    · have hkne : S.kunzCoord r ≠ 1 := fun hk => hinU (hmemU.mpr hk)
      have hk : S.kunzCoord r = 2 := by omega
      rw [if_neg (by rintro (h | h); exact hinU h; omega)]
      exact hk

end
end NumericalSemigroup.Paper16
namespace NumericalSemigroup.Paper16
noncomputable section

lemma depthTwo_ns_ext {S T : NS} (h : ∀ n, n ∈ S ↔ n ∈ T) : S = T := by
  cases S with
  | mk Sc Sz Sa Sf Sg =>
    cases T with
    | mk Tc Tz Ta Tf Tg =>
      have hc : Sc = Tc := by
        ext n
        exact h n
      cases hc
      rfl

lemma depthTwo_dict_forward_eq (S : NS) (hq : S.q = 2) :
    S = depthTwoNS (S.mult - S.rho - 1) S.rho (depthTwoU S)
      (by
        have hr := rho_le_mult_sub_two_of_q_eq_two S hq
        have hm2 := S.mult_ge_two
        omega) := by
  set N := S.mult - S.rho - 1
  set rho := S.rho
  set U := depthTwoU S
  have hm_eq : N + rho + 1 = S.mult := by
    have hr := rho_le_mult_sub_two_of_q_eq_two S hq
    have hm2 := S.mult_ge_two
    omega
  have hm : 2 ≤ N + rho + 1 := by
    rw [hm_eq]
    exact S.mult_ge_two
  let T := depthTwoNS N rho U hm
  have hTmult : T.mult = N + rho + 1 := depthTwoNS_mult N rho U hm
  have hrep_eq (r : Fin T.mult) :
      T.aperyRep r = S.aperyRep ⟨r.1, lt_of_lt_of_eq r.2 (hTmult.trans hm_eq)⟩ := by
    let s : Fin S.mult := ⟨r.1, lt_of_lt_of_eq r.2 (hTmult.trans hm_eq)⟩
    let k : ℕ := S.kunzCoord s
    let x : ℕ := depthTwoX N U r.1
    let y : ℕ := S.aperyRep s
    have hT : T.aperyRep r = r.1 + (N + rho + 1) * x := by
      have h := depthTwoNS_aperyRep_eq N rho U hm r
      simpa [T, x] using h
    have hS : y = r.1 + S.mult * k := by
      have h := S.aperyRep_eq_residue_add_mul_kunz s
      simpa [y, k, s] using h
    have hkx : k = x := by
      have h := kunzCoord_eq_depthTwoX S hq s
      simpa [k, x, s] using h
    have hmeq : S.mult = N + rho + 1 := hm_eq.symm
    rw [hkx, hmeq] at hS
    have hgoal : T.aperyRep r = y := hT.trans hS.symm
    simpa [y, s] using hgoal
  apply depthTwo_ns_ext
  intro n
  let rT : Fin T.mult := ⟨n % T.mult, Nat.mod_lt n T.mult_pos⟩
  let rS : Fin S.mult := ⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩
  have hmod : rT.1 = rS.1 := by
    change n % T.mult = n % S.mult
    rw [hTmult, hm_eq]
  have hfin : (⟨rT.1, by rw [hmod]; exact rS.2⟩ : Fin S.mult) = rS := Fin.ext hmod
  have hrep := hrep_eq rT
  rw [hfin] at hrep
  change n ∈ S ↔ n ∈ T
  rw [S.mem_iff_aperyRep_le, T.mem_iff_aperyRep_le]
  change (S.aperyRep rS ≤ n) ↔ (T.aperyRep rT ≤ n)
  rw [hrep]

end
end NumericalSemigroup.Paper16
namespace NumericalSemigroup.Paper16
noncomputable section

lemma depthTwo_kunzCoord (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    (i : ℕ) (hi : 1 ≤ i) (hilt : i < N + ρ + 1) :
    (depthTwoNS N ρ U hm).kunzCoord
      ⟨i, by rw [depthTwoNS_mult N ρ U hm]; exact hilt⟩ = depthTwoX N U i := by
  let S := depthTwoNS N ρ U hm
  let r : Fin S.mult := ⟨i, by rw [depthTwoNS_mult N ρ U hm]; exact hilt⟩
  let k : ℕ := S.kunzCoord r
  let x : ℕ := depthTwoX N U i
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  have hrep2 := depthTwoNS_aperyRep_eq N ρ U hm r
  change S.aperyRep r = i + S.mult * k at hrep
  change (depthTwoNS N ρ U hm).aperyRep r = i + (N + ρ + 1) * x at hrep2
  have heq : i + S.mult * k = i + (N + ρ + 1) * x := hrep.symm.trans hrep2
  have heq' : S.mult * k = (N + ρ + 1) * x := Nat.add_left_cancel heq
  rw [depthTwoNS_mult N ρ U hm] at heq'
  have hpos : 0 < N + ρ + 1 := by omega
  have hkx : k = x := Nat.eq_of_mul_eq_mul_left hpos heq'
  exact hkx

theorem thm_depth2dict_converse (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    let S := depthTwoNS N ρ U hm
    S.mult = N + ρ + 1 ∧ S.q = 2 ∧ S.rho = ρ ∧
      (∀ r : Fin S.mult, S.kunzCoord r = depthTwoX N U r.1) := by
  intro S
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact depthTwoNS_mult N ρ U hm
  · exact depthTwoNS_q N ρ U hm hN hNU
  · exact depthTwoNS_rho N ρ U hm hN hNU
  · intro r
    by_cases h0 : r.1 = 0
    · have hr : r = ⟨0, S.mult_pos⟩ := Fin.ext h0
      rw [hr, S.kunzCoord_zero, depthTwoX_zero]
    · have hi : 1 ≤ r.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      have hilt : r.1 < N + ρ + 1 := lt_of_lt_of_eq r.2 (depthTwoNS_mult N ρ U hm)
      have hk := depthTwo_kunzCoord N ρ U hm r.1 hi hilt
      have hfin : (⟨r.1, r.2⟩ : Fin (depthTwoNS N ρ U hm).mult) = r := Fin.ext rfl
      simpa [S, hfin] using hk

end
end NumericalSemigroup.Paper16

namespace NumericalSemigroup.Paper16
noncomputable section

/-- **Paper 16, `thm:depth2dict` (forward direction).**  An arbitrary numerical
semigroup of depth `q = 2` is exactly the dictionary semigroup determined by
`rho = S.rho`, `N = S.mult - rho - 1`, and `U = {1 ≤ i ≤ N-1 : x_i = 1}`. -/
theorem thm_depth2dict_forward (S : NS) (hq : S.q = 2) :
    S.rho ≤ S.mult - 2 ∧
    S.mult = (S.mult - S.rho - 1) + S.rho + 1 ∧
    (∀ r : Fin S.mult, S.kunzCoord r =
      depthTwoX (S.mult - S.rho - 1) (depthTwoU S) r.1) ∧
    S = depthTwoNS (S.mult - S.rho - 1) S.rho (depthTwoU S)
      (by
        have hr := rho_le_mult_sub_two_of_q_eq_two S hq
        have hm2 := S.mult_ge_two
        omega) := by
  have hr := rho_le_mult_sub_two_of_q_eq_two S hq
  have hm2 := S.mult_ge_two
  refine ⟨hr, by omega, ?_, ?_⟩
  · intro r
    exact kunzCoord_eq_depthTwoX S hq r
  · exact depthTwo_dict_forward_eq S hq

end
end NumericalSemigroup.Paper16

namespace NumericalSemigroup.Paper16
noncomputable section

lemma depthTwoU_subset (S : NS) :
    depthTwoU S ⊆ Finset.Icc 1 ((S.mult - S.rho - 1) - 1) := by
  intro i hi
  unfold depthTwoU at hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi
  rcases hi with ⟨h1, _⟩
  simp only [Finset.mem_Icc] at h1 ⊢
  refine ⟨h1.1, ?_⟩
  have hm2 := S.mult_ge_two
  have hrho := S.rho_lt_mult
  omega

lemma depthTwoU_not_mem_N (S : NS) :
    S.mult - S.rho - 1 ∉ depthTwoU S := by
  intro hmem
  unfold depthTwoU at hmem
  rw [Finset.mem_filter, Finset.mem_Icc] at hmem
  have hm2 := S.mult_ge_two
  omega

lemma depthTwoN_pos (S : NS) (hle : S.rho ≤ S.mult - 2) :
    0 < S.mult - S.rho - 1 := by
  have hm2 := S.mult_ge_two
  omega

/-- **Paper 16, `thm:depth2formulas`** for an arbitrary depth-two numerical
semigroup, obtained from the dictionary and `thm:depth2dict_forward`. -/
theorem thm_depth2formulas_of_q2 (S : NS) (hq : S.q = 2) :
    muHat (P := QType S) =
      ((S.mult : ℕ) : ℤ) - 2 -
        (orderedReps (S.mult - S.rho - 1) (depthTwoU S) : ℤ) ∧
      S.W0 = w0Formula (S.mult - S.rho - 1) S.rho (depthTwoU S) := by
  obtain ⟨hrho_le, hmul_eq, hkunz, hS⟩ := thm_depth2dict_forward S hq
  have hN : 0 < S.mult - S.rho - 1 := depthTwoN_pos S hrho_le
  have hNU : S.mult - S.rho - 1 ∉ depthTwoU S := depthTwoU_not_mem_N S
  have hU : depthTwoU S ⊆ Finset.Icc 1 ((S.mult - S.rho - 1) - 1) :=
    depthTwoU_subset S
  have hm : 2 ≤ (S.mult - S.rho - 1) + S.rho + 1 := by
    rw [← hmul_eq]
    exact S.mult_ge_two
  have hT := thm_depth2formulas (S.mult - S.rho - 1) S.rho (depthTwoU S) hm hN hNU hU
  simp only at hT
  rw [← hS] at hT
  rw [← hmul_eq] at hT
  exact hT

/-- **Paper 16, `cor:depth2sum`** for an arbitrary depth-two numerical semigroup. -/
theorem cor_depth2sum_of_q2 (S : NS) (hq : S.q = 2) :
    S.W0 + muHat (P := QType S) =
      2 * (S.rho : ℤ) - defectG (S.mult - S.rho - 1) (depthTwoU S) := by
  obtain ⟨hrho_le, hmul_eq, hkunz, hS⟩ := thm_depth2dict_forward S hq
  have hN : 0 < S.mult - S.rho - 1 := depthTwoN_pos S hrho_le
  have hNU : S.mult - S.rho - 1 ∉ depthTwoU S := depthTwoU_not_mem_N S
  have hU : depthTwoU S ⊆ Finset.Icc 1 ((S.mult - S.rho - 1) - 1) :=
    depthTwoU_subset S
  have hm : 2 ≤ (S.mult - S.rho - 1) + S.rho + 1 := by
    rw [← hmul_eq]
    exact S.mult_ge_two
  have hT := cor_depth2sum (S.mult - S.rho - 1) S.rho (depthTwoU S) hm hN hNU hU
  simp only at hT
  rw [← hS] at hT
  exact hT

/-- **Paper 16, `cor:depth2nonneg`** for an arbitrary depth-two numerical semigroup. -/
theorem cor_depth2nonneg_of_q2 (S : NS) (hq : S.q = 2) :
    (S.rho : ℤ) ≤ S.W0 ∧ 0 ≤ S.W0 := by
  obtain ⟨hrho_le, hmul_eq, hkunz, hS⟩ := thm_depth2dict_forward S hq
  have hN : 0 < S.mult - S.rho - 1 := depthTwoN_pos S hrho_le
  have hNU : S.mult - S.rho - 1 ∉ depthTwoU S := depthTwoU_not_mem_N S
  have hU : depthTwoU S ⊆ Finset.Icc 1 ((S.mult - S.rho - 1) - 1) :=
    depthTwoU_subset S
  have hm : 2 ≤ (S.mult - S.rho - 1) + S.rho + 1 := by
    rw [← hmul_eq]
    exact S.mult_ge_two
  have hT := cor_depth2nonneg (S.mult - S.rho - 1) S.rho (depthTwoU S) hm hN hNU hU
  simp only at hT
  rw [← hS] at hT
  exact hT

end
end NumericalSemigroup.Paper16
