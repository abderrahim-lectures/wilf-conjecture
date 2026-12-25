import NumericalSemigroup.Paper32FamiliesBase

/-!
# Paper 32 families: symmetry / pseudo-symmetry criteria

This module proves `lem:sym-criterion` and `lem:pseudo-criterion` of
`papers/wilf-etame-matching.tex` for special numerical semigroups in terms of
Kunz coordinates.
-/

namespace NumericalSemigroup
namespace Paper32Families

open Classical

/-! ## Basic special-semigroup arithmetic -/

lemma special_conductor (S : NS) (hρ : S.rho = 0) :
    S.conductor = S.q * S.mult := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hρ] at h
  omega

lemma special_frob (S : NS) (hρ : S.rho = 0) :
    S.frob = S.q * S.mult - 1 := by
  have h := special_conductor S hρ
  have hc : S.conductor = S.frob + 1 := rfl
  omega

lemma special_frob_add_mult (S : NS) (hρ : S.rho = 0) :
    S.frob + S.mult = (S.mult - 1) + S.mult * S.q := by
  have h : S.frob + 1 = S.q * S.mult := by
    have hc := special_conductor S hρ
    simpa [NS.conductor] using hc
  have hm2 := S.mult_ge_two
  have hq := S.q_pos
  have hqm : S.q * S.mult = S.mult * S.q := Nat.mul_comm _ _
  omega

lemma special_ape_last (S : NS) (hρ : S.rho = 0) :
    ape S (S.mult - 1) = S.frob + S.mult := by
  have hm2 := S.mult_ge_two
  have hlt : S.mult - 1 < S.mult := by omega
  rw [ape_eq_residue_add_mul_kw hlt, kw_last_eq_q_of_special S hρ]
  exact (special_frob_add_mult S hρ).symm

lemma ape_ge_mult {S : NS} {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult) :
    S.mult ≤ ape S i := by
  rw [ape_eq_residue_add_mul_kw him]
  have hkw := kw_pos hi1 him
  have h : S.mult * 1 ≤ S.mult * kw S i := Nat.mul_le_mul_left S.mult hkw
  rw [Nat.mul_one] at h
  omega

lemma ape_le_frob_add_mult {S : NS} {i : ℕ} (him : i < S.mult) :
    ape S i ≤ S.frob + S.mult :=
  S.apery_le_frob_add_mult (ape_mem_apery him)

/-- Every gap `x` is `ape S r - a*m` for a nonzero residue `r` and `a ≥ 1`;
stated additively as `x + a*m = ape S r`. -/
lemma gap_exists_ape_add_mul {S : NS} {x : ℕ} (hx : x ∉ S) :
    ∃ r : ℕ, 1 ≤ r ∧ r < S.mult ∧ x % S.mult = r ∧ ∃ a : ℕ, 1 ≤ a ∧
      x + a * S.mult = ape S r := by
  let r := x % S.mult
  have hrm : r < S.mult := Nat.mod_lt _ S.mult_pos
  have hmod : x % S.mult = r := rfl
  have hrne : r ≠ 0 := by
    intro hr0
    apply hx
    have h := Nat.mod_add_div x S.mult
    rw [hmod, hr0, Nat.zero_add] at h
    have hxeq : x = (x / S.mult) * S.mult := by
      rw [Nat.mul_comm]
      exact h.symm
    rw [hxeq]
    exact S.mul_mult_mem (x / S.mult)
  have hr1 : 1 ≤ r := by omega
  let d := x / S.mult
  have hxdecomp : x = r + S.mult * d := by
    have h := Nat.mod_add_div x S.mult
    rw [hmod] at h
    exact h.symm
  have hape := ape_eq_residue_add_mul_kw hrm
  have hxlt : x < ape S r := by
    by_contra hnot
    have hle : ape S r ≤ x := Nat.le_of_not_gt hnot
    apply hx
    have hle' : S.aperyRep ⟨r, hrm⟩ ≤ x := by
      rwa [ape_eq hrm] at hle
    exact (S.aperyRep_le_iff_mem ⟨r, hrm⟩ hmod).2 hle'
  have hlt_mul : S.mult * d < S.mult * kw S r := by
    rw [hxdecomp, hape] at hxlt
    have h := Nat.add_lt_add_iff_left.mp hxlt
    exact h
  have hdlt : d < kw S r := (Nat.mul_lt_mul_left S.mult_pos).mp hlt_mul
  let a := kw S r - d
  have ha1 : 1 ≤ a := by omega
  have hsum : d + a = kw S r := by omega
  refine ⟨r, hr1, hrm, hmod, a, ha1, ?_⟩
  rw [hxdecomp, hape]
  rw [← hsum]
  ring

/-- The residue-`r` Apéry element in a special semigroup, written via `awk`. -/
lemma special_ape_eq (S : NS) {r : ℕ} (hr : r < S.mult) :
    ape S r = r + S.mult * kw S r := ape_eq_residue_add_mul_kw hr

/-- If `i + j = m - 1`, then `w_i + w_j = w_{m-1}` is equivalent to
`k_i + k_j = q` in a special semigroup. -/
lemma ape_add_eq_ape_last_iff (S : NS) (hρ : S.rho = 0)
    {i j : ℕ} (hi : i < S.mult) (hj : j < S.mult)
    (hij : i + j = S.mult - 1) :
    ape S i + ape S j = ape S (S.mult - 1) ↔
      kw S i + kw S j = S.q := by
  have hm2 := S.mult_ge_two
  have hlt : S.mult - 1 < S.mult := by omega
  have hsum_eq : i + j = S.mult - 1 := hij
  have hape_eq : ape S i + ape S j =
      (S.mult - 1) + S.mult * (kw S i + kw S j) := by
    rw [ape_eq_residue_add_mul_kw hi, ape_eq_residue_add_mul_kw hj]
    calc i + S.mult * kw S i + (j + S.mult * kw S j)
        = (i + j) + S.mult * (kw S i + kw S j) := by ring
      _ = (S.mult - 1) + S.mult * (kw S i + kw S j) := by rw [hsum_eq]
  have hape_last : ape S (S.mult - 1) =
      (S.mult - 1) + S.mult * S.q := by
    rw [ape_eq_residue_add_mul_kw hlt, kw_last_eq_q_of_special S hρ]
  rw [hape_eq, hape_last]
  constructor
  · intro h
    have h2 := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left S.mult_pos h2
  · intro h
    rw [h]

/-! ## `lem:sym-criterion` -/

/-- Symmetric numerical semigroup: `x ∈ S ↔ F - x ∉ S` for `0 ≤ x ≤ F`. -/
def IsSymmetric (S : NS) : Prop :=
  ∀ x : ℕ, x ≤ S.frob → (x ∈ S ↔ S.frob - x ∉ S)

theorem lem_sym_criterion (S : NS) (hρ : S.rho = 0) :
    IsSymmetric S ↔
      ∀ i, 1 ≤ i → i ≤ S.mult - 2 →
        kw S i + kw S (S.mult - 1 - i) = S.q := by
  have hm2 := S.mult_ge_two
  have hmlt : S.mult - 1 < S.mult := by omega
  constructor
  · intro hsym i hi1 hi2
    have him : i < S.mult := by omega
    have hj1 : 1 ≤ S.mult - 1 - i := by omega
    have hjm : S.mult - 1 - i < S.mult := by omega
    have hij : i + (S.mult - 1 - i) = S.mult - 1 := by omega
    let y := ape S i - S.mult
    have hmem_ap : ape S i ∈ S.apery := ape_mem_apery him
    have hy_notS : y ∉ S := by
      have hge := ape_ge_mult hi1 him
      have hnotlt : ¬ ape S i < S.mult := Nat.not_lt.mpr hge
      have hnot := ((S.mem_apery).1 hmem_ap).2.resolve_left hnotlt
      simpa [y] using hnot
    have hy_le : y ≤ S.frob := S.le_frob hy_notS
    have hFy_mem : S.frob - y ∈ S := by
      have hiff := hsym y hy_le
      by_contra hnot
      exact hy_notS (hiff.mpr hnot)
    have hape_ge := ape_ge_mult hi1 him
    have hape_last := special_ape_last S hρ
    have hFy_eq : S.frob - y = ape S (S.mult - 1) - ape S i := by
      dsimp [y]
      omega
    have hzS : ape S (S.mult - 1) - ape S i ∈ S := by
      rwa [← hFy_eq]
    have hzmod : (ape S (S.mult - 1) - ape S i) % S.mult = S.mult - 1 - i := by
      have hqk := kw_le_q him
      have hdist : S.mult * (S.q - kw S i) =
          S.mult * S.q - S.mult * kw S i := by
        rw [← Nat.mul_sub_left_distrib]
      have hsubeq : ((S.mult - 1) + S.mult * S.q) - (i + S.mult * kw S i) =
          (S.mult - 1 - i) + S.mult * (S.q - kw S i) := by
        rw [hdist]
        have hle := Nat.mul_le_mul_left S.mult hqk
        omega
      rw [ape_eq_residue_add_mul_kw hmlt, kw_last_eq_q_of_special S hρ,
        ape_eq_residue_add_mul_kw him, hsubeq]
      rw [Nat.mul_comm S.mult (S.q - kw S i), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hjm]
    have hle_wj : ape S (S.mult - 1 - i) ≤ ape S (S.mult - 1) - ape S i := by
      have h := S.aperyRep_le ⟨S.mult - 1 - i, hjm⟩ hzS hzmod
      rwa [← ape_eq hjm] at h
    have hwij_mem : ape S i + ape S (S.mult - 1 - i) ∈ S :=
      S.add_mem ((S.mem_apery).1 hmem_ap).1
        ((S.mem_apery).1 (ape_mem_apery hjm)).1
    have hwij_mod : (ape S i + ape S (S.mult - 1 - i)) % S.mult = S.mult - 1 := by
      have hsum_ape : ape S i + ape S (S.mult - 1 - i) =
          (S.mult - 1) + S.mult * (kw S i + kw S (S.mult - 1 - i)) := by
        rw [ape_eq_residue_add_mul_kw him, ape_eq_residue_add_mul_kw hjm]
        calc i + S.mult * kw S i + (S.mult - 1 - i + S.mult * kw S (S.mult - 1 - i))
            = (i + (S.mult - 1 - i)) + S.mult * (kw S i + kw S (S.mult - 1 - i)) := by ring
          _ = (S.mult - 1) + S.mult * (kw S i + kw S (S.mult - 1 - i)) := by rw [hij]
      rw [hsum_ape, Nat.mul_comm S.mult (kw S i + kw S (S.mult - 1 - i)),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmlt]
    have hle_wlast : ape S (S.mult - 1) ≤ ape S i + ape S (S.mult - 1 - i) := by
      have h := S.aperyRep_le ⟨S.mult - 1, hmlt⟩ hwij_mem hwij_mod
      rwa [← ape_eq hmlt] at h
    have hz_le_wj : ape S (S.mult - 1) - ape S i ≤ ape S (S.mult - 1 - i) := by
      have hape_i_le : ape S i ≤ ape S (S.mult - 1) := by
        have h1 := ape_le_frob_add_mult him
        have h2 := special_ape_last S hρ
        omega
      omega
    have hzeq : ape S (S.mult - 1) - ape S i = ape S (S.mult - 1 - i) :=
      le_antisymm hz_le_wj hle_wj
    have hape_sum : ape S i + ape S (S.mult - 1 - i) = ape S (S.mult - 1) := by
      have hape_i_le : ape S i ≤ ape S (S.mult - 1) := by
        have h1 := ape_le_frob_add_mult him
        have h2 := special_ape_last S hρ
        omega
      omega
    exact (ape_add_eq_ape_last_iff S hρ him hjm hij).1 hape_sum
  · intro hcond
    intro x hxle
    constructor
    · intro hxS hFx
      have hFmem : S.frob ∈ S := by
        have hxadd : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxle
        rw [← hxadd]
        exact S.add_mem hxS hFx
      exact S.frob_not_mem hFmem
    · intro hFx
      by_contra hxnot
      obtain ⟨r, hr1, hrm, hxmod, a, ha1, hxadd⟩ :=
        gap_exists_ape_add_mul hxnot
      have hape_last := special_ape_last S hρ
      have hc : (a - 1) * S.mult + S.mult = a * S.mult := by
        conv_rhs => rw [show a = (a - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      by_cases hrmlast : r = S.mult - 1
      · -- x + a*m = F + m, so F - x = (a-1)*m
        have hEq : S.frob - x = (a - 1) * S.mult := by
          have h1 : x + a * S.mult = S.frob + S.mult := by
            rw [hxadd, hrmlast, hape_last]
          omega
        have hmem : S.frob - x ∈ S := by
          rw [hEq]
          exact S.mul_mult_mem (a - 1)
        exact hFx hmem
      · have hrle : r ≤ S.mult - 2 := by omega
        have hcondr := hcond r hr1 hrle
        have hsum_kw : kw S r + kw S (S.mult - 1 - r) = S.q := hcondr
        have hjm : S.mult - 1 - r < S.mult := by omega
        have hsum_ape : ape S r + ape S (S.mult - 1 - r) = ape S (S.mult - 1) :=
          (ape_add_eq_ape_last_iff S hρ hrm hjm (by omega)).2 hsum_kw
        let c := (a - 1) * S.mult
        have hEq : S.frob - x = ape S (S.mult - 1 - r) + c := by
          have h1 : ape S r + ape S (S.mult - 1 - r) = S.frob + S.mult := by
            rw [hsum_ape, hape_last]
          dsimp [c]
          omega
        have hmem : S.frob - x ∈ S := by
          rw [hEq]
          exact S.add_mem ((S.mem_apery).1 (ape_mem_apery hjm)).1
            (S.mul_mult_mem (a - 1))
        exact hFx hmem

/-! ## `lem:pseudo-criterion` -/

/-- Pseudo-symmetric numerical semigroup: `F` is even and
`x ∈ S ↔ F - x ∉ S` for every `x ≤ F` with `x ≠ F/2`. -/
def IsPseudoSymmetric (S : NS) : Prop :=
  Even S.frob ∧
    ∀ x : ℕ, x ≤ S.frob → x ≠ S.frob / 2 →
      (x ∈ S ↔ S.frob - x ∉ S)

/-- Auxiliary structure of `F` for special semigroups of odd multiplicity and
odd depth: `F` is even, `F = 2(s m + r₀)`, and `r₀ = (m-1)/2`. -/
lemma special_frob_half_structure (S : NS) (hρ : S.rho = 0)
    (hm : Odd S.mult) (hq : Odd S.q) :
    Even S.frob ∧
      ∃ s : ℕ,
        S.q = s + s + 1 ∧
        S.frob = (s * S.mult + (S.mult - 1) / 2) +
          (s * S.mult + (S.mult - 1) / 2) ∧
        S.frob / 2 = s * S.mult + (S.mult - 1) / 2 := by
  obtain ⟨s, hs⟩ := hq
  obtain ⟨t, ht⟩ := hm
  have hm2 := S.mult_ge_two
  let r0 := (S.mult - 1) / 2
  have hqsplit : S.q = s + s + 1 := by omega
  have hm_eq : S.mult = r0 + r0 + 1 := by
    dsimp [r0]
    omega
  have hF1 : S.frob + 1 = S.q * S.mult := by
    have hc := special_conductor S hρ
    simpa [NS.conductor] using hc
  have hprod : S.q * S.mult = (s * S.mult + r0) + (s * S.mult + r0) + 1 := by
    rw [hqsplit, hm_eq]
    ring
  have hFeq : S.frob = (s * S.mult + r0) + (s * S.mult + r0) := by omega
  have hhalf : S.frob / 2 = s * S.mult + r0 := by omega
  exact ⟨⟨s * S.mult + r0, by omega⟩, s, hqsplit, hFeq, hhalf⟩

/-- `lem:pseudo-criterion`: for a special numerical semigroup of odd
multiplicity and odd depth, pseudo-symmetry is equivalent to the Kunz
conditions `k_i + k_{m-1-i} = q` (`i ≠ r₀`) and `k_{r₀} = (q+1)/2`. -/
theorem lem_pseudo_criterion (S : NS) (hρ : S.rho = 0)
    (hm_odd : Odd S.mult) (hq_odd : Odd S.q) :
    IsPseudoSymmetric S ↔
      (∀ i, 1 ≤ i → i ≤ S.mult - 2 → i ≠ (S.mult - 1) / 2 →
          kw S i + kw S (S.mult - 1 - i) = S.q) ∧
      kw S ((S.mult - 1) / 2) = (S.q + 1) / 2 := by
  obtain ⟨hEven, s, hqsplit, hFeq, hhalf⟩ :=
    special_frob_half_structure S hρ hm_odd hq_odd
  have hm2 := S.mult_ge_two
  obtain ⟨t, ht⟩ := hm_odd
  let r0 := (S.mult - 1) / 2
  have hm_eq : S.mult = r0 + r0 + 1 := by
    dsimp [r0]
    omega
  have hr0m : r0 < S.mult := by omega
  have hm1 : S.mult - 1 = r0 + r0 := by omega
  have hhalf_mod : (S.frob / 2) % S.mult = r0 := by
    rw [hhalf]
    rw [Nat.add_comm (s * S.mult) ((S.mult - 1) / 2), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hr0m]
  have hFhalf_eq : S.frob = S.frob / 2 + S.frob / 2 := by omega
  have hFhalf_ge_m : S.mult ≤ S.frob / 2 + S.mult := by omega
  constructor
  · intro hps
    constructor
    · -- i ≠ r0
      intro i hi1 hi2 hire
      have him : i < S.mult := by omega
      have hmlt : S.mult - 1 < S.mult := by omega
      have hj1 : 1 ≤ S.mult - 1 - i := by omega
      have hjm : S.mult - 1 - i < S.mult := by omega
      have hij : i + (S.mult - 1 - i) = S.mult - 1 := by omega
      let y := ape S i - S.mult
      have hmem_ap : ape S i ∈ S.apery := ape_mem_apery him
      have hy_notS : y ∉ S := by
        have hge := ape_ge_mult hi1 him
        have hnotlt : ¬ ape S i < S.mult := Nat.not_lt.mpr hge
        have hnot := ((S.mem_apery).1 hmem_ap).2.resolve_left hnotlt
        simpa [y] using hnot
      have hy_le : y ≤ S.frob := S.le_frob hy_notS
      have hy_ne : y ≠ S.frob / 2 := by
        intro hyeq
        have hyform : y = i + S.mult * (kw S i - 1) := by
          dsimp [y]
          rw [ape_eq_residue_add_mul_kw him]
          have hkw := kw_pos hi1 him
          have h1 : S.mult * kw S i = S.mult * (kw S i - 1) + S.mult := by
            conv_lhs => rw [show kw S i = (kw S i - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          rw [h1]
          omega
        have hymod : y % S.mult = i := by
          rw [hyform, Nat.mul_comm S.mult (kw S i - 1),
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt him]
        exact hire (by rw [← hymod, hyeq, hhalf_mod])
      have hFy_mem : S.frob - y ∈ S := by
        have hiff := hps.2 y hy_le hy_ne
        by_contra hnot
        exact hy_notS (hiff.mpr hnot)
      have hape_ge := ape_ge_mult hi1 him
      have hape_last := special_ape_last S hρ
      have hFy_eq : S.frob - y = ape S (S.mult - 1) - ape S i := by
        dsimp [y]
        omega
      have hzS : ape S (S.mult - 1) - ape S i ∈ S := by
        rwa [← hFy_eq]
      have hzmod : (ape S (S.mult - 1) - ape S i) % S.mult = S.mult - 1 - i := by
        have hqk := kw_le_q him
        have hdist : S.mult * (S.q - kw S i) =
            S.mult * S.q - S.mult * kw S i := by
          rw [← Nat.mul_sub_left_distrib]
        have hsubeq : ((S.mult - 1) + S.mult * S.q) - (i + S.mult * kw S i) =
            (S.mult - 1 - i) + S.mult * (S.q - kw S i) := by
          rw [hdist]
          have hle := Nat.mul_le_mul_left S.mult hqk
          omega
        rw [ape_eq_residue_add_mul_kw hmlt, kw_last_eq_q_of_special S hρ,
          ape_eq_residue_add_mul_kw him, hsubeq]
        rw [Nat.mul_comm S.mult (S.q - kw S i), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hjm]
      have hle_wj : ape S (S.mult - 1 - i) ≤ ape S (S.mult - 1) - ape S i := by
        have h := S.aperyRep_le ⟨S.mult - 1 - i, hjm⟩ hzS hzmod
        rwa [← ape_eq hjm] at h
      have hwij_mem : ape S i + ape S (S.mult - 1 - i) ∈ S :=
        S.add_mem ((S.mem_apery).1 hmem_ap).1
          ((S.mem_apery).1 (ape_mem_apery hjm)).1
      have hwij_mod : (ape S i + ape S (S.mult - 1 - i)) % S.mult = S.mult - 1 := by
        have hsum_ape : ape S i + ape S (S.mult - 1 - i) =
            (S.mult - 1) + S.mult * (kw S i + kw S (S.mult - 1 - i)) := by
          rw [ape_eq_residue_add_mul_kw him, ape_eq_residue_add_mul_kw hjm]
          calc i + S.mult * kw S i + (S.mult - 1 - i + S.mult * kw S (S.mult - 1 - i))
              = (i + (S.mult - 1 - i)) + S.mult * (kw S i + kw S (S.mult - 1 - i)) := by ring
            _ = (S.mult - 1) + S.mult * (kw S i + kw S (S.mult - 1 - i)) := by rw [hij]
        rw [hsum_ape, Nat.mul_comm S.mult (kw S i + kw S (S.mult - 1 - i)),
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmlt]
      have hle_wlast : ape S (S.mult - 1) ≤ ape S i + ape S (S.mult - 1 - i) := by
        have h := S.aperyRep_le ⟨S.mult - 1, hmlt⟩ hwij_mem hwij_mod
        rwa [← ape_eq hmlt] at h
      have hz_le_wj : ape S (S.mult - 1) - ape S i ≤ ape S (S.mult - 1 - i) := by
        have hape_i_le : ape S i ≤ ape S (S.mult - 1) := by
          have h1 := ape_le_frob_add_mult him
          have h2 := special_ape_last S hρ
          omega
        omega
      have hzeq : ape S (S.mult - 1) - ape S i = ape S (S.mult - 1 - i) :=
        le_antisymm hz_le_wj hle_wj
      have hape_sum : ape S i + ape S (S.mult - 1 - i) = ape S (S.mult - 1) := by
        have hape_i_le : ape S i ≤ ape S (S.mult - 1) := by
          have h1 := ape_le_frob_add_mult him
          have h2 := special_ape_last S hρ
          omega
        omega
      exact (ape_add_eq_ape_last_iff S hρ him hjm hij).1 hape_sum
    · -- i = r0
      have hmlt : S.mult - 1 < S.mult := by omega
      let y := ape S r0 - S.mult
      have hmem_r0 : ape S r0 ∈ S.apery := ape_mem_apery hr0m
      have hkr0pos : 1 ≤ kw S r0 := by
        have hr0pos : 1 ≤ r0 := by omega
        exact kw_pos hr0pos hr0m
      have hge_r0 : S.mult ≤ ape S r0 := by
        rw [ape_eq_residue_add_mul_kw hr0m]
        have h := Nat.mul_le_mul_left S.mult hkr0pos
        rw [Nat.mul_one] at h
        omega
      have hy_notS : y ∉ S := by
        have hnotlt : ¬ ape S r0 < S.mult := Nat.not_lt.mpr hge_r0
        have hnot := ((S.mem_apery).1 hmem_r0).2.resolve_left hnotlt
        simpa [y] using hnot
      have hy_le : y ≤ S.frob := S.le_frob hy_notS
      have hy_eq : y = S.frob / 2 := by
        by_contra hyne
        have hFy_mem : S.frob - y ∈ S := by
          have hiff := hps.2 y hy_le hyne
          by_contra hnot
          exact hy_notS (hiff.mpr hnot)
        have hape_last := special_ape_last S hρ
        have hFy_eq : S.frob - y = ape S (S.mult - 1) - ape S r0 := by
          dsimp [y]
          omega
        have hzS : ape S (S.mult - 1) - ape S r0 ∈ S := by
          rwa [← hFy_eq]
        have hzmod : (ape S (S.mult - 1) - ape S r0) % S.mult = r0 := by
          have hqk := kw_le_q hr0m
          have hdist : S.mult * (S.q - kw S r0) =
              S.mult * S.q - S.mult * kw S r0 := by
            rw [← Nat.mul_sub_left_distrib]
          have hsubeq : ((S.mult - 1) + S.mult * S.q) - (r0 + S.mult * kw S r0) =
              r0 + S.mult * (S.q - kw S r0) := by
            rw [hdist]
            have hle := Nat.mul_le_mul_left S.mult hqk
            omega
          rw [ape_eq_residue_add_mul_kw hmlt, kw_last_eq_q_of_special S hρ,
            ape_eq_residue_add_mul_kw hr0m, hsubeq]
          rw [Nat.mul_comm S.mult (S.q - kw S r0), Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hr0m]
        have hle_r0 : ape S r0 ≤ ape S (S.mult - 1) - ape S r0 := by
          have h := S.aperyRep_le ⟨r0, hr0m⟩ hzS hzmod
          rwa [← ape_eq hr0m] at h
        have htwo_mem : 2 * ape S r0 ∈ S := by
          have h2 : 2 * ape S r0 = ape S r0 + ape S r0 := by ring
          rw [h2]
          exact S.add_mem ((S.mem_apery).1 hmem_r0).1
            ((S.mem_apery).1 hmem_r0).1
        have htwo_mod : (2 * ape S r0) % S.mult = S.mult - 1 := by
          have hsum2 : 2 * ape S r0 = ape S r0 + ape S r0 := by ring
          have hmod2 : (ape S r0 + ape S r0) % S.mult = S.mult - 1 := by
            have hform : ape S r0 + ape S r0 =
                (S.mult - 1) + S.mult * (kw S r0 + kw S r0) := by
              rw [ape_eq_residue_add_mul_kw hr0m]
              calc r0 + S.mult * kw S r0 + (r0 + S.mult * kw S r0)
                  = (r0 + r0) + S.mult * (kw S r0 + kw S r0) := by ring
                _ = (S.mult - 1) + S.mult * (kw S r0 + kw S r0) := by rw [hm1]
            rw [hform, Nat.mul_comm S.mult (kw S r0 + kw S r0),
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmlt]
          rw [hsum2]; exact hmod2
        have hle_last : ape S (S.mult - 1) ≤ 2 * ape S r0 := by
          have h := S.aperyRep_le ⟨S.mult - 1, hmlt⟩ htwo_mem htwo_mod
          rwa [← ape_eq hmlt] at h
        have hle_r0' : ape S (S.mult - 1) - ape S r0 ≤ ape S r0 := by
          have hape_le : ape S r0 ≤ ape S (S.mult - 1) := by
            have h1 := ape_le_frob_add_mult hr0m
            have h2 := special_ape_last S hρ
            omega
          omega
        have hzeq : ape S (S.mult - 1) - ape S r0 = ape S r0 :=
          le_antisymm hle_r0' hle_r0
        have hape_twice : ape S (S.mult - 1) = ape S r0 + ape S r0 := by
          have hape_le : ape S r0 ≤ ape S (S.mult - 1) := by
            have h1 := ape_le_frob_add_mult hr0m
            have h2 := special_ape_last S hρ
            omega
          omega
        have hq_eq : S.q = kw S r0 + kw S r0 := by
          have hmlt' : S.mult - 1 < S.mult := hmlt
          rw [ape_eq_residue_add_mul_kw hmlt', kw_last_eq_q_of_special S hρ,
            ape_eq_residue_add_mul_kw hr0m] at hape_twice
          have hsumrew : r0 + S.mult * kw S r0 + (r0 + S.mult * kw S r0) =
              (r0 + r0) + S.mult * (kw S r0 + kw S r0) := by ring
          rw [hsumrew, hm1] at hape_twice
          have hcancel := Nat.add_left_cancel hape_twice
          exact Nat.eq_of_mul_eq_mul_left S.mult_pos hcancel
        have hodd_contra : False := by
          rw [hqsplit] at hq_eq
          omega
        exact hodd_contra.elim
      have hape_r0 : ape S r0 = S.frob / 2 + S.mult := by
        dsimp [y] at hy_eq
        omega
      rw [kw_eq hr0m]
      have hlastcalc : r0 + S.mult * S.kunzCoord ⟨r0, hr0m⟩ =
          r0 + S.mult * ((S.q + 1) / 2) := by
        have h1 := hape_r0
        rw [ape_eq hr0m, S.aperyRep_eq_residue_add_mul_kunz ⟨r0, hr0m⟩] at h1
        rw [hhalf] at h1
        have hq1 : (S.q + 1) / 2 = s + 1 := by omega
        rw [hq1, h1]
        ring
      have hcancel := Nat.add_left_cancel hlastcalc
      exact Nat.eq_of_mul_eq_mul_left S.mult_pos hcancel
  · intro hcond
    refine ⟨hEven, ?_⟩
    intro x hxle hxne
    constructor
    · intro hxS hFx
      have hFmem : S.frob ∈ S := by
        have hxadd : x + (S.frob - x) = S.frob := Nat.add_sub_cancel' hxle
        rw [← hxadd]
        exact S.add_mem hxS hFx
      exact S.frob_not_mem hFmem
    · intro hFx
      by_contra hxnot
      obtain ⟨r, hr1, hrm, hxmod, a, ha1, hxadd⟩ :=
        gap_exists_ape_add_mul hxnot
      have hape_last := special_ape_last S hρ
      have hc : (a - 1) * S.mult + S.mult = a * S.mult := by
        conv_rhs => rw [show a = (a - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      by_cases hrmlast : r = S.mult - 1
      · have hEq : S.frob - x = (a - 1) * S.mult := by
          have h1 : x + a * S.mult = S.frob + S.mult := by
            rw [hxadd, hrmlast, hape_last]
          omega
        have hmem : S.frob - x ∈ S := by
          rw [hEq]
          exact S.mul_mult_mem (a - 1)
        exact hFx hmem
      · by_cases hr0eq : r = r0
        · -- residue r0
          have hkr0 := hcond.2
          have hq1 : (S.q + 1) / 2 = s + 1 := by omega
          have hape_r0 : ape S r0 = S.frob / 2 + S.mult := by
            rw [ape_eq_residue_add_mul_kw hr0m, hkr0, hhalf, hq1]
            ring
          have ha2 : 2 ≤ a := by
            by_contra hlt
            have haeq1 : a = 1 := by omega
            apply hxne
            have hxEq : x + S.mult = S.frob / 2 + S.mult := by
              have h1 : x + S.mult = x + a * S.mult := by rw [haeq1, one_mul]
              rw [h1, hxadd, hr0eq, hape_r0]
            omega
          have hFx_eq : S.frob - x = S.frob / 2 + (a - 1) * S.mult := by
            have hsum : x + ((a - 1) * S.mult) = S.frob / 2 := by
              -- x + a*m = F/2 + m
              have h1 : x + a * S.mult = S.frob / 2 + S.mult := by
                rw [hxadd, hr0eq, hape_r0]
              omega
            omega
          have hFx_mem : S.frob - x ∈ S := by
            have hmod : (S.frob - x) % S.mult = r0 := by
              rw [hFx_eq, hhalf]
              have hrew : s * S.mult + r0 + (a - 1) * S.mult =
                  r0 + S.mult * (s + (a - 1)) := by ring
              rw [hrew, Nat.mul_comm S.mult (s + (a - 1)),
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0m]
            have hle_ap : ape S r0 ≤ S.frob - x := by
              rw [hape_r0, hFx_eq]
              have hstep : S.mult ≤ (a - 1) * S.mult := by
                have h1 : 1 ≤ a - 1 := by omega
                have := Nat.mul_le_mul_right S.mult h1
                simpa using this
              omega
            exact (S.aperyRep_le_iff_mem ⟨r0, hr0m⟩ hmod).2
              (by rw [← ape_eq hr0m]; exact hle_ap)
          exact hFx hFx_mem
        · -- residue r ≠ r0 and r ≠ m-1
          have hrle : r ≤ S.mult - 2 := by omega
          have hsum_kw := hcond.1 r hr1 hrle hr0eq
          have hjm : S.mult - 1 - r < S.mult := by omega
          have hsum_ape : ape S r + ape S (S.mult - 1 - r) = ape S (S.mult - 1) :=
            (ape_add_eq_ape_last_iff S hρ hrm hjm (by omega)).2 hsum_kw
          let c := (a - 1) * S.mult
          have hEq : S.frob - x = ape S (S.mult - 1 - r) + c := by
            have h1 : ape S r + ape S (S.mult - 1 - r) = S.frob + S.mult := by
              rw [hsum_ape, hape_last]
            dsimp [c]
            omega
          have hmem : S.frob - x ∈ S := by
            rw [hEq]
            exact S.add_mem ((S.mem_apery).1 (ape_mem_apery hjm)).1
              (S.mul_mult_mem (a - 1))
          exact hFx hmem

end Paper32Families
end NumericalSemigroup
