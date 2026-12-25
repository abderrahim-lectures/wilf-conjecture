import NumericalSemigroup.Paper29Core
import NumericalSemigroup.BoundedWilf

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paper 29: structural exclusion of the small affine windows

This file proves the small-window exclusions used in `cor:affine-windows`
of `papers/wilf-positioned-semigroups.tex` directly, without a finite
enumeration: the scalar tuples forced by `d <= 2 ell + 4` and
`d <= 2 ell + 5` for `W < 0` cannot occur because the counting bounds in
the second and third levels force a larger embedding dimension.

All arithmetic is kernel-checked over `ℕ`/`ℤ`; only standard axioms are
used.
-/

namespace NumericalSemigroup
namespace Paper29Windows

open NS

/-! ## General helpers -/

lemma isAperyGen_iff_forall {S : NS} {s x : ℕ} :
    S.IsAperyGen s x ↔ x ∈ S ∧ ∀ t ∈ S, t + s ≠ x := by
  constructor
  · rintro ⟨hxS, hlt | hnot⟩
    · refine ⟨hxS, ?_⟩
      intro t ht hts
      have : s ≤ x := by omega
      omega
    · refine ⟨hxS, ?_⟩
      intro t ht hts
      have hle : s ≤ x := by omega
      have hsub : x - s = t := by omega
      exact hnot (hsub ▸ ht)
  · rintro ⟨hxS, hforall⟩
    refine ⟨hxS, ?_⟩
    by_cases hlt : x < s
    · exact Or.inl hlt
    · right
      intro hmem
      have hle : s ≤ x := Nat.le_of_not_gt hlt
      exact hforall (x - s) hmem (Nat.sub_add_cancel hle)

lemma q2_conductor_le_two_mul (S : NS) (hq : S.q = 2) :
    S.conductor ≤ 2 * S.mult := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hq] at h
  have hr := S.rho_lt_mult
  omega

lemma q2_mult_lt_conductor (S : NS) (hq : S.q = 2) :
    S.mult < S.conductor := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hq] at h
  have hr := S.rho_lt_mult
  omega

lemma q3_two_mul_lt_conductor (S : NS) (hq : S.q = 3) :
    2 * S.mult < S.conductor := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hq] at h
  have hr := S.rho_lt_mult
  omega

lemma q3_conductor_le_three_mul (S : NS) (hq : S.q = 3) :
    S.conductor ≤ 3 * S.mult := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hq] at h
  omega

lemma mem_L_zero (S : NS) : 0 ∈ S.L :=
  (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩

lemma mult_mem_L_of_two_le_q (S : NS) (hq : 2 ≤ S.q) : S.mult ∈ S.L := by
  refine (S.mem_L).2 ⟨S.mult_mem, ?_⟩
  have hqpos := S.q_pos
  have hpred : (S.q - 1) * S.mult < S.conductor := by
    have h := S.conductor_eq_q_mul_sub_rho
    have hr := S.rho_lt_mult
    have hqeq : S.q = (S.q - 1) + 1 := by omega
    have hqm := congrArg (fun k => k * S.mult) hqeq
    have hmul : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
      calc S.q * S.mult = ((S.q - 1) + 1) * S.mult := hqm
        _ = (S.q - 1) * S.mult + 1 * S.mult := by ring
        _ = (S.q - 1) * S.mult + S.mult := by ring
    omega
  have hm1 : 1 ≤ S.q - 1 := by omega
  have hle : S.mult ≤ (S.q - 1) * S.mult := by
    simpa using Nat.mul_le_mul_right S.mult hm1
  omega

lemma mem_L_two_mul_of_three_le_q (S : NS) (hq : 3 ≤ S.q) :
    2 * S.mult ∈ S.L := by
  refine (S.mem_L).2 ⟨?_, ?_⟩
  · have h2 : 2 * S.mult = S.mult + S.mult := by ring
    rw [h2]
    exact S.add_mem S.mult_mem S.mult_mem
  · have h := S.conductor_eq_q_mul_sub_rho
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    have hqm := Nat.mul_le_mul_right S.mult hq
    have hcalc : (3 : ℕ) * S.mult = 2 * S.mult + S.mult := by ring
    omega

/-! ## The `q = 2` counting bound -/

lemma q2_mem_L_primitive {S : NS} (hq : S.q = 2) {x : ℕ}
    (hxL : x ∈ S.L) (hx0 : x ≠ 0) : S.IsPrimitive x := by
  have hx' := (S.mem_L).1 hxL
  refine ⟨hx'.1, Nat.pos_of_ne_zero hx0, ?_⟩
  intro y z hy hz hyp hzp heq
  have hym := S.mult_le hy hyp
  have hzm := S.mult_le hz hzp
  have hc := q2_conductor_le_two_mul S hq
  omega

lemma q2_Pleft_eq_erase_zero (S : NS) (hq : S.q = 2) :
    S.Pleft = S.L.erase 0 := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Pleft).1 hx
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro h0
      subst h0
      have hp := (S.mem_primitives).1 hx'.1
      exact (Nat.lt_irrefl 0) hp.2.1
    · have hp := (S.mem_primitives).1 hx'.1
      exact (S.mem_L).2 ⟨hp.1, hx'.2⟩
  · intro hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hx0, hxL⟩ := hx
    exact (S.mem_Pleft).2
      ⟨(S.mem_primitives).2 (q2_mem_L_primitive hq hxL hx0), (S.mem_L).1 hxL |>.2⟩

lemma q2_Pleft_card (S : NS) (hq : S.q = 2) :
    S.Pleft.card = S.ell - 1 := by
  have hP := q2_Pleft_eq_erase_zero S hq
  have h0 := mem_L_zero S
  unfold ell
  rw [hP, Finset.card_erase_of_mem h0]

lemma q2_dq_le (S : NS) (hq : S.q = 2) :
    S.dq ≤ Nat.choose S.ell 2 := by
  have hsub := NumericalSemigroup.BoundedWilf.q2_Dq_subset_sum2_Pleft (S := S) hq
  have hcard : S.dq ≤ (NumericalSemigroup.BoundedWilf.sum2 S.Pleft).card := by
    unfold dq
    exact Finset.card_le_card hsub
  have hle := NumericalSemigroup.BoundedWilf.card_sum2_le S.Pleft
  have hpc := q2_Pleft_card S hq
  have hell : 1 ≤ S.ell := by
    unfold ell
    exact Finset.card_pos.mpr ⟨0, mem_L_zero S⟩
  have hchoose : S.Pleft.card + 1 = S.ell := by omega
  rw [hchoose] at hle
  exact le_trans hcard hle

lemma q2_ell3_edim_ge (S : NS) (hq : S.q = 2) (hell : S.ell = 3) :
    S.embeddingDim ≥ S.mult - 1 := by
  have hdq := q2_dq_le S hq
  have hpc := q2_Pleft_card S hq
  have hpq := S.p_q_add_dq
  have he := S.embeddingDim_eq_Pleft_add_pq
  rw [hell] at hdq hpc
  have hchoose : Nat.choose 3 2 = 3 := by decide
  rw [hchoose] at hdq
  norm_num at hpc
  omega

lemma q2_ell4_edim_ge (S : NS) (hq : S.q = 2) (hell : S.ell = 4) :
    S.embeddingDim ≥ S.mult - 3 := by
  have hdq := q2_dq_le S hq
  have hpc := q2_Pleft_card S hq
  have hpq := S.p_q_add_dq
  have he := S.embeddingDim_eq_Pleft_add_pq
  rw [hell] at hdq hpc
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hchoose] at hdq
  norm_num at hpc
  omega

lemma q2_ell3_conductor_ge16_edim_ge_seven (S : NS) (hq : S.q = 2)
    (hell : S.ell = 3) (hc : 16 ≤ S.conductor) :
    7 ≤ S.embeddingDim := by
  have hge := q2_ell3_edim_ge S hq hell
  have hc2 := q2_conductor_le_two_mul S hq
  have hm : 8 ≤ S.mult := by omega
  omega

/-! ## The `q = 3`, `ell = 4`, `c = 21` window -/

lemma mult_primitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hyp hzp heq
  have hym := S.mult_le hy hyp
  have hzm := S.mult_le hz hzp
  omega

lemma two_mul_mult_not_primitive (S : NS) :
    ¬ S.IsPrimitive (2 * S.mult) := by
  intro hp
  have h : 2 * S.mult = S.mult + S.mult := by ring
  exact hp.2.2 S.mult S.mult S.mult_mem S.mult_mem S.mult_pos S.mult_pos h

lemma q3_ell4_c21_z_data (S : NS) (hq : S.q = 3) (hell : S.ell = 4)
    (hc : S.conductor = 21) :
    ∃ z : ℕ, S.L = {0, S.mult, 2 * S.mult, z} ∧
      z ≠ 0 ∧ z ≠ S.mult ∧ z ≠ 2 * S.mult ∧
      S.IsPrimitive z ∧ S.Pleft = {S.mult, z} := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  have hq3 : 3 ≤ S.q := by omega
  have h0L : 0 ∈ S.L := mem_L_zero S
  have hmL : S.mult ∈ S.L := mult_mem_L_of_two_le_q S hq2
  have h2mL : 2 * S.mult ∈ S.L := mem_L_two_mul_of_three_le_q S hq3
  have hmpos := S.mult_pos
  have h0_not3 : (0 : ℕ) ∉ ({S.mult, 2 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> omega
  have hm_not3 : S.mult ∉ ({2 * S.mult} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcard3 : ({0, S.mult, 2 * S.mult} : Finset ℕ).card = 3 := by
    calc ({0, S.mult, 2 * S.mult} : Finset ℕ).card
        = ({S.mult, 2 * S.mult} : Finset ℕ).card + 1 :=
          Finset.card_insert_of_notMem h0_not3
      _ = ({2 * S.mult} : Finset ℕ).card + 1 + 1 := by
          rw [Finset.card_insert_of_notMem hm_not3]
      _ = 3 := by simp
  have hLcard : S.L.card = 4 := by
    unfold ell at hell
    exact hell
  have hlt : ({0, S.mult, 2 * S.mult} : Finset ℕ).card < S.L.card := by
    rw [hcard3, hLcard]
    norm_num
  obtain ⟨z, hzL, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hz0 : z ≠ 0 := by
    intro h
    apply hznot
    simp [h]
  have hzm : z ≠ S.mult := by
    intro h
    apply hznot
    simp [h]
  have hz2m : z ≠ 2 * S.mult := by
    intro h
    apply hznot
    simp [h]
  have hA : ({0, S.mult, 2 * S.mult, z} : Finset ℕ) ⊆ S.L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0L
    · exact hmL
    · exact h2mL
    · exact hzL
  have h0_not4 : (0 : ℕ) ∉ ({S.mult, 2 * S.mult, z} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by omega, by omega, ?_⟩
    intro h
    exact hz0 h.symm
  have hm_not4 : S.mult ∉ ({2 * S.mult, z} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨by omega, ?_⟩
    intro h
    exact hzm h.symm
  have h2m_not4 : 2 * S.mult ∉ ({z} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hz2m h.symm
  have hcard4 : ({0, S.mult, 2 * S.mult, z} : Finset ℕ).card = 4 := by
    calc ({0, S.mult, 2 * S.mult, z} : Finset ℕ).card
        = ({S.mult, 2 * S.mult, z} : Finset ℕ).card + 1 :=
          Finset.card_insert_of_notMem h0_not4
      _ = ({2 * S.mult, z} : Finset ℕ).card + 1 + 1 := by
          rw [Finset.card_insert_of_notMem hm_not4]
      _ = ({z} : Finset ℕ).card + 1 + 1 + 1 := by
          rw [Finset.card_insert_of_notMem h2m_not4]
      _ = 4 := by simp
  have hLset : S.L = {0, S.mult, 2 * S.mult, z} := by
    have hle : S.L.card ≤ ({0, S.mult, 2 * S.mult, z} : Finset ℕ).card := by
      rw [hLcard, hcard4]
    exact (Finset.eq_of_subset_of_card_le hA hle).symm
  have hzS : z ∈ S := ((S.mem_L).1 hzL).1
  have hzc : z < S.conductor := ((S.mem_L).1 hzL).2
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
  have hzgtm : S.mult < z := by
    have hle := S.mult_le hzS hzpos
    omega
  have hzlt21 : z < 21 := by simpa [hc] using hzc
  have hzprim : S.IsPrimitive z := by
    refine ⟨hzS, hzpos, ?_⟩
    intro y w hy hw hyp hwp heq
    have hylt : y < z := by omega
    have hwlt : w < z := by omega
    have hyL : y ∈ S.L := (S.mem_L).2 ⟨hy, by rw [hc]; omega⟩
    have hwL : w ∈ S.L := (S.mem_L).2 ⟨hw, by rw [hc]; omega⟩
    have hy3 : y = S.mult ∨ y = 2 * S.mult ∨ y = z := by
      rw [hLset] at hyL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyL
      rcases hyL with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hw3 : w = S.mult ∨ w = 2 * S.mult ∨ w = z := by
      rw [hLset] at hwL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
      rcases hwL with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hc3 : S.conductor ≤ 3 * S.mult := q3_conductor_le_three_mul S hq
    have h2m_lt_c : 2 * S.mult < S.conductor := q3_two_mul_lt_conductor S hq
    have hz_lt_3m : z < 3 * S.mult := by omega
    rcases hy3 with rfl | rfl | rfl <;> rcases hw3 with rfl | rfl | rfl <;> omega
  have hmprim : S.IsPrimitive S.mult := mult_primitive S
  have hmP : S.mult ∈ S.Pleft := by
    refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hmprim, ?_⟩
    exact ((S.mem_L).1 hmL).2
  have hzP : z ∈ S.Pleft :=
    (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hzprim, hzc⟩
  have hPset : S.Pleft = {S.mult, z} := by
    ext x
    constructor
    · intro hx
      have hx' := (S.mem_Pleft).1 hx
      have hxprim := (S.mem_primitives).1 hx'.1
      have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxprim.1, hx'.2⟩
      rw [hLset] at hxL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxL with h | h | h | h
      · exact absurd h hxprim.2.1.ne'
      · exact Or.inl h
      · exfalso
        apply two_mul_mult_not_primitive S
        rw [← h]
        exact hxprim
      · exact Or.inr h
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmP
      · exact hzP
  exact ⟨z, hLset, hz0, hzm, hz2m, hzprim, hPset⟩

lemma q3_ell4_c21_Dq_subset_four (S : NS) (z : ℕ) (hq : S.q = 3)
    (hLset : S.L = {0, S.mult, 2 * S.mult, z}) :
    S.Dq ⊆ {3 * S.mult, S.mult + z, 2 * S.mult + z, 2 * z} := by
  classical
  intro x hx
  have hxD := (S.mem_Dq).1 hx
  obtain ⟨hxS, hxin, hxnotprim⟩ := hxD
  have hxI := (S.inLevel_q_iff).1 hxin
  have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hxI.1
  have hdec : ∃ y w : ℕ, y ∈ S ∧ w ∈ S ∧ 0 < y ∧ 0 < w ∧ x = y + w := by
    by_contra hno
    apply hxnotprim
    rw [S.mem_primitives]
    refine ⟨hxS, hxpos, ?_⟩
    intro y w hy hw hyp hwp heq
    exact hno ⟨y, w, hy, hw, hyp, hwp, heq⟩
  obtain ⟨y, w, hyS, hwS, hyp, hwp, rfl⟩ := hdec
  have hylt : y < S.conductor := by
    by_contra hge
    have hge' : S.conductor ≤ y := Nat.le_of_not_gt hge
    have hwm := S.mult_le hwS hwp
    have : S.conductor + S.mult ≤ y + w := by omega
    omega
  have hwlt : w < S.conductor := by
    by_contra hge
    have hge' : S.conductor ≤ w := Nat.le_of_not_gt hge
    have hym := S.mult_le hyS hyp
    have : S.conductor + S.mult ≤ y + w := by omega
    omega
  have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hylt⟩
  have hwL : w ∈ S.L := (S.mem_L).2 ⟨hwS, hwlt⟩
  rw [hLset] at hyL hwL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyL hwL ⊢
  have h2m_lt_c : 2 * S.mult < S.conductor := q3_two_mul_lt_conductor S hq
  have hc3 : S.conductor ≤ 3 * S.mult := q3_conductor_le_three_mul S hq
  rcases hyL with rfl | rfl | rfl | rfl <;>
    rcases hwL with rfl | rfl | rfl | rfl
  all_goals
    try omega
    try (left; ring)
    try (right; left; ring)
    try (right; right; left; ring)
    try (right; right; right; ring)
    try (exfalso; omega)

lemma q3_ell4_c21_dq_le_four (S : NS) (hq : S.q = 3) (hell : S.ell = 4)
    (hc : S.conductor = 21) : S.dq ≤ 4 := by
  classical
  obtain ⟨z, hLset, hz0, hzm, hz2m, hzprim, hPset⟩ :=
    q3_ell4_c21_z_data S hq hell hc
  have hsub := q3_ell4_c21_Dq_subset_four S z hq hLset
  have hcard : S.dq ≤ ({3 * S.mult, S.mult + z, 2 * S.mult + z, 2 * z} : Finset ℕ).card := by
    unfold dq
    exact Finset.card_le_card hsub
  have hTcard : ({3 * S.mult, S.mult + z, 2 * S.mult + z, 2 * z} : Finset ℕ).card ≤ 4 := by
    simpa using (Finset.card_le_four (a := 3 * S.mult)
      (b := S.mult + z) (c := 2 * S.mult + z) (d := 2 * z))
  exact le_trans hcard hTcard

lemma q3_ell4_c21_dq_le_three_of_m_eq_seven (S : NS) (hq : S.q = 3)
    (hell : S.ell = 4) (hc : S.conductor = 21) (hm7 : S.mult = 7) :
    S.dq ≤ 3 := by
  classical
  obtain ⟨z, hLset, hz0, hzm, hz2m, hzprim, hPset⟩ :=
    q3_ell4_c21_z_data S hq hell hc
  have hTsub := q3_ell4_c21_Dq_subset_four S z hq hLset
  have hzL : z ∈ S.L := by rw [hLset]; simp
  have hzS : z ∈ S := ((S.mem_L).1 hzL).1
  have hzc : z < 21 := by simpa [hc] using ((S.mem_L).1 hzL).2
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz0
  have hzge : 7 ≤ z := by
    have hle := S.mult_le hzS hzpos
    omega
  have hz14 : z ≠ 14 := by
    intro h
    apply hz2m
    rw [h, hm7]
  by_cases hzle : z ≤ 13
  · -- eliminate the term `m + z = 7 + z <= 20 < c`
    let U : Finset ℕ := {3 * S.mult, 2 * S.mult + z, 2 * z}
    have hsubU : S.Dq ⊆ U := by
      intro x hx
      have hxT := hTsub hx
      have hxI := (S.inLevel_q_iff).1 ((S.mem_Dq).1 hx).2.1
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
      rcases hxT with h | h | h | h
      · exact Or.inl h
      · exfalso
        subst h
        omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hcard : S.dq ≤ U.card := by
      unfold dq
      exact Finset.card_le_card hsubU
    have hUcard : U.card ≤ 3 := by
      simpa [U] using (Finset.card_le_three (a := 3 * S.mult)
        (b := 2 * S.mult + z) (c := 2 * z))
    exact le_trans hcard hUcard
  · have hzge15 : 15 ≤ z := by omega
    let U : Finset ℕ := {3 * S.mult, S.mult + z}
    have hsubU : S.Dq ⊆ U := by
      intro x hx
      have hxT := hTsub hx
      have hxI := (S.inLevel_q_iff).1 ((S.mem_Dq).1 hx).2.1
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
      rcases hxT with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        subst h
        omega
      · exfalso
        subst h
        omega
    have hcard : S.dq ≤ U.card := by
      unfold dq
      exact Finset.card_le_card hsubU
    have hUcard : U.card ≤ 2 := by
      simpa [U] using (Finset.card_le_two (a := 3 * S.mult) (b := S.mult + z))
    omega

lemma q3_ell4_c21_edim_ge_six (S : NS) (hq : S.q = 3) (hell : S.ell = 4)
    (hc : S.conductor = 21) : 6 ≤ S.embeddingDim := by
  classical
  obtain ⟨z, hLset, hz0, hzm, hz2m, hzprim, hPset⟩ :=
    q3_ell4_c21_z_data S hq hell hc
  have hPcard : S.Pleft.card = 2 := by
    rw [hPset, Finset.card_pair]
    intro h
    exact hzm h.symm
  have he := S.embeddingDim_eq_Pleft_add_pq
  have hpq := S.p_q_add_dq
  have hc3 := q3_conductor_le_three_mul S hq
  have h2m := q3_two_mul_lt_conductor S hq
  have hmge7 : 7 ≤ S.mult := by omega
  by_cases hm7 : S.mult = 7
  · have hdq3 := q3_ell4_c21_dq_le_three_of_m_eq_seven S hq hell hc hm7
    omega
  · have hdq4 := q3_ell4_c21_dq_le_four S hq hell hc
    have hmge8 : 8 ≤ S.mult := by omega
    omega

lemma q3_ell4_c21_edim_ge_eight_of_q_two
    (S : NS) (hq : S.q = 2) (hell : S.ell = 4) (hc : S.conductor = 21) :
    8 ≤ S.embeddingDim := by
  have hge := q2_ell4_edim_ge S hq hell
  have hc2 := q2_conductor_le_two_mul S hq
  have hm : 11 ≤ S.mult := by omega
  omega

end Paper29Windows
end NumericalSemigroup
