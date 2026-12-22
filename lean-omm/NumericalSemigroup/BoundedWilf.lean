import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.AperyDiagram

/-!
# Unconditional bounded Wilf: depths `q <= 2`

We prove Wilf's inequality `W(S) >= 0` unconditionally for every numerical
semigroup of depth `q <= 2` (equivalently `|L| <= 2`), on both the project
`NS` base and the axioms-first TauCeti `AddSubmonoid ℕ` base.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace BoundedWilf

section Q2

variable {S : NS}

lemma q2_mult_lt_conductor (hq : S.q = 2) : S.mult < S.conductor := by
  have h := S.conductor_add_rho
  rw [hq] at h
  have hr := S.rho_lt_mult
  omega

lemma q2_level_one_mem_iff (hq : S.q = 2) (x : ℕ) :
    x ∈ S.levelFinset 1 ↔ x ∈ S.L ∧ x ≠ 0 := by
  constructor
  · intro hx
    have h := (S.mem_levelFinset).1 hx
    refine ⟨(S.mem_L).2 ⟨h.1, ?_⟩, ?_⟩
    · unfold NS.inLevel at h
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hq] at hc
      omega
    · intro h0
      subst h0
      unfold NS.inLevel at h
      have hr := S.rho_lt_mult
      omega
  · rintro ⟨hxL, hx0⟩
    have h := (S.mem_L).1 hxL
    refine (S.mem_levelFinset).2 ⟨h.1, ?_⟩
    unfold NS.inLevel
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxm := S.mult_le h.1 hxpos
    have hc := S.conductor_eq_q_mul_sub_rho
    rw [hq] at hc
    constructor <;> omega

lemma q2_Pleft_eq_levelFinset_one (hq : S.q = 2) :
    S.Pleft = S.levelFinset 1 := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxprim.1, hx'.2⟩
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      exact Nat.lt_irrefl 0 hxprim.2.1
    exact (q2_level_one_mem_iff hq x).2 ⟨hxL, hx0⟩
  · intro hx
    have hx' := (S.mem_levelFinset).1 hx
    have hxS := hx'.1
    have hxL : x ∈ S.L := ((q2_level_one_mem_iff hq x).1 hx).1
    have hx0 : x ≠ 0 := ((q2_level_one_mem_iff hq x).1 hx).2
    have hxc : x < S.conductor := ((S.mem_L).1 hxL).2
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hprim : S.IsPrimitive x := by
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hyp hzp heq
      have hym := S.mult_le hy hyp
      have hzm := S.mult_le hz hzp
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hq] at hc
      omega
    exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, hxc⟩

lemma q2_L_eq_insert_zero_levelFinset_one (hq : S.q = 2) :
    S.L = insert 0 (S.levelFinset 1) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_insert]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr ((q2_level_one_mem_iff hq x).2 ⟨hx, hx0⟩)
  · intro hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | h
    · exact (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩
    · exact ((q2_level_one_mem_iff hq x).1 h).1

lemma q2_L_card_eq_one_add_Pleft (hq : S.q = 2) :
    S.L.card = S.Pleft.card + 1 := by
  rw [q2_Pleft_eq_levelFinset_one hq, q2_L_eq_insert_zero_levelFinset_one hq]
  rw [Finset.card_insert_of_notMem]
  intro h0
  have h := (q2_level_one_mem_iff hq 0).1 h0
  exact h.2 rfl

noncomputable def sym2Sum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => a + b, Nat.add_comm⟩

lemma sym2Sum_mk (a b : ℕ) : sym2Sum s(a, b) = a + b := by
  simp [sym2Sum, Sym2.lift_mk]

noncomputable def sum2 (A : Finset ℕ) : Finset ℕ :=
  A.sym2.image sym2Sum

lemma card_sum2_le (A : Finset ℕ) :
    (sum2 A).card ≤ Nat.choose (A.card + 1) 2 := by
  rw [← Finset.card_sym2 A]
  exact Finset.card_image_le

lemma q2_Dq_subset_sum2_Pleft (hq : S.q = 2) :
    S.Dq ⊆ sum2 S.Pleft := by
  intro x hx
  have hxD := (S.mem_Dq).1 hx
  obtain ⟨hxS, hxin, hxnotprim⟩ := hxD
  have hc := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hc
  rw [hq] at hxin
  have hxge : S.conductor ≤ x := by
    unfold NS.inLevel at hxin
    omega
  have hxlt : x < S.conductor + S.mult := by
    unfold NS.inLevel at hxin
    omega
  have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hxge
  have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra hno
    apply hxnotprim
    rw [S.mem_primitives]
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hyp hzp heq
    exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
  obtain ⟨y, z, hyS, hzS, hyp, hzp, hsum⟩ := hdecomp
  have hym := S.mult_le hyS hyp
  have hzm := S.mult_le hzS hzp
  have hylt : y < S.conductor := by omega
  have hzlt : z < S.conductor := by omega
  have hyP : y ∈ S.Pleft := by
    have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hylt⟩
    have hy0 : y ≠ 0 := Nat.pos_iff_ne_zero.mp hyp
    rw [q2_Pleft_eq_levelFinset_one hq]
    exact (q2_level_one_mem_iff hq y).2 ⟨hyL, hy0⟩
  have hzP : z ∈ S.Pleft := by
    have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzS, hzlt⟩
    have hz0 : z ≠ 0 := Nat.pos_iff_ne_zero.mp hzp
    rw [q2_Pleft_eq_levelFinset_one hq]
    exact (q2_level_one_mem_iff hq z).2 ⟨hzL, hz0⟩
  have hmem : s(y, z) ∈ S.Pleft.sym2 := by
    rw [Finset.mk_mem_sym2_iff]
    exact ⟨hyP, hzP⟩
  refine Finset.mem_image.2 ⟨s(y, z), hmem, ?_⟩
  rw [sym2Sum_mk, hsum]

lemma q2_dq_le (hq : S.q = 2) :
    S.dq ≤ Nat.choose (S.Pleft.card + 1) 2 := by
  have hsub := q2_Dq_subset_sum2_Pleft (S := S) hq
  have hcard : S.dq ≤ (sum2 S.Pleft).card := by
    simpa [NS.dq] using Finset.card_le_card hsub
  exact le_trans hcard (card_sum2_le S.Pleft)

theorem W0_ge_rho_q2 (hq : S.q = 2) :
    (S.rho : ℤ) ≤ S.W0 := by
  have hL := q2_L_card_eq_one_add_Pleft (S := S) hq
  have hdq := q2_dq_le (S := S) hq
  have hdqZ : (S.dq : ℤ) ≤ (Nat.choose (S.Pleft.card + 1) 2 : ℤ) := by
    exact_mod_cast hdq
  have hchoose : 2 * (Nat.choose (S.Pleft.card + 1) 2 : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) + 1) := by
    have hnat : 2 * Nat.choose (S.Pleft.card + 1) 2 =
        (S.Pleft.card + 1) * S.Pleft.card := by
      rw [Nat.choose_two_right]
      have hk : S.Pleft.card + 1 - 1 = S.Pleft.card := by omega
      rw [hk]
      exact Nat.mul_div_cancel' (by simpa [mul_comm] using Nat.two_dvd_mul_add_one S.Pleft.card)
    have hcast : (2 * Nat.choose (S.Pleft.card + 1) 2 : ℕ) =
        ((S.Pleft.card + 1) * S.Pleft.card : ℕ) := hnat
    have hZ : (2 : ℤ) * (Nat.choose (S.Pleft.card + 1) 2 : ℤ) =
        ((S.Pleft.card : ℤ) + 1) * (S.Pleft.card : ℤ) := by
      exact_mod_cast hcast
    linarith
  have hLZ : (S.L.card : ℤ) = (S.Pleft.card : ℤ) + 1 := by
    rw [hL]; push_cast; ring
  have h2dq : (2 : ℤ) * (S.dq : ℤ) ≤
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hdqZ (by norm_num : (0 : ℤ) ≤ 2)
    linarith [h, hchoose]
  unfold NS.W0
  rw [hq, hLZ]
  norm_num
  linarith [h2dq]

theorem wilf_nonneg_q2 (hq : S.q = 2) : 0 ≤ S.W := by
  have hW0 : 0 ≤ S.W0 := by
    have h := W0_ge_rho_q2 (S := S) hq
    have hr : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    linarith
  exact FinalConditional.W_nonneg_of_W0_nonneg S hW0

end Q2

/-! ## The `q = 1` case -/

section Q1

variable {S : NS}

lemma q1_conductor_eq_mult (hq : S.q = 1) : S.conductor = S.mult := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hq] at h
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hle : S.mult ≤ S.conductor := by
    have hc := S.conductor_mem
    have hcp := S.conductor_pos
    exact S.mult_le hc hcp
  omega

lemma q1_L_eq_singleton (hq : S.q = 1) : S.L = {0} := by
  ext x
  rw [NS.mem_L, Finset.mem_singleton]
  have hc := q1_conductor_eq_mult hq
  constructor
  · rintro ⟨hxS, hxc⟩
    by_contra hx0
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxm := S.mult_le hxS hxpos
    omega
  · rintro rfl
    exact ⟨S.zero_mem, S.conductor_pos⟩

lemma q1_Pleft_eq_empty (hq : S.q = 1) : S.Pleft = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hx' := (S.mem_Pleft).1 hx
  have hxprim := (S.mem_primitives).1 hx'.1
  have hxm := S.mult_le hxprim.1 hxprim.2.1
  have hc := q1_conductor_eq_mult hq
  omega

lemma q1_Dq_eq_empty (hq : S.q = 1) : S.Dq = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hx' := (S.mem_Dq).1 hx
  obtain ⟨hxS, hxin, hxnotprim⟩ := hx'
  have hc := q1_conductor_eq_mult hq
  rw [hq] at hxin
  have hxpos : 0 < x := by
    unfold NS.inLevel at hxin
    have hr := S.rho_lt_mult
    omega
  have hxm := S.mult_le hxS hxpos
  have hxge : S.conductor ≤ x := by rw [hc]; exact hxm
  have hxlt : x < S.conductor + S.mult := by
    unfold NS.inLevel at hxin
    omega
  apply hxnotprim
  rw [S.mem_primitives]
  refine ⟨hxS, hxpos, ?_⟩
  intro y z hy hz hyp hzp heq
  have hym := S.mult_le hy hyp
  have hzm := S.mult_le hz hzp
  have hc' := q1_conductor_eq_mult hq
  omega

theorem W0_eq_zero_q1 (hq : S.q = 1) : S.W0 = 0 := by
  have hL := q1_L_eq_singleton hq
  have hP := q1_Pleft_eq_empty hq
  have hD := q1_Dq_eq_empty hq
  have hrho : S.rho = 0 := by
    have h := S.conductor_add_rho
    rw [hq, one_mul, q1_conductor_eq_mult hq] at h
    omega
  unfold NS.W0 NS.dq
  rw [hL, hP, hD, hrho]
  simp

theorem wilf_nonneg_q1 (hq : S.q = 1) : 0 ≤ S.W := by
  have hW0 : 0 ≤ S.W0 := by rw [W0_eq_zero_q1 hq]
  exact FinalConditional.W_nonneg_of_W0_nonneg S hW0

end Q1

theorem wilf_nonneg_q_le_two (S : NS) (hq : S.q ≤ 2) : 0 ≤ S.W := by
  have hpos := S.q_pos
  have hqcases : S.q = 1 ∨ S.q = 2 := by omega
  rcases hqcases with h1 | h2
  · exact wilf_nonneg_q1 (S := S) h1
  · exact wilf_nonneg_q2 (S := S) h2

/-! ## Transport to the TauCeti `AddSubmonoid ℕ` base -/

theorem wilf_nonneg_q_le_two_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S ≤ 2) : 0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · let T := TauCetiPath.toNS S hS htop
    have hqT : T.q ≤ 2 := by
      rw [TauCetiPath.q_toNS S hS htop]
      exact hq
    have hW := wilf_nonneg_q_le_two T hqT
    have hWeq : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rwa [hWeq] at hW

theorem wilf_nonneg_q_le_two_tauCeti' (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 1 ∨ TauCetiPath.q S = 2) : 0 ≤ TauCetiPath.W S :=
  wilf_nonneg_q_le_two_tauCeti S hS (by omega)

#print axioms wilf_nonneg_q_le_two
#print axioms wilf_nonneg_q_le_two_tauCeti

lemma mult_le_q_mul (S : NS) : S.mult ≤ S.q * S.mult := by
  have h := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q by have := S.q_pos; omega)
  simpa using h

lemma conductor_add_mult_eq (S : NS) :
    S.conductor + S.mult = (S.q + 1) * S.mult - S.rho := by
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hle := mult_le_q_mul S
  have hq1 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
  omega

lemma q_sub_one_mul_add (S : NS) :
    (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
  have hq : S.q = (S.q - 1) + 1 := by have := S.q_pos; omega
  calc (S.q - 1) * S.mult + S.mult = ((S.q - 1) + 1) * S.mult := by
        rw [add_mul, one_mul]
    _ = S.q * S.mult := by rw [← hq]

lemma q_sub_one_mul_lt_conductor (S : NS) :
    (S.q - 1) * S.mult < S.conductor := by
  have hqm : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
    have hq : S.q = (S.q - 1) + 1 := by have := S.q_pos; omega
    calc (S.q - 1) * S.mult + S.mult = ((S.q - 1) + 1) * S.mult := by
          rw [add_mul, one_mul]
      _ = S.q * S.mult := by rw [← hq]
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  omega


/-! ## Symmetric numerical semigroups -/

section Symmetric

/-- A numerical semigroup is symmetric when its carrier is invariant under the
reflection `x ↦ F - x` around the Frobenius number, equivalently
`x ∈ S ↔ c - 1 - x ∉ S` for `x < c`.  We use the conductor form, which works
on both bases without subtraction truncation issues. -/
def IsSymmetric (S : NS) : Prop :=
  ∀ x : ℕ, x < S.conductor → (x ∈ S ↔ S.conductor - 1 - x ∉ S)

lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  by_contra h
  have hm1 : S.mult = 1 := by
    have := S.mult_pos
    omega
  have hall : ∀ n : ℕ, n ∈ S := by
    intro n
    have h := S.mul_mult_mem n
    simpa [hm1] using h
  have hgap := S.gapsFinset_nonempty
  obtain ⟨g, hg⟩ := hgap
  exact (S.mem_gapsFinset).1 hg (hall g)

lemma two_le_embeddingDim (S : NS) : 2 ≤ S.embeddingDim := by
  have hmprim : S.mult ∈ S.primitives :=
    (S.mem_primitives).2 (AperyDiagram.mult_mem_primitives_aux S)
  have hpos : 0 < S.embeddingDim := Finset.card_pos.mpr ⟨S.mult, hmprim⟩
  by_contra hle
  have he1 : S.embeddingDim = 1 := by omega
  have hprim_eq : S.primitives = {S.mult} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmprim, ?_⟩
    intro x hx
    by_contra hxne
    have hsub : ({S.mult, x} : Finset ℕ) ⊆ S.primitives := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hmprim
      · exact hx
    have hcard2 : ({S.mult, x} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact hxne h.symm
    have hcard : 2 ≤ S.embeddingDim := by
      rw [← hcard2]
      exact Finset.card_le_card hsub
    omega
  have hm2 := mult_ge_two S
  have hdiv : ∀ n ∈ S, 0 < n → S.mult ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hnS hnpos
      by_cases hprim : S.IsPrimitive n
      · have hnmem : n ∈ S.primitives := (S.mem_primitives).2 hprim
        have hn_eq : n = S.mult := by
          have := hprim_eq ▸ hnmem
          simpa using this
        exact ⟨1, by omega⟩
      · rw [NS.IsPrimitive] at hprim
        push Not at hprim
        obtain ⟨y, z, hyS, hzS, hyp, hzp, heq⟩ := hprim hnS hnpos
        have hylt : y < n := by omega
        have hzlt : z < n := by omega
        obtain ⟨a, ha⟩ := ih y hylt hyS hyp
        obtain ⟨b, hb⟩ := ih z hzlt hzS hzp
        exact ⟨a + b, by rw [heq, ha, hb, Nat.mul_add]⟩
  obtain ⟨N, hN⟩ := S.mem_of_ge
  let n := S.mult * (N + 1)
  have hn_ge : N ≤ n := by
    have h1 : 2 * (N + 1) ≤ S.mult * (N + 1) :=
      Nat.mul_le_mul_right (N + 1) hm2
    have h2 : N ≤ 2 * (N + 1) := by omega
    calc N ≤ 2 * (N + 1) := h2
      _ ≤ S.mult * (N + 1) := h1
      _ = n := rfl
  have hnS : n ∈ S := hN n hn_ge
  have hn1S : n + 1 ∈ S := hN (n + 1) (by omega)
  have hnp : 0 < n := Nat.mul_pos S.mult_pos (Nat.succ_pos N)
  have hn1p : 0 < n + 1 := by omega
  obtain ⟨a, ha⟩ := hdiv n hnS hnp
  obtain ⟨b, hb⟩ := hdiv (n + 1) hn1S hn1p
  have hdvd1 : S.mult ∣ n := ⟨a, ha⟩
  have hdvd2 : S.mult ∣ n + 1 := ⟨b, hb⟩
  have hm_dvd_one : S.mult ∣ 1 := by
    have h1 : S.mult ∣ (n + 1) - n := Nat.dvd_sub hdvd2 hdvd1
    have hsub : (n + 1) - n = 1 := by omega
    rwa [hsub] at h1
  have : S.mult ≤ 1 := Nat.le_of_dvd (by norm_num) hm_dvd_one
  omega

lemma IsSymmetric.card_L_eq_genus {S : NS} (hsym : IsSymmetric S) :
    S.L.card = S.genus := by
  classical
  have hmap : S.gapsFinset = S.L.image (fun x => S.conductor - 1 - x) := by
    ext y
    rw [S.mem_gapsFinset, Finset.mem_image]
    constructor
    · intro hygap
      have hyF : y ≤ S.frob := S.le_frob hygap
      have hyc : y < S.conductor := by unfold NS.conductor; omega
      refine ⟨S.conductor - 1 - y, ?_, ?_⟩
      · rw [S.mem_L]
        have hsub : S.conductor - 1 - (S.conductor - 1 - y) = y := by omega
        have h := hsym (S.conductor - 1 - y) (by omega)
        rw [hsub] at h
        exact ⟨h.mpr hygap, by omega⟩
      · omega
    · rintro ⟨x, hxL, rfl⟩
      have hx := (S.mem_L).1 hxL
      have h := hsym x hx.2
      exact h.mp hx.1
  have hinj : Set.InjOn (fun x => S.conductor - 1 - x) (↑S.L : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ∈ S.L := by simpa using hx
    have hy' : y ∈ S.L := by simpa using hy
    have hxlt : x < S.conductor := ((S.mem_L).1 hx').2
    have hylt : y < S.conductor := ((S.mem_L).1 hy').2
    dsimp at hxy
    omega
  unfold NS.genus
  rw [hmap, Finset.card_image_of_injOn hinj]

lemma L_card_add_genus_eq_conductor (S : NS) :
    S.L.card + S.genus = S.conductor := by
  classical
  have hfilter : (Finset.range S.conductor).filter (fun n => n ∈ S) = S.L := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, NS.mem_L]
    tauto
  have hfilter2 : (Finset.range S.conductor).filter (fun n => n ∉ S) = S.gapsFinset := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, S.mem_gapsFinset]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      exact ⟨Nat.lt_succ_of_le (S.le_frob h), h⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range S.conductor) (p := fun n => n ∈ S)
  rw [hfilter, hfilter2, Finset.card_range] at h
  unfold NS.genus
  omega

/-- **Wilf for symmetric numerical semigroups.**  If `S` is symmetric then
`|L| = g` and `c = 2g`, so `W = g (e - 2) >= 0` as `e >= 2`. -/
theorem wilf_nonneg_of_symmetric {S : NS} (hsym : IsSymmetric S) : 0 ≤ S.W := by
  have hLg := IsSymmetric.card_L_eq_genus hsym
  have hpart := L_card_add_genus_eq_conductor S
  have he := two_le_embeddingDim S
  have hc2 : S.conductor = 2 * S.genus := by omega
  unfold NS.W
  have hLZ : (S.L.card : ℤ) = (S.genus : ℤ) := by exact_mod_cast hLg
  have hcZ : (S.conductor : ℤ) = 2 * (S.genus : ℤ) := by exact_mod_cast hc2
  have heZ : (2 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he
  have hgZ : (0 : ℤ) ≤ (S.genus : ℤ) := by positivity
  rw [hLZ, hcZ]
  have hprod : (0 : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.genus : ℤ) :=
    mul_nonneg (by linarith) hgZ
  nlinarith

end Symmetric

/-! ## TauCeti versions -/

section TauCetiSymmetric

/-- Conductor-form symmetry on the `AddSubmonoid ℕ` base. -/
def IsSymmetricTC (S : AddSubmonoid ℕ) : Prop :=
  ∀ x : ℕ, x < S.numericalConductor →
    (x ∈ S ↔ S.numericalConductor - 1 - x ∉ S)

lemma IsSymmetricTC.toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (hsym : IsSymmetricTC S) :
    IsSymmetric (TauCetiPath.toNS S hS hproper) := by
  intro x hx
  have hc : (TauCetiPath.toNS S hS hproper).conductor = S.numericalConductor := by
    rw [← NS.conductor_toAddSubmonoid (TauCetiPath.toNS S hS hproper),
      TauCetiPath.toAddSubmonoid_toNS]
    rfl
  have hx' : x < S.numericalConductor := by rwa [hc] at hx
  have hmem : x ∈ (TauCetiPath.toNS S hS hproper) ↔ x ∈ S := by
    rw [← NS.mem_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper),
      TauCetiPath.toAddSubmonoid_toNS]
  have hmem2 : (TauCetiPath.toNS S hS hproper).conductor - 1 - x ∉
      (TauCetiPath.toNS S hS hproper) ↔ S.numericalConductor - 1 - x ∉ S := by
    rw [hc, ← NS.mem_toAddSubmonoid (S := TauCetiPath.toNS S hS hproper),
      TauCetiPath.toAddSubmonoid_toNS]
  rw [hmem, hmem2]
  exact hsym x hx'

theorem wilf_nonneg_of_symmetric_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hsym : IsSymmetricTC S) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · let T := TauCetiPath.toNS S hS htop
    have hsymT : IsSymmetric T := IsSymmetricTC.toNS S hS htop hsym
    have hW := wilf_nonneg_of_symmetric (S := T) hsymT
    have hWeq : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rwa [hWeq] at hW

#print axioms wilf_nonneg_of_symmetric
#print axioms wilf_nonneg_of_symmetric_tauCeti

end TauCetiSymmetric

/-! ## The `|L| = 3` case (necessarily `q = 3`) -/

section LThree

variable {S : NS}

lemma q3_L_set_of_card_three (hq : S.q = 3) (hL3 : S.L.card = 3) :
    S.L = {0, S.mult, 2 * S.mult} := by
  classical
  have hc := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hc
  have hr := S.rho_lt_mult
  have hm2 := mult_ge_two S
  have hc_gt : 2 * S.mult < S.conductor := by omega
  have hsub : ({0, S.mult, 2 * S.mult} : Finset ℕ) ⊆ S.L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩
    · refine (S.mem_L).2 ⟨S.mult_mem, ?_⟩
      omega
    · have h2m : 2 * S.mult ∈ S := by
        have h := S.add_mem S.mult_mem S.mult_mem
        have he : 2 * S.mult = S.mult + S.mult := by ring
        rwa [he]
      exact (S.mem_L).2 ⟨h2m, hc_gt⟩
  have hcardT : ({0, S.mult, 2 * S.mult} : Finset ℕ).card = 3 := by
    have h0 : (0 : ℕ) ∉ ({S.mult, 2 * S.mult} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hm : S.mult ∉ ({2 * S.mult} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    calc ({0, S.mult, 2 * S.mult} : Finset ℕ).card
        = ({S.mult, 2 * S.mult} : Finset ℕ).card + 1 :=
          Finset.card_insert_of_notMem h0
      _ = ({2 * S.mult} : Finset ℕ).card + 1 + 1 := by
          rw [Finset.card_insert_of_notMem hm]
      _ = 3 := by simp
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma q3_L_card_three_Dq_eq_singleton (hq : S.q = 3) (hL3 : S.L.card = 3) :
    S.Dq = {3 * S.mult} := by
  classical
  have hLset := q3_L_set_of_card_three hq hL3
  have hc := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hc
  have hr := S.rho_lt_mult
  have hm2 := mult_ge_two S
  have hc_gt : 2 * S.mult < S.conductor := by omega
  have hc_le : S.conductor ≤ 3 * S.mult := by omega
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have hxD := (S.mem_Dq).1 hx
    obtain ⟨hxS, hxin, hxnotprim⟩ := hxD
    rw [hq] at hxin
    have hxge : S.conductor ≤ x := by
      unfold NS.inLevel at hxin
      omega
    have hxlt : x < S.conductor + S.mult := by
      unfold NS.inLevel at hxin
      omega
    have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hxge
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra hno
      apply hxnotprim
      rw [S.mem_primitives]
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hyp hzp heq
      exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
    obtain ⟨y, z, hyS, hzS, hyp, hzp, heq⟩ := hdecomp
    have hzm := S.mult_le hzS hzp
    have hym := S.mult_le hyS hyp
    have hyc : y < S.conductor := by omega
    have hzc : z < S.conductor := by omega
    have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hyc⟩
    have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzS, hzc⟩
    rw [hLset] at hyL hzL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyL hzL
    rcases hyL with hy0 | hym_eq | hy2
    · omega
    · rcases hzL with hz0 | hzm_eq | hz2
      · omega
      · omega
      · omega
    · rcases hzL with hz0 | hzm_eq | hz2
      · omega
      · omega
      · omega
  · intro hx
    subst hx
    have h2m : 2 * S.mult ∈ S := by
      have h := S.add_mem S.mult_mem S.mult_mem
      have he : 2 * S.mult = S.mult + S.mult := by ring
      rwa [he]
    have h3mS : 3 * S.mult ∈ S := by
      have h := S.add_mem S.mult_mem h2m
      have he : S.mult + 2 * S.mult = 3 * S.mult := by ring
      rwa [he] at h
    have hxin : S.inLevel S.q (3 * S.mult) := by
      rw [hq]
      unfold NS.inLevel
      constructor <;> omega
    have hnotprim : 3 * S.mult ∉ S.primitives := by
      intro hp
      have hp' := (S.mem_primitives).1 hp
      exact hp'.2.2 S.mult (2 * S.mult) S.mult_mem h2m S.mult_pos (by positivity) (by ring)
    exact (S.mem_Dq).2 ⟨h3mS, hxin, hnotprim⟩

lemma q3_L_card_three_Pleft_card (hq : S.q = 3) (hL3 : S.L.card = 3) :
    S.Pleft.card = 1 := by
  classical
  have hLset := q3_L_set_of_card_three hq hL3
  have hc := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hc
  have hr := S.rho_lt_mult
  have hm2 := mult_ge_two S
  have hmP : S.mult ∈ S.Pleft := by
    refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2
      (AperyDiagram.mult_mem_primitives_aux S), ?_⟩
    omega
  have hPsub : S.Pleft ⊆ {S.mult} := by
    intro x hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxprim.1, hx'.2⟩
    rw [hLset] at hxL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with h0 | hm | h2m
    · subst h0
      exact absurd hxprim.2.1 (by simp)
    · simp [hm]
    · exfalso
      exact hxprim.2.2 S.mult S.mult S.mult_mem S.mult_mem S.mult_pos S.mult_pos
        (by omega)
  have hPeq : S.Pleft = {S.mult} :=
    Finset.Subset.antisymm hPsub (Finset.singleton_subset_iff.mpr hmP)
  rw [hPeq]
  simp

theorem wilf_nonneg_q3_L_card_three (hq : S.q = 3) (hL3 : S.L.card = 3) :
    0 ≤ S.W := by
  have hP := q3_L_card_three_Pleft_card hq hL3
  have hD := q3_L_card_three_Dq_eq_singleton hq hL3
  have hW0 : 0 ≤ S.W0 := by
    unfold NS.W0 NS.dq
    rw [hq, hL3, hP, hD]
    simp
  exact FinalConditional.W_nonneg_of_W0_nonneg S hW0

theorem wilf_nonneg_L_card_le_three (hL : S.L.card ≤ 3) : 0 ≤ S.W := by
  have hqle := FinalConditional.L_card_ge_q S
  have hqpos := S.q_pos
  by_cases hq2 : S.q ≤ 2
  · exact wilf_nonneg_q_le_two S hq2
  · have hq3 : S.q = 3 := by omega
    exact wilf_nonneg_q3_L_card_three (S := S) hq3 (by omega)

end LThree

/-! ## TauCeti versions for `|L| <= 3` -/

theorem wilf_nonneg_L_card_le_three_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hL : (TauCetiPath.L S).card ≤ 3) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · let T := TauCetiPath.toNS S hS htop
    have hLT : T.L.card ≤ 3 := by
      have h : T.L = TauCetiPath.L S := by
        rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      rwa [h]
    have hW := wilf_nonneg_L_card_le_three (S := T) hLT
    have hWeq : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rwa [hWeq] at hW

#print axioms wilf_nonneg_L_card_le_three
#print axioms wilf_nonneg_L_card_le_three_tauCeti

/-! ## The minimal-cardinality case `|L| = q` for every depth `q` -/

section LEqQ

variable {S : NS}

lemma L_eq_multiples_of_card_eq_q (hL : S.L.card = S.q) :
    S.L = (Finset.range S.q).image (fun j => j * S.mult) := by
  classical
  have hm := S.mult_pos
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hqpos := S.q_pos
  have hcgt := q_sub_one_mul_lt_conductor S
  have hsub : (Finset.range S.q).image (fun j => j * S.mult) ⊆ S.L := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    refine (S.mem_L).2 ⟨S.mul_mult_mem j, ?_⟩
    have hle : j * S.mult ≤ (S.q - 1) * S.mult :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcard : ((Finset.range S.q).image (fun j => j * S.mult)).card = S.q := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Nat.eq_of_mul_eq_mul_right hm hab
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma Pleft_eq_singleton_of_card_eq_q (hL : S.L.card = S.q) (hq2 : 2 ≤ S.q) :
    S.Pleft = {S.mult} := by
  classical
  have hLset := L_eq_multiples_of_card_eq_q hL
  have hm := S.mult_pos
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hmP : S.mult ∈ S.Pleft := by
    refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2
      (AperyDiagram.mult_mem_primitives_aux S), ?_⟩
    have hle : S.mult ≤ (S.q - 1) * S.mult := by
      have h := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q - 1 by omega)
      simpa using h
    have hcgt := q_sub_one_mul_lt_conductor S
    omega
  have hsub : S.Pleft ⊆ {S.mult} := by
    intro x hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxprim.1, hx'.2⟩
    rw [hLset] at hxL
    rw [Finset.mem_image] at hxL
    obtain ⟨j, hj, rfl⟩ := hxL
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_singleton]
    by_cases hj1 : j = 1
    · subst hj1
      simp
    · exfalso
      by_cases hj0 : j = 0
      · subst hj0
        exact absurd hxprim.2.1 (by simp)
      · have hj2 : 2 ≤ j := by omega
        have hdecomp : j * S.mult = S.mult + (j - 1) * S.mult := by
          have hq : j = (j - 1) + 1 := by omega
          calc j * S.mult = ((j - 1) + 1) * S.mult := by
                nth_rewrite 1 [hq]
                rfl
            _ = (j - 1) * S.mult + S.mult := by rw [add_mul, one_mul]
            _ = S.mult + (j - 1) * S.mult := by rw [add_comm]
        exact (hxprim.2.2 S.mult ((j - 1) * S.mult) S.mult_mem
          (S.mul_mult_mem (j - 1)) S.mult_pos
          (Nat.mul_pos (by omega) hm) hdecomp).elim
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmP)

lemma Dq_eq_singleton_of_card_eq_q (hL : S.L.card = S.q) (hq2 : 2 ≤ S.q) :
    S.Dq = {S.q * S.mult} := by
  classical
  have hLset := L_eq_multiples_of_card_eq_q hL
  have hm := S.mult_pos
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hqpos := S.q_pos
  have hcgt := q_sub_one_mul_lt_conductor S
  have hcle : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have hxD := (S.mem_Dq).1 hx
    obtain ⟨hxS, hxin, hxnotprim⟩ := hxD
    have hxge : S.conductor ≤ x := by
      unfold NS.inLevel at hxin
      omega
    have hxlt : x < S.conductor + S.mult := by
      unfold NS.inLevel at hxin
      rw [conductor_add_mult_eq S]
      exact hxin.2
    have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hxge
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra hno
      apply hxnotprim
      rw [S.mem_primitives]
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hyp hzp heq
      exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
    obtain ⟨y, z, hyS, hzS, hyp, hzp, heq⟩ := hdecomp
    have hym := S.mult_le hyS hyp
    have hzm := S.mult_le hzS hzp
    have hyc : y < S.conductor := by omega
    have hzc : z < S.conductor := by omega
    have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hyc⟩
    have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzS, hzc⟩
    rw [hLset] at hyL hzL
    rw [Finset.mem_image] at hyL hzL
    obtain ⟨a, ha, rfl⟩ := hyL
    obtain ⟨b, hb, rfl⟩ := hzL
    rw [Finset.mem_range] at ha hb
    have hxeq : x = (a + b) * S.mult := by rw [heq, add_mul]
    have ha1 : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      subst ha0
      simp at hyp
    have hb1 : 1 ≤ b := by
      by_contra h
      have hb0 : b = 0 := by omega
      subst hb0
      simp at hzp
    have hge1 : (S.q - 1) * S.mult < (a + b) * S.mult := by
      rw [← hxeq]
      exact lt_of_lt_of_le hcgt hxge
    have hlt1 : (a + b) * S.mult < (S.q + 1) * S.mult := by
      rw [← hxeq]
      have hcle := S.conductor_le_q_mul
      have hmul : S.q * S.mult + S.mult = (S.q + 1) * S.mult := by ring
      omega
    have hab1 : S.q - 1 < a + b := Nat.lt_of_mul_lt_mul_right hge1
    have hab2 : a + b < S.q + 1 := Nat.lt_of_mul_lt_mul_right hlt1
    have hab : a + b = S.q := by omega
    rw [hxeq, hab]
  · intro hx
    subst hx
    have hmemS : S.q * S.mult ∈ S := S.mul_mult_mem S.q
    have hxin : S.inLevel S.q (S.q * S.mult) := by
      unfold NS.inLevel
      have hr := S.rho_lt_mult
      have hq1 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
      constructor
      · exact Nat.sub_le _ _
      · omega
    have hnotprim : S.q * S.mult ∉ S.primitives := by
      intro hp
      have hp' := (S.mem_primitives).1 hp
      have hqm : S.mult + (S.q - 1) * S.mult = S.q * S.mult := by
        calc S.mult + (S.q - 1) * S.mult = ((S.q - 1) + 1) * S.mult := by
              rw [add_mul, one_mul, add_comm]
          _ = S.q * S.mult := by
              have hq : S.q = (S.q - 1) + 1 := by omega
              conv_rhs => rw [hq]
      exact hp'.2.2 S.mult ((S.q - 1) * S.mult) S.mult_mem
        (S.mul_mult_mem (S.q - 1)) S.mult_pos
        (Nat.mul_pos (by omega) hm) hqm.symm
    exact (S.mem_Dq).2 ⟨hmemS, hxin, hnotprim⟩

/-- **Wilf at minimal `|L| = q`.**  For every numerical semigroup with
`|L| = q`, `W_0 = rho >= 0` and hence `W >= 0`. -/
theorem wilf_nonneg_L_card_eq_q (hL : S.L.card = S.q) : 0 ≤ S.W := by
  have hqpos := S.q_pos
  by_cases hq1 : S.q = 1
  · exact wilf_nonneg_q1 (S := S) hq1
  · have hq2 : 2 ≤ S.q := by omega
    have hP := Pleft_eq_singleton_of_card_eq_q hL hq2
    have hD := Dq_eq_singleton_of_card_eq_q hL hq2
    have hW0 : 0 ≤ S.W0 := by
      unfold NS.W0 NS.dq
      rw [hL, hP, hD]
      simp
    exact FinalConditional.W_nonneg_of_W0_nonneg S hW0

end LEqQ

theorem wilf_nonneg_L_card_eq_q_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hL : (TauCetiPath.L S).card = TauCetiPath.q S) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · let T := TauCetiPath.toNS S hS htop
    have hLT : T.L.card = T.q := by
      have h1 : T.L = TauCetiPath.L S := by
        rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      have h2 : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
      rw [h1, h2]
      exact hL
    have hW := wilf_nonneg_L_card_eq_q (S := T) hLT
    have hWeq : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rwa [hWeq] at hW

#print axioms wilf_nonneg_L_card_eq_q
#print axioms wilf_nonneg_L_card_eq_q_tauCeti

/-! ## The next minimal case `|L| = q + 1` -/

section LSucc

variable {S : NS}

lemma multiples_image_mul_subset_L (S : NS) :
    (Finset.range S.q).image (fun j => j * S.mult) ⊆ S.L := by
  classical
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hcgt := q_sub_one_mul_lt_conductor S
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [Finset.mem_range] at hj
  refine (S.mem_L).2 ⟨S.mul_mult_mem j, ?_⟩
  have hle : j * S.mult ≤ (S.q - 1) * S.mult :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma multiples_image_mul_card (S : NS) :
    ((Finset.range S.q).image (fun j => j * S.mult)).card = S.q := by
  classical
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_right S.mult_pos hab

lemma exists_extra_of_L_card_eq_q_add_one (hL : S.L.card = S.q + 1) :
    ∃ x : ℕ,
      S.L = insert x ((Finset.range S.q).image (fun j => j * S.mult)) ∧
        x ∉ (Finset.range S.q).image (fun j => j * S.mult) := by
  classical
  let A := (Finset.range S.q).image (fun j => j * S.mult)
  have hAsub : A ⊆ S.L := multiples_image_mul_subset_L S
  have hAcard : A.card = S.q := multiples_image_mul_card S
  have hdiff : (S.L \ A).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hAsub
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  refine ⟨x, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      by_cases hyA : y ∈ A
      · exact Finset.mem_insert_of_mem hyA
      · have hyS : y ∈ S.L \ A := Finset.mem_sdiff.mpr ⟨hy, hyA⟩
        rw [hx] at hyS
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hyS))
    · intro hy
      rcases Finset.mem_insert.mp hy with hxy | hyA
      · rw [hxy]
        have hxS : x ∈ S.L \ A := by rw [hx]; simp
        exact (Finset.mem_sdiff.mp hxS).1
      · exact hAsub hyA
  · intro hxA
    have hxS : x ∈ S.L \ A := by rw [hx]; simp
    exact (Finset.mem_sdiff.mp hxS).2 hxA

variable {x : ℕ}

/-- Structural facts for the unique extra element `x` of `L` when `|L| = q + 1`. -/
structure ExtraFacts (S : NS) (x : ℕ) : Prop where
  hxmem : x ∈ S.L
  hxnotA : x ∉ (Finset.range S.q).image (fun j => j * S.mult)
  hxne0 : x ≠ 0
  hxge : S.mult ≤ x
  hxnotdvd : ¬ S.mult ∣ x
  hxlevel : S.inLevel (S.q - 1) x

lemma extraFacts_of_L_eq (hq3 : 3 ≤ S.q)
    (hLset : S.L = insert x ((Finset.range S.q).image (fun j => j * S.mult)))
    (hxnotA : x ∉ (Finset.range S.q).image (fun j => j * S.mult)) :
    ExtraFacts S x := by
  classical
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hqpos := S.q_pos
  have hxmem : x ∈ S.L := by rw [hLset]; simp
  have hx' := (S.mem_L).1 hxmem
  have hxS := hx'.1
  have hxc : x < S.conductor := hx'.2
  have hxne0 : x ≠ 0 := by
    intro h0
    apply hxnotA
    subst h0
    rw [Finset.mem_image]
    refine ⟨0, by simp [hqpos], by simp⟩
  have hxge : S.mult ≤ x := S.mult_le hxS (Nat.pos_of_ne_zero hxne0)
  have hxnotdvd : ¬ S.mult ∣ x := by
    intro hdvd
    obtain ⟨j, hj⟩ := hdvd
    apply hxnotA
    rw [Finset.mem_image]
    refine ⟨j, ?_, ?_⟩
    · rw [Finset.mem_range]
      by_contra hge
      have hjm : S.q * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ (by omega)
      have hj' : x = j * S.mult := by rw [hj, mul_comm]
      have hc := S.conductor_eq_q_mul_sub_rho
      omega
    · rw [hj, mul_comm]
  have hc := S.conductor_eq_q_mul_sub_rho
  have hxlevel : S.inLevel (S.q - 1) x := by
    unfold NS.inLevel
    constructor
    · by_contra hlt
      have hqadd := q_sub_one_mul_add S
      have hxmc : x + S.mult < S.conductor := by omega
      have hxmem2 : x + S.mult ∈ S.L :=
        (S.mem_L).2 ⟨S.add_mem hxS S.mult_mem, hxmc⟩
      rw [hLset] at hxmem2
      rcases Finset.mem_insert.mp hxmem2 with heq | hA
      · have : S.mult = 0 := by omega
        omega
      · apply hxnotA
        rw [Finset.mem_image] at hA ⊢
        obtain ⟨j, hj, hjeq⟩ := hA
        rw [Finset.mem_range] at hj
        refine ⟨j - 1, ?_, ?_⟩
        · rw [Finset.mem_range]
          by_contra hge
          have : j = 0 := by omega
          subst this
          simp at hjeq
          omega
        · -- x = (j-1)*m
          have hj1 : 1 ≤ j := by
            by_contra h0
            have hj0 : j = 0 := by omega
            subst hj0
            simp at hjeq
            omega
          have hjeq' : x + S.mult = j * S.mult := hjeq.symm
          have : j * S.mult = (j - 1) * S.mult + S.mult := by
            have hq : j = (j - 1) + 1 := by omega
            calc j * S.mult = ((j - 1) + 1) * S.mult := by
                  nth_rewrite 1 [hq]; rfl
              _ = (j - 1) * S.mult + S.mult := by rw [add_mul, one_mul]
          omega
    · have hq1 : S.q - 1 + 1 = S.q := by omega
      rw [hq1, ← S.conductor_eq_q_mul_sub_rho]
      exact hxc
  exact ⟨hxmem, hxnotA, hxne0, hxge, hxnotdvd, hxlevel⟩

lemma Pleft_eq_pair_of_extraFacts (hq3 : 3 ≤ S.q)
    (hLset : S.L = insert x ((Finset.range S.q).image (fun j => j * S.mult)))
    (hxF : ExtraFacts S x) :
    S.Pleft = {S.mult, x} ∧ S.Pleft.card = 2 := by
  classical
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hc := S.conductor_eq_q_mul_sub_rho
  have hxS : x ∈ S := ((S.mem_L).1 hxF.hxmem).1
  have hxc : x < S.conductor := ((S.mem_L).1 hxF.hxmem).2
  have hmc : S.mult < S.conductor := by
    have hle : S.mult ≤ (S.q - 1) * S.mult := by
      have h := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q - 1 by omega)
      simpa using h
    have hgt := q_sub_one_mul_lt_conductor S
    omega
  have hmP : S.mult ∈ S.Pleft :=
    (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (AperyDiagram.mult_mem_primitives_aux S), hmc⟩
  have hxP : x ∈ S.Pleft := by
    refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 ?_, hxc⟩
    refine ⟨hxS, Nat.pos_of_ne_zero hxF.hxne0, ?_⟩
    intro y z hy hz hyp hzp heq
    have hyx : y < x := by omega
    have hzx : z < x := by omega
    have hyc : y < S.conductor := by omega
    have hzc : z < S.conductor := by omega
    have hyL : y ∈ S.L := (S.mem_L).2 ⟨hy, hyc⟩
    have hzL : z ∈ S.L := (S.mem_L).2 ⟨hz, hzc⟩
    rw [hLset] at hyL hzL
    have hyA : y ∈ (Finset.range S.q).image (fun j => j * S.mult) := by
      rcases Finset.mem_insert.mp hyL with hxy | h
      · omega
      · exact h
    have hzA : z ∈ (Finset.range S.q).image (fun j => j * S.mult) := by
      rcases Finset.mem_insert.mp hzL with hxz | h
      · omega
      · exact h
    apply hxF.hxnotdvd
    rw [Finset.mem_image] at hyA hzA
    obtain ⟨a, ha, rfl⟩ := hyA
    obtain ⟨b, hb, rfl⟩ := hzA
    refine ⟨a + b, ?_⟩
    rw [heq]
    ring
  have hsub : S.Pleft ⊆ {S.mult, x} := by
    intro z hz
    have hz' := (S.mem_Pleft).1 hz
    have hzprim := (S.mem_primitives).1 hz'.1
    have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzprim.1, hz'.2⟩
    rw [hLset] at hzL
    rcases Finset.mem_insert.mp hzL with hzx | hzA
    · rw [hzx]; simp
    · rw [Finset.mem_image] at hzA
      obtain ⟨j, hj, rfl⟩ := hzA
      rw [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hj0 : j = 0
      · subst hj0
        exfalso
        exact absurd hzprim.2.1 (by simp)
      · by_cases hj1 : j = 1
        · subst hj1; left; simp
        · exfalso
          have hj2 : 2 ≤ j := by omega
          have hdecomp : j * S.mult = S.mult + (j - 1) * S.mult := by
            have hq : j = (j - 1) + 1 := by omega
            calc j * S.mult = ((j - 1) + 1) * S.mult := by
                  nth_rewrite 1 [hq]; rfl
              _ = (j - 1) * S.mult + S.mult := by rw [add_mul, one_mul]
              _ = S.mult + (j - 1) * S.mult := by rw [add_comm]
          exact (hzprim.2.2 S.mult ((j - 1) * S.mult) S.mult_mem
            (S.mul_mult_mem (j - 1)) S.mult_pos
            (Nat.mul_pos (by omega) hm) hdecomp).elim
  have hpair : S.Pleft = {S.mult, x} := by
    apply Finset.Subset.antisymm hsub
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hmP
    · rw [Finset.mem_singleton] at hz'
      subst hz'
      exact hxP
  refine ⟨hpair, ?_⟩
  rw [hpair]
  have hmx : S.mult ≠ x := by
    intro h
    apply hxF.hxnotA
    rw [← h]
    rw [Finset.mem_image]
    refine ⟨1, ?_, by simp⟩
    rw [Finset.mem_range]
    omega
  rw [Finset.card_pair hmx]

lemma Dq_subset_triple_of_extraFacts (hq3 : 3 ≤ S.q)
    (hLset : S.L = insert x ((Finset.range S.q).image (fun j => j * S.mult)))
    (hxF : ExtraFacts S x) :
    S.Dq ⊆ {S.q * S.mult, x + S.mult, 2 * x} := by
  classical
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hc := S.conductor_eq_q_mul_sub_rho
  have hcle := S.conductor_le_q_mul
  have hxS : x ∈ S := ((S.mem_L).1 hxF.hxmem).1
  have hxc : x < S.conductor := ((S.mem_L).1 hxF.hxmem).2
  have hxlevel := hxF.hxlevel
  unfold NS.inLevel at hxlevel
  have hq1 : S.q - 1 + 1 = S.q := by omega
  rw [hq1] at hxlevel
  have hxlow : (S.q - 1) * S.mult - S.rho ≤ x := hxlevel.1
  intro y hy
  have hy' := (S.mem_Dq).1 hy
  obtain ⟨hyS, hyin, hynotprim⟩ := hy'
  unfold NS.inLevel at hyin
  have hyge : S.conductor ≤ y := by
    rw [hc]; exact hyin.1
  have hylt : y < S.conductor + S.mult := by
    rw [conductor_add_mult_eq S]
    exact hyin.2
  have hypos : 0 < y := lt_of_lt_of_le S.conductor_pos hyge
  have hdecomp : ∃ u v : ℕ, u ∈ S ∧ v ∈ S ∧ 0 < u ∧ 0 < v ∧ y = u + v := by
    by_contra hno
    apply hynotprim
    rw [S.mem_primitives]
    refine ⟨hyS, hypos, ?_⟩
    intro u v hu hv hup hvp heq
    exact hno ⟨u, v, hu, hv, hup, hvp, heq⟩
  obtain ⟨u, v, huS, hvS, hup, hvp, heq⟩ := hdecomp
  have hum := S.mult_le huS hup
  have hvm := S.mult_le hvS hvp
  have huc : u < S.conductor := by omega
  have hvc : v < S.conductor := by omega
  have huL : u ∈ S.L := (S.mem_L).2 ⟨huS, huc⟩
  have hvL : v ∈ S.L := (S.mem_L).2 ⟨hvS, hvc⟩
  rw [hLset] at huL hvL
  rcases Finset.mem_insert.mp huL with hux | huA
  · rcases Finset.mem_insert.mp hvL with hvx | hvA
    · -- u = x, v = x
      have hy2 : y = 2 * x := by omega
      rw [hy2]; simp
    · -- u = x, v = j m
      rw [Finset.mem_image] at hvA
      obtain ⟨j, hj, hjeq⟩ := hvA
      rw [Finset.mem_range] at hj
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have h0m : j * S.mult = 0 := by rw [hj0]; exact zero_mul _
        omega
      by_cases hj1eq : j = 1
      · have hyeq : y = x + S.mult := by
          subst hj1eq
          omega
        rw [hyeq]; simp
      · exfalso
        have hj2 : 2 ≤ j := by omega
        have hjm : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hj2
        have hq2m : (S.q + 1) * S.mult = (S.q - 1) * S.mult + 2 * S.mult := by
          have hcoef : S.q + 1 = (S.q - 1) + 2 := by omega
          calc (S.q + 1) * S.mult = ((S.q - 1) + 2) * S.mult := by rw [hcoef]
            _ = (S.q - 1) * S.mult + 2 * S.mult := by rw [add_mul]
        omega
  · rcases Finset.mem_insert.mp hvL with hvx | hvA
    · -- u = j m, v = x
      rw [Finset.mem_image] at huA
      obtain ⟨j, hj, hjeq⟩ := huA
      rw [Finset.mem_range] at hj
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have h0m : j * S.mult = 0 := by rw [hj0]; exact zero_mul _
        omega
      by_cases hj1eq : j = 1
      · have hyeq : y = x + S.mult := by
          subst hj1eq
          omega
        rw [hyeq]; simp
      · exfalso
        have hj2 : 2 ≤ j := by omega
        have hjm : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hj2
        have hq2m : (S.q + 1) * S.mult = (S.q - 1) * S.mult + 2 * S.mult := by
          have hcoef : S.q + 1 = (S.q - 1) + 2 := by omega
          calc (S.q + 1) * S.mult = ((S.q - 1) + 2) * S.mult := by rw [hcoef]
            _ = (S.q - 1) * S.mult + 2 * S.mult := by rw [add_mul]
        omega
    · -- u = a m, v = b m
      rw [Finset.mem_image] at huA hvA
      obtain ⟨a, ha, haeq⟩ := huA
      obtain ⟨b, hb, hbeq⟩ := hvA
      rw [Finset.mem_range] at ha hb
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have h0m : a * S.mult = 0 := by rw [ha0]; exact zero_mul _
        omega
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        have h0m : b * S.mult = 0 := by rw [hb0]; exact zero_mul _
        omega
      have hyeq : y = (a + b) * S.mult := by
        rw [heq, ← haeq, ← hbeq, add_mul]
      have hcgt := q_sub_one_mul_lt_conductor S
      have h1 : (S.q - 1) * S.mult < (a + b) * S.mult := by
        rw [← hyeq]; exact lt_of_lt_of_le hcgt hyge
      have h2 : (a + b) * S.mult < (S.q + 1) * S.mult := by
        rw [← hyeq]
        have hmul : S.q * S.mult + S.mult = (S.q + 1) * S.mult := by ring
        omega
      have h3 : S.q - 1 < a + b := Nat.lt_of_mul_lt_mul_right h1
      have h4 : a + b < S.q + 1 := Nat.lt_of_mul_lt_mul_right h2
      have hab : a + b = S.q := by omega
      have hyq : y = S.q * S.mult := by rw [hyeq, hab]
      rw [hyq]; simp

lemma dq_le_three_of_extraFacts (hq3 : 3 ≤ S.q)
    (hLset : S.L = insert x ((Finset.range S.q).image (fun j => j * S.mult)))
    (hxF : ExtraFacts S x) :
    S.dq ≤ 3 := by
  have hsub := Dq_subset_triple_of_extraFacts (S := S) hq3 hLset hxF
  have hcard : S.Dq.card ≤ ({S.q * S.mult, x + S.mult, 2 * x} : Finset ℕ).card :=
    Finset.card_le_card hsub
  have hthree : ({S.q * S.mult, x + S.mult, 2 * x} : Finset ℕ).card ≤ 3 := by
    calc ({S.q * S.mult, x + S.mult, 2 * x} : Finset ℕ).card
        ≤ ({x + S.mult, 2 * x} : Finset ℕ).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({2 * x} : Finset ℕ).card + 1 + 1 := by
          have h := Finset.card_insert_le (x + S.mult) ({2 * x} : Finset ℕ)
          omega
      _ = 3 := by simp
  have hdq : S.dq = S.Dq.card := rfl
  omega

theorem wilf_nonneg_L_card_eq_q_add_one (hL : S.L.card = S.q + 1) :
    0 ≤ S.W := by
  have hqpos := S.q_pos
  by_cases hq2 : S.q ≤ 2
  · exact wilf_nonneg_q_le_two S hq2
  · have hq3 : 3 ≤ S.q := by omega
    obtain ⟨x, hLset, hxnotA⟩ := exists_extra_of_L_card_eq_q_add_one hL
    have hxF := extraFacts_of_L_eq (S := S) hq3 hLset hxnotA
    have hP := Pleft_eq_pair_of_extraFacts (S := S) hq3 hLset hxF
    have hdq3 := dq_le_three_of_extraFacts (S := S) hq3 hLset hxF
    have hdq3' : S.Dq.card ≤ 3 := hdq3
    have hW0 : 0 ≤ S.W0 := by
      unfold NS.W0 NS.dq
      rw [hL, hP.2]
      by_cases hdq2 : S.Dq.card ≤ 2
      · have hcardZ : (S.Dq.card : ℤ) ≤ 2 := by exact_mod_cast hdq2
        have hqZ : (3 : ℤ) ≤ (S.q : ℤ) := by exact_mod_cast hq3
        have hrhoZ : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
        push_cast
        nlinarith
      · have hdqeq : S.Dq.card = 3 := by omega
        have hsub := Dq_subset_triple_of_extraFacts (S := S) hq3 hLset hxF
        have hcardtri : ({S.q * S.mult, x + S.mult, 2 * x} : Finset ℕ).card ≤ 3 := by
          calc ({S.q * S.mult, x + S.mult, 2 * x} : Finset ℕ).card
              ≤ ({x + S.mult, 2 * x} : Finset ℕ).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({2 * x} : Finset ℕ).card + 1 + 1 := by
                have h := Finset.card_insert_le (x + S.mult) ({2 * x} : Finset ℕ)
                omega
            _ = 3 := by simp
        have heqset : S.Dq = {S.q * S.mult, x + S.mult, 2 * x} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have h2x : 2 * x ∈ S.Dq := by rw [heqset]; simp
        have h2xin := (S.mem_Dq).1 h2x
        have h2xlevel := h2xin.2.1
        unfold NS.inLevel at h2xlevel
        have hxlevel := hxF.hxlevel
        unfold NS.inLevel at hxlevel
        have hq1 : S.q - 1 + 1 = S.q := by omega
        rw [hq1] at hxlevel
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        have hqeq3 : S.q = 3 := by
          by_contra hne
          have hq4 : 4 ≤ S.q := by omega
          have hlow : (S.q - 1) * S.mult ≤ x + S.rho := by omega
          have hup : 2 * x + S.rho < (S.q + 1) * S.mult := by omega
          have h2low : 2 * ((S.q - 1) * S.mult) ≤ 2 * (x + S.rho) := by omega
          have hlin : 2 * ((S.q - 1) * S.mult) =
              (S.q - 3) * S.mult + (S.q + 1) * S.mult := by
            have hcoef : (S.q - 3) + (S.q + 1) = 2 * (S.q - 1) := by omega
            calc 2 * ((S.q - 1) * S.mult) = (2 * (S.q - 1)) * S.mult := by ring
              _ = ((S.q - 3) + (S.q + 1)) * S.mult := by rw [hcoef]
              _ = (S.q - 3) * S.mult + (S.q + 1) * S.mult := by rw [add_mul]
          have hlt : (S.q - 3) * S.mult < S.rho := by omega
          have hge : S.mult ≤ (S.q - 3) * S.mult := by
            have h := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q - 3 by omega)
            simpa using h
          omega
        have hrho1 : 1 ≤ S.rho := by
          have hxlow := hxlevel.1
          have h2xup := h2xlevel.2
          rw [hqeq3] at hxlow h2xup
          omega
        rw [hqeq3, hdqeq]
        push_cast
        have hrhoZ : (1 : ℤ) ≤ (S.rho : ℤ) := by exact_mod_cast hrho1
        linarith
    exact FinalConditional.W_nonneg_of_W0_nonneg S hW0

end LSucc

theorem wilf_nonneg_L_card_eq_q_add_one_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup)
    (hL : (TauCetiPath.L S).card = TauCetiPath.q S + 1) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · let T := TauCetiPath.toNS S hS htop
    have hLT : T.L.card = T.q + 1 := by
      have h1 : T.L = TauCetiPath.L S := by
        rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      have h2 : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
      rw [h1, h2]
      exact hL
    have hW := wilf_nonneg_L_card_eq_q_add_one (S := T) hLT
    have hWeq : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rwa [hWeq] at hW

#print axioms wilf_nonneg_L_card_eq_q_add_one
#print axioms wilf_nonneg_L_card_eq_q_add_one_tauCeti

/-- **Combined minimal-cardinality bound:** every numerical semigroup with
`|L| <= q + 1` satisfies Wilf's inequality. -/
theorem wilf_nonneg_L_card_le_q_add_one (S : NS) (hL : S.L.card ≤ S.q + 1) : 0 ≤ S.W := by
  have hqle := FinalConditional.L_card_ge_q S
  by_cases h : S.L.card = S.q
  · exact wilf_nonneg_L_card_eq_q h
  · exact wilf_nonneg_L_card_eq_q_add_one (by omega)

theorem wilf_nonneg_L_card_le_q_add_one_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup)
    (hL : (TauCetiPath.L S).card ≤ TauCetiPath.q S + 1) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    unfold TauCetiPath.W TauCetiPath.L TauCetiPath.conductor
    have hc : (⊤ : AddSubmonoid ℕ).numericalConductor = 0 :=
      AddSubmonoid.numericalConductor_top
    rw [hc]
    simp
  · let T := TauCetiPath.toNS S hS htop
    have hLT : T.L.card ≤ T.q + 1 := by
      have h1 : T.L = TauCetiPath.L S := by
        rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
      have h2 : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS htop
      rw [h1, h2]
      exact hL
    have hW := wilf_nonneg_L_card_le_q_add_one T hLT
    have hWeq : T.W = TauCetiPath.W S := by
      rw [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
    rwa [hWeq] at hW

#print axioms wilf_nonneg_L_card_le_q_add_one
#print axioms wilf_nonneg_L_card_le_q_add_one_tauCeti

/-- **Summary unconditional theorem (NS base).**  Wilf's inequality holds for
every numerical semigroup in any of the structural classes proved here:
depth `q <= 2`, symmetric, or `|L| <= q + 1` (which includes `|L| <= 3`). -/
theorem wilf_nonneg_of_structural_cases (S : NS)
    (h : S.q ≤ 2 ∨ IsSymmetric S ∨ S.L.card ≤ S.q + 1) : 0 ≤ S.W := by
  rcases h with hq | hsym | hL
  · exact wilf_nonneg_q_le_two S hq
  · exact wilf_nonneg_of_symmetric hsym
  · exact wilf_nonneg_L_card_le_q_add_one S hL

theorem wilf_nonneg_of_structural_cases_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup)
    (h : TauCetiPath.q S ≤ 2 ∨ IsSymmetricTC S ∨
      (TauCetiPath.L S).card ≤ TauCetiPath.q S + 1) :
    0 ≤ TauCetiPath.W S := by
  rcases h with hq | hsym | hL
  · exact wilf_nonneg_q_le_two_tauCeti S hS hq
  · exact wilf_nonneg_of_symmetric_tauCeti S hS hsym
  · exact wilf_nonneg_L_card_le_q_add_one_tauCeti S hS hL

#print axioms wilf_nonneg_of_structural_cases
#print axioms wilf_nonneg_of_structural_cases_tauCeti

end BoundedWilf
end NumericalSemigroup
