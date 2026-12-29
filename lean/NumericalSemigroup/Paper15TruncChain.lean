import NumericalSemigroup.Paper15Conditions
/-! # Paper 15: truncation at every intermediate depth -/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15
namespace TruncChain

noncomputable section

variable (S : NS) (Q : ℕ)

/-- The cutoff `Qm-ρ`. -/
def cut : ℕ := Q * S.mult - S.rho

/-- Carrier of `(S ∩ [0,Qm-ρ)) ∪ [Qm-ρ,∞)`. -/
def carrier : Set ℕ := {n | n < cut S Q → n ∈ S}

lemma mem_carrier_iff (n : ℕ) :
    n ∈ carrier S Q ↔ (n < cut S Q ∧ n ∈ S) ∨ cut S Q ≤ n := by
  constructor
  · intro h
    by_cases hn : n < cut S Q
    · exact Or.inl ⟨hn, h hn⟩
    · exact Or.inr (Nat.le_of_not_gt hn)
  · rintro (⟨hn, hS⟩ | hn) hlt
    · exact hS
    · omega

lemma cut_pos (hQ : 2 ≤ Q) : 0 < cut S Q := by
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hmul : 2 * S.mult ≤ Q * S.mult := Nat.mul_le_mul_right S.mult hQ
  unfold cut
  omega

lemma mult_lt_cut (hQ : 2 ≤ Q) : S.mult < cut S Q := by
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hmul : 2 * S.mult ≤ Q * S.mult := Nat.mul_le_mul_right S.mult hQ
  unfold cut
  omega

lemma cut_lt_conductor (hQ : Q < S.q) : cut S Q < S.conductor := by
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hmul : (Q + 1) * S.mult ≤ S.q * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hc := S.conductor_eq_q_mul_sub_rho
  have hprod : (Q + 1) * S.mult = Q * S.mult + S.mult := by ring
  unfold cut
  omega

lemma cut_add_remaining (hQ1 : 1 ≤ Q) (hQ : Q ≤ S.q) :
    cut S Q + (S.q - Q) * S.mult = S.conductor := by
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hsum := S.conductor_add_rho
  have hmul : Q * S.mult + (S.q - Q) * S.mult = S.q * S.mult := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hQ]
  have hrle : S.rho ≤ Q * S.mult := by
    have h1 : 1 * S.mult ≤ Q * S.mult := Nat.mul_le_mul_right S.mult hQ1
    omega
  unfold cut
  omega

lemma zero_mem_carrier (hQ : 2 ≤ Q) : 0 ∈ carrier S Q := by
  rw [mem_carrier_iff]
  exact Or.inl ⟨cut_pos S Q hQ, S.zero_mem⟩

lemma carrier_add {a b : ℕ} (ha : a ∈ carrier S Q) (hb : b ∈ carrier S Q) :
    a + b ∈ carrier S Q := by
  rw [mem_carrier_iff] at ha hb ⊢
  by_cases hsum : a + b < cut S Q
  · have haS : a ∈ S := by
      rcases ha with ⟨_, h⟩ | hge
      · exact h
      · omega
    have hbS : b ∈ S := by
      rcases hb with ⟨_, h⟩ | hge
      · exact h
      · omega
    exact Or.inl ⟨hsum, S.add_mem haS hbS⟩
  · exact Or.inr (Nat.le_of_not_gt hsum)

lemma pred_cut_notMem (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    cut S Q - 1 ∉ carrier S Q := by
  have hp := cut_pos S Q hQ2
  intro h
  rw [mem_carrier_iff] at h
  have hxS : cut S Q - 1 ∈ S := by
    rcases h with ⟨_, hS⟩ | hge
    · exact hS
    · omega
  have hadd := cut_add_remaining S Q (by omega) (le_of_lt hQ)
  have hmem : S.conductor - 1 ∈ S := by
    have heq : (cut S Q - 1) + (S.q - Q) * S.mult = S.conductor - 1 := by
      have hpos : 0 < (S.q - Q) * S.mult := by
        have hm := S.mult_pos
        have hn : 0 < S.q - Q := by omega
        exact Nat.mul_pos hn hm
      omega
    rw [← heq]
    exact S.add_mem hxS (S.mul_mult_mem (S.q - Q))
  have hf : S.conductor - 1 = S.frob := by
    unfold NS.conductor
    omega
  rw [hf] at hmem
  exact S.frob_not_mem hmem

/-- The intermediate-depth truncation. -/
noncomputable def ns (hQ2 : 2 ≤ Q) (hQ : Q < S.q) : NS where
  carrier := carrier S Q
  zero_mem := zero_mem_carrier S Q hQ2
  add_mem := fun {_ _} ha hb => carrier_add S Q ha hb
  finite_compl := by
    have hsub : {n : ℕ | n ∉ carrier S Q} ⊆ {n : ℕ | n ∉ S} := by
      intro n hn hS
      have hnotge : ¬ cut S Q ≤ n := by
        intro hge
        exact hn (by rw [mem_carrier_iff]; exact Or.inr hge)
      exact hn (by
        rw [mem_carrier_iff]
        exact Or.inl ⟨Nat.lt_of_not_ge hnotge, hS⟩)
    exact S.finite_compl.subset hsub
  exists_gap := ⟨cut S Q - 1, pred_cut_notMem S Q hQ2 hQ⟩

lemma mem_ns (hQ2 : 2 ≤ Q) (hQ : Q < S.q) (n : ℕ) :
    n ∈ ns S Q hQ2 hQ ↔ (n < cut S Q ∧ n ∈ S) ∨ cut S Q ≤ n :=
  mem_carrier_iff S Q n

lemma ns_eq_of_lt (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {n : ℕ}
    (hn : n < cut S Q) : (n ∈ ns S Q hQ2 hQ ↔ n ∈ S) := by
  rw [mem_ns]
  constructor
  · rintro (⟨_, h⟩ | hge)
    · exact h
    · omega
  · exact fun h => Or.inl ⟨hn, h⟩

lemma ns_mem_of_cut_le (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {n : ℕ}
    (hn : cut S Q ≤ n) : n ∈ ns S Q hQ2 hQ := by
  rw [mem_ns]
  exact Or.inr hn

lemma ns_conductor (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).conductor = cut S Q := by
  apply GeneralQ4Reductions.conductor_eq_of_tail
  · exact cut_pos S Q hQ2
  · intro n hn
    exact ns_mem_of_cut_le S Q hQ2 hQ hn
  · exact pred_cut_notMem S Q hQ2 hQ

lemma ns_mult (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).mult = S.mult := by
  let U := ns S Q hQ2 hQ
  have hmlt := mult_lt_cut S Q hQ2
  have hmU : S.mult ∈ U := (ns_eq_of_lt S Q hQ2 hQ hmlt).2 S.mult_mem
  apply le_antisymm
  · exact U.mult_le hmU S.mult_pos
  · have hUm : U.mult ∈ U := U.mult_mem
    have hUpos : 0 < U.mult := U.mult_pos
    by_cases hlt : U.mult < cut S Q
    · exact S.mult_le ((ns_eq_of_lt S Q hQ2 hQ hlt).1 hUm) hUpos
    · exact le_trans (le_of_lt hmlt) (le_of_not_gt hlt)

lemma ns_q (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).q = Q := by
  rw [show (ns S Q hQ2 hQ).q =
    (((ns S Q hQ2 hQ).conductor + (ns S Q hQ2 hQ).mult - 1) /
      (ns S Q hQ2 hQ).mult) from rfl]
  rw [ns_conductor, ns_mult]
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hcut := cut_pos S Q hQ2
  have hcutle : S.mult ≤ cut S Q := le_of_lt (mult_lt_cut S Q hQ2)
  have hnum : cut S Q + S.mult - 1 = Q * S.mult - S.rho + S.mult - 1 := rfl
  rw [hnum]
  apply Nat.div_eq_of_lt_le (k := Q) (n := S.mult)
  · have hle : Q * S.mult ≤ Q * S.mult - S.rho + S.mult - 1 := by
      have h1 : 1 ≤ S.mult := hm
      have h2 : S.rho + 1 ≤ S.mult := by omega
      omega
    exact hle
  · have hlt : Q * S.mult - S.rho + S.mult - 1 < (Q + 1) * S.mult := by
      have h1 : S.rho + 1 ≤ S.mult := by omega
      have hadd : (Q + 1) * S.mult = Q * S.mult + S.mult := by ring
      omega
    exact hlt

lemma ns_rho (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).rho = S.rho := by
  rw [show (ns S Q hQ2 hQ).rho =
    ((ns S Q hQ2 hQ).q * (ns S Q hQ2 hQ).mult -
      (ns S Q hQ2 hQ).conductor) from rfl]
  rw [ns_q, ns_mult, ns_conductor]
  have hrle : S.rho ≤ Q * S.mult := by
    have hmul : 1 * S.mult ≤ Q * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hr := S.rho_lt_mult
    omega
  unfold cut
  exact Nat.sub_sub_self hrle

lemma isPrimitive_ns_of_lt (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {x : ℕ}
    (hx : x < cut S Q) : (ns S Q hQ2 hQ).IsPrimitive x ↔ S.IsPrimitive x := by
  constructor
  · rintro ⟨hxU, hpos, hno⟩
    have hxS : x ∈ S := (ns_eq_of_lt S Q hQ2 hQ hx).1 hxU
    refine ⟨hxS, hpos, ?_⟩
    intro y z hy hz hyp hzp heq
    have hyx : y < x := by omega
    have hzx : z < x := by omega
    exact hno y z ((ns_eq_of_lt S Q hQ2 hQ (lt_trans hyx hx)).2 hy)
      ((ns_eq_of_lt S Q hQ2 hQ (lt_trans hzx hx)).2 hz) hyp hzp heq
  · rintro ⟨hxS, hpos, hno⟩
    refine ⟨(ns_eq_of_lt S Q hQ2 hQ hx).2 hxS, hpos, ?_⟩
    intro y z hy hz hyp hzp heq
    have hyx : y < x := by omega
    have hzx : z < x := by omega
    exact hno y z ((ns_eq_of_lt S Q hQ2 hQ (lt_trans hyx hx)).1 hy)
      ((ns_eq_of_lt S Q hQ2 hQ (lt_trans hzx hx)).1 hz) hyp hzp heq

lemma isApery_ns_of_lt (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {x : ℕ}
    (hx : x < cut S Q) : (ns S Q hQ2 hQ).IsApery x ↔ S.IsApery x := by
  let U := ns S Q hQ2 hQ
  have hmU : U.mult = S.mult := ns_mult S Q hQ2 hQ
  have hxm : x - S.mult < cut S Q := by
    by_cases hle : x < S.mult
    · have h0 : x - S.mult = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hle)
      rw [h0]
      exact cut_pos S Q hQ2
    · have hge : S.mult ≤ x := Nat.le_of_not_gt hle
      have hxpos : 0 < x := lt_of_lt_of_le S.mult_pos hge
      have hsub : x - S.mult < x := Nat.sub_lt hxpos S.mult_pos
      omega
  constructor
  · rintro ⟨hxU, hcond⟩
    have hxS : x ∈ S := (ns_eq_of_lt S Q hQ2 hQ hx).1 hxU
    rw [hmU] at hcond
    refine ⟨hxS, ?_⟩
    rcases hcond with hlt | hnot
    · exact Or.inl hlt
    · exact Or.inr (fun hxmS => hnot ((ns_eq_of_lt S Q hQ2 hQ hxm).2 hxmS))
  · rintro ⟨hxS, hcond⟩
    have hxU : x ∈ U := (ns_eq_of_lt S Q hQ2 hQ hx).2 hxS
    refine ⟨hxU, ?_⟩
    rw [hmU]
    rcases hcond with hlt | hnot
    · exact Or.inl hlt
    · exact Or.inr (fun hxmU => hnot ((ns_eq_of_lt S Q hQ2 hQ hxm).1 hxmU))

lemma inLevel_lt_cut {j x : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q < S.q)
    (hj : j < Q) (hx : S.inLevel j x) : x < cut S Q := by
  have hmul : (j + 1) * S.mult ≤ Q * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hsub := Nat.sub_le_sub_right hmul S.rho
  have hup := hx.2
  unfold cut
  omega

lemma ns_Plevel_eq (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {j : ℕ} (hj : j < Q) :
    (ns S Q hQ2 hQ).Plevel j = S.Plevel j := by
  classical
  let U := ns S Q hQ2 hQ
  ext x
  rw [U.mem_Plevel, S.mem_Plevel]
  constructor
  · rintro ⟨hxU, hlevU, hprimU⟩
    have hlevS : S.inLevel j x := by
      unfold NS.inLevel at hlevU ⊢
      rwa [ns_mult, ns_rho] at hlevU
    have hxlt := inLevel_lt_cut S Q hQ2 hQ hj hlevS
    have hxS := (ns_eq_of_lt S Q hQ2 hQ hxlt).1 hxU
    have hp := (isPrimitive_ns_of_lt S Q hQ2 hQ hxlt).1
      ((U.mem_primitives).1 hprimU)
    exact ⟨hxS, hlevS, (S.mem_primitives).2 hp⟩
  · rintro ⟨hxS, hlevS, hprimS⟩
    have hxlt := inLevel_lt_cut S Q hQ2 hQ hj hlevS
    have hxU := (ns_eq_of_lt S Q hQ2 hQ hxlt).2 hxS
    have hlevU : U.inLevel j x := by
      unfold NS.inLevel at hlevS ⊢
      rwa [ns_mult, ns_rho]
    have hp := (isPrimitive_ns_of_lt S Q hQ2 hQ hxlt).2
      ((S.mem_primitives).1 hprimS)
    exact ⟨hxU, hlevU, (U.mem_primitives).2 hp⟩

lemma ns_Xlevel_eq (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {j : ℕ} (hj : j < Q) :
    (ns S Q hQ2 hQ).Xlevel j = S.Xlevel j := by
  classical
  let U := ns S Q hQ2 hQ
  ext x
  rw [U.mem_Xlevel, S.mem_Xlevel]
  constructor
  · rintro ⟨hapU, hlevU⟩
    have hlevS : S.inLevel j x := by
      unfold NS.inLevel at hlevU ⊢
      rwa [ns_mult, ns_rho] at hlevU
    have hxlt := inLevel_lt_cut S Q hQ2 hQ hj hlevS
    have hap := (isApery_ns_of_lt S Q hQ2 hQ hxlt).1 ((U.mem_apery).1 hapU)
    exact ⟨(S.mem_apery).2 hap, hlevS⟩
  · rintro ⟨hapS, hlevS⟩
    have hxlt := inLevel_lt_cut S Q hQ2 hQ hj hlevS
    have hap := (isApery_ns_of_lt S Q hQ2 hQ hxlt).2 ((S.mem_apery).1 hapS)
    have hlevU : U.inLevel j x := by
      unfold NS.inLevel at hlevS ⊢
      rwa [ns_mult, ns_rho]
    exact ⟨(U.mem_apery).2 hap, hlevU⟩

lemma ns_alpha_eq (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {j : ℕ} (hj : j < Q) :
    (ns S Q hQ2 hQ).alpha j = S.alpha j := by
  have hUq : (ns S Q hQ2 hQ).q = Q := ns_q S Q hQ2 hQ
  have hjU : j < (ns S Q hQ2 hQ).q := by simpa [hUq] using hj
  rw [Paper7.alpha_eq_Xlevel_card _ hjU,
    Paper7.alpha_eq_Xlevel_card S (by omega), ns_Xlevel_eq S Q hQ2 hQ hj]

lemma ns_p_eq (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {j : ℕ} (hj : j < Q) :
    (ns S Q hQ2 hQ).p j = S.p j := by
  unfold NS.p
  rw [ns_Plevel_eq S Q hQ2 hQ hj]


lemma inLevel_Q_iff (hQ2 : 2 ≤ Q) {x : ℕ} :
    S.inLevel Q x ↔ cut S Q ≤ x ∧ x < cut S Q + S.mult := by
  unfold NS.inLevel cut
  have hprod : (Q + 1) * S.mult = Q * S.mult + S.mult := by ring
  rw [hprod]
  have hrle : S.rho ≤ Q * S.mult := by
    have hmul : 1 * S.mult ≤ Q * S.mult := Nat.mul_le_mul_right S.mult (by omega)
    have hr := S.rho_lt_mult
    omega
  omega

lemma ns_isPrimitive_of_top_notMem (hQ2 : 2 ≤ Q) (hQ : Q < S.q) {x : ℕ}
    (hxge : cut S Q ≤ x) (hxlt : x < cut S Q + S.mult) (hxnotS : x ∉ S) :
    (ns S Q hQ2 hQ).IsPrimitive x := by
  let U := ns S Q hQ2 hQ
  have hxU : x ∈ U := ns_mem_of_cut_le S Q hQ2 hQ hxge
  have hxpos : 0 < x := lt_of_lt_of_le (cut_pos S Q hQ2) hxge
  refine ⟨hxU, hxpos, ?_⟩
  intro y z hyU hzU hyp hzp heq
  have hyge : S.mult ≤ y := by
    have := U.mult_le hyU hyp
    rwa [ns_mult] at this
  have hzge : S.mult ≤ z := by
    have := U.mult_le hzU hzp
    rwa [ns_mult] at this
  by_cases hygecut : cut S Q ≤ y
  · omega
  · have hylt : y < cut S Q := Nat.lt_of_not_ge hygecut
    by_cases hzgecut : cut S Q ≤ z
    · omega
    · have hzlt : z < cut S Q := Nat.lt_of_not_ge hzgecut
      have hyS := (ns_eq_of_lt S Q hQ2 hQ hylt).1 hyU
      have hzS := (ns_eq_of_lt S Q hQ2 hQ hzlt).1 hzU
      exact hxnotS (heq ▸ S.add_mem hyS hzS)

lemma ns_XqMinusP_eq_sdiff (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).XqMinusP = S.Xlevel Q \ S.Plevel Q := by
  classical
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  ext x
  constructor
  · intro hx
    have hx' : x ∈ U.Xlevel U.q ∧ x ∉ U.primitives := by
      unfold NS.XqMinusP at hx
      exact Finset.mem_filter.mp hx
    have hxlU := (U.mem_Xlevel).1 hx'.1
    have hlevU := hxlU.2
    rw [U.inLevel_q_iff, ns_conductor, ns_mult] at hlevU
    have hxge : cut S Q ≤ x := hlevU.1
    have hxlt : x < cut S Q + S.mult := hlevU.2
    have hxS : x ∈ S := by
      by_contra hxnotS
      exact hx'.2 ((U.mem_primitives).2
        (ns_isPrimitive_of_top_notMem S Q hQ2 hQ hxge hxlt hxnotS))
    have hlevS : S.inLevel Q x := inLevel_Q_iff S Q hQ2 |>.2 ⟨hxge, hxlt⟩
    have hapS : S.IsApery x := by
      have hapU := (U.mem_apery).1 hxlU.1
      unfold NS.IsApery at hapU
      rw [show U.mult = S.mult from ns_mult S Q hQ2 hQ] at hapU
      refine ⟨hxS, ?_⟩
      rcases hapU.2 with hlt | hnot
      · exact Or.inl hlt
      · right
        intro hxmS
        have hxm_lt : x - S.mult < cut S Q := by
          by_cases hltm : x < S.mult
          · have h0 : x - S.mult = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hltm)
            rw [h0]
            exact cut_pos S Q hQ2
          · have hgem : S.mult ≤ x := Nat.le_of_not_gt hltm
            have hxpos : 0 < x := lt_of_lt_of_le S.mult_pos hgem
            have hsub : x - S.mult < x := Nat.sub_lt hxpos S.mult_pos
            omega
        exact hnot ((ns_eq_of_lt S Q hQ2 hQ hxm_lt).2 hxmS)
    refine Finset.mem_sdiff.mpr ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 hapS, hlevS⟩, ?_⟩
    intro hxP
    have hprimS := (S.mem_primitives).1 ((S.mem_Plevel).1 hxP).2.2
    apply hx'.2
    rw [U.mem_primitives]
    refine ⟨ns_mem_of_cut_le S Q hQ2 hQ hxge, hprimS.2.1, ?_⟩
    intro y z hyU hzU hyp hzp heq
    have hyge : S.mult ≤ y := by
      have := U.mult_le hyU hyp
      rwa [ns_mult] at this
    have hzge : S.mult ≤ z := by
      have := U.mult_le hzU hzp
      rwa [ns_mult] at this
    have hylt : y < cut S Q := by
      by_contra hnot
      have : cut S Q ≤ y := Nat.le_of_not_gt hnot
      omega
    have hzlt : z < cut S Q := by
      by_contra hnot
      have : cut S Q ≤ z := Nat.le_of_not_gt hnot
      omega
    exact hprimS.2.2 y z ((ns_eq_of_lt S Q hQ2 hQ hylt).1 hyU)
      ((ns_eq_of_lt S Q hQ2 hQ hzlt).1 hzU) hyp hzp heq
  · intro hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxnotP⟩
    have hx' := (S.mem_Xlevel).1 hxX
    have hapS := (S.mem_apery).1 hx'.1
    have hlevS := hx'.2
    rcases (inLevel_Q_iff S Q hQ2).1 hlevS with ⟨hxge, hxlt⟩
    have hxUapery : x ∈ U.apery := by
      rw [U.mem_apery]
      unfold NS.IsApery
      refine ⟨ns_mem_of_cut_le S Q hQ2 hQ hxge, ?_⟩
      rw [show U.mult = S.mult from ns_mult S Q hQ2 hQ]
      rcases hapS.2 with hlt | hnot
      · exact Or.inl hlt
      · right
        intro hxmU
        have hxm_lt : x - S.mult < cut S Q := by
          by_cases hltm : x < S.mult
          · have h0 : x - S.mult = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hltm)
            rw [h0]
            exact cut_pos S Q hQ2
          · have hgem : S.mult ≤ x := Nat.le_of_not_gt hltm
            have hxpos : 0 < x := lt_of_lt_of_le S.mult_pos hgem
            have hsub : x - S.mult < x := Nat.sub_lt hxpos S.mult_pos
            omega
        exact hnot ((ns_eq_of_lt S Q hQ2 hQ hxm_lt).1 hxmU)
    have hlevU : U.inLevel U.q x := by
      rw [U.inLevel_q_iff, ns_conductor, ns_mult]
      exact ⟨hxge, hxlt⟩
    have hxUlevel : x ∈ U.Xlevel U.q :=
      (U.mem_Xlevel).2 ⟨hxUapery, hlevU⟩
    have hxnotprimU : x ∉ U.primitives := by
      intro hprimUmem
      have hprimU := (U.mem_primitives).1 hprimUmem
      have hprimS : S.IsPrimitive x := by
        refine ⟨hapS.1, hprimU.2.1, ?_⟩
        intro y z hyS hzS hyp hzp heq
        have hyge : S.mult ≤ y := S.mult_le hyS hyp
        have hzge : S.mult ≤ z := S.mult_le hzS hzp
        have hylt : y < cut S Q := by
          by_contra hnot
          have hygecut : cut S Q ≤ y := Nat.le_of_not_gt hnot
          omega
        have hzlt : z < cut S Q := by
          by_contra hnot
          have hzgecut : cut S Q ≤ z := Nat.le_of_not_gt hnot
          omega
        exact hprimU.2.2 y z ((ns_eq_of_lt S Q hQ2 hQ hylt).2 hyS)
          ((ns_eq_of_lt S Q hQ2 hQ hzlt).2 hzS) hyp hzp heq
      exact hxnotP ((S.mem_Plevel).2
        ⟨hapS.1, hlevS, (S.mem_primitives).2 hprimS⟩)
    unfold NS.XqMinusP
    exact Finset.mem_filter.mpr ⟨hxUlevel, hxnotprimU⟩

lemma ns_alpha_top (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).alpha Q = S.alpha Q - S.p Q := by
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  have hcard : (S.Xlevel Q \ S.Plevel Q).card =
      (S.Xlevel Q).card - (S.Plevel Q).card :=
    Finset.card_sdiff_of_subset
      (GeneralQ4Reductions.Plevel_subset_Xlevel_of_two_le S hQ2)
  rw [show U.alpha Q = U.XqMinusP.card by
      rw [show Q = U.q from hUq.symm]
      exact Paper7.alpha_q_eq_XqMinusP_card U,
    ns_XqMinusP_eq_sdiff S Q hQ2 hQ, hcard,
    ← Paper7.alpha_eq_Xlevel_card S hQ]
  rfl

lemma sum_alpha_split (S : NS) {Q : ℕ} (hQ : Q ≤ S.q) :
    (∑ i ∈ Finset.range (S.q + 1), S.alpha i) =
      (∑ i ∈ Finset.range (Q + 1), S.alpha i) +
        ∑ i ∈ Finset.Icc (Q + 1) S.q, S.alpha i := by
  have hsplit : S.q + 1 = (Q + 1) + (S.q - Q) := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  have hIcc : Finset.Icc (Q + 1) S.q = Finset.Ico (Q + 1) (S.q + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  rw [show S.q - Q = S.q + 1 - (Q + 1) by omega]

lemma ns_dq (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).dq =
      (∑ i ∈ Finset.range Q, S.alpha i) + (S.alpha Q - S.p Q) := by
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  have hdq := N2Assembly.dq_eq_sum_alpha U (by rw [hUq]; omega)
  rw [hUq, Finset.sum_range_succ] at hdq
  rw [hdq, ns_alpha_top S Q hQ2 hQ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact ns_alpha_eq S Q hQ2 hQ (Finset.mem_range.mp hi)

lemma ns_p_top (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).p Q = S.p Q + S.p S.q +
      ∑ i ∈ Finset.Icc (Q + 1) S.q, S.alpha i := by
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  have hUm := U.p_q_add_dq
  have hSm := S.p_q_add_dq
  rw [hUq, ns_mult, ns_dq S Q hQ2 hQ] at hUm
  have hSsum := N2Assembly.dq_eq_sum_alpha S (by omega : 2 ≤ S.q)
  rw [sum_alpha_split S (le_of_lt hQ)] at hSsum
  have hprefix : (∑ i ∈ Finset.range (Q + 1), S.alpha i) =
      (∑ i ∈ Finset.range Q, S.alpha i) + S.alpha Q :=
    Finset.sum_range_succ _ _
  rw [hprefix] at hSsum
  rw [hSsum] at hSm
  have hp : S.p Q ≤ S.alpha Q := Paper7.p_le_alpha S hQ2 (by omega)
  have hUmZ := congrArg (fun n : ℕ => (n : ℤ)) hUm
  have hSmZ := congrArg (fun n : ℕ => (n : ℤ)) hSm
  push_cast at hUmZ hSmZ
  rw [Nat.cast_sub hp] at hUmZ
  have hgoalZ : (U.p Q : ℤ) = ((S.p Q + S.p S.q +
      ∑ i ∈ Finset.Icc (Q + 1) S.q, S.alpha i : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hgoalZ


/-- `B_Q = ∑_{i=1}^{Q-1}(Q-i)α_i`. -/
def B (S : NS) (Q : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (Q - 1), (Q - i) * S.alpha i

/-- `L_Q = Q+B_Q`. -/
def LQ (S : NS) (Q : ℕ) : ℕ := Q + B S Q

/-- `D_Q = ∑_{j=2}^{Q}(α_j-p_j)`. -/
def DQ (S : NS) (Q : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 2 Q, (S.alpha j - S.p j)

lemma ns_DQ (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    DQ S Q = Paper9.Dred (ns S Q hQ2 hQ) + (ns S Q hQ2 hQ).alpha Q := by
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  have hsplit : Finset.Icc 2 Q = insert Q (Finset.Icc 2 (Q - 1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : Q ∉ Finset.Icc 2 (Q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hDred : Paper9.Dred U =
      ∑ j ∈ Finset.Icc 2 (Q - 1), (S.alpha j - S.p j) := by
    rw [Paper9.Dred_eq_sum U (by rw [hUq]; omega), hUq]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [ns_alpha_eq S Q hQ2 hQ (by omega), ns_p_eq S Q hQ2 hQ (by omega)]
  have htop : U.alpha Q = S.alpha Q - S.p Q := ns_alpha_top S Q hQ2 hQ
  unfold DQ
  rw [hsplit, Finset.sum_insert hnot, hDred, htop]
  ac_rfl

lemma ns_mult_eq_embedding_add_DQ (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).mult = (ns S Q hQ2 hQ).embeddingDim + DQ S Q := by
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  have hUm := Paper9.mult_eq_m0S_add_pq U (by rw [hUq]; omega)
  have hUe := Paper9.embeddingDim_eq_n_add_pq U
  have hD := ns_DQ S Q hQ2 hQ
  have hnH := Paper7.H_ge_n U (by rw [hUq]; omega)
  rw [hUq] at hUm hUe
  unfold Paper9.m0S at hUm
  rw [hUq] at hUm
  unfold Paper9.Dred Paper9.n at hD
  unfold Paper9.n at hUe
  change DQ S Q = Paper7.H U - U.Pleft.card + U.alpha Q at hD
  change U.mult = Paper7.H U + U.alpha Q + U.p Q at hUm
  change U.embeddingDim = U.Pleft.card + U.p Q at hUe
  change U.mult = U.embeddingDim + DQ S Q
  rw [ns_mult] at hUm ⊢
  omega

lemma ns_embeddingDim (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).embeddingDim = S.mult - DQ S Q := by
  have h := ns_mult_eq_embedding_add_DQ S Q hQ2 hQ
  rw [ns_mult] at h
  omega

lemma ns_L (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).L.card = LQ S Q := by
  let U := ns S Q hQ2 hQ
  have hUq : U.q = Q := ns_q S Q hQ2 hQ
  have hL := L_card_eq_q_add_interior_alpha U (by rw [hUq]; omega)
  rw [hUq] at hL
  unfold LQ B
  rw [hL]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  rw [ns_alpha_eq S Q hQ2 hQ (by omega)]

lemma ns_W (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    (ns S Q hQ2 hQ).W = (S.mult : ℤ) * (B S Q : ℤ) -
      (DQ S Q : ℤ) * (LQ S Q : ℤ) + (S.rho : ℤ) := by
  let U := ns S Q hQ2 hQ
  have hme := ns_mult_eq_embedding_add_DQ S Q hQ2 hQ
  have heZ : (U.embeddingDim : ℤ) = (S.mult : ℤ) - (DQ S Q : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hme
    rw [ns_mult] at h
    push_cast at h
    linarith
  have hrle : S.rho ≤ Q * S.mult := by
    have hmul : 1 * S.mult ≤ Q * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hr := S.rho_lt_mult
    omega
  unfold NS.W
  rw [ns_L, ns_conductor, heZ]
  unfold LQ cut
  rw [Nat.cast_sub hrle]
  push_cast
  ring

/-- **Lemma `lem:truncchain`.** -/
lemma lem_truncchain (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    let U := ns S Q hQ2 hQ
    U.mult = S.mult ∧ U.conductor = cut S Q ∧ U.q = Q ∧ U.rho = S.rho ∧
      (∀ j, j < Q → U.Xlevel j = S.Xlevel j) ∧
      (∀ j, j < Q → U.Plevel j = S.Plevel j) ∧
      U.alpha Q = S.alpha Q - S.p Q ∧
      U.p Q = S.p Q + S.p S.q + ∑ i ∈ Finset.Icc (Q + 1) S.q, S.alpha i := by
  intro U
  exact ⟨ns_mult S Q hQ2 hQ, ns_conductor S Q hQ2 hQ, ns_q S Q hQ2 hQ,
    ns_rho S Q hQ2 hQ, fun j hj => ns_Xlevel_eq S Q hQ2 hQ hj,
    fun j hj => ns_Plevel_eq S Q hQ2 hQ hj,
    ns_alpha_top S Q hQ2 hQ, ns_p_top S Q hQ2 hQ⟩

/-- **Lemma `lem:truncchainW`.** -/
lemma lem_truncchainW (hQ2 : 2 ≤ Q) (hQ : Q < S.q) :
    let U := ns S Q hQ2 hQ
    U.embeddingDim = S.mult - DQ S Q ∧ U.L.card = LQ S Q ∧
      U.W = (S.mult : ℤ) * (B S Q : ℤ) -
        (DQ S Q : ℤ) * (LQ S Q : ℤ) + (S.rho : ℤ) := by
  intro U
  exact ⟨ns_embeddingDim S Q hQ2 hQ, ns_L S Q hQ2 hQ, ns_W S Q hQ2 hQ⟩

lemma ns_W_nonneg_of_minimal (hQ2 : 2 ≤ Q) (hQ : Q < S.q)
    (hmin : IsGlobalMinimalCounterexample S) : 0 ≤ (ns S Q hQ2 hQ).W := by
  by_contra hneg
  have hle := hmin.2 (ns S Q hQ2 hQ) (by simpa only [not_le] using hneg)
  rw [ns_q S Q hQ2 hQ] at hle
  omega

lemma ns_ext {U V : NS} (h : U.carrier = V.carrier) : U = V := by
  cases U
  cases V
  cases h
  rfl

lemma ns_pred_eq_truncNS (S : NS) (hq : 4 ≤ S.q) :
    ns S (S.q - 1) (by omega) (by omega) = GeneralTruncation.truncNS S hq := by
  apply ns_ext
  ext x
  change (x ∈ ns S (S.q - 1) (by omega) (by omega) ↔
    x ∈ GeneralTruncation.truncNS S hq)
  rw [mem_ns, GeneralTruncation.mem_truncNS_iff]
  have hcut : cut S (S.q - 1) = S.conductor - S.mult := by
    unfold cut
    exact (GeneralTruncation.conductor_sub_mult_eq S (by omega)).symm
  rw [hcut]

lemma last_embeddingDim (S : NS) (hq : 4 ≤ S.q) :
    (ns S (S.q - 1) (by omega) (by omega)).embeddingDim =
      S.embeddingDim + S.alpha S.q := by
  rw [ns_pred_eq_truncNS S hq]
  exact Paper7.truncNS_embeddingDim S hq

lemma last_W_formula (S : NS) (hq : 4 ≤ S.q) :
    (GeneralTruncation.truncNS S hq).W =
      ((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) * (Paper9.delta S hq : ℤ) +
        (S.rho : ℤ) - ((S.q : ℤ) - 1) * (D0 S : ℤ) := by
  let T := GeneralTruncation.truncNS S hq
  have hTe : T.embeddingDim = S.embeddingDim + S.alpha S.q :=
    Paper7.truncNS_embeddingDim S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTm : T.mult = S.mult := GeneralTruncation.truncNS_mult S hq
  have hTr : T.rho = S.rho := GeneralTruncation.truncNS_rho S hq
  have hTL : T.L.card = (S.q - 1) + Paper9.delta S hq :=
    Paper9.Ltrunc_eq_q_sub_one_add_delta S hq
  have hc : T.conductor + S.rho = (S.q - 1) * S.mult := by
    have h := T.conductor_add_rho
    rw [hTr, hTq, hTm] at h
    exact h
  have hm : S.mult = S.embeddingDim + S.alpha S.q + D0 S := by
    have hm0 := (Paper7.lem_rewrite S (by omega : 2 ≤ S.q)).1
    have he := Paper9.embeddingDim_eq_n_add_pq S
    change S.embeddingDim = S.Pleft.card + S.p S.q at he
    have hnH := Paper7.H_ge_n S (by omega : 2 ≤ S.q)
    unfold D0 Paper9.Dred Paper9.n Paper9.H
    omega
  have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hc
  rw [hm] at hcZ
  have hTLZ := congrArg (fun n : ℕ => (n : ℤ)) hTL
  have hTeZ := congrArg (fun n : ℕ => (n : ℤ)) hTe
  push_cast at hcZ hTLZ hTeZ
  rw [Nat.cast_sub (by omega : 1 ≤ S.q)] at hcZ hTLZ
  unfold NS.W
  rw [hTeZ, hTLZ]
  push_cast
  ring_nf at hcZ ⊢
  linarith

/-- **Corollary `cor:truncchain`, nonnegativity at every intermediate depth. -/
lemma cor_truncchain (hQ2 : 2 ≤ Q) (hQ : Q < S.q)
    (hmin : IsGlobalMinimalCounterexample S) : 0 ≤ (ns S Q hQ2 hQ).W :=
  ns_W_nonneg_of_minimal S Q hQ2 hQ hmin

/-- **Corollary `cor:truncchain`, the last-step formulas. -/
lemma cor_truncchain_last (S : NS) (hq : 4 ≤ S.q) :
    (ns S (S.q - 1) (by omega) (by omega)).embeddingDim =
        S.embeddingDim + S.alpha S.q ∧
      (GeneralTruncation.truncNS S hq).W =
        ((S.embeddingDim : ℤ) + (S.alpha S.q : ℤ)) * (Paper9.delta S hq : ℤ) +
          (S.rho : ℤ) - ((S.q : ℤ) - 1) * (D0 S : ℤ) :=
  ⟨last_embeddingDim S hq, last_W_formula S hq⟩

end
end TruncChain
end Paper15
end NumericalSemigroup
