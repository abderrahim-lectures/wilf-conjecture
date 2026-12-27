import NumericalSemigroup.Paper9LevelPair2

/-!
# Paper 9, Section `sec:levelpair`: the primitive-level window

This module formalizes `cor:window`: a top decomposable Apéry element written
as a sum of `r ≥ 2` primitives of levels `i_t` satisfies
`q+1-r ≤ ∑ i_t ≤ q+r-1`, `r ≤ q`; for a concentrated profile it also
satisfies `⌊(q m - ρ)/(2 m - ρ)⌋ < r`.

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- **Corollary `cor:window`** (Paper 9, Section `sec:levelpair`): a top
decomposable Apéry element written as a sum of `r ≥ 2` primitives has
`q+1-r ≤ ∑ i_t ≤ q+r-1`, `r ≤ q`, and for a concentrated profile
`⌊(q m - ρ)/(2 m - ρ)⌋ < r`. -/
theorem cor_window (S : NS) (hq : 2 ≤ S.q) {r : ℕ} (hr : 2 ≤ r)
    (i : Fin r → ℕ) (p : Fin r → ℕ)
    (hp : ∀ t, p t ∈ S.primitives)
    (hi : ∀ t, p t ∈ S.Plevel (i t))
    (hx : (∑ t, p t) ∈ S.Xlevel S.q) :
    ((S.q : ℤ) + 1 - (r : ℤ) ≤ ∑ t, (i t : ℤ) ∧
      (∑ t, (i t : ℤ)) ≤ (S.q : ℤ) + (r : ℤ) - 1 ∧ r ≤ S.q) ∧
    (IsConcentrated S →
      ((S.q * S.mult - S.rho) / (2 * S.mult - S.rho)) < r) := by
  let x : ℕ := ∑ t, p t
  have hxX : x ∈ S.Xlevel S.q := hx
  have ht0 : 0 < r := by omega
  let t0 : Fin r := ⟨0, ht0⟩
  -- Every summand is a left primitive of level at most `q-1`.
  have hpPleft : ∀ t, p t ∈ S.Pleft := by
    intro t
    set pt := p t
    set it := i t
    have htprim := hp t
    have htP := (S.mem_Plevel).1 (hi t)
    have htlev : S.inLevel it pt := htP.2.1
    have htpos : 0 < pt := ((S.mem_primitives).1 htprim).2.1
    have ht_lt : pt < S.conductor + S.mult :=
      S.primitive_lt_conductor_add_mult ((S.mem_primitives).1 htprim)
    -- `i_t ≤ q`.
    have hi_le_q : it ≤ S.q := by
      by_contra hnot
      have hge : S.q + 1 ≤ it := by omega
      have hmul : (S.q + 1) * S.mult ≤ it * S.mult :=
        Nat.mul_le_mul_right S.mult hge
      have hlow : it * S.mult - S.rho ≤ pt := htlev.1
      have hsub := Nat.sub_le_sub_right hmul S.rho
      rw [S.q_succ_mul_sub_rho] at hsub
      omega
    -- `i_t ≠ q`: a top primitive is at least `c` and `r ≥ 2`.
    have hi_ne_q : it ≠ S.q := by
      intro hieq
      have hlevq : S.inLevel S.q pt := by rwa [← hieq]
      have hc_le : S.conductor ≤ pt := ((S.inLevel_q_iff).1 hlevq).1
      -- Find a second index `t' ≠ t`.
      have hsecond : ∃ t' : Fin r, t' ≠ t := by
        by_contra hnone
        push_neg at hnone
        have huniv : (Finset.univ : Finset (Fin r)) = {t} := by
          ext s
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact hnone s
        have hcard1 : r = 1 := by
          have := Finset.card_univ (α := Fin r)
          rw [huniv, Finset.card_singleton] at this
          simpa using this.symm
        omega
      obtain ⟨t', ht'ne⟩ := hsecond
      let rest : ℕ := ∑ s ∈ Finset.univ.erase t, p s
      have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := p)
        (Finset.mem_univ t)
      have hx_eq : x = pt + rest := by
        unfold x rest
        rw [hsplit]
      have hmemsum : ∀ u : Finset (Fin r), (∑ s ∈ u, p s) ∈ S := by
        intro u
        induction u using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact S.zero_mem
        | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact S.add_mem ((S.mem_primitives).1 (hp a)).1 ih
      have hrest_mem : rest ∈ S := hmemsum _
      have hrest_pos : 0 < rest := by
        have hcard_erase : (Finset.univ.erase t).card = r - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t)]
          simp
        have hposcard : 0 < (Finset.univ.erase t).card := by omega
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hposcard
        have hps : 0 < p s := ((S.mem_primitives).1 (hp s)).2.1
        have hle : p s ≤ rest := by
          unfold rest
          exact Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hs
        omega
      have hpt_ge : pt + S.mult ≤ x := by
        have hrest_ge : S.mult ≤ rest := S.mult_le hrest_mem hrest_pos
        omega
      have hx_lt : x < S.conductor + S.mult :=
        ((S.inLevel_q_iff).1 ((S.mem_Xlevel).1 hxX).2).2
      have hx_ge : S.conductor ≤ x :=
        ((S.inLevel_q_iff).1 ((S.mem_Xlevel).1 hxX).2).1
      omega
    have hi_le : it ≤ S.q - 1 := by omega
    -- `pt < c` because its level is at most `q-1`.
    have hp_lt_c : pt < S.conductor := by
      have hup := htlev.2
      have hmul : (it + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult (by omega)
      have hsub := Nat.sub_le_sub_right hmul S.rho
      have hc : S.q * S.mult - S.rho = S.conductor :=
        (S.conductor_eq_q_mul_sub_rho).symm
      rw [hc] at hsub
      exact lt_of_lt_of_le hup hsub
    exact (S.mem_Pleft).2 ⟨htprim, hp_lt_c⟩
  -- The multiset of summands.
  let ms : Multiset ℕ := Finset.univ.val.map p
  have hmsP : ∀ y ∈ ms, y ∈ S.Pleft := by
    intro y hy
    unfold ms at hy
    rw [Multiset.mem_map] at hy
    rcases hy with ⟨t, _, rfl⟩
    exact hpPleft t
  have hmscard : ms.card = r := by
    unfold ms
    rw [Multiset.card_map]
    simp
  have hmssum : ms.sum = x := by
    unfold ms x
    rw [← Finset.sum_eq_multiset_sum Finset.univ p]
  -- The sum is decomposable: split off the zeroth summand.
  have hxmemS : x ∈ S := Xlevel_subset_S hxX
  have hp0pos : 0 < p t0 := ((S.mem_primitives).1 (hp t0)).2.1
  let rest0 : ℕ := ∑ s ∈ Finset.univ.erase t0, p s
  have hmemsum : ∀ u : Finset (Fin r), (∑ s ∈ u, p s) ∈ S := by
    intro u
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact S.zero_mem
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact S.add_mem ((S.mem_primitives).1 (hp a)).1 ih
  have hrest0_mem : rest0 ∈ S := hmemsum _
  have hrest0_pos : 0 < rest0 := by
    have hcard_erase : (Finset.univ.erase t0).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t0)]
      simp
    have hposcard : 0 < (Finset.univ.erase t0).card := by omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hposcard
    have hps : 0 < p s := ((S.mem_primitives).1 (hp s)).2.1
    have hle : p s ≤ rest0 := by
      unfold rest0
      exact Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hs
    omega
  have hxsplit0 : x = p t0 + rest0 := by
    unfold x rest0
    rw [Finset.add_sum_erase (s := Finset.univ) (f := p) (Finset.mem_univ t0)]
  have hxD : x ∈ Paper7.Dset S :=
    ⟨p t0, rest0, ((S.mem_primitives).1 (hp t0)).1, hrest0_mem, hp0pos, hrest0_pos, hxsplit0⟩
  -- Apply the multiset window lemma.
  have hwin := window_multiset (S := S) (j := S.q) (le_refl S.q) hxX hxD
    hmsP (by omega : 2 ≤ ms.card) hmssum
  -- Identify the level sum with `∑ i_t`.
  have hlevfun : ∀ t, (Paper28Section2.levelOf S (p t) : ℤ) = (i t : ℤ) := by
    intro t
    exact congrArg (fun z : ℕ => (z : ℤ))
      ((Paper28Section2.inLevel_iff_levelOf S (i t) (p t)).mp
        ((S.mem_Plevel).1 (hi t)).2.1)
  have hlevsum : (ms.map (fun y => (Paper28Section2.levelOf S y : ℤ))).sum =
      ∑ t, (i t : ℤ) := by
    unfold ms
    rw [Multiset.map_map]
    change ((Finset.univ.val.map
      (fun t => (Paper28Section2.levelOf S (p t) : ℤ))).sum) = _
    rw [← Finset.sum_eq_multiset_sum Finset.univ
      (fun t => (Paper28Section2.levelOf S (p t) : ℤ))]
    exact Finset.sum_congr rfl (fun t _ => hlevfun t)
  obtain ⟨hlo, hhi, hle⟩ := hwin
  rw [hmscard, hlevsum] at hlo hhi
  rw [hmscard] at hle
  refine ⟨⟨hlo, hhi, hle⟩, ?_⟩
  -- Concentrated-profile bound.
  intro hconc
  -- Every summand differs from `m`, lies in `X_1`, and is `< 2m-ρ`.
  have hp_ne_m : ∀ t, p t ≠ S.mult := by
    intro t hpt
    have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := p)
      (Finset.mem_univ t)
    let rest : ℕ := ∑ s ∈ Finset.univ.erase t, p s
    have hx_eq : x = S.mult + rest := by
      unfold x rest
      rw [← hsplit, hpt]
    have hrest_mem : rest ∈ S := hmemsum _
    have hx_ge_c : S.conductor ≤ x :=
      ((S.inLevel_q_iff).1 ((S.mem_Xlevel).1 hxX).2).1
    have hx_ge_m : S.mult ≤ x := by
      have hc_gt_m : S.mult < S.conductor := by
        have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
        have hrho := S.rho_lt_mult
        have hm := S.mult_pos
        rw [hc]
        have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
        omega
      omega
    have hxm_eq : x - S.mult = rest := by omega
    have hnot := ((S.mem_apery).1 ((S.mem_Xlevel).1 hxX).1).2
    rcases hnot with hlt | hnotmem
    · omega
    · exact hnotmem (by rwa [hxm_eq])
  have hp_lt_2m : ∀ t, p t < 2 * S.mult - S.rho := by
    intro t
    have hptPleft := hpPleft t
    obtain ⟨hlev1, hlevq, hmemPlev⟩ := Pleft_mem_Plevel_levelOf hptPleft
    set ell := Paper28Section2.levelOf S (p t) with hell
    have hell1 : ell = 1 := by
      by_contra hne
      have h2 : 2 ≤ ell := by omega
      have hle : ell ≤ S.q - 1 := hlevq
      have hzero := hconc ell h2 hle
      have hcard : 0 < S.p ell := by
        unfold NS.p
        exact Finset.card_pos.mpr ⟨p t, hmemPlev⟩
      rw [hzero] at hcard
      exact lt_irrefl 0 hcard
    have hptX1 : p t ∈ S.Xlevel 1 := by
      rw [S.mem_Xlevel]
      refine ⟨primitive_mem_apery_of_ne_mult (hp t) (hp_ne_m t), ?_⟩
      exact (Paper28Section2.inLevel_iff_levelOf S 1 (p t)).mpr hell1
    exact ((S.mem_Xlevel).1 hptX1).2.2
  -- Upper bound on the sum in `ℤ`.
  have hx_upperZ : (x : ℤ) < (r : ℤ) * ((2 * S.mult - S.rho : ℕ) : ℤ) := by
    have hxZ : (x : ℤ) = ∑ t, (p t : ℤ) := by
      unfold x
      push_cast
      ring
    rw [hxZ]
    calc ∑ t, (p t : ℤ) < ∑ t, ((2 * S.mult - S.rho : ℕ) : ℤ) := by
          apply Finset.sum_lt_sum
          · intro t _
            exact_mod_cast Nat.le_of_lt (hp_lt_2m t)
          · exact ⟨t0, Finset.mem_univ _, by exact_mod_cast hp_lt_2m t0⟩
      _ = (r : ℤ) * ((2 * S.mult - S.rho : ℕ) : ℤ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hx_upperNat : x < r * (2 * S.mult - S.rho) := by
    have h := hx_upperZ
    push_cast at h
    exact_mod_cast h
  have hx_low : S.q * S.mult - S.rho ≤ x := by
    rw [← S.conductor_eq_q_mul_sub_rho]
    exact ((S.inLevel_q_iff).1 ((S.mem_Xlevel).1 hxX).2).1
  have hlt : S.q * S.mult - S.rho < r * (2 * S.mult - S.rho) :=
    lt_of_le_of_lt hx_low hx_upperNat
  have hden : 0 < 2 * S.mult - S.rho := by
    have hrho := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  exact (Nat.div_lt_iff_lt_mul hden).2 hlt

end Paper9
end NumericalSemigroup
