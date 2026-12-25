import NSFormal.Core
import NSFormal.Basic
import NSFormal.Levels
import NSFormal.Identities
import NSFormal.Gap

/-!
# Unconditional special cases of Wilf's inequality on the NSFormal API

This module proves, directly on the `NSFormal` definitions over
`AddSubmonoid ℕ` and TauCeti's `IsNumericalSemigroup`, unconditional
special cases of Wilf's inequality and of the pointwise completion
inequality:

* `pq_add_dq` : `p_q + d_q = m` (missing public foundational lemma);
* `W_nonneg_of_depth_eq_one` : `q = 1 → 0 ≤ W`;
* `W_nonneg_of_depth_eq_two` and `W0_ge_rho_of_depth_eq_two` : `q = 2 → ρ ≤ W₀`, `0 ≤ W`;
* `W_nonneg_of_depth_le_two` : `q ≤ 2 → 0 ≤ W`;
* `W_nonneg_of_card_L_eq_depth` : `|L| = q → W₀ = ρ`, `0 ≤ W`;
* `W_nonneg_of_nLeft_le_one` : `|P ∩ L| ≤ 1 → 0 ≤ W`.

The proofs are explicit: no `sorry`, `admit`, `native_decide` or new axioms.
-/

namespace NSFormal

open AddSubmonoid
open scoped BigOperators

/-! ## Foundational helpers -/

/-- `p_q + d_q = m`: the top level partitions into primitive and
decomposable elements. -/
theorem pq_add_dq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    pq S + dq S = mult S := by
  classical
  unfold pq p Plevel dq Dq
  have h := Finset.card_filter_add_card_filter_not
    (s := Slevel S (depth S)) (p := fun x => IsPrimitive S x)
  rw [card_Slevel_q S hS] at h
  exact h

private lemma mul_mult_mem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (j : ℕ) :
    j * mult S ∈ S := by
  induction j with
  | zero =>
      rw [Nat.zero_mul]
      exact S.zero_mem
  | succ j ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih (mult_mem hS)

private lemma sub_one_mul_lt_cond (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq1 : 1 ≤ depth S) :
    (depth S - 1) * mult S < cond S := by
  have hqeq : (depth S - 1) + 1 = depth S := Nat.sub_add_cancel hq1
  have hmul : (depth S - 1) * mult S + mult S = depth S * mult S := by
    calc
      (depth S - 1) * mult S + mult S
          = (depth S - 1) * mult S + 1 * mult S := by rw [Nat.one_mul]
      _ = ((depth S - 1) + 1) * mult S := (Nat.add_mul (depth S - 1) 1 (mult S)).symm
      _ = depth S * mult S := by rw [hqeq]
  have hsum := cond_add_rho S hS
  have hrho := rho_lt_mult S hS
  have hlt : cond S + rho S < cond S + mult S :=
    Nat.add_lt_add_left hrho (cond S)
  have hlt2 : (depth S - 1) * mult S + mult S < cond S + mult S := by
    rw [hmul, ← hsum]
    exact hlt
  exact Nat.lt_of_add_lt_add_right hlt2

private lemma W_top_eq_zero : W (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold W
  rw [L_top, cond_top, Finset.card_empty]
  ring

private lemma depth_two_ne_top (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 2) : S ≠ ⊤ := by
  intro htop
  have h0 := (depth_eq_zero_iff S hS).mpr htop
  rw [hq] at h0
  exact Nat.succ_ne_zero 1 h0

private lemma depth_one_ne_top (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 1) : S ≠ ⊤ := by
  intro htop
  have h0 := (depth_eq_zero_iff S hS).mpr htop
  rw [hq] at h0
  exact Nat.succ_ne_zero 0 h0

/-! ## Depth one -/

theorem W_nonneg_of_depth_eq_one (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 1) : 0 ≤ W S := by
  classical
  have hne : S ≠ ⊤ := depth_one_ne_top S hS hq
  have hsum := cond_add_rho S hS
  rw [hq, Nat.one_mul] at hsum
  have hcle : cond S ≤ mult S := Nat.le.intro hsum
  have hcge : mult S ≤ cond S := mult_le_cond hS hne
  have hceq : cond S = mult S := Nat.le_antisymm hcle hcge
  have hrho0 : rho S = 0 := by
    have h1 : mult S + rho S = mult S + 0 := by
      calc
        mult S + rho S = cond S + rho S := by rw [hceq]
        _ = mult S := hsum
        _ = mult S + 0 := (Nat.add_zero (mult S)).symm
    exact Nat.add_left_cancel h1
  have hL : L S = {0} := by
    ext x
    rw [mem_L, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hxS⟩
      by_contra hx0
      have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hmx := mult_le hxS hxpos
      rw [hceq] at hlt
      exact (Nat.not_lt_of_ge hmx) hlt
    · intro hx
      rw [hx]
      exact ⟨cond_pos_of_ne_top hS hne, S.zero_mem⟩
  have hP : Pleft S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h := (mem_Pleft S).mp hx
    have hmx := mult_le h.1.1 h.1.2.1
    rw [hceq] at h
    exact (Nat.not_lt_of_ge hmx) h.2
  have hSlevel_prim : ∀ x ∈ Slevel S (depth S), IsPrimitive S x := by
    intro x hx
    have h := (mem_Slevel S).mp hx
    rw [hq] at h
    have hin := h.1
    unfold inLevel at hin
    have hlow : mult S ≤ x := by
      have h1 := hin.1
      rw [Nat.one_mul, hrho0, Nat.sub_zero] at h1
      exact h1
    have hup : x < 2 * mult S := by
      have hu := hin.2
      rw [hrho0, Nat.sub_zero] at hu
      have h2 : (1 + 1) * mult S = 2 * mult S := by
        rw [Nat.add_mul, Nat.one_mul]
      rwa [h2] at hu
    refine ⟨h.2, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (mult_pos hS) hlow
    · intro y z hy hz hyp hzp heq
      have hym := mult_le hy hyp
      have hzm := mult_le hz hzp
      have h2m : 2 * mult S ≤ y + z := by
        rw [Nat.two_mul]
        exact Nat.add_le_add hym hzm
      rw [heq] at hup
      exact (Nat.not_lt_of_ge h2m) hup
  have hD : Dq S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    unfold Dq at hx
    rw [Finset.mem_filter] at hx
    exact hx.2 (hSlevel_prim x hx.1)
  have hn : nLeft S = 0 := by
    unfold nLeft
    rw [hP, Finset.card_empty]
  have hdq : dq S = 0 := by
    unfold dq
    rw [hD, Finset.card_empty]
  have hW0 : W0 S = 0 := by
    unfold W0
    rw [hn, hdq, hL, hrho0, hq, Finset.card_singleton]
    ring
  have hdec := W_eq_W0_add_pq S hS hne
  rw [hdec, hW0]
  have hdiff0 : ((L S).card : ℤ) - (depth S : ℤ) = 0 := by
    rw [hL, hq, Finset.card_singleton]
    exact sub_self ((1 : ℕ) : ℤ)
  rw [hdiff0, mul_zero, add_zero]

/-! ## Depth two -/

private lemma cond_eq_two_mul_sub_rho (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 2) :
    cond S = 2 * mult S - rho S := by
  rw [cond_eq_depth_mul_sub_rho S hS, hq]

private lemma inLevel_one_iff_depth_two (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 2) {x : ℕ} :
    inLevel S 1 x ↔ mult S - rho S ≤ x ∧ x < cond S := by
  unfold inLevel
  have hupper : (1 + 1) * mult S - rho S = cond S := by
    have h2 : (1 + 1) * mult S = 2 * mult S := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h2, ← cond_eq_two_mul_sub_rho S hS hq]
  rw [Nat.one_mul, hupper]

private lemma Slevel_one_eq_L_sdiff_zero_depth_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S = 2) :
    Slevel S 1 = L S \ {0} := by
  classical
  ext x
  rw [mem_Slevel S, Finset.mem_sdiff, Finset.mem_singleton, mem_L]
  constructor
  · rintro ⟨hlev, hxS⟩
    have hlev' := (inLevel_one_iff_depth_two S hS hq).mp hlev
    refine ⟨⟨hlev'.2, hxS⟩, ?_⟩
    intro hx0
    rw [hx0] at hlev'
    have hpos : 0 < mult S - rho S := Nat.sub_pos_of_lt (rho_lt_mult S hS)
    exact (Nat.lt_irrefl 0) (Nat.lt_of_lt_of_le hpos hlev'.1)
  · rintro ⟨⟨hxc, hxS⟩, hxne⟩
    have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
    refine ⟨?_, hxS⟩
    exact (inLevel_one_iff_depth_two S hS hq).mpr
      ⟨le_trans (Nat.sub_le (mult S) (rho S)) (mult_le hxS hxpos), hxc⟩

private lemma Pleft_eq_Slevel_one_depth_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S = 2) :
    Pleft S = Slevel S 1 := by
  classical
  ext x
  rw [mem_Pleft S, mem_Slevel S]
  constructor
  · rintro ⟨hprim, hxc⟩
    have hxpos := hprim.2.1
    have hxS := hprim.1
    refine ⟨?_, hxS⟩
    exact (inLevel_one_iff_depth_two S hS hq).mpr
      ⟨le_trans (Nat.sub_le (mult S) (rho S)) (mult_le hxS hxpos), hxc⟩
  · rintro ⟨hlev, hxS⟩
    have hlev' := (inLevel_one_iff_depth_two S hS hq).mp hlev
    refine ⟨⟨hxS, ?_, ?_⟩, hlev'.2⟩
    · exact Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt (rho_lt_mult S hS)) hlev'.1
    · intro y z hy hz hyp hzp heq
      have hym := mult_le hy hyp
      have hzm := mult_le hz hzp
      have h2m : 2 * mult S ≤ y + z := by
        rw [Nat.two_mul]
        exact Nat.add_le_add hym hzm
      have hxlt : x < 2 * mult S := by
        have hc := cond_eq_two_mul_sub_rho S hS hq
        rw [hc] at hlev'
        exact lt_of_lt_of_le hlev'.2 (Nat.sub_le (2 * mult S) (rho S))
      rw [heq] at hxlt
      exact (Nat.not_lt_of_ge h2m) hxlt

private lemma card_L_eq_nLeft_add_one_depth_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S = 2) :
    (L S).card = nLeft S + 1 := by
  classical
  have hne : S ≠ ⊤ := depth_two_ne_top S hS hq
  have hP : Pleft S = Slevel S 1 := Pleft_eq_Slevel_one_depth_two S hS hq
  have hn : nLeft S = (Slevel S 1).card := by
    unfold nLeft
    rw [hP]
  have hLins : L S = insert 0 (Slevel S 1) := by
    ext x
    rw [Finset.mem_insert]
    constructor
    · intro hx
      have hxL : x ∈ L S := hx
      rw [mem_L] at hx
      rcases Nat.eq_zero_or_pos x with hx0 | hxpos
      · exact Or.inl hx0
      · right
        rw [Slevel_one_eq_L_sdiff_zero_depth_two S hS hq]
        exact Finset.mem_sdiff.mpr
          ⟨hxL, by rw [Finset.mem_singleton]; exact Nat.ne_of_gt hxpos⟩
    · intro hx
      rcases hx with rfl | hxlev
      · rw [mem_L]
        exact ⟨cond_pos_of_ne_top hS hne, S.zero_mem⟩
      · exact Slevel_subset_L S hS (by rw [hq]; exact Nat.one_lt_two) hxlev
  have h0not : 0 ∉ Slevel S 1 := by
    intro h0mem
    have h := (mem_Slevel S).mp h0mem
    have hlev := (inLevel_one_iff_depth_two S hS hq).mp h.1
    have hpos : 0 < mult S - rho S := Nat.sub_pos_of_lt (rho_lt_mult S hS)
    exact (Nat.lt_irrefl 0) (Nat.lt_of_lt_of_le hpos hlev.1)
  rw [hLins, Finset.card_insert_of_notMem h0not, hn]

private def sym2Sum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => a + b, Nat.add_comm⟩

private lemma Dq_subset_sym2_Pleft_depth_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S = 2) :
    Dq S ⊆ (Pleft S).sym2.image sym2Sum := by
  classical
  intro x hx
  unfold Dq at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨hxSlev, hxnotprim⟩ := hx
  rw [hq] at hxSlev
  have hSlev' : x ∈ Slevel S (depth S) := by
    rw [hq]
    exact hxSlev
  have hlev := (mem_Slevel S).mp hSlev'
  have hqc := (inLevel_q_iff S hS).mp hlev.1
  have hxS := hlev.2
  have hne : S ≠ ⊤ := depth_two_ne_top S hS hq
  have hposx : 0 < x := lt_of_lt_of_le (cond_pos_of_ne_top hS hne) hqc.1
  have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra hno
    apply hxnotprim
    refine ⟨hxS, hposx, ?_⟩
    intro y z hy hz hyp hzp heq
    exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
  obtain ⟨y, z, hyS, hzS, hyp, hzp, hsum⟩ := hdecomp
  have hPleft := Pleft_eq_Slevel_one_depth_two S hS hq
  have hLdiff := Slevel_one_eq_L_sdiff_zero_depth_two S hS hq
  have hyP : y ∈ Pleft S := by
    rw [hPleft, hLdiff, Finset.mem_sdiff, Finset.mem_singleton, mem_L]
    refine ⟨⟨?_, hyS⟩, Nat.ne_of_gt hyp⟩
    have hzge := mult_le hzS hzp
    have hxlt : y + z < cond S + mult S := by
      rw [← hsum]
      exact hqc.2
    have hle : y + mult S ≤ y + z := Nat.add_le_add_left hzge y
    have hlt : y + mult S < cond S + mult S := lt_of_le_of_lt hle hxlt
    exact Nat.lt_of_add_lt_add_right hlt
  have hzP : z ∈ Pleft S := by
    rw [hPleft, hLdiff, Finset.mem_sdiff, Finset.mem_singleton, mem_L]
    refine ⟨⟨?_, hzS⟩, Nat.ne_of_gt hzp⟩
    have hyge := mult_le hyS hyp
    have hxlt : y + z < cond S + mult S := by
      rw [← hsum]
      exact hqc.2
    have hle : z + mult S ≤ y + z := by
      have h := Nat.add_le_add_right hyge z
      rwa [Nat.add_comm (mult S) z] at h
    have hlt : z + mult S < cond S + mult S := lt_of_le_of_lt hle hxlt
    exact Nat.lt_of_add_lt_add_right hlt
  rw [Finset.mem_image]
  refine ⟨s(y, z), ?_, ?_⟩
  · rw [Finset.mk_mem_sym2_iff]
    exact ⟨hyP, hzP⟩
  · rw [sym2Sum, Sym2.lift_mk]
    exact hsum.symm

private lemma dq_le_choose_depth_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S = 2) :
    dq S ≤ Nat.choose (nLeft S + 1) 2 := by
  classical
  have hsub := Dq_subset_sym2_Pleft_depth_two S hS hq
  have h1 : (Dq S).card ≤ ((Pleft S).sym2.image sym2Sum).card :=
    Finset.card_le_card hsub
  have h2 : ((Pleft S).sym2.image sym2Sum).card ≤ (Pleft S).sym2.card :=
    Finset.card_image_le
  have h3 : (Pleft S).sym2.card = Nat.choose ((Pleft S).card + 1) 2 :=
    Finset.card_sym2 (Pleft S)
  have hPL : (Pleft S).card = nLeft S := rfl
  unfold dq
  exact le_trans h1 (le_trans h2 (by rw [h3, hPL]))

private lemma two_mul_choose_succ (n : ℕ) :
    2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  rw [Nat.choose_two_right]
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub]
  have hdiv : 2 ∣ (n + 1) * n := by
    have h := Nat.two_dvd_mul_add_one n
    rwa [Nat.mul_comm n (n + 1)] at h
  rw [Nat.mul_div_cancel' hdiv]
  exact Nat.mul_comm (n + 1) n

private lemma two_mul_choose_succ_int (n : ℕ) :
    (2 : ℤ) * (Nat.choose (n + 1) 2 : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  have h := two_mul_choose_succ n
  exact_mod_cast h

theorem W0_ge_rho_of_depth_eq_two (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 2) :
    (rho S : ℤ) ≤ W0 S := by
  have hL := card_L_eq_nLeft_add_one_depth_two S hS hq
  have hdq := dq_le_choose_depth_two S hS hq
  have hdqZ : (dq S : ℤ) ≤ (Nat.choose (nLeft S + 1) 2 : ℤ) := by
    exact_mod_cast hdq
  have h2dq : (2 : ℤ) * (dq S : ℤ) ≤ (nLeft S : ℤ) * ((nLeft S : ℤ) + 1) := by
    calc
      (2 : ℤ) * (dq S : ℤ)
          ≤ (2 : ℤ) * (Nat.choose (nLeft S + 1) 2 : ℤ) :=
            mul_le_mul_of_nonneg_left hdqZ (Int.natCast_nonneg 2)
      _ = (nLeft S : ℤ) * ((nLeft S : ℤ) + 1) :=
            two_mul_choose_succ_int (nLeft S)
  have hnonneg : (0 : ℤ) ≤
      (nLeft S : ℤ) * ((nLeft S : ℤ) + 1) - (2 : ℤ) * (dq S : ℤ) :=
    sub_nonneg.mpr h2dq
  have hgoal : (rho S : ℤ) ≤
      (nLeft S : ℤ) * ((nLeft S : ℤ) + 1) - (2 : ℤ) * (dq S : ℤ) + (rho S : ℤ) := by
    calc
      (rho S : ℤ) = 0 + (rho S : ℤ) := (zero_add (rho S : ℤ)).symm
      _ ≤ ((nLeft S : ℤ) * ((nLeft S : ℤ) + 1) - (2 : ℤ) * (dq S : ℤ)) + (rho S : ℤ) :=
            add_le_add hnonneg (le_refl (rho S : ℤ))
      _ = (nLeft S : ℤ) * ((nLeft S : ℤ) + 1) - (2 : ℤ) * (dq S : ℤ) + (rho S : ℤ) := by
            ring
  unfold W0
  rw [hL, hq]
  push_cast
  exact hgoal

theorem W_nonneg_of_depth_eq_two (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S = 2) : 0 ≤ W S := by
  have hne : S ≠ ⊤ := depth_two_ne_top S hS hq
  have hW0rho := W0_ge_rho_of_depth_eq_two S hS hq
  have hdec := W_eq_W0_add_pq S hS hne
  have hLge := card_L_ge_depth S hS
  have hW0 : (0 : ℤ) ≤ W0 S :=
    le_trans (Int.natCast_nonneg (rho S)) hW0rho
  have hpq : (0 : ℤ) ≤ (pq S : ℤ) := Int.natCast_nonneg (pq S)
  have hLZ : (depth S : ℤ) ≤ ((L S).card : ℤ) := by exact_mod_cast hLge
  have hdiff : (0 : ℤ) ≤ ((L S).card : ℤ) - (depth S : ℤ) := sub_nonneg.mpr hLZ
  have hprod : (0 : ℤ) ≤ (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) :=
    mul_nonneg hpq hdiff
  rw [hdec]
  exact add_nonneg hW0 hprod

theorem W_nonneg_of_depth_le_two (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : depth S ≤ 2) : 0 ≤ W S := by
  rcases Nat.eq_zero_or_pos (depth S) with hq0 | hqpos
  · have htop := (depth_eq_zero_iff S hS).mp hq0
    rw [htop, W_top_eq_zero]
  · rcases Nat.lt_or_ge 1 (depth S) with h1 | h1
    · have h2 : depth S = 2 := Nat.le_antisymm hq (Nat.succ_le_of_lt h1)
      exact W_nonneg_of_depth_eq_two S hS h2
    · have h1eq : depth S = 1 := Nat.le_antisymm h1 hqpos
      exact W_nonneg_of_depth_eq_one S hS h1eq

/-! ## The minimal cardinality case `|L| = q` -/

private lemma multiples_subset_L (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq1 : 1 ≤ depth S) :
    (Finset.range (depth S)).image (fun j => j * mult S) ⊆ L S := by
  classical
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [Finset.mem_range] at hj
  rw [mem_L]
  refine ⟨?_, mul_mult_mem S hS j⟩
  have hjle : j ≤ depth S - 1 := Nat.le_sub_one_of_lt hj
  have hmul : j * mult S ≤ (depth S - 1) * mult S :=
    Nat.mul_le_mul_right (mult S) hjle
  exact lt_of_le_of_lt hmul (sub_one_mul_lt_cond S hS hq1)

private lemma card_multiples (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    ((Finset.range (depth S)).image (fun j => j * mult S)).card = depth S := by
  classical
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (depth S)
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_right (mult_pos hS) hab

private lemma L_eq_multiples_of_card_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq1 : 1 ≤ depth S)
    (hL : (L S).card = depth S) :
    L S = (Finset.range (depth S)).image (fun j => j * mult S) := by
  classical
  have hsub := multiples_subset_L S hS hq1
  have hcard := card_multiples S hS
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hL, hcard])).symm

private lemma Pleft_eq_singleton_of_card_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S)
    (hL : (L S).card = depth S) :
    Pleft S = {mult S} := by
  classical
  have hq1 : 1 ≤ depth S := Nat.le_trans (Nat.le_succ 1) hq
  have hqsub : 1 ≤ depth S - 1 := by
    have h1 : 1 < depth S := Nat.lt_of_lt_of_le Nat.one_lt_two hq
    exact Nat.le_sub_one_of_lt h1
  have hmP : mult S ∈ Pleft S := by
    rw [mem_Pleft]
    refine ⟨isPrimitive_mult S hS, ?_⟩
    have h1 : 1 * mult S ≤ (depth S - 1) * mult S :=
      Nat.mul_le_mul_right (mult S) hqsub
    have h2 : mult S ≤ (depth S - 1) * mult S := by
      rwa [Nat.one_mul] at h1
    exact lt_of_le_of_lt h2 (sub_one_mul_lt_cond S hS hq1)
  have hsub : Pleft S ⊆ {mult S} := by
    intro x hx
    rw [Finset.mem_singleton]
    have hx' := (mem_Pleft S).mp hx
    have hxprim : IsPrimitive S x := hx'.1
    have hxL : x ∈ L S := (mem_L S).mpr ⟨hx'.2, hxprim.1⟩
    rw [L_eq_multiples_of_card_eq_depth S hS hq1 hL] at hxL
    rw [Finset.mem_image] at hxL
    obtain ⟨j, hj, rfl⟩ := hxL
    rw [Finset.mem_range] at hj
    have hjne : j ≠ 0 := by
      intro hj0
      rw [hj0, Nat.zero_mul] at hxprim
      exact (Nat.lt_irrefl 0) hxprim.2.1
    have hjposj : 1 ≤ j := Nat.pos_of_ne_zero hjne
    rcases Nat.eq_or_lt_of_le hjposj with hj1 | hj2
    · rw [← hj1, Nat.one_mul]
    · exfalso
      have hjsub : 0 < j - 1 := Nat.sub_pos_of_lt hj2
      have hpos : 0 < (j - 1) * mult S := Nat.mul_pos hjsub (mult_pos hS)
      have hjeq : j = (j - 1) + 1 := (Nat.sub_add_cancel hjposj).symm
      have hdecomp : j * mult S = mult S + (j - 1) * mult S := by
        calc
          j * mult S = ((j - 1) + 1) * mult S := congrArg (fun t => t * mult S) hjeq
          _ = (j - 1) * mult S + 1 * mult S := Nat.add_mul _ _ _
          _ = (j - 1) * mult S + mult S := by rw [Nat.one_mul]
          _ = mult S + (j - 1) * mult S := Nat.add_comm _ _
      exact hxprim.2.2 (mult S) ((j - 1) * mult S) (mult_mem hS)
        (mul_mult_mem S hS (j - 1)) (mult_pos hS) hpos hdecomp
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmP)

private lemma q_mul_inLevel_q (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    inLevel S (depth S) (depth S * mult S) := by
  rw [inLevel_q_iff S hS]
  constructor
  · rw [← cond_add_rho S hS]
    exact Nat.le_add_right (cond S) (rho S)
  · have h := q_succ_mul_sub_rho S hS
    have hpos : 0 < mult S - rho S := Nat.sub_pos_of_lt (rho_lt_mult S hS)
    have hsplit : (depth S + 1) * mult S - rho S =
        depth S * mult S + (mult S - rho S) := by
      rw [Nat.succ_mul]
      exact Nat.add_sub_assoc (Nat.le_of_lt (rho_lt_mult S hS)) (depth S * mult S)
    rw [← h, hsplit]
    exact Nat.lt_add_of_pos_right hpos

private lemma q_mul_not_primitive (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ depth S) : ¬ IsPrimitive S (depth S * mult S) := by
  intro hp
  have hqle : 1 ≤ depth S := Nat.le_trans (Nat.le_succ 1) hq
  have hqsub : 0 < depth S - 1 := by
    have h1 : 1 < depth S := Nat.lt_of_lt_of_le Nat.one_lt_two hq
    exact Nat.sub_pos_of_lt h1
  have hpos : 0 < (depth S - 1) * mult S := Nat.mul_pos hqsub (mult_pos hS)
  have hdecomp : depth S * mult S = mult S + (depth S - 1) * mult S := by
    have hjeq : depth S = (depth S - 1) + 1 := (Nat.sub_add_cancel hqle).symm
    calc
      depth S * mult S = ((depth S - 1) + 1) * mult S := congrArg (fun t => t * mult S) hjeq
      _ = (depth S - 1) * mult S + 1 * mult S := Nat.add_mul _ _ _
      _ = (depth S - 1) * mult S + mult S := by rw [Nat.one_mul]
      _ = mult S + (depth S - 1) * mult S := Nat.add_comm _ _
  exact hp.2.2 (mult S) ((depth S - 1) * mult S) (mult_mem hS)
    (mul_mult_mem S hS (depth S - 1)) (mult_pos hS) hpos hdecomp

private lemma Dq_eq_singleton_of_card_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S)
    (hL : (L S).card = depth S) :
    Dq S = {depth S * mult S} := by
  classical
  have hq1 : 1 ≤ depth S := Nat.le_trans (Nat.le_succ 1) hq
  have hne : S ≠ ⊤ := by
    intro htop
    have h0 := (depth_eq_zero_iff S hS).mpr htop
    have h1 : 1 ≤ depth S := hq1
    rw [h0] at h1
    exact Nat.not_succ_le_zero 0 h1
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    unfold Dq at hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxSlev, hxnotprim⟩ := hx
    have hSlev := (mem_Slevel S).mp hxSlev
    have hqc := (inLevel_q_iff S hS).mp hSlev.1
    have hxS := hSlev.2
    have hposx : 0 < x := lt_of_lt_of_le (cond_pos_of_ne_top hS hne) hqc.1
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra hno
      apply hxnotprim
      refine ⟨hxS, hposx, ?_⟩
      intro y z hy hz hyp hzp heq
      exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
    obtain ⟨y, z, hyS, hzS, hyp, hzp, hsum⟩ := hdecomp
    have hyc : y < cond S := by
      have hzge := mult_le hzS hzp
      have hxlt : y + z < cond S + mult S := by rw [← hsum]; exact hqc.2
      have hle : y + mult S ≤ y + z := Nat.add_le_add_left hzge y
      have hlt : y + mult S < cond S + mult S := lt_of_le_of_lt hle hxlt
      exact Nat.lt_of_add_lt_add_right hlt
    have hzc : z < cond S := by
      have hyge := mult_le hyS hyp
      have hxlt : y + z < cond S + mult S := by rw [← hsum]; exact hqc.2
      have hle : z + mult S ≤ y + z := by
        have h := Nat.add_le_add_right hyge z
        rwa [Nat.add_comm (mult S) z] at h
      have hlt : z + mult S < cond S + mult S := lt_of_le_of_lt hle hxlt
      exact Nat.lt_of_add_lt_add_right hlt
    have hLset := L_eq_multiples_of_card_eq_depth S hS hq1 hL
    have hyL : y ∈ L S := (mem_L S).mpr ⟨hyc, hyS⟩
    rw [hLset] at hyL
    rw [Finset.mem_image] at hyL
    obtain ⟨a, ha, hay⟩ := hyL
    have hzL : z ∈ L S := (mem_L S).mpr ⟨hzc, hzS⟩
    rw [hLset] at hzL
    rw [Finset.mem_image] at hzL
    obtain ⟨b, hb, hbz⟩ := hzL
    rw [Finset.mem_range] at ha hb
    have hapos : 0 < a := by
      by_contra hnot
      have ha0 : a = 0 := Nat.eq_zero_of_not_pos hnot
      rw [ha0, Nat.zero_mul] at hay
      exact (Nat.ne_of_gt hyp) hay.symm
    have hbpos : 0 < b := by
      by_contra hnot
      have hb0 : b = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hb0, Nat.zero_mul] at hbz
      exact (Nat.ne_of_gt hzp) hbz.symm
    have hxeq : x = (a + b) * mult S := by
      rw [hsum, ← hay, ← hbz, Nat.add_mul]
    have hlow : (depth S - 1) * mult S < (a + b) * mult S := by
      rw [← hxeq]
      exact lt_of_lt_of_le (sub_one_mul_lt_cond S hS hq1) hqc.1
    have hup : (a + b) * mult S < (depth S + 1) * mult S := by
      rw [← hxeq]
      have hqc2 : x < (depth S + 1) * mult S - rho S := by
        rw [q_succ_mul_sub_rho S hS]
        exact hqc.2
      exact lt_of_lt_of_le hqc2 (Nat.sub_le ((depth S + 1) * mult S) (rho S))
    have hablow : depth S - 1 < a + b := Nat.lt_of_mul_lt_mul_right hlow
    have habup : a + b < depth S + 1 := Nat.lt_of_mul_lt_mul_right hup
    have hab1 : depth S ≤ a + b := by
      have h : depth S - 1 + 1 ≤ a + b := Nat.succ_le_of_lt hablow
      rwa [Nat.sub_add_cancel hq1] at h
    have hab2 : a + b ≤ depth S := Nat.le_of_lt_succ habup
    have hab : a + b = depth S := Nat.le_antisymm hab2 hab1
    rw [hxeq, hab]
  · intro hx
    rw [hx]
    unfold Dq
    rw [Finset.mem_filter]
    constructor
    · rw [mem_Slevel S]
      exact ⟨q_mul_inLevel_q S hS, mul_mult_mem S hS (depth S)⟩
    · exact q_mul_not_primitive S hS hq

theorem W_nonneg_of_card_L_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hL : (L S).card = depth S) :
    0 ≤ W S := by
  rcases Nat.eq_zero_or_pos (depth S) with hq0 | hqpos
  · have htop := (depth_eq_zero_iff S hS).mp hq0
    rw [htop, W_top_eq_zero]
  · rcases Nat.lt_or_ge 1 (depth S) with h1 | h1
    · have hq2 : 2 ≤ depth S := Nat.succ_le_of_lt h1
      have hne : S ≠ ⊤ := by
        intro htop
        have h0 := (depth_eq_zero_iff S hS).mpr htop
        rw [h0] at hq2
        exact Nat.not_succ_le_zero 1 hq2
      have hP := Pleft_eq_singleton_of_card_eq_depth S hS hq2 hL
      have hD := Dq_eq_singleton_of_card_eq_depth S hS hq2 hL
      have hn1 : nLeft S = 1 := by
        unfold nLeft
        rw [hP, Finset.card_singleton]
      have hdq1 : dq S = 1 := by
        unfold dq
        rw [hD, Finset.card_singleton]
      have hW0eq : W0 S = (rho S : ℤ) := by
        unfold W0
        rw [hn1, hdq1, hL]
        ring
      have hdec := W_eq_W0_add_pq S hS hne
      rw [hdec, hW0eq]
      have hqq : ((L S).card : ℤ) - (depth S : ℤ) = 0 := by
        rw [hL]
        exact sub_self ((depth S : ℕ) : ℤ)
      rw [hqq, mul_zero, add_zero]
      exact Int.natCast_nonneg (rho S)
    · have h1eq : depth S = 1 := Nat.le_antisymm h1 hqpos
      exact W_nonneg_of_depth_eq_one S hS h1eq


/-! ## The `|P ∩ L| ≤ 1` case -/

private lemma mult_mem_Pleft_of_two_le_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S) :
    mult S ∈ Pleft S := by
  rw [mem_Pleft]
  refine ⟨isPrimitive_mult S hS, ?_⟩
  have hq1 : 1 ≤ depth S := Nat.le_trans (Nat.le_succ 1) hq
  have hqsub : 1 ≤ depth S - 1 := by
    have h1 : 1 < depth S := Nat.lt_of_lt_of_le Nat.one_lt_two hq
    exact Nat.le_sub_one_of_lt h1
  have h1 : 1 * mult S ≤ (depth S - 1) * mult S :=
    Nat.mul_le_mul_right (mult S) hqsub
  have h2 : mult S ≤ (depth S - 1) * mult S := by
    rwa [Nat.one_mul] at h1
  exact lt_of_le_of_lt h2 (sub_one_mul_lt_cond S hS hq1)

private lemma Pleft_eq_singleton_of_nLeft_eq_one (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S) (hn : nLeft S = 1) :
    Pleft S = {mult S} := by
  have hmP := mult_mem_Pleft_of_two_le_depth S hS hq
  have hcard : (Pleft S).card = 1 := hn
  have huniq := Finset.card_le_one.mp (le_of_eq hcard)
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmP, fun x hx => huniq x hx (mult S) hmP⟩

private lemma mem_L_eq_mul_of_nLeft_eq_one (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S) (hn : nLeft S = 1)
    {x : ℕ} (hx : x ∈ L S) :
    ∃ k : ℕ, x = k * mult S := by
  classical
  have hP := Pleft_eq_singleton_of_nLeft_eq_one S hS hq hn
  have hsum : ∀ y, y ∈ S → 0 < y → y < cond S → ∃ k : ℕ, y = k * mult S := by
    intro y
    induction y using Nat.strong_induction_on with
    | ind y ih =>
      intro hyS hypos hyc
      by_cases hprim : IsPrimitive S y
      · have hyP : y ∈ Pleft S := (mem_Pleft S).mpr ⟨hprim, hyc⟩
        rw [hP] at hyP
        have hym : y = mult S := Finset.mem_singleton.mp hyP
        exact ⟨1, by rw [hym, Nat.one_mul]⟩
      · have hdecomp : ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ y = a + b := by
          by_contra hno
          apply hprim
          refine ⟨hyS, hypos, ?_⟩
          intro a b ha hb hap hbp heq
          exact hno ⟨a, b, ha, hb, hap, hbp, heq⟩
        obtain ⟨a, b, haS, hbS, hap, hbp, hsumab⟩ := hdecomp
        have halt : a < y := by
          rw [hsumab]
          exact Nat.lt_add_of_pos_right hbp
        have hblt : b < y := by
          rw [hsumab, Nat.add_comm]
          exact Nat.lt_add_of_pos_right hap
        obtain ⟨ka, hka⟩ := ih a halt haS hap (lt_trans halt hyc)
        obtain ⟨kb, hkb⟩ := ih b hblt hbS hbp (lt_trans hblt hyc)
        refine ⟨ka + kb, ?_⟩
        rw [hsumab, hka, hkb, Nat.add_mul]
  rw [mem_L] at hx
  rcases Nat.eq_zero_or_pos x with hx0 | hxpos
  · exact ⟨0, by rw [hx0, Nat.zero_mul]⟩
  · exact hsum x hx.2 hxpos hx.1

theorem W_nonneg_of_nLeft_le_one (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hn : nLeft S ≤ 1) : 0 ≤ W S := by
  rcases Nat.eq_zero_or_pos (depth S) with hq0 | hqpos
  · have htop := (depth_eq_zero_iff S hS).mp hq0
    rw [htop, W_top_eq_zero]
  · rcases Nat.lt_or_ge 1 (depth S) with h1 | h1
    · have hq2 : 2 ≤ depth S := Nat.succ_le_of_lt h1
      have hmP := mult_mem_Pleft_of_two_le_depth S hS hq2
      have h1le : 1 ≤ nLeft S := by
        unfold nLeft
        exact Finset.card_pos.mpr ⟨mult S, hmP⟩
      have hn1 : nLeft S = 1 := Nat.le_antisymm hn h1le
      have hLsubA : L S ⊆ (Finset.range (depth S)).image (fun j => j * mult S) := by
        intro x hxL
        obtain ⟨k, hk⟩ := mem_L_eq_mul_of_nLeft_eq_one S hS hq2 hn1 hxL
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_range.mpr ?_, hk.symm⟩
        have hxc : x < cond S := ((mem_L S).mp hxL).1
        have hkm : k * mult S < cond S := by
          rw [← hk]
          exact hxc
        have hqmul : k * mult S < depth S * mult S :=
          lt_of_lt_of_le hkm (cond_le_depth_mul S hS)
        exact Nat.lt_of_mul_lt_mul_right hqmul
      have hcard_le : (L S).card ≤ depth S := by
        have h := Finset.card_le_card hLsubA
        rw [card_multiples S hS] at h
        exact h
      have hLeq : (L S).card = depth S :=
        Nat.le_antisymm hcard_le (card_L_ge_depth S hS)
      exact W_nonneg_of_card_L_eq_depth S hS hLeq
    · have h1eq : depth S = 1 := Nat.le_antisymm h1 hqpos
      exact W_nonneg_of_depth_eq_one S hS h1eq


/-! ## Pointwise completion inequalities in the three equivalent forms -/

theorem completion_bound_of_depth_le_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S ≤ 2) :
    W0 S < 0 → -(W0 S) ≤
      (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) :=
  (wilf_nonneg_iff_completion S hS).mp (W_nonneg_of_depth_le_two S hS hq)

theorem deficit_bound_of_depth_le_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S ≤ 2) :
    (nLeft S : ℤ) * ((L S).card : ℤ) < (cond S : ℤ) →
      ((L S).card : ℤ) * (pq S : ℤ) ≥
        (cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ) :=
  (wilf_nonneg_iff_deficit S hS).mp (W_nonneg_of_depth_le_two S hS hq)

theorem ellW0_bound_of_depth_le_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S ≤ 2) :
    ((L S).card : ℤ) * W0 S ≥
      (((L S).card : ℤ) - (depth S : ℤ)) *
        ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)) :=
  (wilf_nonneg_iff_ellW0 S hS).mp (W_nonneg_of_depth_le_two S hS hq)

theorem completion_bound_of_card_L_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hL : (L S).card = depth S) :
    W0 S < 0 → -(W0 S) ≤
      (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) :=
  (wilf_nonneg_iff_completion S hS).mp (W_nonneg_of_card_L_eq_depth S hS hL)

theorem deficit_bound_of_card_L_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hL : (L S).card = depth S) :
    (nLeft S : ℤ) * ((L S).card : ℤ) < (cond S : ℤ) →
      ((L S).card : ℤ) * (pq S : ℤ) ≥
        (cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ) :=
  (wilf_nonneg_iff_deficit S hS).mp (W_nonneg_of_card_L_eq_depth S hS hL)

theorem ellW0_bound_of_card_L_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hL : (L S).card = depth S) :
    ((L S).card : ℤ) * W0 S ≥
      (((L S).card : ℤ) - (depth S : ℤ)) *
        ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)) :=
  (wilf_nonneg_iff_ellW0 S hS).mp (W_nonneg_of_card_L_eq_depth S hS hL)

theorem completion_bound_of_nLeft_le_one (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hn : nLeft S ≤ 1) :
    W0 S < 0 → -(W0 S) ≤
      (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) :=
  (wilf_nonneg_iff_completion S hS).mp (W_nonneg_of_nLeft_le_one S hS hn)

theorem deficit_bound_of_nLeft_le_one (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hn : nLeft S ≤ 1) :
    (nLeft S : ℤ) * ((L S).card : ℤ) < (cond S : ℤ) →
      ((L S).card : ℤ) * (pq S : ℤ) ≥
        (cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ) :=
  (wilf_nonneg_iff_deficit S hS).mp (W_nonneg_of_nLeft_le_one S hS hn)

theorem ellW0_bound_of_nLeft_le_one (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hn : nLeft S ≤ 1) :
    ((L S).card : ℤ) * W0 S ≥
      (((L S).card : ℤ) - (depth S : ℤ)) *
        ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)) :=
  (wilf_nonneg_iff_ellW0 S hS).mp (W_nonneg_of_nLeft_le_one S hS hn)


theorem W0_eq_rho_of_card_L_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S)
    (hL : (L S).card = depth S) :
    W0 S = (rho S : ℤ) := by
  have hP := Pleft_eq_singleton_of_card_eq_depth S hS hq hL
  have hD := Dq_eq_singleton_of_card_eq_depth S hS hq hL
  have hn1 : nLeft S = 1 := by
    unfold nLeft
    rw [hP, Finset.card_singleton]
  have hdq1 : dq S = 1 := by
    unfold dq
    rw [hD, Finset.card_singleton]
  unfold W0
  rw [hn1, hdq1, hL]
  ring

theorem W_eq_rho_of_card_L_eq_depth (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 2 ≤ depth S)
    (hL : (L S).card = depth S) :
    W S = (rho S : ℤ) := by
  have hne : S ≠ ⊤ := by
    intro htop
    have h0 := (depth_eq_zero_iff S hS).mpr htop
    rw [h0] at hq
    exact Nat.not_succ_le_zero 1 hq
  rw [W_eq_W0_add_pq S hS hne, W0_eq_rho_of_card_L_eq_depth S hS hq hL]
  have hqq : ((L S).card : ℤ) - (depth S : ℤ) = 0 := by
    rw [hL]
    exact sub_self ((depth S : ℕ) : ℤ)
  rw [hqq, mul_zero, add_zero]

end NSFormal
