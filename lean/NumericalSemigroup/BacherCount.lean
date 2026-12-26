import NumericalSemigroup.BacherSemigroup

/-!
# Apéry level counts and primitive-set structure for Bacher semigroups

This file proves that the `k`-fold sums of `Γ` are exactly the Apéry
elements below the last level, identifies `X_q \ P`, and computes the Apéry
level counts and `d_q`, `|L|` as finite binomial sums.
-/

open scoped BigOperators
open NumericalSemigroup
open BacherOrdinaryFail

namespace BacherOrdinaryFail
namespace BacherData

variable (D : BacherData)

/-- Membership in the constructed semigroup. -/
lemma mem_NS_iff {x : ℕ} :
    x ∈ D.NS ↔ AperyCertificate.InMonoid D.gs x ∨ D.c ≤ x := by
  change x ∈ D.NS.carrier ↔ _
  simp [NS, AperyCertificate.ofGenerators, AperyCertificate.genCarrier]

/-- The multiplicity `m` belongs to the semigroup. -/
lemma m_mem_NS : D.m ∈ D.NS := by
  have hmem : D.m ∈ AperyCertificate.genCarrier D.gs D.c :=
    Or.inl (AperyCertificate.InMonoid.of_mem D.m_mem_gs)
  change D.m ∈ D.NS.carrier
  simpa [NS, AperyCertificate.ofGenerators] using hmem

/-- The level map `k ↦ floor(k g / m)` is strictly increasing. -/
lemma level_strictMono {k k' : ℕ} (hlt : k < k') :
    k * D.g / D.m < k' * D.g / D.m := by
  have hm : 0 < D.m := by have := D.hm2; omega
  have hgm : D.m < D.g := D.hg_gt_m
  have hkg_le : (k * D.g / D.m) * D.m ≤ k * D.g := Nat.div_mul_le_self _ _
  have hkgt : k * D.g + D.g ≤ k' * D.g := by
    have hk1 : k + 1 ≤ k' := by omega
    calc
      k * D.g + D.g = (k + 1) * D.g := by ring
      _ ≤ k' * D.g := Nat.mul_le_mul_right D.g hk1
  have hle : (k * D.g / D.m + 1) * D.m ≤ k' * D.g := by
    have hexp : (k * D.g / D.m + 1) * D.m =
        (k * D.g / D.m) * D.m + D.m := by ring
    omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hm).2 hle)

/-- For `k < h`, the level of `k` is strictly below `q`. -/
lemma level_lt_q_of_lt_h {k : ℕ} (hk : k < D.h) :
    k * D.g / D.m < D.q := by
  have h := D.level_strictMono hk
  rw [D.hlevel_h] at h
  exact h

/-- Uniqueness of the level interval for `rho = 0`. -/
lemma inLevel_nat_unique {i j x : ℕ}
    (hi : i * D.m ≤ x ∧ x < (i + 1) * D.m)
    (hj : j * D.m ≤ x ∧ x < (j + 1) * D.m) : i = j := by
  have hm : 0 < D.m := by have := D.hm2; omega
  have hdi : x / D.m = i := Nat.div_eq_of_lt_le hi.1 hi.2
  have hdj : x / D.m = j := Nat.div_eq_of_lt_le hj.1 hj.2
  omega

/-- In natural-number form, `inLevel` for `NS` is `j m ≤ x < (j+1) m`. -/
lemma inLevel_nat_iff {j x : ℕ} :
    D.NS.inLevel j x ↔ j * D.m ≤ x ∧ x < (j + 1) * D.m := by
  unfold NumericalSemigroup.NS.inLevel
  rw [D.mult_eq, D.rho_eq, Nat.sub_zero, Nat.sub_zero]

/-- Every `k`-fold generator sum with `k ≤ h` is an Apéry element. -/
lemma symVal_isApery {k : ℕ} (hk : k ≤ D.h) (s : Sym (Fin D.r) k) :
    D.NS.IsApery (symVal D.g D.B D.r k s) := by
  refine ⟨D.symVal_mem k s, ?_⟩
  rw [D.mult_eq]
  by_cases hlt : symVal D.g D.B D.r k s < D.m
  · exact Or.inl hlt
  · right
    intro hsub
    have hc2 := D.hc2
    have hm2 := D.hm2
    have hB2 := D.hB2
    have hr2 := D.hr2
    have hoff := symOffset_le D.B D.r k D.d (by omega) hr2 D.hd_eq s
    have hsym : symVal D.g D.B D.r k s =
        k * D.g + symOffset D.B D.r k s := by
      unfold symVal
      rw [Nat.mul_comm D.g k]
    have hkgd : k * (D.g + D.d) ≤ D.h * (D.g + D.d) :=
      Nat.mul_le_mul_right (D.g + D.d) hk
    have hkadd : k * D.g + k * D.d = k * (D.g + D.d) := by rw [Nat.mul_add]
    have hdef := D.hc_def
    have hval_le : symVal D.g D.B D.r k s ≤ D.c + D.m - 1 := by omega
    have hsub_lt_c : symVal D.g D.B D.r k s - D.m < D.c := by omega
    have hsub_iff := (D.mem_NS_iff).1 hsub
    rcases hsub_iff with hin | htail
    · rcases D.inMonoid_to_symVal hin with ⟨a, k', s', heq⟩
      have hval_ge : D.m ≤ symVal D.g D.B D.r k s := by omega
      have hval_eq : symVal D.g D.B D.r k s =
          (a + 1) * D.m + symVal D.g D.B D.r k' s' := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hk'_le : k' ≤ D.h := by
        by_contra hnot
        have hkg_le : (D.h + 1) * D.g ≤ k' * D.g :=
          Nat.mul_le_mul_right D.g (by omega)
        have hsym'_ge : k' * D.g ≤ symVal D.g D.B D.r k' s' := by
          unfold symVal
          have : 0 ≤ symOffset D.B D.r k' s' := Nat.zero_le _
          rw [Nat.mul_comm D.g k']
          omega
        have hnext := D.hnext
        omega
      have hmod : symVal D.g D.B D.r k s % D.m =
          symVal D.g D.B D.r k' s' % D.m := by
        rw [hval_eq, Nat.mul_comm (a + 1) D.m, Nat.mul_add_mod]
      by_cases hkk : k = k'
      · subst hkk
        have hs_eq : s = s' := D.symVal_mod_inj_same hk hmod
        have hsame : symVal D.g D.B D.r k s' = symVal D.g D.B D.r k s := by
          rw [hs_eq]
        omega
      · exact D.symVal_residue_ne hk hk'_le hkk s s' hmod
    · omega

/-- Injectivity of `symVal` at a fixed length `k ≤ h`. -/
lemma symVal_injective_same {k : ℕ} (hk : k ≤ D.h) :
    Function.Injective (symVal D.g D.B D.r k) := by
  intro s s' h
  apply D.symVal_mod_inj_same hk
  rw [h]

/-- The exact characterization of Apéry elements in levels `j < q`. -/
lemma mem_Xlevel_iff {j x : ℕ} (hj : j < D.q) :
    x ∈ D.NS.Xlevel j ↔
      ∃ (k : ℕ) (hk : k ≤ D.h) (s : Sym (Fin D.r) k),
        j = k * D.g / D.m ∧ x = symVal D.g D.B D.r k s := by
  constructor
  · intro hx
    have hx' := (D.NS.mem_Xlevel).1 hx
    rcases hx' with ⟨hxap, hlev⟩
    have hxap' := (D.NS.mem_apery).1 hxap
    rcases hxap' with ⟨hxS, hmin⟩
    have hlev' := (D.inLevel_nat_iff).1 hlev
    have hc2 := D.hc2
    have hm2 := D.hm2
    have hq4 := D.hq4
    have hx_lt_c : x < D.c := by
      have hle : (j + 1) * D.m ≤ D.q * D.m :=
        Nat.mul_le_mul_right D.m (by omega)
      rw [← D.hc_eq] at hle
      omega
    have hS_iff := (D.mem_NS_iff).1 hxS
    rcases hS_iff with hin | htail
    · rcases D.inMonoid_to_symVal hin with ⟨a, k, s, hxeq⟩
      have ha0 : a = 0 := by
        by_contra hane
        have ha1 : 1 ≤ a := by omega
        have hx_ge : D.m ≤ x := by
          rw [hxeq]
          have : D.m ≤ a * D.m := by
            calc D.m = 1 * D.m := (Nat.one_mul D.m).symm
              _ ≤ a * D.m := Nat.mul_le_mul_right D.m ha1
          omega
        have hxm_mem : x - D.m ∈ D.NS := by
          have hcalc : x - D.m = (a - 1) * D.m + symVal D.g D.B D.r k s := by
            rw [hxeq]
            have ham : a * D.m = (a - 1) * D.m + D.m := by
              have haeq : a = (a - 1) + 1 := by omega
              conv_lhs => rw [haeq]
              rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [hcalc]
          exact D.NS.add_mem (ns_nat_mul_mem D.NS D.m_mem_NS (a - 1))
            (D.symVal_mem k s)
        rcases hmin with hlt | hnot
        · rw [D.mult_eq] at hlt
          omega
        · rw [D.mult_eq] at hnot
          exact hnot hxm_mem
      have hk_le : k ≤ D.h := by
        by_contra hnot
        have hkg_le : (D.h + 1) * D.g ≤ k * D.g :=
          Nat.mul_le_mul_right D.g (by omega)
        have hsym_ge : k * D.g ≤ symVal D.g D.B D.r k s := by
          unfold symVal
          have : 0 ≤ symOffset D.B D.r k s := Nat.zero_le _
          rw [Nat.mul_comm D.g k]
          omega
        have hnext := D.hnext
        omega
      have hx_sym : x = symVal D.g D.B D.r k s := by
        rw [hxeq, ha0]
        simp
      have hlevk := D.symVal_inLevel hk_le s
      have hlevk' := (D.inLevel_nat_iff).1 hlevk
      rw [← hx_sym] at hlevk'
      have hjeq : j = k * D.g / D.m :=
        D.inLevel_nat_unique hlev' hlevk'
      exact ⟨k, hk_le, s, hjeq, hx_sym⟩
    · omega
  · rintro ⟨k, hk, s, hjet, rfl⟩
    apply (D.NS.mem_Xlevel).2
    refine ⟨(D.NS.mem_apery).2 (D.symVal_isApery hk s), ?_⟩
    rw [D.inLevel_nat_iff]
    have h := (D.inLevel_nat_iff).1 (D.symVal_inLevel hk s)
    simpa [hjet] using h

/-- Cardinality of `Xlevel` when its level is attained at some index. -/
lemma Xlevel_card_of_level {k : ℕ} (hk : k < D.h) :
    (D.NS.Xlevel (k * D.g / D.m)).card = Nat.choose (D.r + k - 1) k := by
  have hk_le : k ≤ D.h := Nat.le_of_lt hk
  have hjq : k * D.g / D.m < D.q := D.level_lt_q_of_lt_h hk
  have himg : D.NS.Xlevel (k * D.g / D.m) =
      Finset.univ.image (symVal D.g D.B D.r k) := by
    ext x
    rw [Finset.mem_image, D.mem_Xlevel_iff hjq]
    constructor
    · rintro ⟨k', hk', s', hjeq, rfl⟩
      have hk'eq : k' = k := by
        by_cases hlt : k' < k
        · have := D.level_strictMono hlt
          omega
        · by_cases hgt : k < k'
          · have := D.level_strictMono hgt
            omega
          · omega
      subst hk'eq
      exact ⟨s', Finset.mem_univ _, rfl⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨k, hk_le, s, rfl, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (D.symVal_injective_same hk_le)]
  rw [Finset.card_univ, Sym.card_sym_eq_choose]
  simp

/-- `Xlevel j` is empty when no length `k ≤ h` reaches level `j`. -/
lemma Xlevel_eq_empty_of_no_level {j : ℕ} (hj : j < D.q)
    (hno : ∀ k : ℕ, k ≤ D.h → j ≠ k * D.g / D.m) :
    D.NS.Xlevel j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases (D.mem_Xlevel_iff hj).1 hx with ⟨k, hk, s, hjeq, hxs⟩
  exact hno k hk hjeq

/-- Fiber-sum formula for the Apéry level cardinalities at `j < q`. -/
lemma Xlevel_card_fiber {j : ℕ} (hj : j < D.q) :
    (D.NS.Xlevel j).card =
      ∑ k ∈ Finset.range (D.h + 1),
        if k * D.g / D.m = j then Nat.choose (D.r + k - 1) k else 0 := by
  classical
  by_cases hex : ∃ k ∈ Finset.range (D.h + 1), k * D.g / D.m = j
  · rcases hex with ⟨k0, hk0mem, hk0⟩
    have hk0_le : k0 ≤ D.h := by have := Finset.mem_range.1 hk0mem; omega
    have hk0_lt : k0 < D.h := by
      by_contra hnot
      have hk0eq : k0 = D.h := by omega
      rw [hk0eq, D.hlevel_h] at hk0
      omega
    have huniq : ∀ k ∈ Finset.range (D.h + 1), k * D.g / D.m = j → k = k0 := by
      intro k hkmem hklevel
      have hk_le : k ≤ D.h := by have := Finset.mem_range.1 hkmem; omega
      by_cases hlt : k < k0
      · have := D.level_strictMono hlt; omega
      · by_cases hlt' : k0 < k
        · have := D.level_strictMono hlt'; omega
        · omega
    rw [← hk0, D.Xlevel_card_of_level hk0_lt]
    rw [Finset.sum_eq_single k0]
    · simp [hk0]
    · intro k hkmem hne
      have hnelevel : k * D.g / D.m ≠ k0 * D.g / D.m := by
        intro hklevel
        apply hne
        apply huniq k hkmem
        rw [hklevel, hk0]
      simp [hnelevel]
    · intro hnot
      exact absurd hk0mem hnot
  · have hno : ∀ k : ℕ, k ≤ D.h → j ≠ k * D.g / D.m := by
      intro k hk hklevel
      exact hex ⟨k, Finset.mem_range.mpr (by omega), hklevel.symm⟩
    rw [D.Xlevel_eq_empty_of_no_level hj hno]
    rw [Finset.card_empty]
    symm
    apply Finset.sum_eq_zero
    intro k hkmem
    have hk_le : k ≤ D.h := by have := Finset.mem_range.1 hkmem; omega
    have hne : k * D.g / D.m ≠ j := fun h => hno k hk_le h.symm
    simp [hne]

/-- A positive-length `symVal` with at least two terms is not primitive. -/
lemma symVal_not_primitive_of_ge_two {k : ℕ} (hk : 2 ≤ k) (s : Sym (Fin D.r) k) :
    symVal D.g D.B D.r k s ∉ D.NS.primitives := by
  intro hprim
  have hk' : k = (k - 1) + 1 := by omega
  -- replace `k` by `(k-1)+1` to expose a `Sym.cons` decomposition
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk0 : 1 ≤ k0 := by omega
  obtain ⟨i, t, hs⟩ := Sym.exists_eq_cons_of_succ (s := s)
  have hxS : symVal D.g D.B D.r (k0 + 1) s ∈ D.NS := D.symVal_mem (k0 + 1) s
  have hpos : 0 < symVal D.g D.B D.r (k0 + 1) s := by
    have hgpos : 0 < D.g := by have := D.hg_gt_m; have := D.hm2; omega
    unfold symVal
    have hkpos : 0 < D.g * (k0 + 1) := Nat.mul_pos hgpos (by omega)
    have hoff := Nat.zero_le (symOffset D.B D.r (k0 + 1) s)
    omega
  have hprim' := (D.NS.mem_primitives).1 hprim
  have hgen_mem : genOf D.g D.B D.r i ∈ D.NS := by
    have hmem : genOf D.g D.B D.r i ∈ AperyCertificate.genCarrier D.gs D.c :=
      Or.inl (AperyCertificate.InMonoid.of_mem (by
        show BacherData.gamma D i ∈ D.gs
        exact D.gamma_mem_gs i))
    change genOf D.g D.B D.r i ∈ D.NS.carrier
    simpa [NS, AperyCertificate.ofGenerators] using hmem
  have hgen_pos : 0 < genOf D.g D.B D.r i := by
    unfold genOf
    have := D.hg_gt_m
    have := D.hm2
    omega
  have htail_mem : symVal D.g D.B D.r k0 t ∈ D.NS := D.symVal_mem k0 t
  have htail_pos : 0 < symVal D.g D.B D.r k0 t := by
    have hgpos : 0 < D.g := by have := D.hg_gt_m; have := D.hm2; omega
    unfold symVal
    have hkpos : 0 < D.g * k0 := Nat.mul_pos hgpos (by omega)
    have hoff := Nat.zero_le (symOffset D.B D.r k0 t)
    omega
  have hdecomp : symVal D.g D.B D.r (k0 + 1) s =
      genOf D.g D.B D.r i + symVal D.g D.B D.r k0 t := by
    rw [hs, symVal_cons]
  exact hprim'.2.2 (genOf D.g D.B D.r i) (symVal D.g D.B D.r k0 t)
    hgen_mem htail_mem hgen_pos htail_pos hdecomp

end BacherData
end BacherOrdinaryFail

namespace BacherOrdinaryFail
namespace BacherData

variable (D : BacherData)

/-- The elements of `X_q \ P` are exactly the `h`-fold sums of `Γ`. -/
lemma XqMinusP_eq_image :
    D.NS.XqMinusP = Finset.univ.image (symVal D.g D.B D.r D.h) := by
  classical
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    have hxmem : x ∈ D.NS.Xlevel D.NS.q ∧ x ∉ D.NS.primitives := by
      unfold NumericalSemigroup.NS.XqMinusP at hx
      exact Finset.mem_filter.mp hx
    rcases hxmem with ⟨hxX, hxnotprim⟩
    rw [D.q_eq] at hxX
    rcases (D.NS.mem_Xlevel).1 hxX with ⟨hxap, hlevq⟩
    have hqbound_q : D.q * D.m ≤ x ∧ x < (D.q + 1) * D.m :=
      (D.inLevel_nat_iff).1 hlevq
    have hqbound : D.c ≤ x ∧ x < D.c + D.m := by
      constructor
      · rw [D.hc_eq]
        exact hqbound_q.1
      · rw [D.hc_eq]
        have h2 := hqbound_q.2
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact h2
    rcases (D.NS.mem_apery).1 hxap with ⟨hxS, hmin⟩
    have hc2 := D.hc2
    have hxpos : 0 < x := by omega
    -- a non-primitive element is a sum of two positive semigroup elements
    have hdecomp : ∃ y z : ℕ, y ∈ D.NS ∧ z ∈ D.NS ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra hno
      apply hxnotprim
      rw [D.NS.mem_primitives]
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hyp hzp heq
      exact hno ⟨y, z, hy, hz, hyp, hzp, heq⟩
    rcases hdecomp with ⟨y, z, hyS, hzS, hyp, hzp, hxyz⟩
    have hy_ge_m : D.m ≤ y := by
      have := D.NS.mult_le hyS hyp
      rwa [D.mult_eq] at this
    have hz_ge_m : D.m ≤ z := by
      have := D.NS.mult_le hzS hzp
      rwa [D.mult_eq] at this
    have hy_lt_c : y < D.c := by omega
    have hz_lt_c : z < D.c := by omega
    have hyin : AperyCertificate.InMonoid D.gs y := by
      rcases (D.mem_NS_iff).1 hyS with h | h
      · exact h
      · omega
    have hzin : AperyCertificate.InMonoid D.gs z := by
      rcases (D.mem_NS_iff).1 hzS with h | h
      · exact h
      · omega
    have hxin : AperyCertificate.InMonoid D.gs x := by
      rw [hxyz]
      exact AperyCertificate.InMonoid.add hyin hzin
    rcases D.inMonoid_to_symVal hxin with ⟨a, k, s, hxeq⟩
    have ha0 : a = 0 := by
      by_contra hane
      have ha1 : 1 ≤ a := by omega
      have hx_ge : D.m ≤ x := by
        rw [hxeq]
        have : D.m ≤ a * D.m := by
          calc D.m = 1 * D.m := (Nat.one_mul D.m).symm
            _ ≤ a * D.m := Nat.mul_le_mul_right D.m ha1
        omega
      have hxm_mem : x - D.m ∈ D.NS := by
        have hcalc : x - D.m = (a - 1) * D.m + symVal D.g D.B D.r k s := by
          rw [hxeq]
          have ham : a * D.m = (a - 1) * D.m + D.m := by
            have haeq : a = (a - 1) + 1 := by omega
            conv_lhs => rw [haeq]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hcalc]
        exact D.NS.add_mem (ns_nat_mul_mem D.NS D.m_mem_NS (a - 1))
          (D.symVal_mem k s)
      rcases hmin with hlt | hnot
      · rw [D.mult_eq] at hlt
        omega
      · rw [D.mult_eq] at hnot
        exact hnot hxm_mem
    have hx_sym : x = symVal D.g D.B D.r k s := by
      rw [hxeq, ha0]
      simp
    have hk_le : k ≤ D.h := by
      by_contra hnot
      have hkg_le : (D.h + 1) * D.g ≤ k * D.g :=
        Nat.mul_le_mul_right D.g (by omega)
      have hsym_ge : k * D.g ≤ symVal D.g D.B D.r k s := by
        unfold symVal
        have : 0 ≤ symOffset D.B D.r k s := Nat.zero_le _
        rw [Nat.mul_comm D.g k]
        omega
      have hnext := D.hnext
      omega
    have hk_eq : k = D.h := by
      by_cases hlt : k < D.h
      · have hlev_lt := D.level_lt_q_of_lt_h hlt
        have hlevk := D.symVal_inLevel hk_le s
        have hlevk' := (D.inLevel_nat_iff).1 hlevk
        rw [← hx_sym] at hlevk'
        have hqeq : D.q = k * D.g / D.m := D.inLevel_nat_unique hqbound_q hlevk'
        omega
      · omega
    subst k
    exact ⟨s, Finset.mem_univ _, hx_sym.symm⟩
  · rintro ⟨s, _, rfl⟩
    have hxX : symVal D.g D.B D.r D.h s ∈ D.NS.Xlevel D.q := by
      apply (D.NS.mem_Xlevel).2
      refine ⟨(D.NS.mem_apery).2 (D.symVal_isApery (le_refl D.h) s), ?_⟩
      have h := (D.inLevel_nat_iff).1 (D.symVal_inLevel (le_refl D.h) s)
      rw [D.hlevel_h] at h
      exact (D.inLevel_nat_iff).2 h
    have hxnotprim : symVal D.g D.B D.r D.h s ∉ D.NS.primitives :=
      D.symVal_not_primitive_of_ge_two D.hh2 s
    unfold NumericalSemigroup.NS.XqMinusP
    exact Finset.mem_filter.mpr ⟨by rw [D.q_eq]; exact hxX, hxnotprim⟩

/-- Cardinality of `X_q \ P`. -/
lemma XqMinusP_card :
    D.NS.XqMinusP.card = Nat.choose (D.r + D.h - 1) D.h := by
  rw [D.XqMinusP_eq_image]
  rw [Finset.card_image_of_injective _ (D.symVal_injective_same (le_refl D.h))]
  rw [Finset.card_univ, Sym.card_sym_eq_choose]
  simp

end BacherData
end BacherOrdinaryFail

