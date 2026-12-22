import Mathlib
import NumericalSemigroup.AperyDiagram
import AperyMultiplicityBound

/-!
# Equality case of the sharpened Apéry multiplicity bound

Formalizes the second half of m5 Theorem 1: if `e < m` and
`m - 1 = (e - 1)(|L| - q + 1)`, then `(m, e, n) = (3, 2, 2)`.

The proof follows the report: equality in the injection
`Ap(S,m) \ {0} → A × (P \ {m})` forces every pair `(s,g)` to split an
Apéry element, hence `A = Ap ∩ [0,c) = {0} ∪ (P ∩ L \ {m})`; then the
decomposable Apéry elements (count `D = m - e`) are sums of unordered
pairs from `P ∩ L \ {m}` (size `n - 1`), giving
`D ≤ C(n, 2)` while `D = (e - 1)(n - 1)`.
-/

namespace NumericalSemigroup
namespace AperyMultiplicityBound

open scoped BigOperators
open Finset

variable {S : NS}

/-! ## Basic lemmas -/

lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  have hpos := S.mult_pos
  by_contra h
  have hm1 : S.mult = 1 := by omega
  have allS : ∀ n : ℕ, n ∈ S := by
    intro n
    induction n with
    | zero => exact S.zero_mem
    | succ k ih =>
        have hk : k + 1 = k + S.mult := by rw [hm1]
        rw [hk]
        exact S.add_mem ih S.mult_mem
  exact S.frob_not_mem (allS S.frob)

lemma primitive_isApery_of_ne_mult (S : NS) {x : ℕ}
    (hprim : S.IsPrimitive x) (hne : x ≠ S.mult) : S.IsApery x := by
  refine ⟨hprim.1, Or.inr ?_⟩
  intro hsub
  have hxge : S.mult ≤ x := S.mult_le hprim.1 hprim.2.1
  have hxgt : S.mult < x := lt_of_le_of_ne hxge (Ne.symm hne)
  have hpos : 0 < x - S.mult := by omega
  exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
    (Nat.add_sub_cancel' hxge).symm

lemma mult_not_mem_apery (S : NS) : S.mult ∉ S.apery := by
  intro h
  have h' := (S.mem_apery).1 h
  rcases h'.2 with hlt | hnot
  · exact Nat.lt_irrefl _ hlt
  · apply hnot
    rw [Nat.sub_self]
    exact S.zero_mem

lemma primitive_ne_mult_isApery_mem (S : NS) {x : ℕ}
    (hx : x ∈ S.primitives) (hne : x ≠ S.mult) : x ∈ S.apery :=
  (S.mem_apery).2 (primitive_isApery_of_ne_mult S ((S.mem_primitives).1 hx) hne)

/-- Minimality of an Apéry element in its residue class. -/
lemma apery_rep_le_of_mem_mod (S : NS) {x w : ℕ}
    (hw : w ∈ S) (hmod : w % S.mult = x % S.mult) :
    S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ ≤ w := by
  exact S.aperyRep_le ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ hw hmod

/-- Every non-primitive nonzero Apéry element is a sum of two nonzero
Apéry elements. -/
lemma nonprimitive_apery_decomp (S : NS) {x : ℕ}
    (hx : x ∈ S.apery) (hx0 : x ≠ 0) (hnon : x ∉ S.primitives) :
    ∃ u v : ℕ, u ∈ S.apery ∧ v ∈ S.apery ∧ u ≠ 0 ∧ v ≠ 0 ∧ u + v = x := by
  classical
  have hxS : x ∈ S := ((S.mem_apery).1 hx).1
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
  have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra h
    apply hnon
    rw [S.mem_primitives]
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hypos hzpos hxy
    exact h ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
  rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩
  let ry : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
  let rz : Fin S.mult := ⟨z % S.mult, Nat.mod_lt z S.mult_pos⟩
  let u := S.aperyRep ry
  let v := S.aperyRep rz
  have huA : u ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery ry)
  have hvA : v ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery rz)
  have hyu : y = u + ((y - u) / S.mult) * S.mult := by
    simpa [u, ry] using eq_aperyRep_add_mul (S := S) hyS
  have hzv : z = v + ((z - v) / S.mult) * S.mult := by
    simpa [v, rz] using eq_aperyRep_add_mul (S := S) hzS
  have huS : u ∈ S := (S.aperyRep_spec ry).1
  have hvS : v ∈ S := (S.aperyRep_spec rz).1
  set ky := (y - u) / S.mult with hky
  set kz := (z - v) / S.mult with hkz
  have hxeq : x = u + v + (ky + kz) * S.mult := by
    rw [hxyz, hyu, hzv, hky, hkz]
    ring
  have huvS : u + v ∈ S := S.add_mem huS hvS
  have hmod : (u + v) % S.mult = x % S.mult := by
    rw [hxeq, Nat.add_mul_mod_self_right]
  have hrep_le : S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ ≤ u + v :=
    S.aperyRep_le ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ huvS hmod
  have hxrep : x = S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ :=
    S.eq_aperyRep_of_mem_apery hx
  have hle : x ≤ u + v := by rw [hxrep]; exact hrep_le
  have hsum_eq : u + v = x := by
    rw [hxeq] at hle
    have : (ky + kz) * S.mult = 0 := by omega
    omega
  have hK : (ky + kz) * S.mult = 0 := by
    have h := hxeq
    rw [hsum_eq] at h
    omega
  have hK0 : ky + kz = 0 := by
    rcases Nat.mul_eq_zero.mp hK with h | h
    · exact h
    · exact absurd h (Nat.ne_of_gt S.mult_pos)
  have hu0 : u ≠ 0 := by
    intro hu0
    have hky0 : ky = 0 := by omega
    have hy0 : y = 0 := by rw [hyu, hu0, hky0]; simp
    omega
  have hv0 : v ≠ 0 := by
    intro hv0
    have hkz0 : kz = 0 := by omega
    have hz0 : z = 0 := by rw [hzv, hv0, hkz0]; simp
    omega
  exact ⟨u, v, huA, hvA, hu0, hv0, hsum_eq⟩


/-! ## Equality consequences -/

lemma pred_mul_add (a m : ℕ) (ha : 1 ≤ a) : (a - 1) * m + m = a * m := by
  calc (a - 1) * m + m = (a - 1) * m + 1 * m := by simp
    _ = ((a - 1) + 1) * m := (Nat.add_mul _ _ _).symm
    _ = a * m := by rw [Nat.sub_add_cancel ha]

lemma mul_sub_mul_one (a m : ℕ) (ha : 1 ≤ a) : a * m - m = (a - 1) * m := by
  have h := pred_mul_add a m ha
  omega

/-- Equality in the multiplicity bound gives equality in both steps of the
injection count. -/
lemma eq_consequences (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    (XnonZero S).card = (Trip S).card ∧
    (Trip S).card = (Aset S).card * (Pnonmult S).card := by
  have ha : (S.embeddingDim - 1) * (S.L.card - S.q + 1) ≤ (Trip S).card := by
    rw [← heq, ← XnonZero_card S]
    exact XnonZero_card_le_Trip S
  have hb : (Trip S).card ≤ (S.L.card - S.q + 1) * (S.embeddingDim - 1) := by
    have h := Trip_card_le_product S
    rwa [Aset_card, Pnonmult_card] at h
  have hcomm : (S.L.card - S.q + 1) * (S.embeddingDim - 1) =
      (S.embeddingDim - 1) * (S.L.card - S.q + 1) := Nat.mul_comm _ _
  have hb' : (Trip S).card ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) := by
    calc (Trip S).card ≤ (S.L.card - S.q + 1) * (S.embeddingDim - 1) := hb
      _ = (S.embeddingDim - 1) * (S.L.card - S.q + 1) := hcomm
  have hEqCard : (Trip S).card = (S.embeddingDim - 1) * (S.L.card - S.q + 1) := by
    omega
  constructor
  · rw [XnonZero_card, heq]
    exact hEqCard.symm
  · rw [hEqCard, Aset_card, Pnonmult_card]
    exact hcomm.symm

lemma embeddingDim_ge_two_of_eq (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    2 ≤ S.embeddingDim := by
  have hm := mult_ge_two S
  have hepos : 1 ≤ S.embeddingDim := by
    have h := Finset.card_pos.mpr ⟨S.mult, mult_mem_primitives S⟩
    simpa [NS.embeddingDim] using h
  by_contra h
  have he1 : S.embeddingDim = 1 := by omega
  have h0 : S.mult - 1 = 0 := by simpa [he1] using heq
  omega

/-- Surjectivity of the split map on pairs under equality. -/
lemma pair_split_of_eq (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1))
    {s g : ℕ} (hs : s ∈ Aset S) (hg : g ∈ Pnonmult S) :
    ∃ ω ∈ XnonZero S, ω = s + g := by
  classical
  have hcard := (eq_consequences S he heq).2
  let π : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.2.1, t.2.2)
  let Im := (Trip S).image π
  have hinj : Set.InjOn π (Trip S) := by
    intro t ht t' ht' heq'
    have htf := (Finset.mem_filter.mp ht).2
    have ht'f := (Finset.mem_filter.mp ht').2
    have hs' : t.2.1 = t'.2.1 := congrArg Prod.fst heq'
    have hg' : t.2.2 = t'.2.2 := congrArg Prod.snd heq'
    rcases t with ⟨ω, s0, g0⟩
    rcases t' with ⟨ω', s0', g0'⟩
    simp only at hs' hg' htf ht'f
    subst hs'
    subst hg'
    exact Prod.ext (by omega) rfl
  have hImcard : Im.card = (Trip S).card := Finset.card_image_of_injOn hinj
  have hsub : Im ⊆ (Aset S) ×ˢ (Pnonmult S) := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨t, ht, rfl⟩
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    have h2 := Finset.mem_product.mp h1.2
    exact Finset.mem_product.mpr ⟨h2.1, h2.2⟩
  have hEqCard : Im.card = ((Aset S) ×ˢ (Pnonmult S)).card := by
    rw [hImcard, hcard, Finset.card_product]
  have hEqSet : Im = (Aset S) ×ˢ (Pnonmult S) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hEqCard])
  have hmem : (s, g) ∈ Im := by
    rw [hEqSet]
    exact Finset.mem_product.mpr ⟨hs, hg⟩
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨t, ht, htg⟩
  have htX : t.1 ∈ XnonZero S :=
    (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hteq : t.1 = t.2.1 + t.2.2 := (Finset.mem_filter.mp ht).2
  have hs_eq : t.2.1 = s := congrArg Prod.fst htg
  have hg_eq : t.2.2 = g := congrArg Prod.snd htg
  refine ⟨t.1, htX, ?_⟩
  rw [hteq, hs_eq, hg_eq]

/-- Under equality, `A ⊆ Ap(S,m)`. -/
lemma Aset_subset_apery_of_eq (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1))
    {s : ℕ} (hs : s ∈ Aset S) : s ∈ S.apery := by
  have hsL : s ∈ S.L := (Finset.mem_sdiff.mp hs).1
  have hsS : s ∈ S := (S.mem_L.mp hsL).1
  by_cases hs0 : s = 0
  · rw [hs0]
    exact (S.mem_apery).2 S.isApery_zero
  · have hsge : S.mult ≤ s := S.mult_le hsS (Nat.pos_of_ne_zero hs0)
    refine (S.mem_apery).2 ⟨hsS, Or.inr ?_⟩
    intro hsub
    have hPpos : 0 < (Pnonmult S).card := by
      rw [Pnonmult_card]
      have := embeddingDim_ge_two_of_eq S he heq
      omega
    obtain ⟨g, hgP⟩ := Finset.card_pos.mp hPpos
    obtain ⟨ω, hωX, hωeq⟩ := pair_split_of_eq S he heq hs hgP
    have hωap : ω ∈ S.apery := (Finset.mem_erase.mp hωX).2
    have hω0 : ω ≠ 0 := (Finset.mem_erase.mp hωX).1
    have hωnot := apery_sub_mult_not_mem hωap hω0
    have hgprim : g ∈ S.primitives := (Finset.mem_erase.mp hgP).2
    have hgS : g ∈ S := (S.mem_primitives.mp hgprim).1
    apply hωnot
    rw [hωeq]
    have hsm : s + g - S.mult = (s - S.mult) + g := by omega
    rw [hsm]
    exact S.add_mem hsub hgS

/-- Under equality, `A = Ap(S,m) ∩ [0,c)`. -/
lemma Aset_iff_apery_lt_conductor (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1))
    {x : ℕ} :
    x ∈ Aset S ↔ x ∈ S.apery ∧ x < S.conductor := by
  constructor
  · intro hx
    have hxL := (Finset.mem_sdiff.mp hx).1
    exact ⟨Aset_subset_apery_of_eq S he heq hx, (S.mem_L.mp hxL).2⟩
  · intro hx
    have hxS := (S.mem_apery.mp hx.1).1
    have hxL : x ∈ S.L := S.mem_L.mpr ⟨hxS, hx.2⟩
    have hxB : x ∉ Bset S := by
      intro hmem
      have hx0 : x ≠ 0 := by
        intro h0
        apply zero_not_mem_Bset S
        rw [← h0]
        exact hmem
      have hxge : S.mult ≤ x := S.mult_le hxS (Nat.pos_of_ne_zero hx0)
      rw [mem_Bset] at hmem
      rcases hmem with ⟨a, ha, hxa⟩
      rw [Finset.mem_Ico] at ha
      have hsub : x - S.mult ∈ S := by
        rw [← hxa, mul_sub_mul_one a S.mult ha.1]
        exact S.mul_mult_mem (a - 1)
      have hnot : x - S.mult ∉ S := by
        rcases (S.mem_apery.mp hx.1).2 with hlt | hnot
        · omega
        · exact hnot
      exact hnot hsub
    exact Finset.mem_sdiff.mpr ⟨hxL, hxB⟩

/-- Every primitive `p ∈ P ∩ L` different from `m` lies in `A`. -/
lemma Pleft_diff_subset_Aset (S : NS) {p : ℕ}
    (hp : p ∈ S.Pleft) (hpne : p ≠ S.mult) : p ∈ Aset S := by
  have hprim := (S.mem_Pleft.mp hp)
  have hpS : p ∈ S := (S.mem_primitives.mp hprim.1).1
  have hpL : p ∈ S.L := S.mem_L.mpr ⟨hpS, hprim.2⟩
  refine Finset.mem_sdiff.mpr ⟨hpL, ?_⟩
  intro hpB
  rw [mem_Bset] at hpB
  rcases hpB with ⟨a, ha, hpa⟩
  rw [Finset.mem_Ico] at ha
  have ha1 : 1 ≤ a := ha.1
  have hsplit : p = S.mult + (a - 1) * S.mult := by
    rw [← hpa, Nat.add_comm, pred_mul_add a S.mult ha1]
  have hpos : 0 < (a - 1) * S.mult := by
    by_cases haeq : a = 1
    · rw [haeq] at hpa
      simp at hpa
      exact absurd hpa.symm hpne
    · have : 1 ≤ a - 1 := by omega
      exact Nat.mul_pos (by omega) S.mult_pos
  exact ((S.mem_primitives.mp hprim.1).2.2) S.mult ((a - 1) * S.mult)
    S.mult_mem (S.mul_mult_mem (a - 1)) S.mult_pos hpos hsplit


/-- Under equality, every positive element of `A` is primitive below `c`. -/
lemma Aset_pos_subset_Pleft (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1))
    {s : ℕ} (hs : s ∈ Aset S) (hs0 : s ≠ 0) : s ∈ S.Pleft := by
  classical
  have hsap : s ∈ S.apery := Aset_subset_apery_of_eq S he heq hs
  have hsL : s ∈ S.L := (Finset.mem_sdiff.mp hs).1
  have hsS : s ∈ S := (S.mem_L.mp hsL).1
  have hsc : s < S.conductor := (S.mem_L.mp hsL).2
  have hsge : S.mult ≤ s := S.mult_le hsS (Nat.pos_of_ne_zero hs0)
  let Apos := (Aset S).erase 0
  have hsApos : s ∈ Apos := Finset.mem_erase.mpr ⟨hs0, hs⟩
  have hAposne : Apos.Nonempty := ⟨s, hsApos⟩
  let p := Apos.min' hAposne
  have hpApos : p ∈ Apos := Finset.min'_mem Apos hAposne
  have hpA : p ∈ Aset S := (Finset.mem_erase.mp hpApos).2
  have hp0 : p ≠ 0 := (Finset.mem_erase.mp hpApos).1
  have hppos : 0 < p := Nat.pos_of_ne_zero hp0
  have hpmin : ∀ x ∈ Apos, p ≤ x := fun x hx => Finset.min'_le Apos x hx
  have hpAap : p ∈ S.apery := Aset_subset_apery_of_eq S he heq hpA
  have hpL : p ∈ S.L := (Finset.mem_sdiff.mp hpA).1
  have hpS : p ∈ S := (S.mem_L.mp hpL).1
  have hpc : p < S.conductor := (S.mem_L.mp hpL).2
  have hpge_m : S.mult ≤ p := S.mult_le hpS hppos
  -- any positive element of S below p is a multiple of m
  have hsmall_mult : ∀ x ∈ S, 0 < x → x < p → x ∈ Bset S := by
    intro x hxS hxpos hxlt
    by_contra hxB
    have hxL : x ∈ S.L := S.mem_L.mpr ⟨hxS, by omega⟩
    have hxA : x ∈ Aset S := Finset.mem_sdiff.mpr ⟨hxL, hxB⟩
    have hxApos : x ∈ Apos := Finset.mem_erase.mpr ⟨Nat.pos_iff_ne_zero.mp hxpos, hxA⟩
    have := hpmin x hxApos
    omega
  -- p is primitive
  have hpprim : S.IsPrimitive p := by
    refine ⟨hpS, hppos, ?_⟩
    intro y z hyS hzS hypos hzpos hpyz
    have hyp : y < p := by omega
    have hzp : z < p := by omega
    have hyB := hsmall_mult y hyS hypos hyp
    have hzB := hsmall_mult z hzS hzpos hzp
    rw [mem_Bset] at hyB hzB
    rcases hyB with ⟨a, ha, hya⟩
    rcases hzB with ⟨b, hb, hzb⟩
    rw [Finset.mem_Ico] at ha hb
    have hpB : p ∈ Bset S := by
      rw [mem_Bset]
      refine ⟨a + b, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        constructor
        · omega
        · have hp_eq : p = (a + b) * S.mult := by
            rw [hpyz, ← hya, ← hzb, Nat.add_mul]
          have hpc_le : p < S.q * S.mult := by
            have hc := S.conductor_le_q_mul
            omega
          have : (a + b) * S.mult < S.q * S.mult := by omega
          exact (Nat.mul_lt_mul_right S.mult_pos).mp this
      · rw [Nat.add_mul, hya, hzb, hpyz]
    exact (Finset.mem_sdiff.mp hpA).2 hpB
  -- p + m >= c
  have hpmm_ge : S.conductor ≤ p + S.mult := by
    by_contra h
    have hlt : p + S.mult < S.conductor := by omega
    have hpmS : p + S.mult ∈ S := S.add_mem hpS S.mult_mem
    have hpmL : p + S.mult ∈ S.L := S.mem_L.mpr ⟨hpmS, hlt⟩
    have hpmNotB : p + S.mult ∉ Bset S := by
      intro hB
      rw [mem_Bset] at hB
      rcases hB with ⟨a, ha, hpa⟩
      rw [Finset.mem_Ico] at ha
      have ha1 : 1 ≤ a := ha.1
      have hpB : p ∈ Bset S := by
        rw [mem_Bset]
        refine ⟨a - 1, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          have ha2 : 2 ≤ a := by
            by_contra hlt
            have hae : a = 1 := by omega
            rw [hae] at hpa
            simp at hpa
            omega
          constructor <;> omega
        · have h := pred_mul_add a S.mult ha1
          omega
      exact (Finset.mem_sdiff.mp hpA).2 hpB
    have hpmA : p + S.mult ∈ Aset S := Finset.mem_sdiff.mpr ⟨hpmL, hpmNotB⟩
    have hpmAap : p + S.mult ∈ S.apery := Aset_subset_apery_of_eq S he heq hpmA
    have hpos : p + S.mult ≠ 0 := by omega
    have hnot := apery_sub_mult_not_mem hpmAap hpos
    apply hnot
    have : p + S.mult - S.mult = p := by omega
    rw [this]
    exact hpS
  -- 2p >= c
  have h2p : S.conductor ≤ 2 * p := by
    by_cases h2m : 2 * S.mult ≤ S.conductor
    · have hpge : S.conductor - S.mult ≤ p := by omega
      omega
    · omega
  -- now s is primitive
  have hsprim : S.IsPrimitive s := by
    refine ⟨hsS, Nat.pos_of_ne_zero hs0, ?_⟩
    intro y z hyS hzS hypos hzpos hxyz
    have hyL : y ∈ S.L := S.mem_L.mpr ⟨hyS, by omega⟩
    have hzL : z ∈ S.L := S.mem_L.mpr ⟨hzS, by omega⟩
    have hyNotB : y ∉ Bset S := by
      intro hyB
      rw [mem_Bset] at hyB
      rcases hyB with ⟨a, ha, hya⟩
      rw [Finset.mem_Ico] at ha
      have hsm : s - S.mult = (a - 1) * S.mult + z := by
        have h1 := mul_sub_mul_one a S.mult ha.1
        have hm_le : S.mult ≤ a * S.mult := by
          calc S.mult = 1 * S.mult := by simp
            _ ≤ a * S.mult := Nat.mul_le_mul_right S.mult ha.1
        calc s - S.mult = (y + z) - S.mult := by rw [hxyz]
          _ = (a * S.mult + z) - S.mult := by rw [← hya]
          _ = (a * S.mult - S.mult) + z := by omega
          _ = (a - 1) * S.mult + z := by rw [h1]
      apply apery_sub_mult_not_mem hsap hs0
      rw [hsm]
      exact S.add_mem (S.mul_mult_mem (a - 1)) hzS
    have hzNotB : z ∉ Bset S := by
      intro hzB
      rw [mem_Bset] at hzB
      rcases hzB with ⟨a, ha, hza⟩
      rw [Finset.mem_Ico] at ha
      have hsm : s - S.mult = (a - 1) * S.mult + y := by
        have h1 := mul_sub_mul_one a S.mult ha.1
        have hm_le : S.mult ≤ a * S.mult := by
          calc S.mult = 1 * S.mult := by simp
            _ ≤ a * S.mult := Nat.mul_le_mul_right S.mult ha.1
        calc s - S.mult = (y + z) - S.mult := by rw [hxyz]
          _ = (y + a * S.mult) - S.mult := by rw [← hza]
          _ = (a * S.mult - S.mult) + y := by omega
          _ = (a - 1) * S.mult + y := by rw [h1]
      apply apery_sub_mult_not_mem hsap hs0
      rw [hsm]
      exact S.add_mem (S.mul_mult_mem (a - 1)) hyS
    have hyA : y ∈ Aset S := Finset.mem_sdiff.mpr ⟨hyL, hyNotB⟩
    have hzA : z ∈ Aset S := Finset.mem_sdiff.mpr ⟨hzL, hzNotB⟩
    have hyApos : y ∈ Apos := Finset.mem_erase.mpr ⟨Nat.pos_iff_ne_zero.mp hypos, hyA⟩
    have hzApos : z ∈ Apos := Finset.mem_erase.mpr ⟨Nat.pos_iff_ne_zero.mp hzpos, hzA⟩
    have hyge := hpmin y hyApos
    have hzge := hpmin z hzApos
    omega
  exact (S.mem_Pleft).mpr ⟨(S.mem_primitives).mpr hsprim, hsc⟩


/-! ## Consequences of `A = {0} ∪ (P ∩ L \ {m})` -/

lemma q_ge_two_of_eq (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    2 ≤ S.q := by
  by_contra h
  have hqpos := S.q_pos
  have hq1 : S.q = 1 := by omega
  -- L = {0}
  have hLsub : S.L ⊆ {0} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hx0
    rw [S.mem_L] at hx
    have hxge : S.mult ≤ x := S.mult_le hx.1 (Nat.pos_of_ne_zero hx0)
    have hsum := S.conductor_add_rho
    rw [hq1] at hsum
    have hcpos := S.conductor_pos
    have hcle : S.conductor ≤ S.mult := by
      have := S.mult_le S.conductor_mem hcpos
      omega
    have hmc : S.mult = S.conductor := by omega
    omega
  have hLcard_le : S.L.card ≤ 1 := by
    have := Finset.card_le_card hLsub
    simpa using this
  have hLcard_pos : 0 < S.L.card := Finset.card_pos.mpr ⟨0, zero_mem_L S⟩
  have hLcard : S.L.card = 1 := by omega
  have hepos : 1 ≤ S.embeddingDim := by
    have h := Finset.card_pos.mpr ⟨S.mult, mult_mem_primitives S⟩
    simpa [NS.embeddingDim] using h
  have h := heq
  rw [hLcard, hq1] at h
  simp at h
  omega

lemma mult_lt_conductor_of_eq (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.mult < S.conductor := by
  have hq2 := q_ge_two_of_eq S he heq
  have hr := S.rho_lt_mult
  have hc := S.conductor_eq_q_mul_sub_rho
  have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq2
  omega

lemma mult_mem_Pleft_of_eq (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.mult ∈ S.Pleft := by
  rw [S.mem_Pleft]
  exact ⟨mult_mem_primitives S, mult_lt_conductor_of_eq S he heq⟩

/-- Under equality, `|A| = |P ∩ L|`. -/
lemma Aset_card_eq_Pleft (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    (Aset S).card = S.Pleft.card := by
  classical
  have hmP := mult_mem_Pleft_of_eq S he heq
  have hq2 := q_ge_two_of_eq S he heq
  have h0not : (0 : ℕ) ∉ S.Pleft := by
    intro h
    have hprim := (S.mem_Pleft.mp h).1
    have := (S.mem_primitives.mp hprim).2.1
    omega
  have hset : Aset S = insert 0 (S.Pleft.erase S.mult) := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · rw [hx0]
        exact Finset.mem_insert_self _ _
      · have hxP := Aset_pos_subset_Pleft S he heq hx hx0
        have hxne : x ≠ S.mult := by
          intro h
          apply (Finset.mem_sdiff.mp hx).2
          rw [mem_Bset]
          refine ⟨1, ?_, ?_⟩
          · rw [Finset.mem_Ico]
            constructor <;> omega
          · rw [h]
            simp
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxne, hxP⟩)
    · intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with hx0 | hx
      · rw [hx0]
        exact Finset.mem_sdiff.mpr ⟨zero_mem_L S, zero_not_mem_Bset S⟩
      · have hx' := Finset.mem_erase.mp hx
        exact Pleft_diff_subset_Aset S hx'.2 hx'.1
  have h0erase : (0 : ℕ) ∉ S.Pleft.erase S.mult := fun h => h0not (Finset.mem_of_mem_erase h)
  rw [hset, Finset.card_insert_of_notMem h0erase, Finset.card_erase_of_mem hmP]
  have hpos : 0 < S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
  omega

lemma Xlevel_q_iff (S : NS) {x : ℕ} :
    x ∈ S.Xlevel S.q ↔ x ∈ S.apery ∧ S.conductor ≤ x := by
  rw [S.mem_Xlevel]
  constructor
  · intro ⟨hap, hlev⟩
    exact ⟨hap, (S.inLevel_q_iff.mp hlev).1⟩
  · intro ⟨hap, hge⟩
    refine ⟨hap, (S.inLevel_q_iff).mpr ⟨hge, ?_⟩⟩
    have hle := S.apery_le_frob_add_mult hap
    have hc : S.conductor = S.frob + 1 := rfl
    omega

lemma apery_eq_Aset_union_Xlevel_q (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.apery = Aset S ∪ S.Xlevel S.q := by
  ext x
  constructor
  · intro hx
    by_cases hxc : x < S.conductor
    · exact Finset.mem_union_left _ ((Aset_iff_apery_lt_conductor S he heq).mpr ⟨hx, hxc⟩)
    · exact Finset.mem_union_right _ ((Xlevel_q_iff S).mpr ⟨hx, by omega⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ((Aset_iff_apery_lt_conductor S he heq).mp h).1
    · exact (S.mem_Xlevel.mp h).1

lemma disjoint_Aset_Xlevel_q (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    Disjoint (Aset S) (S.Xlevel S.q) := by
  rw [Finset.disjoint_left]
  intro x hxA hxX
  have hxc := ((Aset_iff_apery_lt_conductor S he heq).mp hxA).2
  have hxge := (S.inLevel_q_iff.mp ((S.mem_Xlevel.mp hxX).2)).1
  omega

lemma Xlevel_q_card (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    (S.Xlevel S.q).card = S.mult - S.Pleft.card := by
  have hU := apery_eq_Aset_union_Xlevel_q S he heq
  have hdisj := disjoint_Aset_Xlevel_q S he heq
  have hcard : S.apery.card = (Aset S).card + (S.Xlevel S.q).card := by
    rw [hU, Finset.card_union_of_disjoint hdisj]
  rw [S.apery_card, Aset_card_eq_Pleft S he heq] at hcard
  omega

lemma Xlevel_q_inter_primitives (S : NS) (hmc : S.mult < S.conductor) :
    (S.Xlevel S.q).filter (fun x => x ∈ S.primitives) = S.Plevel S.q := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨hap, hlev⟩ := (S.mem_Xlevel.mp hxX)
    exact (S.mem_Plevel).mpr ⟨(S.mem_apery.mp hap).1, hlev, hxP⟩
  · intro hx
    obtain ⟨hxS, hlev, hxP⟩ := (S.mem_Plevel.mp hx)
    refine Finset.mem_filter.mpr ⟨?_, hxP⟩
    refine (S.mem_Xlevel).mpr ⟨?_, hlev⟩
    have hne : x ≠ S.mult := by
      intro h
      have hlevm := (S.inLevel_q_iff.mp hlev).1
      subst h
      omega
    exact (S.mem_apery).mpr (primitive_isApery_of_ne_mult S ((S.mem_primitives.mp hxP)) hne)

lemma alpha_q_eq_D (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.alpha S.q = S.mult - S.embeddingDim := by
  have hmc := mult_lt_conductor_of_eq S he heq
  have halpha : S.alpha S.q = S.XqMinusP.card := by
    unfold NS.alpha
    simp
  rw [halpha]
  change ((S.Xlevel S.q).filter (fun x => x ∉ S.primitives)).card =
    S.mult - S.embeddingDim
  have hsum' : (S.Plevel S.q).card +
      ((S.Xlevel S.q).filter (fun x => x ∉ S.primitives)).card =
      (S.Xlevel S.q).card := by
    have h := Finset.card_filter_add_card_filter_not (s := S.Xlevel S.q)
      (p := fun x => x ∈ S.primitives)
    rw [Xlevel_q_inter_primitives S hmc] at h
    simpa using h
  have hpq : (S.Plevel S.q).card = S.embeddingDim - S.Pleft.card := by
    have h := S.embeddingDim_eq_Pleft_add_pq
    have hpdef : S.p S.q = (S.Plevel S.q).card := rfl
    omega
  have hK := Xlevel_q_card S he heq
  have htarget : ((S.Xlevel S.q).filter (fun x => x ∉ S.primitives)).card =
      (S.Xlevel S.q).card - (S.Plevel S.q).card := by omega
  rw [htarget, hpq, hK]
  have hn_e : S.Pleft.card ≤ S.embeddingDim := by
    have hpdef : S.p S.q = (S.Plevel S.q).card := rfl
    have h := S.embeddingDim_eq_Pleft_add_pq
    omega
  omega


/-! ## Counting decomposable Apéry elements by unordered pairs -/

lemma XnonZero_filter_primitives (S : NS) :
    (XnonZero S).filter (fun x => x ∈ S.primitives) = Pnonmult S := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, hxP⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hxap⟩ := Finset.mem_erase.mp hxX
    refine Finset.mem_erase.mpr ⟨?_, hxP⟩
    intro hxm
    subst hxm
    exact mult_not_mem_apery S hxap
  · intro hx
    obtain ⟨hxne, hxP⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_filter.mpr ⟨?_, hxP⟩
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · have hpos := (S.mem_primitives.mp hxP).2.1
      omega
    · exact primitive_ne_mult_isApery_mem S hxP hxne

lemma XnonZero_nonprim_card (S : NS) :
    ((XnonZero S).filter (fun x => x ∉ S.primitives)).card =
      S.mult - S.embeddingDim := by
  have hsum' : (Pnonmult S).card +
      ((XnonZero S).filter (fun x => x ∉ S.primitives)).card =
      (XnonZero S).card := by
    have hraw := Finset.card_filter_add_card_filter_not (s := XnonZero S)
      (p := fun x => x ∈ S.primitives)
    rw [XnonZero_filter_primitives S] at hraw
    simpa using hraw
  rw [Pnonmult_card, XnonZero_card] at hsum'
  have he1 : 1 ≤ S.embeddingDim := by
    have h := Finset.card_pos.mpr ⟨S.mult, mult_mem_primitives S⟩
    simpa [NS.embeddingDim] using h
  omega

lemma XqMinusP_eq_NX (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.XqMinusP = (XnonZero S).filter (fun x => x ∉ S.primitives) := by
  have hsub : S.XqMinusP ⊆ (XnonZero S).filter (fun x => x ∉ S.primitives) := by
    intro x hx
    have hx' : x ∈ (S.Xlevel S.q).filter (fun x => x ∉ S.primitives) := by
      simpa [NS.XqMinusP] using hx
    obtain ⟨hxX, hxnon⟩ := Finset.mem_filter.mp hx'
    have hxap := (S.mem_Xlevel.mp hxX).1
    have hxge := (S.inLevel_q_iff.mp (S.mem_Xlevel.mp hxX).2).1
    have hx0 : x ≠ 0 := by
      have := S.conductor_pos
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx0, hxap⟩, hxnon⟩
  apply Finset.eq_of_subset_of_card_le hsub
  have h1 := XnonZero_nonprim_card S
  have h2 := alpha_q_eq_D S he heq
  have hXqcard : S.XqMinusP.card = S.mult - S.embeddingDim := by
    have halpha : S.alpha S.q = S.XqMinusP.card := by
      unfold NS.alpha
      simp
    rw [← halpha]
    exact h2
  rw [h1, hXqcard]

lemma NX_card_le_choose (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    ((XnonZero S).filter (fun x => x ∉ S.primitives)).card ≤
      S.Pleft.card.choose 2 := by
  classical
  let NX := (XnonZero S).filter (fun x => x ∉ S.primitives)
  let B0 := S.Pleft.erase S.mult
  have hmP := mult_mem_Pleft_of_eq S he heq
  have hB0card : B0.card + 1 = S.Pleft.card := by
    unfold B0
    rw [Finset.card_erase_of_mem hmP]
    have hpos : 0 < S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
    omega
  have hNXeq := XqMinusP_eq_NX S he heq
  have hdecomp : ∀ x ∈ NX, ∃ p : ℕ × ℕ, p.1 ∈ B0 ∧ p.2 ∈ B0 ∧ p.1 + p.2 = x := by
    intro x hx
    have hxX := (Finset.mem_filter.mp hx).1
    have hxnon := (Finset.mem_filter.mp hx).2
    have hx0 := (Finset.mem_erase.mp hxX).1
    have hxap := (Finset.mem_erase.mp hxX).2
    have hxq : x ∈ S.XqMinusP := by
      rw [hNXeq]
      exact hx
    have hxq' : x ∈ (S.Xlevel S.q).filter (fun x => x ∉ S.primitives) := by
      simpa [NS.XqMinusP] using hxq
    have hxXlevel := (Finset.mem_filter.mp hxq').1
    have hxge_c := (S.inLevel_q_iff.mp (S.mem_Xlevel.mp hxXlevel).2).1
    have hxle := S.apery_le_frob_add_mult hxap
    have hcdef : S.conductor = S.frob + 1 := rfl
    obtain ⟨u, v, huap, hvap, hu0, hv0, huv⟩ :=
      nonprimitive_apery_decomp S hxap hx0 hxnon
    have huS := (S.mem_apery.mp huap).1
    have hvS := (S.mem_apery.mp hvap).1
    have hum : S.mult ≤ u := S.mult_le huS (Nat.pos_of_ne_zero hu0)
    have hvm : S.mult ≤ v := S.mult_le hvS (Nat.pos_of_ne_zero hv0)
    have hultc : u < S.conductor := by omega
    have hvtc : v < S.conductor := by omega
    have huA := (Aset_iff_apery_lt_conductor S he heq).mpr ⟨huap, hultc⟩
    have hvA := (Aset_iff_apery_lt_conductor S he heq).mpr ⟨hvap, hvtc⟩
    have huP := Aset_pos_subset_Pleft S he heq huA hu0
    have hvP := Aset_pos_subset_Pleft S he heq hvA hv0
    have humne : u ≠ S.mult := by
      intro h
      rw [h] at huap
      exact mult_not_mem_apery S huap
    have hvmne : v ≠ S.mult := by
      intro h
      rw [h] at hvap
      exact mult_not_mem_apery S hvap
    exact ⟨(u, v), Finset.mem_erase.mpr ⟨humne, huP⟩,
      Finset.mem_erase.mpr ⟨hvmne, hvP⟩, huv⟩
  let pair : ℕ → ℕ × ℕ := fun x =>
    if hx : x ∈ NX then Classical.choose (hdecomp x hx) else (0, 0)
  have hpair : ∀ x (hx : x ∈ NX), (pair x).1 ∈ B0 ∧ (pair x).2 ∈ B0 ∧
      (pair x).1 + (pair x).2 = x := by
    intro x hx
    simp only [pair, dif_pos hx]
    exact Classical.choose_spec (hdecomp x hx)
  let g : ℕ → Sym2 ℕ := fun x => Sym2.mk (pair x).1 (pair x).2
  have hmap : Set.MapsTo g (NX : Set ℕ) (B0.sym2 : Set (Sym2 ℕ)) := by
    intro x hx
    have h := hpair x hx
    exact Finset.mk_mem_sym2_iff.mpr ⟨h.1, h.2.1⟩
  have hinj : Set.InjOn g (NX : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := hpair x hx
    have hy' := hpair y hy
    have hrel := Sym2.eq_iff.mp hxy
    rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hx'.2.2, ← hy'.2.2, h1, h2]
    · rw [← hx'.2.2, ← hy'.2.2, h1, h2, Nat.add_comm]
  have hle := Finset.card_le_card_of_injOn g hmap hinj
  rw [Finset.card_sym2, hB0card] at hle
  simpa [NX] using hle

/-! ## Final equality classification -/

/-- **Equality case of the sharpened Apéry multiplicity bound** (m5 Theorem 1,
second part, first conclusion): if `e < m` and equality holds, then
`(m, e, n) = (3, 2, 2)`. -/
theorem equality_classification_triple (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.mult = 3 ∧ S.embeddingDim = 2 ∧ S.Pleft.card = 2 := by
  have hAcard := Aset_card_eq_Pleft S he heq
  have hmP := mult_mem_Pleft_of_eq S he heq
  have hn1 : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
  have he1 : 1 ≤ S.embeddingDim := by
    have h := Finset.card_pos.mpr ⟨S.mult, mult_mem_primitives S⟩
    simpa [NS.embeddingDim] using h
  -- rewrite equality in terms of n = |Pleft|
  have hmul_n : S.mult - 1 = (S.embeddingDim - 1) * S.Pleft.card := by
    have h := heq
    rw [← Aset_card S, hAcard] at h
    exact h
  -- D = m-e = (e-1)(n-1)
  have hD : S.mult - S.embeddingDim =
      (S.embeddingDim - 1) * (S.Pleft.card - 1) := by
    have hsplit : (S.embeddingDim - 1) * S.Pleft.card =
        (S.embeddingDim - 1) * (S.Pleft.card - 1) + (S.embeddingDim - 1) := by
      calc (S.embeddingDim - 1) * S.Pleft.card
          = (S.embeddingDim - 1) * ((S.Pleft.card - 1) + 1) := by
              rw [Nat.sub_add_cancel hn1]
        _ = (S.embeddingDim - 1) * (S.Pleft.card - 1) +
              (S.embeddingDim - 1) * 1 := by rw [Nat.mul_add]
        _ = (S.embeddingDim - 1) * (S.Pleft.card - 1) +
              (S.embeddingDim - 1) := by simp
    omega
  -- pair-count inequality
  have hle := NX_card_le_choose S he heq
  have hNXcard := XnonZero_nonprim_card S
  have hineq : (S.embeddingDim - 1) * (S.Pleft.card - 1) ≤
      S.Pleft.card.choose 2 := by
    rw [← hD, ← hNXcard]
    exact hle
  have hn2 : 2 ≤ S.Pleft.card := by
    by_contra h
    have hn_eq : S.Pleft.card = 1 := by omega
    rw [hn_eq] at hD
    simp at hD
    omega
  -- derive 2(e-1) <= n
  have hch := Nat.choose_two_right S.Pleft.card
  have h2ineq : 2 * ((S.embeddingDim - 1) * (S.Pleft.card - 1)) ≤
      S.Pleft.card * (S.Pleft.card - 1) := by
    calc 2 * ((S.embeddingDim - 1) * (S.Pleft.card - 1))
        ≤ 2 * S.Pleft.card.choose 2 := Nat.mul_le_mul_left 2 hineq
      _ = 2 * (S.Pleft.card * (S.Pleft.card - 1) / 2) := by rw [hch]
      _ ≤ S.Pleft.card * (S.Pleft.card - 1) := Nat.mul_div_le _ _
  have hcancel : 2 * (S.embeddingDim - 1) ≤ S.Pleft.card := by
    have h := h2ineq
    rw [← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (by omega : 0 < S.Pleft.card - 1)
  have hen : S.Pleft.card ≤ S.embeddingDim := by
    have h := S.embeddingDim_eq_Pleft_add_pq
    have hpdef : S.p S.q = (S.Plevel S.q).card := rfl
    omega
  have hnle2 : S.Pleft.card ≤ 2 := by
    have : 2 * (S.Pleft.card - 1) ≤ 2 * (S.embeddingDim - 1) := by
      exact Nat.mul_le_mul_left 2 (by omega)
    omega
  have hn_eq : S.Pleft.card = 2 := by omega
  have he_eq : S.embeddingDim = 2 := by
    rw [hn_eq] at hcancel
    omega
  have hm_eq : S.mult = 3 := by
    rw [he_eq, hn_eq] at hmul_n
    omega
  exact ⟨hm_eq, he_eq, hn_eq⟩


/-- If a list of `3`'s and `g`'s has sum below `2g`, it is either all
`3`'s or has exactly one `g`. -/
lemma list_form_lt_two_g {g : ℕ} (hg : 4 ≤ g) {l : List ℕ}
    (h : ∀ p ∈ l, p = 3 ∨ p = g) (hlt : l.sum < 2 * g) :
    (∃ a, l.sum = 3 * a) ∨ (∃ a, l.sum = 3 * a + g) := by
  induction l with
  | nil => exact Or.inl ⟨0, by simp⟩
  | cons x t ih =>
      have hxs : x = 3 ∨ x = g := h x (by simp)
      have ht : ∀ p ∈ t, p = 3 ∨ p = g := fun p hp => h p (by simp [hp])
      have hlt_t : t.sum < 2 * g := by
        rw [List.sum_cons] at hlt
        have hxpos : 0 < x := by rcases hxs with rfl | rfl <;> omega
        omega
      rcases ih ht hlt_t with ⟨a, ha⟩ | ⟨a, ha⟩
      · rcases hxs with hx | hx
        · refine Or.inl ⟨a + 1, ?_⟩
          rw [List.sum_cons, hx, ha]
          ring
        · refine Or.inr ⟨a, ?_⟩
          rw [List.sum_cons, hx, ha]
          ring
      · rcases hxs with hx | hx
        · refine Or.inr ⟨a + 1, ?_⟩
          rw [List.sum_cons, hx, ha]
          ring
        · exfalso
          rw [List.sum_cons, hx, ha] at hlt
          omega

/-- **Equality case of the sharpened Apéry multiplicity bound** (m5 Theorem 1,
second part, full classification): if `e < m` and equality holds, then
`(m, e, n) = (3, 2, 2)` and `S` is `⟨3,4⟩` or `⟨3,5⟩` (equivalently its
primitive set is `{3,4}` or `{3,5}`). -/
theorem equality_classification (S : NS)
    (he : S.embeddingDim < S.mult)
    (heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)) :
    S.mult = 3 ∧ S.embeddingDim = 2 ∧ S.Pleft.card = 2 ∧
      (S.primitives = {3, 4} ∨ S.primitives = {3, 5}) := by
  classical
  obtain ⟨hm, he', hn⟩ := equality_classification_triple S he heq
  have hmP := mult_mem_Pleft_of_eq S he heq
  have h3P : (3 : ℕ) ∈ S.Pleft := by simpa [hm] using hmP
  have h3S : (3 : ℕ) ∈ S := by
    have := S.mult_mem
    simpa [hm] using this
  -- extract the second primitive g
  have herase_card : (S.Pleft.erase 3).card = 1 := by
    rw [Finset.card_erase_of_mem h3P, hn]
  obtain ⟨g, hgerase⟩ := Finset.card_eq_one.mp herase_card
  have hg_erase : g ∈ S.Pleft.erase 3 := by rw [hgerase]; simp
  have hgP : g ∈ S.Pleft := (Finset.mem_erase.mp hg_erase).2
  have hgne3 : g ≠ 3 := (Finset.mem_erase.mp hg_erase).1
  have hPleft_eq : S.Pleft = {3, g} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x = 3
      · subst hx3
        simp
      · have hxerase : x ∈ S.Pleft.erase 3 := Finset.mem_erase.mpr ⟨hx3, hx⟩
        rw [hgerase, Finset.mem_singleton] at hxerase
        simp [hxerase]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h3P
      · exact hgP
  have hPleft_sub : S.Pleft ⊆ S.primitives := fun x hx => (S.mem_Pleft.mp hx).1
  have hPleft_eq_prims : S.Pleft = S.primitives := by
    apply Finset.eq_of_subset_of_card_le hPleft_sub
    change S.primitives.card ≤ S.Pleft.card
    rw [show S.primitives.card = S.embeddingDim from rfl, he', hn]
  have hprims_eq : S.primitives = {3, g} := hPleft_eq_prims.symm.trans hPleft_eq
  -- properties of g
  have hgprim_mem : g ∈ S.primitives := by
    rw [← hPleft_eq_prims]
    exact hgP
  have hgprim : S.IsPrimitive g := (S.mem_primitives.mp hgprim_mem)
  have hgS : g ∈ S := hgprim.1
  have hgpos : 0 < g := hgprim.2.1
  have hgge4 : 4 ≤ g := by
    have := S.mult_le hgS hgpos
    omega
  have hgc : g < S.conductor := (S.mem_Pleft.mp hgP).2
  -- A = {0, g}
  have hAcard2 : (Aset S).card = 2 := by
    rw [Aset_card_eq_Pleft S he heq, hn]
  have h0A : (0 : ℕ) ∈ Aset S :=
    Finset.mem_sdiff.mpr ⟨zero_mem_L S, zero_not_mem_Bset S⟩
  have hgne_m : g ≠ S.mult := by
    intro h
    exact hgne3 (by omega)
  have hgA : g ∈ Aset S := Pleft_diff_subset_Aset S hgP hgne_m
  have hAset_eq : Aset S = {0, g} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · have hxP := Aset_pos_subset_Pleft S he heq hx hx0
        have hx3 : x ≠ 3 := by
          intro hx3
          subst hx3
          have hq2 := q_ge_two_of_eq S he heq
          apply (Finset.mem_sdiff.mp hx).2
          rw [mem_Bset]
          refine ⟨1, ?_, ?_⟩
          · rw [Finset.mem_Ico]
            constructor <;> omega
          · rw [hm]
        have hxerase : x ∈ S.Pleft.erase 3 := Finset.mem_erase.mpr ⟨hx3, hxP⟩
        rw [hgerase, Finset.mem_singleton] at hxerase
        simp [hxerase]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0A
      · exact hgA
  -- 3 does not divide g
  have hgnotdvd : ¬ (3 ∣ g) := by
    intro hdvd
    rcases hdvd with ⟨a, hga⟩
    have ha : 2 ≤ a := by
      have : 3 * a = g := by omega
      omega
    have hdecomp : g = 3 + 3 * (a - 1) := by
      have h3a : 3 * a = 3 + 3 * (a - 1) := by omega
      omega
    have hzS : 3 * (a - 1) ∈ S := by
      have := S.mul_mult_mem (a - 1)
      simpa [hm, Nat.mul_comm] using this
    have hzpos : 0 < 3 * (a - 1) := by omega
    exact (hgprim.2.2 3 (3 * (a - 1)) h3S hzS (by norm_num) hzpos hdecomp)
  -- conductor bound c <= g + 3
  have hc_le_g3 : S.conductor ≤ g + 3 := by
    by_contra h
    have hlt : g + 3 < S.conductor := by omega
    have hg3S : g + 3 ∈ S := S.add_mem hgS h3S
    have hg3L : g + 3 ∈ S.L := S.mem_L.mpr ⟨hg3S, hlt⟩
    have hg3NotB : g + 3 ∉ Bset S := by
      intro hB
      rw [mem_Bset] at hB
      rcases hB with ⟨a, ha, hga3⟩
      rw [Finset.mem_Ico] at ha
      rw [hm] at hga3
      apply hgnotdvd
      refine ⟨a - 1, ?_⟩
      omega
    have hg3A : g + 3 ∈ Aset S := Finset.mem_sdiff.mpr ⟨hg3L, hg3NotB⟩
    rw [hAset_eq] at hg3A
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg3A
    rcases hg3A with h | h <;> omega
  -- 4 and 5 are not in S in the hypothetical branch g >= 7
  have hnotS_small : ∀ n : ℕ, 4 ≤ n → n ≤ 5 → g ≥ 7 → n ∉ S := by
    intro n hn4 hn5 hg7 hnS
    have hnc : n < S.conductor := by omega
    have hnL : n ∈ S.L := S.mem_L.mpr ⟨hnS, hnc⟩
    have hnNotB : n ∉ Bset S := by
      intro hB
      rw [mem_Bset] at hB
      rcases hB with ⟨a, ha, hna⟩
      rw [Finset.mem_Ico] at ha
      rw [hm] at hna
      rcases hn4 with _ | _ | _ | _ | _ | _ | _ | _ <;> omega
    have hnA : n ∈ Aset S := Finset.mem_sdiff.mpr ⟨hnL, hnNotB⟩
    rw [hAset_eq] at hnA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnA
    rcases hnA with h | h <;> omega
  -- prove g <= 6
  have hg_le6 : g ≤ 6 := by
    by_contra hbig
    have hg7 : 7 ≤ g := by omega
    have h4not := hnotS_small 4 (by norm_num) (by norm_num) hg7
    have h5not := hnotS_small 5 (by norm_num) (by norm_num) hg7
    have hmod0 : g % 3 ≠ 0 := by
      intro h0
      exact hgnotdvd (Nat.dvd_of_mod_eq_zero h0)
    have hmodlt := Nat.mod_lt g (by norm_num : 0 < 3)
    have hmodcases : g % 3 = 1 ∨ g % 3 = 2 := by omega
    rcases hmodcases with hmod1 | hmod2
    · -- n = g + 4
      have hnge_c : S.conductor ≤ g + 4 := by omega
      have hnS : g + 4 ∈ S := S.mem_of_conductor_le hnge_c
      obtain ⟨l, hprim, hsum⟩ := Section5.exists_list_primitives S hnS
      have hl : ∀ p ∈ l, p = 3 ∨ p = g := by
        intro p hp
        have hpmem : p ∈ S.primitives := (S.mem_primitives).mpr (hprim p hp)
        rw [hprims_eq] at hpmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpmem
        exact hpmem
      have hlt2g : l.sum < 2 * g := by rw [hsum]; omega
      rcases list_form_lt_two_g hgge4 hl hlt2g with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hmodn : (g + 4) % 3 = 2 := by omega
        have : (g + 4) % 3 = 0 := by
          rw [← hsum, ha]
          simp
        omega
      · have : 3 * a = 4 := by omega
        omega
    · -- n = g + 5
      have hnge_c : S.conductor ≤ g + 5 := by omega
      have hnS : g + 5 ∈ S := S.mem_of_conductor_le hnge_c
      obtain ⟨l, hprim, hsum⟩ := Section5.exists_list_primitives S hnS
      have hl : ∀ p ∈ l, p = 3 ∨ p = g := by
        intro p hp
        have hpmem : p ∈ S.primitives := (S.mem_primitives).mpr (hprim p hp)
        rw [hprims_eq] at hpmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpmem
        exact hpmem
      have hlt2g : l.sum < 2 * g := by rw [hsum]; omega
      rcases list_form_lt_two_g hgge4 hl hlt2g with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hmodn : (g + 5) % 3 = 1 := by omega
        have : (g + 5) % 3 = 0 := by
          rw [← hsum, ha]
          simp
        omega
      · have : 3 * a = 5 := by omega
        omega
  -- conclude g = 4 or 5
  have hg45 : g = 4 ∨ g = 5 := by
    have hmod0 : g % 3 ≠ 0 := by
      intro h0
      exact hgnotdvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  refine ⟨hm, he', hn, ?_⟩
  rcases hg45 with hg4 | hg5
  · left
    rw [hprims_eq, hg4]
  · right
    rw [hprims_eq, hg5]


/-- Theorem 1 equivalence form (1.3): for `e < m` and `(m,e) ≠ (3,2)`,
`m ≤ (e - 1)(|L| - q + 1)`. -/
theorem mult_le_of_e_lt_m (S : NS)
    (he : S.embeddingDim < S.mult)
    (hnot : ¬ (S.mult = 3 ∧ S.embeddingDim = 2)) :
    S.mult ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) := by
  by_cases heq : S.mult - 1 = (S.embeddingDim - 1) * (S.L.card - S.q + 1)
  · exfalso
    have hcl := equality_classification S he heq
    exact hnot ⟨hcl.1, hcl.2.1⟩
  · have hbound := apery_multiplicity_bound S
    omega


/-- Corollary 1.1 of m5 Theorem 1 in explicit division form:
for `e < m` and `(m,e) ≠ (3,2)`,
`|L| ≥ q - 1 + ceil(m/(e-1)) = q - 1 + (m + e - 2)/(e - 1)`. -/
theorem L_card_ge_ceil_div (S : NS)
    (he : S.embeddingDim < S.mult)
    (hnot : ¬ (S.mult = 3 ∧ S.embeddingDim = 2)) :
    S.q - 1 + (S.mult + (S.embeddingDim - 1) - 1) / (S.embeddingDim - 1)
      ≤ S.L.card := by
  have hmul := mult_le_of_e_lt_m S he hnot
  have hdpos : 0 < S.embeddingDim - 1 := by
    by_contra h
    have hzero : S.embeddingDim - 1 = 0 := by omega
    rw [hzero] at hmul
    simp at hmul
    have := mult_ge_two S
    omega
  have hK : (S.mult + (S.embeddingDim - 1) - 1) / (S.embeddingDim - 1)
      ≤ S.L.card - S.q + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hdpos]
    omega
  have hq := q_le_L_card S
  have hqpos := S.q_pos
  have h1 : S.q - 1 + (S.mult + (S.embeddingDim - 1) - 1) / (S.embeddingDim - 1)
      ≤ S.q - 1 + (S.L.card - S.q + 1) := Nat.add_le_add_left hK (S.q - 1)
  have h2 : S.q - 1 + (S.L.card - S.q + 1) = S.L.card := by omega
  omega

end AperyMultiplicityBound
end NumericalSemigroup
