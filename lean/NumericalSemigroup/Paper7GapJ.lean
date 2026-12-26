import NumericalSemigroup.Paper7Core
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Section5

/-!
# Paper 7, Section 6: the top-strip decomposition and the Gap-J principle

This file formalises:

* `lem:topstrip`: `D ∩ I_q` is the disjoint union of `X_q ∩ D` and the
  translated Apéry levels `X_i + (q-i)m`, `0 <= i <= q-1`;
* `thm:gapj`: `P_q - q m = W_0^{box} \ C`;
* `cor:gapj`: every finite integer set `J` inside the box and disjoint from
  `C` lies in `P_q - q m`, hence `|J| <= p_q`.

The proof uses the unique Apéry decomposition of elements of `S`
(`Paper28Section2.exists_apery_decomp` / `apery_decomp_eq`).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper7

lemma Xlevel_pos_of_one_le {S : NS} {i x : ℕ} (hi : 1 ≤ i)
    (hx : x ∈ S.Xlevel i) : 0 < x := by
  have hlo := (S.mem_Xlevel.mp hx).2.1
  have hmul : S.mult ≤ i * S.mult := by
    simpa using Nat.mul_le_mul_right S.mult hi
  have hrho : S.rho < i * S.mult := lt_of_lt_of_le S.rho_lt_mult hmul
  have hpos : 0 < i * S.mult - S.rho := Nat.sub_pos_of_lt hrho
  omega

/-- Every decomposable element of `S` belongs to `S`. -/
lemma Dset_subset_S (S : NS) : Dset S ⊆ S.carrier := by
  rintro x ⟨a, b, ha, hb, -, -, rfl⟩
  exact S.add_mem ha hb

/-- Translate Apéry level `i` into the top strip by adding `(q-i)m`. -/
def topTranslate (S : NS) (i : ℕ) : Set ℕ :=
  {z | ∃ x ∈ S.Xlevel i, z = x + (S.q - i) * S.mult}

/-- The pieces in the disjoint top-strip decomposition. -/
def topDecomp (S : NS) : Set ℕ :=
  {z | z ∈ S.XqMinusP} ∪ ⋃ i ∈ Finset.range S.q, topTranslate S i

/-- Membership in `topDecomp` as a top Apéry piece or a lower translated level. -/
lemma mem_topDecomp_iff {S : NS} {z : ℕ} :
    z ∈ topDecomp S ↔ z ∈ S.XqMinusP ∨
      ∃ i ∈ Finset.range S.q, ∃ x ∈ S.Xlevel i,
        z = x + (S.q - i) * S.mult := by
  unfold topDecomp topTranslate
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq]
  aesop

/-- **Top-strip lemma.** The decomposable part of `I_q` is the union of the
translated Apéry levels and the decomposable part of the top Apéry level. -/
lemma lem_topstrip (S : NS) (hq : 2 ≤ S.q) :
    Dset S ∩ {z | S.inLevel S.q z} = topDecomp S := by
  ext z
  rw [mem_topDecomp_iff]
  constructor
  · rintro ⟨hzD, hzlev⟩
    obtain ⟨w, k, hwAp, hzeq⟩ :=
      Paper28Section2.exists_apery_decomp (Dset_subset_S S hzD)
    have hzlevel : Paper28Section2.levelOf S z = S.q :=
      Paper28Section2.levelOf_eq_of_inLevel S hzlev
    have hadd : Paper28Section2.levelOf S z =
        Paper28Section2.levelOf S w + k := by
      rw [hzeq, Paper28Section2.levelOf_add_mul]
    by_cases hk : k = 0
    · left
      have hzw : z = w := by simpa [hk] using hzeq
      subst w
      apply mem_XqMinusP_iff_Xlevel_inter_Dset.mpr
      refine ⟨?_, hzD⟩
      exact S.mem_Xlevel.mpr ⟨hwAp,
        (Paper28Section2.inLevel_iff_levelOf S S.q z).mpr hzlevel⟩
    · right
      let j := Paper28Section2.levelOf S w
      have hjk : j + k = S.q := by omega
      have hjq : j < S.q := by omega
      refine ⟨j, Finset.mem_range.mpr hjq, w, ?_, ?_⟩
      · exact S.mem_Xlevel.mpr ⟨hwAp,
          (Paper28Section2.inLevel_iff_levelOf S j w).mpr rfl⟩
      · have hkq : k = S.q - j := by omega
        simpa [hkq] using hzeq
  · intro hz
    rcases hz with hz | ⟨i, hi, x, hx, rfl⟩
    · have hx' := mem_XqMinusP_iff_Xlevel_inter_Dset.mp hz
      exact ⟨hx'.2, (S.mem_Xlevel.mp hx'.1).2⟩
    · have hiq : i < S.q := Finset.mem_range.mp hi
      have hxlev : S.inLevel i x := (S.mem_Xlevel.mp hx).2
      have hzlev : S.inLevel S.q (x + (S.q - i) * S.mult) := by
        apply (Paper28Section2.inLevel_iff_levelOf S S.q _).mpr
        rw [Paper28Section2.levelOf_add_mul,
          Paper28Section2.levelOf_eq_of_inLevel S hxlev]
        omega
      refine ⟨?_, hzlev⟩
      by_cases hi0 : i = 0
      · subst i
        have hx0 : x = 0 := by
          have : x ∈ S.Xlevel 0 := hx
          rw [Paper28Section2.Xlevel_zero_eq_singleton] at this
          exact Finset.mem_singleton.mp this
        subst x
        refine ⟨S.mult, (S.q - 1) * S.mult, S.mult_mem,
          S.mul_mult_mem (S.q - 1), S.mult_pos, ?_, ?_⟩
        · exact Nat.mul_pos (by omega) S.mult_pos
        · simp only [Nat.zero_add, Nat.sub_zero]
          calc
            S.q * S.mult = (1 + (S.q - 1)) * S.mult := by congr 1 <;> omega
            _ = S.mult + (S.q - 1) * S.mult := by rw [Nat.add_mul, Nat.one_mul]
      · exact ⟨x, (S.q - i) * S.mult, (S.mem_apery.mp (S.mem_Xlevel.mp hx).1).1,
          S.mul_mult_mem (S.q - i), Xlevel_pos_of_one_le (by omega) hx,
          Nat.mul_pos (by omega) S.mult_pos, rfl⟩


/-- The top-level decomposable set is the `Dq` finset, viewed as a set. -/
lemma Dset_inter_level_q_eq_Dq (S : NS) :
    Dset S ∩ {z | S.inLevel S.q z} = (↑S.Dq : Set ℕ) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hzD, hzlev⟩
    exact (mem_Dq_iff_mem_Dset hzlev).mpr hzD
  · intro hz
    have hzlev : S.inLevel S.q z := (S.mem_Dq.mp hz).2.1
    exact ⟨(mem_Dq_iff_mem_Dset hzlev).mp hz, hzlev⟩

/-- The top Apéry level intersected with `Dset` is `XqMinusP`. -/
lemma Xlevel_inter_Dset_eq_XqMinusP (S : NS) :
    (↑(S.Xlevel S.q) : Set ℕ) ∩ Dset S = (↑S.XqMinusP : Set ℕ) := by
  ext z
  simp only [Set.mem_inter_iff, Finset.mem_coe]
  exact mem_XqMinusP_iff_Xlevel_inter_Dset.symm

/-- The top-strip pieces are pairwise disjoint: the top Apéry piece meets no
positive multiple translate, and translates from distinct levels are disjoint. -/
lemma topStrip_disjoint (S : NS) :
    Disjoint {z | z ∈ S.XqMinusP}
        (⋃ i ∈ Finset.range S.q, topTranslate S i) ∧
      ∀ i ∈ Finset.range S.q, ∀ j ∈ Finset.range S.q, i ≠ j →
        Disjoint (topTranslate S i) (topTranslate S j) := by
  constructor
  · rw [Set.disjoint_left]
    intro z hzTop hzUnion
    simp only [Set.mem_iUnion, topTranslate, Set.mem_setOf_eq] at hzUnion
    rcases hzUnion with ⟨i, hi, x, hx, hzeq⟩
    have hiq : i < S.q := Finset.mem_range.mp hi
    have hzX : z ∈ S.Xlevel S.q :=
      (mem_XqMinusP_iff_Xlevel_inter_Dset.mp hzTop).1
    have hu := Paper28Section2.apery_decomp_eq
      (S.mem_Xlevel.mp hzX).1 (S.mem_Xlevel.mp hx).1
      (show z + 0 * S.mult = x + (S.q - i) * S.mult by simpa using hzeq)
    omega
  · intro i hi j hj hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hzi with ⟨x, hx, hxz⟩
    rcases hzj with ⟨y, hy, hyz⟩
    have hiq : i < S.q := Finset.mem_range.mp hi
    have hjq : j < S.q := Finset.mem_range.mp hj
    have hu := Paper28Section2.apery_decomp_eq
      (S.mem_Xlevel.mp hx).1 (S.mem_Xlevel.mp hy).1 (hxz.symm.trans hyz)
    omega


/-- An element shifted from level `i` into the integer window lies in `W0box`. -/
lemma shift_mem_W0box_of_inLevel {S : NS} {i x : ℕ} {z : ℤ}
    (hx : S.inLevel i x)
    (hz : z = (x : ℤ) - (i : ℤ) * (S.mult : ℤ)) : z ∈ W0box S := by
  have hlo : i * S.mult ≤ x + S.rho := Nat.sub_le_iff_le_add.mp hx.1
  have hhi : x + S.rho < (i + 1) * S.mult := Nat.lt_sub_iff_add_lt.mp hx.2
  have hloZ : (i : ℤ) * (S.mult : ℤ) ≤ (x : ℤ) + (S.rho : ℤ) := by
    exact_mod_cast hlo
  have hhiZ : (x : ℤ) + (S.rho : ℤ) < ((i : ℤ) + 1) * (S.mult : ℤ) := by
    exact_mod_cast hhi
  rw [hz]
  exact ⟨by linarith, by linarith⟩

/-- Every shifted Apéry level is contained in the top box. -/
lemma Ashift_subset_W0box (S : NS) (i : ℕ) : Ashift S i ⊆ W0box S := by
  rintro z ⟨x, hx, rfl⟩
  exact shift_mem_W0box_of_inLevel (S.mem_Xlevel.mp hx).2 rfl

/-- Every shifted top primitive lies in the top box. -/
lemma Pqshift_subset_W0box (S : NS) : Pqshift S ⊆ W0box S := by
  rintro z ⟨x, hx, rfl⟩
  exact shift_mem_W0box_of_inLevel (S.mem_Plevel.mp hx).2.1 rfl

/-- The exceptional set `Cset` is contained in the top box. -/
lemma Cset_subset_W0box (S : NS) : Cset S ⊆ W0box S := by
  intro z hz
  rcases mem_Cset_iff.mp hz with h | h
  · rcases h with ⟨i, hi, x, hx, rfl⟩
    exact shift_mem_W0box_of_inLevel (S.mem_Xlevel.mp hx).2 rfl
  · rcases h with ⟨x, hx, rfl⟩
    exact shift_mem_W0box_of_inLevel
      (S.mem_Xlevel.mp (mem_XqMinusP_iff_Xlevel_inter_Dset.mp hx).1).2 rfl

/-- Packaged disjoint-union form of `lem:topstrip`: the equality together with
pairwise disjointness of the pieces `X_q ∩ D` and `X_i + (q-i)m`. -/
theorem lem_topstrip_disjoint_union (S : NS) (hq : 2 ≤ S.q) :
    Dset S ∩ {z | S.inLevel S.q z} = topDecomp S ∧
      Disjoint {z | z ∈ S.XqMinusP} (⋃ i ∈ Finset.range S.q, topTranslate S i) ∧
      ∀ i ∈ Finset.range S.q, ∀ j ∈ Finset.range S.q, i ≠ j →
        Disjoint (topTranslate S i) (topTranslate S j) :=
  ⟨lem_topstrip S hq, (topStrip_disjoint S).1, (topStrip_disjoint S).2⟩

/-- The canonical natural number above a shifted integer `z` is `z + q m`. -/
noncomputable def unshift (S : NS) (z : ℤ) : ℕ :=
  (z + (S.q : ℤ) * (S.mult : ℤ)).toNat

/-- Above the lower edge of the box, casting `unshift` undoes integer `toNat`. -/
lemma cast_unshift {S : NS} {z : ℤ} (hz : -((S.rho : ℤ)) ≤ z) :
    (unshift S z : ℤ) = z + (S.q : ℤ) * (S.mult : ℤ) := by
  unfold unshift
  apply Int.toNat_of_nonneg
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by exact_mod_cast S.conductor_add_rho
  have hcpos : (0 : ℤ) < (S.conductor : ℤ) := by exact_mod_cast S.conductor_pos
  linarith

/-- A boxed integer is its unshifted natural number minus `q m`. -/
lemma eq_unshift_sub {S : NS} {z : ℤ} (hz : z ∈ W0box S) :
    z = (unshift S z : ℤ) - (S.q : ℤ) * (S.mult : ℤ) := by
  have h := cast_unshift hz.1
  linarith

/-- Unshifting a boxed integer gives an element of the top level `I_q`. -/
lemma unshift_inLevel_q {S : NS} {z : ℤ} (hz : z ∈ W0box S) :
    S.inLevel S.q (unshift S z) := by
  apply S.inLevel_q_iff.mpr
  have hu := cast_unshift hz.1
  have hcr : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by exact_mod_cast S.conductor_add_rho
  have hlo : (S.conductor : ℤ) ≤ (unshift S z : ℤ) := by
    rw [hu]
    linarith [hz.1]
  have hhi : (unshift S z : ℤ) < (S.conductor : ℤ) + (S.mult : ℤ) := by
    rw [hu]
    linarith [hz.2]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- The unshift of a boxed integer belongs to `S`. -/
lemma unshift_mem_S {S : NS} {z : ℤ} (hz : z ∈ W0box S) : unshift S z ∈ S :=
  S.mem_of_conductor_le (S.inLevel_q_iff.mp (unshift_inLevel_q hz)).1

/-- The unshift of a boxed integer is positive. -/
lemma unshift_pos {S : NS} {z : ℤ} (hz : z ∈ W0box S) : 0 < unshift S z :=
  lt_of_lt_of_le S.conductor_pos (S.inLevel_q_iff.mp (unshift_inLevel_q hz)).1


/-- For a boxed integer, membership in `Pqshift` is primitivity of its unshift. -/
lemma mem_Pqshift_iff_unshift {S : NS} {z : ℤ} (hz : z ∈ W0box S) :
    z ∈ Pqshift S ↔ unshift S z ∈ S.Plevel S.q := by
  constructor
  · rintro ⟨x, hx, hzx⟩
    have heqZ : (unshift S z : ℤ) = (x : ℤ) := by
      rw [cast_unshift hz.1, hzx]
      ring
    have heq : unshift S z = x := by exact_mod_cast heqZ
    rwa [heq]
  · intro hu
    exact ⟨unshift S z, hu, eq_unshift_sub hz⟩

/-- For a boxed integer, membership in `Cset` is membership of its unshift in
one of the pieces of the top-strip decomposition. -/
lemma mem_Cset_iff_unshift {S : NS} {z : ℤ} (hz : z ∈ W0box S) :
    z ∈ Cset S ↔ unshift S z ∈ topDecomp S := by
  rw [mem_Cset_iff, mem_topDecomp_iff]
  constructor
  · rintro (⟨i, hi, x, hx, hzx⟩ | ⟨x, hx, hzx⟩)
    · right
      refine ⟨i, hi, x, hx, ?_⟩
      have hiq : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
      have heqZ : (unshift S z : ℤ) =
          ((x + (S.q - i) * S.mult : ℕ) : ℤ) := by
        rw [cast_unshift hz.1, hzx, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hiq]
        ring
      exact_mod_cast heqZ
    · left
      have heqZ : (unshift S z : ℤ) = (x : ℤ) := by
        rw [cast_unshift hz.1, hzx]
        ring
      have heq : unshift S z = x := by exact_mod_cast heqZ
      rwa [heq]
  · rintro (hu | ⟨i, hi, x, hx, huEq⟩)
    · exact Or.inr ⟨unshift S z, hu, eq_unshift_sub hz⟩
    · left
      refine ⟨i, hi, x, hx, ?_⟩
      have hiq : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
      have heqZ : (unshift S z : ℤ) =
          ((x + (S.q - i) * S.mult : ℕ) : ℤ) := by exact_mod_cast huEq
      rw [cast_unshift hz.1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hiq] at heqZ
      linear_combination heqZ

/-- **Gap-J theorem.** The shifted top primitives are exactly the points of
the top box outside the shifted Apéry exceptional set. -/
theorem thm_gapj (S : NS) (hq : 2 ≤ S.q) :
    Pqshift S = W0box S \ Cset S := by
  ext z
  by_cases hz : z ∈ W0box S
  · have huLev : S.inLevel S.q (unshift S z) := unshift_inLevel_q hz
    have huS : unshift S z ∈ S := unshift_mem_S hz
    have huPos : 0 < unshift S z := unshift_pos hz
    have htop : unshift S z ∈ topDecomp S ↔ unshift S z ∈ Dset S := by
      rw [← lem_topstrip S hq]
      exact ⟨fun h => h.1, fun h => ⟨h, huLev⟩⟩
    have hprim : unshift S z ∈ S.Plevel S.q ↔ S.IsPrimitive (unshift S z) := by
      rw [S.mem_Plevel, S.mem_primitives]
      simp only [huS, huLev, true_and]
    simp only [Set.mem_diff, hz, true_and]
    rw [mem_Pqshift_iff_unshift hz, hprim, mem_Cset_iff_unshift hz, htop,
      mem_Dset_iff_not_isPrimitive huS huPos]
    simp
  · have hp : z ∉ Pqshift S := fun h => hz (Pqshift_subset_W0box S h)
    simp [hp, hz]

/-- **Gap-J corollary.** Any finite integer set in the box and avoiding `Cset`
is contained in `Pqshift`, and has at most `p_q` elements. -/
theorem cor_gapj (S : NS) (hq : 2 ≤ S.q) (J : Finset ℤ)
    (hbox : ∀ z ∈ J, z ∈ W0box S) (hdisj : ∀ z ∈ J, z ∉ Cset S) :
    (∀ z ∈ J, z ∈ Pqshift S) ∧ J.card ≤ S.p S.q := by
  have hsub : ∀ z ∈ J, z ∈ Pqshift S := by
    intro z hz
    rw [thm_gapj S hq]
    exact ⟨hbox z hz, hdisj z hz⟩
  refine ⟨hsub, ?_⟩
  have hmaps : ∀ z ∈ J, unshift S z ∈ S.Plevel S.q := fun z hz =>
    (mem_Pqshift_iff_unshift (hbox z hz)).mp (hsub z hz)
  have hcard : J.card ≤ (S.Plevel S.q).card := by
    apply Finset.card_le_card_of_injOn (fun z => unshift S z) hmaps
    intro z hz w hw hzw
    change unshift S z = unshift S w at hzw
    have heq : z + (S.q : ℤ) * (S.mult : ℤ) =
        w + (S.q : ℤ) * (S.mult : ℤ) := by
      calc
        z + (S.q : ℤ) * (S.mult : ℤ) = (unshift S z : ℤ) :=
          (cast_unshift (hbox z hz).1).symm
        _ = (unshift S w : ℤ) := by rw [hzw]
        _ = w + (S.q : ℤ) * (S.mult : ℤ) := cast_unshift (hbox w hw).1
    linarith
  simpa [NS.p] using hcard

/-- Interval form of `cor:gapj`: for integers `a <= b`, if every integer in
`[a,b]` lies in the top box and avoids `C`, then `[a,b] ⊆ P_q - q m` and its
cardinality is at most `p_q`. -/
theorem cor_gapj_interval (S : NS) (hq : 2 ≤ S.q) (a b : ℤ) :
    (∀ z, a ≤ z → z ≤ b → z ∈ W0box S) →
    (∀ z, a ≤ z → z ≤ b → z ∉ Cset S) →
    (∀ z, a ≤ z → z ≤ b → z ∈ Pqshift S) ∧
      (Finset.Icc a b).card ≤ S.p S.q := by
  intro hbox hdisj
  have hbox' : ∀ z ∈ Finset.Icc a b, z ∈ W0box S := by
    intro z hz
    have hz' := Finset.mem_Icc.mp hz
    exact hbox z hz'.1 hz'.2
  have hdisj' : ∀ z ∈ Finset.Icc a b, z ∉ Cset S := by
    intro z hz
    have hz' := Finset.mem_Icc.mp hz
    exact hdisj z hz'.1 hz'.2
  obtain ⟨hsub, hcard⟩ := cor_gapj S hq (Finset.Icc a b) hbox' hdisj'
  exact ⟨fun z ha hb => hsub z (Finset.mem_Icc.mpr ⟨ha, hb⟩), hcard⟩

end Paper7
end NumericalSemigroup
