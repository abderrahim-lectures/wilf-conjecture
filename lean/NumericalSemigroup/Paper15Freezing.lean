import NumericalSemigroup.Paper9Capacity

/-!
# Paper 15: level freezing

This module proves the offset/level formula and its two lower-bound
consequences.  The arithmetic is carried out over `ℤ`, so the shifted level
intervals and their floors have no truncated-subtraction special cases.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper15
namespace Freezing

/-- Integer level `⌊(x+ρ)/m⌋`. -/
def levelZ (m ρ x : ℤ) : ℤ := (x + ρ) / m

/-- Offset of `p` above the start of its unshifted level `l`. -/
def offsetZ (m l p : ℤ) : ℤ := p - l * m

/-- The shifted level interval `I_l = [lm-ρ, (l+1)m-ρ)`. -/
def InLevelZ (m ρ l p : ℤ) : Prop :=
  l * m - ρ ≤ p ∧ p < (l + 1) * m - ρ

lemma offsetZ_lower {m ρ l p : ℤ} (h : InLevelZ m ρ l p) :
    -ρ ≤ offsetZ m l p := by
  unfold InLevelZ at h
  unfold offsetZ
  linarith [h.1]

lemma offsetZ_upper {m ρ l p : ℤ} (h : InLevelZ m ρ l p) :
    offsetZ m l p < m - ρ := by
  unfold InLevelZ at h
  unfold offsetZ
  linarith [h.2]

lemma offsetZ_eq_sub (m l p : ℤ) : p = l * m + offsetZ m l p := by
  unfold offsetZ
  ring

/-- Sum decomposition into the level sum and the offset sum. -/
lemma sum_eq_levelSum_mul_add_offsetSum {r : ℕ} (m ρ : ℤ)
    (l p : Fin r → ℤ) :
    (∑ t, p t) + ρ = (∑ t, l t) * m +
      ((∑ t, offsetZ m (l t) (p t)) + ρ) := by
  have hoff : (∑ t, offsetZ m (l t) (p t)) =
      (∑ t, p t) - (∑ t, l t) * m := by
    simp only [offsetZ, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hoff]
  ring

/-- **Paper 15, `lem:offsetlevel`, exact formula.**  If each `p t` has level
`l t`, then the level of its sum is the sum of the levels plus the floor of
the shifted offset sum. -/
theorem lem_offsetlevel_formula {r : ℕ} {m ρ : ℤ} (hm : 0 < m)
    (l p : Fin r → ℤ) :
    levelZ m ρ (∑ t, p t) = (∑ t, l t) +
      (((∑ t, offsetZ m (l t) (p t)) + ρ) / m) := by
  unfold levelZ
  rw [sum_eq_levelSum_mul_add_offsetSum m ρ l p]
  simpa [mul_comm] using
    (Int.mul_add_ediv_left (∑ t, l t) ((∑ t, offsetZ m (l t) (p t)) + ρ) hm.ne')

/-- The common carry lower bound used in both parts of `lem:offsetlevel`.
For `r` summands the shifted offset floor is at least `-(r-1)`. -/
lemma offset_carry_lower {r : ℕ} {m ρ : ℤ} (hm : 0 < m) (hrho : ρ < m)
    (hr : 1 ≤ r) (l p : Fin r → ℤ) (hlev : ∀ t, InLevelZ m ρ (l t) (p t)) :
    -((r : ℤ) - 1) ≤
      (((∑ t, offsetZ m (l t) (p t)) + ρ) / m) := by
  have hsum : -((r : ℤ) * ρ) ≤ ∑ t, offsetZ m (l t) (p t) := by
    calc
      -((r : ℤ) * ρ) = ∑ _t : Fin r, -ρ := by
        simp [Finset.sum_const]
      _ ≤ ∑ t, offsetZ m (l t) (p t) := by
        apply Finset.sum_le_sum
        intro t _
        exact offsetZ_lower (hlev t)
  have hrnonneg : 0 ≤ (r : ℤ) - 1 := by
    have : (1 : ℤ) ≤ r := by exact_mod_cast hr
    omega
  have hrhom : ((r : ℤ) - 1) * ρ ≤ ((r : ℤ) - 1) * m :=
    mul_le_mul_of_nonneg_left hrho.le hrnonneg
  apply (Int.le_ediv_iff_mul_le hm).2
  nlinarith

/-- **Paper 15, `lem:offsetlevel`, first lower bound.**  If all summands have
level at least `ℓ+1`, their sum has level at least `ℓ+1`. -/
theorem lem_offsetlevel_all_ge {r : ℕ} {m ρ : ℤ} (hm : 0 < m) (hrho : ρ < m)
    {ℓ : ℤ} (hℓ : 0 ≤ ℓ) (hr : 1 ≤ r) (l p : Fin r → ℤ)
    (hlev : ∀ t, InLevelZ m ρ (l t) (p t)) (hl : ∀ t, ℓ + 1 ≤ l t) :
    ℓ + 1 ≤ levelZ m ρ (∑ t, p t) := by
  rw [lem_offsetlevel_formula hm l p]
  have hcarry := offset_carry_lower hm hrho hr l p hlev
  have hsum : (r : ℤ) * (ℓ + 1) ≤ ∑ t, l t := by
    calc
      (r : ℤ) * (ℓ + 1) = ∑ _t : Fin r, (ℓ + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t, l t := by
        apply Finset.sum_le_sum
        intro t _
        exact hl t
  have hrZ : (1 : ℤ) ≤ r := by exact_mod_cast hr
  nlinarith

/-- Sum of a finite family is at least its cardinality when every term is at
least one. -/
lemma one_mul_card_le_sum {r : ℕ} (l : Fin r → ℤ) (hl : ∀ t, 1 ≤ l t) :
    (r : ℤ) ≤ ∑ t, l t := by
  calc
    (r : ℤ) = ∑ _t : Fin r, (1 : ℤ) := by simp
    _ ≤ ∑ t, l t := by
      apply Finset.sum_le_sum
      intro t _
      exact hl t

/-- Sum of offsets is bounded below by `-ρ` at one distinguished index and by
one at every other index. -/
lemma offset_sum_lower_except {r : ℕ} {m ρ : ℤ} (l p : Fin r → ℤ)
    (hlev : ∀ t, InLevelZ m ρ (l t) (p t))
    (hOne : ∀ t, l t = 1 → 1 ≤ offsetZ m (l t) (p t))
    (t₀ : Fin r) (hother : ∀ t ∈ Finset.univ.erase t₀, l t = 1) :
    -ρ + ((r : ℤ) - 1) ≤ ∑ t, offsetZ m (l t) (p t) := by
  classical
  have hr : 1 ≤ r := by have := t₀.isLt; omega
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin r)))
    (f := fun t => offsetZ m (l t) (p t)) (Finset.mem_univ t₀)
  have hrest : ((r : ℤ) - 1) ≤
      ∑ t ∈ Finset.univ.erase t₀, offsetZ m (l t) (p t) := by
    have hone : ∀ t ∈ Finset.univ.erase t₀,
        (1 : ℤ) ≤ offsetZ m (l t) (p t) := by
      intro t ht
      exact hOne t (hother t ht)
    calc
      ((r : ℤ) - 1) = ∑ _t ∈ Finset.univ.erase t₀, (1 : ℤ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀),
          Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul, mul_one]
        exact (Nat.cast_sub (R := ℤ) hr).symm
      _ ≤ _ := Finset.sum_le_sum hone
  have h0 := offsetZ_lower (hlev t₀)
  rw [← hsplit]
  linarith

/-- **Paper 15, `lem:offsetlevel`, minimum-level lower bound.**  With at least
two positive-level summands and minimum level `ℓ`, the sum has level at least
`ℓ+1`. -/
theorem lem_offsetlevel_min {r : ℕ} {m ρ : ℤ} (hm : 0 < m) (hrho : ρ < m)
    {ℓ : ℤ} (hr : 2 ≤ r) (l p : Fin r → ℤ)
    (hlev : ∀ t, InLevelZ m ρ (l t) (p t)) (hpos : ∀ t, 1 ≤ l t)
    (hOne : ∀ t, l t = 1 → 1 ≤ offsetZ m (l t) (p t))
    (t₀ : Fin r) (ht₀ : l t₀ = ℓ) :
    ℓ + 1 ≤ levelZ m ρ (∑ t, p t) := by
  classical
  rw [lem_offsetlevel_formula hm l p]
  have hcarry := offset_carry_lower hm hrho (by omega : 1 ≤ r) l p hlev
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hℓ1 : 1 ≤ ℓ := ht₀ ▸ hpos t₀
  by_cases hhigh : ∃ t, t ≠ t₀ ∧ 2 ≤ l t
  · obtain ⟨t₁, ht₁ne, ht₁⟩ := hhigh
    have ht₁mem : t₁ ∈ Finset.univ.erase t₀ := Finset.mem_erase.mpr ⟨ht₁ne, Finset.mem_univ _⟩
    have hsplit₀ := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin r)))
      (f := l) (Finset.mem_univ t₀)
    have hsplit₁ := Finset.add_sum_erase (s := Finset.univ.erase t₀)
      (f := l) ht₁mem
    have hrest : ((r : ℤ) - 2) ≤
        ∑ t ∈ (Finset.univ.erase t₀).erase t₁, l t := by
      have hone : ∀ t ∈ (Finset.univ.erase t₀).erase t₁, (1 : ℤ) ≤ l t := by
        intro t _
        exact hpos t
      calc
        ((r : ℤ) - 2) = ∑ _t ∈ (Finset.univ.erase t₀).erase t₁, (1 : ℤ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem ht₁mem,
            Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ,
            Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub (R := ℤ) (by omega : 1 ≤ r - 1),
            Nat.cast_sub (R := ℤ) (by omega : 1 ≤ r)]
          ring
        _ ≤ _ := Finset.sum_le_sum hone
    have hsum : ℓ + (r : ℤ) ≤ ∑ t, l t := by
      rw [← hsplit₀, ← hsplit₁, ht₀]
      omega
    nlinarith
  · push_neg at hhigh
    have hother : ∀ t ∈ Finset.univ.erase t₀, l t = 1 := by
      intro t ht
      have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
      have hle := hpos t
      have hn := hhigh t hne
      omega
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin r)))
      (f := l) (Finset.mem_univ t₀)
    have hrest : (∑ t ∈ Finset.univ.erase t₀, l t) = (r : ℤ) - 1 := by
      calc
        (∑ t ∈ Finset.univ.erase t₀, l t) =
            ∑ _t ∈ Finset.univ.erase t₀, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [hother t ht]
        _ = (r : ℤ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀),
            Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_one]
          exact Nat.cast_sub (R := ℤ) (by omega : 1 ≤ r)
    have hsum : (∑ t, l t) = ℓ + ((r : ℤ) - 1) := by
      rw [← hsplit, hrest, ht₀]
    have hoffset := offset_sum_lower_except l p hlev hOne t₀ hother
    have hnum : 0 ≤ (∑ t, offsetZ m (l t) (p t)) + ρ := by omega
    have hcarry0 : 0 ≤ (((∑ t, offsetZ m (l t) (p t)) + ρ) / m) :=
      Int.ediv_nonneg hnum hm.le
    rw [hsum]
    omega

/-- If one of at least two positive-level summands has level at least `ℓ`,
then the sum has level at least `ℓ+1`.  This is the form used to freeze a
decomposable Apéry representation. -/
theorem lem_offsetlevel_of_ge {r : ℕ} {m ρ : ℤ} (hm : 0 < m) (hrho : ρ < m)
    {ℓ : ℤ} (hr : 2 ≤ r) (l p : Fin r → ℤ)
    (hlev : ∀ t, InLevelZ m ρ (l t) (p t)) (hpos : ∀ t, 1 ≤ l t)
    (hOne : ∀ t, l t = 1 → 1 ≤ offsetZ m (l t) (p t))
    (t₀ : Fin r) (ht₀ : ℓ ≤ l t₀) :
    ℓ + 1 ≤ levelZ m ρ (∑ t, p t) := by
  classical
  by_cases heq : l t₀ = ℓ
  · exact lem_offsetlevel_min hm hrho hr l p hlev hpos hOne t₀ heq
  · have ht₀' : ℓ + 1 ≤ l t₀ := by omega
    rw [lem_offsetlevel_formula hm l p]
    have hcarry := offset_carry_lower hm hrho (by omega : 1 ≤ r) l p hlev
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin r)))
      (f := l) (Finset.mem_univ t₀)
    have hrest : ((r : ℤ) - 1) ≤ ∑ t ∈ Finset.univ.erase t₀, l t := by
      have hone : ∀ t ∈ Finset.univ.erase t₀, (1 : ℤ) ≤ l t := by
        intro t _
        exact hpos t
      calc
        ((r : ℤ) - 1) = ∑ _t ∈ Finset.univ.erase t₀, (1 : ℤ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t₀),
            Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_one]
          exact (Nat.cast_sub (R := ℤ) (by omega : 1 ≤ r)).symm
        _ ≤ _ := Finset.sum_le_sum hone
    have hsum : ℓ + (r : ℤ) ≤ ∑ t, l t := by
      rw [← hsplit]
      omega
    have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
    omega

/-- Paper-facing exact offset/level statement on an actual numerical
semigroup. -/
theorem lem_offsetlevel_NS {S : NS} {r : ℕ} (l p : Fin r → ℕ)
    (hlev : ∀ t, S.inLevel (l t) (p t)) :
    (Paper28Section2.levelOf S (∑ t, p t) : ℤ) = (∑ t, (l t : ℤ)) +
      (((∑ t, offsetZ (S.mult : ℤ) (l t : ℤ) (p t : ℤ)) +
        (S.rho : ℤ)) / (S.mult : ℤ)) := by
  have hm : (0 : ℤ) < S.mult := by exact_mod_cast S.mult_pos
  rw [Paper28Section2.levelOf, Int.natCast_ediv]
  have hcast : (((∑ t, p t) + S.rho : ℕ) : ℤ) / (S.mult : ℤ) =
      ((∑ t, (p t : ℤ)) + (S.rho : ℤ)) / (S.mult : ℤ) := by
    push_cast
    rfl
  rw [hcast]
  exact lem_offsetlevel_formula hm (fun t => (l t : ℤ)) (fun t => (p t : ℤ))

/-- The shifted integer bounds of `NS.inLevel`, packaged as `InLevelZ`. -/
lemma inLevelZ_of_inLevel {S : NS} {l p : ℕ} (h : S.inLevel l p) :
    InLevelZ (S.mult : ℤ) (S.rho : ℤ) (l : ℤ) (p : ℤ) := by
  exact Paper9.inLevel_int_bounds h

/-- Numerical-semigroup form of `lem_offsetlevel_of_ge`. -/
theorem lem_offsetlevel_of_ge_NS {S : NS} {r : ℕ} {ℓ : ℤ} (hr : 2 ≤ r)
    (p : Fin r → ℕ) (hp : ∀ t, p t ∈ S.Pleft ∧ p t ≠ S.mult)
    (t₀ : Fin r) (ht₀ : ℓ ≤ (Paper28Section2.levelOf S (p t₀) : ℤ)) :
    ℓ + 1 ≤ (Paper28Section2.levelOf S (∑ t, p t) : ℤ) := by
  let l : Fin r → ℤ := fun t => (Paper28Section2.levelOf S (p t) : ℤ)
  let pZ : Fin r → ℤ := fun t => (p t : ℤ)
  have hm : (0 : ℤ) < S.mult := by exact_mod_cast S.mult_pos
  have hrho : (S.rho : ℤ) < S.mult := by exact_mod_cast S.rho_lt_mult
  have hlev : ∀ t, InLevelZ (S.mult : ℤ) (S.rho : ℤ) (l t) (pZ t) := by
    intro t
    exact inLevelZ_of_inLevel
      ((Paper28Section2.inLevel_iff_levelOf S _ (p t)).mpr rfl)
  have hpos : ∀ t, (1 : ℤ) ≤ l t := by
    intro t
    dsimp only [l]
    exact_mod_cast (Paper9.Pleft_mem_Plevel_levelOf (hp t).1).1
  have hOne : ∀ t, l t = 1 → 1 ≤ offsetZ (S.mult : ℤ) (l t) (pZ t) := by
    intro t ht
    have ht1 : Paper28Section2.levelOf S (p t) = 1 := by
      dsimp only [l] at ht
      exact_mod_cast ht
    have hprim : p t ∈ S.primitives := ((S.mem_Pleft).mp (hp t).1).1
    have hx1 : p t ∈ S.Xlevel 1 := (S.mem_Xlevel).mpr
      ⟨Paper9.primitive_mem_apery_of_ne_mult hprim (hp t).2,
        (Paper28Section2.inLevel_iff_levelOf S 1 (p t)).mpr ht1⟩
    have hshift := Paper9.shiftCoord_ge_one_of_Xlevel_one hx1
    simpa [offsetZ, Paper9.shiftCoord, l, pZ, ht1] using hshift
  have hmain := lem_offsetlevel_of_ge hm hrho hr l pZ hlev hpos hOne t₀ ht₀
  have hcast : levelZ (S.mult : ℤ) (S.rho : ℤ) (∑ t, pZ t) =
      (Paper28Section2.levelOf S (∑ t, p t) : ℤ) := by
    unfold levelZ Paper28Section2.levelOf
    rw [Int.natCast_ediv]
    push_cast
    rfl
  rw [← hcast]
  exact hmain

/-- **Paper 15, `lem:freezing`.**  Every decomposable Apéry element at level
`ℓ` has a representation by at least two left primitives other than the
multiplicity, all of whose levels are strictly below `ℓ`. -/
theorem lem_freezing {S : NS} {x : ℕ} {ℓ : ℕ} (hℓq : ℓ ≤ S.q - 1)
    (hx : x ∈ S.Xlevel ℓ) (hxD : x ∈ Paper7.Dset S) :
    ∃ ms : Multiset ℕ,
      (∀ p ∈ ms, p ∈ S.Pleft ∧ p ≠ S.mult) ∧ 2 ≤ ms.card ∧ ms.sum = x ∧
      ∀ p ∈ ms, Paper28Section2.levelOf S p < ℓ := by
  classical
  obtain ⟨ms, hms, hmcard, hmsum⟩ :=
    Paper9.exists_left_primitive_multiset (Paper9.Xlevel_subset_apery hx) hxD
  refine ⟨ms, hms, hmcard, hmsum, ?_⟩
  have hlist : ∀ p ∈ ms.toList, Paper28Section2.levelOf S p < ℓ := by
    rw [List.forall_mem_iff_get]
    intro i
    by_contra hnot
    have hge : (ℓ : ℤ) ≤ Paper28Section2.levelOf S (ms.toList.get i) := by
      exact_mod_cast (Nat.le_of_not_gt hnot)
    have hp : ∀ t : Fin ms.toList.length,
        ms.toList.get t ∈ S.Pleft ∧ ms.toList.get t ≠ S.mult := by
      intro t
      exact hms _ (Multiset.mem_toList.mp (List.get_mem _ _))
    have hsum := lem_offsetlevel_of_ge_NS (S := S) (ℓ := (ℓ : ℤ))
      (by simpa [Multiset.length_toList] using hmcard) _ hp i hge
    have hgetsum : (∑ t : Fin ms.toList.length, ms.toList.get t) = x := by
      change (∑ t : Fin ms.toList.length, ms.toList[(t : ℕ)]) = x
      rw [Fin.sum_univ_getElem, Multiset.sum_toList, hmsum]
    rw [hgetsum] at hsum
    have hxlev : Paper28Section2.levelOf S x = ℓ :=
      Paper28Section2.levelOf_eq_of_inLevel S ((S.mem_Xlevel).mp hx).2
    rw [hxlev] at hsum
    exact (lt_irrefl (ℓ : ℤ)) (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self ℓ) hsum)
  intro p hp
  exact hlist p (Multiset.mem_toList.mpr hp)

/-- The primitive part of a non-multiplicity level-one left primitive has
positive shifted offset, as required by the offset lemmas. -/
lemma primitive_levelOne_offset {S : NS} {p : ℕ}
    (hp : p ∈ S.Pleft) (hpm : p ≠ S.mult)
    (hlev : Paper28Section2.levelOf S p = 1) :
    1 ≤ offsetZ (S.mult : ℤ) 1 (p : ℤ) := by
  have hprim : p ∈ S.primitives := ((S.mem_Pleft).mp hp).1
  have hx1 : p ∈ S.Xlevel 1 := (S.mem_Xlevel).mpr
    ⟨Paper9.primitive_mem_apery_of_ne_mult hprim hpm,
      (Paper28Section2.inLevel_iff_levelOf S 1 p).mpr hlev⟩
  simpa [offsetZ, Paper9.shiftCoord] using Paper9.shiftCoord_ge_one_of_Xlevel_one hx1

/-- **Paper 15, `cor:freezing`, primitive part.**  A left primitive other
than `m` is Apéry at its own level. -/
theorem cor_freezing_primitive {S : NS} {b : ℕ}
    (hb : b ∈ S.Pleft) (hbm : b ≠ S.mult) :
    b ∈ S.Xlevel (Paper28Section2.levelOf S b) := by
  exact (S.mem_Xlevel).mpr
    ⟨Paper9.primitive_mem_apery_of_ne_mult ((S.mem_Pleft).mp hb).1 hbm,
      (Paper28Section2.inLevel_iff_levelOf S _ b).mpr rfl⟩

/-- Adding another positive left primitive to a level-`ℓ` primitive moves the
sum strictly above level `ℓ`. -/
theorem cor_freezing_add_level {S : NS} {b y : ℕ}
    (hb : b ∈ S.Pleft ∧ b ≠ S.mult) (hy : y ∈ S.Pleft ∧ y ≠ S.mult) :
    (Paper28Section2.levelOf S b : ℤ) + 1 ≤
      (Paper28Section2.levelOf S (b + y) : ℤ) := by
  let p : Fin 2 → ℕ := ![b, y]
  have hp : ∀ t, p t ∈ S.Pleft ∧ p t ≠ S.mult := by
    intro t
    fin_cases t <;> simp [p, hb, hy]
  have h := lem_offsetlevel_of_ge_NS (S := S)
    (ℓ := (Paper28Section2.levelOf S b : ℤ)) (r := 2) (by omega) p hp 0
    (by simp [p])
  simpa [p] using h

/-- Every multiple `k b`, `k ≥ 2`, of a level-`ℓ` left primitive lies strictly
above level `ℓ`. -/
theorem cor_freezing_multiple_level {S : NS} {b k : ℕ} (hk : 2 ≤ k)
    (hb : b ∈ S.Pleft ∧ b ≠ S.mult) :
    (Paper28Section2.levelOf S b : ℤ) + 1 ≤
      (Paper28Section2.levelOf S (k * b) : ℤ) := by
  let p : Fin k → ℕ := fun _ => b
  have hp : ∀ t, p t ∈ S.Pleft ∧ p t ≠ S.mult := by
    intro t
    exact hb
  let t₀ : Fin k := ⟨0, by omega⟩
  have h := lem_offsetlevel_of_ge_NS (S := S)
    (ℓ := (Paper28Section2.levelOf S b : ℤ)) (r := k) hk p hp t₀
    (by simp [p, t₀])
  simpa [p] using h

/-- **Paper 15, `cor:freezing`, decomposable-count part.**  The number of
nonprimitive Apéry elements at an interior level is exactly `αℓ-pℓ`; at the
top it is `αq`. -/
theorem cor_freezing_count (S : NS) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓq : ℓ ≤ S.q) :
    Paper9.eta S ℓ = (Paper9.decompAt S ℓ).card := by
  exact Paper9.eta_eq_card_decomp S hℓ2 hℓq

/-- Level one has no decomposable Apéry elements, completing the `ℓ = 1`
boundary of `cor:freezing`. -/
theorem cor_freezing_count_one (S : NS) (hq : 2 ≤ S.q) :
    Paper9.eta S 1 = (Paper9.decompAt S 1).card := by
  have hempty : Paper9.decompAt S 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxnotprim⟩
    have hxap := Paper9.Xlevel_subset_apery hxX
    have hxS := Paper9.Xlevel_subset_S hxX
    have hxpos := Paper9.Xlevel_pos_of_one_le (by omega : 1 ≤ 1) hxX
    have hxD : x ∈ Paper7.Dset S :=
      (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mpr
        (fun hp => hxnotprim ((S.mem_primitives).mpr hp))
    obtain ⟨ms, hms, hmcard, -, hlevels⟩ :=
      lem_freezing (S := S) (x := x) (ℓ := 1) (by omega) hxX hxD
    obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < ms.card)
    have hlo := (Paper9.Pleft_mem_Plevel_levelOf (hms p hp).1).1
    have hhi := hlevels p hp
    omega
  rw [hempty]
  unfold Paper9.eta
  rw [if_neg (by omega : 1 ≠ S.q)]
  have ha := Paper9.p_one_eq_alpha_one_add_one S hq
  simp only [Finset.card_empty]
  omega

end Freezing
end Paper15
end NumericalSemigroup
