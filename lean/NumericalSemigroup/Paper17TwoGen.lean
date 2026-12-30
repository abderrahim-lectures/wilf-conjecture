import NumericalSemigroup.Paper17Cone
import NumericalSemigroup.Paper16TwoGen

/-!
# Paper 17, `thm:twogen`: two-generated semigroups

For coprime `2 ≤ a < b`, the completed semigroup `⟨a,b⟩ ∪ [ab,∞)` has
primitive set `{a,b}`, Apéry set `{i b : 0 ≤ i < a}`, and factorization order
`ord(j b + k a) = j + k` for `0 ≤ j < a`.  Hence multiplication by `x_a` is
injective on every graded piece of the tangent cone (`IsCMTangent`), and
`W = W₀ = 0`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Counting primitive summands in a two-generated semigroup -/

/-- A list whose entries are `a` or `b` has sum `count a * a + count b * b`. -/
lemma list_sum_eq_counts {a b : ℕ} (hab : a < b) (l : List ℕ)
    (h : ∀ z ∈ l, z = a ∨ z = b) :
    l.sum = l.count a * a + l.count b * b := by
  induction l with
  | nil => simp
  | cons z t ih =>
      have hz := h z (by simp)
      have ht : ∀ u ∈ t, u = a ∨ u = b := fun u hu => h u (by simp [hu])
      have ih' := ih ht
      rcases hz with rfl | rfl
      · simp only [List.sum_cons, List.count_cons_self, List.count_cons_of_ne (ne_of_lt hab),
          ih']
        ring
      · simp only [List.sum_cons, List.count_cons_of_ne (Ne.symm (ne_of_lt hab)),
          List.count_cons_self, ih']
        ring

/-- A list all of whose entries are `a` or `b` has length `count a + count b`. -/
lemma list_length_eq_counts {a b : ℕ} (hab : a < b) (l : List ℕ)
    (h : ∀ z ∈ l, z = a ∨ z = b) :
    l.length = l.count a + l.count b := by
  induction l with
  | nil => simp
  | cons z t ih =>
      have hz := h z (by simp)
      have ht : ∀ u ∈ t, u = a ∨ u = b := fun u hu => h u (by simp [hu])
      have ih' := ih ht
      rcases hz with rfl | rfl
      · simp only [List.length_cons, List.count_cons_self, List.count_cons_of_ne (ne_of_lt hab),
          ih']
        omega
      · simp only [List.length_cons, List.count_cons_of_ne (Ne.symm (ne_of_lt hab)),
          List.count_cons_self, ih']
        omega

/-! ## Primitives of the completed two-generated semigroup -/

section TwoGen

variable (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)

local notation "Sg" => (Paper16.twoGenNS a b ha hab hcop)

lemma twoGenNS_mult_eq : (Sg).mult = a := Paper16.twoGenNS_mult a b ha hab hcop

lemma twoGenNS_a_mem : a ∈ Sg := by
  rw [Paper16.mem_twoGenNS]
  left
  rw [Paper16.inMonoid_pair_iff]
  exact ⟨1, 0, by ring⟩

lemma twoGenNS_b_mem : b ∈ Sg := by
  rw [Paper16.mem_twoGenNS]
  left
  rw [Paper16.inMonoid_pair_iff]
  exact ⟨0, 1, by ring⟩

lemma twoGenNS_primitive_a : (Sg).IsPrimitive a := by
  refine ⟨twoGenNS_a_mem a b ha hab hcop, by omega, ?_⟩
  intro y z hy hz hyp hzp heq
  have hyge : a ≤ y := by
    have := (Sg).mult_le hy hyp
    rwa [twoGenNS_mult_eq a b ha hab hcop] at this
  have hzge : a ≤ z := by
    have := (Sg).mult_le hz hzp
    rwa [twoGenNS_mult_eq a b ha hab hcop] at this
  omega

lemma twoGenNS_primitive_b : (Sg).IsPrimitive b := by
  have hbpos : 0 < b := by omega
  have hab_gt_b : b < a * b := by nlinarith
  refine ⟨twoGenNS_b_mem a b ha hab hcop, hbpos, ?_⟩
  intro y z hy hz hyp hzp heq
  have hylt : y < a * b := by omega
  have hzlt : z < a * b := by omega
  have hy_mono : NumericalSemigroup.AperyCertificate.InMonoid [a, b] y := by
    rcases (Paper16.mem_twoGenNS a b ha hab hcop).mp hy with h | h
    · exact h
    · omega
  have hz_mono : NumericalSemigroup.AperyCertificate.InMonoid [a, b] z := by
    rcases (Paper16.mem_twoGenNS a b ha hab hcop).mp hz with h | h
    · exact h
    · omega
  rcases Paper16.inMonoid_pair_iff.mp hy_mono with ⟨y₁, y₂, hyrep⟩
  rcases Paper16.inMonoid_pair_iff.mp hz_mono with ⟨z₁, z₂, hzrep⟩
  -- y < b forces y₂ = 0, and similarly z₂ = 0
  have hy₂ : y₂ = 0 := by
    by_contra hne
    have hpos : 1 ≤ y₂ := Nat.pos_of_ne_zero hne
    have : b ≤ y₂ * b := by simpa using Nat.mul_le_mul_right b hpos
    have : y₂ * b ≤ y := by
      rw [← hyrep]
      exact Nat.le_add_left _ _
    omega
  have hz₂ : z₂ = 0 := by
    by_contra hne
    have hpos : 1 ≤ z₂ := Nat.pos_of_ne_zero hne
    have : b ≤ z₂ * b := by simpa using Nat.mul_le_mul_right b hpos
    have : z₂ * b ≤ z := by
      rw [← hzrep]
      exact Nat.le_add_left _ _
    omega
  have hy_eq : y = y₁ * a := by
    rw [← hyrep, hy₂, Nat.zero_mul, add_zero]
  have hz_eq : z = z₁ * a := by
    rw [← hzrep, hz₂, Nat.zero_mul, add_zero]
  have hb_eq : b = (y₁ + z₁) * a := by
    rw [heq, hy_eq, hz_eq, add_mul]
  have hdvd : a ∣ b := ⟨y₁ + z₁, by rw [Nat.mul_comm]; exact hb_eq⟩
  have hdvd_gcd : a ∣ Nat.gcd a b := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.gcd_eq_one] at hdvd_gcd
  have hale : a ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd_gcd
  omega

/-- Every primitive element of `Sg` is `a` or `b`. -/
lemma twoGenNS_primitive_eq {x : ℕ} (hx : (Sg).IsPrimitive x) : x = a ∨ x = b := by
  have hxS : x ∈ Sg := hx.1
  have hxpos : 0 < x := hx.2.1
  rcases exists_apery_add_mult Sg hxS with ⟨w, k, hw, hwk⟩
  rw [Paper16.twoGenNS_apery a b ha hab hcop] at hw
  rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  have hbpos : 0 < b := by omega
  have hapos : 0 < a := by omega
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_mul, add_zero] at hwk
    have hx_eq : x = i * b := hwk.symm
    subst hx_eq
    by_cases hi0 : i = 0
    · subst hi0; simp at hxpos
    · have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      by_cases hi1 : i = 1
      · subst hi1; right; simp
      · have hi2 : 2 ≤ i := by omega
        -- x = b + (i-1)*b is a decomposition
        have hmul : (i - 1) * b ∈ Sg := by
          have := (Sg).mul_mult_mem (i - 1)
          rw [twoGenNS_mult_eq a b ha hab hcop] at this
          -- (i-1)*a ∈ Sg, not (i-1)*b; use b in monoid
          rw [Paper16.mem_twoGenNS]
          left
          rw [Paper16.inMonoid_pair_iff]
          exact ⟨0, i - 1, by ring⟩
        have hdecomp : i * b = b + (i - 1) * b := by
          have hi : i = (i - 1) + 1 := by omega
          calc i * b = ((i - 1) + 1) * b := congrArg (fun t => t * b) hi
            _ = (i - 1) * b + b := by rw [add_mul, one_mul]
            _ = b + (i - 1) * b := by rw [add_comm]
        exact False.elim ((hx.2.2 b ((i - 1) * b)
          (twoGenNS_b_mem a b ha hab hcop) hmul hbpos
          (by
            have : 1 ≤ i - 1 := by omega
            have : 0 < (i - 1) * b := Nat.mul_pos (by omega) hbpos
            exact this) hdecomp).elim)
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hw0 : i * b = 0
    · have hi0 : i = 0 := by
        by_contra hne
        have := Nat.mul_pos (Nat.pos_of_ne_zero hne) hbpos
        omega
      subst hi0
      simp at hw0
      -- w = 0, so x = k*a
      have hxk : x = k * a := by
        rw [← hwk]; simp
      subst hxk
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have hk2 : 2 ≤ k := by omega
        have hsub : (k - 1) * a ∈ Sg := by
          have := (Sg).mul_mult_mem (k - 1)
          rwa [twoGenNS_mult_eq a b ha hab hcop] at this
        have hdecomp : k * a = a + (k - 1) * a := by
          have hk : k = (k - 1) + 1 := by omega
          calc k * a = ((k - 1) + 1) * a := congrArg (fun t => t * a) hk
            _ = (k - 1) * a + a := by rw [add_mul, one_mul]
            _ = a + (k - 1) * a := by rw [add_comm]
        exact False.elim ((hx.2.2 a ((k - 1) * a)
          (twoGenNS_a_mem a b ha hab hcop) hsub hapos
          (Nat.mul_pos (by omega) hapos) hdecomp).elim)
    · -- w = i*b > 0; x = a + (w + (k-1)*a)
      have hsub_mem : i * b + (k - 1) * a ∈ Sg := by
        have h1 : i * b ∈ Sg := by
          rw [Paper16.mem_twoGenNS]
          left
          rw [Paper16.inMonoid_pair_iff]
          exact ⟨0, i, by ring⟩
        have h2 : (k - 1) * a ∈ Sg := by
          have := (Sg).mul_mult_mem (k - 1)
          rwa [twoGenNS_mult_eq a b ha hab hcop] at this
        exact (Sg).add_mem h1 h2
      have hpos_sub : 0 < i * b + (k - 1) * a := by
        have hb0 : 0 < i * b := Nat.pos_of_ne_zero hw0
        omega
      have hdecomp : x = a + (i * b + (k - 1) * a) := by
        have hwk' : i * b + k * a = x := by
          have := hwk
          rwa [twoGenNS_mult_eq a b ha hab hcop] at this
        have hk : k * a = a + (k - 1) * a := by
          have hk' : k = (k - 1) + 1 := by omega
          calc k * a = ((k - 1) + 1) * a := congrArg (fun t => t * a) hk'
            _ = (k - 1) * a + a := by rw [add_mul, one_mul]
            _ = a + (k - 1) * a := by rw [add_comm]
        rw [← hwk', hk]
        ring
      exact False.elim ((hx.2.2 a (i * b + (k - 1) * a)
        (twoGenNS_a_mem a b ha hab hcop) hsub_mem hapos hpos_sub hdecomp).elim)

lemma twoGenNS_primitives_eq : (Sg).primitives = {a, b} := by
  ext x
  constructor
  · intro hx
    rcases twoGenNS_primitive_eq a b ha hab hcop (((Sg).mem_primitives).mp hx) with rfl | rfl <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h]; exact ((Sg).mem_primitives).mpr (twoGenNS_primitive_a a b ha hab hcop)
    · rw [h]; exact ((Sg).mem_primitives).mpr (twoGenNS_primitive_b a b ha hab hcop)

/-! ## Factorization order in the two-generated semigroup -/

/-- If `x' b + y' a = x b + y a`, `0 ≤ x < a` and `a < b`, then
`x' + y' ≤ x + y`. -/
lemma count_length_le_of_eq {a b x y x' y' : ℕ} (hab : a < b) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hxa : x < a)
    (heq : x' * b + y' * a = x * b + y * a) :
    x' + y' ≤ x + y := by
  have hZ : (x' : ℤ) * (b : ℤ) + (y' : ℤ) * (a : ℤ) =
      (x : ℤ) * (b : ℤ) + (y : ℤ) * (a : ℤ) := by exact_mod_cast heq
  by_cases hxx : x ≤ x'
  · -- y' ≤ y
    have hy'le : y' ≤ y := by
      by_contra h
      have hygt : y < y' := Nat.lt_of_not_le h
      have hxb : (x : ℤ) * (b : ℤ) ≤ (x' : ℤ) * (b : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right b hxx
      have hya : (y : ℤ) * (a : ℤ) < (y' : ℤ) * (a : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hygt ha
      linarith
    have hx'Z : (x' : ℤ) = (x : ℤ) + ((x' - x : ℕ) : ℤ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hxx]
    have hy'Z : (y : ℤ) = (y' : ℤ) + ((y - y' : ℕ) : ℤ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hy'le]
    rw [hx'Z, hy'Z] at hZ
    have hdiffZ : ((x' - x : ℕ) : ℤ) * (b : ℤ) =
        ((y - y' : ℕ) : ℤ) * (a : ℤ) := by linarith
    have hdiff : (x' - x) * b = (y - y') * a := by exact_mod_cast hdiffZ
    have hdvd : a ∣ (x' - x) * b := by
      refine ⟨y - y', ?_⟩
      rw [Nat.mul_comm a (y - y')]
      exact hdiff
    have hdvdx : a ∣ x' - x := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    rcases hdvdx with ⟨t, ht⟩
    have hty : y - y' = t * b := by
      have hdiff' : (a * t) * b = (y - y') * a := by rw [← ht]; exact hdiff
      have h1 : a * (t * b) = a * (y - y') := by
        rw [Nat.mul_assoc] at hdiff'
        rw [hdiff', Nat.mul_comm (y - y') a]
      exact (Nat.mul_left_cancel ha h1).symm
    have hx'eq : x' = x + t * a := by
      have : x' = x + (x' - x) := by omega
      rw [this, ht, Nat.mul_comm a t]
    have hyeq : y = y' + t * b := by omega
    have hmul : t * a ≤ t * b := Nat.mul_le_mul_left t (le_of_lt hab)
    omega
  · -- x' < x: impossible because `a` divides `x - x'`
    exfalso
    have hxgt : x' < x := Nat.lt_of_not_le hxx
    have hygt : y < y' := by
      by_contra h
      have hy'le : y' ≤ y := Nat.le_of_not_lt h
      have hxb : (x' : ℤ) * (b : ℤ) < (x : ℤ) * (b : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hxgt hb
      have hya : (y' : ℤ) * (a : ℤ) ≤ (y : ℤ) * (a : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_right a hy'le
      linarith
    have hxZ : (x : ℤ) = (x' : ℤ) + ((x - x' : ℕ) : ℤ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hxgt)]
    have hyZ : (y' : ℤ) = (y : ℤ) + ((y' - y : ℕ) : ℤ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hygt)]
    rw [hxZ, hyZ] at hZ
    have hdiffZ : ((x - x' : ℕ) : ℤ) * (b : ℤ) =
        ((y' - y : ℕ) : ℤ) * (a : ℤ) := by linarith
    have hdiff : (x - x') * b = (y' - y) * a := by exact_mod_cast hdiffZ
    have hdvd : a ∣ (x - x') * b := by
      refine ⟨y' - y, ?_⟩
      rw [Nat.mul_comm a (y' - y)]
      exact hdiff
    have hdvdx : a ∣ x - x' := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    have hpos : 0 < x - x' := by omega
    have hle := Nat.le_of_dvd hpos hdvdx
    omega

/-- `ord(j b + k a) = j + k` for `0 ≤ j < a`. -/
lemma twoGenNS_ord (hx : 0 < a) {x y : ℕ} (hxa : x < a) :
    ord Sg (x * b + y * a) = x + y := by
  classical
  have hbpos : 0 < b := by omega
  have hapos : 0 < a := hx
  have hmem : x * b + y * a ∈ Sg := by
    rw [Paper16.mem_twoGenNS]
    left
    rw [Paper16.inMonoid_pair_iff]
    exact ⟨y, x, by ring⟩
  -- lower bound from the canonical factorization
  have hfac : Factorizes Sg (x * b + y * a)
      (List.replicate x b ++ List.replicate y a) := by
    constructor
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · have hz_eq : z = b := List.eq_of_mem_replicate hz
        have hzprim : z ∈ (Sg).primitives := by
          rw [twoGenNS_primitives_eq a b ha hab hcop, hz_eq]; simp
        exact ((Sg).mem_primitives).mp hzprim
      · have hz_eq : z = a := List.eq_of_mem_replicate hz
        have hzprim : z ∈ (Sg).primitives := by
          rw [twoGenNS_primitives_eq a b ha hab hcop, hz_eq]; simp
        exact ((Sg).mem_primitives).mp hzprim
    · rw [List.sum_append, List.sum_replicate, List.sum_replicate]
      simp [Nat.mul_comm]
  have hge : x + y ≤ ord Sg (x * b + y * a) := by
    have := length_le_ord Sg hfac
    simpa using this
  -- upper bound for an arbitrary primitive factorization
  have hupper : ∀ l : List ℕ, Factorizes Sg (x * b + y * a) l → l.length ≤ x + y := by
    intro l hl
    let x' := l.count b
    let y' := l.count a
    have hall : ∀ z ∈ l, z = a ∨ z = b := by
      intro z hz
      have hprim := hl.1 z hz
      have hzS := ((Sg).mem_primitives).mp (by
        -- z is primitive by hl
        exact ((Sg).mem_primitives).mpr hprim)
      exact twoGenNS_primitive_eq a b ha hab hcop hprim
    have hlen : l.length = x' + y' := by
      have := list_length_eq_counts hab l hall
      omega
    have hsum : x' * b + y' * a = x * b + y * a := by
      have h := list_sum_eq_counts hab l hall
      rw [hl.2] at h
      rw [show x' * b + y' * a = l.count b * b + l.count a * a from rfl]
      rw [add_comm (l.count b * b)]
      exact h.symm
    -- arithmetic core: show x' + y' ≤ x + y from the equation and x < a
    have hle : x' + y' ≤ x + y :=
      count_length_le_of_eq hab hapos hbpos hcop hxa hsum
    rw [hlen]
    exact hle
  -- derive ord ≤ x + y
  by_cases hord0 : ord Sg (x * b + y * a) = 0
  · omega
  · have hpos : 0 < ord Sg (x * b + y * a) := Nat.pos_of_ne_zero hord0
    rcases ord_eq_max_factorization Sg hmem with ⟨l, hl_len, hl_fac⟩
    have := hupper l hl_fac
    omega

/-! ## The invariants and `W₀ = W = 0` -/

lemma twoGenNS_frob : (Sg).frob = (a - 1) * b - a := by
  -- compute the maximum of the Apéry set
  have hap : (Sg).apery = (Finset.range a).image (fun i => i * b) :=
    Paper16.twoGenNS_apery a b ha hab hcop
  have hmax : (Sg).apery.max' (Sg).apery_nonempty = (a - 1) * b := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rw [hap] at hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hbpos : 0 < b := by omega
      exact Nat.mul_le_mul_right b (by omega)
    · apply Finset.le_max'
      rw [hap]
      exact Finset.mem_image.mpr ⟨a - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hmaxraw := (Sg).apery_max
  have hm := twoGenNS_mult_eq a b ha hab hcop
  rw [hm] at hmaxraw
  have hfa : (Sg).frob + a = (a - 1) * b := hmaxraw.symm.trans hmax
  omega

lemma twoGenNS_conductor : (Sg).conductor = (a - 1) * (b - 1) := by
  have hf := twoGenNS_frob a b ha hab hcop
  unfold NS.conductor
  have hbpos : 0 < b := by omega
  have h : (a - 1) * b - a + 1 = (a - 1) * (b - 1) := by
    set x := (a - 1) * b
    set d := (a - 1) * (b - 1)
    have h1 : x = d + (a - 1) := by
      have hb' : b = (b - 1) + 1 := by omega
      calc (a - 1) * b = (a - 1) * ((b - 1) + 1) :=
            congrArg (fun t => (a - 1) * t) hb'
        _ = (a - 1) * (b - 1) + (a - 1) * 1 := by rw [Nat.mul_add]
        _ = d + (a - 1) := by rw [Nat.mul_one]
    have hx1 : x + 1 = d + a := by omega
    have hdpos : 1 ≤ d := by
      have ha1 : 1 ≤ a - 1 := by omega
      have hb1 : 2 ≤ b - 1 := by omega
      have hdge : 2 ≤ (a - 1) * (b - 1) := by
        simpa using Nat.mul_le_mul ha1 hb1
      omega
    have hxa : a ≤ x := by omega
    show x - a + 1 = d
    calc x - a + 1 = x + 1 - a := (Nat.sub_add_comm hxa).symm
      _ = d := Nat.sub_eq_of_eq_add hx1
  rw [hf, h]

lemma twoGenNS_genus : 2 * (Sg).genus = (a - 1) * (b - 1) := by
  have h := mult_genus_eq_sum_apery_sub Sg
  have hm := twoGenNS_mult_eq a b ha hab hcop
  let A := (Finset.range a).image (fun i => i * b)
  have hA : (Sg).apery = A := Paper16.twoGenNS_apery a b ha hab hcop
  have hsum : (∑ w ∈ (Sg).apery, w) = (∑ i ∈ Finset.range a, i) * b := by
    rw [hA, Finset.sum_image]
    · rw [Finset.sum_mul]
    · intro x hx y hy hxy
      have hbpos : 0 < b := by omega
      exact Nat.mul_right_cancel hbpos hxy
  have hrange : (∑ i ∈ Finset.range a, i) = a * (a - 1) / 2 := Finset.sum_range_id a
  rw [hm, hsum, hrange] at h
  -- h : a * genus = (a*(a-1)/2)*b - a*(a-1)/2
  -- multiply by 2 and cancel a
  have h2 : 2 * (a * (Sg).genus) = a * ((a - 1) * (b - 1)) := by
    -- use Nat arithmetic with division
    have hae : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
      have hpos : 0 < a := by omega
      have hprod : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
        have := Nat.div_add_mod (a * (a - 1)) 2
        have heven : (a * (a - 1)) % 2 = 0 := by
          have := Nat.even_mul_pred_self a
          exact Nat.even_iff.mp this
        rw [heven, add_zero] at this
        simpa [Nat.mul_comm] using this
      exact hprod
    have h2eq : 2 * (a * (Sg).genus) + 2 * (a * (a - 1) / 2) = 2 * ((a * (a - 1) / 2) * b) := by
      have := congrArg (fun t => 2 * t) h
      -- h has nat subtraction: a*genus = term - q; so a*genus + q = term
      have hqle : a * (a - 1) / 2 ≤ (a * (a - 1) / 2) * b := by
        have hbge : 1 ≤ b := by omega
        simpa using Nat.mul_le_mul_left (a * (a - 1) / 2) hbge
      have hadd : a * (Sg).genus + a * (a - 1) / 2 = (a * (a - 1) / 2) * b := by omega
      have := congrArg (fun t => 2 * t) hadd
      omega
    rw [hae] at h2eq
    -- h2eq : 2*(a*genus) + a*(a-1) = 2*(q*b)
    have hrhs : 2 * ((a * (a - 1) / 2) * b) = (a * (a - 1)) * b := by
      rw [← Nat.mul_assoc, hae]
    rw [hrhs] at h2eq
    have hexp : (a * (a - 1)) * b = a * ((a - 1) * b) := by ring
    rw [hexp] at h2eq
    have hbcon : (a - 1) * b = (a - 1) * (b - 1) + (a - 1) := by
      have hb' : b = (b - 1) + 1 := by omega
      calc (a - 1) * b = (a - 1) * ((b - 1) + 1) :=
            congrArg (fun t => (a - 1) * t) hb'
        _ = (a - 1) * (b - 1) + (a - 1) * 1 := by rw [Nat.mul_add]
        _ = (a - 1) * (b - 1) + (a - 1) := by rw [Nat.mul_one]
    rw [hbcon, Nat.mul_add] at h2eq
    exact Nat.add_right_cancel h2eq
  have hcancel : 2 * (Sg).genus = (a - 1) * (b - 1) := by
    have hapos : 0 < a := by omega
    have h2' : a * (2 * (Sg).genus) = a * ((a - 1) * (b - 1)) := by
      rw [Nat.mul_left_comm]
      exact h2
    exact Nat.mul_left_cancel hapos h2'
  exact hcancel

lemma twoGenNS_L_card : 2 * (Sg).L.card = (Sg).conductor := by
  have hg := twoGenNS_genus a b ha hab hcop
  have hc := twoGenNS_conductor a b ha hab hcop
  have hgL : (Sg).L.card = (Sg).conductor - (Sg).genus := by
    unfold NS.genus
    -- c - g = |L|: gaps are < c except? S.gapsFinset = [0,c)\S; all gaps < c since all >=c in S
    classical
    have hsub : (Sg).gapsFinset ⊆ Finset.range (Sg).conductor := by
      intro x hx
      rw [(Sg).mem_gapsFinset] at hx
      rw [Finset.mem_range]
      by_contra hge
      exact hx ((Sg).mem_of_conductor_le (Nat.le_of_not_gt hge))
    have hcardrange : (Finset.range (Sg).conductor).card = (Sg).conductor := Finset.card_range _
    have hdisj : Disjoint (Sg).gapsFinset (Sg).L := by
      rw [Finset.disjoint_left]
      intro x hgx hLx
      rw [(Sg).mem_gapsFinset] at hgx
      exact hgx ((Sg).mem_L.mp hLx).1
    have hunion : (Sg).gapsFinset ∪ (Sg).L = Finset.range (Sg).conductor := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hsub h
        · exact Finset.mem_range.mpr ((Sg).mem_L.mp h).2
      · intro hx
        rw [Finset.mem_range] at hx
        rcases em (x ∈ Sg) with hmem | hnot
        · exact Finset.mem_union_right _ ((Sg).mem_L.mpr ⟨hmem, hx⟩)
        · exact Finset.mem_union_left _ ((Sg).mem_gapsFinset.mpr hnot)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcardrange] at hcard
    omega
  omega

lemma twoGenNS_W_zero : (Sg).W = 0 := by
  have hL := twoGenNS_L_card a b ha hab hcop
  have hc := twoGenNS_conductor a b ha hab hcop
  have he : (Sg).embeddingDim = 2 := Paper16.twoGenNS_embeddingDim a b ha hab hcop
  rw [W_eq, he]
  -- 2 * |L| - c = 0
  have h2 : (2 : ℤ) * ((Sg).L.card : ℤ) = ((Sg).conductor : ℤ) := by exact_mod_cast hL
  change (2 : ℤ) * ((Sg).L.card : ℤ) - ((Sg).conductor : ℤ) = 0
  rw [h2]
  ring

lemma twoGenNS_W0_zero : (Sg).W0 = 0 := by
  have hW := twoGenNS_W_zero a b ha hab hcop
  have hL := twoGenNS_L_card a b ha hab hcop
  have hpadd := (Sg).embeddingDim_eq_Pleft_add_pq
  have he : (Sg).embeddingDim = 2 := Paper16.twoGenNS_embeddingDim a b ha hab hcop
  rw [W0_eq]
  by_cases ha2 : a = 2
  · -- q = c/2 and |L| = q; then n + p_q = e = 2
    have hm := twoGenNS_mult_eq a b ha hab hcop
    have hc := twoGenNS_conductor a b ha hab hcop
    have hbodd : Odd b := by
      have hcop2 : Nat.Coprime 2 b := by simpa [ha2] using hcop
      exact Nat.coprime_two_left.mp hcop2
    rcases hbodd with ⟨t, ht⟩
    have hb : b = 2 * t + 1 := ht
    have hc2 : (Sg).conductor = 2 * t := by
      rw [hc]
      have hsubst : a = 2 := ha2
      rw [hsubst]
      have hb' : b - 1 = 2 * t := by omega
      rw [hb']
      omega
    have hm2 : (Sg).mult = 2 := hm.trans ha2
    have hqeq : (Sg).q = ((Sg).conductor + 2 - 1) / 2 := by
      unfold NS.q
      rw [hm2]
    have hdiv : ((Sg).conductor + 2 - 1) / 2 = t := by
      have h1 : (Sg).conductor + 2 - 1 = 2 * t + 1 := by omega
      rw [h1]
      have hdm := Nat.div_add_mod (2 * t + 1) 2
      have hmod : (2 * t + 1) % 2 = 1 := by omega
      rw [hmod] at hdm
      omega
    have hqt : (Sg).q = t := by rw [hqeq, hdiv]
    have hq2 : 2 * (Sg).q = (Sg).conductor := by rw [hqt, hc2]
    have hLq : (Sg).L.card = (Sg).q := by
      have : 2 * (Sg).L.card = 2 * (Sg).q := by rw [hL, hq2]
      omega
    -- W0 = n|L| - c + q p_q = q(n+p_q) - c = 2q - c = 0
    have hnq : ((Sg).Pleft.card : ℤ) + ((Sg).p (Sg).q : ℤ) = 2 := by
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hpadd
      rw [he] at hcast
      exact hcast.symm
    have hLZ : ((Sg).L.card : ℤ) = ((Sg).q : ℤ) := by exact_mod_cast hLq
    have hqZ : (2 : ℤ) * ((Sg).q : ℤ) = ((Sg).conductor : ℤ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hq2
      exact hcast
    rw [hLZ]
    have hpqZ : ((Sg).Pleft.card : ℤ) + ((Sg).p (Sg).q : ℤ) = 2 := hnq
    have hsumZ : ((Sg).Pleft.card : ℤ) * ((Sg).q : ℤ) +
        ((Sg).p (Sg).q : ℤ) * ((Sg).q : ℤ) = ((Sg).conductor : ℤ) := by
      calc ((Sg).Pleft.card : ℤ) * ((Sg).q : ℤ) +
            ((Sg).p (Sg).q : ℤ) * ((Sg).q : ℤ)
          = (((Sg).Pleft.card : ℤ) + ((Sg).p (Sg).q : ℤ)) * ((Sg).q : ℤ) :=
              (add_mul _ _ _).symm
        _ = (2 : ℤ) * ((Sg).q : ℤ) := by rw [hpqZ]
        _ = ((Sg).conductor : ℤ) := hqZ
    have hcomm : ((Sg).q : ℤ) * ((Sg).p (Sg).q : ℤ) =
        ((Sg).p (Sg).q : ℤ) * ((Sg).q : ℤ) := mul_comm _ _
    linarith [hsumZ, hcomm]
  · -- a ≥ 3: p_q = 0
    have ha3 : 3 ≤ a := by omega
    have hpq : (Sg).p (Sg).q = 0 := by
      -- no primitive (a or b) lies in [c, c+a)
      have hprims := twoGenNS_primitives_eq a b ha hab hcop
      have hc := twoGenNS_conductor a b ha hab hcop
      have hbpos : 0 < b := by omega
      rw [NS.p, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨x, hx⟩
      rw [(Sg).mem_Plevel] at hx
      have hxprim : x ∈ (Sg).primitives := hx.2.2
      rw [hprims] at hxprim
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxprim
      have hlev := ((Sg).inLevel_q_iff).1 hx.2.1
      rcases hxprim with hxa | hxb
      · have hca : (Sg).conductor > a := by
          rw [hc]
          have hb1 : 4 ≤ b := by omega
          have h1 : 2 * (b - 1) ≤ (a - 1) * (b - 1) :=
            Nat.mul_le_mul_right (b - 1) (by omega : 2 ≤ a - 1)
          have h2 : a ≤ b - 1 := by omega
          omega
        omega
      · have hcb : (Sg).conductor > b := by
          rw [hc]
          have ha1 : 2 ≤ a - 1 := by omega
          have hb1 : 4 ≤ b := by omega
          have : 2 * (b - 1) ≤ (a - 1) * (b - 1) :=
            Nat.mul_le_mul_right (b - 1) ha1
          omega
        omega
    have hP : (Sg).Pleft.card = 2 := by
      have := hpadd
      rw [he, hpq] at this
      omega
    rw [hpq, hP]
    have hLZ : ((Sg).L.card : ℤ) * 2 = ((Sg).conductor : ℤ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hL
      push_cast at hcast
      linarith
    have h2L : (2 : ℤ) * ((Sg).L.card : ℤ) = ((Sg).conductor : ℤ) := by linarith
    change (2 : ℤ) * ((Sg).L.card : ℤ) - ((Sg).conductor : ℤ) +
      ((Sg).q : ℤ) * 0 = 0
    rw [h2L]
    ring

/-- **`thm:twogen`**: a two-generated numerical semigroup has a
Cohen--Macaulay tangent cone and `W₀(S) = W(S) = 0`. -/
theorem thm_twogen (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    IsCMTangent (Paper16.twoGenNS a b ha hab hcop) ∧
      (Paper16.twoGenNS a b ha hab hcop).W0 = 0 ∧
      (Paper16.twoGenNS a b ha hab hcop).W = 0 := by
  have hapos : 0 < a := by omega
  constructor
  · rw [thm_cmcriterion]
    intro w hw k
    rw [Paper16.twoGenNS_apery a b ha hab hcop] at hw
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [twoGenNS_mult_eq a b ha hab hcop]
    have h1 := twoGenNS_ord a b ha hab hcop hapos (x := i) (y := k) hi
    have h0 := twoGenNS_ord a b ha hab hcop hapos (x := i) (y := 0) hi
    have h0' : ord (Paper16.twoGenNS a b ha hab hcop) (i * b) = i := by
      simpa using h0
    rw [h1, h0']
  · exact ⟨twoGenNS_W0_zero a b ha hab hcop, twoGenNS_W_zero a b ha hab hcop⟩

end TwoGen

end

end Paper17
end NumericalSemigroup
