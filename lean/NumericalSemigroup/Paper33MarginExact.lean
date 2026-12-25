import NumericalSemigroup.Paper33Base

set_option linter.all false

/-!
# Paper 33 v4 — workstream `marg-exact`

This module formalizes the five labelled results of the `marg-exact`
workstream of Paper 33 v4 (`papers/wilf-etame-rit-n3.tex`):

* `lem_marginals`  — `lem:marginals`  (uniform marginal congruences)
* `lem_centroid`   — `lem:centroid`   (centroid obstruction)
* `lem_negpair`    — `lem:negpair`    (negative-pair exclusion)
* `prop_exact_box` — `prop:exact-mxBox` (exact matching number of a mxBox: `m - 2`)
* `prop_exact_simplex_vm`, `prop_exact_simplex_wild`,
  `prop_exact_simplex_limit`, bundled as `prop_exact_simplex` (and
  `prop_exact_simplex_margin_neg`) — `prop:exact-simplex` (exact matching
  number of the simplex in both parities, wildness for `D ≥ 3`, and the
  limit `vm / |V| → 1/4`).

Everything is proved unconditionally: there are no bridge `Prop` hypotheses,
no finite-enumeration substitutions, no unfinished proofs, no non-kernel evaluation and no
new axioms.  The base layer is `NumericalSemigroup.Paper33Base`.
-/

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

-- Counting lemma: for `q ∣ m`, each fibre of the reduction `ZMod m → ZMod q`
-- (the map `ZMod.castHom hq (ZMod q)`) has exactly `m / q` elements.
lemma card_zmod_cast_fiber {m q : ℕ} [NeZero m] [NeZero q] (hq : q ∣ m) (r : ZMod q) :
    (Finset.univ.filter (fun x : ZMod m =>
      ZMod.castHom hq (ZMod q) x = r)).card = m / q := by
  have hm : 0 < m := NeZero.pos m
  have hqpos : 0 < q := NeZero.pos q
  have hmul : m = q * (m / q) := (Nat.mul_div_cancel' hq).symm
  have hq1 : 1 ≤ m / q := by
    have hne : m / q ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hmul
      omega
    exact Nat.one_le_iff_ne_zero.mpr hne
  set B : Finset (ZMod m) :=
    (Finset.range (m / q)).image (fun k => ((r.val + q * k : ℕ) : ZMod m)) with hBdef
  have hBeq : Finset.univ.filter (fun x : ZMod m =>
      ZMod.castHom hq (ZMod q) x = r) = B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBdef, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro hx
      have hcast : ((x.val : ℕ) : ZMod q) = r := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hx
        exact hx
      have hmod : x.val % q = r.val := by
        have h1 := congrArg ZMod.val hcast
        rw [ZMod.val_natCast] at h1
        exact h1
      refine ⟨x.val / q, ?_, ?_⟩
      · have hxlt : x.val < m := ZMod.val_lt x
        have hxeq : x.val = q * (x.val / q) + r.val := by
          have := Nat.div_add_mod x.val q
          rw [hmod] at this
          omega
        have : q * (x.val / q) < q * (m / q) := by
          rw [← hmul]; omega
        exact Nat.lt_of_mul_lt_mul_left this
      · have hxeq : x.val = r.val + q * (x.val / q) := by
          have := Nat.div_add_mod x.val q
          rw [hmod] at this
          omega
        rw [← hxeq]
        exact ZMod.natCast_zmod_val x
    · rintro ⟨k, hk, rfl⟩
      have hlt : r.val + q * k < m := by
        have hk' : k ≤ m / q - 1 := by omega
        have h1 : q * k ≤ q * (m / q - 1) := Nat.mul_le_mul_left q hk'
        have h2 : q * (m / q - 1) + q = q * (m / q) := by
          have hh := Nat.mul_add q (m / q - 1) 1
          rw [Nat.sub_add_cancel hq1, Nat.mul_one] at hh
          exact hh.symm
        have hrv : r.val < q := ZMod.val_lt r
        omega
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      have hval : (((r.val + q * k : ℕ) : ZMod m)).val = r.val + q * k :=
        ZMod.val_natCast_of_lt hlt
      rw [hval]
      rw [Nat.cast_add, Nat.cast_mul]
      have hq0 : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
      rw [hq0, zero_mul, add_zero]
      exact ZMod.natCast_zmod_val r
  have hcard := congrArg Finset.card hBeq
  rw [hcard, hBdef]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hrv : r.val < q := ZMod.val_lt r
    have halt : r.val + q * a < m := by
      have ha' : a ≤ m / q - 1 := by omega
      have h1 : q * a ≤ q * (m / q - 1) := Nat.mul_le_mul_left q ha'
      have h2 : q * (m / q - 1) + q = q * (m / q) := by
        have hh := Nat.mul_add q (m / q - 1) 1
        rw [Nat.sub_add_cancel hq1, Nat.mul_one] at hh
        exact hh.symm
      omega
    have hblt : r.val + q * b < m := by
      have hb' : b ≤ m / q - 1 := by omega
      have h1 : q * b ≤ q * (m / q - 1) := Nat.mul_le_mul_left q hb'
      have h2 : q * (m / q - 1) + q = q * (m / q) := by
        have hh := Nat.mul_add q (m / q - 1) 1
        rw [Nat.sub_add_cancel hq1, Nat.mul_one] at hh
        exact hh.symm
      omega
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hab
    rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at hmod
    have : q * a = q * b := by omega
    exact Nat.mul_left_cancel hqpos this

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- The canonical embedding of `P3 = ℕ³` into `PtZ = ℤ³`, used to apply the
-- integer linear form `linZ` of the base layer to monomials.
def toZ : P3 → PtZ := fun u => (u.x, u.y, u.z)
-- The linear residue map `u ↦ a · u mod m` on `P3`, with integer coefficients `a`.
def linP (m : ℕ) (a : PtZ) (u : P3) : ZMod m := (linZ a (toZ u) : ZMod m)

-- Reduction of `linP m a u` modulo a divisor `q` of `m` equals the same
-- integer linear form evaluated modulo `q`.
lemma cast_linP {m q : ℕ} (hq : q ∣ m) (a : PtZ) (u : P3) :
    ZMod.castHom hq (ZMod q) (linP m a u) = (linZ a (toZ u) : ZMod q) := by
  unfold linP
  rw [ZMod.castHom_apply]
  exact ZMod.cast_intCast (R := ZMod q) hq (linZ a (toZ u))

-- A divset is nonempty (it contains the origin), hence has positive cardinality.
lemma metric_card_pos (X : Finset P3) (hX : IsDivset X) : 0 < X.card :=
  Finset.card_pos.mpr ⟨pzero, hX.1⟩

-- If `φ_a` is injective on a divset `X` with `|X| = m`, then `φ_a : X → ZMod m`
-- is a bijection: every residue modulo `m` is attained by a unique point of `X`.
lemma marginals_surj (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    ∀ y : ZMod m, ∃ u ∈ X, linP m a u = y := by
  have hm : 0 < m := by have := metric_card_pos X hX; omega
  haveI : NeZero m := ⟨hm.ne'⟩
  intro y
  -- bijectivity of X -> ZMod m
  let f : X → ZMod m := fun u => linP m a u.val
  have hf : Function.Injective f := by
    intro u v huv
    exact Subtype.ext (hinj (by simp) (by simp) huv)
  have hcard' : Fintype.card X = Fintype.card (ZMod m) := by
    rw [Fintype.card_coe, hcard, ZMod.card]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard'⟩
  obtain ⟨u, hu⟩ := hbij.2 y
  exact ⟨u.val, u.property, hu⟩

-- **Fiber count (clause 2 of `lem:marginals`).** For every divisor `q ∣ m`,
-- every residue mod `q` is attained by exactly `m / q` points of `X`.
lemma marginals_fiber (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    ∀ q : ℕ, q ∣ m → ∀ r : ZMod q,
      (X.filter (fun u => (linZ a (toZ u) : ZMod q) = r)).card = m / q := by
  have hm : 0 < m := by have := metric_card_pos X hX; omega
  intro q hq r
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hq hm
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero q := ⟨hqpos.ne'⟩
  let F : Finset P3 := X.filter (fun u => (linZ a (toZ u) : ZMod q) = r)
  let T : Finset (ZMod m) := Finset.univ.filter (fun x => ZMod.castHom hq (ZMod q) x = r)
  have hcardFT : F.card = T.card := by
    apply Finset.card_bij (fun u _ => linP m a u)
    · intro u hu
      have huX : u ∈ X := (Finset.mem_filter.mp hu).1
      have hP : (linZ a (toZ u) : ZMod q) = r := (Finset.mem_filter.mp hu).2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cast_linP hq]
      exact hP
    · intro u hu v hv huv
      exact hinj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 huv
    · intro x hx
      have hQ : ZMod.castHom hq (ZMod q) x = r := (Finset.mem_filter.mp hx).2
      obtain ⟨u, huX, hu⟩ := marginals_surj X hX m hcard a hinj x
      refine ⟨u, ?_, hu⟩
      simp only [F, Finset.mem_filter]
      refine ⟨huX, ?_⟩
      rw [← cast_linP hq, hu]
      exact hQ
  rw [hcardFT]
  exact card_zmod_cast_fiber hq r

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- Change of variables: a sum over `ZMod q` is the sum over `0, ..., q-1`
-- of the corresponding natural residues.
lemma sum_zmod_eq_sum_range {q : ℕ} [NeZero q] {R : Type*} [AddCommMonoid R]
    (f : ZMod q → R) :
    ∑ r : ZMod q, f r = ∑ i ∈ Finset.range q, f (i : ZMod q) := by
  symm
  refine Finset.sum_bij (s := Finset.range q) (t := Finset.univ)
    (f := fun i => f (i : ZMod q)) (g := f) (fun i _ => (i : ZMod q)) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_univ _
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    have h := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
    exact h
  · intro r hr
    refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
    exact Finset.mem_range.mpr (ZMod.val_lt r)
  · intro i hi; rfl

-- **Moment congruence (clause 3 of `lem:marginals`).** For every `q ∣ m` and
-- `k ≥ 1`, `∑_{u∈X} (a·u)^k ≡ (m/q) ∑_{r=0}^{q-1} r^k (mod q)`.
lemma marginals_power_sum (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    ∀ q : ℕ, q ∣ m → ∀ k : ℕ, 1 ≤ k →
      ∑ u ∈ X, ((linZ a (toZ u) : ZMod q) ^ k)
        = (m / q : ZMod q) * ∑ r ∈ Finset.range q, ((r : ZMod q) ^ k) := by
  have hm : 0 < m := by have := metric_card_pos X hX; omega
  intro q hq k hk
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hq hm
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero q := ⟨hqpos.ne'⟩
  -- step 1: rewrite summand using castHom and the bijection X -> ZMod m
  have hsum1 : ∑ u ∈ X, ((linZ a (toZ u) : ZMod q) ^ k)
      = ∑ x : ZMod m, ((ZMod.castHom hq (ZMod q) x) ^ k) := by
    have hcongr : ∀ u ∈ X, ((linZ a (toZ u) : ZMod q) ^ k)
        = ((ZMod.castHom hq (ZMod q) (linP m a u)) ^ k) := by
      intro u hu
      rw [cast_linP hq]
    rw [Finset.sum_congr rfl hcongr]
    have himg : X.image (fun u => linP m a u) = (Finset.univ : Finset (ZMod m)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact marginals_surj X hX m hcard a hinj y
    rw [← himg]
    rw [Finset.sum_image (f := fun x : ZMod m => (ZMod.castHom hq (ZMod q) x) ^ k) hinj]
  -- step 2: fiberwise decomposition
  have hsum2 : ∑ x : ZMod m, ((ZMod.castHom hq (ZMod q) x) ^ k)
      = ∑ r : ZMod q, ((m / q : ℕ) : ZMod q) * (r ^ k) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod m))
      (fun x => ZMod.castHom hq (ZMod q) x)
      (fun x => (ZMod.castHom hq (ZMod q) x) ^ k)]
    apply Finset.sum_congr rfl
    intro r hr
    have hconst : ∑ x ∈ Finset.univ.filter
        (fun x : ZMod m => ZMod.castHom hq (ZMod q) x = r),
        ((ZMod.castHom hq (ZMod q) x) ^ k) = ((m / q : ℕ) : ZMod q) * (r ^ k) := by
      have h1 : ∑ x ∈ Finset.univ.filter
          (fun x : ZMod m => ZMod.castHom hq (ZMod q) x = r),
          ((ZMod.castHom hq (ZMod q) x) ^ k)
          = ∑ x ∈ Finset.univ.filter
            (fun x : ZMod m => ZMod.castHom hq (ZMod q) x = r), (r ^ k) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [h1, Finset.sum_const, card_zmod_cast_fiber hq r]
      simp [nsmul_eq_mul]
    exact hconst
  rw [hsum1, hsum2]
  rw [sum_zmod_eq_sum_range (fun r : ZMod q => ((m / q : ℕ) : ZMod q) * r ^ k)]
  rw [Finset.mul_sum]

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- Power sums over the prime field `ZMod p` vanish for `1 ≤ k ≤ p-2`
-- (the finite-field fact behind the prime form of the marginal congruences).
lemma zmod_power_sum_prime_zero (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2) :
    ∑ r ∈ Finset.range p, ((r : ZMod p) ^ k) = 0 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [← sum_zmod_eq_sum_range (fun r : ZMod p => r ^ k)]
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hlt : k < Fintype.card (ZMod p) - 1 := by
    rw [hcard]; omega
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) k hlt

-- For odd `m`, the sum `0 + 1 + ... + (m-1)` is `0` in `ZMod m`.
lemma sum_range_zmod_eq_zero_of_odd (m : ℕ) (hm : Odd m) :
    ∑ i ∈ Finset.range m, (i : ZMod m) = 0 := by
  obtain ⟨k, hk⟩ := hm
  have hsum : ∑ i ∈ Finset.range m, (i : ZMod m) = ((m * (m - 1) / 2 : ℕ) : ZMod m) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  rw [hsum]
  have hdiv : m * (m - 1) / 2 = m * k := by
    have h1 : m - 1 = 2 * k := by omega
    rw [h1, mul_comm m (2 * k)]
    have h2 : 2 * k * m = 2 * (k * m) := by ring
    rw [h2, mul_comm 2 (k * m), Nat.mul_div_cancel _ (by norm_num : 0 < 2), mul_comm]
  rw [hdiv, Nat.cast_mul, ZMod.natCast_self, zero_mul]

-- **Prime power-sum clause of `lem:marginals`.** For a prime `p ∣ m` and
-- `1 ≤ k ≤ p-2`, the power sum `∑_{u∈X} (a·u)^k` vanishes modulo `p`.
lemma marginals_prime_pow_zero (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3))
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2) :
    ∑ u ∈ X, ((linZ a (toZ u) : ZMod p) ^ k) = 0 := by
  rw [marginals_power_sum X hX m hcard a hinj p hpm k hk1,
    zmod_power_sum_prime_zero p k hp hk1 hk2, mul_zero]

-- Coordinatewise integer sum of the points of `X`, i.e. `S = ∑_{u∈X} u`.
def sumP (X : Finset P3) : PtZ :=
  (∑ u ∈ X, (u.x : ℤ), ∑ u ∈ X, (u.y : ℤ), ∑ u ∈ X, (u.z : ℤ))

-- Linearity of the integer linear form: `a · (∑ u) = ∑ (a · u)`.
lemma linZ_sumP (a : PtZ) (X : Finset P3) :
    linZ a (sumP X) = ∑ u ∈ X, linZ a (toZ u) := by
  unfold linZ sumP toZ
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

-- **Odd-prime centroid clause of `lem:marginals`.** If `p` is an odd prime
-- divisor of `m`, then `a · ∑_{u∈X} u ≡ 0 (mod p)`.
lemma marginals_odd_dot_sum_zero (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3))
    (p : ℕ) (hp : p.Prime) (hpodd : Odd p) (hpm : p ∣ m) :
    ((linZ a (sumP X) : ℤ) : ZMod p) = 0 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hk := marginals_prime_pow_zero X hX m hcard a hinj p hp hpm 1 le_rfl (by omega)
  simp only [pow_one] at hk
  rw [linZ_sumP, Int.cast_sum, hk]

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- **`lem:marginals`** (uniform marginal congruences). Bundles all five clauses:
-- surjectivity onto `Z/m`, uniform fibers modulo every `q ∣ m`, the power-sum
-- congruence, its prime form, and the odd-prime centroid congruence.
theorem lem_marginals (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    (∀ y : ZMod m, ∃ u ∈ X, linP m a u = y) ∧
    (∀ q : ℕ, q ∣ m → ∀ r : ZMod q,
      (X.filter (fun u => (linZ a (toZ u) : ZMod q) = r)).card = m / q) ∧
    (∀ q : ℕ, q ∣ m → ∀ k : ℕ, 1 ≤ k →
      ∑ u ∈ X, ((linZ a (toZ u) : ZMod q) ^ k)
        = (m / q : ZMod q) * ∑ r ∈ Finset.range q, ((r : ZMod q) ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ m → ∀ k : ℕ, 1 ≤ k → k ≤ p - 2 →
      ∑ u ∈ X, ((linZ a (toZ u) : ZMod p) ^ k) = 0) ∧
    (∀ p : ℕ, p.Prime → Odd p → p ∣ m →
      ((linZ a (sumP X) : ℤ) : ZMod p) = 0) :=
  ⟨marginals_surj X hX m hcard a hinj,
   marginals_fiber X hX m hcard a hinj,
   marginals_power_sum X hX m hcard a hinj,
   fun p hp hpm k hk1 hk2 => marginals_prime_pow_zero X hX m hcard a hinj p hp hpm k hk1 hk2,
   fun p hp hpodd hpm => marginals_odd_dot_sum_zero X hX m hcard a hinj p hp hpodd hpm⟩

-- Evaluation of `a · S` in `ZMod m` from the three coordinate sums.
lemma linZ_sumP_cast_eq (a : PtZ) (X : Finset P3) (m : ℕ) :
    ((linZ a (sumP X) : ℤ) : ZMod m)
      = a.1 * ((sumP X).1 : ZMod m) + a.2.1 * ((sumP X).2.1 : ZMod m)
        + a.2.2 * ((sumP X).2.2 : ZMod m) := by
  unfold linZ
  push_cast
  ring

-- The linear form vanishes at the origin.
lemma linP_pzero (m : ℕ) (a : PtZ) : linP m a pzero = 0 := by
  simp [linP, toZ, linZ, pzero]

-- Componentwise formula for `linP m a u` in `ZMod m`.
lemma linP_cast_eq (a : PtZ) (u : P3) (m : ℕ) :
    linP m a u = a.1 * (u.x : ZMod m) + a.2.1 * (u.y : ZMod m) + a.2.2 * (u.z : ZMod m) := by
  unfold linP linZ toZ
  push_cast
  ring

-- `a · S` modulo `m` equals the sum of the linear values `φ_a(u)`, `u ∈ X`.
lemma linZ_sumP_cast_eq_sum (a : PtZ) (X : Finset P3) (m : ℕ) :
    ((linZ a (sumP X) : ℤ) : ZMod m) = ∑ u ∈ X, linP m a u := by
  rw [linZ_sumP, Int.cast_sum]
  rfl

-- **`lem:centroid`** (centroid obstruction for odd modulus). If `m` is odd and
-- the centroid `S = ∑_{u∈X} u` is congruent to `λ u₀` modulo `m` for some
-- nonzero `u₀ ∈ X` and a unit `λ`, then no linear residue injection exists mod `m`.
theorem lem_centroid (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (hm : Odd m)
    (hS : ∃ u0 ∈ X, u0 ≠ pzero ∧ ∃ lam : ZMod m, IsUnit lam ∧
      (((sumP X).1 : ZMod m) = lam * (u0.x : ZMod m)) ∧
      (((sumP X).2.1 : ZMod m) = lam * (u0.y : ZMod m)) ∧
      (((sumP X).2.2 : ZMod m) = lam * (u0.z : ZMod m))) :
    ¬ ∃ a : PtZ, Set.InjOn (fun u => linP m a u) (X : Set P3) := by
  rintro ⟨a, hinj⟩
  obtain ⟨u0, hu0X, hu0ne, lam, hlam, hS1, hS2, hS3⟩ := hS
  have hmpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  haveI : NeZero m := ⟨hmpos.ne'⟩
  -- sum of all linear values equals sum of all residues, which is 0
  have himg : X.image (fun u => linP m a u) = (Finset.univ : Finset (ZMod m)) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact marginals_surj X hX m hcard a hinj y
  have hsum0 : ∑ u ∈ X, linP m a u = 0 := by
    rw [← Finset.sum_image (f := fun y : ZMod m => y) hinj, himg]
    rw [sum_zmod_eq_sum_range (fun y : ZMod m => y)]
    exact sum_range_zmod_eq_zero_of_odd m hm
  have hdot : ((linZ a (sumP X) : ℤ) : ZMod m) = lam * linP m a u0 := by
    rw [linZ_sumP_cast_eq]
    rw [hS1, hS2, hS3]
    rw [linP_cast_eq]
    ring
  have hzero : lam * linP m a u0 = 0 := by
    rw [← hdot, linZ_sumP_cast_eq_sum, hsum0]
  have hphi0 : linP m a u0 = 0 := by
    rcases hlam with ⟨v, hv⟩
    rw [← hv] at hzero
    have := congrArg (fun z => ((v⁻¹ : (ZMod m)ˣ) : ZMod m) * z) hzero
    simpa [← mul_assoc] using this
  have heq : u0 = pzero := by
    apply hinj
    · exact Finset.mem_coe.mpr hu0X
    · exact Finset.mem_coe.mpr hX.1
    · change linP m a u0 = linP m a pzero
      rw [hphi0, linP_pzero]
  exact hu0ne heq

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- Additivity of the linear residue map on monomials.
lemma linP_padd (m : ℕ) (a : PtZ) (u v : P3) :
    linP m a (padd u v) = linP m a u + linP m a v := by
  unfold linP linZ toZ padd
  push_cast
  ring

-- If `m` is even, then `m / 2 ≡ -(m / 2) (mod m)` in `ZMod m`.
lemma zmod_half_neg_eq {m : ℕ} (hm : Even m) :
    -((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
  obtain ⟨k, hk⟩ := hm
  have hhalf : m / 2 = k := by omega
  rw [hhalf]
  have h2 : (k : ZMod m) + (k : ZMod m) = 0 := by
    rw [← Nat.cast_add, show k + k = m by omega, ZMod.natCast_self]
  rw [neg_eq_iff_add_eq_zero]
  exact h2

-- Existence and uniqueness of the negative partner: for every nonzero `u ∈ X`
-- there is a unique nonzero `v ∈ X` with `φ_a(v) = -φ_a(u)`.
lemma negpair_unique (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    ∀ u ∈ X, u ≠ pzero →
      ∃! v, v ∈ X ∧ v ≠ pzero ∧ linP m a v = - linP m a u := by
  intro u huX hu0
  obtain ⟨v, hvX, hv⟩ := marginals_surj X hX m hcard a hinj (- linP m a u)
  have hv0 : v ≠ pzero := by
    intro hz
    subst hz
    have h0 : linP m a pzero = 0 := linP_pzero m a
    have h1 : linP m a u = 0 := by
      rw [h0] at hv
      simpa using hv.symm
    have : u = pzero := by
      apply hinj (Finset.mem_coe.mpr huX) (Finset.mem_coe.mpr hX.1)
      change linP m a u = linP m a pzero
      rw [h1, linP_pzero]
    exact hu0 this
  refine ⟨v, ⟨hvX, hv0, hv⟩, ?_⟩
  intro w hw
  apply hinj (Finset.mem_coe.mpr hw.1) (Finset.mem_coe.mpr hvX)
  change linP m a w = linP m a v
  rw [hw.2.2, hv]

-- For a negative pair `u, v` (`φ_a(v) = -φ_a(u)`), the sum `u + v` is not in `X`.
lemma negpair_sum_not_mem (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    ∀ u ∈ X, u ≠ pzero → ∀ v ∈ X, v ≠ pzero →
      linP m a v = - linP m a u → padd u v ∉ X := by
  intro u huX hu0 v hvX hv0 hv hsum
  have hlin : linP m a (padd u v) = 0 := by
    rw [linP_padd, hv]
    simp
  have heq : padd u v = pzero := by
    apply hinj (Finset.mem_coe.mpr hsum) (Finset.mem_coe.mpr hX.1)
    change linP m a (padd u v) = linP m a pzero
    rw [hlin, linP_pzero]
  have hux : u.x = 0 := by
    have := congrArg P3.x heq
    simp [padd, pzero] at this
    omega
  have huy : u.y = 0 := by
    have := congrArg P3.y heq
    simp [padd, pzero] at this
    omega
  have huz : u.z = 0 := by
    have := congrArg P3.z heq
    simp [padd, pzero] at this
    omega
  exact hu0 (P3.ext' hux huy huz)

-- Half-modulus case: if `m` is even and `φ_a(u) = m/2`, then the negative
-- partner is `v = u` and `2u = u + u ∉ X`.
lemma negpair_half (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    ∀ u ∈ X, u ≠ pzero → Even m → linP m a u = ((m / 2 : ℕ) : ZMod m) →
      (∃! v, v ∈ X ∧ v ≠ pzero ∧ linP m a v = - linP m a u ∧ v = u) ∧
        padd u u ∉ X := by
  intro u huX hu0 hm hφ
  have hneg : linP m a u = - linP m a u := by
    rw [hφ]
    exact (zmod_half_neg_eq hm).symm
  refine ⟨?_, ?_⟩
  · refine ⟨u, ⟨huX, hu0, hneg, rfl⟩, ?_⟩
    intro w hw
    exact hw.2.2.2
  · exact negpair_sum_not_mem X hX m hcard a hinj u huX hu0 u huX hu0 hneg

-- **`lem:negpair`** (negative-pair exclusion). Bundles existence/uniqueness of
-- the negative partner, `u+v ∉ X`, and the half-modulus `2u ∉ X` clause.
theorem lem_negpair (X : Finset P3) (hX : IsDivset X) (m : ℕ) (hcard : X.card = m)
    (a : PtZ) (hinj : Set.InjOn (fun u => linP m a u) (X : Set P3)) :
    (∀ u ∈ X, u ≠ pzero →
      ∃! v, v ∈ X ∧ v ≠ pzero ∧ linP m a v = - linP m a u) ∧
    (∀ u ∈ X, u ≠ pzero → ∀ v ∈ X, v ≠ pzero →
      linP m a v = - linP m a u → padd u v ∉ X) ∧
    (∀ u ∈ X, u ≠ pzero → Even m → linP m a u = ((m / 2 : ℕ) : ZMod m) →
      (∃! v, v ∈ X ∧ v ≠ pzero ∧ linP m a v = - linP m a u ∧ v = u) ∧
        padd u u ∉ X) :=
  ⟨negpair_unique X hX m hcard a hinj,
   negpair_sum_not_mem X hX m hcard a hinj,
   negpair_half X hX m hcard a hinj⟩

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- The mxBox `[0,a] × [0,b] × [0,c]` as a finite set of monomials.
noncomputable def mxBox (a b c : ℕ) : Finset P3 :=
  ((Finset.range (a + 1)) ×ˢ ((Finset.range (b + 1)) ×ˢ (Finset.range (c + 1)))).image
    (fun p => (⟨p.1, p.2.1, p.2.2⟩ : P3))

-- The top corner `(a,b,c)` of the mxBox.
def mxBoxTop (a b c : ℕ) : P3 := ⟨a, b, c⟩

-- Membership in the mxBox is coordinatewise domination by `(a,b,c)`.
lemma mxMemBox {a b c : ℕ} {u : P3} :
    u ∈ mxBox a b c ↔ u.x ≤ a ∧ u.y ≤ b ∧ u.z ≤ c := by
  unfold mxBox
  constructor
  · intro hu
    rw [Finset.mem_image] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    rw [Finset.mem_product] at hp
    obtain ⟨hx, hyz⟩ := hp
    rw [Finset.mem_product] at hyz
    obtain ⟨hy, hz⟩ := hyz
    rw [Finset.mem_range] at hx hy hz
    change p.1 ≤ a ∧ p.2.1 ≤ b ∧ p.2.2 ≤ c
    exact ⟨by omega, by omega, by omega⟩
  · rw [Finset.mem_image]
    intro ⟨hx, hy, hz⟩
    refine ⟨(u.x, (u.y, u.z)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Prod.fst, Prod.snd]
      exact ⟨by omega, by omega, by omega⟩
    · apply P3.ext' <;> simp

-- The mxBox has `(a+1)(b+1)(c+1)` points.
lemma mxBox_card (a b c : ℕ) : (mxBox a b c).card = (a + 1) * (b + 1) * (c + 1) := by
  unfold mxBox
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_product]
    simp [mul_assoc]
  · intro p hp q hq hpq
    have h1 : p.1 = q.1 := congrArg P3.x hpq
    have h2 : p.2.1 = q.2.1 := congrArg P3.y hpq
    have h3 : p.2.2 = q.2.2 := congrArg P3.z hpq
    exact Prod.ext h1 (Prod.ext h2 h3)

-- The mxBox is a divset.
lemma mxBox_isDivset (a b c : ℕ) : IsDivset (mxBox a b c) := by
  constructor
  · rw [mxMemBox]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · intro u hu v hv
    rw [mxMemBox] at hu ⊢
    rcases hu with ⟨hux, huy, huz⟩
    rcases hv with ⟨hvx, hvy, hvz⟩
    exact ⟨le_trans hvx hux, le_trans hvy huy, le_trans hvz huz⟩

-- The top corner belongs to the mxBox.
lemma boxTop_mem (a b c : ℕ) : mxBoxTop a b c ∈ mxBox a b c := by
  rw [mxMemBox]; simp [mxBoxTop]

-- The origin belongs to the mxBox.
lemma mxPzeroMemBox (a b c : ℕ) : pzero ∈ mxBox a b c := (mxBox_isDivset a b c).1

-- The complement involution `u ↦ (a,b,c) - u` is an involution on the mxBox.
lemma mxPsubBoxTop_invol {a b c : ℕ} {u : P3} (hu : u ∈ mxBox a b c) :
    psub (mxBoxTop a b c) (psub (mxBoxTop a b c) u) = u := by
  rw [mxMemBox] at hu
  apply P3.ext' <;> simp [psub, mxBoxTop] <;> omega

-- The complement involution preserves the mxBox.
lemma mxPsubBoxTop_mem {a b c : ℕ} {u : P3} (hu : u ∈ mxBox a b c) :
    psub (mxBoxTop a b c) u ∈ mxBox a b c := by
  rw [mxMemBox] at hu ⊢
  refine ⟨?_, ?_, ?_⟩
  · show a - u.x ≤ a; omega
  · show b - u.y ≤ b; omega
  · show c - u.z ≤ c; omega

-- Upper bound for the mxBox matching number: neither the origin nor the top
-- corner can be covered, so `vm ≤ |X| - 2` (with the convention `|X|-2=0` for `|X|=1`).
lemma mxVmBox_le (a b c : ℕ) : vm (mxBox a b c) ≤ (mxBox a b c).card - 2 := by
  classical
  apply vm_le_of_forall
  intro M
  let X := mxBox a b c
  let top := mxBoxTop a b c
  have hp0 : pzero ∈ X := mxPzeroMemBox a b c
  have htopX : top ∈ X := boxTop_mem a b c
  -- 0 never belongs to M.S; top never belongs to M.S
  have hsub : M.S ⊆ X.erase pzero := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨M.hS0 u hu, M.hS u hu⟩
  by_cases htop0 : top = pzero
  · -- mxBox is a single point
    have hcard1 : X.card = 1 := by
      have ha : a = 0 := congrArg P3.x htop0
      have hb : b = 0 := congrArg P3.y htop0
      have hc : c = 0 := congrArg P3.z htop0
      subst ha; subst hb; subst hc
      rw [mxBox_card]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp0] at this
    omega
  · have htop_notmem : top ∉ M.S := by
      intro htopS
      have hpartner := M.hpartner top htopS
      have hsum := M.hsum top htopS
      have hpne : M.partner top ≠ pzero := M.hS0 _ hpartner
      rw [mxMemBox] at hsum
      have hx : (M.partner top).x = 0 := by
        have h1 := hsum.1
        rw [padd_x] at h1
        have htopx : top.x = a := rfl
        omega
      have hy : (M.partner top).y = 0 := by
        have h1 := hsum.2.1
        rw [padd_y] at h1
        have htopy : top.y = b := rfl
        omega
      have hz : (M.partner top).z = 0 := by
        have h1 := hsum.2.2
        rw [padd_z] at h1
        have htopz : top.z = c := rfl
        omega
      exact hpne (P3.ext' hx hy hz)
    have hsub2 : M.S ⊆ (X.erase pzero).erase top := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => htop_notmem (h ▸ hu), hsub hu⟩
    have htop_erase : top ∈ X.erase pzero := Finset.mem_erase.mpr ⟨htop0, htopX⟩
    have hcard2 : ((X.erase pzero).erase top).card = X.card - 2 := by
      rw [Finset.card_erase_of_mem htop_erase, Finset.card_erase_of_mem hp0]
      have : 2 ≤ X.card := by
        have hpair : ({pzero, top} : Finset P3).card = 2 := by
          rw [Finset.card_pair (fun h => htop0 h.symm)]
        have hsubpair : ({pzero, top} : Finset P3) ⊆ X := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hp0
          · exact htopX
        have hle := Finset.card_le_card hsubpair
        rw [hpair] at hle
        exact hle
      omega
    have := Finset.card_le_card hsub2
    rw [hcard2] at this
    exact this

-- Lower bound for the mxBox matching number: the complement involution
-- `u ↦ (a,b,c) - u` on the mxBox minus `{0, top}` is a valid loopy matching.
lemma mxVmBox_ge (a b c : ℕ) : (mxBox a b c).card - 2 ≤ vm (mxBox a b c) := by
  classical
  let X := mxBox a b c
  let top := mxBoxTop a b c
  have hp0 : pzero ∈ X := mxPzeroMemBox a b c
  have htopX : top ∈ X := boxTop_mem a b c
  by_cases hcard1 : X.card = 1
  · rw [hcard1]; exact Nat.zero_le _
  · have htop0 : top ≠ pzero := by
      intro h
      apply hcard1
      have ha : a = 0 := congrArg P3.x h
      have hb : b = 0 := congrArg P3.y h
      have hc : c = 0 := congrArg P3.z h
      subst ha; subst hb; subst hc
      rw [mxBox_card]
    let S : Finset P3 := (X.erase pzero).erase top
    let M : LoopyMatching X := {
      S := S
      partner := fun u => psub top u
      hS := by
        intro u hu
        have hu' := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
        exact hu'.2
      hS0 := by
        intro u hu
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      hpartner := by
        intro u hu
        have huX : u ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
        have hu0 : u ≠ pzero := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hutop : u ≠ top := (Finset.mem_erase.mp hu).1
        have hple : ple u top := by
          rw [mxMemBox] at huX
          exact huX
        have hmem : psub top u ∈ X := mxPsubBoxTop_mem huX
        have hnot0 : psub top u ≠ pzero := by
          intro hz
          have h1 := (psub_eq_zero hple).mp hz
          exact hutop h1.symm
        have hnottop : psub top u ≠ top := by
          intro hz
          rw [mxMemBox] at huX
          have hx : u.x = 0 := by
            have := congrArg P3.x hz
            simp [psub, top, mxBoxTop] at this
            omega
          have hy : u.y = 0 := by
            have := congrArg P3.y hz
            simp [psub, top, mxBoxTop] at this
            omega
          have hz' : u.z = 0 := by
            have := congrArg P3.z hz
            simp [psub, top, mxBoxTop] at this
            omega
          exact hu0 (P3.ext' hx hy hz')
        exact Finset.mem_erase.mpr ⟨hnottop, Finset.mem_erase.mpr ⟨hnot0, hmem⟩⟩
      hinvol := by
        intro u hu
        have huX : u ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
        exact mxPsubBoxTop_invol huX
      hsum := by
        intro u hu
        have huX : u ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
        have hple : ple u top := by
          rw [mxMemBox] at huX
          exact huX
        rw [padd_psub hple]
        exact htopX
    }
    have hSval : M.S.card = X.card - 2 := by
      have htope : top ∈ X.erase pzero := Finset.mem_erase.mpr ⟨htop0, htopX⟩
      change ((X.erase pzero).erase top).card = X.card - 2
      rw [Finset.card_erase_of_mem htope, Finset.card_erase_of_mem hp0]
      have : 2 ≤ X.card := by
        have hpair : ({pzero, top} : Finset P3).card = 2 := by
          rw [Finset.card_pair htop0.symm]
        have hsubpair : ({pzero, top} : Finset P3) ⊆ X := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hp0
          · exact htopX
        have := Finset.card_le_card hsubpair
        rw [hpair] at this
        exact this
      omega
    have := le_vm M
    rw [hSval] at this
    exact this

-- **`prop:exact-mxBox`.** For the mxBox `X = [0,a] × [0,b] × [0,c]` of size
-- `m = (a+1)(b+1)(c+1)`, the exact matching number is `vm(G(X)) = m - 2`.
theorem prop_exact_box (a b c : ℕ) :
    vm (mxBox a b c) = (a + 1) * (b + 1) * (c + 1) - 2 := by
  have h1 := mxVmBox_le a b c
  have h2 := mxVmBox_ge a b c
  rw [mxBox_card] at h1 h2
  omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- The simplex `Δ_D = {u ∈ ℕ³ : |u| ≤ D}` as a finite set of monomials.
noncomputable def simplex (D : ℕ) : Finset P3 :=
  ((((Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))) ×ˢ (Finset.range (D + 1))).filter
    (fun p => p.1.1 + p.1.2 + p.2 ≤ D)).image
      (fun p => (⟨p.1.1, p.1.2, p.2⟩ : P3))

-- Membership in the simplex is the degree bound `|u| ≤ D`.
lemma mem_simplex {D : ℕ} {u : P3} :
    u ∈ simplex D ↔ u.x + u.y + u.z ≤ D := by
  unfold simplex
  constructor
  · intro hu
    rw [Finset.mem_image] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    rw [Finset.mem_filter] at hp
    obtain ⟨hpbox, hsum⟩ := hp
    exact hsum
  · intro h
    rw [Finset.mem_image]
    refine ⟨((u.x, u.y), u.z), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Prod.fst, Prod.snd]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact h
    · apply P3.ext' <;> simp

-- The simplex is a divset.
lemma simplex_isDivset (D : ℕ) : IsDivset (simplex D) := by
  constructor
  · rw [mem_simplex]; simp [pzero]
  · intro u hu v hv
    rw [mem_simplex] at hu ⊢
    rw [ple] at hv
    rcases hv with ⟨hvx, hvy, hvz⟩
    have : v.x + v.y + v.z ≤ u.x + u.y + u.z := by omega
    omega

-- The degree-`s` shell `{u ∈ Δ_s : |u| = s}` of the simplex.
noncomputable def shell (s : ℕ) : Finset P3 :=
  (simplex s).filter (fun u => u.x + u.y + u.z = s)

-- Membership in the shell: the degree is exactly `s`.
lemma mem_shell {s : ℕ} {u : P3} :
    u ∈ shell s ↔ u.x + u.y + u.z = s := by
  unfold shell
  rw [Finset.mem_filter, mem_simplex]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

-- Auxiliary lattice-point set `{ (x,y) ∈ ℕ² : x + y ≤ s }` used to count shells.
noncomputable def tripair (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (s + 1)) ×ˢ (Finset.range (s + 1))).filter (fun p => p.1 + p.2 ≤ s)

-- Membership in `tripair s` is the inequality `x + y ≤ s`.
lemma mem_tripair {s : ℕ} {p : ℕ × ℕ} :
    p ∈ tripair s ↔ p.1 + p.2 ≤ s := by
  unfold tripair
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

-- The degree-`s` shell is the image of `tripair s` under
-- `(x,y) ↦ (x, y, s - x - y)`.
lemma shell_eq_image_tripair (s : ℕ) :
    shell s = (tripair s).image (fun p : ℕ × ℕ => (⟨p.1, p.2, s - p.1 - p.2⟩ : P3)) := by
  ext u
  rw [mem_shell, Finset.mem_image]
  constructor
  · intro hu
    refine ⟨(u.x, u.y), ?_, ?_⟩
    · rw [mem_tripair]; omega
    · apply P3.ext' <;> simp <;> omega
  · rintro ⟨p, hp, rfl⟩
    rw [mem_tripair] at hp
    simp only [P3.x, P3.y, P3.z]
    omega

-- The shell of degree `s` has `(s+1)(s+2)/2` points (a direct finite sum).
lemma shell_card (s : ℕ) : (shell s).card = (s + 1) * (s + 2) / 2 := by
  rw [shell_eq_image_tripair]
  rw [Finset.card_image_of_injOn]
  · have hcard : (tripair s).card
        = ∑ x ∈ Finset.range (s + 1), (s + 1 - x) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (s + 1))]
      · apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_range] at hx
        have hFx : ((tripair s).filter (fun p => p.1 = x)).card
            = (Finset.range (s + 1 - x)).card := by
          apply Finset.card_bij (fun p _ => p.2)
          · intro p hp
            have hp2 : p ∈ tripair s ∧ p.1 = x := Finset.mem_filter.mp hp
            rw [mem_tripair] at hp2
            rw [Finset.mem_range]
            omega
          · intro p hp q hq hpq
            have hp2 : p ∈ tripair s ∧ p.1 = x := Finset.mem_filter.mp hp
            have hq2 : q ∈ tripair s ∧ q.1 = x := Finset.mem_filter.mp hq
            exact Prod.ext (by rw [hp2.2, hq2.2]) hpq
          · intro y hy
            rw [Finset.mem_range] at hy
            refine ⟨(x, y), ?_, rfl⟩
            rw [Finset.mem_filter, mem_tripair]
            exact ⟨by omega, rfl⟩
        rw [hFx, Finset.card_range]
      · intro p hp
        rw [Finset.mem_coe, mem_tripair] at hp
        rw [Finset.mem_coe, Finset.mem_range]
        omega
    rw [hcard]
    have hrefl := Finset.sum_range_reflect (fun j : ℕ => j + 1) (s + 1)
    have hsum : ∑ x ∈ Finset.range (s + 1), (s + 1 - x)
        = ∑ j ∈ Finset.range (s + 1), (j + 1) := by
      rw [← hrefl]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      omega
    rw [hsum]
    have hsplit : ∑ m ∈ Finset.range (s + 2), m
        = ∑ j ∈ Finset.range (s + 1), (j + 1) := by
      rw [Finset.sum_range_succ']
      simp
    rw [← hsplit, Finset.sum_range_id]
    have hsub : s + 2 - 1 = s + 1 := by omega
    rw [hsub, mul_comm (s + 2) (s + 1)]
  · intro p hp q hq hpq
    have h1 : p.1 = q.1 := congrArg P3.x hpq
    have h2 : p.2 = q.2 := congrArg P3.y hpq
    exact Prod.ext h1 h2

-- The shell of degree `s` has `Nat.choose (s+2) 2` points.
lemma shell_card_choose (s : ℕ) : (shell s).card = Nat.choose (s + 2) 2 := by
  rw [shell_card, Nat.choose_two_right]
  have : s + 2 - 1 = s + 1 := by omega
  rw [this, mul_comm]

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- The simplex `Δ_D` has `Nat.choose (D+3) 3` points (induction on `D` using
-- the shell decomposition and Pascal's identity).
lemma simplex_card : ∀ D : ℕ, (simplex D).card = Nat.choose (D + 3) 3
  | 0 => by
      have h : simplex 0 = {pzero} := by
        ext u
        rw [Finset.mem_singleton, mem_simplex]
        constructor
        · intro hu
          have hx : u.x = 0 := by omega
          have hy : u.y = 0 := by omega
          have hz : u.z = 0 := by omega
          exact P3.ext' hx hy hz
        · intro h
          rw [h]
          simp [pzero]
      rw [h, Finset.card_singleton]
      norm_num
  | D + 1 => by
      have hsub : simplex D ⊆ simplex (D + 1) := by
        intro u hu; rw [mem_simplex] at hu ⊢; omega
      have hinter : simplex D ∩ shell (D + 1) = ∅ := by
        ext u
        simp only [Finset.mem_inter, mem_shell, Finset.notMem_empty, iff_false]
        intro h
        rw [mem_simplex] at h
        omega
      have hunion : simplex D ∪ shell (D + 1) = simplex (D + 1) := by
        apply Finset.Subset.antisymm
        · intro u hu
          rcases Finset.mem_union.mp hu with h | h
          · exact hsub h
          · rw [mem_shell] at h
            rw [mem_simplex]
            omega
        · intro u hu
          rw [mem_simplex] at hu
          by_cases hdeg : u.x + u.y + u.z = D + 1
          · apply Finset.mem_union_right
            rw [mem_shell]
            exact hdeg
          · apply Finset.mem_union_left
            rw [mem_simplex]
            omega
      have hcard' : (simplex (D + 1)).card = (simplex D).card + (shell (D + 1)).card := by
        have h := Finset.card_union_add_card_inter (simplex D) (shell (D + 1))
        rw [hunion, hinter, Finset.card_empty] at h
        omega
      rw [hcard', simplex_card D, shell_card_choose (D + 1)]
      have h1 : D + 1 + 2 = D + 3 := by omega
      have h2 : D + 1 + 3 = D + 4 := by omega
      rw [h1, h2]
      have hpascal : (D + 4).choose 3 = (D + 3).choose 2 + (D + 3).choose 3 := by
        simpa using Nat.choose_succ_succ (D + 3) 2
      omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- The degree-reflection map `u ↦ (u.x, u.y, u.z + D - 2|u|)`, which sends a
-- degree-`s` point in the lower half of `Δ_D` to a point of degree `D - s`.
def simplexShift (D : ℕ) (u : P3) : P3 :=
  ⟨u.x, u.y, u.z + (D - 2 * (u.x + u.y + u.z))⟩

-- Degree computation for `simplexShift`: if `|u| ≤ D/2`, then
-- `|simplexShift D u| = D - |u|`.
lemma simplexShift_deg {D : ℕ} {u : P3} (hu : u.x + u.y + u.z ≤ D / 2) :
    (simplexShift D u).x + (simplexShift D u).y + (simplexShift D u).z
      = D - (u.x + u.y + u.z) := by
  unfold simplexShift
  simp only [P3.x, P3.y, P3.z]
  omega

-- `simplexShift D` is injective on any set of points of degree at most `D/2`.
lemma simplexShift_injOn {D : ℕ} {S : Finset P3}
    (hS : ∀ u ∈ S, u.x + u.y + u.z ≤ D / 2) :
    Set.InjOn (simplexShift D) (S : Set P3) := by
  intro u hu v hv heq
  have hu' : u.x + u.y + u.z ≤ D / 2 := hS u (Finset.mem_coe.mp hu)
  have hv' : v.x + v.y + v.z ≤ D / 2 := hS v (Finset.mem_coe.mp hv)
  have hdu := simplexShift_deg hu'
  have hdv := simplexShift_deg hv'
  have h3 : (simplexShift D u).x + (simplexShift D u).y + (simplexShift D u).z
      = (simplexShift D v).x + (simplexShift D v).y + (simplexShift D v).z := by rw [heq]
  have hdeg : u.x + u.y + u.z = v.x + v.y + v.z := by omega
  have hx : u.x = v.x := by simpa [simplexShift] using congrArg P3.x heq
  have hy : u.y = v.y := by simpa [simplexShift] using congrArg P3.y heq
  have hz : u.z = v.z := by
    have hz' : (simplexShift D u).z = (simplexShift D v).z := congrArg P3.z heq
    simp only [simplexShift, P3.z] at hz'
    omega
  exact P3.ext' hx hy hz

-- `simplexShift D u` stays in `Δ_D` when `|u| ≤ D/2`.
lemma simplexShift_mem {D : ℕ} {u : P3} (hu : u.x + u.y + u.z ≤ D / 2) :
    simplexShift D u ∈ simplex D := by
  rw [mem_simplex, simplexShift_deg hu]
  omega

-- A shifted point with positive resulting degree is not the origin.
lemma simplexShift_not_pzero {D : ℕ} {u : P3} (hu : u.x + u.y + u.z ≤ D / 2)
    (hpos : 1 ≤ D - (u.x + u.y + u.z)) :
    simplexShift D u ≠ pzero := by
  intro h
  have hdeg := simplexShift_deg hu
  have h0 : (simplexShift D u).x + (simplexShift D u).y + (simplexShift D u).z = 0 := by
    rw [h]; simp [pzero]
  omega

-- For `|u| ≤ D/2`, the pair sum `u + simplexShift D u` lies in `Δ_D`
-- (its degree is exactly `D`).
lemma simplexShift_sum_mem {D : ℕ} {u : P3} (hu : u.x + u.y + u.z ≤ D / 2) :
    padd u (simplexShift D u) ∈ simplex D := by
  rw [mem_simplex]
  unfold padd simplexShift
  simp only [P3.x, P3.y, P3.z]
  omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

-- **Reflection matching construction.** If `A` is a finite set of nonzero
-- points satisfying `2|u| < D`, then `A` together with its reflection
-- `simplexShift D` gives a valid loopy matching on `Δ_D` covering `2|A|` vertices.
lemma shift_matching {D : ℕ} {A : Finset P3}
    (hA : ∀ u ∈ A, 1 ≤ u.x + u.y + u.z ∧ 2 * (u.x + u.y + u.z) < D) :
    ∃ M : LoopyMatching (simplex D),
      M.S = A ∪ A.image (simplexShift D) ∧ M.S.card = 2 * A.card := by
  classical
  have hhalf : ∀ u ∈ A, u.x + u.y + u.z ≤ D / 2 := by
    intro u hu
    have := (hA u hu).2
    omega
  have hdeg1 : ∀ u ∈ A, 1 ≤ u.x + u.y + u.z := fun u hu => (hA u hu).1
  have hlt : ∀ u ∈ A, 2 * (u.x + u.y + u.z) < D := fun u hu => (hA u hu).2
  have hnotmemA_shift : ∀ u ∈ A, simplexShift D u ∉ A := by
    intro u hu hmem
    have hdu := simplexShift_deg (hhalf u hu)
    have h2 : 2 * ((simplexShift D u).x + (simplexShift D u).y + (simplexShift D u).z) < D :=
      hlt (simplexShift D u) hmem
    simp only [simplexShift, P3.x, P3.y, P3.z] at hdu h2
    omega
  have hinjOn : Set.InjOn (simplexShift D) (A : Set P3) := simplexShift_injOn hhalf
  let B : Finset P3 := A.image (simplexShift D)
  let inv : P3 → P3 := fun w =>
    if h : ∃ u ∈ A, simplexShift D u = w then Classical.choose h else w
  have hinv_mem : ∀ w (h : ∃ u ∈ A, simplexShift D u = w), inv w ∈ A := by
    intro w h
    have hspec := Classical.choose_spec h
    simp only [inv, dif_pos h]
    exact hspec.1
  have hinv_eq : ∀ w (h : ∃ u ∈ A, simplexShift D u = w), simplexShift D (inv w) = w := by
    intro w h
    have hspec := Classical.choose_spec h
    simp only [inv, dif_pos h]
    exact hspec.2
  let P : P3 → P3 := fun w => if w ∈ A then simplexShift D w else inv w
  let S : Finset P3 := A ∪ B
  have hmemB_shift : ∀ u ∈ A, simplexShift D u ∈ B := by
    intro u hu
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  refine ⟨{
    S := S
    partner := P
    hS := ?_
    hS0 := ?_
    hpartner := ?_
    hinvol := ?_
    hsum := ?_ }, rfl, ?_⟩
  · intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hwA | hwB
    · rw [mem_simplex]
      have := hhalf w hwA
      omega
    · rw [Finset.mem_image] at hwB
      obtain ⟨u, hu, rfl⟩ := hwB
      exact simplexShift_mem (hhalf u hu)
  · intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hwA | hwB
    · intro h0
      have := hdeg1 w hwA
      rw [h0] at this
      simp [pzero] at this
    · rw [Finset.mem_image] at hwB
      obtain ⟨u, hu, rfl⟩ := hwB
      have hu1 := hdeg1 u hu
      have h2 := hlt u hu
      have hdu := simplexShift_deg (hhalf u hu)
      have hpos : 1 ≤ D - (u.x + u.y + u.z) := by omega
      exact simplexShift_not_pzero (hhalf u hu) hpos
  · intro w hw
    by_cases hwA : w ∈ A
    · simp only [P, hwA, if_true]
      exact Finset.mem_union_right _ (hmemB_shift w hwA)
    · have hwB : w ∈ B := by
        rw [Finset.mem_union] at hw
        exact hw.resolve_left hwA
      have hw' : w ∈ A.image (simplexShift D) := hwB
      rw [Finset.mem_image] at hw'
      obtain ⟨u, hu, huw⟩ := hw'
      have h : ∃ u ∈ A, simplexShift D u = w := ⟨u, hu, huw⟩
      have hwA' : w ∉ A := by
        intro hmem
        apply hnotmemA_shift u hu
        rw [huw]
        exact hmem
      simp only [P, hwA', if_false]
      exact Finset.mem_union_left _ (hinv_mem w h)
  · intro w hw
    by_cases hwA : w ∈ A
    · -- w ∈ A, partner w = shift w; then partner (shift w) = w
      have hPw : P w = simplexShift D w := by simp [P, hwA]
      rw [hPw]
      have hnotA : simplexShift D w ∉ A := hnotmemA_shift w hwA
      have h : ∃ u ∈ A, simplexShift D u = simplexShift D w := ⟨w, hwA, rfl⟩
      have hP2 : P (simplexShift D w) = inv (simplexShift D w) := by simp [P, hnotA]
      rw [hP2]
      -- inv (shift w) = w
      have hspec := Classical.choose_spec h
      have hinvEq : inv (simplexShift D w) = Classical.choose h := by
        simp [inv, h]
      rw [hinvEq]
      have hval : simplexShift D (Classical.choose h) = simplexShift D w := hspec.2
      have hchooseA : Classical.choose h ∈ A := hspec.1
      have := hinjOn (Finset.mem_coe.mpr hchooseA) (Finset.mem_coe.mpr hwA) hval
      exact this
    · -- w ∈ B
      have hwB : w ∈ B := by
        rw [Finset.mem_union] at hw
        exact hw.resolve_left hwA
      have hw' : w ∈ A.image (simplexShift D) := hwB
      rw [Finset.mem_image] at hw'
      obtain ⟨u, hu, huw⟩ := hw'
      have h : ∃ u ∈ A, simplexShift D u = w := ⟨u, hu, huw⟩
      have hwA' : w ∉ A := by
        intro hmem
        apply hnotmemA_shift u hu
        rw [huw]
        exact hmem
      have hPw : P w = inv w := by simp [P, hwA']
      rw [hPw]
      have hinv : inv w = Classical.choose h := by simp only [inv, dif_pos h]
      rw [hinv]
      have hchooseA : Classical.choose h ∈ A := (Classical.choose_spec h).1
      have hchooseEq : simplexShift D (Classical.choose h) = w := (Classical.choose_spec h).2
      have hPu : P (Classical.choose h) = simplexShift D (Classical.choose h) := by
        simp [P, hchooseA]
      rw [hPu, hchooseEq]
  · intro w hw
    by_cases hwA : w ∈ A
    · have hPw : P w = simplexShift D w := by simp [P, hwA]
      rw [hPw]
      exact simplexShift_sum_mem (hhalf w hwA)
    · have hwB : w ∈ B := by
        rw [Finset.mem_union] at hw
        exact hw.resolve_left hwA
      have hw' : w ∈ A.image (simplexShift D) := hwB
      rw [Finset.mem_image] at hw'
      obtain ⟨u, hu, huw⟩ := hw'
      have h : ∃ u ∈ A, simplexShift D u = w := ⟨u, hu, huw⟩
      have hwA' : w ∉ A := by
        intro hmem
        apply hnotmemA_shift u hu
        rw [huw]
        exact hmem
      have hPw : P w = inv w := by simp [P, hwA']
      rw [hPw]
      have hinv : inv w = Classical.choose h := by simp only [inv, dif_pos h]
      rw [hinv]
      have hchooseA : Classical.choose h ∈ A := (Classical.choose_spec h).1
      have hchooseEq : simplexShift D (Classical.choose h) = w := (Classical.choose_spec h).2
      have hmem := simplexShift_sum_mem (hhalf (Classical.choose h) hchooseA)
      have heq' : padd w (Classical.choose h)
          = padd (Classical.choose h) (simplexShift D (Classical.choose h)) := by
        rw [padd_comm, hchooseEq]
      rw [heq']
      exact hmem
  · -- card of S
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      rw [Finset.mem_image] at hwB
      obtain ⟨u, hu, huw⟩ := hwB
      apply hnotmemA_shift u hu
      rw [huw]
      exact hwA
    change S.card = 2 * A.card
    rw [show S = A ∪ B from rfl, Finset.card_union_of_disjoint hdisj]
    have hBcard : B.card = A.card := by
      apply Finset.card_image_of_injOn
      exact hinjOn
    rw [hBcard]
    omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Total degree `|u| = u.x + u.y + u.z` of a monomial `u : P3`.
def mxDeg (u : P3) : ℕ := u.x + u.y + u.z

-- Degree additivity under monomial multiplication.
lemma mxDeg_padd (u v : P3) : mxDeg (padd u v) = mxDeg u + mxDeg v := by
  unfold mxDeg padd
  simp only [P3.x, P3.y, P3.z]
  omega

-- A nonzero monomial has positive degree.
lemma mxDeg_pos {u : P3} (h : u ≠ pzero) : 1 ≤ mxDeg u := by
  by_contra hlt
  have h0 : mxDeg u = 0 := by omega
  unfold mxDeg at h0
  have hx : u.x = 0 := by omega
  have hy : u.y = 0 := by omega
  have hz : u.z = 0 := by omega
  exact h (P3.ext' hx hy hz)

-- Degree zero characterises the origin.
lemma mxDeg_eq_zero {u : P3} : mxDeg u = 0 ↔ u = pzero := by
  unfold mxDeg
  constructor
  · intro h
    have hx : u.x = 0 := by omega
    have hy : u.y = 0 := by omega
    have hz : u.z = 0 := by omega
    exact P3.ext' hx hy hz
  · intro h; rw [h]; simp [pzero]

-- The set of looped vertices of `G(Δ_D)`: nonzero points of degree `≤ D/2`.
noncomputable def loopedSet (D : ℕ) : Finset P3 :=
  (simplex D).filter (fun u => 1 ≤ mxDeg u ∧ mxDeg u ≤ D / 2)

-- Membership in `loopedSet D`.
lemma mem_loopedSet {D : ℕ} {u : P3} :
    u ∈ loopedSet D ↔ u ∈ simplex D ∧ 1 ≤ mxDeg u ∧ mxDeg u ≤ D / 2 := by
  unfold loopedSet
  rw [Finset.mem_filter]

-- The set of unlooped vertices of `G(Δ_D)`: points of degree `> D/2` and `≤ D-1`.
noncomputable def unloopedSet (D : ℕ) : Finset P3 :=
  (simplex D).filter (fun u => D / 2 < mxDeg u ∧ mxDeg u ≤ D - 1)

-- Membership in `unloopedSet D`.
lemma mem_unloopedSet {D : ℕ} {u : P3} :
    u ∈ unloopedSet D ↔ u ∈ simplex D ∧ D / 2 < mxDeg u ∧ mxDeg u ≤ D - 1 := by
  unfold unloopedSet
  rw [Finset.mem_filter]

-- For even `D = 2h`, the set of looped vertices of degree `≤ h-1`; these are
-- the looped vertices that can be paired with unlooped vertices.
noncomputable def evenLowSet (h : ℕ) : Finset P3 :=
  (simplex (2 * h)).filter (fun u => 1 ≤ mxDeg u ∧ mxDeg u ≤ h - 1)

-- Membership in `evenLowSet h`.
lemma mem_evenLowSet {h : ℕ} {u : P3} :
    u ∈ evenLowSet h ↔ u ∈ simplex (2 * h) ∧ 1 ≤ mxDeg u ∧ mxDeg u ≤ h - 1 := by
  unfold evenLowSet
  rw [Finset.mem_filter]

-- `loopedSet D` is the simplex `Δ_{D/2}` with the origin removed.
lemma loopedSet_eq (D : ℕ) : loopedSet D = (simplex (D / 2)).erase pzero := by
  ext u
  simp only [mem_loopedSet, Finset.mem_erase, mem_simplex, mxDeg]
  constructor
  · rintro ⟨hu, h1, h2⟩
    refine ⟨?_, by omega⟩
    intro h0
    rw [h0] at h1
    simp [pzero] at h1
  · rintro ⟨hne, h2⟩
    refine ⟨by omega, ?_, h2⟩
    by_contra hlt
    have h0 : mxDeg u = 0 := by unfold mxDeg; omega
    exact hne (mxDeg_eq_zero.mp h0)

-- Number of looped vertices: `Nat.choose (D/2 + 3) 3 - 1`.
lemma loopedSet_card (D : ℕ) :
    (loopedSet D).card = Nat.choose (D / 2 + 3) 3 - 1 := by
  rw [loopedSet_eq]
  have hmem : pzero ∈ simplex (D / 2) := (simplex_isDivset (D / 2)).1
  rw [Finset.card_erase_of_mem hmem, simplex_card]

-- For even `D = 2h` (`h ≥ 1`), the looped vertices split into `evenLowSet h`
-- and the degree-`h` shell `shell h`.
lemma loopedSet_even_split {h : ℕ} (hh : 1 ≤ h) :
    loopedSet (2 * h) = evenLowSet h ∪ shell h := by
  ext u
  simp only [mem_loopedSet, mem_evenLowSet, mem_shell, Finset.mem_union, mem_simplex, mxDeg]
  have hdiv : (2 * h) / 2 = h := by omega
  rw [hdiv]
  constructor
  · rintro ⟨hu, h1, h2⟩
    by_cases hdeg : u.x + u.y + u.z = h
    · right; exact hdeg
    · left; exact ⟨hu, h1, by omega⟩
  · rintro (⟨hu, h1, h2⟩ | hdeg)
    · exact ⟨by omega, h1, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩

-- `evenLowSet h` and the degree-`h` shell are disjoint.
lemma evenLowSet_disjoint_shell {h : ℕ} :
    Disjoint (evenLowSet h) (shell h) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_evenLowSet] at hu1
  rw [mem_shell] at hu2
  simp only [mxDeg] at hu1 hu2
  omega

-- Cardinality monotonicity for finset subsets (helper).
lemma card_filter_le_of_subset {α : Type*} [DecidableEq α] {S T : Finset α}
    (h : S ⊆ T) : S.card ≤ T.card := Finset.card_le_card h

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Every covered vertex of a loopy matching on `Δ_D` is either looped or
-- unlooped, because each endpoint has degree between `1` and `D-1`.
lemma loopyMatching_subset_looped_unlooped (D : ℕ) (M : LoopyMatching (simplex D)) :
    M.S ⊆ loopedSet D ∪ unloopedSet D := by
  intro u hu
  have huX : u ∈ simplex D := M.hS u hu
  have hu0 : u ≠ pzero := M.hS0 u hu
  have hpS : M.partner u ∈ M.S := M.hpartner u hu
  have hp0 : M.partner u ≠ pzero := M.hS0 _ hpS
  have h1 := mxDeg_pos hu0
  have h2 := mxDeg_pos hp0
  have hsum := M.hsum u hu
  rw [mem_simplex] at hsum
  change mxDeg (padd u (M.partner u)) ≤ D at hsum
  rw [mxDeg_padd] at hsum
  rw [Finset.mem_union]
  by_cases hle : mxDeg u ≤ D / 2
  · left
    rw [mem_loopedSet]
    exact ⟨huX, h1, hle⟩
  · right
    rw [mem_unloopedSet]
    exact ⟨huX, by omega, by omega⟩

-- Upper bound `vm(Δ_{2h+1}) ≤ 2L` from the independence of the unlooped
-- vertices and the degree-sum constraint.
lemma vm_simplex_odd_le (h : ℕ) :
    vm (simplex (2 * h + 1)) ≤ 2 * (Nat.choose (h + 3) 3 - 1) := by
  apply vm_le_of_forall
  intro M
  let D := 2 * h + 1
  have hsub := loopyMatching_subset_looped_unlooped D M
  have hDhalf : D / 2 = h := by omega
  let B := M.S.filter (fun u => u ∈ unloopedSet D)
  have hBmaps : Set.MapsTo (fun u => M.partner u) (B : Set P3) (loopedSet D : Set P3) := by
    intro u hu
    have huB : u ∈ M.S ∧ u ∈ unloopedSet D :=
      Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    have huS := huB.1
    have huU := huB.2
    rw [mem_unloopedSet] at huU
    have hpartS := M.hpartner u huS
    have hpart0 := M.hS0 (M.partner u) hpartS
    have hpart1 := mxDeg_pos hpart0
    have hsum := M.hsum u huS
    rw [mem_simplex] at hsum
    change mxDeg (padd u (M.partner u)) ≤ D at hsum
    rw [mxDeg_padd] at hsum
    have hle : mxDeg (M.partner u) ≤ D / 2 := by
      have := huU.2.1
      omega
    exact Finset.mem_coe.mpr (mem_loopedSet.mpr ⟨M.hS _ hpartS, hpart1, by omega⟩)
  have hBle : B.card ≤ (loopedSet D).card := by
    apply Finset.card_le_card_of_injOn (fun u => M.partner u) hBmaps
    intro u hu v hv huv
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hvS : v ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    dsimp only at huv
    calc u = M.partner (M.partner u) := (M.hinvol u huS).symm
      _ = M.partner (M.partner v) := by rw [huv]
      _ = v := M.hinvol v hvS
  let R := M.S.filter (fun u => u ∉ unloopedSet D)
  have hRle : R.card ≤ (loopedSet D).card := by
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases Finset.mem_union.mp (hsub hu.1) with hL | hU
    · exact hL
    · exact absurd hU hu.2
  have hpart : B.card + R.card = M.S.card :=
    Finset.card_filter_add_card_filter_not (s := M.S) (p := fun u => u ∈ unloopedSet D)
  have hL := loopedSet_card D
  rw [hDhalf] at hL
  omega

-- Upper bound `vm(Δ_{2h}) ≤ 2L - C(h+2,2)` for `h ≥ 1`: unlooped vertices can
-- only be paired with looped vertices of degree `≤ h-1`.
lemma vm_simplex_even_le {h : ℕ} (hh : 1 ≤ h) :
    vm (simplex (2 * h)) ≤ 2 * (Nat.choose (h + 3) 3 - 1) - Nat.choose (h + 2) 2 := by
  apply vm_le_of_forall
  intro M
  let D := 2 * h
  have hsub := loopyMatching_subset_looped_unlooped D M
  have hDhalf : D / 2 = h := by omega
  let B := M.S.filter (fun u => u ∈ unloopedSet D)
  have hBmaps : Set.MapsTo (fun u => M.partner u) (B : Set P3) (evenLowSet h : Set P3) := by
    intro u hu
    have huB : u ∈ M.S ∧ u ∈ unloopedSet D :=
      Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    have huS := huB.1
    have huU := huB.2
    rw [mem_unloopedSet] at huU
    have hpartS := M.hpartner u huS
    have hpart0 := M.hS0 (M.partner u) hpartS
    have hpart1 := mxDeg_pos hpart0
    have hsum := M.hsum u huS
    rw [mem_simplex] at hsum
    change mxDeg (padd u (M.partner u)) ≤ D at hsum
    rw [mxDeg_padd] at hsum
    have hle : mxDeg (M.partner u) ≤ h - 1 := by
      have := huU.2.1
      omega
    exact Finset.mem_coe.mpr (mem_evenLowSet.mpr ⟨M.hS _ hpartS, hpart1, hle⟩)
  have hBle : B.card ≤ (evenLowSet h).card := by
    apply Finset.card_le_card_of_injOn (fun u => M.partner u) hBmaps
    intro u hu v hv huv
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hvS : v ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    dsimp only at huv
    calc u = M.partner (M.partner u) := (M.hinvol u huS).symm
      _ = M.partner (M.partner v) := by rw [huv]
      _ = v := M.hinvol v hvS
  let R := M.S.filter (fun u => u ∉ unloopedSet D)
  have hRle : R.card ≤ (loopedSet D).card := by
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases Finset.mem_union.mp (hsub hu.1) with hL | hU
    · exact hL
    · exact absurd hU hu.2
  have hpart : B.card + R.card = M.S.card :=
    Finset.card_filter_add_card_filter_not (s := M.S) (p := fun u => u ∈ unloopedSet D)
  have hL := loopedSet_card D
  rw [hDhalf] at hL
  have hH := shell_card_choose h
  have hsplit : loopedSet D = evenLowSet h ∪ shell h := by
    rw [show D = 2 * h from rfl]
    exact loopedSet_even_split hh
  have hdisj : Disjoint (evenLowSet h) (shell h) := evenLowSet_disjoint_shell
  have hcardSplit : (loopedSet D).card = (evenLowSet h).card + (shell h).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Adding a disjoint set of looped vertices to an existing loopy matching.
lemma loopyMatching_add_loops {X : Finset P3} (M : LoopyMatching X) (H : Finset P3)
    (hHX : H ⊆ X) (hH0 : ∀ u ∈ H, u ≠ pzero)
    (hloop : ∀ u ∈ H, padd u u ∈ X)
    (hdisj : Disjoint M.S H) :
    ∃ M' : LoopyMatching X, M'.S = M.S ∪ H ∧ M'.S.card = M.S.card + H.card := by
  classical
  let P : P3 → P3 := fun w => if w ∈ M.S then M.partner w else w
  have hPmem : ∀ w ∈ M.S, P w = M.partner w := by
    intro w hw; simp [P, hw]
  have hPnot : ∀ w, w ∉ M.S → P w = w := by
    intro w hw; simp [P, hw]
  have hPS : ∀ w ∈ M.S, M.partner w ∈ M.S := fun w hw => M.hpartner w hw
  refine ⟨{
    S := M.S ∪ H
    partner := P
    hS := ?_
    hS0 := ?_
    hpartner := ?_
    hinvol := ?_
    hsum := ?_ }, rfl, ?_⟩
  · intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hwS | hwH
    · exact M.hS w hwS
    · exact hHX hwH
  · intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hwS | hwH
    · exact M.hS0 w hwS
    · exact hH0 w hwH
  · intro w hw
    rw [Finset.mem_union] at hw ⊢
    by_cases hwS : w ∈ M.S
    · left
      rw [hPmem w hwS]
      exact hPS w hwS
    · have hwH : w ∈ H := hw.resolve_left hwS
      right
      rw [hPnot w hwS]
      exact hwH
  · intro w hw
    rw [Finset.mem_union] at hw
    by_cases hwS : w ∈ M.S
    · have hpS : M.partner w ∈ M.S := hPS w hwS
      rw [hPmem w hwS, hPmem (M.partner w) hpS]
      exact M.hinvol w hwS
    · have hwH : w ∈ H := hw.resolve_left hwS
      rw [hPnot w hwS]
      have hwS' : w ∉ M.S := hwS
      rw [hPnot w hwS']
  · intro w hw
    rw [Finset.mem_union] at hw
    by_cases hwS : w ∈ M.S
    · rw [hPmem w hwS]
      exact M.hsum w hwS
    · have hwH : w ∈ H := hw.resolve_left hwS
      rw [hPnot w hwS]
      exact hloop w hwH
  · change (M.S ∪ H).card = M.S.card + H.card
    exact Finset.card_union_of_disjoint hdisj

-- Lower bound `2L ≤ vm(Δ_{2h+1})`: the reflection map on the full looped set
-- produces a matching covering `2L` vertices.
lemma vm_simplex_odd_ge (h : ℕ) :
    2 * (Nat.choose (h + 3) 3 - 1) ≤ vm (simplex (2 * h + 1)) := by
  let D := 2 * h + 1
  let A := loopedSet D
  have hA : ∀ u ∈ A, 1 ≤ u.x + u.y + u.z ∧ 2 * (u.x + u.y + u.z) < D := by
    intro u hu
    rw [show A = loopedSet D from rfl] at hu
    rw [mem_loopedSet] at hu
    have hDhalf : D / 2 = h := by omega
    have h2 := hu.2.2
    rw [hDhalf] at h2
    constructor
    · have := hu.2.1; unfold mxDeg at this; exact this
    · change 2 * mxDeg u < D
      omega
  obtain ⟨M, hMS, hMcard⟩ := shift_matching hA
  have hle := le_vm M
  rw [hMcard] at hle
  have hAcard : A.card = Nat.choose (h + 3) 3 - 1 := by
    have := loopedSet_card D
    have hDhalf : D / 2 = h := by omega
    rw [hDhalf] at this
    exact this
  rw [hAcard] at hle
  omega

-- Lower bound `2L - C(h+2,2) ≤ vm(Δ_{2h})`: reflect the vertices of degree
-- `≤ h-1` and add loops on the degree-`h` shell.
lemma vm_simplex_even_ge {h : ℕ} (hh : 1 ≤ h) :
    2 * (Nat.choose (h + 3) 3 - 1) - Nat.choose (h + 2) 2 ≤ vm (simplex (2 * h)) := by
  let A := evenLowSet h
  have hA : ∀ u ∈ A, 1 ≤ u.x + u.y + u.z ∧ 2 * (u.x + u.y + u.z) < 2 * h := by
    intro u hu
    rw [show A = evenLowSet h from rfl] at hu
    rw [mem_evenLowSet] at hu
    constructor
    · have := hu.2.1; unfold mxDeg at this; exact this
    · have := hu.2.2; unfold mxDeg at this; omega
  obtain ⟨M, hMS, hMcard⟩ := shift_matching hA
  let H := shell h
  have hHX : H ⊆ simplex (2 * h) := by
    intro u hu
    rw [mem_shell] at hu
    rw [mem_simplex]
    omega
  have hH0 : ∀ u ∈ H, u ≠ pzero := by
    intro u hu
    rw [mem_shell] at hu
    intro h0
    rw [h0] at hu
    simp [pzero] at hu
    omega
  have hloop : ∀ u ∈ H, padd u u ∈ simplex (2 * h) := by
    intro u hu
    rw [mem_shell] at hu
    rw [mem_simplex]
    unfold padd
    simp only [P3.x, P3.y, P3.z]
    omega
  have hdisj : Disjoint M.S H := by
    rw [Finset.disjoint_left]
    intro w hwM hwH
    rw [mem_shell] at hwH
    rw [hMS] at hwM
    rcases Finset.mem_union.mp hwM with hwA | hwShift
    · rw [show A = evenLowSet h from rfl] at hwA
      rw [mem_evenLowSet] at hwA
      have := hwA.2.2
      unfold mxDeg at this
      omega
    · rw [Finset.mem_image] at hwShift
      obtain ⟨u, huA, huw⟩ := hwShift
      rw [show A = evenLowSet h from rfl] at huA
      rw [mem_evenLowSet] at huA
      have hu_le : mxDeg u ≤ h - 1 := huA.2.2
      have hhalf2 : (2 * h) / 2 = h := by omega
      have harg : u.x + u.y + u.z ≤ (2 * h) / 2 := by
        rw [hhalf2]
        unfold mxDeg at hu_le
        omega
      have hdeg := simplexShift_deg (D := 2 * h) (u := u) harg
      rw [huw] at hdeg
      unfold mxDeg at hu_le
      omega
  obtain ⟨M2, hM2S, hM2card⟩ := loopyMatching_add_loops M H hHX hH0 hloop hdisj
  have hle := le_vm M2
  rw [hM2card, hMcard] at hle
  -- relate cards
  have hAcard : A.card + H.card = Nat.choose (h + 3) 3 - 1 := by
    have hsplit : loopedSet (2 * h) = evenLowSet h ∪ shell h := loopedSet_even_split hh
    have hdisj2 : Disjoint (evenLowSet h) (shell h) := evenLowSet_disjoint_shell
    have hcard : (loopedSet (2 * h)).card = (evenLowSet h).card + (shell h).card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj2]
    have hL := loopedSet_card (2 * h)
    have hhalf : (2 * h) / 2 = h := by omega
    rw [hhalf] at hL
    rw [show A = evenLowSet h from rfl, show H = shell h from rfl]
    omega
  have hHcard : H.card = Nat.choose (h + 2) 2 := by
    rw [show H = shell h from rfl]
    exact shell_card_choose h
  omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- `vm(Δ_0) = 0`: the simplex `Δ_0 = {0}` has no vertices.
lemma vm_simplex_zero : vm (simplex 0) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  apply vm_le_of_forall
  intro M
  have hSempty : M.S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have huX := M.hS u hu
    rw [mem_simplex] at huX
    have hx : u.x = 0 := by omega
    have hy : u.y = 0 := by omega
    have hz : u.z = 0 := by omega
    exact M.hS0 u hu (P3.ext' hx hy hz)
  rw [hSempty]; simp

-- `vm(Δ_1) = 0`: every nonzero point of `Δ_1` is a maximal monomial.
lemma vm_simplex_one : vm (simplex 1) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  apply vm_le_of_forall
  intro M
  have hSempty : M.S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have huX := M.hS u hu
    have hu0 := M.hS0 u hu
    have hpS := M.hpartner u hu
    have hp0 := M.hS0 _ hpS
    have hsum := M.hsum u hu
    rw [mem_simplex] at hsum
    change mxDeg (padd u (M.partner u)) ≤ 1 at hsum
    rw [mxDeg_padd] at hsum
    have h1 := mxDeg_pos hu0
    have h2 := mxDeg_pos hp0
    omega
  rw [hSempty]; simp

-- **Exact simplex matching formula (part of `prop:exact-simplex`).**
-- With `L = Nat.choose (D/2 + 3) 3 - 1`, `vm(Δ_D) = 2L - C(D/2+2,2)` for even
-- `D` and `vm(Δ_D) = 2L` for odd `D`.
theorem prop_exact_simplex_vm (D : ℕ) :
    vm (simplex D) =
      if Even D then 2 * (Nat.choose (D / 2 + 3) 3 - 1) - Nat.choose (D / 2 + 2) 2
      else 2 * (Nat.choose (D / 2 + 3) 3 - 1) := by
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst hD0
    rw [if_pos (show Even 0 from ⟨0, rfl⟩), vm_simplex_zero]
    norm_num
  · rcases Nat.even_or_odd D with hEven | hOdd
    · obtain ⟨h, rfl⟩ := hEven
      have hD2 : h + h = 2 * h := by omega
      rw [hD2]
      have hh : 1 ≤ h := by omega
      rw [if_pos (show Even (2 * h) from ⟨h, by omega⟩)]
      have hDhalf : (2 * h) / 2 = h := by omega
      rw [hDhalf]
      exact le_antisymm (vm_simplex_even_le hh) (vm_simplex_even_ge hh)
    · obtain ⟨h, rfl⟩ := hOdd
      have hneven : ¬ Even (2 * h + 1) := by
        rintro ⟨k, hk⟩
        omega
      rw [if_neg hneven]
      have hDhalf : (2 * h + 1) / 2 = h := by omega
      rw [hDhalf]
      exact le_antisymm (vm_simplex_odd_le h) (vm_simplex_odd_ge h)

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Closed form `6 * Nat.choose n 3 = n(n-1)(n-2)` for `n ≥ 3`.
lemma six_mul_choose3 (n : ℕ) (hn : 3 ≤ n) :
    6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  have h3 := Nat.choose_succ_right_eq n 2
  have h2 := Nat.choose_succ_right_eq n 1
  have h1 : Nat.choose n 1 = n := Nat.choose_one_right n
  rw [h1] at h2
  calc 6 * n.choose 3 = (n.choose 3 * 3) * 2 := by ring
    _ = (n.choose 2 * (n - 2)) * 2 := by rw [h3]
    _ = (n.choose 2 * 2) * (n - 2) := by ring
    _ = (n * (n - 1)) * (n - 2) := by rw [h2]
    _ = n * (n - 1) * (n - 2) := by ring

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Closed form `2 * Nat.choose n 2 = n(n-1)`.
lemma two_mul_choose2 (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  exact Nat.mul_div_cancel' hd

-- The number of degree-one points in `Δ_D`, `D ≥ 1`, is `3`.
lemma simplex_n1 (D : ℕ) (hD : 1 ≤ D) : n1 (simplex D) = 3 := by
  unfold n1
  have hset : (simplex D).filter (fun u => u.x + u.y + u.z = 1) =
      ({⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩} : Finset P3) := by
    ext u
    rw [Finset.mem_filter, mem_simplex]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hdeg⟩
      by_cases hx0 : u.x = 0
      · by_cases hy0 : u.y = 0
        · have hz1 : u.z = 1 := by omega
          right; right; exact P3.ext' hx0 hy0 hz1
        · have hy1 : u.y = 1 := by omega
          have hz0 : u.z = 0 := by omega
          right; left; exact P3.ext' hx0 hy1 hz0
      · have hx1 : u.x = 1 := by omega
        have hy0 : u.y = 0 := by omega
        have hz0 : u.z = 0 := by omega
        left; exact P3.ext' hx1 hy0 hz0
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
  rw [hset]
  decide

-- For `D ≥ 1`, the number of points of degree at least two in `Δ_D` is
-- `Nat.choose (D+3) 3 - 4`.
lemma simplex_Dcount (D : ℕ) (hD : 1 ≤ D) :
    Dcount (simplex D) = Nat.choose (D + 3) 3 - 4 := by
  have hpart := card_degree_partition (simplex_isDivset D)
  rw [simplex_n1 D hD, simplex_card D] at hpart
  omega

-- The explicit polynomial inequality giving wildness of `Δ_{2h+1}` for `h ≥ 1`.
lemma simplex_wild_odd_ineq (h : ℕ) (hh : 1 ≤ h) :
    4 * (2 * (Nat.choose (h + 3) 3 - 1)) < 2 * (Nat.choose (2 * h + 1 + 3) 3 - 4) := by
  have hA := six_mul_choose3 (h + 3) (by omega)
  have hB := six_mul_choose3 (2 * h + 1 + 3) (by omega)
  simp only [show h + 3 - 1 = h + 2 by omega, show h + 3 - 2 = h + 1 by omega,
    show 2 * h + 1 + 3 - 1 = 2 * h + 3 by omega,
    show 2 * h + 1 + 3 - 2 = 2 * h + 2 by omega,
    show 2 * h + 1 + 3 = 2 * h + 4 by omega] at hA hB
  have hApos : 1 ≤ Nat.choose (h + 3) 3 := Nat.choose_pos (by omega)
  have hBge : 4 ≤ Nat.choose (2 * h + 4) 3 := by
    have hmono2 := Nat.choose_le_choose 3 (show 4 ≤ 2 * h + 4 by omega)
    have h43 : Nat.choose 4 3 = 4 := by norm_num
    rw [h43] at hmono2
    exact hmono2
  zify [hApos, hBge]
  nlinarith [hA, hB, hh]

-- The explicit polynomial inequality giving wildness of `Δ_{2h}` for `h ≥ 2`.
lemma simplex_wild_even_ineq (h : ℕ) (hh : 2 ≤ h) :
    4 * (2 * (Nat.choose (h + 3) 3 - 1) - Nat.choose (h + 2) 2)
      < 2 * (Nat.choose (2 * h + 3) 3 - 4) := by
  have hA := six_mul_choose3 (h + 3) (by omega)
  have hB := six_mul_choose3 (2 * h + 3) (by omega)
  have hC := two_mul_choose2 (h + 2)
  simp only [show h + 3 - 1 = h + 2 by omega, show h + 3 - 2 = h + 1 by omega,
    show 2 * h + 3 - 1 = 2 * h + 2 by omega,
    show 2 * h + 3 - 2 = 2 * h + 1 by omega,
    show h + 2 - 1 = h + 1 by omega] at hA hB hC
  have hApos : 1 ≤ Nat.choose (h + 3) 3 := Nat.choose_pos (by omega)
  have hBge : 4 ≤ Nat.choose (2 * h + 3) 3 := by
    have hmono2 := Nat.choose_le_choose 3 (show 4 ≤ 2 * h + 3 by omega)
    have h43 : Nat.choose 4 3 = 4 := by norm_num
    rw [h43] at hmono2
    exact hmono2
  have hX : Nat.choose (h + 2) 2 ≤ 2 * (Nat.choose (h + 3) 3 - 1) := by
    zify [hApos]
    nlinarith [hA, hC, hh]
  zify [hApos, hBge, hX]
  nlinarith [hA, hB, hC, hh]

-- **Wildness of the simplex (part of `prop:exact-simplex`).** For `D ≥ 3`,
-- `(n1(Δ_D)+1) vm(Δ_D) < 2 Dcount(Δ_D)`.
theorem prop_exact_simplex_wild (D : ℕ) (hD : 3 ≤ D) :
    (n1 (simplex D) + 1) * vm (simplex D) < 2 * Dcount (simplex D) := by
  have hD1 : 1 ≤ D := by omega
  rw [simplex_n1 D hD1, simplex_Dcount D hD1, prop_exact_simplex_vm D]
  have h31 : 3 + 1 = 4 := by norm_num
  rw [h31]
  rcases Nat.even_or_odd D with hEven | hOdd
  · obtain ⟨h, rfl⟩ := hEven
    have hD2 : h + h = 2 * h := by omega
    rw [hD2]
    have hh : 2 ≤ h := by omega
    have hDhalf : (2 * h) / 2 = h := by omega
    rw [if_pos (show Even (2 * h) from ⟨h, by omega⟩), hDhalf]
    exact simplex_wild_even_ineq h hh
  · obtain ⟨h, rfl⟩ := hOdd
    have hneven : ¬ Even (2 * h + 1) := by
      rintro ⟨k, hk⟩
      omega
    have hDhalf : (2 * h + 1) / 2 = h := by omega
    rw [if_neg hneven, hDhalf]
    have hh : 1 ≤ h := by omega
    exact simplex_wild_odd_ineq h hh

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Elementary bound `Nat.choose n 3 ≤ n³ / 6` (in `ℝ`).
lemma choose3_le_cube (n : ℕ) (hn : 3 ≤ n) :
    (Nat.choose n 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
  have h6 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := six_mul_choose3 n hn
  have hle : 6 * Nat.choose n 3 ≤ n ^ 3 := by
    rw [h6]
    calc n * (n - 1) * (n - 2) ≤ n * n * n := by
          gcongr <;> omega
      _ = n ^ 3 := by ring
  have hle' : (6 : ℝ) * (Nat.choose n 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hle
  linarith

-- Elementary bound `(n-2)³ / 6 ≤ Nat.choose n 3` (in `ℝ`).
lemma cube_sub_two_le_choose3 (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℝ) - 2) ^ 3 / 6 ≤ (Nat.choose n 3 : ℝ) := by
  have h6 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := six_mul_choose3 n hn
  have hle : (n - 2) ^ 3 ≤ 6 * Nat.choose n 3 := by
    rw [h6]
    have h1 : n - 2 ≤ n := by omega
    have h2 : n - 2 ≤ n - 1 := by omega
    calc (n - 2) ^ 3 = (n - 2) * (n - 2) * (n - 2) := by ring
      _ ≤ n * (n - 1) * (n - 2) := by gcongr
  have hle' : (((n - 2 : ℕ) : ℝ)) ^ 3 ≤ (6 : ℝ) * (Nat.choose n 3 : ℝ) := by
    exact_mod_cast hle
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at hle'
  have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2eq] at hle'
  linarith

-- Elementary bound `Nat.choose n 2 ≤ n² / 2` (in `ℝ`).
lemma choose2_le_sq (n : ℕ) : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h := two_mul_choose2 n
  have hle : 2 * Nat.choose n 2 ≤ n ^ 2 := by
    rw [h]
    have : n - 1 ≤ n := by omega
    calc n * (n - 1) ≤ n * n := by gcongr
      _ = n ^ 2 := by ring
  have hle' : (2 : ℝ) * (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
  linarith

-- `Nat.choose (h+2) 2 ≤ 2*(Nat.choose (h+3) 3 - 1)` for `h ≥ 1`; this makes
-- the natural subtraction in the even formula harmless when casting to `ℝ`.
lemma choose2_le_two_mul_choose3_sub_one (h : ℕ) (hh : 1 ≤ h) :
    Nat.choose (h + 2) 2 ≤ 2 * (Nat.choose (h + 3) 3 - 1) := by
  have hA := six_mul_choose3 (h + 3) (by omega)
  have hC := two_mul_choose2 (h + 2)
  simp only [show h + 3 - 1 = h + 2 by omega, show h + 3 - 2 = h + 1 by omega,
    show h + 2 - 1 = h + 1 by omega] at hA hC
  have hApos : 1 ≤ Nat.choose (h + 3) 3 := Nat.choose_pos (by omega)
  zify [hApos]
  nlinarith [hA, hC, hh]

-- For `D ≥ 1`, the maximal monomials of `Δ_D` are exactly its degree-`D` points.
lemma corners_simplex {D : ℕ} (hD : 1 ≤ D) :
    corners (simplex D) = shell D := by
  ext u
  rw [mem_corners]
  constructor
  · rintro ⟨huX, hu0, hmax⟩
    rw [mem_shell]
    have hle : u.x + u.y + u.z ≤ D := mem_simplex.mp huX
    by_contra hne
    have hlt : u.x + u.y + u.z < D := by omega
    have hvX : (⟨u.x + 1, u.y, u.z⟩ : P3) ∈ simplex D := by
      rw [mem_simplex]
      simp only [P3.x, P3.y, P3.z]
      omega
    have hle' : ple u ⟨u.x + 1, u.y, u.z⟩ := by simp [ple]
    have heq := hmax _ hvX hle'
    have := congrArg P3.x heq
    simp only [P3.x] at this
    omega
  · intro hu
    rw [mem_shell] at hu
    have huX : u ∈ simplex D := by
      rw [mem_simplex]; omega
    have hu0 : u ≠ pzero := by
      intro h0
      rw [h0] at hu
      simp [pzero] at hu
      omega
    refine ⟨huX, hu0, ?_⟩
    intro v hvX huv
    rw [mem_simplex] at hvX
    rw [ple] at huv
    rcases huv with ⟨hx, hy, hz⟩
    apply P3.ext' <;> omega

-- The simplex has `Nat.choose (D+2) 2` maximal monomials.
lemma corners_simplex_card (D : ℕ) (hD : 1 ≤ D) :
    (corners (simplex D)).card = Nat.choose (D + 2) 2 := by
  rw [corners_simplex hD, shell_card_choose]

-- The number of vertices of `G(Δ_D)` is `Nat.choose (D+2) 3 - 1`.
lemma verts_simplex_card (D : ℕ) (hD : 1 ≤ D) :
    (verts (simplex D)).card = Nat.choose (D + 2) 3 - 1 := by
  have h := verts_card_add (simplex_isDivset D)
  rw [simplex_card D, corners_simplex_card D hD] at h
  have hpascal : Nat.choose (D + 3) 3 = Nat.choose (D + 2) 2 + Nat.choose (D + 2) 3 := by
    have := Nat.choose_succ_succ (D + 2) 2
    simpa [Nat.succ_eq_add_one] using this
  omega

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Basic bounds `2*(D/2) ≤ D ≤ 2*(D/2)+1` for the floor division by two.
lemma div2_bounds (D : ℕ) : 2 * (D / 2) ≤ D ∧ D ≤ 2 * (D / 2) + 1 := by
  have h := Nat.div_add_mod D 2
  have hlt := Nat.mod_lt D (by norm_num : 0 < 2)
  omega

-- Coarse upper bound `vm(Δ_D) ≤ 2 * Nat.choose (D/2+3) 3` in both parities.
lemma vm_simplex_le_two_mul_choose (D : ℕ) :
    vm (simplex D) ≤ 2 * Nat.choose (D / 2 + 3) 3 := by
  rw [prop_exact_simplex_vm D]
  by_cases h : Even D
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

-- Coarse lower bound `2*(Nat.choose (D/2+3) 3 - 1) - Nat.choose (D/2+2) 2 ≤ vm(Δ_D)`.
lemma vm_simplex_ge_choose (D : ℕ) :
    2 * (Nat.choose (D / 2 + 3) 3 - 1) - Nat.choose (D / 2 + 2) 2 ≤ vm (simplex D) := by
  rw [prop_exact_simplex_vm D]
  by_cases h : Even D
  · rw [if_pos h]
  · rw [if_neg h]
    exact Nat.sub_le _ _

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- Real upper bound `vm(Δ_D) ≤ (D+6)³ / 24` valid for all `D`.
lemma vm_simplex_real_le (D : ℕ) :
    (vm (simplex D) : ℝ) ≤ ((D : ℝ) + 6) ^ 3 / 24 := by
  let h := D / 2
  have hvm := vm_simplex_le_two_mul_choose D
  have hcast : (vm (simplex D) : ℝ) ≤ 2 * (Nat.choose (h + 3) 3 : ℝ) := by
    have h' : vm (simplex D) ≤ 2 * Nat.choose (D / 2 + 3) 3 := hvm
    exact_mod_cast h'
  have hchoose := choose3_le_cube (h + 3) (by omega)
  have hchoose' : (Nat.choose (h + 3) 3 : ℝ) ≤ ((h : ℝ) + 3) ^ 3 / 6 := by
    have hcast' : ((h + 3 : ℕ) : ℝ) = (h : ℝ) + 3 := by push_cast; ring
    rw [hcast'] at hchoose
    exact hchoose
  have hb := div2_bounds D
  have h2hD : (2 : ℝ) * (h : ℝ) ≤ (D : ℝ) := by exact_mod_cast hb.1
  have hhle : (h : ℝ) ≤ (D : ℝ) / 2 := by linarith
  have hbase : (h : ℝ) + 3 ≤ ((D : ℝ) + 6) / 2 := by linarith
  have hcube : ((h : ℝ) + 3) ^ 3 ≤ (((D : ℝ) + 6) / 2) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity) hbase
  have hpow : (((D : ℝ) + 6) / 2) ^ 3 = ((D : ℝ) + 6) ^ 3 / 8 := by ring
  rw [hpow] at hcube
  linarith

-- Real lower bound `(D-1)³/24 - 2 - (D+4)²/8 ≤ vm(Δ_D)` for `D ≥ 3`.
lemma vm_simplex_real_ge (D : ℕ) (hD : 3 ≤ D) :
    ((D : ℝ) - 1) ^ 3 / 24 - 2 - ((D : ℝ) + 4) ^ 2 / 8 ≤ (vm (simplex D) : ℝ) := by
  let h := D / 2
  have hh1 : 1 ≤ h := by omega
  have hvm := vm_simplex_ge_choose D
  have hX := choose2_le_two_mul_choose3_sub_one h hh1
  have hApos : 1 ≤ Nat.choose (h + 3) 3 := Nat.choose_pos (by omega)
  have hcast : ((2 * (Nat.choose (h + 3) 3 - 1) - Nat.choose (h + 2) 2 : ℕ) : ℝ)
      ≤ (vm (simplex D) : ℝ) := by
    have h' : (2 * (Nat.choose (h + 3) 3 - 1) - Nat.choose (h + 2) 2 : ℕ) ≤ vm (simplex D) := by
      simpa [h] using hvm
    exact_mod_cast h'
  have hsubcast : ((2 * (Nat.choose (h + 3) 3 - 1) - Nat.choose (h + 2) 2 : ℕ) : ℝ)
      = 2 * ((Nat.choose (h + 3) 3 : ℝ) - 1) - (Nat.choose (h + 2) 2 : ℝ) := by
    have h1 : ((Nat.choose (h + 3) 3 - 1 : ℕ) : ℝ) = (Nat.choose (h + 3) 3 : ℝ) - 1 := by
      rw [Nat.cast_sub hApos]; norm_num
    rw [Nat.cast_sub hX]
    push_cast
    rw [h1]
  have hch := cube_sub_two_le_choose3 (h + 3) (by omega)
  have hch' : ((h : ℝ) + 1) ^ 3 / 6 ≤ (Nat.choose (h + 3) 3 : ℝ) := by
    have hcast' : ((h + 3 : ℕ) : ℝ) = (h : ℝ) + 3 := by push_cast; ring
    rw [hcast'] at hch
    convert hch using 3
    ring
  have hch2 := choose2_le_sq (h + 2)
  have hch2' : (Nat.choose (h + 2) 2 : ℝ) ≤ ((h : ℝ) + 2) ^ 2 / 2 := by
    have hcast' : ((h + 2 : ℕ) : ℝ) = (h : ℝ) + 2 := by push_cast; ring
    rw [hcast'] at hch2
    exact hch2
  have hb := div2_bounds D
  have h2hD : (2 : ℝ) * (h : ℝ) ≤ (D : ℝ) := by exact_mod_cast hb.1
  have hD2h : (D : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast hb.2
  have hle1 : ((D : ℝ) - 1) ≤ 2 * (h : ℝ) := by linarith
  have hge0 : 0 ≤ (D : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hcube_le : ((D : ℝ) - 1) ^ 3 / 24 ≤ (h : ℝ) ^ 3 / 3 := by
    have hcube : ((D : ℝ) - 1) ^ 3 ≤ (2 * (h : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hge0 hle1 3
    have hdiv : (2 * (h : ℝ)) ^ 3 / 24 = (h : ℝ) ^ 3 / 3 := by ring
    have : ((D : ℝ) - 1) ^ 3 / 24 ≤ (2 * (h : ℝ)) ^ 3 / 24 := by linarith
    rw [hdiv] at this
    exact this
  have hhD : (h : ℝ) ≤ (D : ℝ) / 2 := by linarith
  have hsq2 : ((h : ℝ) + 2) ^ 2 / 2 ≤ ((D : ℝ) + 4) ^ 2 / 8 := by
    have hle2 : (h : ℝ) + 2 ≤ ((D : ℝ) + 4) / 2 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hle2 2
    have hpow : (((D : ℝ) + 4) / 2) ^ 2 = ((D : ℝ) + 4) ^ 2 / 4 := by ring
    rw [hpow] at hsq
    linarith
  have hcube1 : (h : ℝ) ^ 3 ≤ ((h : ℝ) + 1) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  have hch_weak : (h : ℝ) ^ 3 / 6 ≤ (Nat.choose (h + 3) 3 : ℝ) := by
    nlinarith [hch', hcube1]
  nlinarith [hcast, hsubcast, hch_weak, hch2', hcube_le, hsq2]

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open scoped BigOperators
noncomputable section

set_option linter.all false

-- For `D ≥ 3`, `G(Δ_D)` has at least one vertex.
lemma verts_simplex_card_pos (D : ℕ) (hD : 3 ≤ D) : 0 < (verts (simplex D)).card := by
  have hcard := verts_simplex_card D (by omega)
  have hmono := Nat.choose_le_choose 3 (show 4 ≤ D + 2 by omega)
  have h43 : Nat.choose 4 3 = 4 := by norm_num
  rw [h43] at hmono
  rw [hcard]
  omega

-- Real lower bound `D³/6 - 1 ≤ |V(G(Δ_D))|` for `D ≥ 3`.
lemma verts_simplex_real_ge (D : ℕ) (hD : 3 ≤ D) :
    (D : ℝ)^3 / 6 - 1 ≤ ((verts (simplex D)).card : ℝ) := by
  have hcard := verts_simplex_card D (by omega)
  have hpos : 1 ≤ Nat.choose (D + 2) 3 := Nat.choose_pos (by omega)
  have hcast : ((verts (simplex D)).card : ℝ) = (Nat.choose (D + 2) 3 : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub hpos]
    norm_num
  rw [hcast]
  have hch := cube_sub_two_le_choose3 (D + 2) (by omega)
  have hcast' : ((D + 2 : ℕ) : ℝ) = (D : ℝ) + 2 := by push_cast; ring
  rw [hcast'] at hch
  have hsub : (D : ℝ) + 2 - 2 = (D : ℝ) := by ring
  rw [hsub] at hch
  linarith

-- Real upper bound `|V(G(Δ_D))| ≤ (D+2)³/6` for `D ≥ 1`.
lemma verts_simplex_real_le (D : ℕ) (hD : 1 ≤ D) :
    ((verts (simplex D)).card : ℝ) ≤ ((D : ℝ) + 2)^3 / 6 := by
  have hcard := verts_simplex_card D hD
  have hpos : 1 ≤ Nat.choose (D + 2) 3 := Nat.choose_pos (by omega)
  have hcast : ((verts (simplex D)).card : ℝ) = (Nat.choose (D + 2) 3 : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub hpos]
    norm_num
  rw [hcast]
  have hch := choose3_le_cube (D + 2) (by omega)
  have hcast' : ((D + 2 : ℕ) : ℝ) = (D : ℝ) + 2 := by push_cast; ring
  rw [hcast'] at hch
  linarith

-- Quantitative upper comparison: `U(D) - 1/4 ≤ 174/D` for `D ≥ 3`.
lemma simplex_upper_diff_le (D : ℕ) (hD : 3 ≤ D) :
    (((D : ℝ) + 6)^3 / 24) / ((D : ℝ)^3 / 6 - 1) - 1 / 4 ≤ 174 / (D : ℝ) := by
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hden2 : (0 : ℝ) < (D : ℝ)^3 - 6 := by
    have hcube : (3 : ℝ)^3 ≤ (D : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hD3 3
    norm_num at hcube
    linarith
  field_simp [hden2.ne', hDpos.ne']
  nlinarith [hD3, sq_nonneg ((D : ℝ))]

-- `U(D) ≥ 1/4` for `D ≥ 3`.
lemma simplex_upper_nonneg (D : ℕ) (hD : 3 ≤ D) :
    0 ≤ (((D : ℝ) + 6)^3 / 24) / ((D : ℝ)^3 / 6 - 1) - 1 / 4 := by
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hden2 : (0 : ℝ) < (D : ℝ)^3 - 6 := by
    have hcube : (3 : ℝ)^3 ≤ (D : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hD3 3
    norm_num at hcube
    linarith
  field_simp [hden2.ne', hDpos.ne']
  nlinarith [hD3, sq_nonneg ((D : ℝ))]

-- Quantitative lower comparison: `1/4 - L(D) ≤ 38/D` for `D ≥ 10`.
lemma simplex_lower_diff_le (D : ℕ) (hD : 10 ≤ D) :
    1 / 4 - (((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8) / (((D : ℝ) + 2)^3 / 6)
      ≤ 38 / (D : ℝ) := by
  have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hden2 : (0 : ℝ) < ((D : ℝ) + 2)^3 := by positivity
  field_simp [hden2.ne', hDpos.ne']
  nlinarith [hD10, sq_nonneg ((D : ℝ)), pow_nonneg (by linarith : (0 : ℝ) ≤ D) 3]

-- `L(D) ≤ 1/4` for `D ≥ 10`.
lemma simplex_lower_quarter_nonneg (D : ℕ) (hD : 10 ≤ D) :
    0 ≤ 1 / 4 - (((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8) / (((D : ℝ) + 2)^3 / 6) := by
  have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hden2 : (0 : ℝ) < ((D : ℝ) + 2)^3 := by positivity
  field_simp [hden2.ne']
  nlinarith [hD10, sq_nonneg ((D : ℝ)), pow_nonneg (by linarith : (0 : ℝ) ≤ D) 3]

-- The lower-bound numerator is nonnegative for `D ≥ 10`.
lemma simplex_lower_num_nonneg (D : ℕ) (hD : 10 ≤ D) :
    0 ≤ ((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8 := by
  have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [hD10, sq_nonneg ((D : ℝ)), pow_nonneg (by linarith : (0 : ℝ) ≤ D) 3]

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open Filter Topology
open scoped BigOperators Topology
noncomputable section

set_option linter.all false

-- **Limit part of `prop:exact-simplex`.** `vm(G(Δ_D)) / |V(G(Δ_D))| → 1/4`
-- as `D → ∞`, by squeezing between the explicit real bounds `L(D)` and `U(D)`.
lemma prop_exact_simplex_limit :
    Filter.Tendsto (fun D : ℕ => (vm (simplex D) : ℝ) / ((verts (simplex D)).card : ℝ))
      Filter.atTop (𝓝 (1 / 4)) := by
  let U : ℕ → ℝ := fun D => (((D : ℝ) + 6)^3 / 24) / ((D : ℝ)^3 / 6 - 1)
  let L : ℕ → ℝ := fun D =>
    (((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8) / (((D : ℝ) + 2)^3 / 6)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 (1 / 4)) := by
    have hh : Filter.Tendsto (fun D : ℕ => (1 / 4 : ℝ) + 174 / (D : ℝ))
        Filter.atTop (𝓝 (1 / 4)) := by
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (174 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [Filter.eventually_ge_atTop 3] with D hD
      have h := simplex_upper_nonneg D hD
      have : (1 : ℝ) / 4 ≤ U D := by dsimp [U]; linarith
      exact this
    · filter_upwards [Filter.eventually_ge_atTop 3] with D hD
      have h := simplex_upper_diff_le D hD
      have : U D ≤ (1 : ℝ) / 4 + 174 / (D : ℝ) := by dsimp [U]; linarith
      exact this
  have hL : Filter.Tendsto L Filter.atTop (𝓝 (1 / 4)) := by
    have hg : Filter.Tendsto (fun D : ℕ => (1 / 4 : ℝ) - 38 / (D : ℝ))
        Filter.atTop (𝓝 (1 / 4)) := by
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (38 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds
    · filter_upwards [Filter.eventually_ge_atTop 10] with D hD
      have h := simplex_lower_diff_le D hD
      have : (1 : ℝ) / 4 - 38 / (D : ℝ) ≤ L D := by dsimp [L]; linarith
      exact this
    · filter_upwards [Filter.eventually_ge_atTop 10] with D hD
      have h := simplex_lower_quarter_nonneg D hD
      have : L D ≤ (1 : ℝ) / 4 := by dsimp [L]; linarith
      exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [Filter.eventually_ge_atTop 10] with D hD
    have hD3 : 3 ≤ D := by omega
    have hD1 : 1 ≤ D := by omega
    have hcardpos_nat := verts_simplex_card_pos D hD3
    have hcardpos : (0 : ℝ) < ((verts (simplex D)).card : ℝ) := by exact_mod_cast hcardpos_nat
    have hverts_le := verts_simplex_real_le D hD1
    have hA_nonneg := simplex_lower_num_nonneg D hD
    have hA_le := vm_simplex_real_ge D hD3
    have hden_pos : (0 : ℝ) < ((D : ℝ) + 2)^3 / 6 := by positivity
    have h1 : (((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8) / (((D : ℝ) + 2)^3 / 6)
        ≤ (((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8)
            / ((verts (simplex D)).card : ℝ) := by
      exact div_le_div_of_nonneg_left hA_nonneg hcardpos hverts_le
    have h2 : (((D : ℝ) - 1)^3 / 24 - 2 - ((D : ℝ) + 4)^2 / 8)
            / ((verts (simplex D)).card : ℝ)
        ≤ (vm (simplex D) : ℝ) / ((verts (simplex D)).card : ℝ) :=
      div_le_div_of_nonneg_right hA_le (le_of_lt hcardpos)
    exact le_trans h1 h2
  · filter_upwards [Filter.eventually_ge_atTop 3] with D hD
    have hvm_le := vm_simplex_real_le D
    have hUpper_nonneg : 0 ≤ (((D : ℝ) + 6)^3 / 24) := by positivity
    have hverts_ge := verts_simplex_real_ge D hD
    have hden_pos : (0 : ℝ) < (D : ℝ)^3 / 6 - 1 := by
      have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
      have hcube : (3 : ℝ)^3 ≤ (D : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hD3 3
      norm_num at hcube
      linarith
    exact div_le_div₀ hUpper_nonneg hvm_le hden_pos hverts_ge

end
end NumericalSemigroup.Paper33

namespace NumericalSemigroup.Paper33
open Filter Topology
open scoped BigOperators Topology
noncomputable section
set_option linter.all false

/-- **Proposition `prop:exact-simplex` (bundled).** The exact matching number of
the simplex `Δ_D = {u ∈ ℕ³ : |u| ≤ D}` (both parities), wildness for `D ≥ 3`,
and the limit `vm(G(Δ_D)) / |V(G(Δ_D))| → 1/4`. -/
theorem prop_exact_simplex :
    (∀ D : ℕ, vm (simplex D) =
      if Even D then 2 * (Nat.choose (D / 2 + 3) 3 - 1) - Nat.choose (D / 2 + 2) 2
      else 2 * (Nat.choose (D / 2 + 3) 3 - 1)) ∧
    (∀ D : ℕ, 3 ≤ D →
      (n1 (simplex D) + 1) * vm (simplex D) < 2 * Dcount (simplex D)) ∧
    Filter.Tendsto (fun D : ℕ => (vm (simplex D) : ℝ) / ((verts (simplex D)).card : ℝ))
      Filter.atTop (𝓝 (1 / 4)) :=
  ⟨prop_exact_simplex_vm, prop_exact_simplex_wild, prop_exact_simplex_limit⟩

/-- Corollary of `prop:exact-simplex`: the simplex `Δ_D` is wild in the sense
`margin (simplex D) < 0` for every `D ≥ 3`. -/
theorem prop_exact_simplex_margin_neg (D : ℕ) (hD : 3 ≤ D) : margin (simplex D) < 0 := by
  have hw := prop_exact_simplex_wild D hD
  have hn1 := simplex_n1 D (by omega)
  rw [hn1] at hw
  unfold margin
  rw [hn1]
  have hwZ : (((3 + 1) * vm (simplex D) : ℕ) : ℤ) < ((2 * Dcount (simplex D) : ℕ) : ℤ) := by
    exact_mod_cast hw
  push_cast at hwZ ⊢
  linarith

end
end NumericalSemigroup.Paper33
