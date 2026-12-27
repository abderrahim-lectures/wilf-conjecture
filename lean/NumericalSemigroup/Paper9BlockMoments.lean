import NumericalSemigroup.Paper9TwoBlockPositivity

open scoped BigOperators
open Finset
open NumericalSemigroup
open Polynomial

namespace NumericalSemigroup
namespace Paper9

/-! ## Base expansion of power sums -/

/-- A two-digit base-`B` expansion is unique. -/
lemma decode_base_two {B p q p' q' : ℕ} (hp : p < B) (hp' : p' < B)
    (h : p + B * q = p' + B * q') : p = p' ∧ q = q' := by
  have hmod := congrArg (fun x : ℕ => x % B) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt hp'] at hmod
  have hq : B * q = B * q' := by
    rw [hmod] at h
    exact Nat.add_left_cancel h
  have hB : 0 < B := by omega
  exact ⟨hmod, Nat.eq_of_mul_eq_mul_left hB hq⟩

/-- Three power sums are recovered from their base-`B` expansion. -/
lemma decode_base_three {B p1 p2 p3 q1 q2 q3 : ℕ}
    (hp1 : p1 < B) (hq1 : q1 < B) (hp2 : p2 < B) (hq2 : q2 < B)
    (h : p1 + B * p2 + B ^ 2 * p3 = q1 + B * q2 + B ^ 2 * q3) :
    p1 = q1 ∧ p2 = q2 ∧ p3 = q3 := by
  have h' : p1 + B * (p2 + B * p3) = q1 + B * (q2 + B * q3) := by
    nlinarith [h]
  have hfirst := decode_base_two hp1 hq1 h'
  have htail : p2 + B * p3 = q2 + B * q3 := hfirst.2
  have hsecond := decode_base_two hp2 hq2 htail
  exact ⟨hfirst.1, hsecond.1, hsecond.2⟩

/-! ## Power sums determine two- and three-multisets -/

/-- Monic cubic with roots `a,b,c`, expanded by its elementary symmetric
coefficients. -/
lemma cubic_expand (a b c : ℤ) :
    (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X -
        C (a * b * c) := by
  simp only [C_add, C_mul]
  ring

/-- The first three power sums determine a three-element multiset. -/
lemma multiset_eq_three_of_power_sums {u v : Multiset ℕ}
    (hu : u.card = 3) (hv : v.card = 3)
    (h1 : u.sum = v.sum)
    (h2 : (u.map (fun x => x ^ 2)).sum = (v.map (fun x => x ^ 2)).sum)
    (h3 : (u.map (fun x => x ^ 3)).sum = (v.map (fun x => x ^ 3)).sum) :
    u = v := by
  rcases Multiset.card_eq_three.mp hu with ⟨a, b, c, rfl⟩
  rcases Multiset.card_eq_three.mp hv with ⟨d, e, f, rfl⟩
  have h1N : a + b + c = d + e + f := by
    simpa [Multiset.sum_cons, Multiset.sum_singleton, add_assoc] using h1
  have h2N : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2 + e ^ 2 + f ^ 2 := by
    simpa [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, add_assoc] using h2
  have h3N : a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 + e ^ 3 + f ^ 3 := by
    simpa [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, add_assoc] using h3
  have h1Z : (a : ℤ) + (b : ℤ) + (c : ℤ) = (d : ℤ) + (e : ℤ) + (f : ℤ) := by
    exact_mod_cast h1N
  have h2Z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 =
      (d : ℤ) ^ 2 + (e : ℤ) ^ 2 + (f : ℤ) ^ 2 := by
    exact_mod_cast h2N
  have h3Z : (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + (c : ℤ) ^ 3 =
      (d : ℤ) ^ 3 + (e : ℤ) ^ 3 + (f : ℤ) ^ 3 := by
    exact_mod_cast h3N
  have h1sq := congrArg (fun x : ℤ => x ^ 2) h1Z
  have he2 : (a : ℤ) * (b : ℤ) + (a : ℤ) * (c : ℤ) + (b : ℤ) * (c : ℤ) =
      (d : ℤ) * (e : ℤ) + (d : ℤ) * (f : ℤ) + (e : ℤ) * (f : ℤ) := by
    nlinarith [h1sq, h2Z]
  have h1cube := congrArg (fun x : ℤ => x ^ 3) h1Z
  have he2mul := congrArg
    (fun x : ℤ => ((a : ℤ) + (b : ℤ) + (c : ℤ)) * x) he2
  rw [h1Z] at he2mul
  have he3 : (a : ℤ) * (b : ℤ) * (c : ℤ) = (d : ℤ) * (e : ℤ) * (f : ℤ) := by
    nlinarith [h1cube, h3Z, he2mul]
  let U : Multiset ℤ := {(a : ℤ), (b : ℤ), (c : ℤ)}
  let V : Multiset ℤ := {(d : ℤ), (e : ℤ), (f : ℤ)}
  have hpoly : (U.map (fun x => X - C x)).prod = (V.map (fun x => X - C x)).prod := by
    dsimp [U, V]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, ← mul_assoc]
    rw [cubic_expand, cubic_expand, h1Z, he2, he3]
  have hroots := congrArg Polynomial.roots hpoly
  have hUV : U = V := by
    simpa only [roots_multiset_prod_X_sub_C] using hroots
  have habs := congrArg (Multiset.map Int.natAbs) hUV
  dsimp [U, V] at habs
  simpa using habs

/-- Monic quadratic with roots `a,b`, expanded by its elementary symmetric
coefficients. -/
lemma quadratic_expand (a b : ℤ) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [C_add, C_mul]
  ring

/-- The first two power sums determine a two-element multiset. -/
lemma multiset_eq_two_of_power_sums {u v : Multiset ℕ}
    (hu : u.card = 2) (hv : v.card = 2)
    (h1 : u.sum = v.sum)
    (h2 : (u.map (fun x => x ^ 2)).sum = (v.map (fun x => x ^ 2)).sum) :
    u = v := by
  rcases Multiset.card_eq_two.mp hu with ⟨a, b, rfl⟩
  rcases Multiset.card_eq_two.mp hv with ⟨d, e, rfl⟩
  have h1N : a + b = d + e := by simpa using h1
  have h2N : a ^ 2 + b ^ 2 = d ^ 2 + e ^ 2 := by simpa using h2
  have h1Z : (a : ℤ) + (b : ℤ) = (d : ℤ) + (e : ℤ) := by exact_mod_cast h1N
  have h2Z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (d : ℤ) ^ 2 + (e : ℤ) ^ 2 := by
    exact_mod_cast h2N
  have h1sq := congrArg (fun x : ℤ => x ^ 2) h1Z
  have he2 : (a : ℤ) * (b : ℤ) = (d : ℤ) * (e : ℤ) := by
    nlinarith [h1sq, h2Z]
  let U : Multiset ℤ := {(a : ℤ), (b : ℤ)}
  let V : Multiset ℤ := {(d : ℤ), (e : ℤ)}
  have hpoly : (U.map (fun x => X - C x)).prod = (V.map (fun x => X - C x)).prod := by
    dsimp [U, V]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    rw [quadratic_expand, quadratic_expand, h1Z, he2]
  have hroots := congrArg Polynomial.roots hpoly
  have hUV : U = V := by
    simpa only [roots_multiset_prod_X_sub_C] using hroots
  have habs := congrArg (Multiset.map Int.natAbs) hUV
  dsimp [U, V] at habs
  simpa using habs

/-! ## Symmetric power sums and the moment polynomial -/

/-- The `k`th power sum of a symmetric power of natural indices. -/
def symPowSum {A : Finset ℕ} {n : ℕ} (k : ℕ) (s : Sym {x // x ∈ A} n) : ℕ :=
  (s.toMultiset.map (fun x => x.1 ^ k)).sum

/-- `symPowSum 1` agrees with `symSum`. -/
lemma symPowSum_one_eq_symSum {A : Finset ℕ} {n : ℕ} (s : Sym {x // x ∈ A} n) :
    symPowSum 1 s = symSum s := by
  unfold symPowSum symSum
  simp

/-- The moment function `i ↦ i + B i^2 + B^2 i^3`. -/
def momentValue (B i : ℕ) : ℕ := i + B * i ^ 2 + B ^ 2 * i ^ 3

/-- The moment function is strictly monotone. -/
lemma momentValue_strictMono (B : ℕ) : StrictMono (momentValue B) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have h3 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
  have hm2 := Nat.mul_le_mul_left B h2
  have hm3 := Nat.mul_le_mul_left (B ^ 2) h3
  unfold momentValue
  nlinarith

/-- The moment function is injective. -/
lemma momentValue_injective (B : ℕ) : Function.Injective (momentValue B) :=
  (momentValue_strictMono B).injective

/-- Sums of moment values over a subtype-valued multiset expand into the
three power sums. -/
lemma multiset_sum_momentValue {A : Finset ℕ} (B : ℕ)
    (u : Multiset {x // x ∈ A}) :
    (u.map (fun x => momentValue B x.1)).sum =
      (u.map Subtype.val).sum + B * (u.map (fun x => x.1 ^ 2)).sum +
        B ^ 2 * (u.map (fun x => x.1 ^ 3)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      unfold momentValue
      ring

/-- The symmetric version of the moment expansion. -/
lemma symSum_moment_map {r B : ℕ}
    (e : {x // x ∈ Finset.range r} →
      {y // y ∈ (Finset.range r).image (momentValue B)})
    (he : ∀ x, (e x).1 = momentValue B x.1)
    (s : Sym {x // x ∈ Finset.range r} 3) :
    symSum (Sym.map e s) =
      symPowSum 1 s + B * symPowSum 2 s + B ^ 2 * symPowSum 3 s := by
  unfold symSum symPowSum
  rw [Sym.coe_map, Multiset.map_map]
  change (s.toMultiset.map (fun x => (e x).1)).sum = _
  rw [show (s.toMultiset.map (fun x => (e x).1)) =
    (s.toMultiset.map (fun x => momentValue B x.1)) by
      apply Multiset.map_congr rfl
      intro x hx
      exact he x]
  simpa only [pow_one] using multiset_sum_momentValue B s.toMultiset

end Paper9
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper9

/-! ## Bounds for index power sums -/

/-- A bounded multiset has sum at most its cardinality times the bound. -/
lemma multiset_sum_le_card_mul_moments {u : Multiset ℕ} {N : ℕ}
    (h : ∀ x ∈ u, x ≤ N) : u.sum ≤ u.card * N := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
      have ha : a ≤ N := h a (Multiset.mem_cons_self a u)
      have ht : ∀ x ∈ u, x ≤ N := fun x hx => h x (Multiset.mem_cons_of_mem hx)
      have ih' := ih ht
      rw [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
      omega

/-- Every `k`th power sum over an `n`-multiset of indices below `r` is at
most `n*r^k`. -/
lemma symPowSum_le_card_mul {r n k : ℕ} (s : Sym {x // x ∈ Finset.range r} n) :
    symPowSum k s ≤ n * r ^ k := by
  unfold symPowSum
  have hbound : ∀ x ∈ s.toMultiset.map (fun x => x.1 ^ k), x ≤ r ^ k := by
    intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hir : i.1 ≤ r := Nat.le_of_lt (Finset.mem_range.mp i.2)
    exact Nat.pow_le_pow_left hir k
  have h := multiset_sum_le_card_mul_moments hbound
  rw [Multiset.card_map, (show s.toMultiset.card = n from s.property)] at h
  exact h

/-- Base `B = 10r^3` used for the three-moment construction. -/
def momentBase (r : ℕ) : ℕ := 10 * r ^ 3

/-- `3r < 10r^3` for positive `r`. -/
lemma three_mul_lt_momentBase {r : ℕ} (hr : 1 ≤ r) : 3 * r < momentBase r := by
  have hpow : r ^ 1 ≤ r ^ 3 := pow_le_pow_right hr (by omega)
  have hpos : 0 < r ^ 3 := pow_pos (by omega) 3
  simp only [pow_one] at hpow
  unfold momentBase
  nlinarith

/-- `3r^2 < 10r^3` for positive `r`. -/
lemma three_mul_sq_lt_momentBase {r : ℕ} (hr : 1 ≤ r) :
    3 * r ^ 2 < momentBase r := by
  have hpow : r ^ 2 ≤ r ^ 3 := pow_le_pow_right hr (by omega)
  have hpos : 0 < r ^ 3 := pow_pos (by omega) 3
  unfold momentBase
  nlinarith

/-- First power sums of index triples are proper base digits. -/
lemma symPowSum_one_lt_momentBase {r : ℕ} (hr : 1 ≤ r)
    (s : Sym {x // x ∈ Finset.range r} 3) : symPowSum 1 s < momentBase r := by
  have hle := symPowSum_le_card_mul (k := 1) s
  have hlt := three_mul_lt_momentBase hr
  simp only [pow_one] at hle
  exact lt_of_le_of_lt hle hlt

/-- Second power sums of index triples are proper base digits. -/
lemma symPowSum_two_lt_momentBase {r : ℕ} (hr : 1 ≤ r)
    (s : Sym {x // x ∈ Finset.range r} 3) : symPowSum 2 s < momentBase r := by
  have hle := symPowSum_le_card_mul (k := 2) s
  exact lt_of_le_of_lt hle (three_mul_sq_lt_momentBase hr)

/-! ## The explicit three-moment `B_3` sets -/

/-- `A_r^mom = {i+B i^2+B^2 i^3 : 0 ≤ i < r}` with `B=10r^3`. -/
def A_mom (r : ℕ) : Finset ℕ := (Finset.range r).image (momentValue (momentBase r))

/-- The explicit moment set has cardinality `r`. -/
lemma A_mom_card (r : ℕ) : (A_mom r).card = r := by
  classical
  rw [A_mom, Finset.card_image_of_injective _
    (momentValue_injective (momentBase r)), Finset.card_range]

/-- Zero belongs to every nonempty explicit moment set. -/
lemma A_mom_zero {r : ℕ} (hr : 0 < r) : 0 ∈ A_mom r := by
  classical
  rw [A_mom, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr hr, by simp [momentValue]⟩

/-- The explicit moment set is a `B_3` multiset set for every positive `r`;
in particular this includes the paper's range `r ≥ 3`. -/
lemma A_mom_isB3 {r : ℕ} (hr : 1 ≤ r) : IsB3 (A_mom r) := by
  classical
  let B := momentBase r
  let f := momentValue B
  have hf : Function.Injective f := momentValue_injective B
  let e := imageSubtypeEquiv (Finset.range r) f hf
  let E := Sym.equivCongr (n := 3) e
  intro s t hst
  apply E.symm.injective
  have he : ∀ x, (e x).1 = f x.1 := fun x => rfl
  have hs := symSum_moment_map e he (E.symm s)
  have ht := symSum_moment_map e he (E.symm t)
  have hse : Sym.map e (E.symm s) = s := E.apply_symm_apply s
  have hte : Sym.map e (E.symm t) = t := E.apply_symm_apply t
  rw [hse] at hs
  rw [hte] at ht
  have hexp : symPowSum 1 (E.symm s) + B * symPowSum 2 (E.symm s) +
      B ^ 2 * symPowSum 3 (E.symm s) =
      symPowSum 1 (E.symm t) + B * symPowSum 2 (E.symm t) +
        B ^ 2 * symPowSum 3 (E.symm t) := by
    rw [← hs, ← ht]
    exact hst
  have hdec := decode_base_three
    (symPowSum_one_lt_momentBase (by omega) (E.symm s))
    (symPowSum_one_lt_momentBase (by omega) (E.symm t))
    (symPowSum_two_lt_momentBase (by omega) (E.symm s))
    (symPowSum_two_lt_momentBase (by omega) (E.symm t)) hexp
  have hcard_s : ((E.symm s).toMultiset.map Subtype.val).card = 3 := by
    simp only [Multiset.card_map]
    exact (E.symm s).property
  have hcard_t : ((E.symm t).toMultiset.map Subtype.val).card = 3 := by
    simp only [Multiset.card_map]
    exact (E.symm t).property
  have hidx := multiset_eq_three_of_power_sums hcard_s hcard_t
    (by simpa [symPowSum, pow_one] using hdec.1)
    (by simpa [symPowSum, Multiset.map_map] using hdec.2.1)
    (by simpa [symPowSum, Multiset.map_map] using hdec.2.2)
  apply Sym.ext
  exact Multiset.map_injective Subtype.val_injective hidx

end Paper9
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper9

/-! ## The explicit two-moment `B_2` sets -/

/-- Base `4s^2` used for the two-moment construction. -/
def secondMomentBase (s : ℕ) : ℕ := 4 * s ^ 2

/-- The quadratic moment function `i ↦ i + 4s^2 i^2`. -/
def secondMomentValue (s i : ℕ) : ℕ := i + secondMomentBase s * i ^ 2

/-- The quadratic moment function is strictly monotone. -/
lemma secondMomentValue_strictMono (s : ℕ) : StrictMono (secondMomentValue s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hm2 := Nat.mul_le_mul_left (secondMomentBase s) h2
  unfold secondMomentValue
  nlinarith

/-- The quadratic moment function is injective. -/
lemma secondMomentValue_injective (s : ℕ) : Function.Injective (secondMomentValue s) :=
  (secondMomentValue_strictMono s).injective

/-- Expansion of a multiset sum of quadratic moment values. -/
lemma multiset_sum_secondMomentValue {A : Finset ℕ} (s : ℕ)
    (u : Multiset {x // x ∈ A}) :
    (u.map (fun x => secondMomentValue s x.1)).sum =
      (u.map Subtype.val).sum +
        secondMomentBase s * (u.map (fun x => x.1 ^ 2)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      unfold secondMomentValue
      ring

/-- Symmetric form of the quadratic moment expansion in degree two. -/
lemma symSum_secondMoment_map {r s : ℕ}
    (e : {x // x ∈ Finset.range r} →
      {y // y ∈ (Finset.range r).image (secondMomentValue s)})
    (he : ∀ x, (e x).1 = secondMomentValue s x.1)
    (u : Sym {x // x ∈ Finset.range r} 2) :
    symSum (Sym.map e u) = symPowSum 1 u + secondMomentBase s * symPowSum 2 u := by
  unfold symSum symPowSum
  rw [Sym.coe_map, Multiset.map_map]
  change (u.toMultiset.map (fun x => (e x).1)).sum = _
  rw [show (u.toMultiset.map (fun x => (e x).1)) =
    (u.toMultiset.map (fun x => secondMomentValue s x.1)) by
      apply Multiset.map_congr rfl
      intro x hx
      exact he x]
  simpa only [pow_one] using multiset_sum_secondMomentValue s u.toMultiset

/-- `C_s^mom = {i+4s^2 i^2 : 0 ≤ i < s}`. -/
def C_mom (s : ℕ) : Finset ℕ := (Finset.range s).image (secondMomentValue s)

/-- The quadratic moment set has cardinality `s`. -/
lemma C_mom_card (s : ℕ) : (C_mom s).card = s := by
  classical
  rw [C_mom, Finset.card_image_of_injective _
    (secondMomentValue_injective s), Finset.card_range]

/-- Zero belongs to every nonempty quadratic moment set. -/
lemma C_mom_zero {s : ℕ} (hs : 0 < s) : 0 ∈ C_mom s := by
  classical
  rw [C_mom, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr hs, by simp [secondMomentValue]⟩

/-- `2s < 4s^2` for positive `s`. -/
lemma two_mul_lt_secondMomentBase {s : ℕ} (hs : 1 ≤ s) :
    2 * s < secondMomentBase s := by
  have hpow : s ^ 1 ≤ s ^ 2 := pow_le_pow_right hs (by omega)
  simp only [pow_one] at hpow
  unfold secondMomentBase
  nlinarith

/-- First power sums of index pairs are proper base digits. -/
lemma symPowSum_one_lt_secondMomentBase {s : ℕ} (hs : 1 ≤ s)
    (u : Sym {x // x ∈ Finset.range s} 2) :
    symPowSum 1 u < secondMomentBase s := by
  have hle := symPowSum_le_card_mul (k := 1) u
  simp only [pow_one] at hle
  exact lt_of_le_of_lt hle (two_mul_lt_secondMomentBase hs)

/-- The explicit quadratic moment set is a `B_2` multiset set for `s ≥ 1`. -/
lemma C_mom_isB2 {s : ℕ} (hs : 1 ≤ s) : IsB2 (C_mom s) := by
  classical
  let f := secondMomentValue s
  have hf : Function.Injective f := secondMomentValue_injective s
  let e := imageSubtypeEquiv (Finset.range s) f hf
  let E := Sym.equivCongr (n := 2) e
  intro u v huv
  apply E.symm.injective
  have he : ∀ x, (e x).1 = f x.1 := fun x => rfl
  have hu := symSum_secondMoment_map e he (E.symm u)
  have hv := symSum_secondMoment_map e he (E.symm v)
  have hue : Sym.map e (E.symm u) = u := E.apply_symm_apply u
  have hve : Sym.map e (E.symm v) = v := E.apply_symm_apply v
  rw [hue] at hu
  rw [hve] at hv
  have hexp : symPowSum 1 (E.symm u) + secondMomentBase s * symPowSum 2 (E.symm u) =
      symPowSum 1 (E.symm v) + secondMomentBase s * symPowSum 2 (E.symm v) := by
    rw [← hu, ← hv]
    exact huv
  have hdec := decode_base_two
    (symPowSum_one_lt_secondMomentBase hs (E.symm u))
    (symPowSum_one_lt_secondMomentBase hs (E.symm v)) hexp
  have hcard_u : ((E.symm u).toMultiset.map Subtype.val).card = 2 := by
    simp only [Multiset.card_map]
    exact (E.symm u).property
  have hcard_v : ((E.symm v).toMultiset.map Subtype.val).card = 2 := by
    simp only [Multiset.card_map]
    exact (E.symm v).property
  have hidx := multiset_eq_two_of_power_sums hcard_u hcard_v
    (by simpa [symPowSum, pow_one] using hdec.1)
    (by simpa [symPowSum, Multiset.map_map] using hdec.2)
  apply Sym.ext
  exact Multiset.map_injective Subtype.val_injective hidx

end Paper9
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper9

/-! ## Explicit maxima and two-block inputs from moment sets -/

/-- The largest index value of `A_r^mom` for positive `r`. -/
def A_mom_max (r : ℕ) : ℕ := momentValue (momentBase r) (r - 1)

/-- The largest value belongs to the moment set. -/
lemma A_mom_max_mem {r : ℕ} (hr : 0 < r) : A_mom_max r ∈ A_mom r := by
  classical
  rw [A_mom, Finset.mem_image]
  exact ⟨r - 1, Finset.mem_range.mpr (by omega), rfl⟩

/-- Every moment-set value is bounded by the value at `r-1`. -/
lemma A_mom_le_max {r : ℕ} {x : ℕ} (hx : x ∈ A_mom r) : x ≤ A_mom_max r := by
  classical
  rw [A_mom, Finset.mem_image] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have hir : i ≤ r - 1 := by have := Finset.mem_range.mp hi; omega
  exact (momentValue_strictMono (momentBase r)).monotone hir

/-- The largest index value of `C_s^mom` for positive `s`. -/
def C_mom_max (s : ℕ) : ℕ := secondMomentValue s (s - 1)

/-- The largest quadratic moment value belongs to the set. -/
lemma C_mom_max_mem {s : ℕ} (hs : 0 < s) : C_mom_max s ∈ C_mom s := by
  classical
  rw [C_mom, Finset.mem_image]
  exact ⟨s - 1, Finset.mem_range.mpr (by omega), rfl⟩

/-- Every quadratic moment value is bounded by the value at `s-1`. -/
lemma C_mom_le_max {s : ℕ} {x : ℕ} (hx : x ∈ C_mom s) : x ≤ C_mom_max s := by
  classical
  rw [C_mom, Finset.mem_image] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have his : i ≤ s - 1 := by have := Finset.mem_range.mp hi; omega
  exact (secondMomentValue_strictMono s).monotone his

/-- The empty set satisfies `B_2`, since its degree-two symmetric power is
empty. -/
lemma empty_isB2 : IsB2 (∅ : Finset ℕ) := by
  intro s t hst
  have hs0 : s.toMultiset = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by
    intro x hx
    exact (Finset.notMem_empty x.1) x.2)
  have hc : s.toMultiset.card = 2 := s.property
  have hc0 : s.toMultiset.card = 0 := by rw [hs0]; rfl
  omega

/-- Explicit moment-set input for every `r,s ≥ 1`. -/
def momentTwoBlockInput (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) : TwoBlockInput where
  A := A_mom r
  C := C_mom s
  r := r
  s := s
  D := A_mom_max r
  E0 := C_mom_max s
  hr := hr
  hA_card := A_mom_card r
  hC_card := C_mom_card s
  hA_zero := A_mom_zero (by omega)
  hA_max_mem := A_mom_max_mem (by omega)
  hA_bound := fun a ha => A_mom_le_max ha
  hC_zero := fun _ => C_mom_zero (by omega)
  hC_max_mem := fun _ => C_mom_max_mem (by omega)
  hC_bound := fun c hc => C_mom_le_max hc
  hA3 := A_mom_isB3 hr
  hC2 := C_mom_isB2 hs

/-- Explicit moment-set input for `r ≥ 1`, `s = 0`. -/
def momentTwoBlockInputZero (r : ℕ) (hr : 1 ≤ r) : TwoBlockInput where
  A := A_mom r
  C := ∅
  r := r
  s := 0
  D := A_mom_max r
  E0 := 0
  hr := hr
  hA_card := A_mom_card r
  hC_card := by simp
  hA_zero := A_mom_zero (by omega)
  hA_max_mem := A_mom_max_mem (by omega)
  hA_bound := fun a ha => A_mom_le_max ha
  hC_zero := by omega
  hC_max_mem := by omega
  hC_bound := by simp
  hA3 := A_mom_isB3 hr
  hC2 := empty_isB2


/-- Positivity for the explicit moment-set family with positive block sizes. -/
theorem moment_twoBlock_W_pos (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    0 < (momentTwoBlockInput r s hr hs).semigroup.W :=
  TwoBlockInput.W_pos (momentTwoBlockInput r s hr hs)

/-- Positivity for the explicit moment-set family with empty second block. -/
theorem moment_twoBlockZero_W_pos (r : ℕ) (hr : 1 ≤ r) :
    0 < (momentTwoBlockInputZero r hr).semigroup.W :=
  TwoBlockInput.W_pos (momentTwoBlockInputZero r hr)

end Paper9
end NumericalSemigroup
