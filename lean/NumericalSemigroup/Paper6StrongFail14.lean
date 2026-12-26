import NumericalSemigroup.Paper6Audit
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.Paper6Corrected

/-!
# Paper 6: the `(14,4)` concentrated strong-failure witness

This module proves `Paper6Audit.StrongFailConcentratedAt 14 4` for the
concrete semigroup

  `S = <1125, 1316, 1327, 1330> ∪ [14837, ∞)`.

The proof is structural.  Every `S`-element below the conductor is a sum
`a * 1125 + cval c`, where `c : Coeff` is a triple of coefficients
`(c0,c1,c2) ∈ [0,12]^3` of the three non-minimal generators
`1316 = 1125 + 191`, `1327 = 1125 + 202`, `1330 = 1125 + 205` with
`total c = c0 + c1 + c2 ≤ 11`.  The finite normal-form facts (residue
injectivity, level formula, bounds, counts) are proved by bounded
arithmetic (`omega`) and small kernel checks on explicit finite sets; no
`native_decide`, `sorry` or new axiom is used.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

namespace Paper6StrongFail14

/-! ## Coefficient normal forms and finite arithmetic -/

/-- A triple of coefficients `(c0,c1,c2)` with each entry indexed by `Fin 13`.
Only `valid x : total x ≤ 12` triples are used in the arithmetic checks. -/
abbrev Coeff := Fin 13 × Fin 13 × Fin 13

/-- First coefficient (multiplicity of the generator `1316`). -/
def c0 (x : Coeff) : ℕ := x.1.val

/-- Second coefficient (multiplicity of the generator `1327`). -/
def c1 (x : Coeff) : ℕ := x.2.1.val

/-- Third coefficient (multiplicity of the generator `1330`). -/
def c2 (x : Coeff) : ℕ := x.2.2.val

/-- Total number of non-minimal generators in the triple. -/
def total (x : Coeff) : ℕ := c0 x + c1 x + c2 x

/-- The value `1125 * total + 191 c0 + 202 c1 + 205 c2` of the triple. -/
def cval (x : Coeff) : ℕ :=
  total x * 1125 + 191 * c0 x + 202 * c1 x + 205 * c2 x

/-- Validity: at most twelve non-minimal generators. -/
def valid (x : Coeff) : Prop := total x ≤ 12

/-- Decidability of validity, used by the finite kernel checks. -/
instance (x : Coeff) : Decidable (valid x) := by
  unfold valid
  infer_instance

/-- Valid triples as a subtype, used for finite kernel checks. -/
abbrev Normal := {x : Coeff // valid x}

/-- The level of a triple with `total r`: `0,1` for `r = 0,1`, `r+1` for
`2 ≤ r ≤ 6`, and `r+2` for `7 ≤ r ≤ 12`. -/
def lev (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then 1 else if r ≤ 6 then r + 1 else r + 2

/-- `cval` in terms of the three generator values. -/
lemma cval_alt (x : Coeff) :
    cval x = 1316 * c0 x + 1327 * c1 x + 1330 * c2 x := by
  unfold cval total c0 c1 c2
  ring

/-- Lower bound: a triple with `r` summands has value at least `1316 r`. -/
lemma cval_ge_total (x : Coeff) : 1316 * total x ≤ cval x := by
  rw [cval_alt]
  unfold total c0 c1 c2
  omega

/-- Upper bound: a triple with `r` summands has value at most `1330 r`. -/
lemma cval_le_total (x : Coeff) : cval x ≤ 1330 * total x := by
  rw [cval_alt]
  unfold total c0 c1 c2
  omega

/-- Reduction of a shifted multiple of `1125` modulo `1125`. -/
lemma mul_add_mod_self (a b : ℕ) : (a * 1125 + b) % 1125 = b % 1125 := by
  calc (a * 1125 + b) % 1125
      = ((a * 1125) % 1125 + b % 1125) % 1125 := Nat.add_mod _ _ _
    _ = (0 + b % 1125) % 1125 := by rw [Nat.mul_mod_left]
    _ = b % 1125 := by rw [Nat.zero_add, Nat.mod_mod]

/-! ### Offset residue uniqueness helpers (reduced to small `omega` problems) -/
/-- Two bounded naturals with equal residues mod `1125` differ by
`0`, `±1125` or `±2250`. -/
lemma diff_multiple {D E : ℕ} (hD : D ≤ 2460) (hE : E ≤ 2460)
    (h : D % 1125 = E % 1125) :
    D = E ∨ D = E + 1125 ∨ D = E + 2250 ∨ E = D + 1125 ∨ E = D + 2250 := by omega

/-- The offset equation `11 b + 14 c = 11 e + 14 f` with totals `≤ r ≤ 12`
forces `b = e` and `c = f`. -/
lemma eq4r {r b c e f : ℕ} (hr : r ≤ 12) (hb : b + c ≤ r) (he : e + f ≤ r)
    (h : 11 * b + 14 * c = 11 * e + 14 * f) : b = e ∧ c = f := by omega

/-- If the two offsets are equal then the total lengths and the
`11 b + 14 c` corrections agree. -/
lemma offsets_k0 {r r' beta beta' : ℕ} (hr : r ≤ 12) (hr' : r' ≤ 12)
    (hb : beta ≤ 14 * r) (hb' : beta' ≤ 14 * r')
    (h : 191 * r + beta = 191 * r' + beta') :
    r = r' ∧ beta = beta' := by omega

/-- A difference `1125` forces the total lengths to differ by `6`. -/
lemma offsets_k1_delta {r r' beta beta' : ℕ} (hr : r ≤ 12) (hr' : r' ≤ 12)
    (hb : beta ≤ 14 * r) (hb' : beta' ≤ 14 * r')
    (h : 191 * r + beta = 191 * r' + beta' + 1125) :
    r = r' + 6 := by omega

/-- In the difference-`1125` case the correction `11 e + 14 f` exceeds
`11 b + 14 c` by `21`. -/
lemma offsets_k1_beta {r r' beta beta' : ℕ} (hr : r ≤ 12) (hr' : r' ≤ 12)
    (h : 191 * r + beta = 191 * r' + beta' + 1125) (hd : r = r' + 6) :
    beta' = beta + 21 := by omega

/-- A difference `2250` forces the total lengths to differ by `11` or `12`. -/
lemma offsets_k2_delta {r r' beta beta' : ℕ} (hr : r ≤ 12) (hr' : r' ≤ 12)
    (hb : beta ≤ 14 * r) (hb' : beta' ≤ 14 * r')
    (h : 191 * r + beta = 191 * r' + beta' + 2250) :
    r = r' + 12 ∨ r = r' + 11 := by omega

/-- In the difference-`2250`, length-difference-`12` case the second total
is `0` and the correction exceeds by `42`. -/
lemma offsets_k2_twelve {r r' beta beta' : ℕ} (hr : r ≤ 12) (hr' : r' ≤ 12)
    (h : 191 * r + beta = 191 * r' + beta' + 2250) (hd : r = r' + 12) :
    r' = 0 ∧ beta' = beta + 42 := by omega

/-- In the difference-`2250`, length-difference-`11` case the first
correction exceeds by `149`. -/
lemma offsets_k2_eleven {r r' beta beta' : ℕ}
    (h : 191 * r + beta = 191 * r' + beta' + 2250) (hd : r = r' + 11) :
    beta = beta' + 149 := by omega

/-- The difference-`1125` count equation has no solution: totals `≤ 6`
and corrections `≤ 14 * 6` cannot differ by `21`. -/
lemma no_k1_counts {r' b c e f : ℕ} (hr' : r' ≤ 6) (hb : b + c ≤ r' + 6)
    (he : e + f ≤ r') (h : 11 * e + 14 * f = 11 * b + 14 * c + 21) : False := by omega

/-- The difference-`2250`, length-difference-`11` count equation has no
solution for totals `≤ 1` and `≤ 12`. -/
lemma no_k2_b {r' b c e f : ℕ} (hr' : r' ≤ 1) (hb : b + c ≤ r' + 11)
    (he : e + f ≤ r') (h : 11 * b + 14 * c = 11 * e + 14 * f + 149) : False := by omega

/-- Orientation lemma: if the first offset equals the second, the second
plus `1125`, or the second plus `2250`, then the coefficient triples agree.
The three cases are the `k = 0,1,2` quotient cases of `offsets_unique`. -/
lemma offsets_eq_of_le {a b c d e f : ℕ} (h1 : a + b + c ≤ 12) (h2 : d + e + f ≤ 12)
    (h : 191 * a + 202 * b + 205 * c = 191 * d + 202 * e + 205 * f ∨
      191 * a + 202 * b + 205 * c = 191 * d + 202 * e + 205 * f + 1125 ∨
      191 * a + 202 * b + 205 * c = 191 * d + 202 * e + 205 * f + 2250) :
    a = d ∧ b = e ∧ c = f := by
  have hDbeta : 191 * a + 202 * b + 205 * c =
      191 * (a + b + c) + (11 * b + 14 * c) := by ring
  have hEbeta : 191 * d + 202 * e + 205 * f =
      191 * (d + e + f) + (11 * e + 14 * f) := by ring
  have hb_le : 11 * b + 14 * c ≤ 14 * (a + b + c) := by omega
  have hb'_le : 11 * e + 14 * f ≤ 14 * (d + e + f) := by omega
  -- Rewrite the common offset as `191 * total + correction`.
  rcases h with h0 | h1c | h2c
  · -- Difference `0`: lengths and corrections agree, then `eq4r`.
    rw [hDbeta, hEbeta] at h0
    have hk := offsets_k0 h1 h2 hb_le hb'_le h0
    have hbe := eq4r h1 (by omega : b + c ≤ a + b + c)
      (by rw [hk.1]; omega : e + f ≤ a + b + c) hk.2
    refine ⟨?_, hbe.1, hbe.2⟩
    omega
  · -- Difference `1125`: length gap `6`, correction gap `21`, impossible.
    rw [hDbeta, hEbeta] at h1c
    have hd := offsets_k1_delta h1 h2 hb_le hb'_le h1c
    have hb' := offsets_k1_beta h1 h2 h1c hd
    have hr'6 : d + e + f ≤ 6 := by omega
    exact False.elim (no_k1_counts hr'6 (by omega : b + c ≤ d + e + f + 6)
      (by omega : e + f ≤ d + e + f) hb')
  · -- Difference `2250`: split the two possible length gaps.
    rw [hDbeta, hEbeta] at h2c
    have hd := offsets_k2_delta h1 h2 hb_le hb'_le h2c
    rcases hd with hd12 | hd11
    · have hk := offsets_k2_twelve h1 h2 h2c hd12
      omega
    · have hb' := offsets_k2_eleven h2c hd11
      have hr'1 : d + e + f ≤ 1 := by omega
      exact False.elim (no_k2_b hr'1 (by omega : b + c ≤ d + e + f + 11)
        (by omega : e + f ≤ d + e + f) hb')

lemma offsets_unique {a b c d e f : ℕ}
    (h1 : a + b + c ≤ 12) (h2 : d + e + f ≤ 12)
    (h : (191 * a + 202 * b + 205 * c) % 1125 =
      (191 * d + 202 * e + 205 * f) % 1125) :
    a = d ∧ b = e ∧ c = f := by
  have hDbeta : 191 * a + 202 * b + 205 * c =
      191 * (a + b + c) + (11 * b + 14 * c) := by ring
  have hEbeta : 191 * d + 202 * e + 205 * f =
      191 * (d + e + f) + (11 * e + 14 * f) := by ring
  have hb_le : 11 * b + 14 * c ≤ 14 * (a + b + c) := by omega
  have hb'_le : 11 * e + 14 * f ≤ 14 * (d + e + f) := by omega
  have hDle : 191 * a + 202 * b + 205 * c ≤ 2460 := by
    have hr : a + b + c ≤ 12 := h1
    omega
  have hEle : 191 * d + 202 * e + 205 * f ≤ 2460 := by
    have hr : d + e + f ≤ 12 := h2
    omega
  have hdiff := diff_multiple hDle hEle h
  -- Compare the two offsets: equal, or one exceeds the other by 1125/2250.
  rcases hdiff with h0 | h1c | h2c | h1s | h2s
  · exact offsets_eq_of_le h1 h2 (Or.inl h0)
  · exact offsets_eq_of_le h1 h2 (Or.inr (Or.inl h1c))
  · exact offsets_eq_of_le h1 h2 (Or.inr (Or.inr h2c))
  · have hs := offsets_eq_of_le h2 h1 (Or.inr (Or.inl h1s))
    exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.symm⟩
  · have hs := offsets_eq_of_le h2 h1 (Or.inr (Or.inr h2s))
    exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.symm⟩

/-- Residues modulo `1125` of valid triples are pairwise distinct. -/
lemma residue_inj (x y : Coeff) (hx : valid x) (hy : valid y)
    (hmod : cval x % 1125 = cval y % 1125) : x = y := by
  -- Expand `cval` as `total * 1125` plus the offset `191 c0 + 202 c1 + 205 c2`.
  have hcx : cval x = total x * 1125 +
      (191 * c0 x + 202 * c1 x + 205 * c2 x) := by
    unfold total
    rw [cval_alt]
    ring
  have hcy : cval y = total y * 1125 +
      (191 * c0 y + 202 * c1 y + 205 * c2 y) := by
    unfold total
    rw [cval_alt]
    ring
  have hmod2 : (191 * c0 x + 202 * c1 x + 205 * c2 x) % 1125 =
      (191 * c0 y + 202 * c1 y + 205 * c2 y) % 1125 := by
    rw [hcx, hcy, mul_add_mod_self, mul_add_mod_self] at hmod
    exact hmod
  have hx12 : c0 x + c1 x + c2 x ≤ 12 := by
    unfold valid total at hx
    exact hx
  have hy12 : c0 y + c1 y + c2 y ≤ 12 := by
    unfold valid total at hy
    exact hy
  -- `offsets_unique` gives equality of the three counts; rebuild the triple.
  rcases offsets_unique hx12 hy12 hmod2 with ⟨h0, h1, h2⟩
  apply Prod.ext
  · apply Fin.ext
    exact h0
  · apply Prod.ext
    · apply Fin.ext
      exact h1
    · apply Fin.ext
      exact h2

/-- Division by `1125` from lower and upper interval bounds. -/
lemma div_eq_of_bounds {n k : ℕ} (h1 : k * 1125 ≤ n) (h2 : n < (k + 1) * 1125) :
    n / 1125 = k := by
  apply Nat.le_antisymm
  · have hlt : n / 1125 < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 1125)]
      omega
    omega
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 1125)]
    omega

/-- The level of a valid triple is computed by the integer division
`(cval x + 913) / 1125`. -/
lemma level_formula (x : Coeff) (hx : valid x) :
    (cval x + 913) / 1125 = lev (total x) := by
  -- Bound `cval x` between `1316 * r` and `1330 * r`; the quotient is
  -- constant on that interval and equals the tabulated `lev r`.
  have h1 := cval_ge_total x
  have h2 := cval_le_total x
  have hx12 : total x ≤ 12 := hx
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = total x := ⟨total x, rfl⟩
  rw [← hr] at h1 h2 hx12 ⊢
  interval_cases r <;> apply div_eq_of_bounds <;> simp [lev] at * <;> omega

/-- Valid triples with at most eleven summands lie below the conductor
`14837`. -/
lemma cval_lt_conductor (x : Coeff) (hx : valid x) (h11 : total x ≤ 11) :
    cval x < 14837 := by
  have h2 := cval_le_total x
  omega

/-- Valid triples with twelve summands lie in the top level window
`[14837, 15962)`. -/
lemma cval_twelve_bounds (x : Coeff) (hx : valid x) (h12 : total x = 12) :
    14837 ≤ cval x ∧ cval x < 15962 := by
  have h1 := cval_ge_total x
  have h2 := cval_le_total x
  omega

/-- No offset triple with `a+b+c ≤ 12` has residue `211` modulo `1125`.
The offset `D = 191 a + 202 b + 205 c` lies in `[0, 2460]`, so if
`D % 1125 = 211` then `D` is one of `211`, `1136`, `2261`; the first is
excluded by `a+b+c ≤ 1` and the last two violate
`191 (a+b+c) ≤ D ≤ 205 (a+b+c)`. -/
lemma offsets_mod_ne_211 {a b c : ℕ} (h : a + b + c ≤ 12) :
    (191 * a + 202 * b + 205 * c) % 1125 ≠ 211 := by
  set D := 191 * a + 202 * b + 205 * c with hD
  -- The offset lies in `[191 r, 205 r]` and is at most `2460`.
  have hmin : 191 * (a + b + c) ≤ D := by rw [hD]; omega
  have hmax : D ≤ 205 * (a + b + c) := by rw [hD]; omega
  have hle : D ≤ 2460 := by omega
  intro hmod
  let q := D / 1125
  have hq : q ≤ 2 := by
    dsimp [q]
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by norm_num : 0 < 1125)]
    omega
  have hdiv : D = 1125 * q + D % 1125 := by
    dsimp [q]
    exact (Nat.div_add_mod D 1125).symm
  -- Only `q = 0,1,2` are possible; each gives an impossible offset value.
  interval_cases q
  · have hD211 : D = 211 := by omega
    omega
  · have hD1136 : D = 1136 := by omega
    omega
  · have hD2261 : D = 2261 := by omega
    omega

/-- No valid triple has residue `211 = (14837 - 1) mod 1125`. -/
lemma cval_mod_ne_211 (x : Coeff) (hx : valid x) : cval x % 1125 ≠ 211 := by
  intro hmod
  have hcx : cval x = total x * 1125 +
      (191 * c0 x + 202 * c1 x + 205 * c2 x) := by
    unfold total
    rw [cval_alt]
    ring
  have hoff : (191 * c0 x + 202 * c1 x + 205 * c2 x) % 1125 = 211 := by
    rw [hcx, mul_add_mod_self] at hmod
    exact hmod
  have h12 : c0 x + c1 x + c2 x ≤ 12 := by
    unfold valid total at hx
    exact hx
  exact offsets_mod_ne_211 h12 hoff

/-- The triangular number `1 + 2 + ... + (n+1) = (n+1)(n+2)/2`. -/
lemma sum_range_add_one (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (s + 1) = (n + 1) * (n + 2) / 2 := by
  have hsplit : ∑ s ∈ Finset.range (n + 1), (s + 1) =
      (∑ s ∈ Finset.range (n + 1), s) + (n + 1) := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hsplit, Finset.sum_range_id]
  rw [show n + 1 - 1 = n by omega]
  have h2 : (n + 1) * (n + 2) = (n + 1) * n + 2 * (n + 1) := by ring
  rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- The number of triples `(c0,c1,c2) ∈ [0,12]^3` with total `r` is the
triangular number `(r+1)(r+2)/2`.  The proof maps a triple to the pair
`(c0,c1)` in the union of the antidiagonals `a+b = s`, `s ≤ r`. -/
lemma card_triples_total (r : ℕ) (hr : r ≤ 12) :
    (Finset.univ.filter (fun x : Coeff => total x = r)).card =
      (r + 1) * (r + 2) / 2 := by
  classical
  let P : Finset (ℕ × ℕ) :=
    (Finset.range (r + 1)).biUnion fun s => Finset.HasAntidiagonal.antidiagonal s
  have hcard : (Finset.univ.filter (fun x : Coeff => total x = r)).card = P.card := by
    refine Finset.card_bij (fun x _ => (c0 x, c1 x)) ?h1 ?h2 ?h3
    · intro x hx
      rw [Finset.mem_filter] at hx
      have htot : total x = r := hx.2
      have hsum : c0 x + c1 x ≤ r := by unfold total at htot; omega
      change (c0 x, c1 x) ∈ P
      rw [show P = _ from rfl, Finset.mem_biUnion]
      refine ⟨c0 x + c1 x, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
    · intro x hx y hy hxy
      have h0 : c0 x = c0 y := congrArg Prod.fst hxy
      have h1 : c1 x = c1 y := congrArg Prod.snd hxy
      have htx : total x = r := (Finset.mem_filter.mp hx).2
      have hty : total y = r := (Finset.mem_filter.mp hy).2
      have h2 : c2 x = c2 y := by unfold total at htx hty; omega
      apply Prod.ext
      · apply Fin.ext
        exact h0
      · apply Prod.ext
        · apply Fin.ext
          exact h1
        · apply Fin.ext
          exact h2
    · intro p hp
      rcases p with ⟨a, b⟩
      have hp' : a + b ≤ r := by
        rw [show P = _ from rfl, Finset.mem_biUnion] at hp
        rcases hp with ⟨s, hs, hps⟩
        rw [Finset.mem_range] at hs
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hps
        omega
      let x : Coeff :=
        (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨r - a - b, by omega⟩)
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show total x = r
        dsimp [total, x, c0, c1, c2]
        omega
      · show (c0 x, c1 x) = (a, b)
        rfl
  -- Count the pairs `(a,b)` with `a + b ≤ r` via the antidiagonals.
  rw [hcard]
  have hPcard : P.card = ∑ s ∈ Finset.range (r + 1), (s + 1) := by
    dsimp [P]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun s _ => Finset.Nat.card_antidiagonal s)
    · intro s hs t ht hst
      change Disjoint (Finset.HasAntidiagonal.antidiagonal s)
        (Finset.HasAntidiagonal.antidiagonal t)
      rw [Finset.disjoint_left]
      intro p hps hpt
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hps hpt
      exact hst (by omega)
  rw [hPcard, sum_range_add_one]

/-- The number of valid triples with twelve summands is `C(14,2) = 91`. -/
lemma card_twelve :
    (Finset.univ.filter (fun x : Coeff => valid x ∧ total x = 12)).card = 91 := by
  have hset : (Finset.univ.filter (fun x : Coeff => valid x ∧ total x = 12)) =
      (Finset.univ.filter (fun x : Coeff => total x = 12)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvalid, ht⟩; exact ht
    · intro ht; exact ⟨by unfold valid; omega, ht⟩
  rw [hset, card_triples_total 12 (by norm_num)]

/-- Cardinality table of the level `j` normal-form triples for `j < 14`. -/
def xCard : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 6
  | 4 => 10
  | 5 => 15
  | 6 => 21
  | 7 => 28
  | 8 => 0
  | 9 => 36
  | 10 => 45
  | 11 => 55
  | 12 => 66
  | 13 => 78
  | _ => 0

/-- A decrement decomposition of a twelve-summand triple into a generator
plus an eleven-summand triple, constructed by lowering a positive
coefficient. -/
lemma twelve_decomp (c : Coeff) (hc : valid c) (h12 : total c = 12) :
    ∃ c' : Coeff, valid c' ∧ total c' = 11 ∧
      (cval c = 1316 + cval c' ∨ cval c = 1327 + cval c' ∨
        cval c = 1330 + cval c') := by
  have h12' : c.1.val + c.2.1.val + c.2.2.val = 12 := by
    unfold total c0 c1 c2 at h12
    exact h12
  -- Lower the first positive coefficient to obtain an eleven-summand triple.
  by_cases hc0 : 0 < c.1.val
  · let c' : Coeff :=
      (⟨c.1.val - 1, by have := c.1.isLt; omega⟩, c.2.1, c.2.2)
    have ht' : total c' = 11 := by
      unfold total c0 c1 c2
      dsimp [c']
      omega
    refine ⟨c', by unfold valid; omega, ht', Or.inl ?_⟩
    rw [cval_alt, cval_alt]
    unfold c0 c1 c2
    dsimp [c']
    omega
  · by_cases hc1 : 0 < c.2.1.val
    · let c' : Coeff :=
        (c.1, ⟨c.2.1.val - 1, by have := c.2.1.isLt; omega⟩, c.2.2)
      have ht' : total c' = 11 := by
        unfold total c0 c1 c2
        dsimp [c']
        omega
      refine ⟨c', by unfold valid; omega, ht', Or.inr (Or.inl ?_)⟩
      rw [cval_alt, cval_alt]
      unfold c0 c1 c2
      dsimp [c']
      omega
    · have hc2 : 0 < c.2.2.val := by omega
      let c' : Coeff :=
        (c.1, c.2.1, ⟨c.2.2.val - 1, by have := c.2.2.isLt; omega⟩)
      have ht' : total c' = 11 := by
        unfold total c0 c1 c2
        dsimp [c']
        omega
      refine ⟨c', by unfold valid; omega, ht', Or.inr (Or.inr ?_)⟩
      rw [cval_alt, cval_alt]
      unfold c0 c1 c2
      dsimp [c']
      omega

/-! ## The semigroup `S = <1125,1316,1327,1330> ∪ [14837,∞)` -/

/-- Generator list of the witness. -/
def gens14 : List ℕ := [1125, 1316, 1327, 1330]

/-- Every generator is at least the multiplicity `1125`. -/
lemma gens14_ge : ∀ g ∈ gens14, 1125 ≤ g := by
  intro g hg
  simp [gens14] at hg
  omega

/-- Every generator is smaller than `1337 = 2 * 1125 - 913`, the upper
end of the first level interval. -/
lemma gens14_lt_1337 : ∀ g ∈ gens14, g < 1337 := by
  intro g hg
  simp [gens14] at hg
  omega

/-- `1125` belongs to the generator list. -/
lemma gens14_mem : 1125 ∈ gens14 := by
  decide

/-- Membership characterization of the four generators. -/
lemma mem_gens14 {g : ℕ} :
    g ∈ gens14 ↔ g = 1125 ∨ g = 1316 ∨ g = 1327 ∨ g = 1330 := by
  simp [gens14]

/-- The numerical semigroup `S = <1125,1316,1327,1330> ∪ [14837,∞)`. -/
def S14 : NS :=
  ofGenerators 1125 (by norm_num) (by norm_num) gens14 gens14_ge
    gens14_mem 14837 (by norm_num) (by norm_num)

/-- Multiplicity of `S14`. -/
lemma S14_mult : S14.mult = 1125 :=
  mult_ofGenerators 1125 (by norm_num) (by norm_num) gens14 gens14_ge
    gens14_mem 14837 (by norm_num) (by norm_num)

/-- Carrier characterization of `S14`. -/
lemma S14_mem_iff (x : ℕ) :
    x ∈ S14 ↔ InMonoid gens14 x ∨ 14837 ≤ x := Iff.rfl

/-- `InMonoid` is closed under multiplication by `1125`. -/
lemma inMonoid_mul_1125 (a : ℕ) : InMonoid gens14 (a * 1125) := by
  induction a with
  | zero => simpa using InMonoid.zero gens14
  | succ a ih =>
      rw [Nat.succ_mul]
      exact InMonoid.add ih (InMonoid.of_mem gens14_mem)

/-- A valid triple value belongs to the monoid. -/
lemma cval_mem (c : Coeff) : InMonoid gens14 (cval c) := by
  refine ⟨List.replicate (c0 c) 1316 ++ List.replicate (c1 c) 1327 ++
    List.replicate (c2 c) 1330, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_replicate] at hg
    rcases hg with ((⟨_, h1⟩ | ⟨_, h1⟩) | ⟨_, h1⟩) <;>
      subst h1 <;> simp [gens14]
  · rw [cval_alt]
    simp only [List.sum_append, List.sum_replicate]
    ring

/-- List sums are determined by the four generator counts. -/
lemma sum_eq_counts (l : List ℕ) (hl : ∀ g ∈ l, g ∈ gens14) :
    l.sum = l.count 1125 * 1125 + l.count 1316 * 1316 +
      l.count 1327 * 1327 + l.count 1330 * 1330 := by
  induction l with
  | nil => simp
  | cons g t ih =>
      have hg : g ∈ gens14 := hl g (by simp)
      have ht : ∀ z ∈ t, z ∈ gens14 := fun z hz => hl z (by simp [hz])
      have hsum := ih ht
      rw [List.sum_cons, hsum]
      rcases mem_gens14.mp hg with rfl | rfl | rfl | rfl <;>
        simp <;> ring

/-- Every monoid element below the conductor has a coefficient normal form
`a * 1125 + cval c` with `total c ≤ 11`. -/
lemma inMonoid_below_coeff {x : ℕ} (hm : InMonoid gens14 x)
    (hx : x < 14837) :
    ∃ (a : ℕ) (c : Coeff), total c ≤ 11 ∧ x = a * 1125 + cval c := by
  -- Count occurrences of the four generators in the representing list.
  rcases hm with ⟨l, hl, rfl⟩
  let q0 := l.count 1316
  let q1 := l.count 1327
  let q2 := l.count 1330
  let a := l.count 1125
  have hsum := sum_eq_counts l hl
  have hq : q0 + q1 + q2 ≤ 11 := by
    have hle : 1316 * (q0 + q1 + q2) ≤ l.sum := by
      rw [hsum]
      dsimp [q0, q1, q2, a]
      omega
    omega
  -- The non-minimal count is at most eleven because `12 * 1316 > 14837`.
  let c : Coeff := (⟨q0, by omega⟩, ⟨q1, by omega⟩, ⟨q2, by omega⟩)
  refine ⟨a, c, ?_, ?_⟩
  · show total c ≤ 11
    dsimp [total, c, c0, c1, c2]
    exact hq
  · have hv : cval c = 1316 * q0 + 1327 * q1 + 1330 * q2 := by
      rw [cval_alt]
      dsimp [c, c0, c1, c2]
    rw [hv, hsum]
    dsimp [q0, q1, q2, a]
    ring

/-- Carrier membership below the conductor in coefficient normal form. -/
lemma mem_S_below_coeff {x : ℕ} (hx : x < 14837) :
    x ∈ S14 ↔ ∃ (a : ℕ) (c : Coeff), total c ≤ 11 ∧
      x = a * 1125 + cval c := by
  rw [S14_mem_iff]
  constructor
  · intro h
    rcases h with hm | htop
    · exact inMonoid_below_coeff hm hx
    · omega
  · rintro ⟨a, c, hc, rfl⟩
    left
    exact InMonoid.add (inMonoid_mul_1125 a) (cval_mem c)

/-- `14836` is not in `S`, hence the conductor is `14837`. -/
lemma gap_not_mem : (14837 - 1) ∉ genCarrier gens14 14837 := by
  intro h
  have hxS : (14837 - 1) ∈ S14 := h
  rw [mem_S_below_coeff (by norm_num)] at hxS
  rcases hxS with ⟨a, c, hc, heq⟩
  -- `14836` has residue `211`; no valid triple has that residue.
  have hmod : cval c % 1125 = 211 := by
    have h' := congrArg (fun z => z % 1125) heq
    have h211 : (14837 - 1) % 1125 = 211 := by norm_num
    rw [h211] at h'
    have hred : (a * 1125 + cval c) % 1125 = cval c % 1125 := by
      calc (a * 1125 + cval c) % 1125
          = ((a * 1125) % 1125 + cval c % 1125) % 1125 :=
              Nat.add_mod _ _ _
        _ = (0 + cval c % 1125) % 1125 := by rw [Nat.mul_mod_left]
        _ = cval c % 1125 := by rw [Nat.zero_add, Nat.mod_mod]
    rw [hred] at h'
    exact h'.symm
  exact cval_mod_ne_211 c (by unfold valid; omega) hmod

/-- Conductor of `S14`. -/
lemma S14_conductor : S14.conductor = 14837 :=
  conductor_ofGenerators 1125 (by norm_num) (by norm_num) gens14 gens14_ge
    gens14_mem 14837 (by norm_num) (by norm_num) gap_not_mem

/-- Depth of `S14`. -/
lemma S14_q : S14.q = 14 := by
  unfold S14
  rw [q_ofGenerators 1125 (by norm_num) (by norm_num) gens14 gens14_ge
    gens14_mem 14837 (by norm_num) (by norm_num) gap_not_mem]

/-- `rho` of `S14`. -/
lemma S14_rho : S14.rho = 913 := by
  unfold S14
  rw [rho_ofGenerators 1125 (by norm_num) (by norm_num) gens14 gens14_ge
    gens14_mem 14837 (by norm_num) (by norm_num) gap_not_mem]

/-! ## Levels, Apéry elements and the level cardinalities -/

/-- Level membership in `S14` is equivalent to `(n + 913) / 1125 = j`. -/
  -- `inLevel j n` is the interval `[j * 1125 - 913, (j+1) * 1125 - 913)`.
  -- Adding `913` turns it into `j * 1125 ≤ n + 913 < (j+1) * 1125`.
lemma inLevel_iff_div (j n : ℕ) :
    S14.inLevel j n ↔ (n + 913) / 1125 = j := by
  unfold NS.inLevel
  rw [S14_mult, S14_rho]
  constructor
  · rintro ⟨h1, h2⟩
    apply Nat.le_antisymm
    · have hlt : (n + 913) / 1125 < j + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 1125)]
        omega
      omega
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 1125)]
      omega
  · intro h
    have h1 : j * 1125 ≤ n + 913 := by
      have hle : j ≤ (n + 913) / 1125 := by omega
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 1125)).1 hle
    have h2 : n + 913 < (j + 1) * 1125 := by
      have hlt : (n + 913) / 1125 < j + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 1125)).1 hlt
    constructor <;> omega

/-- A valid triple lies in the level `lev (total c)`. -/
lemma cval_inLevel (c : Coeff) (hc : valid c) :
    S14.inLevel (lev (total c)) (cval c) := by
  rw [inLevel_iff_div]
  exact level_formula c hc

/-- Upper bound `cval c ≤ 15960` for valid triples. -/
lemma cval_le_15960 {c : Coeff} (hc : valid c) : cval c ≤ 15960 := by
  have h := cval_le_total c
  have ht : total c ≤ 12 := hc
  omega

/-- Every valid triple value is an Apéry element of `S14`. -/
lemma cval_apery {c : Coeff} (hc : valid c) : cval c ∈ S14.apery := by
  rw [NS.mem_apery]
  -- A valid triple value is in `S`; if it is at least `1125`, subtracting
  -- `1125` would give another valid coefficient representation, contradicting
  -- uniqueness (`residue_inj`).
  refine ⟨?_, ?_⟩
  · rw [S14_mem_iff]
    exact Or.inl (cval_mem c)
  · by_cases hlt : cval c < 1125
    · left
      rwa [S14_mult]
    · right
      rw [S14_mult]
      intro hsub
      have hsub_lt : cval c - 1125 < 14837 := by
        have := cval_le_15960 hc
        omega
      rcases (mem_S_below_coeff hsub_lt).1 hsub with ⟨a, c', hc', heq⟩
      have hge : 1125 ≤ cval c := Nat.le_of_not_gt hlt
      have hcval_eq : cval c = (a + 1) * 1125 + cval c' := by
        rw [show (a + 1) * 1125 = a * 1125 + 1125 by ring]
        omega
      have hmod : cval c % 1125 = cval c' % 1125 := by
        rw [hcval_eq]
        calc ((a + 1) * 1125 + cval c') % 1125
            = (((a + 1) * 1125) % 1125 + cval c' % 1125) % 1125 :=
                Nat.add_mod _ _ _
          _ = (0 + cval c' % 1125) % 1125 := by rw [Nat.mul_mod_left]
          _ = cval c' % 1125 := by rw [Nat.zero_add, Nat.mod_mod]
      have hv' : valid c' := by unfold valid; omega
      have hcc := residue_inj c c' hc hv' hmod
      subst hcc
      have hpos : 0 < (a + 1) * 1125 := by omega
      omega

/-- Level `j < 14` Apéry elements are exactly the valid triples with at most
eleven summands in level `j`. -/
lemma Xlevel_eq_image_coeff (j : ℕ) (hj : j < 14) :
    S14.Xlevel j =
      (Finset.univ.filter (fun c : Coeff =>
        valid c ∧ total c ≤ 11 ∧ lev (total c) = j)).image cval := by
  ext x
  rw [Finset.mem_image]
  -- Forward: an Apéry element in a level `< 14` lies below the conductor;
  -- write it as `a * 1125 + cval c`, and Apéry minimality forces `a = 0`.
  constructor
  · intro hx
    have hx' := (S14.mem_Xlevel).1 hx
    have hAp : S14.IsApery x := (S14.mem_apery).1 hx'.1
    have hlev : S14.inLevel j x := hx'.2
    have hxS : x ∈ S14 := hAp.1
    have hxlt : x < 14837 := by
      unfold NS.inLevel at hlev
      rw [S14_mult, S14_rho] at hlev
      have hstep : (j + 1) * 1125 - 913 ≤ 14 * 1125 - 913 := by
        have hj1 : j + 1 ≤ 14 := by omega
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_right 1125 hj1) 913
      omega
    rcases (mem_S_below_coeff hxlt).1 hxS with ⟨a, c, hc11, heq⟩
    have hcv : valid c := by unfold valid; omega
    have ha0 : a = 0 := by
      by_contra hne
      have hapos : 1 ≤ a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
      have hsub_lt : x - 1125 < 14837 := by
        have := cval_lt_conductor c hcv hc11
        omega
      have hsub_mem : x - 1125 ∈ S14 := by
        rw [mem_S_below_coeff hsub_lt]
        refine ⟨a - 1, c, hc11, ?_⟩
        rw [heq]
        have haeq : a = (a - 1) + 1 := by omega
        rw [haeq, add_mul, one_mul]
        omega
      have hmin := hAp.2
      rw [S14_mult] at hmin
      rcases hmin with hltm | hnot
      · have hge : 1125 ≤ x := by
          rw [heq]
          have : 0 ≤ cval c := Nat.zero_le _
          have : 0 < a * 1125 := by
            have : 0 < a := by omega
            exact Nat.mul_pos this (by norm_num)
          omega
        omega
      · exact hnot hsub_mem
    subst ha0
    have hxval : x = cval c := by
      rw [heq]
      simp
    have hlevc : lev (total c) = j := by
      have h1 := cval_inLevel c hcv
      rw [← hxval] at h1
      exact Section5.inLevel_unique h1 hlev
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hc11, hlevc⟩,
      hxval.symm⟩
  -- Backward: a valid triple value is Apéry and sits in level `lev (total c)`.
  · rintro ⟨c, hc_mem, hxc⟩
    rw [Finset.mem_filter] at hc_mem
    rcases hc_mem with ⟨_, hcv, hc11, hlevc⟩
    rw [← hxc]
    rw [S14.mem_Xlevel]
    refine ⟨?_, ?_⟩
    · exact cval_apery hcv
    · rw [← hlevc]
      exact cval_inLevel c hcv

/-- `lev r < 14` for `r ≤ 11`. -/
lemma lev_lt14 {r : ℕ} (hr : r ≤ 11) : lev r < 14 := by
  unfold lev
  split_ifs <;> omega

/-- `lev` is injective on `{0, …, 11}`. -/
lemma lev_inj_le11 {a b : ℕ} (ha : a ≤ 11) (hb : b ≤ 11)
    (h : lev a = lev b) : a = b := by
  unfold lev at h
  split_ifs at h <;> omega

/-- For `r ≤ 11`, `Xlevel (lev r)` is the image of the triples with total
`r`. -/
lemma Xlevel_eq_image_total (r : ℕ) (hr : r ≤ 11) :
    S14.Xlevel (lev r) =
      (Finset.univ.filter (fun c : Coeff => total c = r)).image cval := by
  rw [Xlevel_eq_image_coeff (lev r) (lev_lt14 hr)]
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hvc, h11, hlev⟩
    exact lev_inj_le11 h11 hr hlev
  · intro ht
    refine ⟨?_, ?_, ?_⟩
    · unfold valid; omega
    · omega
    · rw [ht]

/-- Cardinality of `Xlevel (lev r)` for `r ≤ 11`. -/
lemma Xlevel_card_of_lev (r : ℕ) (hr : r ≤ 11) :
    (S14.Xlevel (lev r)).card = (r + 1) * (r + 2) / 2 := by
  -- `cval` is injective on the triple set by residue uniqueness.
  rw [Xlevel_eq_image_total r hr, Finset.card_image_of_injOn]
  · exact card_triples_total r (by omega)
  · intro c hc c' hc' hcc
    have hcv : valid c := by
      have htot : total c = r := by simpa using hc
      unfold valid
      omega
    have hcv' : valid c' := by
      have htot : total c' = r := by simpa using hc'
      unfold valid
      omega
    exact residue_inj c c' hcv hcv' (by rw [hcc])

/-- The level `2` Apéry set is empty. -/
lemma Xlevel_two_empty : S14.Xlevel 2 = ∅ := by
  rw [Xlevel_eq_image_coeff 2 (by norm_num)]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [Finset.mem_image] at hx
  rcases hx with ⟨c, hc, _⟩
  rw [Finset.mem_filter] at hc
  rcases hc with ⟨_, hcv, h11, hlev⟩
  unfold lev at hlev
  split_ifs at hlev <;> omega

/-- The level `8` Apéry set is empty. -/
lemma Xlevel_eight_empty : S14.Xlevel 8 = ∅ := by
  rw [Xlevel_eq_image_coeff 8 (by norm_num)]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [Finset.mem_image] at hx
  rcases hx with ⟨c, hc, _⟩
  rw [Finset.mem_filter] at hc
  rcases hc with ⟨_, hcv, h11, hlev⟩
  unfold lev at hlev
  split_ifs at hlev <;> omega

/-- Cardinality of `Xlevel j` for `j < 14`, matching `xCard`. -/
lemma Xlevel_card_lt14 (j : ℕ) (hj : j < 14) :
    (S14.Xlevel j).card = xCard j := by
  interval_cases j
  · have h := Xlevel_card_of_lev 0 (by norm_num)
    have h0 : lev 0 = 0 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 1 (by norm_num)
    have h0 : lev 1 = 1 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · rw [Xlevel_two_empty]
    simp [xCard]
  · have h := Xlevel_card_of_lev 2 (by norm_num)
    have h0 : lev 2 = 3 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 3 (by norm_num)
    have h0 : lev 3 = 4 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 4 (by norm_num)
    have h0 : lev 4 = 5 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 5 (by norm_num)
    have h0 : lev 5 = 6 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 6 (by norm_num)
    have h0 : lev 6 = 7 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · rw [Xlevel_eight_empty]
    simp [xCard]
  · have h := Xlevel_card_of_lev 7 (by norm_num)
    have h0 : lev 7 = 9 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 8 (by norm_num)
    have h0 : lev 8 = 10 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 9 (by norm_num)
    have h0 : lev 9 = 11 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 10 (by norm_num)
    have h0 : lev 10 = 12 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]
  · have h := Xlevel_card_of_lev 11 (by norm_num)
    have h0 : lev 11 = 13 := by norm_num [lev]
    rw [h0] at h
    rw [h]
    norm_num [xCard]

/-! ## The decomposable top level `X_q \ P` -/

/-- Componentwise addition of two triples fits in `Fin 13` when the totals
sum to at most twelve. -/
lemma cval_pair_add {cy cz : Coeff} (h : total cy + total cz ≤ 12) :
    ∃ w : Coeff, valid w ∧ total w = total cy + total cz ∧
      cval cy + cval cz = cval w := by
  -- Componentwise addition stays in `Fin 13` and preserves `valid`.
  have htot : c0 cy + c1 cy + c2 cy + (c0 cz + c1 cz + c2 cz) ≤ 12 := by
    unfold total at h
    omega
  have hb0 : c0 cy + c0 cz < 13 := by omega
  have hb1 : c1 cy + c1 cz < 13 := by omega
  have hb2 : c2 cy + c2 cz < 13 := by omega
  let w : Coeff :=
    (⟨c0 cy + c0 cz, hb0⟩, ⟨c1 cy + c1 cz, hb1⟩, ⟨c2 cy + c2 cz, hb2⟩)
  have hcw0 : c0 w = c0 cy + c0 cz := rfl
  have hcw1 : c1 w = c1 cy + c1 cz := rfl
  have hcw2 : c2 w = c2 cy + c2 cz := rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · show total w ≤ 12
    unfold total
    rw [hcw0, hcw1, hcw2]
    omega
  · show total w = total cy + total cz
    unfold total
    rw [hcw0, hcw1, hcw2]
    ring
  · rw [cval_alt, cval_alt, cval_alt]
    dsimp [w, c0, c1, c2]
    ring

/-- The decomposable top-level Apéry set is the image of the twelve-summand
triples. -/
lemma XqMinusP_eq_image_twelve :
    S14.XqMinusP =
      (Finset.univ.filter (fun c : Coeff => valid c ∧ total c = 12)).image cval := by
  ext x
  rw [Finset.mem_image]
  constructor
  -- Forward: a non-primitive top Apéry element splits as `y + z` with
  -- `y,z < c`; each is a valid triple value, and the total count is `12`,
  -- so the element is a twelve-summand triple value.
  · intro hx
    unfold NS.XqMinusP at hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxlev, hxnonprim⟩
    have hxlev' := (S14.mem_Xlevel).1 hxlev
    have hxS : x ∈ S14 := ((S14.mem_apery).1 hxlev'.1).1
    have hxq : 14837 ≤ x ∧ x < 15962 := by
      have h := (S14.inLevel_q_iff).1 hxlev'.2
      rw [S14_conductor, S14_mult] at h
      exact h
    have hxpos : 0 < x := by omega
    have hxnotprim : ¬ S14.IsPrimitive x := by
      intro hp
      exact hxnonprim ((S14.mem_primitives).2 hp)
    unfold NS.IsPrimitive at hxnotprim
    have hdec : ∃ y z, y ∈ S14 ∧ z ∈ S14 ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra h
      apply hxnotprim
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hypos hzpos hxy
      exact h ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
    rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩
    have hyge : 1125 ≤ y := by
      have := S14.mult_le hyS hypos
      rwa [S14_mult] at this
    have hzge : 1125 ≤ z := by
      have := S14.mult_le hzS hzpos
      rwa [S14_mult] at this
    have hylt : y < 14837 := by omega
    have hzlt : z < 14837 := by omega
    rcases (mem_S_below_coeff hylt).1 hyS with ⟨ay, cy, hcy11, hyeq⟩
    rcases (mem_S_below_coeff hzlt).1 hzS with ⟨az, cz, hcz11, hzeq⟩
    have hcyv : valid cy := by unfold valid; omega
    have hczv : valid cz := by unfold valid; omega
    have hx_eq : x = (ay + az) * 1125 + (cval cy + cval cz) := by
      rw [hxyz, hyeq, hzeq]
      ring
    have hsum_tot : total cy + total cz ≤ 12 := by
      have hge : 1316 * (total cy + total cz) ≤ cval cy + cval cz := by
        have h1 := cval_ge_total cy
        have h2 := cval_ge_total cz
        omega
      have hxlt : x < 15962 := hxq.2
      have : 1316 * (total cy + total cz) ≤ x := by
        rw [hx_eq]
        omega
      omega
    rcases cval_pair_add hsum_tot with ⟨w, hwv, hwtot, hwval⟩
    have hxw : x = (ay + az) * 1125 + cval w := by
      rw [hx_eq, ← hwval]
    have htw : total w = 12 := by
      by_contra hne
      have hle11 : total w ≤ 11 := by omega
      have hcval_lt : cval w < 14837 := cval_lt_conductor w hwv hle11
      have hmin := ((S14.mem_apery).1 hxlev'.1).2
      rw [S14_mult] at hmin
      rcases hmin with hltm | hnot
      · omega
      · by_cases hab : ay + az = 0
        · have hxeqw : x = cval w := by
            rw [hxw, hab]
            simp
          omega
        · have hpos : 1 ≤ ay + az := by omega
          have hsub_lt : x - 1125 < 14837 := by omega
          have hsub_mem : x - 1125 ∈ S14 := by
            rw [mem_S_below_coeff hsub_lt]
            refine ⟨ay + az - 1, w, hle11, ?_⟩
            rw [hxw]
            have haeq : ay + az = (ay + az - 1) + 1 := by omega
            rw [haeq, add_mul, one_mul]
            omega
          exact hnot hsub_mem
    have hab0 : ay + az = 0 := by
      have hwge := (cval_twelve_bounds w hwv htw).1
      have hxlt : x < 15962 := hxq.2
      omega
    have hxval : x = cval w := by
      rw [hxw, hab0]
      simp
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, htw⟩,
      hxval.symm⟩
  -- Backward: a twelve-summand triple value is Apéry in level `14` and
  -- decomposable by `twelve_decomp`.
  · rintro ⟨c, hc_mem, hxc⟩
    rw [Finset.mem_filter] at hc_mem
    rcases hc_mem with ⟨_, hcv, hc12⟩
    rw [← hxc]
    unfold NS.XqMinusP
    rw [Finset.mem_filter]
    constructor
    · rw [S14.mem_Xlevel]
      refine ⟨?_, ?_⟩
      · exact cval_apery hcv
      · have hlev : lev (total c) = 14 := by rw [hc12]; decide
        rw [S14_q, ← hlev]
        exact cval_inLevel c hcv
    · intro hprim
      have hnot : ¬ S14.IsPrimitive (cval c) := by
        intro hp
        rcases twelve_decomp c hcv hc12 with ⟨c', hc'v, hc'12, hdec⟩
        have hc'mem : cval c' ∈ S14 := by
          rw [S14_mem_iff]
          exact Or.inl (cval_mem c')
        have hc'pos : 0 < cval c' := by
          have hge := cval_ge_total c'
          omega
        rcases hdec with h | h | h
        · exact hp.2.2 1316 (cval c')
            (by rw [S14_mem_iff]; exact Or.inl (InMonoid.of_mem (by simp [gens14])))
            hc'mem (by norm_num) hc'pos h
        · exact hp.2.2 1327 (cval c')
            (by rw [S14_mem_iff]; exact Or.inl (InMonoid.of_mem (by simp [gens14])))
            hc'mem (by norm_num) hc'pos h
        · exact hp.2.2 1330 (cval c')
            (by rw [S14_mem_iff]; exact Or.inl (InMonoid.of_mem (by simp [gens14])))
            hc'mem (by norm_num) hc'pos h
      exact hnot ((S14.mem_primitives).1 hprim)

/-- Cardinality of the decomposable top-level set: `91 = C(14,2)`. -/
lemma XqMinusP_card : S14.XqMinusP.card = 91 := by
  rw [XqMinusP_eq_image_twelve]
  rw [Finset.card_image_of_injOn]
  · exact card_twelve
  · intro c hc c' hc' hcc
    have hcm : c ∈ Finset.univ.filter (fun c : Coeff => valid c ∧ total c = 12) := by
      simpa using hc
    have hcm' : c' ∈ Finset.univ.filter (fun c : Coeff => valid c ∧ total c = 12) := by
      simpa using hc'
    have hcv : valid c := (Finset.mem_filter.mp hcm).2.1
    have hcv' : valid c' := (Finset.mem_filter.mp hcm').2.1
    exact residue_inj c c' hcv hcv' (by rw [hcc])

/-! ## Profile counts, `|L|` and `dq` -/

/-- For `j < q = 14`, `alpha j` is the cardinality of `Xlevel j`. -/
lemma alpha_eq_Xlevel_lt14 {j : ℕ} (hj : j < 14) :
    S14.alpha j = (S14.Xlevel j).card := by
  unfold NS.alpha
  have hjq : j < S14.q := by rw [S14_q]; exact hj
  simp only [hjq, ↓reduceIte]

/-- The top `alpha` value `alpha 14 = 91`. -/
lemma alpha_14 : S14.alpha 14 = 91 := by
  unfold NS.alpha
  rw [S14_q]
  simp only [lt_irrefl, ↓reduceIte]
  rw [XqMinusP_card]

/-- Cardinality of the left part: `|L| = 1453`. -/
  -- `|L| = Σ_{i<14} (14-i) α_i` from the general Apéry-level identity.
lemma L_card_14 : S14.L.card = 1453 := by
  have hq2 : 2 ≤ S14.q := by rw [S14_q]; norm_num
  rw [N2Assembly.L_card_eq_sum_alpha S14 hq2, S14_q]
  have hcongr : ∀ i ∈ Finset.range 14,
      (14 - i) * S14.alpha i = (14 - i) * xCard i := by
    intro i hi
    have hi14 : i < 14 := Finset.mem_range.mp hi
    rw [alpha_eq_Xlevel_lt14 hi14, Xlevel_card_lt14 i hi14]
  rw [Finset.sum_congr rfl hcongr]
  decide

/-- The `dq` invariant: `dq = 455`. -/
  -- `dq = Σ_{i≤14} α_i`, with `α_14 = 91`.
lemma dq_eq_455 : S14.dq = 455 := by
  have hq2 : 2 ≤ S14.q := by rw [S14_q]; norm_num
  rw [N2Assembly.dq_eq_sum_alpha S14 hq2, S14_q]
  rw [Finset.sum_range_succ]
  rw [alpha_14]
  have hcongr : ∀ i ∈ Finset.range 14, S14.alpha i = xCard i := by
    intro i hi
    have hi14 : i < 14 := Finset.mem_range.mp hi
    rw [alpha_eq_Xlevel_lt14 hi14, Xlevel_card_lt14 i hi14]
  rw [Finset.sum_congr rfl hcongr]
  decide

/-! ## Primitive elements and concentration -/

/-- Every positive element of `S14` is at least the multiplicity `1125`. -/
lemma mem_pos_ge_1125 {n : ℕ} (hn : n ∈ S14) (hpos : 0 < n) : 1125 ≤ n := by
  rw [S14_mem_iff] at hn
  rcases hn with hm | htop
  · rcases hm with ⟨l, hl, hsum⟩
    cases l with
    | nil => simp at hsum; omega
    | cons g t =>
        have hg := gens14_ge g (hl g (by simp))
        simp only [List.sum_cons] at hsum
        omega
  · omega

/-- An element of `S14` below `2 * 1125` is primitive. -/
lemma primitive_of_mem_lt_2250 {x : ℕ} (hx : x ∈ S14) (hxpos : 0 < x)
    (hxlt : x < 2250) : S14.IsPrimitive x := by
  refine ⟨hx, hxpos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge := mem_pos_ge_1125 hy hypos
  have hzge := mem_pos_ge_1125 hz hzpos
  omega

/-- Every generator is primitive. -/
lemma primitive_of_mem_gens14 {g : ℕ} (hg : g ∈ gens14) : S14.IsPrimitive g := by
  have hb := gens14_ge g hg
  have hlt := gens14_lt_1337 g hg
  exact primitive_of_mem_lt_2250 (Or.inl (InMonoid.of_mem hg))
    (by omega) (by omega)

/-- A primitive element of `S14` below the conductor is one of the four
generators. -/
lemma eq_gen_of_primitive_below {x : ℕ} (hx : S14.IsPrimitive x)
    (hxc : x < 14837) : x ∈ gens14 := by
  -- Below the conductor a primitive element is a monomial in the generators;
  -- a list of length `≥ 2` splits into two positive `S`-elements.
  have hxS : x ∈ S14 := hx.1
  rw [S14_mem_iff] at hxS
  rcases hxS with hmono | htop
  · rcases hmono with ⟨l, hl, hsum⟩
    cases l with
    | nil =>
        exfalso
        have hxpos := hx.2.1
        simp at hsum
        omega
    | cons g t =>
        cases t with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            rw [← hsum]
            exact hl g (by simp)
        | cons b t =>
            exfalso
            have hgmem : g ∈ gens14 := hl g (by simp)
            have hbtmem : ∀ a ∈ b :: t, a ∈ gens14 := by
              intro a ha
              exact hl a (by simp only [List.mem_cons] at ha ⊢; tauto)
            have hgpos : 0 < g := by have := gens14_ge g hgmem; omega
            have hbtpos : 0 < (b :: t).sum := by
              have hbmem : b ∈ gens14 := hbtmem b (by simp)
              have hb := gens14_ge b hbmem
              simp only [List.sum_cons]
              omega
            exact hx.2.2 g (b :: t).sum
              (Or.inl (InMonoid.of_mem hgmem))
              (Or.inl ⟨b :: t, hbtmem, rfl⟩) hgpos hbtpos (by
                simp only [List.sum_cons] at hsum ⊢
                omega)
  · omega

/-- The explicit finite set of left primitives. -/
def P14 : Finset ℕ := {1125, 1316, 1327, 1330}

/-- The generator list as a finset. -/
lemma gens14_toFinset : gens14.toFinset = P14 := by
  decide

/-- The left primitive set is exactly the four generators. -/
lemma Pleft14_eq : S14.Pleft = P14 := by
  rw [← gens14_toFinset]
  ext x
  constructor
  · intro hx
    have hx' := (NS.mem_Pleft).1 hx
    rw [S14_conductor] at hx'
    exact List.mem_toFinset.mpr
      (eq_gen_of_primitive_below ((NS.mem_primitives).1 hx'.1) hx'.2)
  · intro hx
    have hxg := List.mem_toFinset.mp hx
    rw [NS.mem_Pleft]
    refine ⟨(NS.mem_primitives).2 (primitive_of_mem_gens14 hxg), ?_⟩
    rw [S14_conductor]
    have hb := gens14_ge x hxg
    have hlt := gens14_lt_1337 x hxg
    omega

/-- The left primitive count is `4`. -/
lemma Pleft_card : S14.Pleft.card = 4 := by
  rw [Pleft14_eq]
  decide

/-- A non-minimal generator is Apéry. -/
lemma apery_of_gen_ne_1125 {g : ℕ} (hg : g ∈ gens14) (hne : g ≠ 1125) :
    g ∈ S14.apery := by
  have hb := gens14_ge g hg
  have hlt := gens14_lt_1337 g hg
  rw [S14.mem_apery]
  refine ⟨Or.inl (InMonoid.of_mem hg), Or.inr ?_⟩
  rw [S14_mult]
  intro hsub
  have hsubpos : 0 < g - 1125 := by omega
  have := mem_pos_ge_1125 hsub hsubpos
  omega

/-- A non-minimal generator lies in the first Apéry level. -/
lemma gen_mem_Xlevel_one {g : ℕ} (hg : g ∈ gens14) (hne : g ≠ 1125) :
    g ∈ S14.Xlevel 1 := by
  rw [S14.mem_Xlevel]
  refine ⟨apery_of_gen_ne_1125 hg hne, ?_⟩
  unfold NS.inLevel
  rw [S14_mult, S14_rho]
  have hb := gens14_ge g hg
  have hlt := gens14_lt_1337 g hg
  omega

/-- The first Apéry level is exactly `{1316,1327,1330}`. -/
lemma Xlevel_one_eq :
    S14.Xlevel 1 = ({1316, 1327, 1330} : Finset ℕ) := by
  ext x
  constructor
  · intro hx
    have hx' := (NS.mem_Xlevel).1 hx
    have hlev := hx'.2
    unfold NS.inLevel at hlev
    rw [S14_mult, S14_rho] at hlev
    have hxS : x ∈ S14 := (NS.mem_apery).1 hx'.1 |>.1
    have hxprim : S14.IsPrimitive x :=
      primitive_of_mem_lt_2250 hxS (by omega) (by omega)
    have hxg := eq_gen_of_primitive_below hxprim (by omega)
    have hxm : x ≠ 1125 := by
      intro h
      subst x
      have hm := Section5.mult_not_mem_Xlevel_one S14
      rw [S14_mult] at hm
      exact hm hx
    simp [gens14] at hxg
    rcases hxg with rfl | rfl | rfl | rfl
    · exact (hxm rfl).elim
    · simp
    · simp
    · simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact gen_mem_Xlevel_one (by simp [gens14]) (by norm_num)
    · exact gen_mem_Xlevel_one (by simp [gens14]) (by norm_num)
    · exact gen_mem_Xlevel_one (by simp [gens14]) (by norm_num)

/-- Concentration: `Pleft = {m} ∪ X_1`. -/
  -- Concentration: the left primitives are the four generators and the first
  -- Apéry level is exactly the three non-minimal generators.
lemma concentrated14 : Paper6Audit.Concentrated S14 := by
  unfold Paper6Audit.Concentrated Section5.firstLevelPrims
  rw [Pleft14_eq, Xlevel_one_eq, S14_mult]
  decide

/-! ## The strong-failure inequality -/

/-- The shifted bound at `(14,4)`: `Phi_14(4) = -544`. -/
lemma Phi14_4 : FinalConditional.Phi 14 4 = -544 := by
  rw [GeneralProfileBands.Phi_closed_form 14 4 (by norm_num)]
  decide

/-- `W_0 - rho = -558` for `S14`. -/
  -- Eliahou's `W_0 = |P ∩ L| |L| - q d_q + ρ` gives `355 - 913 = -558`.
lemma W0_sub_rho14 : S14.W0 - (S14.rho : ℤ) = -558 := by
  unfold NS.W0
  rw [Pleft_card, L_card_14, dq_eq_455, S14_q, S14_rho]
  norm_num

/-- The `(14,4)` concentrated strong-failure witness. -/
theorem strongFailConcentratedAt_14_4 :
    Paper6Audit.StrongFailConcentratedAt 14 4 := by
  refine ⟨S14, S14_q, Pleft_card, concentrated14, ?_⟩
  rw [W0_sub_rho14, Phi14_4]
  norm_num

end Paper6StrongFail14
