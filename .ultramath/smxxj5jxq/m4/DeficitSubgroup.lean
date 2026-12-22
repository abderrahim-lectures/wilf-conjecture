import Order3Closure
import PFBound

/-!
# High-deficit residues form a subgroup of `ℤ/mℤ`

This generalizes the order-3 closure argument.  Let `S` be a numerical
semigroup of depth `q` and multiplicity `m`.  Fix integers `A, B ≥ 0` with
`q ≥ B + 2A + 3`, and let

  `L = { r ∈ [1, m-1] : d_r ≥ q - A }`

be the set of residues whose Kunz deficit is at least `q - A`.
Assume that every residue with `d_r < q - A` in fact has `d_r ≤ B`
(i.e. there is no deficit strictly between `B` and `q - A`).

Then `L ∪ {0}` is closed under addition modulo `m`: for `u, v ∈ L`
with `(u+v) mod m ≠ 0`, Kunz's inequality gives
`d_{(u+v) mod m} ≥ d_u + d_v - q - 2 ≥ q - 2A - 2 > B`,
so the target cannot have deficit `< q - A` and must again lie in `L`.

By `finset_mod_closure_classification`, a finite nonempty subset of
`[0, m-1]` containing `0` and closed under addition modulo `m` is the
subgroup `{0, d, 2d, ..., m-d}` for a divisor `d` of `m`.  Consequently
`|L| + 1` divides `m` and `L = {d, 2d, ..., |L|·d}` with `d = m/(|L|+1)`.

For `|L| = 2` this recovers order-3 closure: `3 ∣ m` and
`L = {m/3, 2m/3}`.
-/

namespace NumericalSemigroup

namespace NS

variable {S : NS}

/-- The set of residues in `[1, m-1]` with deficit at least `q - A`. -/
noncomputable def highDeficitSet (S : NS) (A : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (S.mult - 1)).filter
    (fun r => (S.q : ℤ) - (A : ℤ) ≤ S.deficitNat r)

lemma mem_highDeficitSet {A r : ℕ} :
    r ∈ S.highDeficitSet A ↔
      1 ≤ r ∧ r < S.mult ∧ (S.q : ℤ) - (A : ℤ) ≤ S.deficitNat r := by
  classical
  unfold highDeficitSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨h.1.1, by have := S.mult_pos; omega, h.2⟩
  · intro h
    exact ⟨⟨h.1, by omega⟩, h.2.2⟩

/-- **High-deficit subgroup structure.**  If `q ≥ B + 2A + 3` and there is
no deficit in `(B, q - A)`, then the high-deficit residues `L` satisfy
`L ∪ {0} = {0, d, 2d, ..., m-d}` for a divisor `d` of `m`; in particular
`|L| + 1 ∣ m` and `m = (|L| + 1) d`. -/
theorem highDeficitSet_structure (A B : ℕ)
    (hq : B + 2 * A + 3 ≤ S.q)
    (hgap : ∀ r, 1 ≤ r → r < S.mult →
      S.deficitNat r < (S.q : ℤ) - (A : ℤ) →
      S.deficitNat r ≤ (B : ℤ)) :
    ∃ d : ℕ, 0 < d ∧ S.mult = ((S.highDeficitSet A).card + 1) * d ∧
      S.highDeficitSet A =
        (Finset.range (S.highDeficitSet A).card).image
          (fun k => (k + 1) * d) := by
  let L : Finset ℕ := S.highDeficitSet A
  let H : Finset ℕ := insert 0 L
  have hqZ : (B : ℤ) + 2 * (A : ℤ) + 3 ≤ (S.q : ℤ) := by exact_mod_cast hq
  have hHsub : ∀ x ∈ H, x < S.mult := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxL
    · exact S.mult_pos
    · exact ((S.mem_highDeficitSet).1 hxL).2.1
  have hH0 : 0 ∈ H := Finset.mem_insert_self 0 L
  have hHcl : ∀ a ∈ H, ∀ b ∈ H, (a + b) % S.mult ∈ H := by
    intro a ha b hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haL
    · rcases hb with rfl | hbL
      · simpa using hH0
      · have hblt : b < S.mult := ((S.mem_highDeficitSet).1 hbL).2.1
        have hres : (0 + b) % S.mult = b := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt hblt]
        rw [hres]
        exact Finset.mem_insert.mpr (Or.inr hbL)
    · rcases hb with rfl | hbL
      · have halt : a < S.mult := ((S.mem_highDeficitSet).1 haL).2.1
        have hres : (a + 0) % S.mult = a := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt halt]
        rw [hres]
        exact Finset.mem_insert.mpr (Or.inr haL)
      · rcases (S.mem_highDeficitSet).1 haL with ⟨ha1, halt, haT⟩
        rcases (S.mem_highDeficitSet).1 hbL with ⟨hb1, hblt, hbT⟩
        by_cases hzero : (a + b) % S.mult = 0
        · rw [hzero]
          exact Finset.mem_insert.mpr (Or.inl rfl)
        · have hrlt : (a + b) % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
          have hr1 : 1 ≤ (a + b) % S.mult := by omega
          have hdk : S.deficitNat ((a + b) % S.mult) ≥
              S.deficitNat a + S.deficitNat b - (S.q : ℤ) - 2 := by
            rw [S.deficitNat_of_lt hrlt, S.deficitNat_of_lt halt,
              S.deficitNat_of_lt hblt]
            exact S.deficit_kunz ⟨a, halt⟩ ⟨b, hblt⟩
          have hge : S.deficitNat ((a + b) % S.mult) ≥
              (S.q : ℤ) - 2 * (A : ℤ) - 2 := by omega
          have hgtB : (B : ℤ) < S.deficitNat ((a + b) % S.mult) := by omega
          have hrT : (S.q : ℤ) - (A : ℤ) ≤ S.deficitNat ((a + b) % S.mult) := by
            by_contra hnot
            have hltT : S.deficitNat ((a + b) % S.mult) <
                (S.q : ℤ) - (A : ℤ) := by omega
            have := hgap ((a + b) % S.mult) hr1 hrlt hltT
            omega
          have hrL : (a + b) % S.mult ∈ L := by
            rw [show L = S.highDeficitSet A from rfl]
            exact (S.mem_highDeficitSet).2 ⟨hr1, hrlt, hrT⟩
          exact Finset.mem_insert.mpr (Or.inr hrL)
  rcases finset_mod_closure_classification S.mult_pos H hHsub hH0 hHcl with
    ⟨d, hdpos, hdvd, hHclass⟩
  have h0not : 0 ∉ L := by
    intro h0
    have := ((S.mem_highDeficitSet).1 h0).1
    omega
  have hHcard : H.card = L.card + 1 := by
    dsimp [H]
    rw [Finset.card_insert_of_notMem h0not]
  have hHcard' : H.card = S.mult / d := by
    rw [hHclass]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k1 _ k2 _ hk
      exact Nat.eq_of_mul_eq_mul_right hdpos hk
  have hmul : S.mult = (L.card + 1) * d := by
    have h1 : S.mult / d = L.card + 1 := by omega
    have h2 : S.mult / d * d = S.mult := Nat.div_mul_cancel hdvd
    rw [h1] at h2
    exact h2.symm
  refine ⟨d, hdpos, ?_, ?_⟩
  · exact hmul
  · -- identify `L` with the positive multiples of `d`
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hxL
      have hxH : x ∈ H := Finset.mem_insert.mpr (Or.inr hxL)
      rw [hHclass, Finset.mem_image] at hxH
      rcases hxH with ⟨k, hk, hkx⟩
      have hxpos : 0 < x := (S.mem_highDeficitSet).1 hxL |>.1
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        simp at hkx
        omega
      have hklt : k < S.mult / d := by
        have hHc := hHcard
        rw [hHcard'] at hHc
        have := Finset.mem_range.mp hk
        omega
      refine ⟨k - 1, ?_, ?_⟩
      · have hLcard : S.mult / d = (S.highDeficitSet A).card + 1 := by
          have hHc := hHcard
          rw [hHcard'] at hHc
          dsimp [L] at hHc
          omega
        omega
      · have hk_eq : k - 1 + 1 = k := by omega
        rw [← hkx, hk_eq]
    · intro hx
      rcases hx with ⟨k, hk, rfl⟩
      have hklt : k < L.card := hk
      have hxpos : 0 < (k + 1) * d := Nat.mul_pos (by omega) hdpos
      have hxlt : (k + 1) * d < S.mult := by
        rw [hmul]
        have hlt : k + 1 < L.card + 1 := by omega
        exact Nat.mul_lt_mul_of_pos_right hlt hdpos
      have hxH : (k + 1) * d ∈ H := by
        rw [hHclass, Finset.mem_image]
        refine ⟨k + 1, ?_, rfl⟩
        rw [Finset.mem_range]
        have hHc := hHcard
        rw [hHcard'] at hHc
        omega
      rw [Finset.mem_insert] at hxH
      rcases hxH with h0 | hL
      · omega
      · exact hL

/-- Corollary: the number of high-deficit residues plus one divides `m`. -/
theorem highDeficitSet_card_dvd (A B : ℕ)
    (hq : B + 2 * A + 3 ≤ S.q)
    (hgap : ∀ r, 1 ≤ r → r < S.mult →
      S.deficitNat r < (S.q : ℤ) - (A : ℤ) →
      S.deficitNat r ≤ (B : ℤ)) :
    ((S.highDeficitSet A).card + 1) ∣ S.mult := by
  rcases S.highDeficitSet_structure A B hq hgap with ⟨d, _, hmul, _⟩
  exact ⟨d, hmul⟩

/-- The single-high-deficit case: if `|L| = 1`, then `m` is even and the
unique high-deficit residue is `m/2`. -/
theorem highDeficitSet_card_one (A B : ℕ)
    (hq : B + 2 * A + 3 ≤ S.q)
    (hgap : ∀ r, 1 ≤ r → r < S.mult →
      S.deficitNat r < (S.q : ℤ) - (A : ℤ) →
      S.deficitNat r ≤ (B : ℤ))
    (hcard1 : (S.highDeficitSet A).card = 1) :
    2 ∣ S.mult ∧ (S.highDeficitSet A) = {S.mult / 2} := by
  rcases S.highDeficitSet_structure A B hq hgap with ⟨d, hdpos, hmul, hL⟩
  have h2 : 2 * d = S.mult := by
    rw [hcard1] at hmul
    simpa using hmul.symm
  have hdiv2 : 2 ∣ S.mult := ⟨d, by omega⟩
  have hd : d = S.mult / 2 := by
    have hdm : S.mult / 2 = d := by
      rw [← h2, Nat.mul_div_cancel_left d (by norm_num : 0 < 2)]
    exact hdm.symm
  refine ⟨hdiv2, ?_⟩
  rw [hcard1] at hL
  rw [hL, hd]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num
  · intro hx
    subst hx
    exact ⟨0, by simp, by norm_num⟩

/-- Order-3 closure as a corollary of the subgroup structure: if there are
exactly two high-deficit residues `L = {u,v}` (with `u < v`) and no deficit
lies in `(B, q-A)`, then `3 ∣ m` and `{u,v} = {m/3, 2m/3}`. -/
theorem highDeficitSet_card_two (A B : ℕ)
    (hq : B + 2 * A + 3 ≤ S.q)
    (hgap : ∀ r, 1 ≤ r → r < S.mult →
      S.deficitNat r < (S.q : ℤ) - (A : ℤ) →
      S.deficitNat r ≤ (B : ℤ))
    (hcard2 : (S.highDeficitSet A).card = 2) :
    3 ∣ S.mult ∧
      (S.highDeficitSet A) =
        ({S.mult / 3, 2 * (S.mult / 3)} : Finset ℕ) := by
  rcases S.highDeficitSet_structure A B hq hgap with ⟨d, hdpos, hmul, hL⟩
  have h3 : 3 * d = S.mult := by
    rw [hcard2] at hmul
    simpa using hmul.symm
  have hdiv3 : 3 ∣ S.mult := ⟨d, by omega⟩
  have hd : d = S.mult / 3 := by
    have hdm : S.mult / 3 = d := by
      rw [← h3, Nat.mul_div_cancel_left d (by norm_num : 0 < 3)]
    exact hdm.symm
  refine ⟨hdiv3, ?_⟩
  rw [hcard2] at hL
  rw [hL]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · left
      rw [hd]
      norm_num
    · right
      rw [hd]
  · intro hx
    rcases hx with rfl | rfl
    · refine ⟨0, by simp, ?_⟩
      rw [hd]
      norm_num
    · refine ⟨1, by simp, ?_⟩
      rw [hd]

end NS

end NumericalSemigroup
