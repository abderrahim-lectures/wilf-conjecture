import NumericalSemigroup.Basic

/-!
# Order-3 closure for sparse Kunz deficits

This file formalizes Lemma 3.5 of
`results/counterexample-construction-3.md` (the order-3 closure lemma used
to eliminate the `3 ∣ m` sparse-layer shapes at `|L| = 3q + 7`):

If a numerical semigroup has depth `q ≥ 41` and its Kunz deficit partition
contains two deficits `≥ q - 2` at distinct residues `u, v`, while every
other deficit is at most `4`, then necessarily `u + v = m`, `3 ∣ m`, and
`{u, v} = {m/3, 2m/3}`.

The proof is complete and elementary.  The only numerical input is the
Kunz inequality `k_r ≤ k_i + k_j + ε`, derived from additivity of the
semigroup and minimality of the Apéry representative.  All arithmetic is
exact natural/integer arithmetic; no `native_decide`, no `sorry`.
-/

namespace NumericalSemigroup

namespace NS

variable {S : NS}

/-! ## Kunz coordinates from the Apéry set -/

/-- The Kunz coordinate `k_r = (w_r - r) / m`, where `w_r = S.aperyRep r`
is the least element of `S` in residue class `r`. -/
noncomputable def kunz (S : NS) (r : Fin S.mult) : ℕ :=
  (S.aperyRep r - r.1) / S.mult

/-- The Apéry representative dominates its residue. -/
lemma le_aperyRep (S : NS) (r : Fin S.mult) : r.1 ≤ S.aperyRep r := by
  by_cases h0 : r.1 = 0
  · omega
  · by_contra h
    have hr : r.1 < S.mult := r.2
    have hlt : S.aperyRep r < S.mult := by omega
    have hzero : S.aperyRep r = 0 :=
      S.eq_zero_of_mem_lt_mult (S.aperyRep_spec r).1 hlt
    have hmod := S.aperyRep_mod r
    rw [hzero, Nat.zero_mod] at hmod
    omega

/-- `w_r = r + m k_r`. -/
lemma aperyRep_eq_kunz (S : NS) (r : Fin S.mult) :
    S.aperyRep r = r.1 + S.mult * kunz S r := by
  unfold kunz
  have hle := le_aperyRep S r
  have hmod := S.aperyRep_mod r
  have hdiv := Nat.div_add_mod (S.aperyRep r) S.mult
  rw [hmod] at hdiv
  have hsub : S.aperyRep r - r.1 = S.mult * (S.aperyRep r / S.mult) := by omega
  rw [hsub, Nat.mul_div_cancel_left _ S.mult_pos, Nat.add_comm]
  exact hdiv.symm

/-- Kunz's inequality: for residues `i, j` and `r = (i+j) mod m`,
`k_r ≤ k_i + k_j + ⌊(i+j)/m⌋`. -/
lemma kunz_le (S : NS) (i j : Fin S.mult) :
    kunz S ⟨(i.1 + j.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩
      ≤ kunz S i + kunz S j + (i.1 + j.1) / S.mult := by
  let r : Fin S.mult := ⟨(i.1 + j.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩
  have hmem : S.aperyRep i + S.aperyRep j ∈ S :=
    S.add_mem (S.aperyRep_spec i).1 (S.aperyRep_spec j).1
  have hmod : (S.aperyRep i + S.aperyRep j) % S.mult = r.1 := by
    rw [Nat.add_mod, S.aperyRep_mod i, S.aperyRep_mod j]
  have hle : S.aperyRep r ≤ S.aperyRep i + S.aperyRep j :=
    S.aperyRep_le r hmem hmod
  rw [aperyRep_eq_kunz S r, aperyRep_eq_kunz S i, aperyRep_eq_kunz S j] at hle
  have hdiv := Nat.div_add_mod (i.1 + j.1) S.mult
  have hsum : r.1 + S.mult * ((i.1 + j.1) / S.mult) = i.1 + j.1 := by
    change (i.1 + j.1) % S.mult + S.mult * ((i.1 + j.1) / S.mult) = i.1 + j.1
    rw [Nat.add_comm]
    exact hdiv
  have hle' : r.1 + S.mult * kunz S r ≤
      r.1 + S.mult * (kunz S i + kunz S j + (i.1 + j.1) / S.mult) := by
    calc
      r.1 + S.mult * kunz S r
          ≤ (i.1 + S.mult * kunz S i) + (j.1 + S.mult * kunz S j) := hle
      _ = (i.1 + j.1) + S.mult * (kunz S i + kunz S j) := by ring
      _ = (r.1 + S.mult * ((i.1 + j.1) / S.mult)) +
            S.mult * (kunz S i + kunz S j) := by rw [hsum]
      _ = r.1 + S.mult * (kunz S i + kunz S j + (i.1 + j.1) / S.mult) := by ring
  have hcancel : S.mult * kunz S r ≤
      S.mult * (kunz S i + kunz S j + (i.1 + j.1) / S.mult) :=
    Nat.le_of_add_le_add_left hle'
  exact Nat.le_of_mul_le_mul_left hcancel S.mult_pos

/-! ## Kunz deficits -/

/-- The right-boundary indicator `δ_r = 1` iff `r > m - 1 - ρ`. -/
noncomputable def delta (S : NS) (r : Fin S.mult) : ℕ :=
  if S.mult - 1 - S.rho < r.1 then 1 else 0

lemma delta_le_one (S : NS) (r : Fin S.mult) : S.delta r ≤ 1 := by
  unfold delta
  split_ifs <;> omega

/-- The Kunz deficit `d_r = q - δ_r - k_r`, as an integer. -/
noncomputable def deficit (S : NS) (r : Fin S.mult) : ℤ :=
  (S.q : ℤ) - (S.delta r : ℤ) - (S.kunz r : ℤ)

/-- The deficit form of Kunz's inequality with the coarse constant `-2`:
for `r = (i+j) mod m` one has `d_r ≥ d_i + d_j - q - 2`.
(The sharp constant is `-1`; `-2` suffices because `q ≥ 41`.) -/
lemma deficit_kunz (S : NS) (i j : Fin S.mult) :
    S.deficit ⟨(i.1 + j.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩ ≥
      S.deficit i + S.deficit j - (S.q : ℤ) - 2 := by
  let r : Fin S.mult := ⟨(i.1 + j.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩
  have hk := kunz_le S i j
  change kunz S r ≤ kunz S i + kunz S j + (i.1 + j.1) / S.mult at hk
  have hkZ : (kunz S r : ℤ) ≤
      (kunz S i : ℤ) + (kunz S j : ℤ) + (((i.1 + j.1) / S.mult : ℕ) : ℤ) := by
    exact_mod_cast hk
  have hdi : (S.delta i : ℤ) ≤ 1 := by exact_mod_cast delta_le_one S i
  have hdj : (S.delta j : ℤ) ≤ 1 := by exact_mod_cast delta_le_one S j
  have hdr : (S.delta r : ℤ) ≤ 1 := by exact_mod_cast delta_le_one S r
  have hdi0 : (0 : ℤ) ≤ (S.delta i : ℤ) := by exact_mod_cast Nat.zero_le (S.delta i)
  have hdj0 : (0 : ℤ) ≤ (S.delta j : ℤ) := by exact_mod_cast Nat.zero_le (S.delta j)
  have hε : (((i.1 + j.1) / S.mult : ℕ) : ℤ) ≤ 1 := by
    have hlt : i.1 + j.1 < 2 * S.mult := by
      have hi := i.2
      have hj := j.2
      omega
    have hle : (i.1 + j.1) / S.mult ≤ 1 := by
      have h2 : (i.1 + j.1) / S.mult < 2 :=
        (Nat.div_lt_iff_lt_mul S.mult_pos).2 (by omega)
      omega
    exact_mod_cast hle
  unfold deficit
  change (S.q : ℤ) - (S.delta r : ℤ) - (S.kunz r : ℤ) ≥
    ((S.q : ℤ) - (S.delta i : ℤ) - (S.kunz i : ℤ)) +
      ((S.q : ℤ) - (S.delta j : ℤ) - (S.kunz j : ℤ)) - (S.q : ℤ) - 2
  omega

/-- `deficitNat r` is the deficit at the residue `r mod m`. -/
noncomputable def deficitNat (S : NS) (r : ℕ) : ℤ :=
  S.deficit ⟨r % S.mult, Nat.mod_lt _ S.mult_pos⟩

lemma deficitNat_of_lt (S : NS) {r : ℕ} (hr : r < S.mult) :
    S.deficitNat r = S.deficit ⟨r, hr⟩ := by
  unfold deficitNat
  rw [show (⟨r % S.mult, Nat.mod_lt r S.mult_pos⟩ : Fin S.mult) =
      ⟨r, hr⟩ from Fin.ext (Nat.mod_eq_of_lt hr)]

end NS

namespace Order3Closure

/-! ## The arithmetic core: order-3 closure -/

/-- Pure arithmetic form of order-3 closure.

Let `d : ℕ → ℤ` satisfy the coarse Kunz inequality
`d((i+j) mod m) ≥ d i + d j - q - 2` for all `1 ≤ i,j < m` with
`(i+j) mod m ≠ 0`.  If `q ≥ B + 7`, two distinct residues `u,v ∈ [1,m-1]`
have `d u, d v ≥ q - 2`, and every other residue in `[1,m-1]` has
`d r ≤ B`, then `u + v = m`, `3 ∣ m`, and `{u,v} = {m/3, 2m/3}`. -/
theorem order3_closure_arith
    (m q B : ℕ) (hm : 0 < m) (hq : B + 7 ≤ q)
    {u v : ℕ} (hu1 : 1 ≤ u) (hu2 : u < m)
    (hv1 : 1 ≤ v) (hv2 : v < m) (huv : u ≠ v)
    (d : ℕ → ℤ)
    (hdu : (q : ℤ) - 2 ≤ d u) (hdv : (q : ℤ) - 2 ≤ d v)
    (hrest : ∀ r, 1 ≤ r → r < m → r ≠ u → r ≠ v → d r ≤ (B : ℤ))
    (hkunz : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m →
      (i + j) % m ≠ 0 →
      d ((i + j) % m) ≥ d i + d j - (q : ℤ) - 2) :
    u + v = m ∧ 3 ∣ m ∧
      ((u = m / 3 ∧ v = 2 * (m / 3)) ∨
       (v = m / 3 ∧ u = 2 * (m / 3))) := by
  have hq6 : (B : ℤ) < (q : ℤ) - 6 := by
    have hqZ : (B : ℤ) + 7 ≤ (q : ℤ) := by exact_mod_cast hq
    omega
  have hmod_lt : ∀ x : ℕ, x % m < m := fun x => Nat.mod_lt x hm
  have hsum_lt2 : u + v < 2 * m := by omega
  -- Step 1: `(u + v) mod m = 0`
  have huv_mod : (u + v) % m = 0 := by
    by_contra hne
    have hr1 : 1 ≤ (u + v) % m := by
      have := hmod_lt (u + v)
      omega
    have hr2 : (u + v) % m < m := hmod_lt (u + v)
    have hne_u : (u + v) % m ≠ u := by
      intro heq
      have hdv := Nat.div_add_mod (u + v) m
      rw [heq] at hdv
      have hqle : (u + v) / m ≤ 1 := by
        have hlt : (u + v) / m < 2 :=
          (Nat.div_lt_iff_lt_mul hm).2 hsum_lt2
        omega
      interval_cases (u + v) / m <;> omega
    have hne_v : (u + v) % m ≠ v := by
      intro heq
      have hdv := Nat.div_add_mod (u + v) m
      rw [heq] at hdv
      have hqle : (u + v) / m ≤ 1 := by
        have hlt : (u + v) / m < 2 :=
          (Nat.div_lt_iff_lt_mul hm).2 hsum_lt2
        omega
      interval_cases (u + v) / m <;> omega
    have hle4 := hrest _ hr1 hr2 hne_u hne_v
    have hge := hkunz u v hu1 hu2 hv1 hv2 hne
    omega
  -- Hence `u + v = m` (since `0 < u+v < 2m`)
  have huv_eq : u + v = m := by
    have hdv := Nat.div_add_mod (u + v) m
    rw [huv_mod, Nat.add_zero] at hdv
    have hqlt : (u + v) / m < 2 :=
      (Nat.div_lt_iff_lt_mul hm).2 hsum_lt2
    interval_cases (u + v) / m <;> omega
  -- Step 2: `(2u) mod m = v`
  have h2u_mod : (u + u) % m = v := by
    by_contra hne_v
    have hlt2 : u + u < 2 * m := by omega
    by_cases h0 : (u + u) % m = 0
    · have hdv := Nat.div_add_mod (u + u) m
      rw [h0, Nat.add_zero] at hdv
      have hqlt : (u + u) / m < 2 :=
        (Nat.div_lt_iff_lt_mul hm).2 hlt2
      interval_cases (u + u) / m <;> omega
    · have hr1 : 1 ≤ (u + u) % m := by
        have := hmod_lt (u + u)
        omega
      have hr2 : (u + u) % m < m := hmod_lt (u + u)
      have hne_u : (u + u) % m ≠ u := by
        intro heq
        have hdv := Nat.div_add_mod (u + u) m
        rw [heq] at hdv
        have hqle : (u + u) / m ≤ 1 := by
          have hlt : (u + u) / m < 2 :=
            (Nat.div_lt_iff_lt_mul hm).2 hlt2
          omega
        interval_cases (u + u) / m <;> omega
      have hle4 := hrest _ hr1 hr2 hne_u hne_v
      have hge := hkunz u u hu1 hu2 hu1 hu2 h0
      omega
  -- Therefore `3u = m` or `3u = 2m`
  have h3u : 3 * u = m ∨ 3 * u = 2 * m := by
    have hdv := Nat.div_add_mod (u + u) m
    rw [h2u_mod] at hdv
    have hqlt : (u + u) / m < 2 :=
      (Nat.div_lt_iff_lt_mul hm).2 (by omega)
    interval_cases (u + u) / m <;> omega
  rcases h3u with hcase | hcase
  · -- `3u = m`
    have hdiv : m / 3 = u := by omega
    refine ⟨huv_eq, ⟨u, hcase.symm⟩, Or.inl ?_⟩
    omega
  · -- `3u = 2m`
    have h3dvd2m : 3 ∣ 2 * m := ⟨u, by omega⟩
    have h3m : 3 ∣ m := by
      rcases (Nat.prime_three.dvd_mul).1 h3dvd2m with h32 | h3m
      · norm_num at h32
      · exact h3m
    rcases h3m with ⟨t, ht⟩
    have hm3 : m / 3 = t := by
      rw [ht, Nat.mul_div_cancel_left t (by norm_num : 0 < 3)]
    have hu : u = 2 * t := by omega
    have hv : v = t := by omega
    refine ⟨huv_eq, ⟨t, ht⟩, Or.inr ?_⟩
    omega

/-- **Self-pair bound (Lemma 3.2 of the report).**  If `d_i = q - A` and
`2i mod m ≠ 0`, then `d_{2i mod m} ≥ q - 2A - 2`. -/
theorem self_pair_bound (S : NS) (i : Fin S.mult) (A : ℤ)
    (hdi : S.deficit i = (S.q : ℤ) - A)
    (_hne : (i.1 + i.1) % S.mult ≠ 0) :
    S.deficit ⟨(i.1 + i.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩ ≥
      (S.q : ℤ) - 2 * A - 2 := by
  have h := S.deficit_kunz i i
  rw [hdi] at h
  omega

/-! ## The numerical-semigroup theorem -/

/-- **Order-3 closure (Lemma 3.5 of the report).**  Let `S` be a numerical
semigroup of depth `q ≥ B + 7` with multiplicity `m`.  If two distinct
residues `u, v ∈ [1, m-1]` have Kunz deficits `d_u, d_v ≥ q - 2` and every
other residue in `[1, m-1]` has deficit at most `B`, then `u + v = m`,
`3 ∣ m`, and `{u, v} = {m/3, 2m/3}`.  (The report's Lemma 3.5 is the case
`B = 4`, `q ≥ 41`; the t=8 layer uses `B = 5`, `q ≥ 41`.) -/
theorem order3_closure (S : NS) (B : ℕ) (hq : B + 7 ≤ S.q)
    {u v : ℕ} (hu1 : 1 ≤ u) (hu2 : u < S.mult)
    (hv1 : 1 ≤ v) (hv2 : v < S.mult) (huv : u ≠ v)
    (hdu : (S.q : ℤ) - 2 ≤ S.deficitNat u)
    (hdv : (S.q : ℤ) - 2 ≤ S.deficitNat v)
    (hrest : ∀ r, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v →
      S.deficitNat r ≤ (B : ℤ)) :
    u + v = S.mult ∧ 3 ∣ S.mult ∧
      ((u = S.mult / 3 ∧ v = 2 * (S.mult / 3)) ∨
       (v = S.mult / 3 ∧ u = 2 * (S.mult / 3))) := by
  refine order3_closure_arith S.mult S.q B S.mult_pos hq
    hu1 hu2 hv1 hv2 huv S.deficitNat hdu hdv hrest ?_
  intro i j hi1 hi2 hj1 hj2 hne
  rw [S.deficitNat_of_lt (Nat.mod_lt (i + j) S.mult_pos),
      S.deficitNat_of_lt hi2, S.deficitNat_of_lt hj2]
  exact S.deficit_kunz ⟨i, hi2⟩ ⟨j, hj2⟩

/-- Report Lemma 3.5 in its original `q ≥ 41`, rest ≤ 4 form. -/
theorem order3_closure_B4 (S : NS) (hq : 41 ≤ S.q)
    {u v : ℕ} (hu1 : 1 ≤ u) (hu2 : u < S.mult)
    (hv1 : 1 ≤ v) (hv2 : v < S.mult) (huv : u ≠ v)
    (hdu : (S.q : ℤ) - 2 ≤ S.deficitNat u)
    (hdv : (S.q : ℤ) - 2 ≤ S.deficitNat v)
    (hrest : ∀ r, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v →
      S.deficitNat r ≤ 4) :
    u + v = S.mult ∧ 3 ∣ S.mult ∧
      ((u = S.mult / 3 ∧ v = 2 * (S.mult / 3)) ∨
       (v = S.mult / 3 ∧ u = 2 * (S.mult / 3))) :=
  order3_closure S 4 (by omega) hu1 hu2 hv1 hv2 huv hdu hdv
    (by simpa using hrest)

/-- The t=8 residual shapes have rest deficits ≤ 5; this is the corresponding
`q ≥ 41` close form. -/
theorem order3_closure_B5 (S : NS) (hq : 41 ≤ S.q)
    {u v : ℕ} (hu1 : 1 ≤ u) (hu2 : u < S.mult)
    (hv1 : 1 ≤ v) (hv2 : v < S.mult) (huv : u ≠ v)
    (hdu : (S.q : ℤ) - 2 ≤ S.deficitNat u)
    (hdv : (S.q : ℤ) - 2 ≤ S.deficitNat v)
    (hrest : ∀ r, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v →
      S.deficitNat r ≤ 5) :
    u + v = S.mult ∧ 3 ∣ S.mult ∧
      ((u = S.mult / 3 ∧ v = 2 * (S.mult / 3)) ∨
       (v = S.mult / 3 ∧ u = 2 * (S.mult / 3))) :=
  order3_closure S 5 (by omega) hu1 hu2 hv1 hv2 huv hdu hdv
    (by simpa using hrest)

end Order3Closure
end NumericalSemigroup
