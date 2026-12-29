import NumericalSemigroup.Paper13Core

/-!
# Paper 13, Section 4: residue-aware bounds

This module proves the structural lemmas of `papers/wilf-sparse-q40.tex`
Section `sec:residue`: `lem:pairsumbound`, `cor:large`, `lem:selfpair`,
`cor:selfpair`, `lem:cycle`, `lem:drop` and `lem:dropzero`.  All statements
are over the project `NS` API and the deficit coordinates of Paper 9.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Pair-sum and large-deficit bounds -/

/-- **Lemma `lem:pairsumbound`.**  If `w_u + w_v = w_r` with nonzero
residues `u,v,r`, then `d_u + d_v ≥ q - 1`.  This is the immediate
consequence of the deficit identity `Paper9.lem_deficit`. -/
theorem lem_pairsumbound (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : Paper9.aperyW S u + Paper9.aperyW S v = Paper9.aperyW S r) :
    S.q - 1 ≤ Paper9.deficit S u + Paper9.deficit S v := by
  have hd := Paper9.lem_deficit S hu1 hum hv1 hvm hr1 hrm hsum
  rcases hd with ⟨_hpos, hid, _himp⟩
  have hdr : (0 : ℤ) ≤ (Paper9.deficit S r : ℤ) := by positivity
  have hint : ((S.q : ℤ) - 1) ≤
      (Paper9.deficit S u : ℤ) + (Paper9.deficit S v : ℤ) := by
    rcases hid.2 with h | h | h <;> linarith
  have hq1 : 1 ≤ S.q := S.q_pos
  have hqcast : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    rw [Nat.cast_sub hq1]; norm_num
  have hsumcast : ((Paper9.deficit S u + Paper9.deficit S v : ℕ) : ℤ) =
      (Paper9.deficit S u : ℤ) + (Paper9.deficit S v : ℤ) := by
    push_cast; ring
  have hnat : ((S.q - 1 : ℕ) : ℤ) ≤
      ((Paper9.deficit S u + Paper9.deficit S v : ℕ) : ℤ) := by
    rw [hqcast, hsumcast]; exact hint
  exact_mod_cast hnat

/-- **Corollary `cor:large`.**  Every decomposable pair has at least one
endpoint in the large-deficit set `ℒ = {r : 2 d_r ≥ q-1}`. -/
theorem cor_large (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : Paper9.aperyW S u + Paper9.aperyW S v = Paper9.aperyW S r) :
    u ∈ largeDeficitSet S ∨ v ∈ largeDeficitSet S := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨huNot, hvNot⟩ := hnot
  have hu2 : ¬ (S.q - 1 ≤ 2 * Paper9.deficit S u) := by
    intro h; exact huNot ((mem_largeDeficitSet).mpr ⟨hu1, hum, h⟩)
  have hv2 : ¬ (S.q - 1 ≤ 2 * Paper9.deficit S v) := by
    intro h; exact hvNot ((mem_largeDeficitSet).mpr ⟨hv1, hvm, h⟩)
  have hp := lem_pairsumbound S hu1 hum hv1 hvm hr1 hrm hsum
  omega

/-! ## Self-pair bounds -/

/-- **Lemma `lem:selfpair`.**  If `d_i = q - A` and `2i ≢ 0 (mod m)`, then
the residue `2i mod m` has deficit at least `q - 2A - 2`. -/
theorem lem_selfpair (S : NS) {i A : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 1 ≤ A) (hdi : Paper9.deficit S i = S.q - A)
    (hne : 2 * i % S.mult ≠ 0) :
    S.q - (2 * A + 2) ≤ Paper9.deficit S (2 * i % S.mult) := by
  by_cases hAq : A ≤ S.q
  · set m := S.mult with hmdef
    set r0 := 2 * i % m with hr0def
    have hmpos : 0 < m := S.mult_pos
    have hr0lt : r0 < m := by
      rw [hr0def]; exact Nat.mod_lt _ hmpos
    have hr0pos : 1 ≤ r0 := by
      have : r0 ≠ 0 := by simpa [hr0def, hmdef] using hne
      omega
    -- `k_i = b_i - d_i = A - δ_i ≤ A`.
    have hk_le : Paper9.kunzK S i ≤ A := by
      have hk_b : Paper9.kunzK S i ≤ Paper9.bcoef S i :=
        Paper9.kunzK_le_bcoef (S := S) hi1 him
      have hsum_kb : Paper9.kunzK S i + Paper9.deficit S i = Paper9.bcoef S i := by
        unfold Paper9.deficit; omega
      have hb := Paper9.bcoef_eq_q_sub_deltaBit S i
      have hdel := Paper9.deltaBit_le_one S i
      omega
    -- `eps0 = floor(2i/m) ∈ {0,1}` and `2i = m*eps0 + r0`.
    set eps0 := 2 * i / m with hepsdef
    have htwo : 2 * i = m * eps0 + r0 := by
      rw [hr0def, hmdef, hepsdef]
      exact (Nat.div_add_mod (2 * i) S.mult).symm
    have heps_le : eps0 ≤ 1 := by
      have hlt : 2 * i < m * 2 := by omega
      have hdivlt : eps0 < 2 := by
        rw [hepsdef]
        exact (Nat.div_lt_iff_lt_mul hmpos).2 (by simpa [Nat.mul_comm] using hlt)
      omega
    -- `w_i + w_i ∈ S` and has residue `r0`.
    have hw_mem : Paper9.aperyW S i + Paper9.aperyW S i ∈ S :=
      S.add_mem (Paper9.aperyW_mem him) (Paper9.aperyW_mem him)
    have hw_mod : (Paper9.aperyW S i + Paper9.aperyW S i) % m = r0 := by
      calc
        (Paper9.aperyW S i + Paper9.aperyW S i) % m
            = (Paper9.aperyW S i % m + Paper9.aperyW S i % m) % m :=
              Nat.add_mod _ _ _
        _ = (i + i) % m := by rw [Paper9.aperyW_mod him]
        _ = (2 * i) % m := by rw [show i + i = 2 * i from by omega]
        _ = r0 := by rw [hr0def, hmdef]
    have hle : Paper9.aperyW S r0 ≤
        Paper9.aperyW S i + Paper9.aperyW S i :=
      (Paper9.mem_iff_aperyW_le (S := S) (r := r0) hr0lt hw_mod).mp hw_mem
    have hwr0 := Paper9.aperyW_eq_residue_add_mul_kunzK (S := S) hr0lt
    have hwi := Paper9.aperyW_eq_residue_add_mul_kunzK (S := S) him
    have hle' : r0 + m * Paper9.kunzK S r0 ≤
        2 * i + m * (2 * Paper9.kunzK S i) := by
      have hwr0m : Paper9.aperyW S r0 = r0 + m * Paper9.kunzK S r0 := by
        rw [hwr0, ← hmdef]
      have hwim : Paper9.aperyW S i = i + m * Paper9.kunzK S i := by
        rw [hwi, ← hmdef]
      rw [hwr0m, hwim] at hle
      have hrhs : i + m * Paper9.kunzK S i + (i + m * Paper9.kunzK S i) =
          2 * i + m * (2 * Paper9.kunzK S i) := by ring
      rwa [hrhs] at hle
    have hcancel : m * Paper9.kunzK S r0 ≤
        m * (eps0 + 2 * Paper9.kunzK S i) := by
      have htmp : m * Paper9.kunzK S r0 + r0 ≤
          m * (eps0 + 2 * Paper9.kunzK S i) + r0 := by
        calc
          m * Paper9.kunzK S r0 + r0 = r0 + m * Paper9.kunzK S r0 := by ring
          _ ≤ 2 * i + m * (2 * Paper9.kunzK S i) := hle'
          _ = (m * eps0 + r0) + m * (2 * Paper9.kunzK S i) := by rw [htwo]
          _ = m * (eps0 + 2 * Paper9.kunzK S i) + r0 := by ring
      exact (Nat.add_le_add_iff_right).mp htmp
    have hkr0_le : Paper9.kunzK S r0 ≤ eps0 + 2 * Paper9.kunzK S i :=
      Nat.le_of_mul_le_mul_left hcancel hmpos
    have hkr0_le' : Paper9.kunzK S r0 ≤ 2 * A + 1 := by omega
    -- `d_{r0} = b_{r0} - k_{r0}` and `b_{r0} ≥ q - 1`.
    have hk_b_r0 : Paper9.kunzK S r0 ≤ Paper9.bcoef S r0 :=
      Paper9.kunzK_le_bcoef (S := S) hr0pos hr0lt
    have hkb : Paper9.kunzK S r0 + Paper9.deficit S r0 = Paper9.bcoef S r0 := by
      unfold Paper9.deficit; omega
    have hb_ge : S.q - 1 ≤ Paper9.bcoef S r0 := by
      unfold Paper9.bcoef
      by_cases hcase : r0 ≤ Paper9.rstar S
      · rw [ite_eq_left hcase]
        have := S.q_pos
        omega
      · rw [ite_eq_right hcase]
    have hq1 : 1 ≤ S.q := S.q_pos
    -- Rewrite `q - (2A+2)` equivalently; `omega` closes the natural inequality.
    change S.q - (2 * A + 2) ≤ Paper9.deficit S r0
    omega
  · -- `A > q`: the left side vanishes.
    have hzero : S.q - (2 * A + 2) = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

/-- **Corollary `cor:selfpair`.**  If the maximal positive deficit `a1` is
attained at `i` and `a2 < q - 2A - 2`, then `2i ≡ 0 (mod m)`, `m` is even
and `i = m/2`. -/
theorem cor_selfpair (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = a1 S)
    (hdom : a2 S < S.q - 2 * (S.q - a1 S) - 2) :
    2 * i % S.mult = 0 ∧ S.mult = 2 * i ∧ i = S.mult / 2 := by
  classical
  set A := S.q - a1 S with hAdef
  -- `hdom` forces `q ≥ 3`, hence `a1 ≤ q - 1 ≤ q`, so `q - A = a1`.
  have hq3 : 3 ≤ S.q := by
    by_contra hlt
    have hqle : S.q ≤ 2 := by omega
    have hrhs : S.q - 2 * A - 2 = 0 := by omega
    rw [hrhs] at hdom
    omega
  have hq2 : 2 ≤ S.q := by omega
  have ha1_le : a1 S ≤ S.q - 1 := a1_le_pred S hq2
  have hA_le_q : A ≤ S.q := by omega
  have hA_pos : 1 ≤ A := by
    by_contra hzero
    have hA0 : A = 0 := by omega
    have : a1 S = S.q := by omega
    omega
  have hdi' : Paper9.deficit S i = S.q - A := by
    rw [hAdef]
    omega
  have hdom' : a2 S < S.q - (2 * A + 2) := by
    rw [hAdef] at hdom ⊢
    omega
  -- Suppose `2i mod m ≠ 0`.
  have hmod0 : 2 * i % S.mult = 0 := by
    by_contra hne
    have hlow := lem_selfpair S hi1 him hA_pos hdi' hne
    have hlt : a2 S < Paper9.deficit S (2 * i % S.mult) := lt_of_lt_of_le hdom' hlow
    have hr0lt : 2 * i % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
    have hr0pos : 1 ≤ 2 * i % S.mult := by
      have : 2 * i % S.mult ≠ 0 := hne
      omega
    have hr0_ne_i : 2 * i % S.mult ≠ i := by
      intro hEq
      have hdm := Nat.div_add_mod (2 * i) S.mult
      have hquot : 2 * i / S.mult ≤ 1 := by
        have hlt2 : 2 * i < 2 * S.mult := by omega
        have h := (Nat.div_lt_iff_lt_mul S.mult_pos).2 hlt2
        omega
      rw [hEq] at hdm
      rcases Nat.eq_zero_or_pos (2 * i / S.mult) with h0 | hpos
      · rw [h0] at hdm; simp at hdm; omega
      · have hqeq : 2 * i / S.mult = 1 := by omega
        rw [hqeq] at hdm
        simp at hdm
        omega
    have hle_a2 := deficit_le_a2_of_ne_a1 S hr0pos hr0lt hi1 him
      hr0_ne_i hdi
    omega
  -- From `2i ≡ 0 (mod m)` with `0 < 2i < 2m`, conclude `m = 2i`.
  have hm_dvd : S.mult ∣ 2 * i := Nat.dvd_of_mod_eq_zero hmod0
  have hmpos : 0 < S.mult := S.mult_pos
  have h2eq : S.mult = 2 * i := by
    rcases hm_dvd with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hk
      omega
    have hklt : k < 2 := by
      have hlt2 : 2 * i < S.mult * 2 := by omega
      rw [hk] at hlt2
      exact (Nat.mul_lt_mul_left hmpos).mp (by simpa [Nat.mul_comm] using hlt2)
    have hk1 : k = 1 := by omega
    subst hk1
    simp at hk
    omega
  refine ⟨hmod0, h2eq, ?_⟩
  rw [h2eq]
  have hdiv : (2 * i) / 2 = i :=
    Nat.mul_div_right i (by norm_num)
  exact hdiv.symm

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Apéry positivity and witness uniqueness -/

/-- Every nonzero Apéry element is strictly positive. -/
lemma aperyW_pos_of_pos (S : NS) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    0 < Paper9.aperyW S r := by
  have h := Paper9.aperyW_eq_residue_add_mul_kunzK (S := S) hrm
  rw [h]
  omega

/-- A target residue has at most one source residue `j` in a witness
`w_i + w_j = w_r` (because `w_j mod m = j`). -/
lemma witnessVia_source_unique (S : NS) {i r j1 j2 : ℕ}
    (hj1 : 1 ≤ j1) (hj1m : j1 < S.mult)
    (hj2 : 1 ≤ j2) (hj2m : j2 < S.mult)
    (hr : r < S.mult)
    (h1 : Paper9.aperyW S i + Paper9.aperyW S j1 = Paper9.aperyW S r)
    (h2 : Paper9.aperyW S i + Paper9.aperyW S j2 = Paper9.aperyW S r) :
    j1 = j2 := by
  have hw : Paper9.aperyW S j1 = Paper9.aperyW S j2 := by omega
  calc
    j1 = Paper9.aperyW S j1 % S.mult := (Paper9.aperyW_mod hj1m).symm
    _ = Paper9.aperyW S j2 % S.mult := by rw [hw]
    _ = j2 := Paper9.aperyW_mod hj2m

/-- A witness `w_i + w_j = w_r` determines the target residue modulo `m`. -/
lemma witnessVia_mod_eq (S : NS) {i j r : ℕ}
    (him : i < S.mult) (hjm : j < S.mult) (hrm : r < S.mult)
    (h : Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S r) :
    (i + j) % S.mult = r := by
  have hmod := congrArg (fun x : ℕ => x % S.mult) h
  rw [Nat.add_mod, Paper9.aperyW_mod him, Paper9.aperyW_mod hjm,
    Paper9.aperyW_mod hrm] at hmod
  simpa [Nat.mod_eq_of_lt him, Nat.mod_eq_of_lt hjm, Nat.mod_eq_of_lt hrm] using hmod

/-- Two opposite directions `w_i + w_x = w_y` and `w_i + w_y = w_x` are
impossible because `w_i > 0`. -/
lemma no_both_witness_directions (S : NS) {i x y : ℕ}
    (hwi : 0 < Paper9.aperyW S i)
    (h1 : Paper9.aperyW S i + Paper9.aperyW S x = Paper9.aperyW S y)
    (h2 : Paper9.aperyW S i + Paper9.aperyW S y = Paper9.aperyW S x) : False := by
  omega

/-- If `0 < r < 2i` and `r ≠ i`, then `1 ≤ r % i`. -/
lemma mod_pos_of_lt_two_mul {i r : ℕ} (hi : 0 < i) (hr0 : 0 < r)
    (hrlt : r < 2 * i) (hrne : r ≠ i) : 1 ≤ r % i := by
  by_contra h
  have h0 : r % i = 0 := by omega
  have hdm := Nat.div_add_mod r i
  rw [h0] at hdm
  have hqle : r / i ≤ 1 := by
    have h := (Nat.div_lt_iff_lt_mul hi).2 (by simpa [Nat.mul_comm] using hrlt)
    omega
  rcases Nat.eq_zero_or_pos (r / i) with hq0 | hqpos
  · rw [hq0] at hdm; simp at hdm; omega
  · have hq1 : r / i = 1 := by omega
    rw [hq1] at hdm; simp at hdm; omega

/-- For `r < 2i`, `r` is either `r % i` or `r % i + i`. -/
lemma eq_mod_or_mod_add_of_lt_two_mul {i r : ℕ} (hi : 0 < i) (hlt : r < 2 * i) :
    r = r % i ∨ r = r % i + i := by
  have hdm := Nat.div_add_mod r i
  have hqle : r / i ≤ 1 := by
    have h := (Nat.div_lt_iff_lt_mul hi).2 (by simpa [Nat.mul_comm] using hlt)
    omega
  rcases Nat.eq_zero_or_pos (r / i) with hq0 | hqpos
  · left; rw [hq0] at hdm; simp at hdm; omega
  · right
    have hq1 : r / i = 1 := by omega
    rw [hq1] at hdm; simp at hdm; omega

/-- In the low half `0 < x < i`, the congruence `(i+j) mod (2i) = x` forces
`j = x + i` for `1 ≤ j < 2i`. -/
lemma source_eq_low {m i x j : ℕ} (hm : m = 2 * i) (hi1 : 1 ≤ i)
    (hx0 : 0 < x) (hxi : x < i)
    (hj1 : 1 ≤ j) (hjm : j < m) (hmod : (i + j) % m = x) : j = x + i := by
  have hmpos : 0 < m := by omega
  have hdm := Nat.div_add_mod (i + j) m
  have hqle : (i + j) / m ≤ 1 := by
    have hlt : i + j < 2 * m := by omega
    have h := (Nat.div_lt_iff_lt_mul hmpos).2 (by simpa [Nat.mul_comm] using hlt)
    omega
  rw [hmod] at hdm
  rcases Nat.eq_zero_or_pos ((i + j) / m) with hq0 | hqpos
  · rw [hq0] at hdm; simp at hdm; omega
  · have hq1 : (i + j) / m = 1 := by omega
    rw [hq1] at hdm; simp at hdm; omega

/-- In the high half `0 < x < i`, the congruence `(i+j) mod (2i) = x+i`
forces `j = x` for `1 ≤ j < 2i`. -/
lemma source_eq_high {m i x j : ℕ} (hm : m = 2 * i) (hi1 : 1 ≤ i)
    (hx0 : 0 < x) (hxi : x < i)
    (hj1 : 1 ≤ j) (hjm : j < m) (hmod : (i + j) % m = x + i) : j = x := by
  have hmpos : 0 < m := by omega
  have hdm := Nat.div_add_mod (i + j) m
  have hqle : (i + j) / m ≤ 1 := by
    have hlt : i + j < 2 * m := by omega
    have h := (Nat.div_lt_iff_lt_mul hmpos).2 (by simpa [Nat.mul_comm] using hlt)
    omega
  rw [hmod] at hdm
  rcases Nat.eq_zero_or_pos ((i + j) / m) with hq0 | hqpos
  · rw [hq0] at hdm; simp at hdm; omega
  · have hq1 : (i + j) / m = 1 := by omega
    rw [hq1] at hdm; simp at hdm; omega

/-! ## The involution cycle bound `lem:cycle` -/

/-- **Lemma `lem:cycle`.**  If `m = 2i`, then the number `s_i` of
decomposable residues with a witnessing pair involving `i` is at most
`m/2 - 1`.  The map `r ↦ r mod i` sends the witnessing residues injectively
to the `i-1` cycles `{x, x+i}`, since opposite directions in one cycle are
impossible. -/
theorem lem_cycle (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (hm : S.mult = 2 * i) :
    selfPairCount S i ≤ S.mult / 2 - 1 := by
  classical
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hself : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  have him : i < S.mult := by omega
  have hi_pos : 0 < i := by omega
  have htgt : ∀ r ∈ W, r % i ∈ Finset.Ico 1 i := by
    intro r hr
    obtain ⟨hrDec, hrWit⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
    have hrne : r ≠ i := by
      intro hri
      rcases hrWit with ⟨j, hj1, hjm, hsum⟩
      have hwj : 0 < Paper9.aperyW S j := aperyW_pos_of_pos S hj1 hjm
      have hwi : 0 < Paper9.aperyW S i := aperyW_pos_of_pos S hi1 him
      have hsum' : Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S i := by
        rw [hri] at hsum
        exact hsum
      omega
    have hrpos : 0 < r := by omega
    have hrlt : r < 2 * i := by omega
    have hmodpos : 1 ≤ r % i := mod_pos_of_lt_two_mul hi_pos hrpos hrlt hrne
    have hmodlt : r % i < i := Nat.mod_lt r hi_pos
    exact Finset.mem_Ico.mpr ⟨hmodpos, hmodlt⟩
  have hinj : Set.InjOn (fun r => r % i) (W : Set ℕ) := by
    intro r hr r' hr' hmeq
    change r % i = r' % i at hmeq
    by_contra hne
    obtain ⟨hrDec, hrWit⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr'Dec, hr'Wit⟩ := Finset.mem_filter.mp hr'
    obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
    obtain ⟨hr'1, hr'm, _⟩ := Paper9.mem_decomposableResidues.mp hr'Dec
    have hr_lt2i : r < 2 * i := by omega
    have hr'_lt2i : r' < 2 * i := by omega
    have hx0 : 0 < r % i := (Finset.mem_Ico.mp (htgt r hr)).1
    have hxi : r % i < i := (Finset.mem_Ico.mp (htgt r hr)).2
    have hx0' : 0 < r' % i := (Finset.mem_Ico.mp (htgt r' hr')).1
    have hxi' : r' % i < i := (Finset.mem_Ico.mp (htgt r' hr')).2
    have hrepr : r = r % i ∨ r = r % i + i :=
      eq_mod_or_mod_add_of_lt_two_mul hi_pos hr_lt2i
    have hrepr' : r' = r' % i ∨ r' = r' % i + i :=
      eq_mod_or_mod_add_of_lt_two_mul hi_pos hr'_lt2i
    have hcontra : ∀ (u v x y : ℕ), u ∈ W → v ∈ W →
        u = x → v = y → y = x + i → 0 < x → x < i → False := by
      intro u v x y hu hv hux hvy hyx hxpos hxlt
      obtain ⟨huDec, huWit⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvDec, hvWit⟩ := Finset.mem_filter.mp hv
      obtain ⟨hu1, hum, _⟩ := Paper9.mem_decomposableResidues.mp huDec
      obtain ⟨hv1, hvm, _⟩ := Paper9.mem_decomposableResidues.mp hvDec
      rcases huWit with ⟨j, hj1, hjm, hsum⟩
      rcases hvWit with ⟨j', hj'1, hj'm, hsum'⟩
      have hmod1 : (i + j) % S.mult = x := by
        have h := witnessVia_mod_eq S him hjm hum hsum
        simpa [hux] using h
      have hj_eq : j = x + i :=
        source_eq_low (m := S.mult) hm hi1 hxpos hxlt hj1 hjm hmod1
      have hmod2 : (i + j') % S.mult = y := by
        have h := witnessVia_mod_eq S him hj'm hvm hsum'
        simpa [hvy] using h
      have hj'_eq : j' = x := by
        rw [hyx] at hmod2
        exact source_eq_high (m := S.mult) hm hi1 hxpos hxlt hj'1 hj'm hmod2
      have hwi : 0 < Paper9.aperyW S i := aperyW_pos_of_pos S hi1 him
      have hj'_u : j' = u := by omega
      have hj_v : j = v := by omega
      have h1 : Paper9.aperyW S i + Paper9.aperyW S u = Paper9.aperyW S v := by
        simpa [hj'_u] using hsum'
      have h2 : Paper9.aperyW S i + Paper9.aperyW S v = Paper9.aperyW S u := by
        simpa [hj_v] using hsum
      exact no_both_witness_directions S hwi h1 h2
    rcases hrepr with hr_low | hr_high
    · rcases hrepr' with hr'_low | hr'_high
      · have : r = r' := by rw [hr_low, hr'_low, hmeq]
        exact hne this
      · refine hcontra r r' (r % i) (r' % i + i) hr hr' hr_low hr'_high ?_ hx0 hxi
        omega
    · rcases hrepr' with hr'_low | hr'_high
      · refine hcontra r' r (r' % i) (r % i + i) hr' hr hr'_low hr_high ?_ hx0' hxi'
        omega
      · have : r = r' := by
          rw [hr_high, hr'_high, hmeq]
        exact hne this
  have hcard := Finset.card_le_card_of_injOn (fun r => r % i) htgt hinj
  have hico : (Finset.Ico 1 i).card = i - 1 := Nat.card_Ico 1 i
  have hmhalf : S.mult / 2 = i := by
    rw [hm]
    exact Nat.mul_div_right i (by norm_num)
  rw [hself]
  calc
    W.card ≤ (Finset.Ico 1 i).card := hcard
    _ = i - 1 := hico
    _ = S.mult / 2 - 1 := by rw [hmhalf]

/-! ## The drop bounds `lem:drop` and `lem:dropzero` -/

/-- Sum of all nonzero-residue deficits equals the sparse deficit `Δ`. -/
lemma sum_nonzeroResidues_deficit (S : NS) :
    (∑ r ∈ Paper9.nonzeroResidues S, Paper9.deficit S r) = sparseDelta S := by
  change (∑ r ∈ Finset.Icc 1 (S.mult - 1), Paper9.deficit S r) =
    Paper9.sparseDelta S
  exact (Paper9.sparseDelta_eq_sum_deficit S).symm

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- Sum of deficits after erasing residue `i` from the nonzero residues. -/
lemma sum_erase_nonzeroResidues_deficit (S : NS) {i : ℕ}
    (hi : i ∈ Paper9.nonzeroResidues S) :
    (∑ r ∈ (Paper9.nonzeroResidues S).erase i, Paper9.deficit S r) =
      sparseDelta S - Paper9.deficit S i := by
  have hadd := Finset.add_sum_erase (Paper9.nonzeroResidues S)
    (fun r => Paper9.deficit S r) hi
  rw [sum_nonzeroResidues_deficit] at hadd
  omega

/-- Generic summation bound: if a set `W` of witness targets maps injectively
to source residues `src` each with deficit at least `A-1`, then
`|W|(A-1)` is at most the sum of the source deficits over the image. -/
lemma card_mul_le_sum_sources (S : NS) {i A : ℕ} (hA : 2 ≤ A)
    {W : Finset ℕ}
    (hWsub : ∀ r ∈ W, r ∈ Paper9.decomposableResidues S ∧ witnessVia S i r)
    (src : ℕ → ℕ)
    (hsrc : ∀ r ∈ W, 1 ≤ src r ∧ src r < S.mult ∧
      Paper9.aperyW S i + Paper9.aperyW S (src r) = Paper9.aperyW S r)
    (hinj : Set.InjOn src W)
    (hbound : ∀ r ∈ W, A - 1 ≤ Paper9.deficit S (src r)) :
    W.card * (A - 1) ≤ ∑ j ∈ W.image src, Paper9.deficit S j := by
  classical
  have hconst : W.card * (A - 1) = ∑ r ∈ W, (A - 1) := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  have hsum_le : (∑ r ∈ W, (A - 1)) ≤
      ∑ r ∈ W, Paper9.deficit S (src r) :=
    Finset.sum_le_sum (fun r hr => hbound r hr)
  have himage : (∑ r ∈ W, Paper9.deficit S (src r)) =
      ∑ j ∈ W.image src, Paper9.deficit S j := by
    exact (Finset.sum_image (f := fun j => Paper9.deficit S j) hinj).symm
  calc
    W.card * (A - 1) = ∑ r ∈ W, (A - 1) := hconst
    _ ≤ ∑ r ∈ W, Paper9.deficit S (src r) := hsum_le
    _ = ∑ j ∈ W.image src, Paper9.deficit S j := himage

/-- Multiplication form of **`lem:drop`**: if `d_i = q - A` with `A ≥ 2`,
then `s_i (A-1) ≤ Δ`. -/
lemma lem_drop_mul (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A) :
    selfPairCount S i * (A - 1) ≤ sparseDelta S := by
  classical
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hself : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  by_cases hWempty : W = ∅
  · have hz : selfPairCount S i = 0 := by
      rw [hself, hWempty]
      simp
    rw [hz]
    simp
  · obtain ⟨r0, hr0W⟩ := Finset.nonempty_iff_ne_empty.mpr hWempty
    have hdi_pos : 0 < Paper9.deficit S i := by
      have hr0Dec := (Finset.mem_filter.mp hr0W).1
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hr0Dec
      rcases (Finset.mem_filter.mp hr0W).2 with ⟨j, hj1, hjm, hsum⟩
      have hd := Paper9.lem_deficit S hi1 him hj1 hjm hr1 hrm hsum
      exact hd.1.1
    have hAq : A ≤ S.q := by
      have hpos := hdi_pos
      rw [hdi] at hpos
      omega
    let src : ℕ → ℕ := fun r =>
      if h : r ∈ W then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hsrc_spec : ∀ r ∈ W, 1 ≤ src r ∧ src r < S.mult ∧
        Paper9.aperyW S i + Paper9.aperyW S (src r) = Paper9.aperyW S r := by
      intro r hr
      have hch : src r = Classical.choose (Finset.mem_filter.mp hr).2 := by
        simp [src, hr]
      rw [hch]
      exact Classical.choose_spec (Finset.mem_filter.mp hr).2
    have hsrc_inj : Set.InjOn src W := by
      intro r1 hr1 r2 hr2 heq
      obtain ⟨hr1Dec, _⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2Dec, _⟩ := Finset.mem_filter.mp hr2
      obtain ⟨hr11, hr1m, _⟩ := Paper9.mem_decomposableResidues.mp hr1Dec
      obtain ⟨hr21, hr2m, _⟩ := Paper9.mem_decomposableResidues.mp hr2Dec
      have hs1 := hsrc_spec r1 hr1
      have hs2 := hsrc_spec r2 hr2
      have hwr : Paper9.aperyW S r1 = Paper9.aperyW S r2 := by
        have h1 := hs1.2.2
        have h2 := hs2.2.2
        rw [heq] at h1
        omega
      calc
        r1 = Paper9.aperyW S r1 % S.mult := (Paper9.aperyW_mod hr1m).symm
        _ = Paper9.aperyW S r2 % S.mult := by rw [hwr]
        _ = r2 := Paper9.aperyW_mod hr2m
    have hbound : ∀ r ∈ W, A - 1 ≤ Paper9.deficit S (src r) := by
      intro r hr
      obtain ⟨hrDec, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
      have hs := hsrc_spec r hr
      have hp := lem_pairsumbound S hi1 him hs.1 hs.2.1 hr1 hrm hs.2.2
      omega
    have hWsub : ∀ r ∈ W, r ∈ Paper9.decomposableResidues S ∧ witnessVia S i r :=
      fun r hr => Finset.mem_filter.mp hr
    have hcore := card_mul_le_sum_sources S hA hWsub src hsrc_spec hsrc_inj hbound
    have hsub : W.image src ⊆ Paper9.nonzeroResidues S := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      have hs := hsrc_spec r hr
      exact Paper9.mem_nonzeroResidues.mpr ⟨hs.1, hs.2.1⟩
    have hΔ : (∑ j ∈ W.image src, Paper9.deficit S j) ≤ sparseDelta S := by
      calc
        _ ≤ ∑ j ∈ Paper9.nonzeroResidues S, Paper9.deficit S j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => Nat.zero_le _)
        _ = sparseDelta S := sum_nonzeroResidues_deficit S
    rw [hself]
    exact le_trans hcore hΔ

/-- **Lemma `lem:drop`** in the paper's division form with
`σ = Δ - d_i`: `s_i ≤ (σ + d_i)/(A-1)`. -/
theorem lem_drop (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A) :
    selfPairCount S i ≤
      (sparseDelta S - Paper9.deficit S i + Paper9.deficit S i) / (A - 1) := by
  have hmul := lem_drop_mul S hi1 him hA hdi
  have hpos : 0 < A - 1 := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  have hleq : sparseDelta S - Paper9.deficit S i + Paper9.deficit S i =
      sparseDelta S := by
    have hle := deficit_le_sparseDelta S hi1 him
    omega
  rw [hleq]
  exact hmul

/-- Simplified division form `s_i ≤ Δ/(A-1)` of `lem:drop`. -/
lemma lem_drop_div (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A) :
    selfPairCount S i ≤ sparseDelta S / (A - 1) := by
  have hpos : 0 < A - 1 := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  exact lem_drop_mul S hi1 him hA hdi

/-- Multiplication form of **`lem:dropzero`**: if `d_i = q - A`, `A ≥ 2` and
`2i ≡ 0 (mod m)`, then `s_i (A-1) ≤ Δ - d_i`. -/
lemma lem_dropzero_mul (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A)
    (h2i : 2 * i % S.mult = 0) :
    selfPairCount S i * (A - 1) ≤ sparseDelta S - Paper9.deficit S i := by
  classical
  let W : Finset ℕ :=
    (Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)
  have hself : selfPairCount S i = W.card := by
    unfold selfPairCount
    rfl
  by_cases hWempty : W = ∅
  · have hz : selfPairCount S i = 0 := by
      rw [hself, hWempty]
      simp
    rw [hz]
    simp
  · obtain ⟨r0, hr0W⟩ := Finset.nonempty_iff_ne_empty.mpr hWempty
    have hdi_pos : 0 < Paper9.deficit S i := by
      have hr0Dec := (Finset.mem_filter.mp hr0W).1
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hr0Dec
      rcases (Finset.mem_filter.mp hr0W).2 with ⟨j, hj1, hjm, hsum⟩
      have hd := Paper9.lem_deficit S hi1 him hj1 hjm hr1 hrm hsum
      exact hd.1.1
    have hAq : A ≤ S.q := by
      have hpos := hdi_pos
      rw [hdi] at hpos
      omega
    let src : ℕ → ℕ := fun r =>
      if h : r ∈ W then Classical.choose (Finset.mem_filter.mp h).2 else 0
    have hsrc_spec : ∀ r ∈ W, 1 ≤ src r ∧ src r < S.mult ∧
        Paper9.aperyW S i + Paper9.aperyW S (src r) = Paper9.aperyW S r := by
      intro r hr
      have hch : src r = Classical.choose (Finset.mem_filter.mp hr).2 := by
        simp [src, hr]
      rw [hch]
      exact Classical.choose_spec (Finset.mem_filter.mp hr).2
    have hsrc_inj : Set.InjOn src W := by
      intro r1 hr1 r2 hr2 heq
      obtain ⟨hr1Dec, _⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2Dec, _⟩ := Finset.mem_filter.mp hr2
      obtain ⟨hr11, hr1m, _⟩ := Paper9.mem_decomposableResidues.mp hr1Dec
      obtain ⟨hr21, hr2m, _⟩ := Paper9.mem_decomposableResidues.mp hr2Dec
      have hs1 := hsrc_spec r1 hr1
      have hs2 := hsrc_spec r2 hr2
      have hwr : Paper9.aperyW S r1 = Paper9.aperyW S r2 := by
        have h1 := hs1.2.2
        have h2 := hs2.2.2
        rw [heq] at h1
        omega
      calc
        r1 = Paper9.aperyW S r1 % S.mult := (Paper9.aperyW_mod hr1m).symm
        _ = Paper9.aperyW S r2 % S.mult := by rw [hwr]
        _ = r2 := Paper9.aperyW_mod hr2m
    have hsrc_ne_i : ∀ r ∈ W, src r ≠ i := by
      intro r hr hEq
      have hs := hsrc_spec r hr
      obtain ⟨hrDec, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
      have hs' := hs
      rw [hEq] at hs'
      have hsum : Paper9.aperyW S i + Paper9.aperyW S i = Paper9.aperyW S r := hs'.2.2
      have hmod := witnessVia_mod_eq S him him hrm hsum
      have hzero : (i + i) % S.mult = 0 := by
        rw [show i + i = 2 * i from by omega]
        exact h2i
      rw [hzero] at hmod
      omega
    have hbound : ∀ r ∈ W, A - 1 ≤ Paper9.deficit S (src r) := by
      intro r hr
      obtain ⟨hrDec, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
      have hs := hsrc_spec r hr
      have hp := lem_pairsumbound S hi1 him hs.1 hs.2.1 hr1 hrm hs.2.2
      omega
    have hWsub : ∀ r ∈ W, r ∈ Paper9.decomposableResidues S ∧ witnessVia S i r :=
      fun r hr => Finset.mem_filter.mp hr
    have hcore := card_mul_le_sum_sources S hA hWsub src hsrc_spec hsrc_inj hbound
    have hsub : W.image src ⊆ (Paper9.nonzeroResidues S).erase i := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      have hs := hsrc_spec r hr
      have hmem : src r ∈ Paper9.nonzeroResidues S :=
        Paper9.mem_nonzeroResidues.mpr ⟨hs.1, hs.2.1⟩
      exact Finset.mem_erase.mpr ⟨hsrc_ne_i r hr, hmem⟩
    have hiMem : i ∈ Paper9.nonzeroResidues S :=
      Paper9.mem_nonzeroResidues.mpr ⟨hi1, him⟩
    have hΔ : (∑ j ∈ W.image src, Paper9.deficit S j) ≤
        sparseDelta S - Paper9.deficit S i := by
      calc
        _ ≤ ∑ j ∈ (Paper9.nonzeroResidues S).erase i, Paper9.deficit S j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => Nat.zero_le _)
        _ = sparseDelta S - Paper9.deficit S i :=
          sum_erase_nonzeroResidues_deficit S hiMem
    rw [hself]
    exact le_trans hcore hΔ

/-- **Lemma `lem:dropzero`**: if `d_i = q - A`, `A ≥ 2` and `2i ≡ 0 (mod m)`,
then `s_i ≤ (Δ - d_i)/(A-1)`. -/
theorem lem_dropzero (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A)
    (h2i : 2 * i % S.mult = 0) :
    selfPairCount S i ≤ (sparseDelta S - Paper9.deficit S i) / (A - 1) := by
  have hmul := lem_dropzero_mul S hi1 him hA hdi h2i
  have hpos : 0 < A - 1 := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  exact hmul

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- Remark `rem:four` (stated as a lemma, not part of the coverage
contract): if `q ≥ 4` and `Δ ≤ 2q-1`, there are at most four large
deficits. -/
lemma rem_four (S : NS) (hq : 4 ≤ S.q)
    (hDelta : sparseDelta S ≤ 2 * S.q - 1) :
    (largeDeficitSet S).card ≤ 4 := by
  classical
  have hsum_large_le : (∑ r ∈ largeDeficitSet S, Paper9.deficit S r) ≤
      sparseDelta S := by
    have hsub : largeDeficitSet S ⊆ Paper9.nonzeroResidues S := by
      intro r hr
      exact (Finset.mem_filter.mp hr).1
    calc
      (∑ r ∈ largeDeficitSet S, Paper9.deficit S r) ≤
          ∑ r ∈ Paper9.nonzeroResidues S, Paper9.deficit S r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
      _ = sparseDelta S := sum_nonzeroResidues_deficit S
  have hcard_mul : (largeDeficitSet S).card * (S.q - 1) ≤
      2 * sparseDelta S := by
    have hsum : (∑ r ∈ largeDeficitSet S, (S.q - 1)) ≤
        ∑ r ∈ largeDeficitSet S, 2 * Paper9.deficit S r := by
      apply Finset.sum_le_sum
      intro r hr
      exact (mem_largeDeficitSet.mp hr).2.2
    have hconst : (∑ r ∈ largeDeficitSet S, (S.q - 1)) =
        (largeDeficitSet S).card * (S.q - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [Nat.mul_comm]
    have hsum2 : (∑ r ∈ largeDeficitSet S, 2 * Paper9.deficit S r) =
        2 * ∑ r ∈ largeDeficitSet S, Paper9.deficit S r := by
      rw [Finset.mul_sum]
    calc
      (largeDeficitSet S).card * (S.q - 1) =
          ∑ r ∈ largeDeficitSet S, (S.q - 1) := hconst.symm
      _ ≤ ∑ r ∈ largeDeficitSet S, 2 * Paper9.deficit S r := hsum
      _ = 2 * ∑ r ∈ largeDeficitSet S, Paper9.deficit S r := hsum2
      _ ≤ 2 * sparseDelta S := Nat.mul_le_mul_left 2 hsum_large_le
  have hDelta2 : 2 * sparseDelta S ≤ 4 * S.q - 2 := by omega
  have hle : (largeDeficitSet S).card * (S.q - 1) ≤ 4 * S.q - 2 :=
    le_trans hcard_mul hDelta2
  by_contra hgt
  have h5 : 5 ≤ (largeDeficitSet S).card := by omega
  have hmul : 5 * (S.q - 1) ≤
      (largeDeficitSet S).card * (S.q - 1) :=
    Nat.mul_le_mul_right (S.q - 1) h5
  have hq_le : S.q ≤ 3 := by
    have hlin : 5 * (S.q - 1) ≤ 4 * S.q - 2 := le_trans hmul hle
    omega
  omega

end

end Paper13
end NumericalSemigroup
