import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper28Section2

/-!
# Paper 28, Section 6: Hilbert functions and reconstruction

This module formalizes `prop:aperyreconstruction` and
`prop:conductoralgebra` of Paper 28.  It builds on the exact-length strata
`gbeta`, band counts `gBand`, and width-sum identities of
`GeneralProfileBands.lean`, and on the recalled Section 2 identities in
`Paper28Section2.lean`.
-/

open scoped BigOperators
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Section5 Depth5Gen
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper28

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Paper's band Hilbert number `h_r^{(w)}`, with the convention
`h_r^{(0)} = 0`.  For `w ≥ 1` and `r ≥ 1`, this is `gBand S w r`. -/
def hBand (S : NS) (r w : ℕ) : ℕ :=
  if w = 0 then 0 else if r = 0 then 1 else gBand S w r

/-- Paper's total degree-`r` count `h_r`. -/
def hTotal (S : NS) (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r = 1 then S.Pleft.card - 1 else gT S r

/-! ## `prop:aperyreconstruction` -/

/-- Consecutive differences in the band width recover the exact-length
stratum counts `β_{j,r}`. -/
lemma hBand_diff_eq_gbeta (S : NS) {r j : ℕ}
    (hr : 2 ≤ r) (hrj : r ≤ j) (hjq : j ≤ S.q) :
    hBand S r (j - r + 1) - hBand S r (j - r) = gbeta S S.Pleft j r := by
  have hj1 : 1 ≤ j - r + 1 := by omega
  have hwn0 : j - r + 1 ≠ 0 := by omega
  unfold hBand
  rw [if_neg hwn0]
  have hr0 : r ≠ 0 := by omega
  by_cases hjr : j = r
  · subst j
    rw [Nat.sub_self, if_true, if_neg hr0]
    have hg := gBand_eq_sum_gbeta S (r := r) (w := 1)
      (by omega : 1 ≤ r) (by omega : 1 ≤ 1)
    rw [hg]
    have hmin : min S.q (r + 1 - 1) = r := by omega
    rw [hmin, Finset.Icc_self, Finset.sum_singleton]
  · have hlt : r < j := lt_of_le_of_ne hrj hjr
    have hwprev : 1 ≤ j - r := by omega
    have hprevn0 : j - r ≠ 0 := by omega
    rw [if_neg hprevn0, if_neg hr0]
    have hg1 := gBand_eq_sum_gbeta S (r := r) (w := j - r + 1)
      (by omega : 1 ≤ r) hj1
    have hg2 := gBand_eq_sum_gbeta S (r := r) (w := j - r)
      (by omega : 1 ≤ r) hwprev
    rw [hg1, hg2]
    have hmin1 : min S.q (r + (j - r + 1) - 1) = j := by omega
    have hmin2 : min S.q (r + (j - r) - 1) = j - 1 := by omega
    rw [hmin1, hmin2]
    have hI : Finset.Icc r j = insert j (Finset.Icc r (j - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Icc r (j - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hnot]
    omega

/-- Degree-one reconstruction of the profile and of `n = |P ∩ L|`. -/
lemma hBand_one_reconstruction (S : NS) (hq : 2 ≤ S.q) :
    S.p 1 = hBand S 1 1 + 1 ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ S.q - 1 →
      S.p j = hBand S 1 j - hBand S 1 (j - 1)) ∧
    S.Pleft.card = hBand S 1 (S.q - 1) + 1 := by
  have h1 : hBand S 1 1 = S.p 1 - 1 := by
    unfold hBand
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [gBand_one_eq S hq (by omega : 1 ≤ 1)]
    have hmin : min (S.q - 1) 1 = 1 := by omega
    rw [hmin, Finset.Icc_self, Finset.sum_singleton]
  constructor
  · rw [h1]
    have hp1 : 1 ≤ S.p 1 := by
      have := p_one_eq_alpha_one_add_one S hq
      omega
    omega
  constructor
  · intro j hj2 hjq
    have hj0 : j ≠ 0 := by omega
    have hjm0 : j - 1 ≠ 0 := by omega
    unfold hBand
    rw [if_neg hj0, if_neg (by omega : (1 : ℕ) ≠ 0),
      if_neg hjm0, if_neg (by omega : (1 : ℕ) ≠ 0)]
    rw [gBand_one_eq S hq (by omega : 1 ≤ j)]
    rw [gBand_one_eq S hq (by omega : 1 ≤ j - 1)]
    have hmin1 : min (S.q - 1) j = j := by omega
    have hmin2 : min (S.q - 1) (j - 1) = j - 1 := by omega
    rw [hmin1, hmin2]
    have hI : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Icc 1 (j - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hnot]
    have hp1 : 1 ≤ S.p 1 := by
      have := p_one_eq_alpha_one_add_one S hq
      omega
    have hsum_ge : 1 ≤ ∑ t ∈ Finset.Icc 1 (j - 1), S.p t := by
      have hmem : 1 ∈ Finset.Icc 1 (j - 1) := by simp; omega
      have := Finset.single_le_sum (fun t _ => Nat.zero_le (S.p t)) hmem
      omega
    omega
  · have hq1 : 1 ≤ S.q - 1 := by omega
    have hq10 : S.q - 1 ≠ 0 := by omega
    unfold hBand
    rw [if_neg hq10, if_neg (by omega : (1 : ℕ) ≠ 0)]
    rw [gBand_one_eq S hq hq1]
    rw [min_self]
    have hcard := Pleft_card_eq_sum_p S hq
    omega

/-- Width-sum interchange converting profile-weighted exact strata into the
double sum of band counts. -/
lemma sum_bLevel_eq_sum_hBand (S : NS) (hq : 2 ≤ S.q) :
    (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * bLevel S j) =
      ∑ r ∈ Finset.Icc 2 (S.q - 1),
        ∑ w ∈ Finset.Icc 1 (S.q - r), hBand S r w := by
  classical
  have hb1 : ∀ j ∈ Finset.Icc 2 (S.q - 1),
      (S.q - j) * bLevel S j =
        ∑ r ∈ Finset.Icc 2 j, (S.q - j) * gbeta S S.Pleft j r := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    unfold bLevel
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hb1]
  have hswap :
      (∑ j ∈ Finset.Icc 2 (S.q - 1), ∑ r ∈ Finset.Icc 2 j,
          (S.q - j) * gbeta S S.Pleft j r) =
        ∑ r ∈ Finset.Icc 2 (S.q - 1),
          ∑ j ∈ Finset.Icc r (S.q - 1),
            (S.q - j) * gbeta S S.Pleft j r := by
    have hL : (∑ j ∈ Finset.Icc 2 (S.q - 1), ∑ r ∈ Finset.Icc 2 j,
          (S.q - j) * gbeta S S.Pleft j r) =
        ∑ j ∈ Finset.Icc 2 (S.q - 1), ∑ r ∈ Finset.Icc 2 (S.q - 1),
          (if r ≤ j then (S.q - j) * gbeta S S.Pleft j r else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [← Finset.sum_filter]
      congr 1
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hR : (∑ r ∈ Finset.Icc 2 (S.q - 1),
          ∑ j ∈ Finset.Icc r (S.q - 1),
            (S.q - j) * gbeta S S.Pleft j r) =
        ∑ r ∈ Finset.Icc 2 (S.q - 1), ∑ j ∈ Finset.Icc 2 (S.q - 1),
          (if r ≤ j then (S.q - j) * gbeta S S.Pleft j r else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [← Finset.sum_filter]
      congr 1
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  have hws := sum_gBand_eq_widths S (r := r) (by omega : 1 ≤ r) (by omega : r ≤ S.q)
  -- Restrict the right-hand sum from `Icc r q` to `Icc r (q-1)`: the top term has coefficient 0.
  have hws' :
      (∑ w ∈ Finset.Icc 1 (S.q - r), gBand S w r) =
        ∑ j ∈ Finset.Icc r (S.q - 1),
          (S.q - j) * gbeta S S.Pleft j r := by
    have hI : Finset.Icc r S.q = insert S.q (Finset.Icc r (S.q - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : S.q ∉ Finset.Icc r (S.q - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hsubtract : (∑ j ∈ Finset.Icc r S.q,
          (S.q - j) * gbeta S S.Pleft j r) =
        ∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * gbeta S S.Pleft j r := by
      rw [hI, Finset.sum_insert hnot]
      simp
    rw [← hsubtract]
    exact hws
  rw [← hws']
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.mem_Icc] at hw
  unfold hBand
  rw [if_neg (by omega : w ≠ 0), if_neg (by omega : r ≠ 0)]

/-- The exact `|L|` reconstruction identity of Proposition
`prop:aperyreconstruction`. -/
lemma L_card_eq_hBand_reconstruction (S : NS) (hq : 2 ≤ S.q) :
    S.L.card =
      1 + ∑ j ∈ Finset.Icc 1 (S.q - 1), (S.q - j) * S.p j +
        ∑ r ∈ Finset.Icc 2 (S.q - 1),
          ∑ w ∈ Finset.Icc 1 (S.q - r), hBand S r w := by
  classical
  rw [Paper28Section2.card_L_eq_sum_alpha S]
  have hr : Finset.range S.q = insert 0 (insert 1 (Finset.Icc 2 (S.q - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (S.q - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert h0not, Finset.sum_insert h1not]
  have hα0 := Paper28Section2.alpha_zero S (by omega : 1 ≤ S.q)
  have hα1 : S.alpha 1 = S.p 1 - 1 := by
    have := p_one_eq_alpha_one_add_one S hq
    omega
  rw [hα0, hα1]
  have hαsplit : ∀ j ∈ Finset.Icc 2 (S.q - 1),
      S.alpha j = S.p j + bLevel S j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact alpha_eq_p_add_bLevel (S := S) hq hj.1 (by omega)
  have hsumα : (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.alpha j) =
      (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.p j) +
        ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * bLevel S j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hαsplit j hj]
    ring
  rw [hsumα]
  have hpsum : (∑ j ∈ Finset.Icc 1 (S.q - 1), (S.q - j) * S.p j) =
      (S.q - 1) * S.p 1 +
        ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.p j := by
    have hI : Finset.Icc 1 (S.q - 1) =
        insert 1 (Finset.Icc 2 (S.q - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert h1not]
  rw [sum_bLevel_eq_sum_hBand S hq]
  have hp1 : 1 ≤ S.p 1 := by
    have := p_one_eq_alpha_one_add_one S hq
    omega
  have hmul : (S.q - 1) * S.p 1 =
      (S.q - 1) * (S.p 1 - 1) + (S.q - 1) := by
    rw [← Nat.mul_succ]
    congr 2; omega
  rw [hpsum, hmul]
  have hqsub : S.q = 1 + (S.q - 1) := by omega
  omega

/-- The `d_q` reconstruction identity of Proposition `prop:aperyreconstruction`. -/
lemma dq_eq_hBand_reconstruction (S : NS) (hq : 2 ≤ S.q) :
    S.dq = S.Pleft.card +
      ∑ r ∈ Finset.Icc 2 S.q, hBand S r (S.q + 1 - r) := by
  classical
  rw [Paper28Section2.dq_eq_sum_alpha S hq]
  have hr : Finset.range (S.q + 1) =
      insert 0 (insert 1 (Finset.Icc 2 S.q)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 S.q) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 S.q := by
    simp only [Finset.mem_Icc]; omega
  rw [hr, Finset.sum_insert h0not, Finset.sum_insert h1not]
  have hα0 := Paper28Section2.alpha_zero S (by omega : 1 ≤ S.q)
  have hα1 : S.alpha 1 = S.p 1 - 1 := by
    have := p_one_eq_alpha_one_add_one S hq
    omega
  rw [hα0, hα1]
  have hsplit : Finset.Icc 2 S.q = insert S.q (Finset.Icc 2 (S.q - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotq : S.q ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotq]
  have hαsplit : ∀ j ∈ Finset.Icc 2 (S.q - 1),
      S.alpha j = S.p j + bLevel S j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact alpha_eq_p_add_bLevel (S := S) hq hj.1 (by omega)
  have hsumα : (∑ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j) =
      (∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j) +
        ∑ j ∈ Finset.Icc 2 (S.q - 1), bLevel S j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hαsplit j hj]
  rw [hsumα, alpha_q_eq_bLevel (S := S) hq]
  have hcard := Pleft_card_eq_sum_p S hq
  have hp1 : 1 ≤ S.p 1 := by
    have := p_one_eq_alpha_one_add_one S hq; omega
  have hp_total : S.p 1 + ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j = S.Pleft.card := by
    rw [hcard]
    have hI : Finset.Icc 1 (S.q - 1) = insert 1 (Finset.Icc 2 (S.q - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hnot1]
  have hbandT : (∑ r ∈ Finset.Icc 2 S.q, hBand S r (S.q + 1 - r)) =
      ∑ j ∈ Finset.Icc 2 S.q, bLevel S j := by
    have hterm : ∀ r ∈ Finset.Icc 2 S.q,
        hBand S r (S.q + 1 - r) = gT S r := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      unfold hBand
      rw [if_neg (by omega : S.q + 1 - r ≠ 0), if_neg (by omega : r ≠ 0)]
      exact gBand_max_width S (r := r) (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm]
    have htri := sum_triangular_gen (fun j r => gbeta S S.Pleft j r) S.q
    -- htri: Σ_{j=2}^q Σ_{r=2}^j = Σ_r Σ_{j=r}^q
    rw [show (∑ r ∈ Finset.Icc 2 S.q, gT S r) =
        ∑ r ∈ Finset.Icc 2 S.q, ∑ j ∈ Finset.Icc r S.q, gbeta S S.Pleft j r by
      unfold gT; rfl]
    rw [← htri]
    unfold bLevel
    rfl
  rw [hbandT]
  have hbq : (∑ j ∈ Finset.Icc 2 (S.q - 1), bLevel S j) + bLevel S S.q =
      ∑ j ∈ Finset.Icc 2 S.q, bLevel S j := by
    rw [hsplit, Finset.sum_insert hnotq]
  -- replace the LHS sum with `n + sum bLevel`
  have hA : 1 + (S.p 1 - 1) + ((∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j) +
      ∑ j ∈ Finset.Icc 2 (S.q - 1), bLevel S j) + bLevel S S.q =
      S.Pleft.card + ∑ j ∈ Finset.Icc 2 S.q, bLevel S j := by
    rw [← hbq]
    omega
  exact hA

/-- **Proposition `prop:aperyreconstruction`.** All exact-level counts,
profile counts, `|L|`, `d_q`, the completion defect `W_0-ρ`, and the Wilf
number `W` are reconstructed from the triangular band Hilbert data. -/
theorem aperyreconstruction (S : NS) (hq : 2 ≤ S.q) :
    (∀ r j : ℕ, 2 ≤ r → r ≤ j → j ≤ S.q →
      gbeta S S.Pleft j r = hBand S r (j - r + 1) - hBand S r (j - r)) ∧
    S.p 1 = hBand S 1 1 + 1 ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ S.q - 1 →
      S.p j = hBand S 1 j - hBand S 1 (j - 1)) ∧
    S.Pleft.card = hBand S 1 (S.q - 1) + 1 ∧
    S.L.card = 1 + ∑ j ∈ Finset.Icc 1 (S.q - 1), (S.q - j) * S.p j +
      ∑ r ∈ Finset.Icc 2 (S.q - 1),
        ∑ w ∈ Finset.Icc 1 (S.q - r), hBand S r w ∧
    S.dq = S.Pleft.card +
      ∑ r ∈ Finset.Icc 2 S.q, hBand S r (S.q + 1 - r) ∧
    S.W0 - (S.rho : ℤ) = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      (S.q : ℤ) * (S.dq : ℤ) ∧
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  have h1 := hBand_one_reconstruction S hq
  refine ⟨?_, h1.1, h1.2.1, h1.2.2, L_card_eq_hBand_reconstruction S hq,
    dq_eq_hBand_reconstruction S hq, ?_, ?_⟩
  · intro r j hr hrj hjq
    exact (hBand_diff_eq_gbeta S hr hrj hjq).symm
  · unfold NS.W0
    ring
  · exact S.wilf_eq_pq_add_W0

/-! ## `prop:conductoralgebra` -/

/-- Maximal primitive length `ord(s)` of an element `s ∈ L`: the largest
number `r` with `s` a sum of `r` elements of `P ∩ L`. -/
def ordLT (S : NS) (s : ℕ) : ℕ :=
  Nat.findGreatest (fun r => s ∈ sumExact S.Pleft r) (s / S.mult)

lemma Pleft_ge_mult_local (S : NS) {a : ℕ} (ha : a ∈ S.Pleft) : S.mult ≤ a := by
  have h := (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1
  exact S.mult_le h.1 h.2.1

lemma ordLT_spec (S : NS) {s : ℕ} (hs : s ∈ S.L) :
    s ∈ sumExact S.Pleft (ordLT S s) := by
  classical
  have hsS : s ∈ S := ((S.mem_L).1 hs).1
  rcases exists_list_primitives S hsS with ⟨l, hprim, hsum⟩
  have hlA : ∀ a ∈ l, a ∈ S.Pleft := by
    intro a ha
    have haS : a ∈ S := (hprim a ha).1
    have hpos : 0 < a := (hprim a ha).2.1
    have hle : a ≤ s := by
      subst hsum
      exact List.le_sum_of_mem ha
    have hltc : a < S.conductor := by
      have hsc : s < S.conductor := ((S.mem_L).1 hs).2
      omega
    exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (hprim a ha), hltc⟩
  have hmem : s ∈ sumExact S.Pleft l.length := by
    rw [← hsum]
    exact list_sum_mem_sumExact hlA
  have hlen_le : l.length ≤ s / S.mult := by
    have hge : l.length * S.mult ≤ s :=
      sumExact_ge (fun a ha => Pleft_ge_mult_local S ha) hmem
    exact (Nat.le_div_iff_mul_le S.mult_pos).2 (by simpa [Nat.mul_comm] using hge)
  exact Nat.findGreatest_spec (m := l.length) (n := s / S.mult) hlen_le hmem

lemma le_ordLT_of_mem (S : NS) {s j : ℕ} (hj : s ∈ sumExact S.Pleft j) :
    j ≤ ordLT S s := by
  classical
  have hge : j * S.mult ≤ s :=
    sumExact_ge (fun a ha => Pleft_ge_mult_local S ha) hj
  have hbound : j ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2 (by simpa [Nat.mul_comm] using hge)
  exact Nat.le_findGreatest hbound hj

lemma ordLT_le_q_sub_one (S : NS) {s : ℕ} (hs : s ∈ S.L) :
    ordLT S s ≤ S.q - 1 := by
  have hspec := ordLT_spec S hs
  have hge : ordLT S s * S.mult ≤ s :=
    sumExact_ge (fun a ha => Pleft_ge_mult_local S ha) hspec
  have hsc : s < S.conductor := ((S.mem_L).1 hs).2
  have hcm : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
  have hlt : ordLT S s * S.mult < S.q * S.mult := by omega
  have hlt' : ordLT S s < S.q :=
    (Nat.mul_lt_mul_right S.mult_pos).1 hlt
  omega

lemma ordLT_zero_iff (S : NS) {s : ℕ} (hs : s ∈ S.L) :
    ordLT S s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have hspec := ordLT_spec S hs
    rw [h] at hspec
    exact mem_sumExact_zero.mp hspec
  · intro h0
    subst h0
    have h0L : (0 : ℕ) ∈ S.L := (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩
    have hspec := ordLT_spec S h0L
    have hge : ordLT S 0 * S.mult ≤ 0 :=
      sumExact_ge (fun a ha => Pleft_ge_mult_local S ha) hspec
    have hmpos := S.mult_pos
    have : ordLT S 0 * S.mult = 0 := Nat.eq_zero_of_le_zero hge
    exact (Nat.mul_eq_zero.1 this).resolve_right (Nat.ne_of_gt hmpos)

lemma ordLT_eq_one_iff (S : NS) {s : ℕ} (hs : s ∈ S.L) :
    ordLT S s = 1 ↔ s ∈ S.Pleft := by
  constructor
  · intro h
    have hspec := ordLT_spec S hs
    rw [h] at hspec
    exact mem_sumExact_one.mp hspec
  · intro hP
    have hmem : s ∈ sumExact S.Pleft 1 := mem_sumExact_one.mpr hP
    have hge1 : 1 ≤ ordLT S s := le_ordLT_of_mem S hmem
    have hlt : ordLT S s < 2 := by
      by_contra hnot
      have hr2 : 2 ≤ ordLT S s := by omega
      have hspec := ordLT_spec S hs
      -- write r = (r - 1) + 1 and split a representation
      have hrEq : ordLT S s = (ordLT S s - 1) + 1 := by omega
      rw [hrEq, mem_sumExact_succ] at hspec
      rcases hspec with ⟨y, hy, a, ha, hsum⟩
      have hr1 : 1 ≤ ordLT S s - 1 := by omega
      have hyS : y ∈ S :=
        sumExact_subset_of_subset (Pleft_subset_S S) hy
      have hyPos : 0 < y := by
        have hgy : (ordLT S s - 1) * S.mult ≤ y :=
          sumExact_ge (fun b hb => Pleft_ge_mult_local S hb) hy
        have hm : 0 < S.mult := S.mult_pos
        have : 0 < ordLT S s - 1 := by omega
        have : 0 < (ordLT S s - 1) * S.mult := Nat.mul_pos this hm
        omega
      have haS : a ∈ S := (S.mem_primitives).1 ((S.mem_Pleft).1 ha).1
      have haPos : 0 < a := (S.mem_primitives).1 ((S.mem_Pleft).1 ha).2.1
      have hprim := (S.mem_primitives).1 ((S.mem_Pleft).1 hP).1
      exact hprim.2.2 y a hyS haS hyPos haPos hsum
    omega

/-- The conductor-quotient Hilbert function `g_i = #{s ∈ L : ord(s)=i}`. -/
def gHilbert (S : NS) (i : ℕ) : ℕ :=
  (S.L.filter (fun s => ordLT S s = i)).card

lemma gHilbert_zero (S : NS) : gHilbert S 0 = 1 := by
  classical
  unfold gHilbert
  have hfilter : S.L.filter (fun s => ordLT S s = 0) = {0} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hsL, hs0⟩
      exact (ordLT_zero_iff S hsL).1 hs0
    · rintro rfl
      refine ⟨(S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩, ?_⟩
      exact (ordLT_zero_iff S ((S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩)).2 rfl
  rw [hfilter]
  simp

lemma gHilbert_one (S : NS) : gHilbert S 1 = S.Pleft.card := by
  classical
  unfold gHilbert
  have hfilter : S.L.filter (fun s => ordLT S s = 1) = S.Pleft := by
    ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hsL, hs1⟩
      exact (ordLT_eq_one_iff S hsL).1 hs1
    · intro hsP
      have hsL : s ∈ S.L := by
        have hP := (S.mem_Pleft).1 hsP
        have hS := (S.mem_primitives).1 hP.1
        exact (S.mem_L).2 ⟨hS.1, hP.2⟩
      exact ⟨hsL, (ordLT_eq_one_iff S hsL).2 hsP⟩
  rw [hfilter]

lemma mult_mem_Pleft_paper (S : NS) (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft :=
  mult_mem_Pleft_gen S hq

/-- Powers of the multiplicity realize every order `0 ≤ i ≤ q-1`. -/
lemma ordLT_mul_mult (S : NS) (hq : 2 ≤ S.q) {i : ℕ} (hi : i ≤ S.q - 1) :
    (i * S.mult ∈ S.L) ∧ ordLT S (i * S.mult) = i := by
  classical
  have hmP : S.mult ∈ S.Pleft := mult_mem_Pleft_paper S hq
  have hmemExact : ∀ r : ℕ, r * S.mult ∈ sumExact S.Pleft r := by
    intro r
    induction r with
    | zero => simpa using mem_sumExact_zero.mpr rfl
    | succ r ih =>
        rw [Nat.succ_mul, mem_sumExact_succ]
        exact ⟨r * S.mult, ih, S.mult, hmP, rfl⟩
  have hsS : i * S.mult ∈ S := by
    simpa [Nat.mul_comm] using S.mul_mult_mem i
  have hsc : i * S.mult < S.conductor := by
    have h1 : i * S.mult ≤ (S.q - 1) * S.mult := Nat.mul_le_mul_right S.mult hi
    have h2 : (S.q - 1) * S.mult < S.conductor := by
      -- follows from `(q-1)m < c`; prove directly from c=qm-rho and rho<m
      have hc := S.conductor_eq_q_mul_sub_rho
      have hr := S.rho_lt_mult
      have hqeq : S.q = (S.q - 1) + 1 := by omega
      have hqm : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
        rw [hqeq, Nat.add_mul, one_mul]
      omega
    omega
  have hsL : i * S.mult ∈ S.L := (S.mem_L).2 ⟨hsS, hsc⟩
  constructor
  · exact hsL
  · apply le_antisymm
    · -- any representation has length ≤ i
      have hspec := ordLT_spec S hsL
      have hge : ordLT S (i * S.mult) * S.mult ≤ i * S.mult :=
        sumExact_ge (fun a ha => Pleft_ge_mult_local S ha) hspec
      exact Nat.le_of_mul_le_mul_right hge S.mult_pos
    · -- `i` itself is a representation
      have hmem := hmemExact i
      exact le_ordLT_of_mem S hmem

lemma gHilbert_pos (S : NS) (hq : 2 ≤ S.q) {i : ℕ} (hi : i ≤ S.q - 1) :
    1 ≤ gHilbert S i := by
  classical
  unfold gHilbert
  apply Finset.card_pos.mpr
  rcases ordLT_mul_mult S hq hi with ⟨hsL, hord⟩
  exact ⟨i * S.mult, Finset.mem_filter.mpr ⟨hsL, hord⟩⟩

lemma gHilbert_eq_zero_of_ge (S : NS) {i : ℕ} (hi : S.q ≤ i) :
    gHilbert S i = 0 := by
  classical
  unfold gHilbert
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hsL hsord
  have hle := ordLT_le_q_sub_one S hsL
  omega

lemma sum_gHilbert_eq_L_card (S : NS) (hq : 2 ≤ S.q) :
    (∑ i ∈ Finset.range S.q, gHilbert S i) = S.L.card := by
  classical
  have hunion : (Finset.range S.q).biUnion
      (fun i => S.L.filter (fun s => ordLT S s = i)) = S.L := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hsL, hord⟩; exact hsL
    · intro hsL
      refine ⟨ordLT S s, ?_, hsL, rfl⟩
      have h := ordLT_le_q_sub_one S hsL
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range S.q))
      (fun i => S.L.filter (fun s => ordLT S s = i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro s hsi hsj
    simp only [Finset.mem_filter] at hsi hsj
    exact hij (hsi.2.symm.trans hsj.2)
  rw [← hunion]
  rw [Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

/-- Hockey-stick identity for the conductor Hilbert function upper bound:
`∑_{i<q} C(n+i-1,i) = C(n+q-1,q-1)` for `q ≥ 1`. -/
lemma sum_choose_hockey (n q : ℕ) (hq : 1 ≤ q) :
    (∑ i ∈ Finset.range q, (n + i - 1).choose i) =
      (n + q - 1).choose (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base =>
      simp
  | succ q hq ih =>
      rw [Finset.sum_range_succ, ih]
      have h := Nat.choose_succ_succ (n + q - 1) (q - 1)
      -- `h : C(n+q, q) = C(n+q-1, q-1) + C(n+q-1, q)`
      have hl : n + (q + 1) - 1 = (n + q - 1).succ := by omega
      have hr : q + 1 - 1 = (q - 1) + 1 := by omega
      rw [hl, hr, h]
      ring

/-- **Proposition `prop:conductoralgebra`.** For `q ≥ 2`, the conductor
quotient Hilbert function `g_i = #{s ∈ L : ord(s)=i}` satisfies the stated
vanishing, positivity, partition, and binomial bounds. -/
theorem conductoralgebra (S : NS) (hq : 2 ≤ S.q) :
    let g := gHilbert S
    g 0 = 1 ∧ g 1 = S.Pleft.card ∧
    (∀ i < S.q, 1 ≤ g i) ∧
    (∀ i ≥ S.q, g i = 0) ∧
    (∑ i ∈ Finset.range S.q, g i) = S.L.card ∧
    S.Pleft.card + S.q - 1 ≤ S.L.card ∧
    S.L.card ≤ Nat.choose (S.Pleft.card + S.q - 1) (S.q - 1) := by
  intro g
  have h0 := gHilbert_zero S
  have h1 := gHilbert_one S
  have hpos : ∀ i < S.q, 1 ≤ g i := by
    intro i hi
    exact gHilbert_pos S hq (by omega)
  have hzero : ∀ i ≥ S.q, g i = 0 := by
    intro i hi
    exact gHilbert_eq_zero_of_ge S hi
  have hsum := sum_gHilbert_eq_L_card S hq
  refine ⟨h0, h1, hpos, hzero, hsum, ?_, ?_⟩
  · -- lower bound `n+q-1 ≤ |L|`
    rw [← hsum]
    have hrange : Finset.range S.q = insert 0 (insert 1 (Finset.Icc 2 (S.q - 1))) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (S.q - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert h0not, Finset.sum_insert h1not, h0, h1]
    have hmid : ∑ i ∈ Finset.Icc 2 (S.q - 1), g i ≥
        ∑ _i ∈ Finset.Icc 2 (S.q - 1), 1 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact gHilbert_pos S hq (by omega)
    rw [Finset.sum_const, Nat.smul_one_eq_coe] at hmid
    have hcardI : (Finset.Icc 2 (S.q - 1)).card = S.q - 2 := by
      rw [Nat.card_Icc]
      omega
    omega
  · -- upper bound via sumset cardinality and hockey-stick
    rw [← hsum]
    calc (∑ i ∈ Finset.range S.q, g i)
        ≤ ∑ i ∈ Finset.range S.q, (S.Pleft.card + i - 1).choose i := by
          apply Finset.sum_le_sum
          intro i hi
          have hiq : i < S.q := Finset.mem_range.mp hi
          have hsub : S.L.filter (fun s => ordLT S s = i) ⊆ sumExact S.Pleft i := by
            intro s hs
            rw [Finset.mem_filter] at hs
            have hspec := ordLT_spec S hs.1
            simpa [hs.2] using hspec
          have hle1 : g i ≤ (sumExact S.Pleft i).card :=
            Finset.card_le_card hsub
          have hle2 : (sumExact S.Pleft i).card ≤
              (S.Pleft.card + i - 1).choose i :=
            Depth5Bands.card_sumExact_le S.Pleft i
          exact le_trans hle1 hle2
      _ = (S.Pleft.card + S.q - 1).choose (S.q - 1) :=
          sum_choose_hockey S.Pleft.card S.q (by omega)

end

end Paper28
end NumericalSemigroup
