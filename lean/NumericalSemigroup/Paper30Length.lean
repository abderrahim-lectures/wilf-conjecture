import NumericalSemigroup.Paper30Core

/-!
# Paper 30: `thm:qw-length` and `cor:qw-dq`
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper30

open Section5 Depth5Bands Depth5Gen GeneralProfileBands N2Assembly

noncomputable section

/-! ## Elementary double-sum helpers -/

lemma sum_Icc_triangle_swap {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ r ∈ Finset.Icc a b, ∑ j ∈ Finset.Icc r b, f r j) =
      ∑ j ∈ Finset.Icc a b, ∑ r ∈ Finset.Icc a j, f r j := by
  induction b, hab using Nat.le_induction with
  | base =>
      simp
  | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1)]
      have hinner : ∀ r ∈ Finset.Icc a b,
          (∑ j ∈ Finset.Icc r (b + 1), f r j) =
            (∑ j ∈ Finset.Icc r b, f r j) + f r (b + 1) := by
        intro r hr
        have hrle : r ≤ b := (Finset.mem_Icc.mp hr).2
        rw [Finset.sum_Icc_succ_top]
        omega
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_add_distrib, ih]
      have hb1 : (∑ j ∈ Finset.Icc (b + 1) (b + 1), f (b + 1) j) = f (b+1) (b+1) := by simp
      rw [hb1]
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1)]
      have hmeet : (∑ r ∈ Finset.Icc a b, f r (b + 1)) + f (b + 1) (b + 1) =
          ∑ r ∈ Finset.Icc a (b + 1), f r (b + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1)]
      rw [← hmeet]
      simp [add_assoc]

lemma le_add_sub_iff (j w r : ℕ) (hw : 1 ≤ w) (hr : 1 ≤ r) :
    j ≤ r + w - 1 ↔ j - w + 1 ≤ r := by omega

lemma sum_Icc_min_eq_swap (f : ℕ → ℕ → ℕ) {q w : ℕ} (hq : 2 ≤ q) (hw : 1 ≤ w) :
    (∑ r ∈ Finset.Icc 2 q, ∑ j ∈ Finset.Icc r (min q (r + w - 1)), f r j) =
    ∑ j ∈ Finset.Icc 2 q, ∑ r ∈ Finset.Icc (max 2 (j - w + 1)) j, f r j := by
  have h1 : ∀ r ∈ Finset.Icc 2 q,
      (∑ j ∈ Finset.Icc r (min q (r + w - 1)), f r j) =
      ∑ j ∈ Finset.Icc r q, (if j ≤ r + w - 1 then f r j else 0) := by
    intro r hr
    have hrq : r ≤ q := (Finset.mem_Icc.mp hr).2
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hrj, hjmin⟩
      have hjq : j ≤ q := le_trans hjmin (min_le_left _ _)
      have hjw : j ≤ r + w - 1 := le_trans hjmin (min_le_right _ _)
      exact ⟨⟨hrj, hjq⟩, hjw⟩
    · rintro ⟨⟨hrj, hjq⟩, hjw⟩
      exact ⟨hrj, le_min hjq hjw⟩
  rw [Finset.sum_congr rfl h1]
  rw [sum_Icc_triangle_swap (fun r j => if j ≤ r + w - 1 then f r j else 0) hq]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := (Finset.mem_Icc.mp hj).2
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2r, hrj⟩, hjw⟩
    have hge := (le_add_sub_iff j w r hw (by omega : 1 ≤ r)).mp hjw
    exact ⟨max_le h2r hge, hrj⟩
  · rintro ⟨hge, hrj⟩
    have h2r : 2 ≤ r := (le_max_left 2 (j - w + 1)).trans hge
    refine ⟨⟨h2r, hrj⟩, ?_⟩
    have hge' : j - w + 1 ≤ r := (le_max_right 2 (j - w + 1)).trans hge
    exact (le_add_sub_iff j w r hw (by omega : 1 ≤ r)).mpr hge'

/-! ## `thm:qw-length` -/

/-- **Theorem `thm:qw-length`**: exact length of the cumulative Apéry quotient
for every `q ≥ 2`, `w ≥ 1`. -/
theorem thm_qw_length (K : Type*) [Field K] (S : NS) (hq : 2 ≤ S.q)
    (w : ℕ) (hw : 1 ≤ w) :
    Module.finrank K (Qw K S w) =
      (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) +
      (∑ j ∈ Finset.Icc 2 S.q,
        ∑ r ∈ Finset.Icc (max 2 (j - w + 1)) j, beta S j r) := by
  classical
  rw [finrank_Qw_eq_sum_bandSurv K S w hw]
  let f : ℕ → ℕ := fun r => (bandSurv S (A S) w r).card
  change (∑ r ∈ Finset.range (S.q + 1), f r) = _
  have hrng : Finset.range (S.q + 1) = insert 0 (insert 1 (Finset.Icc 2 S.q)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 S.q) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 S.q := by
    simp only [Finset.mem_Icc]
    omega
  rw [hrng, Finset.sum_insert h0not, Finset.sum_insert h1not]
  have hf0 : f 0 = 1 := by
    simp [f, bandSurv_zero]
  have hf1 : f 1 = (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) - 1 := by
    have h := gBand_one_eq S hq (w := w) hw
    have h' : f 1 = ∑ j ∈ Finset.Icc 1 (min (S.q - 1) w), S.p j - 1 := by
      simpa [f, gBand, A] using h
    rw [h', Nat.min_comm]
  have htail : (∑ r ∈ Finset.Icc 2 S.q, f r) =
      ∑ r ∈ Finset.Icc 2 S.q,
        ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)), beta S j r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr1 : 1 ≤ r := by omega
    have hg := gBand_eq_sum_gbeta S (w := w) (r := r) hr1 hw
    have hgr : f r = ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)),
        gbeta S S.Pleft j r := by
      simpa [f, gBand, A] using hg
    rw [hgr]
    apply Finset.sum_congr rfl
    intro j hj
    have hrj : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1 : 1 ≤ j := by omega
    exact (beta_eq_gbeta S hj1 hr1).symm
  rw [hf0, hf1, htail, sum_Icc_min_eq_swap (fun r j => beta S j r) hq hw]
  have hSp : 1 ≤ ∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j := by
    have hmin : 1 ≤ min w (S.q - 1) := le_min hw (by omega)
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 (min w (S.q - 1)) :=
      Finset.mem_Icc.mpr ⟨le_rfl, hmin⟩
    have hp1 := p_one_pos (S := S)
    have hle := Finset.single_le_sum (f := fun j => S.p j)
      (fun j _ => Nat.zero_le (S.p j)) hmem
    omega
  omega

/-! ## `cor:qw-dq` -/

/-- **Corollary `cor:qw-dq`**: for `q ≥ 2` and `w ≥ q - 1`, the cumulative
Apéry quotient has length `d_q = m - p_q`. -/
theorem cor_qw_dq (K : Type*) [Field K] (S : NS) (hq : 2 ≤ S.q)
    (w : ℕ) (hw : S.q - 1 ≤ w) :
    Module.finrank K (Qw K S w) = S.dq := by
  classical
  have hw1 : 1 ≤ w := by omega
  rw [thm_qw_length K S hq w hw1]
  have hmin : min w (S.q - 1) = S.q - 1 := min_eq_right (by omega)
  rw [hmin]
  -- beta sum at `w ≥ q - 1` runs from `2` to `j`
  have hmax : ∀ j ∈ Finset.Icc 2 S.q, max 2 (j - w + 1) = 2 := by
    intro j hj
    have hjq : j ≤ S.q := (Finset.mem_Icc.mp hj).2
    apply max_eq_left
    omega
  have hbeta_sum : (∑ j ∈ Finset.Icc 2 S.q,
        ∑ r ∈ Finset.Icc (max 2 (j - w + 1)) j, beta S j r) =
      (∑ j ∈ Finset.Icc 2 S.q,
        ∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hmax j hj]
    apply Finset.sum_congr rfl
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    exact beta_eq_gbeta (S := S) (j := j) (r := r) (by omega) (by omega)
  rw [hbeta_sum]
  -- split the `j` sum at the top level `q`
  have hIcc : Finset.Icc 2 S.q = insert S.q (Finset.Icc 2 (S.q - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hqnot : S.q ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hqnot]
  -- value at `j = q`: `α_q`
  have htop : (∑ r ∈ Finset.Icc 2 S.q, gbeta S S.Pleft S.q r) = S.alpha S.q := by
    have hα := alpha_eq_sum_gbeta_gen S (j := S.q) (by omega) le_rfl
    rw [hα]
    rw [show Finset.Icc 1 S.q = insert 1 (Finset.Icc 2 S.q) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    rw [gbeta_q_one (S := S), zero_add]
  -- value at each `2 ≤ j < q`: `α_j - p_j`
  have hmid : ∀ j ∈ Finset.Icc 2 (S.q - 1),
      (∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r) = S.alpha j - S.p j := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjlt : j < S.q := by
      have := (Finset.mem_Icc.mp hj).2; omega
    have hα := alpha_eq_sum_gbeta_gen S (j := j) (by omega) (by omega)
    rw [hα]
    rw [show Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    rw [gbeta_one_eq_of_lt hj2 hjlt]
    omega
  rw [htop, Finset.sum_congr rfl hmid]
  -- combine with degree-one term
  have hsum_split : (∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j) =
      S.p 1 + ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j := by
    exact sum_Icc_one_split (fun j => S.p j) (by omega)
  rw [hsum_split]
  -- expand `d_q = sum α` and split off 0, 1, q
  rw [dq_eq_sum_alpha S hq]
  have hα0 : S.alpha 0 = 1 := alpha_zero_NS S (by omega)
  have hp1 : S.p 1 = S.alpha 1 + 1 := p_one_eq_alpha_one_add_one S hq
  have hrange : Finset.range (S.q + 1) =
      insert 0 (insert 1 (insert S.q (Finset.Icc 2 (S.q - 1)))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (insert S.q (Finset.Icc 2 (S.q - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h1not : (1 : ℕ) ∉ insert S.q (Finset.Icc 2 (S.q - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hqnot' : S.q ∉ Finset.Icc 2 (S.q - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert h0not, Finset.sum_insert h1not,
    Finset.sum_insert hqnot']
  rw [hα0, hp1]
  -- each middle term satisfies `p_j + (α_j - p_j) = α_j`
  have hmiddle : ∀ j ∈ Finset.Icc 2 (S.q - 1),
      S.p j + (S.alpha j - S.p j) = S.alpha j := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjlt : j < S.q := by have := (Finset.mem_Icc.mp hj).2; omega
    have hα_eq : S.p j ≤ S.alpha j := by
      have hα := alpha_eq_sum_gbeta_gen S (j := j) (by omega) (by omega)
      have hsplit := sum_Icc_one_split (fun r => gbeta S S.Pleft j r) (by omega : 1 ≤ j)
      rw [hα, hsplit, gbeta_one_eq_of_lt hj2 hjlt]
      omega
    omega
  -- combine the two finite sums using `p_j + (α_j - p_j) = α_j`
  have hPQ : (∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j) +
      (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j)) =
      ∑ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hmiddle
  omega

end

end Paper30
end NumericalSemigroup
