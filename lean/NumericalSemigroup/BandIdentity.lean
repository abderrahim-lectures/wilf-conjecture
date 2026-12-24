import NumericalSemigroup.N2Assembly

/-!
# The exact band identity for concentrated profiles at arbitrary depth

This file generalizes the depth-five strata partition of `Depth5Bands` to
arbitrary depth and proves the band-sum identity

  `W0 - rho = n(n-1)(q-1) + sum_r (-q T_r + n sum_w h_r^(w))`

used in `results/key-lemma.md`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace BandIdentity

open Section5 Depth5Bands N2Assembly
open scoped BigOperators

variable {S : NS}

/-- Every Apéry-level element in the concentrated setting has a shortest exact
representation, hence belongs to one of the strata (arbitrary depth). -/
lemma exists_stratum_of_aperyLevel_gen (hconc : S.Pleft = firstLevelPrims S)
    {j x : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q)
    (hxa : x ∈ aperyLevel S j) :
    ∃ r, 2 ≤ r ∧ r ≤ j ∧ x ∈ stratum S j r := by
  classical
  have hx := aperyLevel_subset_Xlevel S j hxa
  have hnon : x ∉ S.primitives := by
    by_cases hjqeq : j = S.q
    · subst j
      exact (Finset.mem_filter.mp ((mem_aperyLevel_q).1 hxa)).2
    · exact not_primitive_of_aperyLevel_lt_q hconc hj2 (by omega) hx
  obtain ⟨r, hr2, hrj, hxr⟩ := exists_exact_X1 hconc hj2 hx hnon
  let P : ℕ → Prop := fun t => x ∈ sumExact (S.Xlevel 1) t
  have hP : ∃ t, P t := ⟨r, hxr⟩
  let t := Nat.find hP
  have htmem : x ∈ sumExact (S.Xlevel 1) t := Nat.find_spec hP
  have htj : t ≤ j := (Nat.find_min' (H := hP) hxr).trans hrj
  have ht0 : 0 < t := by
    by_contra hzero
    have ht : t = 0 := by omega
    rw [ht] at htmem
    have hx0 : x = 0 := mem_sumExact_zero.mp htmem
    have hxpos := Xlevel_pos (by omega) hx
    omega
  have ht1 : t ≠ 1 := by
    intro ht
    rw [ht] at htmem
    have hx1 : x ∈ S.Xlevel 1 := mem_sumExact_one.mp htmem
    have heq : j = 1 := inLevel_unique ((S.mem_Xlevel).1 hx).2 ((S.mem_Xlevel).1 hx1).2
    omega
  have ht2 : 2 ≤ t := by omega
  have hshort : x ∉ sumLe (firstLevelPrims S) (t - 1) := by
    intro hs
    rw [mem_sumLe] at hs
    rcases hs with ⟨u, hu, hxu⟩
    have hut : u < t := by omega
    have hnotb : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hb
      have hxAp := Xlevel_isApery hx
      rcases hxAp.2 with hlt | hnot
      · have hm := Xlevel_ge_mult (by omega) hx
        omega
      · exact hnot hb.2
    have hxu' := sumExact_erase_mult (firstLevelPrims_subset_S S) hxu hnotb
    rw [erase_mult_firstLevelPrims] at hxu'
    exact Nat.find_min hP hut (show P u from hxu')
  exact ⟨t, ht2, htj, mem_stratum.mpr ⟨hxa, htmem, Or.inr hshort⟩⟩

/-- The Apéry level `j` is the disjoint union of its exact-length strata. -/
lemma aperyLevel_eq_biUnion_strata (hconc : S.Pleft = firstLevelPrims S)
    {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    aperyLevel S j = (Finset.Icc 2 j).biUnion (fun r => stratum S j r) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr2, hrj, hxr⟩ := exists_stratum_of_aperyLevel_gen hconc hj2 hjq hx
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrj⟩, hxr⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
    exact (mem_stratum.mp hxr).1

/-- The depth-`j` Apéry count as the sum of its exact-length strata. -/
lemma alpha_eq_sum_beta (hconc : S.Pleft = firstLevelPrims S)
    {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = ∑ r ∈ Finset.Icc 2 j, beta S j r := by
  have hcard : S.alpha j = (aperyLevel S j).card := by
    unfold NS.alpha
    rcases Nat.lt_or_ge j S.q with hlt | hge
    · rw [if_pos hlt]
      have hne : j ≠ S.q := by omega
      unfold aperyLevel
      rw [ite_eq_right hne]
    · have hjeq : j = S.q := by omega
      subst j
      rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp [aperyLevel]
  rw [hcard, aperyLevel_eq_biUnion_strata hconc hj2 hjq]
  rw [Finset.card_biUnion]
  · rfl
  · intro r hr r' hr' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact stratum_disjoint_length hlt
    · exact (stratum_disjoint_length hgt).symm

/-- Total exact-`r` Apéry count `T_r = sum_{j=r}^q beta_{j,r}`. -/
noncomputable def bandT (S : NS) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r S.q, beta S j r

/-- Band-`w` cumulative exact-`r` count
`h_r^(w) = sum_{j=r}^{min(q, r+w-1)} beta_{j,r}`. -/
noncomputable def bandH (S : NS) (r w : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)), beta S j r

/-- Summing the band counts over widths gives the weighted exact-stratum sum. -/
lemma sum_bandH_eq (hconc : S.Pleft = firstLevelPrims S)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    (∑ w ∈ Finset.Icc 1 (S.q - r), bandH S r w) =
      ∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * beta S j r := by
  have hinner : ∀ w ∈ Finset.Icc 1 (S.q - r),
      bandH S r w = ∑ t ∈ Finset.range w, beta S (r + t) r := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    unfold bandH
    have hmin : min S.q (r + w - 1) = r + (w - 1) := by omega
    rw [hmin]
    have hI : Finset.Icc r (r + (w - 1)) = Finset.Ico r (r + (w - 1) + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range]
    have hlen : r + (w - 1) + 1 - r = w := by omega
    rw [hlen]
  rw [Finset.sum_congr rfl hinner]
  have hIcc : Finset.Icc 1 (S.q - r) = Finset.Ico 1 (S.q - r + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hrewrite : (∑ k ∈ Finset.range (S.q - r + 1 - 1),
      ∑ t ∈ Finset.range (1 + k), beta S (r + t) r) =
      ∑ i ∈ Finset.range (S.q - r),
        ∑ t ∈ Finset.range (i + 1), beta S (r + t) r := by
    rw [show S.q - r + 1 - 1 = S.q - r by omega]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show 1 + i = i + 1 by omega]
  rw [hrewrite]
  rw [TauCetiPath.sum_prefix_identity (fun t => beta S (r + t) r) (S.q - r)]
  let g : ℕ → ℕ := fun t => (S.q - (r + t)) * beta S (r + t) r
  have hstep : (∑ t ∈ Finset.range (S.q - r),
        (S.q - r - t) * beta S (r + t) r) =
      ∑ t ∈ Finset.range (S.q - r), g t := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    unfold g
    have : S.q - r - t = S.q - (r + t) := by omega
    rw [this]
  rw [hstep]
  have hshift : (∑ t ∈ Finset.range (S.q - r), g t) =
      ∑ j ∈ Finset.Icc r (S.q - 1), (S.q - j) * beta S j r := by
    rw [show Finset.Icc r (S.q - 1) = Finset.Ico r (S.q - 1 + 1) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : S.q - 1 + 1 - r = S.q - r := by omega
    rw [hlen]
  exact hshift

/-- Triangular interchange `sum_{j} sum_{r <= j} = sum_r sum_{j >= r}`. -/
lemma sum_triangular (g : ℕ → ℕ → ℤ) (q : ℕ) :
    (∑ j ∈ Finset.Icc 2 q, ∑ r ∈ Finset.Icc 2 j, g j r)
      = ∑ r ∈ Finset.Icc 2 q, ∑ j ∈ Finset.Icc r q, g j r := by
  have hL : (∑ j ∈ Finset.Icc 2 q, ∑ r ∈ Finset.Icc 2 j, g j r)
      = ∑ j ∈ Finset.Icc 2 q,
          ∑ r ∈ Finset.Icc 2 q, (if r ≤ j then g j r else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [← Finset.sum_filter]
    have hf : (Finset.Icc 2 q).filter (fun r => r ≤ j) = Finset.Icc 2 j := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hf]
  have hR : (∑ r ∈ Finset.Icc 2 q, ∑ j ∈ Finset.Icc r q, g j r)
      = ∑ r ∈ Finset.Icc 2 q,
          ∑ j ∈ Finset.Icc 2 q, (if r ≤ j then g j r else 0) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [← Finset.sum_filter]
    have hf : (Finset.Icc 2 q).filter (fun j => r ≤ j) = Finset.Icc r q := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hf]
  rw [hL, hR, Finset.sum_comm]

/-- **Exact band identity** for concentrated profiles at arbitrary depth. -/
theorem concentrated_W0_sub_rho_band (S : NS) (hq : 2 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      + ∑ r ∈ Finset.Icc 2 S.q,
          (-(S.q : ℤ) * (bandT S r : ℤ)
            + (S.Pleft.card : ℤ) *
              ∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℤ)) := by
  have hmain := concentrated_W0_sub_rho S hq hconc
  have hsplit : Finset.Icc 2 S.q =
      Finset.Icc 2 (S.q - 1) ∪ {S.q} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (S.q - 1)) ({S.q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hi hj
    omega
  have hcomb : (∑ j ∈ Finset.Icc 2 (S.q - 1),
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (S.alpha j : ℤ)) - (S.q : ℤ) * (S.alpha S.q : ℤ) =
      ∑ j ∈ Finset.Icc 2 S.q,
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (S.alpha j : ℤ) := by
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    ring
  have halpha : ∀ j ∈ Finset.Icc 2 S.q, S.alpha j =
      ∑ r ∈ Finset.Icc 2 j, beta S j r := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact alpha_eq_sum_beta hconc hj.1 hj.2
  have hstep1 : (∑ j ∈ Finset.Icc 2 S.q,
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (S.alpha j : ℤ)) =
      ∑ j ∈ Finset.Icc 2 S.q, ∑ r ∈ Finset.Icc 2 j,
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (beta S j r : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [halpha j hj]
    push_cast
    rw [Finset.mul_sum]
  have hstep2 : (∑ j ∈ Finset.Icc 2 S.q, ∑ r ∈ Finset.Icc 2 j,
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (beta S j r : ℤ)) =
      ∑ r ∈ Finset.Icc 2 S.q, ∑ j ∈ Finset.Icc r S.q,
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (beta S j r : ℤ) :=
    sum_triangular (fun j r =>
      ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
        (beta S j r : ℤ)) S.q
  have hstep3 : (∑ r ∈ Finset.Icc 2 S.q, ∑ j ∈ Finset.Icc r S.q,
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (beta S j r : ℤ)) =
      ∑ r ∈ Finset.Icc 2 S.q,
        (-(S.q : ℤ) * (bandT S r : ℤ)
          + (S.Pleft.card : ℤ) *
            ∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℤ)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr2 : 2 ≤ r := hr.1
    have hrq : r ≤ S.q := hr.2
    have hsum_beta : (∑ j ∈ Finset.Icc r S.q,
          ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (beta S j r : ℤ)) =
        -(S.q : ℤ) * (bandT S r : ℤ) +
          (S.Pleft.card : ℤ) *
            (∑ j ∈ Finset.Icc r S.q,
              ((S.q : ℤ) - (j : ℤ)) * (beta S j r : ℤ)) := by
      unfold bandT
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum_beta]
    congr 1
    have hsplit_r : Finset.Icc r S.q = Finset.Icc r (S.q - 1) ∪ {S.q} := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj_r : Disjoint (Finset.Icc r (S.q - 1)) ({S.q} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hi hj
      omega
    have hdrop : (∑ j ∈ Finset.Icc r S.q,
          ((S.q : ℤ) - (j : ℤ)) * (beta S j r : ℤ)) =
        ∑ j ∈ Finset.Icc r (S.q - 1),
          ((S.q : ℤ) - (j : ℤ)) * (beta S j r : ℤ) := by
      rw [hsplit_r, Finset.sum_union hdisj_r, Finset.sum_singleton]
      have hzero : ((S.q : ℤ) - (S.q : ℤ)) * (beta S S.q r : ℤ) = 0 := by ring
      rw [hzero, add_zero]
    have hH := sum_bandH_eq (S := S) hconc hr2 hrq
    have hHZ : ((∑ w ∈ Finset.Icc 1 (S.q - r), bandH S r w : ℕ) : ℤ) =
        ∑ j ∈ Finset.Icc r (S.q - 1),
          ((S.q : ℤ) - (j : ℤ)) * (beta S j r : ℤ) := by
      rw [hH]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega : j ≤ S.q)]
    have hcastW : (∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℤ)) =
        ((∑ w ∈ Finset.Icc 1 (S.q - r), bandH S r w : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hdrop, hcastW, hHZ]
  calc S.W0 - (S.rho : ℤ)
      = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
        + ∑ j ∈ Finset.Icc 2 (S.q - 1),
            ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
              (S.alpha j : ℤ)
        - (S.q : ℤ) * (S.alpha S.q : ℤ) := hmain
    _ = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
        + ∑ j ∈ Finset.Icc 2 S.q,
            ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
              (S.alpha j : ℤ) := by
          rw [← hcomb]; ring
    _ = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
        + ∑ j ∈ Finset.Icc 2 S.q, ∑ r ∈ Finset.Icc 2 j,
            ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
              (beta S j r : ℤ) := by rw [hstep1]
    _ = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
        + ∑ r ∈ Finset.Icc 2 S.q, ∑ j ∈ Finset.Icc r S.q,
            ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
              (beta S j r : ℤ) := by rw [hstep2]
    _ = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
        + ∑ r ∈ Finset.Icc 2 S.q,
            (-(S.q : ℤ) * (bandT S r : ℤ)
              + (S.Pleft.card : ℤ) *
                ∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℤ)) := by rw [hstep3]

#print axioms alpha_eq_sum_beta
#print axioms sum_bandH_eq
#print axioms concentrated_W0_sub_rho_band

end BandIdentity
end NumericalSemigroup
