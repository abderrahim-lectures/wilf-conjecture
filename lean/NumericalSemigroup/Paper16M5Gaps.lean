import NumericalSemigroup.Basic
import NumericalSemigroup.Paper16M5Moments

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.NS

/-- If `x` is a gap, pairing `y+1` with `x-(y+1)` produces at least
`x/2` gaps strictly below `x`. -/
lemma half_le_card_gaps_lt (S : NS) {x : ℕ} (hx : x ∉ S) :
    x / 2 ≤ (S.gapsFinset.filter (· < x)).card := by
  classical
  let f : ℕ → ℕ := fun y => if y + 1 ∈ S then x - (y + 1) else y + 1
  have hf_bound {y : ℕ} (hy : y < x / 2) : 2 * (y + 1) ≤ x := by
    have h1 : y + 1 ≤ x / 2 := by omega
    have h2 := Nat.div_mul_le_self x 2
    omega
  have hf_mem {y : ℕ} (hy : y ∈ Finset.range (x / 2)) :
      f y ∈ S.gapsFinset.filter (· < x) := by
    have hy' : y < x / 2 := Finset.mem_range.mp hy
    have hle := hf_bound hy'
    have hxpos : 0 < x := by omega
    have hypos : 0 < y + 1 := by omega
    have hyle : y + 1 ≤ x := by omega
    have hylt : y + 1 < x := by omega
    by_cases hmem : y + 1 ∈ S
    · have hgap : x - (y + 1) ∉ S := by
        intro hsub
        have hadd := S.add_mem hmem hsub
        have heq : y + 1 + (x - (y + 1)) = x := Nat.add_sub_of_le hyle
        rw [heq] at hadd
        exact hx hadd
      simp only [f, if_pos hmem, Finset.mem_filter, S.mem_gapsFinset]
      exact ⟨hgap, Nat.sub_lt hxpos hypos⟩
    · simp only [f, if_neg hmem, Finset.mem_filter, S.mem_gapsFinset]
      exact ⟨hmem, hylt⟩
  have hf_inj : Set.InjOn f (Finset.range (x / 2) : Set ℕ) := by
    intro y hy z hz heq
    have hy' : y < x / 2 := by simpa using hy
    have hz' : z < x / 2 := by simpa using hz
    have hyle : y + 1 ≤ x := by have := hf_bound hy'; omega
    have hzle : z + 1 ≤ x := by have := hf_bound hz'; omega
    by_cases hys : y + 1 ∈ S <;> by_cases hzs : z + 1 ∈ S
    · simp only [f, if_pos hys, if_pos hzs] at heq
      omega
    · simp only [f, if_pos hys, if_neg hzs] at heq
      have hy2 := hf_bound hy'
      have hz2 := hf_bound hz'
      omega
    · simp only [f, if_neg hys, if_pos hzs] at heq
      have hy2 := hf_bound hy'
      have hz2 := hf_bound hz'
      omega
    · simp only [f, if_neg hys, if_neg hzs] at heq
      omega
  simpa using Finset.card_le_card_of_injOn f (fun y hy => hf_mem hy) hf_inj

/-- The strictly increasing enumeration of the gaps. -/
noncomputable def gapAt (S : NS) : Fin S.genus ↪o ℕ :=
  S.gapsFinset.orderEmbOfFin rfl

lemma gapAt_not_mem (S : NS) (i : Fin S.genus) : S.gapAt i ∉ S := by
  exact S.mem_gapsFinset.mp (Finset.orderEmbOfFin_mem _ _ _)

/-- Exactly `i` gaps are below the `i`-th gap (with zero-based indexing). -/
lemma card_gaps_lt_gapAt (S : NS) (i : Fin S.genus) :
    (S.gapsFinset.filter (· < S.gapAt i)).card = i.val := by
  classical
  symm
  rw [← Fintype.card_fin i.val]
  apply Finset.card_bij
    (fun j _ => S.gapAt (Fin.castLE (Nat.le_of_lt i.isLt) j))
  · intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨S.mem_gapsFinset.mpr (S.gapAt_not_mem _), ?_⟩
    apply (S.gapAt).strictMono
    exact j.isLt
  · intro a ha b hb hab
    have h := (S.gapAt).injective hab
    apply Fin.ext
    simpa using congrArg Fin.val h
  · intro y hy
    rw [Finset.mem_filter] at hy
    have hyrange : y ∈ Set.range (S.gapAt : Fin S.genus → ℕ) := by
      rw [show Set.range (S.gapAt : Fin S.genus → ℕ) = S.gapsFinset from
        Finset.range_orderEmbOfFin _ _]
      exact hy.1
    obtain ⟨j, rfl⟩ := hyrange
    have hji : j < i := (S.gapAt).lt_iff_lt.mp hy.2
    refine ⟨⟨j.val, hji⟩, Finset.mem_univ _, ?_⟩
    rfl

/-- `lem:gapmaj`, in zero-based indexing: `g_i ≤ 2*i+1`. -/
theorem gapAt_le_two_mul_add_one (S : NS) (i : Fin S.genus) :
    S.gapAt i ≤ 2 * i.val + 1 := by
  have h := S.half_le_card_gaps_lt (S.gapAt_not_mem i)
  rw [S.card_gaps_lt_gapAt i] at h
  omega


lemma not_mem_of_lt_mult (S : NS) {n : ℕ} (hn : 0 < n) (hnm : n < S.mult) : n ∉ S := by
  intro h
  exact (Nat.not_le_of_gt hnm) (S.mult_le h hn)

lemma mult_pred_le_genus (S : NS) : S.mult - 1 ≤ S.genus := by
  have hsub : Finset.Ico 1 S.mult ⊆ S.gapsFinset := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact S.mem_gapsFinset.mpr (S.not_mem_of_lt_mult hn.1 hn.2)
  simpa [NumericalSemigroup.NS.genus] using Finset.card_le_card hsub

lemma gapAt_eq_of_card (S : NS) (i : Fin S.genus) {x : ℕ}
    (hx : x ∈ S.gapsFinset) (hcard : (S.gapsFinset.filter (· < x)).card = i.val) :
    S.gapAt i = x := by
  have hxrange : x ∈ Set.range (S.gapAt : Fin S.genus → ℕ) := by
    rw [show Set.range (S.gapAt : Fin S.genus → ℕ) = S.gapsFinset from
      Finset.range_orderEmbOfFin _ _]
    exact hx
  obtain ⟨j, rfl⟩ := hxrange
  rw [S.card_gaps_lt_gapAt j] at hcard
  congr 1
  exact Fin.ext hcard.symm

lemma gapAt_castLE_mult_pred (S : NS) (i : Fin (S.mult - 1)) :
    S.gapAt (Fin.castLE S.mult_pred_le_genus i) = i.val + 1 := by
  apply S.gapAt_eq_of_card
  · apply S.mem_gapsFinset.mpr
    apply S.not_mem_of_lt_mult (by omega)
    have := S.mult_pos
    omega
  · have heq : S.gapsFinset.filter (· < i.val + 1) = Finset.Ico 1 (i.val + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico, S.mem_gapsFinset]
      constructor
      · rintro ⟨hgap, hlt⟩
        refine ⟨?_, hlt⟩
        by_contra hn
        rw [Nat.eq_zero_of_not_pos hn] at hgap
        exact hgap S.zero_mem
      · rintro ⟨hnpos, hnlt⟩
        refine ⟨?_, hnlt⟩
        apply S.not_mem_of_lt_mult hnpos
        have := S.mult_pos
        omega
    rw [heq, Nat.card_Ico]
    simp

/-- The third-moment defect, using integer subtraction to avoid truncated naturals. -/
noncomputable def D (S : NS) : ℤ :=
  ∑ i : Fin S.genus, (((2 * i.val + 1 : ℕ) : ℤ) - (S.gapAt i : ℤ))

lemma D_term_nonneg (S : NS) (i : Fin S.genus) :
    0 ≤ ((2 * i.val + 1 : ℕ) : ℤ) - (S.gapAt i : ℤ) := by
  exact sub_nonneg.mpr (by exact_mod_cast S.gapAt_le_two_mul_add_one i)

lemma D_nonneg (S : NS) : 0 ≤ S.D := by
  simpa [D] using (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => S.D_term_nonneg i)

lemma sum_gapAt (S : NS) : (∑ i : Fin S.genus, S.gapAt i) = ∑ x ∈ S.gapsFinset, x := by
  rw [← Finset.map_orderEmbOfFin_univ S.gapsFinset rfl, Finset.sum_map]
  rfl

lemma sum_two_mul_add_one (g : ℕ) : (∑ i : Fin g, (2 * i.val + 1)) = g ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * i + 1)]
  induction g with
  | zero => simp
  | succ g ih => rw [Finset.sum_range_succ, ih]; ring

lemma D_eq_genus_sq_sub_C1 (S : NS) :
    S.D = (S.genus : ℤ) ^ 2 - Paper16.Moments.binomialMoment S.gapsFinset 1 := by
  have hsumZ : (∑ i : Fin S.genus, (S.gapAt i : ℤ)) =
      ∑ x ∈ S.gapsFinset, (x : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) S.sum_gapAt
    simpa only [Nat.cast_sum] using h
  have hoddsZ : (∑ i : Fin S.genus, ((2 * i.val + 1 : ℕ) : ℤ)) =
      (S.genus : ℤ) ^ 2 := by exact_mod_cast sum_two_mul_add_one S.genus
  simp only [D, Finset.sum_sub_distrib, hoddsZ, hsumZ,
    Paper16.Moments.binomialMoment, Nat.choose_one_right]

/-- The lower bound `D ≥ choose (m-1) 2` from `cor:tau3sign`. -/
lemma choose_mult_pred_le_D (S : NS) :
    ((S.mult - 1).choose 2 : ℤ) ≤ S.D := by
  let e : Fin (S.mult - 1) ↪ Fin S.genus := Fin.castLEEmb S.mult_pred_le_genus
  have hsub : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin S.genus)) := by simp
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i : Fin S.genus => ((2 * i.val + 1 : ℕ) : ℤ) - (S.gapAt i : ℤ))
    (fun i _ _ => S.D_term_nonneg i)
  have hsmall : (∑ i ∈ Finset.univ.map e,
      (((2 * i.val + 1 : ℕ) : ℤ) - (S.gapAt i : ℤ))) =
      ∑ i : Fin (S.mult - 1), (i.val : ℤ) := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    have hg := S.gapAt_castLE_mult_pred i
    change ((2 * i.val + 1 : ℕ) : ℤ) - (S.gapAt (Fin.castLE S.mult_pred_le_genus i) : ℤ) = _
    rw [hg]
    push_cast
    ring
  have hid : (∑ i : Fin (S.mult - 1), (i.val : ℤ)) = ((S.mult - 1).choose 2 : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)), Nat.choose_two_right]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Finset.sum_range_id (S.mult - 1))
    simpa only [Nat.cast_sum] using h
  rw [hsmall, hid] at hsum
  simpa [D] using hsum


/-- The gap-moment sequence used as the coefficients of `M(1+t)`. -/
noncomputable def gapMomentSequence (S : NS) : ℕ → ℤ :=
  Paper16.Moments.binomialMoment S.gapsFinset

/-- `cor:tau3sign`: the third moment is exactly `-D`. -/
theorem tau_three_eq_neg_D (S : NS) :
    Paper16.Moments.tau S.gapMomentSequence 3 = -S.D := by
  rw [Paper16.Moments.tau_three, S.D_eq_genus_sq_sub_C1]
  simp only [gapMomentSequence, Paper16.Moments.binomialMoment_zero]
  change Paper16.Moments.binomialMoment S.gapsFinset 1 - (S.genus : ℤ) ^ 2 =
    -((S.genus : ℤ) ^ 2 - Paper16.Moments.binomialMoment S.gapsFinset 1)
  ring

/-- `cor:tau3sign`: nonpositivity and the multiplicity lower bound for `-tau_3`. -/
theorem tau_three_nonpos_and_choose_le (S : NS) :
    Paper16.Moments.tau S.gapMomentSequence 3 ≤ 0 ∧
      ((S.mult - 1).choose 2 : ℤ) ≤ -Paper16.Moments.tau S.gapMomentSequence 3 := by
  rw [S.tau_three_eq_neg_D]
  exact ⟨neg_nonpos.mpr S.D_nonneg, by simpa using S.choose_mult_pred_le_D⟩


lemma mult_ne_one (S : NS) : S.mult ≠ 1 := by
  intro hm
  obtain ⟨n, hn⟩ := S.exists_gap
  apply hn
  change n ∈ S
  have h := S.mul_mult_mem n
  simpa [hm] using h

lemma two_mul_add_one_le_gapAt_of_mult_eq_two (S : NS) (hm : S.mult = 2)
    (i : Fin S.genus) : 2 * i.val + 1 ≤ S.gapAt i := by
  have hodd (j : Fin S.genus) : S.gapAt j % 2 = 1 := by
    rw [← Nat.two_dvd_ne_zero]
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hmem := S.mul_mult_mem k
    rw [hm, Nat.mul_comm] at hmem
    apply S.gapAt_not_mem j
    rw [hk]
    exact hmem
  have hrec : ∀ n : ℕ, ∀ hn : n < S.genus,
      2 * n + 1 ≤ S.gapAt ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hpos : 0 < S.gapAt ⟨0, hn⟩ := by
        apply Nat.pos_of_ne_zero
        intro hz
        have hg := S.gapAt_not_mem ⟨0, hn⟩
        rw [hz] at hg
        exact hg S.zero_mem
      have ho := hodd ⟨0, hn⟩
      omega
    | succ n ih =>
      intro hn
      have hn' : n < S.genus := by omega
      have hlt : S.gapAt ⟨n, hn'⟩ < S.gapAt ⟨n + 1, hn⟩ :=
        S.gapAt.strictMono (by simp)
      have h1 := ih hn'
      have ho1 := hodd ⟨n, hn'⟩
      have ho2 := hodd ⟨n + 1, hn⟩
      omega
  exact hrec i.val i.isLt

lemma D_eq_zero_iff_mult_eq_two (S : NS) : S.D = 0 ↔ S.mult = 2 := by
  constructor
  · intro hD
    have hmle : S.mult ≤ 2 := by
      by_contra hm
      have hpos : 0 < (S.mult - 1).choose 2 := Nat.choose_pos (by omega)
      have hle := S.choose_mult_pred_le_D
      rw [hD] at hle
      have hposZ : (0 : ℤ) < ((S.mult - 1).choose 2 : ℤ) := by exact_mod_cast hpos
      omega
    have hmne := S.mult_ne_one
    have hmpos := S.mult_pos
    omega
  · intro hm
    apply Finset.sum_eq_zero
    intro i hi
    have hlo := S.two_mul_add_one_le_gapAt_of_mult_eq_two hm i
    have hhi := S.gapAt_le_two_mul_add_one i
    have heq : S.gapAt i = 2 * i.val + 1 := by omega
    rw [heq]
    simp

/-- `lem:tau3zero`. -/
theorem tau_three_eq_zero_iff_mult_eq_two (S : NS) :
    Paper16.Moments.tau S.gapMomentSequence 3 = 0 ↔ S.mult = 2 := by
  rw [S.tau_three_eq_neg_D, neg_eq_zero, S.D_eq_zero_iff_mult_eq_two]

end NumericalSemigroup.NS
