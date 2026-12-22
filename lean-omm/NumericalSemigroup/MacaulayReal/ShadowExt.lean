import NumericalSemigroup.MacaulayReal.ShadowNumerics

/-!
# Extended representations and the Case 1 identity for Ábrego–Fernández-Merchant–Llano

We continue `NumericalSemigroup.MacaulayReal.ShadowNumerics`:
* the min/max identity for the `alphaRep`/`betaExt` transformation (Case 1(i)),
* the Pascal identity for `shadowTerm`,
* the short-representation step (Case 1(ii)),
* the peeling step (Case 2).
-/

namespace NumericalSemigroup.Macaulay

open Nat Finset

lemma shadowTerm_zero_zero : shadowTerm 0 0 = 0 := by simp [shadowTerm]

/-- Pascal-type identity for `shadowTerm`. -/
lemma shadowTerm_pred_succ (t : ℕ) (ht : 1 ≤ t) (i : ℕ) :
    shadowTerm (t - 1) i + shadowTerm (t - 1) (i + 1) = shadowTerm t (i + 1) := by
  unfold shadowTerm
  by_cases ht1 : t = 1
  · subst ht1
    simp [shadowTerm, Nat.choose_eq_zero_of_lt (Nat.succ_pos i)]
  · have htne : t ≠ 0 := by omega
    have htm1 : t - 1 ≠ 0 := by omega
    rw [if_neg htne, if_neg htm1, if_neg htm1]
    have hsub : t - 1 - 1 = t - 2 := by omega
    rw [hsub]
    have hpas := Nat.choose_succ_succ (t - 2) i
    have ht' : t - 2 + 1 = t - 1 := by omega
    simp only [Nat.succ_eq_add_one] at hpas
    rw [ht'] at hpas
    omega

/-- `kmShadow k 0 = 0` for `k ≥ 1`. -/
@[simp] lemma kmShadow_zero_of_pos (k : ℕ) (hk : 1 ≤ k) : kmShadow k 0 = 0 :=
  kmShadow_zero k hk

/-- Case 1(i) identity: min/max transformation preserves the sum of shadows. -/
theorem kmShadow_alpha_beta {K : ℕ} {A q : Fin (K + 1) → ℕ}
    (hA : StrictMono A) (hq : StrictMono q) (hlast : A (Fin.last K) < q (Fin.last K)) :
    kmShadow K (sumC (alphaRep A q)) + kmShadow (K + 1) (sumExt (betaExt A q))
      = kmShadow K (sumExt A) + kmShadow (K + 1) (sumC q) := by
  classical
  have hαmono : StrictMono (alphaRep A q) := alphaRep_strictMono hA hq
  have hβmono : StrictMono (betaExt A q) := betaExt_strictMono hA hq hlast
  have hα := kmShadow_eq_sum (alphaRep A q)
    (⟨hαmono, rfl⟩ : IsBinomRep K (sumC (alphaRep A q)) (alphaRep A q))
  have hqeq := kmShadow_eq_sum q
    (⟨hq, rfl⟩ : IsBinomRep (K + 1) (sumC q) q)
  rw [hα, kmShadow_sumExt hβmono, kmShadow_sumExt hA, hqeq]
  rw [Fin.sum_univ_castSucc (fun i : Fin (K + 1) => shadowTerm (q i) i.1)]
  have hbeta_sum :
      (∑ i : Fin (K + 1), shadowTerm (betaExt A q i.succ) i.1)
        = (∑ j : Fin K, shadowTerm (max (A j.succ) (q j.castSucc)) j.1)
          + shadowTerm (q (Fin.last K)) K := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (K + 1) => shadowTerm (betaExt A q i.succ) i.1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have h1 : betaExt A q (Fin.castSucc j).succ = max (A j.succ) (q j.castSucc) := by
        simp [betaExt, Fin.cons_succ, Fin.snoc_castSucc]
      rw [h1]
      rfl
    · have h1 : betaExt A q (Fin.last K).succ = q (Fin.last K) := by
        simp [betaExt, Fin.cons_succ, Fin.snoc_last]
      rw [h1]
      simp [Fin.val_last]
  rw [hbeta_sum]
  have hsum_minmax :
      (∑ j : Fin K, shadowTerm (min (A j.succ) (q j.castSucc)) j.1)
        + (∑ j : Fin K, shadowTerm (max (A j.succ) (q j.castSucc)) j.1)
      = (∑ j : Fin K, shadowTerm (A j.succ) j.1)
        + (∑ j : Fin K, shadowTerm (q j.castSucc) j.1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact shadowTerm_min_add_max (A j.succ) (q j.castSucc) j.1
  change (∑ j : Fin K, shadowTerm (min (A j.succ) (q j.castSucc)) j.1)
      + ((∑ j : Fin K, shadowTerm (max (A j.succ) (q j.castSucc)) j.1)
          + shadowTerm (q (Fin.last K)) K)
    = (∑ j : Fin K, shadowTerm (A j.succ) j.1)
      + ((∑ j : Fin K, shadowTerm (q j.castSucc) j.1)
          + shadowTerm (q (Fin.last K)) K)
  omega


/-- The last entry of `extTuple r` is at most the last entry of `r`. -/
lemma extTuple_last_le {k : ℕ} {r : Fin k → ℕ} (hr : StrictMono r) {u : ℕ} (hu : u < k)
    (hext : u + 2 ≤ r ⟨u, hu⟩) :
    extTuple r hu (Fin.last k) ≤ r ⟨k - 1, by omega⟩ := by
  unfold extTuple
  have hlast : ((Fin.last k : Fin (k + 1))).1 = k := by simp
  simp only [hlast]
  by_cases hle : k ≤ u + 1
  · rw [if_pos hle]
    have hinc := strictMono_add_le hr ⟨u, hu⟩ ⟨k - 1, by omega⟩ (by
      rw [Fin.le_def]; simp; omega)
    simp only [Fin.val_mk] at hinc
    omega
  · simp [if_neg hle]

/-- Key Case 1(ii) step: if the first strict diagonal crossing of `r` is `u+1`,
then `sumC r - 1` has a short `k`-binomial representation, so its shadow drops by 1. -/
lemma kmShadow_pred_of_crossing {k : ℕ} {r : Fin k → ℕ} (hr : StrictMono r)
    {u : ℕ} (hu : u < k) (hbelow : ∀ i (hi : i < u), r ⟨i, by omega⟩ = i)
    (hru : r ⟨u, hu⟩ = u + 1) :
    kmShadow k (sumC r) = kmShadow k (sumC r - 1) + 1 := by
  classical
  have hk : 1 ≤ k := by omega
  let r' : Fin k → ℕ := fun i => if i.1 ≤ u then i.1 else r i
  have hr'_mono : StrictMono r' := by
    intro i j hij
    have hijv : i.1 < j.1 := Fin.lt_def.mp hij
    unfold r'
    by_cases hi : i.1 ≤ u
    · by_cases hj : j.1 ≤ u
      · rw [if_pos hi, if_pos hj]; exact hijv
      · rw [if_pos hi, if_neg hj]
        have hlt : (⟨u, hu⟩ : Fin k) < j := by rw [Fin.lt_def]; simp; omega
        have hru_lt : u + 1 ≤ r j := by
          have hlt' := hr hlt
          rw [hru] at hlt'
          omega
        omega
    · have hj : ¬ j.1 ≤ u := by omega
      rw [if_neg hi, if_neg hj]
      exact hr hij
  have hr'_zero : r' ⟨0, by omega⟩ = 0 := by
    simp [r']
  have hfirst : (∑ i ∈ Finset.range (u + 1),
      Nat.choose (tupleFun r i) (i + 1)) = 1 := by
    have hsplit := Finset.sum_range_succ (fun i => Nat.choose (tupleFun r i) (i + 1)) u
    rw [hsplit]
    have hzero : (∑ i ∈ Finset.range u,
        Nat.choose (tupleFun r i) (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiu : i < u := Finset.mem_range.mp hi
      have hik : i < k := by omega
      rw [tupleFun_of_lt r hik, hbelow i hiu]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)
    rw [hzero, zero_add]
    have huk : u < k := hu
    rw [tupleFun_of_lt r huk]
    change Nat.choose (r ⟨u, hu⟩) (u + 1) = 1
    rw [hru]
    exact Nat.choose_self (u + 1)
  have hsumC_r' : sumC r' = sumC r - 1 := by
    rw [sumC_eq_range r']
    rw [sum_range_split (show u + 1 ≤ k by omega)
      (fun i => Nat.choose (tupleFun r' i) (i + 1))]
    rw [sumC_eq_range r]
    rw [sum_range_split (show u + 1 ≤ k by omega)
      (fun i => Nat.choose (tupleFun r i) (i + 1))]
    have hfirst' : (∑ i ∈ Finset.range (u + 1),
        Nat.choose (tupleFun r' i) (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiu : i ≤ u := by have := Finset.mem_range.mp hi; omega
      have hik : i < k := by omega
      rw [tupleFun_of_lt r' hik]
      have hri : r' ⟨i, hik⟩ = i := by
        unfold r'; rw [if_pos hiu]
      rw [hri]
      exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)
    have hsecond' : (∑ j ∈ Finset.range (k - (u + 1)),
        Nat.choose (tupleFun r' (u + 1 + j)) (u + 1 + j + 1))
        = ∑ j ∈ Finset.range (k - (u + 1)),
            Nat.choose (tupleFun r (u + 1 + j)) (u + 1 + j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : u + 1 + j < k := by
        have := Finset.mem_range.mp hj; omega
      rw [tupleFun_of_lt r' hjk, tupleFun_of_lt r hjk]
      have hnot : ¬ u + 1 + j ≤ u := by omega
      unfold r'
      rw [if_neg hnot]
    rw [hfirst', hsecond', hfirst]
    omega
  have hrep' : IsBinomRep k (sumC r - 1) r' := ⟨hr'_mono, hsumC_r'⟩
  have hbinom0 : binomRep k (sumC r - 1) ⟨0, by omega⟩ = 0 := by
    have heq := (eq_binomRep_iff hk r').mpr hrep'
    rw [← heq]
    exact hr'_zero
  have hpos : 1 ≤ sumC r := by
    rw [sumC_eq_range r]
    rw [sum_range_split (show u + 1 ≤ k by omega)
      (fun i => Nat.choose (tupleFun r i) (i + 1))]
    omega
  have hshort := (kmShadow_short_iff k hk (sumC r - 1)).mpr hbinom0
  have hpred : sumC r - 1 + 1 = sumC r := by omega
  rw [hpred] at hshort
  exact hshort


/-- alpha = sumC (alphaRep A q) is strictly smaller than sumExt A when `A 0` exists. -/
lemma sumC_alphaRep_lt_sumExt {k : ℕ} {A q : Fin (k + 1) → ℕ} :
    sumC (alphaRep A q) + 1 ≤ sumExt A := by
  have hle : sumC (alphaRep A q) ≤ sumC (fun i : Fin k => A i.succ) := by
    apply sumC_le_sumC
    intro i
    exact min_le_left _ _
  have hsum := sumExt_eq_one_add_sumC A
  omega


/-- `kmShadow 0 n = 0`. -/
@[simp] lemma kmShadow_zero_param (n : ℕ) : kmShadow 0 n = 0 := by
  simp [kmShadow]

/-- `kmShadow 1 n` is `0` at `n = 0` and `1` otherwise. -/
lemma kmShadow_one_eq (n : ℕ) : kmShadow 1 n = if n = 0 then 0 else 1 := by
  classical
  have hrep : IsBinomRep 1 n (binomRep 1 n) := isBinomRep_binomRep 1 (by omega) n
  have hsum : binomRep 1 n 0 = n := by
    have h := hrep.2
    rw [Fin.sum_univ_one] at h
    simpa using h
  rw [kmShadow_eq_sum _ hrep, Fin.sum_univ_one]
  simp only [Fin.val_zero]
  rw [hsum]
  unfold shadowTerm
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, if_neg hn]
    simp

lemma kmShadow_one_pos {n : ℕ} (hn : 0 < n) : kmShadow 1 n = 1 := by
  rw [kmShadow_one_eq, if_neg (by omega)]

/-- There is a strict diagonal crossing if `sumC r > 0`. -/
lemma exists_gt_diag_of_pos {K : ℕ} {r : Fin K → ℕ} (hr : StrictMono r)
    (hpos : 0 < sumC r) :
    ∃ j, ∃ hj : j < K, j < r ⟨j, hj⟩ := by
  by_contra h
  push Not at h
  have heq : ∀ i : Fin K, r i = i.1 := by
    intro i
    have hle : r i ≤ i.1 := by
      have := h i.1 i.isLt
      omega
    exact le_antisymm hle (le_of_strictMono_fin hr i)
  have hzero : sumC r = 0 := by
    rw [sumC_eq_range]
    apply Finset.sum_eq_zero
    intro i _
    have hik : i < K := Finset.mem_range.mp (by assumption)
    rw [tupleFun_of_lt r hik]
    rw [show r ⟨i, hik⟩ = i from heq ⟨i, hik⟩]
    exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)
  omega


/-- Decomposition of `kmShadow` at the top binomial coefficient, for a canonical rep. -/
lemma kmShadow_decomp_rep {K n : ℕ} {r : Fin (K + 1) → ℕ}
    (hr : IsBinomRep (K + 1) n r) :
    kmShadow (K + 1) n = kmShadow K (sumC (Fin.init r)) + shadowTerm (r (Fin.last K)) K := by
  have h := kmShadow_decomp hr.1
  have h2 : sumC r = n := hr.2
  rwa [h2] at h

/-- `a - C(top,k+1)` is the sum of the initial tuple. -/
lemma sumC_init_eq {K n : ℕ} {r : Fin (K + 1) → ℕ} (hr : IsBinomRep (K + 1) n r) :
    sumC (Fin.init r) = n - Nat.choose (r (Fin.last K)) (K + 1) := by
  have h := sumC_eq_init_add r
  have h2 : sumC r = n := hr.2
  rw [h2] at h
  omega

end NumericalSemigroup.Macaulay



