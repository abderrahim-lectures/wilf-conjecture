import NumericalSemigroup.MacaulayReal.ShadowExt

/-!
# Theorem 1 of Ábrego–Fernández-Merchant–Llano

For all `K ≥ 0`, `n ≥ a ≥ 0` with `a < kmShadow (K+1) n`:
`kmShadow (K+1) n ≤ kmShadow K a + kmShadow (K+1) (n - a)`.
-/

namespace NumericalSemigroup.Macaulay

open Nat Finset

theorem kmShadow_add_ge_aux (K : ℕ) :
    ∀ (n a : ℕ), a ≤ n → a < kmShadow (K + 1) n →
      kmShadow (K + 1) n ≤ kmShadow K a + kmShadow (K + 1) (n - a) := by
  induction K using Nat.strong_induction_on with
  | ind K ihK =>
    cases K with
    | zero =>
      intro n a han ha
      have hn : 1 ≤ n := by
        by_contra h
        have hn0 : n = 0 := by omega
        subst hn0
        rw [kmShadow_zero 1 (by omega)] at ha
        omega
      have h1 : kmShadow 1 n = 1 := kmShadow_one_pos (by omega)
      rw [h1] at ha
      have ha0 : a = 0 := by omega
      subst ha0
      simp [kmShadow_zero_param, h1]
    | succ k =>
      change ∀ (n a : ℕ), a ≤ n → a < kmShadow (k + 2) n →
        kmShadow (k + 2) n ≤ kmShadow (k + 1) a + kmShadow (k + 2) (n - a)
      intro n a
      revert n
      refine Nat.strong_induction_on a ?_
      intro a ih n han ha
      have hcases : a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
      rcases hcases with rfl | rfl | ha2
      · -- a = 0
        simp [kmShadow_zero_param]
      · -- a = 1
        have h1 : kmShadow (k + 1) 1 = 1 := kmShadow_one (k + 1) (by omega)
        rw [h1]
        have hn1 : 1 ≤ n := han
        have hsucc := kmShadow_succ_le (k + 2) (by omega) (n - 1)
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub] at hsucc
        omega
      · -- a ≥ 2
        set b := n - a with hbdef
        have hb : a + b = n := by omega
        let r := binomRep (k + 1) a
        let q := binomRep (k + 2) b
        let s := binomRep (k + 2) n
        have hrep_r : IsBinomRep (k + 1) a r := isBinomRep_binomRep _ (by omega) a
        have hrep_q : IsBinomRep (k + 2) b q := isBinomRep_binomRep _ (by omega) b
        have hrep_s : IsBinomRep (k + 2) n s := isBinomRep_binomRep _ (by omega) n
        have hsumr : sumC r = a := hrep_r.2
        have hsumq : sumC q = b := hrep_q.2
        have hsums : sumC s = n := hrep_s.2
        obtain ⟨htop1_raw, htop2_raw⟩ := top_lt_of_lt_kmShadow (k' := k) (by omega : a ≤ n) ha
        have htop1 : r (Fin.last k) < s (Fin.last (k + 1)) := by
          simpa [r, s] using htop1_raw
        have htop2 : s (Fin.last (k + 1)) ≤ q (Fin.last (k + 1)) + 1 := by
          simpa [q, s, hbdef] using htop2_raw
        by_cases hcase : r (Fin.last k) < q (Fin.last (k + 1))
        · -- Case 1
          have hsumC_pos : 0 < sumC r := by
            rw [hsumr]; omega
          obtain ⟨j, hjlt, hjgt⟩ := exists_gt_diag_of_pos hrep_r.1 hsumC_pos
          let u := firstGtDiag r
          have hu_spec := firstGtDiag_spec (s := r) ⟨j, hjlt, hjgt⟩
          have hu_lt : u < k + 1 := hu_spec.1
          have hu_gt : u < r ⟨u, hu_lt⟩ := hu_spec.2
          have hbelow : ∀ i (hi : i < u), r ⟨i, by omega⟩ = i := fun i hi =>
            eval_eq_of_lt_firstGtDiag hrep_r.1 hi (by omega)
          by_cases hru : r ⟨u, hu_lt⟩ = u + 1
          · -- Case 1(ii)
            have hpred := kmShadow_pred_of_crossing hrep_r.1 hu_lt hbelow hru
            rw [hsumr] at hpred
            have ham1_lt : a - 1 < a := by omega
            have ham1_le : a - 1 ≤ n := by omega
            have ham1_ha : a - 1 < kmShadow (k + 2) n := by omega
            have hIH := ih (a - 1) ham1_lt n ham1_le ham1_ha
            have hnsub : n - (a - 1) = b + 1 := by omega
            rw [hnsub] at hIH
            have hsucc := kmShadow_succ_le (k + 2) (by omega) b
            omega
          · -- Case 1(i)
            have hext : u + 2 ≤ r ⟨u, hu_lt⟩ := by omega
            let A := extTuple r hu_lt
            have hA : StrictMono A := extTuple_strictMono hrep_r.1 hu_lt hext
            have hsumA : sumExt A = a := by
              have h := sumExt_extTuple hrep_r.1 hu_lt hbelow hext
              rw [hsumr] at h
              exact h
            have hlast : A (Fin.last (k + 1)) < q (Fin.last (k + 1)) := by
              have hle := extTuple_last_le hrep_r.1 hu_lt hext
              have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
                ext; simp [Fin.val_last]
              rw [hidx] at hle
              have hAle : A (Fin.last (k + 1)) ≤ r (Fin.last k) := by
                simpa [A] using hle
              omega
            let α := sumC (alphaRep A q)
            let β := sumExt (betaExt A q)
            have hsum_beta : β + α = a + b := by
              have h := sumExt_betaExt A q
              rw [hsumA, hsumq] at h
              exact h
            have hαβ : α + β = n := by omega
            have hαlt : α < a := by
              have h := sumC_alphaRep_lt_sumExt (k := k + 1) (A := A) (q := q)
              rw [hsumA] at h
              omega
            have hF : kmShadow (k + 1) α + kmShadow (k + 2) β =
                kmShadow (k + 1) a + kmShadow (k + 2) b := by
              have h := kmShadow_alpha_beta (K := k + 1) hA hrep_q.1 hlast
              rw [hsumA] at h
              have hqeq : kmShadow (k + 2) (sumC q) = kmShadow (k + 2) b := by
                have h1 : IsBinomRep (k + 2) (sumC q) q := ⟨hrep_q.1, rfl⟩
                have h2 := kmShadow_eq_sum q h1
                have h3 := kmShadow_eq_sum q hrep_q
                exact h2.trans h3.symm
              rw [hqeq] at h
              simpa [α, β] using h
            have hαle : α ≤ n := by omega
            have hαha : α < kmShadow (k + 2) n := by omega
            have hIH := ih α hαlt n hαle hαha
            have hnα : n - α = β := by omega
            rw [hnα] at hIH
            rw [hF] at hIH
            exact hIH
        · -- Case 2
          have hle : q (Fin.last (k + 1)) ≤ r (Fin.last k) := Nat.le_of_not_lt hcase
          set t := s (Fin.last (k + 1)) with htdef
          have ht_eq_r : t = r (Fin.last k) + 1 := by omega
          have hr_eq : r (Fin.last k) = t - 1 := by omega
          have hq_eq : q (Fin.last (k + 1)) = t - 1 := by omega
          have ht_pos : 1 ≤ t := by omega
          -- decomp identities
          have hdec_r := kmShadow_decomp_rep hrep_r
          have hdec_q := kmShadow_decomp_rep hrep_q
          have hdec_s := kmShadow_decomp_rep hrep_s
          have hdec_q2 : kmShadow (k + 2) b =
              kmShadow (k + 1) (sumC (Fin.init q)) + shadowTerm (q (Fin.last (k + 1))) (k + 1) :=
            hdec_q
          have hdec_s2 : kmShadow (k + 2) n =
              kmShadow (k + 1) (sumC (Fin.init s)) + shadowTerm (s (Fin.last (k + 1))) (k + 1) :=
            hdec_s
          rw [hr_eq] at hdec_r
          rw [hq_eq] at hdec_q2
          rw [← htdef] at hdec_s2
          -- initial sums
          have hinit_r := sumC_init_eq hrep_r
          have hinit_q := sumC_init_eq hrep_q
          have hinit_s := sumC_init_eq hrep_s
          rw [hr_eq] at hinit_r
          rw [hq_eq] at hinit_q
          rw [← htdef] at hinit_s
          -- Pascal
          have hpascal : Nat.choose t (k + 2) =
              Nat.choose (t - 1) (k + 1) + Nat.choose (t - 1) (k + 2) := by
            have h := Nat.choose_succ_succ (t - 1) (k + 1)
            have ht' : t - 1 + 1 = t := by omega
            simp only [Nat.succ_eq_add_one] at h
            rw [ht'] at h
            simpa [Nat.add_assoc] using h
          -- sums at initial tuples
          have hinit_r' := sumC_init_eq hrep_r
          have hinit_q' := sumC_init_eq hrep_q
          have hinit_s' := sumC_init_eq hrep_s
          rw [hr_eq] at hinit_r'
          rw [hq_eq] at hinit_q'
          rw [← htdef] at hinit_s'
          -- a = C + a'
          have ha' : a = sumC (Fin.init r) + Nat.choose (t - 1) (k + 1) := by
            have h := sumC_eq_init_add r
            rw [hsumr, hr_eq] at h
            omega
          have hb' : b = sumC (Fin.init q) + Nat.choose (t - 1) (k + 2) := by
            have h := sumC_eq_init_add q
            rw [hsumq, hq_eq] at h
            omega
          have hn' : n = sumC (Fin.init s) + Nat.choose t (k + 2) := by
            have h := sumC_eq_init_add s
            rw [hsums] at h
            rw [← htdef] at h
            omega
          have habn' : sumC (Fin.init r) + sumC (Fin.init q) = sumC (Fin.init s) := by
            omega
          -- a' < kmShadow (k+1) (sumC init s)
          have ha'lt : sumC (Fin.init r) < kmShadow (k + 1) (sumC (Fin.init s)) := by
            -- rewrite kmShadow (k+2) n
            have hkm_n : kmShadow (k + 2) n =
                kmShadow (k + 1) (sumC (Fin.init s)) + shadowTerm t (k + 1) := by
              rw [hdec_s2]
            have hshadow : shadowTerm t (k + 1) = Nat.choose (t - 1) (k + 1) := by
              unfold shadowTerm
              rw [if_neg (by omega : t ≠ 0)]
            rw [hkm_n, hshadow] at ha
            omega
          -- IH and arithmetic
          have hIH := ihK k (by omega) (sumC (Fin.init s)) (sumC (Fin.init r))
            (by omega) ha'lt
          have hsub' : sumC (Fin.init s) - sumC (Fin.init r) = sumC (Fin.init q) := by
            omega
          rw [hsub'] at hIH
          have hps := shadowTerm_pred_succ t ht_pos k
          -- finish
          omega

end NumericalSemigroup.Macaulay
