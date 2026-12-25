import NumericalSemigroup.M4Align2

/-!
# Algebra for the support-branch leaf objective
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-! ## Casting `betaZObj` to a sum over support pairs -/

lemma nat_one_sub_cast (k : Nat) (h : k = 0 ∨ k = 1) :
    ((1 - k : Nat) : ℚ) = 1 - (k : ℚ) := by
  rcases h with rfl | rfl <;> norm_num

lemma betaZObj_eq_sum_fin (n : Nat) (fixed : List (Nat × Nat))
    (hvals : FixedSpec fixed) :
    ∀ (ps : List (Nat × Nat)) (bs zs : List Nat) (k0 : Nat),
      bs.length = ps.length → zs.length = ps.length →
      (GeneralProfilesQ7Small.betaZObj n fixed k0 ps bs zs : ℚ) =
        ∑ i : Fin ps.length,
          ((((GeneralProfilesQ7Small.binom (n + (ps[i.val]'i.isLt).1 - 2)
                (ps[i.val]'i.isLt).1 : Nat)) : ℚ) *
              (bs.getD i.val 0 : ℚ) *
              ((GeneralProfilesQ7Small.fixedVal fixed (k0 + i.val) : Nat) : ℚ) +
            (zs.getD i.val 0 : ℚ) *
              (1 - ((GeneralProfilesQ7Small.fixedVal fixed (k0 + i.val) : Nat) : ℚ))) := by
  intro ps
  induction ps with
  | nil =>
      intro bs zs k0 hbs hzs
      have hb : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbs)
      have hz : zs = [] := List.eq_nil_of_length_eq_zero (by simpa using hzs)
      subst hb
      subst hz
      simp [GeneralProfilesQ7Small.betaZObj]
  | cons p ps' ih =>
      intro bs zs k0 hbs hzs
      cases bs with
      | nil => simp at hbs
      | cons b bs' =>
          cases zs with
          | nil => simp at hzs
          | cons z zs' =>
              have hbs' : bs'.length = ps'.length := by simpa using hbs
              have hzs' : zs'.length = ps'.length := by simpa using hzs
              have hrec := ih bs' zs' (k0 + 1) hbs' hzs'
              simp only [List.length_cons]
              rw [Fin.sum_univ_succ]
              simp only [GeneralProfilesQ7Small.betaZObj]
              simp only [Nat.cast_add, Nat.cast_mul,
                nat_one_sub_cast (GeneralProfilesQ7Small.fixedVal fixed k0)
                  (fixedVal_mem_01 hvals k0)]
              rw [hrec]
              simp [Fin.val_zero, List.getD_cons_zero, List.getElem_cons_zero]
              apply Finset.sum_congr rfl
              intro i _
              trace_state
              simp only [Fin.val_succ, List.getD_cons_succ, List.getElem_cons_succ]
              have hk : k0 + (i.val + 1) = k0 + 1 + i.val := by omega
              rw [hk]

/-! ## Summing fixed support values against `pairOccSum` -/

/-- The checker's fixed-support contribution attached to stratum index `i`. -/
def stratumFixedVal (fixed : List (Nat × Nat)) (strata : List Stratum) (i : Nat) : Nat :=
  let s := getStratumD strata i
  if 2 ≤ s.ar then GeneralProfilesQ7Small.fixedVal fixed s.apid else 0

lemma sum_fin_stratum_indicator {p : List Nat} {c : Cell}
    {fixed : List (Nat × Nat)} (hvals : FixedSpec fixed)
    (strata : List Stratum) (i : Nat)
    (hapid : 2 ≤ (getStratumD strata i).ar → (getStratumD strata i).apid < numPairs p c) :
    (∑ k : Fin (numPairs p c),
      fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
        ((if 2 ≤ (getStratumD strata i).ar ∧
            (getStratumD strata i).apid = k.val then (1 : ℚ) else 0))) =
      (stratumFixedVal fixed strata i : ℚ) := by
  unfold stratumFixedVal
  dsimp only
  by_cases h2 : 2 ≤ (getStratumD strata i).ar
  · rw [if_pos h2]
    let k0 : Fin (numPairs p c) := ⟨(getStratumD strata i).apid, hapid h2⟩
    rw [Finset.sum_eq_single k0]
    · have hcond : (2 ≤ (getStratumD strata i).ar ∧
          (getStratumD strata i).apid = k0.val) = True := by
        simp [k0, h2]
      simp only [hcond, if_true, mul_one]
      simpa [k0] using fixedVal_fixedOf hvals k0
    · intro k _ hne
      have hne' : ¬ (2 ≤ (getStratumD strata i).ar ∧
          (getStratumD strata i).apid = k.val) := by
        intro hh
        apply hne
        apply Fin.ext
        have h1 : k.val = (getStratumD strata i).apid := hh.2.symm
        have hk0 : k0.val = (getStratumD strata i).apid := rfl
        exact h1.trans hk0.symm
      rw [if_neg hne']
      simp
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [if_neg h2]
    apply Finset.sum_eq_zero
    intro k _
    simp [h2]

lemma nat_ite_bool_cast (P : Prop) [Decidable P] (b : Bool) (hiff : b = true ↔ P) :
    ((if b then (1 : Nat) else 0 : Nat) : ℚ) = (if P then (1 : ℚ) else 0) := by
  by_cases h : P
  · have hb : b = true := hiff.mpr h
    simp [h, hb]
  · have hb : b = false := by
      cases hbval : b with
      | false => rfl
      | true => exact absurd (hiff.mp hbval) h
    simp [h, hb]

lemma pairOccSum_single_cast (strata : List Stratum) (ia ib N : Nat) (k : Nat) :
    ((GeneralProfilesQ7Small.pairOccSum strata [(ia, ib, N)] k : Nat) : ℚ) =
      (N : ℚ) *
        (((if 2 ≤ (getStratumD strata ia).ar ∧
            (getStratumD strata ia).apid = k then (1 : ℚ) else 0) +
          (if 2 ≤ (getStratumD strata ib).ar ∧
            (getStratumD strata ib).apid = k then (1 : ℚ) else 0))) := by
  unfold GeneralProfilesQ7Small.pairOccSum
  simp only [GeneralProfilesQ7Small.pairOccSum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_zero, add_zero]
  have hA := nat_ite_bool_cast (2 ≤ (getStratumD strata ia).ar ∧
      (getStratumD strata ia).apid = k)
    (decide (2 ≤ (getStratumD strata ia).ar) &&
      ((getStratumD strata ia).apid == k)) (by
        rw [Bool.and_eq_true]
        constructor
        · intro hh
          exact ⟨of_decide_eq_true hh.1, Nat.beq_eq.mp hh.2⟩
        · intro hh
          exact ⟨decide_eq_true hh.1, Nat.beq_eq.mpr hh.2⟩)
  have hB := nat_ite_bool_cast (2 ≤ (getStratumD strata ib).ar ∧
      (getStratumD strata ib).apid = k)
    (decide (2 ≤ (getStratumD strata ib).ar) &&
      ((getStratumD strata ib).apid == k)) (by
        rw [Bool.and_eq_true]
        constructor
        · intro hh
          exact ⟨of_decide_eq_true hh.1, Nat.beq_eq.mp hh.2⟩
        · intro hh
          exact ⟨decide_eq_true hh.1, Nat.beq_eq.mpr hh.2⟩)
  rw [hA, hB]
  ring_nf

lemma sum_fin_pairOcc_single {p : List Nat} {c : Cell}
    {fixed : List (Nat × Nat)} (hvals : FixedSpec fixed)
    (strata : List Stratum) (e : Nat × Nat × Nat)
    (hapida : 2 ≤ (getStratumD strata e.1).ar →
      (getStratumD strata e.1).apid < numPairs p c)
    (hapidb : 2 ≤ (getStratumD strata e.2.1).ar →
      (getStratumD strata e.2.1).apid < numPairs p c) :
    (∑ k : Fin (numPairs p c),
      fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
        ((GeneralProfilesQ7Small.pairOccSum strata [e] k.val : Nat) : ℚ)) =
      (e.2.2 : ℚ) * ((stratumFixedVal fixed strata e.1 : ℚ) +
        (stratumFixedVal fixed strata e.2.1 : ℚ)) := by
  rcases e with ⟨ia, ib, N⟩
  calc
    (∑ k : Fin (numPairs p c),
      fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
        ((GeneralProfilesQ7Small.pairOccSum strata [(ia, ib, N)] k.val : Nat) : ℚ))
        = ∑ k : Fin (numPairs p c),
            (N : ℚ) * (fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
              (((if 2 ≤ (getStratumD strata ia).ar ∧
                  (getStratumD strata ia).apid = k.val then (1 : ℚ) else 0) +
               (if 2 ≤ (getStratumD strata ib).ar ∧
                  (getStratumD strata ib).apid = k.val then (1 : ℚ) else 0)))) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [pairOccSum_single_cast strata ia ib N k.val]
          ring
    _ = (N : ℚ) * ∑ k : Fin (numPairs p c),
            (fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
              ((if 2 ≤ (getStratumD strata ia).ar ∧
                  (getStratumD strata ia).apid = k.val then (1 : ℚ) else 0) +
               (fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
                  (if 2 ≤ (getStratumD strata ib).ar ∧
                    (getStratumD strata ib).apid = k.val then (1 : ℚ) else 0)))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = (N : ℚ) * ((stratumFixedVal fixed strata ia : ℚ) +
          (stratumFixedVal fixed strata ib : ℚ)) := by
          congr 1
          rw [Finset.sum_add_distrib]
          congr 1
          · exact sum_fin_stratum_indicator (p:=p) (c:=c) hvals strata ia hapida
          · exact sum_fin_stratum_indicator (p:=p) (c:=c) hvals strata ib hapidb

lemma sum_fixedVal_pairOcc {p : List Nat} {c : Cell}
    {fixed : List (Nat × Nat)} (hvals : FixedSpec fixed)
    (strata : List Stratum) :
    ∀ (pw : List (Nat × Nat × Nat)),
      (∀ e ∈ pw, e.1 < strata.length ∧ e.2.1 < strata.length) →
      (∀ i, i < strata.length →
         (2 ≤ (getStratumD strata i).ar → (getStratumD strata i).apid < numPairs p c)) →
      (∑ k : Fin (numPairs p c),
        fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
          ((GeneralProfilesQ7Small.pairOccSum strata pw k.val : Nat) : ℚ)) =
        (pw.map (fun e =>
          (e.2.2 : ℚ) * ((stratumFixedVal fixed strata e.1 : ℚ) +
            (stratumFixedVal fixed strata e.2.1 : ℚ)))).sum := by
  intro pw
  induction pw with
  | nil =>
      intro _ _
      simp [GeneralProfilesQ7Small.pairOccSum]
  | cons e rest ih =>
      intro hbounds hapid
      rcases e with ⟨ia, ib, N⟩
      have hb_e : ia < strata.length ∧ ib < strata.length := hbounds (ia, ib, N) (by simp)
      have hb_rest : ∀ x ∈ rest, x.1 < strata.length ∧ x.2.1 < strata.length := by
        intro x hx; exact hbounds x (by simp [hx])
      have hrec := ih hb_rest hapid
      have hsingle := sum_fin_pairOcc_single (p:=p) (c:=c) hvals strata
        (ia, ib, N) (hapid ia hb_e.1) (hapid ib hb_e.2)
      have hsum : ∀ k : Fin (numPairs p c),
          ((GeneralProfilesQ7Small.pairOccSum strata ((ia, ib, N) :: rest) k.val : Nat) : ℚ) =
            ((GeneralProfilesQ7Small.pairOccSum strata [(ia, ib, N)] k.val : Nat) : ℚ) +
              ((GeneralProfilesQ7Small.pairOccSum strata rest k.val : Nat) : ℚ) := by
        intro k
        simp only [GeneralProfilesQ7Small.pairOccSum, Nat.cast_add]
      calc
        (∑ k : Fin (numPairs p c),
          fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
            ((GeneralProfilesQ7Small.pairOccSum strata ((ia, ib, N) :: rest) k.val : Nat) : ℚ))
            = (∑ k : Fin (numPairs p c),
                fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
                  ((GeneralProfilesQ7Small.pairOccSum strata [(ia, ib, N)] k.val : Nat) : ℚ)) +
              (∑ k : Fin (numPairs p c),
                fixedVal (fixedOf (p:=p) (c:=c) fixed) k *
                  ((GeneralProfilesQ7Small.pairOccSum strata rest k.val : Nat) : ℚ)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro k _
                rw [hsum k]
                ring
        _ = (N : ℚ) * ((stratumFixedVal fixed strata ia : ℚ) +
              (stratumFixedVal fixed strata ib : ℚ)) +
              (rest.map (fun e =>
                (e.2.2 : ℚ) * ((stratumFixedVal fixed strata e.1 : ℚ) +
                  (stratumFixedVal fixed strata e.2.1 : ℚ)))).sum := by
                rw [hsingle, hrec]
        _ = (((ia, ib, N) :: rest).map (fun e =>
                (e.2.2 : ℚ) * ((stratumFixedVal fixed strata e.1 : ℚ) +
                  (stratumFixedVal fixed strata e.2.1 : ℚ)))).sum := by
                simp only [List.map_cons, List.sum_cons]

end

end Q7Small
end GeneralProfilesD7
