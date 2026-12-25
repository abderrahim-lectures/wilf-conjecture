import NumericalSemigroup.M3PairAlign

/-!
# Helpers for translating checker certificates to semantic dual vectors
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-! ## Numeric agreement of profile data -/

lemma nOf_cons5 (p1 p2 p3 p4 p5 : Nat) :
    nOf [p1,p2,p3,p4,p5] = p1 + p2 + p3 + p4 + p5 := by
  simp [nOf]

lemma nOf5_eq_nOf_cons5 (p1 p2 p3 p4 p5 : Nat) :
    GeneralProfilesQ7Small.nOf5 p1 p2 p3 p4 p5 =
      nOf [p1,p2,p3,p4,p5] := by
  simp [nOf5, nOf]

lemma LpFun_cons5 (p1 p2 p3 p4 p5 : Nat) :
    LpFun [p1,p2,p3,p4,p5] = GeneralProfilesQ7Small.Lp5 p1 p2 p3 p4 p5 := by
  unfold LpFun GeneralProfilesQ7Small.Lp5
  simp [List.range_succ]

lemma H1_cons5_eq (p1 p2 p3 p4 p5 w : Nat) (hp1 : 1 ≤ p1)
    (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    H1 [p1,p2,p3,p4,p5] w =
      GeneralProfilesQ7Small.H1 p1 p2 p3 p4 p5 w := by
  unfold H1
  interval_cases w <;>
    simp [bCount, GeneralProfilesQ7Small.H1, List.range_succ] <;> omega

lemma Kfun_eq_checker (n : Nat) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    Kfun n = (GeneralProfilesQ7Small.Kfun n : Int) := by
  interval_cases n <;> decide

lemma Kfun_cons5_eq (p1 p2 p3 p4 p5 : Nat)
    (hn3 : 3 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5) :
    Kfun (nOf [p1,p2,p3,p4,p5]) =
      (GeneralProfilesQ7Small.Kfun (nOf5 p1 p2 p3 p4 p5) : Int) := by
  rw [nOf_cons5]
  simp only [nOf5]
  exact Kfun_eq_checker (p1 + p2 + p3 + p4 + p5) hn3 hn5

lemma Mbig_eq_checker (n : Nat) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    Mbig n = GeneralProfilesQ7Small.sumBr n + n + 9 := by
  interval_cases n <;> decide

lemma Mbig_cons5_eq (p1 p2 p3 p4 p5 : Nat)
    (hn1 : 1 ≤ p1 + p2 + p3 + p4 + p5)
    (hn5 : p1 + p2 + p3 + p4 + p5 ≤ 5) :
    Mbig (nOf [p1,p2,p3,p4,p5]) =
      GeneralProfilesQ7Small.sumBr (nOf5 p1 p2 p3 p4 p5) +
        nOf5 p1 p2 p3 p4 p5 + 9 := by
  rw [nOf_cons5]
  simp only [nOf5]
  exact Mbig_eq_checker (p1 + p2 + p3 + p4 + p5) hn1 hn5

/-! ## Sparse `h`-group weights -/

def hWeightList (l : List (Nat × Nat)) (w : Nat) : Nat :=
  ((l.filter (fun q => q.1 == w)).map (fun q => q.2)).sum

def hWeight (hW : List (List (Nat × Nat))) (grp w : Nat) : Nat :=
  hWeightList (hW.getD grp []) w

lemma hWeightList_cons (q : Nat × Nat) (rest : List (Nat × Nat)) (w : Nat) :
    hWeightList (q :: rest) w =
      (if q.1 = w then q.2 else 0) + hWeightList rest w := by
  unfold hWeightList
  by_cases h : q.1 = w
  · simp [h]
  · have hb : (q.1 == w) = false := by
      simp [Nat.beq_eq]
      exact h
    simp [h, hb]

lemma validHGroup_mem {l : List (Nat × Nat)} (hv : validHGroup l = true) :
    ∀ q ∈ l, 1 ≤ q.1 ∧ q.1 ≤ 6 := by
  induction l with
  | nil => intro q hq; cases hq
  | cons q rest ih =>
      simp only [validHGroup, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨h1, h2⟩, hrest⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact ih hrest x hx'

lemma validHList_mem {hW : List (List (Nat × Nat))}
    (hv : validHList hW = true) : ∀ g ∈ hW, validHGroup g = true := by
  induction hW with
  | nil => intro g hg; cases hg
  | cons g rest ih =>
      simp only [validHList, Bool.and_eq_true] at hv
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv.1
      · exact ih hv.2 x hx'

lemma validHList_getD {hW : List (List (Nat × Nat))}
    (hv : validHList hW = true) {g : Nat} (hg : g < hW.length) :
    validHGroup (hW.getD g []) = true := by
  have hget : hW.getD g [] = hW[g] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    rfl
  rw [hget]
  exact validHList_mem hv _ (List.getElem_mem hg)

lemma sum_fin6_hWeightList (l : List (Nat × Nat)) (hv : validHGroup l = true)
    (f : Nat → ℚ) :
    (∑ wi : Fin 6, (hWeightList l (wi.val + 1) : ℚ) * f (wi.val + 1)) =
      (l.map (fun q => (q.2 : ℚ) * f q.1)).sum := by
  induction l with
  | nil =>
      simp [hWeightList]
  | cons q rest ih =>
      simp only [validHGroup, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hq1, hq6⟩, hrest⟩
      have ih' := ih hrest
      have hcast : ∀ w : Nat, (hWeightList (q :: rest) w : ℚ) =
          ((if q.1 = w then q.2 else 0 : Nat) : ℚ) + (hWeightList rest w : ℚ) := by
        intro w
        rw [hWeightList_cons]
        push_cast
        rfl
      calc
        (∑ wi : Fin 6, (hWeightList (q :: rest) (wi.val + 1) : ℚ) * f (wi.val + 1))
            = (∑ wi : Fin 6, ((if q.1 = wi.val + 1 then q.2 else 0 : Nat) : ℚ) *
                f (wi.val + 1)) +
              (∑ wi : Fin 6, (hWeightList rest (wi.val + 1) : ℚ) * f (wi.val + 1)) := by
              simp_rw [hcast, add_mul, Finset.sum_add_distrib]
        _ = (q.2 : ℚ) * f q.1 +
              (rest.map (fun q' => (q'.2 : ℚ) * f q'.1)).sum := by
              rw [ih']
              congr 1
              let wi0 : Fin 6 := ⟨q.1 - 1, by omega⟩
              have hwi0 : wi0.val + 1 = q.1 := by
                simp [wi0]; omega
              rw [Finset.sum_eq_single wi0]
              · simp [hwi0]
              · intro b hb hne
                have hvalne : q.1 ≠ b.val + 1 := by
                  intro heq
                  apply hne
                  apply Fin.ext
                  have : b.val = q.1 - 1 := by omega
                  exact this
                simp [hvalne]
              · intro hnot
                exact absurd (Finset.mem_univ wi0) hnot
        _ = ((q :: rest).map (fun q' => (q'.2 : ℚ) * f q'.1)).sum := by
              simp only [List.map_cons, List.sum_cons]

end

end Q7Small
end GeneralProfilesD7
