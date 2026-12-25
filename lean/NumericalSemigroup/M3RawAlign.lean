import NumericalSemigroup.M3Align
open scoped BigOperators
open GeneralProfilesD7.Q7Small
open GeneralProfilesQ7Small

namespace GeneralProfilesD7
namespace Q7Small

/-- Convert a count tuple to the sorted level multiset. -/
def tupToCu (t : Nat × Nat × Nat × Nat × Nat × Nat) : List Nat :=
  match t with
  | (_,c1,c2,c3,c4,c5) =>
    List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate c3 3 ++
    List.replicate c4 4 ++ List.replicate c5 5

def tupR (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat := t.1
def tupC1 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat := t.2.1
def tupC2 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat := t.2.2.1
def tupC3 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat := t.2.2.2.1
def tupC4 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat := t.2.2.2.2.1
def tupC5 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat := t.2.2.2.2.2

def tupSum (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  tupC1 t + 2*tupC2 t + 3*tupC3 t + 4*tupC4 t + 5*tupC5 t

def tupGood (t : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  (tupToCu t).length == tupR t &&
  (tupToCu t).sum == tupSum t &&
  (tupToCu t).count 1 == tupC1 t &&
  (tupToCu t).count 2 == tupC2 t &&
  (tupToCu t).count 3 == tupC3 t &&
  (tupToCu t).count 4 == tupC4 t &&
  (tupToCu t).count 5 == tupC5 t &&
  (tupR t ≤ 7) &&
  (tupC1 t ≤ 7) && (tupC2 t ≤ 7) && (tupC3 t ≤ 7) &&
  (tupC4 t ≤ 7) && (tupC5 t ≤ 7)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
lemma countVectors5_good : countVectors5.all tupGood = true := by decide

lemma tupGood_of_mem {t} (ht : t ∈ countVectors5) : tupGood t = true :=
  (List.all_eq_true.mp countVectors5_good) t ht

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
lemma vec_eq : (countVectors5.map tupToCu) =
    ((List.range 6).flatMap (fun i => enumCWR [1,2,3,4,5] (i+2))) := by decide

/-- One step of `rawStatesAux` as a `filterMap`. -/
def rawStep (b1 b2 b3 b4 b5 : Nat)
    (t : Nat × Nat × Nat × Nat × Nat × Nat) : Option (Nat × Nat × Nat × Nat) :=
  match t with
  | (r,c1,c2,c3,c4,c5) =>
      let cap := capFactor b1 c1 * capFactor b2 c2 * capFactor b3 c3 *
        capFactor b4 c4 * capFactor b5 c5
      if cap = 0 then none
      else some (r, c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5, c1, cap)

lemma rawStatesAux_eq_filterMap (b1 b2 b3 b4 b5 : Nat) :
    ∀ ts : List (Nat × Nat × Nat × Nat × Nat × Nat),
      rawStatesAux b1 b2 b3 b4 b5 ts =
        ts.filterMap (rawStep b1 b2 b3 b4 b5) := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      rcases t with ⟨r,c1,c2,c3,c4,c5⟩
      unfold rawStatesAux
      simp only [List.filterMap_cons, rawStep]
      by_cases h : capFactor b1 c1 * capFactor b2 c2 * capFactor b3 c3 *
          capFactor b4 c4 * capFactor b5 c5 = 0
      · simp [h, ih]
      · simp [h, ih]

lemma prod_Icc1_5 (f : Nat → Nat) :
    (∏ u ∈ Finset.Icc 1 5, f u) = f 1 * f 2 * f 3 * f 4 * f 5 := by
  have hset : (Finset.Icc 1 5 : Finset Nat) =
      insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))) := by decide
  rw [hset]
  simp [Finset.prod_insert, Nat.mul_assoc]

lemma bCount_cons5 (p1 p2 p3 p4 p5 u : Nat) (hu : 1 ≤ u) :
    bCount [p1,p2,p3,p4,p5] u =
      if u = 1 then p1 - 1 else if u = 2 then p2 else if u = 3 then p3
        else if u = 4 then p4 else if u = 5 then p5 else 0 := by
  unfold bCount
  by_cases h1 : u = 1
  · simp [h1]
  · by_cases h5 : u ≤ 5
    · interval_cases u <;> simp
    · have hu2 : u ≠ 2 := by omega
      have hu3 : u ≠ 3 := by omega
      have hu4 : u ≠ 4 := by omega
      have hu5 : u ≠ 5 := by omega
      simp [h1, h5, hu2, hu3, hu4, hu5]

def capChooseProd (p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 : Nat) : Nat :=
  Nat.choose (p1 - 1 + c1 - 1) c1 * Nat.choose (p2 + c2 - 1) c2 *
    Nat.choose (p3 + c3 - 1) c3 * Nat.choose (p4 + c4 - 1) c4 *
    Nat.choose (p5 + c5 - 1) c5

lemma capOf_cons5_counts (p1 p2 p3 p4 p5 : Nat) (cu : List Nat) :
    capOf [p1,p2,p3,p4,p5] cu =
      capChooseProd p1 p2 p3 p4 p5 (cu.count 1) (cu.count 2)
        (cu.count 3) (cu.count 4) (cu.count 5) := by
  rw [capOf_eq_prod, prod_Icc1_5]
  unfold capChooseProd
  have hb1 := bCount_cons5 p1 p2 p3 p4 p5 1 (by omega)
  have hb2 := bCount_cons5 p1 p2 p3 p4 p5 2 (by omega)
  have hb3 := bCount_cons5 p1 p2 p3 p4 p5 3 (by omega)
  have hb4 := bCount_cons5 p1 p2 p3 p4 p5 4 (by omega)
  have hb5 := bCount_cons5 p1 p2 p3 p4 p5 5 (by omega)
  simp only [hb1, hb2, hb3, hb4, hb5]
  norm_num

lemma choose_factor_ne_zero_iff (b c : Nat) :
    Nat.choose (b + c - 1) c ≠ 0 ↔ (c = 0 ∨ 0 < b) := by
  constructor
  · intro hne
    by_contra h
    push_neg at h
    obtain ⟨hc, hb⟩ := h
    have hzero : Nat.choose (b + c - 1) c = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    exact hne hzero
  · intro h
    rcases h with rfl | hb
    · simp
    · exact Nat.ne_of_gt (by
        apply Nat.choose_pos
        cases c with
        | zero => simp
        | succ c' => omega)

lemma capChooseProd_ne_zero_iff (p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 : Nat) :
    capChooseProd p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 ≠ 0 ↔
      ((c1 = 0 ∨ 0 < p1 - 1) ∧ (c2 = 0 ∨ 0 < p2) ∧ (c3 = 0 ∨ 0 < p3) ∧
       (c4 = 0 ∨ 0 < p4) ∧ (c5 = 0 ∨ 0 < p5)) := by
  unfold capChooseProd
  simp only [Nat.mul_ne_zero_iff, choose_factor_ne_zero_iff]
  tauto


lemma flatMap_eq_nil_of_forall {α β : Type} {l : List α} {F : α → List β}
    (h : ∀ a ∈ l, F a = []) : l.flatMap F = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp)]
      simp only [List.nil_append]
      exact ih (fun x hx => h x (by simp [hx]))

lemma flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma enumCWR_filter (P : Nat → Bool) :
    ∀ (levels : List Nat) (k : Nat),
      enumCWR (levels.filter P) k =
        (enumCWR levels k).filter (fun cu => List.all cu P) := by
  intro levels
  induction levels with
  | nil =>
      intro k
      cases k with
      | zero =>
          simp only [enumCWR, List.filter]
          rfl
      | succ k => simp [enumCWR]
  | cons u us ih =>
      intro k
      cases k with
      | zero =>
          simp only [enumCWR, List.filter]
          rfl
      | succ k =>
          cases hu : P u with
          | true =>
              have hfilt : (u :: us).filter P = u :: us.filter P := by simp [hu]
              rw [hfilt]
              simp only [enumCWR, List.filter_flatMap]
              apply flatMap_congr'
              intro i hi
              have harg : k + 1 - (k + 1 - i) = i := by
                have := List.mem_range.mp hi; omega
              rw [List.filter_map]
              simp only [Function.comp_def]
              have hpred : (fun rest => List.all (List.replicate (k + 1 - i) u ++ rest) P) =
                  (fun rest => List.all rest P) := by
                funext rest
                rw [List.all_append]
                simp [hu]
              rw [hpred]
              rw [← ih (k + 1 - (k + 1 - i))]
          | false =>
              have hfilt : (u :: us).filter P = us.filter P := by simp [hu]
              rw [hfilt]
              rw [enumCWR, List.filter_flatMap]
              rw [show List.range (k + 2) = List.range (k + 1) ++ [k + 1] from by
                have := List.range_succ (n := k + 1)
                simpa using this]
              rw [List.flatMap_append]
              have hnil : (List.range (k + 1)).flatMap
                  (fun i => List.filter (fun cu => List.all cu P)
                    (List.map (fun rest => List.replicate (k + 1 - i) u ++ rest)
                      (enumCWR us (k + 1 - (k + 1 - i))))) = [] := by
                apply flatMap_eq_nil_of_forall
                intro i hi
                have hi_lt : i < k + 1 := List.mem_range.mp hi
                have hcpos : 0 < k + 1 - i := by omega
                rw [List.filter_map]
                simp only [Function.comp_def]
                have hfalse : List.filter
                    (fun rest => List.all (List.replicate (k + 1 - i) u ++ rest) P)
                    (enumCWR us (k + 1 - (k + 1 - i))) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro rest hr hall
                  have hmem : u ∈ List.replicate (k + 1 - i) u ++ rest := by
                    apply List.mem_append_left
                    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
                  have := (List.all_eq_true.mp hall) u hmem
                  rw [hu] at this
                  cases this
                rw [hfalse]
                simp
              rw [hnil, List.nil_append]
              simp only [List.flatMap_cons, List.flatMap_nil]
              have hc0 : k + 1 - (k + 1) = 0 := by omega
              simp only [hc0, List.replicate_zero, List.nil_append]
              simp
              exact ih (k + 1)

def allCu : List (List Nat) :=
  (List.range 6).flatMap (fun i => enumCWR [1,2,3,4,5] (i+2))

def stepCu (p1 p2 p3 p4 p5 : Nat) (cu : List Nat) : Option (Nat × Nat × Nat × Nat) :=
  let cap := capOf [p1,p2,p3,p4,p5] cu
  if cap = 0 then none else some (cu.length, cu.sum, cu.count 1, cap)

def rawStatesCu (p1 p2 p3 p4 p5 : Nat) (cus : List (List Nat)) :
    List (Nat × Nat × Nat × Nat) :=
  cus.filterMap (stepCu p1 p2 p3 p4 p5)

lemma filterMap_congr_list {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons a t ih =>
      intro h
      simp only [List.filterMap_cons]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma rawStep_eq_stepCu (p1 p2 p3 p4 p5 : Nat)
    (t : Nat × Nat × Nat × Nat × Nat × Nat) (ht : tupGood t = true)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5) :
    rawStep (p1 - 1) p2 p3 p4 p5 t = stepCu p1 p2 p3 p4 p5 (tupToCu t) := by
  rcases t with ⟨r,c1,c2,c3,c4,c5⟩
  simp only [tupGood, tupR, tupC1, tupC2, tupC3, tupC4, tupC5, tupSum,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hsum⟩, hcnt1⟩, hcnt2⟩, hcnt3⟩, hcnt4⟩, hcnt5⟩, hr7⟩, hc17⟩, hc27⟩, hc37⟩, hc47⟩, hc57⟩
  have hc1le : c1 ≤ 7 := of_decide_eq_true hc17
  have hc2le : c2 ≤ 7 := of_decide_eq_true hc27
  have hc3le : c3 ≤ 7 := of_decide_eq_true hc37
  have hc4le : c4 ≤ 7 := of_decide_eq_true hc47
  have hc5le : c5 ≤ 7 := of_decide_eq_true hc57
  have hcf1 : capFactor (p1 - 1) c1 = Nat.choose (p1 - 1 + c1 - 1) c1 :=
    capFactor_eq_choose (p1-1) c1 h1 hc1le
  have hcf2 : capFactor p2 c2 = Nat.choose (p2 + c2 - 1) c2 :=
    capFactor_eq_choose p2 c2 h2 hc2le
  have hcf3 : capFactor p3 c3 = Nat.choose (p3 + c3 - 1) c3 :=
    capFactor_eq_choose p3 c3 h3 hc3le
  have hcf4 : capFactor p4 c4 = Nat.choose (p4 + c4 - 1) c4 :=
    capFactor_eq_choose p4 c4 h4 hc4le
  have hcf5 : capFactor p5 c5 = Nat.choose (p5 + c5 - 1) c5 :=
    capFactor_eq_choose p5 c5 h5 hc5le
  have hcap : capOf [p1,p2,p3,p4,p5] (tupToCu (r,c1,c2,c3,c4,c5)) =
      capFactor (p1 - 1) c1 * capFactor p2 c2 * capFactor p3 c3 *
        capFactor p4 c4 * capFactor p5 c5 := by
    rw [capOf_cons5_counts, hcnt1, hcnt2, hcnt3, hcnt4, hcnt5]
    unfold capChooseProd
    rw [← hcf1, ← hcf2, ← hcf3, ← hcf4, ← hcf5]
  have hcap' : capOf [p1,p2,p3,p4,p5]
      (List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate c3 3 ++
        List.replicate c4 4 ++ List.replicate c5 5) =
      capFactor (p1 - 1) c1 * capFactor p2 c2 * capFactor p3 c3 *
        capFactor p4 c4 * capFactor p5 c5 := by
    simpa [tupToCu] using hcap
  have hlen : (tupToCu (r,c1,c2,c3,c4,c5)).length = r := hcl
  have hsum' : (tupToCu (r,c1,c2,c3,c4,c5)).sum =
      c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 := hsum
  have hcnt1' : (tupToCu (r,c1,c2,c3,c4,c5)).count 1 = c1 := hcnt1
  unfold rawStep stepCu
  by_cases hC : capFactor (p1 - 1) c1 * capFactor p2 c2 * capFactor p3 c3 *
      capFactor p4 c4 * capFactor p5 c5 = 0
  · have hC' : capOf [p1,p2,p3,p4,p5] (tupToCu (r,c1,c2,c3,c4,c5)) = 0 := by
      rw [hcap]; exact hC
    simp [hC, hC']
  · have hC' : capOf [p1,p2,p3,p4,p5] (tupToCu (r,c1,c2,c3,c4,c5)) ≠ 0 := by
      rw [hcap]; exact hC
    simp [hC, hC', hlen, hsum', hcnt1']
    exact hcap.symm

lemma rawStates_eq_rawStatesCu (p1 p2 p3 p4 p5 : Nat)
    (h1 : p1 - 1 ≤ 5) (h2 : p2 ≤ 5) (h3 : p3 ≤ 5) (h4 : p4 ≤ 5) (h5 : p5 ≤ 5) :
    rawStates p1 p2 p3 p4 p5 = rawStatesCu p1 p2 p3 p4 p5 allCu := by
  unfold rawStates rawStatesCu allCu
  rw [rawStatesAux_eq_filterMap]
  rw [← vec_eq]
  rw [List.filterMap_map]
  apply filterMap_congr_list
  intro t ht
  exact rawStep_eq_stepCu p1 p2 p3 p4 p5 t (tupGood_of_mem ht) h1 h2 h3 h4 h5


end Q7Small
end GeneralProfilesD7
