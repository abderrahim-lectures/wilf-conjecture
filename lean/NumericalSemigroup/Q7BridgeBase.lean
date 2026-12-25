import Mathlib
import Q7Coverage
import NumericalSemigroup.Q7SemanticSound

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

/-! ## 1. Recursive enumeration of `countVecs5` -/

def comp5 : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, n => (List.range (n + 1)).reverse.flatMap (fun v =>
      (comp5 k (n - v)).map (fun rest => v :: rest))

lemma comp5_length {k n : Nat} {l : List Nat} (hl : l ∈ comp5 k n) :
    l.length = k := by
  induction k generalizing n l with
  | zero =>
      cases n with
      | zero =>
          simp [comp5] at hl
          subst hl
          rfl
      | succ n => simp [comp5] at hl
  | succ k ih =>
      simp only [comp5, List.mem_flatMap, List.mem_reverse, List.mem_range,
        List.mem_map] at hl
      rcases hl with ⟨v, hv, rest, hrest, rfl⟩
      simp [ih hrest]

lemma comp5_sum {k n : Nat} {l : List Nat} (hl : l ∈ comp5 k n) :
    l.sum = n := by
  induction k generalizing n l with
  | zero =>
      cases n with
      | zero =>
          simp [comp5] at hl
          subst hl
          rfl
      | succ n => simp [comp5] at hl
  | succ k ih =>
      simp only [comp5, List.mem_flatMap, List.mem_reverse, List.mem_range,
        List.mem_map] at hl
      rcases hl with ⟨v, hv, rest, hrest, rfl⟩
      rw [List.sum_cons, ih hrest]
      have hv' : v ≤ n := by omega
      exact Nat.add_sub_cancel' hv'

lemma mem_comp5 {k n : Nat} {l : List Nat} (hlen : l.length = k)
    (hsum : l.sum = n) : l ∈ comp5 k n := by
  induction k generalizing n l with
  | zero =>
      cases l with
      | nil =>
          have hn : n = 0 := by simpa using hsum.symm
          subst hn
          simp [comp5]
      | cons a t => simp at hlen
  | succ k ih =>
      cases l with
      | nil => simp at hlen
      | cons v rest =>
          have hlen' : rest.length = k := by simpa using hlen
          have hsum' : rest.sum = n - v := by
            rw [List.sum_cons] at hsum
            omega
          have hv : v ∈ (List.range (n + 1)).reverse := by
            rw [List.mem_reverse, List.mem_range]
            have : v ≤ n := by
              rw [List.sum_cons] at hsum
              omega
            omega
          simp only [comp5, List.mem_flatMap, List.mem_map]
          exact ⟨v, hv, rest, ih hlen' hsum', rfl⟩

lemma comp5_cons_disjoint {v w : Nat} (hvw : v ≠ w) (s t : List (List Nat)) :
    (s.map (fun r => v :: r)).Disjoint (t.map (fun r => w :: r)) := by
  rw [List.disjoint_iff_ne]
  intro a ha b hb hab
  rw [List.mem_map] at ha hb
  rcases ha with ⟨r, _, rfl⟩
  rcases hb with ⟨r', _, h⟩
  have heq : v :: r = w :: r' := hab.trans h.symm
  have hv : v = w := by
    have := congrArg List.head? heq
    simpa using this
  exact hvw hv

lemma comp5_nodup (k n : Nat) : (comp5 k n).Nodup := by
  induction k generalizing n with
  | zero =>
      cases n <;> simp [comp5]
  | succ k ih =>
      rw [comp5, List.nodup_flatMap]
      constructor
      · intro v hv
        have hcons : Function.Injective (fun r : List Nat => v :: r) := by
          intro a b h
          cases h
          rfl
        exact List.Nodup.map hcons (ih (n - v))
      · have hnd : ((List.range (n + 1)).reverse).Nodup :=
          List.nodup_reverse.mpr List.nodup_range
        have hpw : List.Pairwise (fun x x' : Nat => x ≠ x')
            ((List.range (n + 1)).reverse) :=
          List.nodup_iff_pairwise_ne.mp hnd
        exact hpw.imp (fun {a b} hab => comp5_cons_disjoint hab _ _)

def listOfTuple (t : Nat × Nat × Nat × Nat × Nat × Nat) : List Nat :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]

def tupleOfList (r : Nat) (l : List Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  (r, l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0)

def cntSumTuple (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2

def enumCountVecs : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  (List.range 6).flatMap (fun i =>
    let r := i + 2
    (comp5 5 r).map (fun l => tupleOfList r l))

lemma countVecs5_eq_enum : countVecs5 = enumCountVecs := rfl

lemma list_eq_of_length5 {l : List Nat} (h : l.length = 5) :
    [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0] = l := by
  cases l with
  | nil => simp at h
  | cons a l1 =>
      cases l1 with
      | nil => simp at h
      | cons b l2 =>
          cases l2 with
          | nil => simp at h
          | cons c l3 =>
              cases l3 with
              | nil => simp at h
              | cons d l4 =>
                  cases l4 with
                  | nil => simp at h
                  | cons e l5 =>
                      cases l5 with
                      | cons _ _ => simp at h
                      | nil => rfl

lemma tupleOfList_inj_on_length5 {r : Nat} {l1 l2 : List Nat}
    (h1 : l1.length = 5) (h2 : l2.length = 5)
    (h : tupleOfList r l1 = tupleOfList r l2) : l1 = l2 := by
  simp only [tupleOfList, Prod.mk.injEq] at h
  rcases h with ⟨_, e1, e2, e3, e4, e5⟩
  calc l1 = [l1.getD 0 0, l1.getD 1 0, l1.getD 2 0, l1.getD 3 0, l1.getD 4 0] :=
        (list_eq_of_length5 h1).symm
    _ = [l2.getD 0 0, l2.getD 1 0, l2.getD 2 0, l2.getD 3 0, l2.getD 4 0] := by
        rw [e1, e2, e3, e4, e5]
    _ = l2 := list_eq_of_length5 h2

lemma tupleOfList_fst (r : Nat) (l : List Nat) : (tupleOfList r l).1 = r := rfl

lemma enumCountVecs_nodup : enumCountVecs.Nodup := by
  unfold enumCountVecs
  rw [List.nodup_flatMap]
  constructor
  · intro i hi
    rw [List.nodup_map_iff_inj_on (comp5_nodup 5 (i + 2))]
    intro l1 hl1 l2 hl2 h
    exact tupleOfList_inj_on_length5 (comp5_length hl1) (comp5_length hl2) h
  · have hpw := List.nodup_iff_pairwise_ne.mp (List.nodup_range (n := 6))
    refine hpw.imp ?_
    intro i j hij
    change (List.map (fun l => tupleOfList (i + 1 + 1) l) (comp5 5 (i + 1 + 1))).Disjoint
      (List.map (fun l => tupleOfList (j + 1 + 1) l) (comp5 5 (j + 1 + 1)))
    rw [List.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨l1, _, rfl⟩
    rcases hb with ⟨l2, _, h⟩
    have hfirst : j + 2 = i + 2 := by
      have := congrArg Prod.fst h
      simpa [tupleOfList] using this
    omega

lemma countVecs5_nodup : countVecs5.Nodup := by
  rw [countVecs5_eq_enum]
  exact enumCountVecs_nodup

lemma mem_countVecs5 {r c1 c2 c3 c4 c5 : Nat}
    (hr2 : 2 ≤ r) (hr7 : r ≤ 7)
    (hsum : c1 + c2 + c3 + c4 + c5 = r) :
    (r, c1, c2, c3, c4, c5) ∈ countVecs5 := by
  rw [countVecs5_eq_enum]
  unfold enumCountVecs
  rw [List.mem_flatMap]
  refine ⟨r - 2, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have hpred : r - 2 + 2 = r := by omega
    rw [hpred]
    rw [List.mem_map]
    refine ⟨[c1, c2, c3, c4, c5], ?_, ?_⟩
    · apply mem_comp5
      · rfl
      · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    · simp [tupleOfList]

lemma countVecs5_r_eq_sum {t : Nat × Nat × Nat × Nat × Nat × Nat}
    (ht : t ∈ countVecs5) : cntSumTuple t = t.1 := by
  rw [countVecs5_eq_enum] at ht
  unfold enumCountVecs at ht
  rw [List.mem_flatMap] at ht
  rcases ht with ⟨i, hi, hti⟩
  rw [List.mem_map] at hti
  rcases hti with ⟨l, hl, rfl⟩
  have hlen := comp5_length hl
  have hsum := comp5_sum hl
  simp only [cntSumTuple, tupleOfList, List.getD]
  -- getD on concrete list
  have hlen' : l.length = 5 := hlen
  have hsum' : l.sum = i + 2 := hsum
  -- Use list_eq_of_length5 to rewrite l
  have hl' := list_eq_of_length5 hlen'
  rw [← hl'] at hsum'
  simp at hsum'
  omega

lemma countVecs5_sum_range {t : Nat × Nat × Nat × Nat × Nat × Nat}
    (ht : t ∈ countVecs5) : 2 ≤ cntSumTuple t ∧ cntSumTuple t ≤ 7 := by
  rw [countVecs5_r_eq_sum ht]
  rw [countVecs5_eq_enum] at ht
  unfold enumCountVecs at ht
  rw [List.mem_flatMap] at ht
  rcases ht with ⟨i, hi, hti⟩
  rw [List.mem_range] at hi
  rw [List.mem_map] at hti
  rcases hti with ⟨l, _, rfl⟩
  simp [tupleOfList]
  omega

/-! ## 2. Mapping count vectors to `TypeIdx` -/

def fin8Of (n : Nat) : Fin 8 :=
  if h : n < 8 then ⟨n, h⟩ else 0

def fnOfFive (c1 c2 c3 c4 c5 : Nat) : Fin 5 → Fin 8 :=
  fun u =>
    match u.1 with
    | 0 => fin8Of c1
    | 1 => fin8Of c2
    | 2 => fin8Of c3
    | 3 => fin8Of c4
    | _ => fin8Of c5

def defaultTau : Paper5Q7Sound2.TypeIdx :=
  ⟨fnOfFive 2 0 0 0 0, by
    rw [Paper5Q7Sound2.ValidIdx, Paper5Q7Sound2.idxSum, Fin.sum_univ_five]
    simp [fnOfFive, fin8Of]⟩

def tauOfTuple (t : Nat × Nat × Nat × Nat × Nat × Nat) : Paper5Q7Sound2.TypeIdx :=
  if h : 2 ≤ cntSumTuple t ∧ cntSumTuple t ≤ 7 then
    ⟨fnOfFive t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2, by
      have h1 : t.2.1 < 8 := by unfold cntSumTuple at h; omega
      have h2 : t.2.2.1 < 8 := by unfold cntSumTuple at h; omega
      have h3 : t.2.2.2.1 < 8 := by unfold cntSumTuple at h; omega
      have h4 : t.2.2.2.2.1 < 8 := by unfold cntSumTuple at h; omega
      have h5 : t.2.2.2.2.2 < 8 := by unfold cntSumTuple at h; omega
      rw [Paper5Q7Sound2.ValidIdx, Paper5Q7Sound2.idxSum, Fin.sum_univ_five]
      simp [fnOfFive, fin8Of, h1, h2, h3, h4, h5, cntSumTuple]
      exact h⟩
  else defaultTau

lemma tauOfTuple_val_apply {t : Nat × Nat × Nat × Nat × Nat × Nat}
    (ht : 2 ≤ cntSumTuple t ∧ cntSumTuple t ≤ 7) (u : Fin 5) :
    (tauOfTuple t).1 u = fnOfFive t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 u := by
  unfold tauOfTuple
  simp only [dif_pos ht]

lemma tauOfTuple_rOf {t} (ht : 2 ≤ cntSumTuple t ∧ cntSumTuple t ≤ 7) :
    Paper5Q7Sound2.rOf (tauOfTuple t) = cntSumTuple t := by
  unfold Paper5Q7Sound2.rOf Paper5Q7Sound2.idxSum
  rw [Fin.sum_univ_five]
  have h1 : t.2.1 < 8 := by unfold cntSumTuple at ht; omega
  have h2 : t.2.2.1 < 8 := by unfold cntSumTuple at ht; omega
  have h3 : t.2.2.2.1 < 8 := by unfold cntSumTuple at ht; omega
  have h4 : t.2.2.2.2.1 < 8 := by unfold cntSumTuple at ht; omega
  have h5 : t.2.2.2.2.2 < 8 := by unfold cntSumTuple at ht; omega
  simp only [tauOfTuple_val_apply ht, fnOfFive, fin8Of, h1, h2, h3, h4, h5]
  simp [cntSumTuple]

lemma tauOfTuple_cnt {t} (ht : 2 ≤ cntSumTuple t ∧ cntSumTuple t ≤ 7) (u : Fin 5) :
    Paper5Q7Sound2.cnt (tauOfTuple t) u = fnOfFive t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 u := by
  unfold Paper5Q7Sound2.cnt
  have := tauOfTuple_val_apply ht u
  simp only [this]

def tupleOfTau (τ : Paper5Q7Sound2.TypeIdx) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  (Paper5Q7Sound2.rOf τ, Paper5Q7Sound2.cnt τ 0, Paper5Q7Sound2.cnt τ 1,
    Paper5Q7Sound2.cnt τ 2, Paper5Q7Sound2.cnt τ 3, Paper5Q7Sound2.cnt τ 4)

lemma cntSumTuple_tupleOfTau (τ : Paper5Q7Sound2.TypeIdx) :
    cntSumTuple (tupleOfTau τ) = Paper5Q7Sound2.rOf τ := by
  unfold cntSumTuple tupleOfTau Paper5Q7Sound2.rOf Paper5Q7Sound2.idxSum
  simp only [Fin.sum_univ_five]
  simp [Paper5Q7Sound2.cnt, add_assoc]

lemma tupleOfTau_mem_countVecs5 (τ : Paper5Q7Sound2.TypeIdx) :
    tupleOfTau τ ∈ countVecs5 := by
  apply mem_countVecs5
  · exact (Finset.mem_Icc.mp (Paper5Q7Sound2.rOf_mem τ)).1
  · exact (Finset.mem_Icc.mp (Paper5Q7Sound2.rOf_mem τ)).2
  · exact cntSumTuple_tupleOfTau τ

lemma tauOfTuple_tupleOfTau (τ : Paper5Q7Sound2.TypeIdx) :
    tauOfTuple (tupleOfTau τ) = τ := by
  have hr := Finset.mem_Icc.mp (Paper5Q7Sound2.rOf_mem τ)
  have hrange : 2 ≤ cntSumTuple (tupleOfTau τ) ∧ cntSumTuple (tupleOfTau τ) ≤ 7 := by
    rw [cntSumTuple_tupleOfTau]; exact hr
  apply Subtype.ext
  funext u
  apply Fin.ext
  change Paper5Q7Sound2.cnt (tauOfTuple (tupleOfTau τ)) u = (τ.1 u : Nat)
  rw [tauOfTuple_cnt hrange u]
  fin_cases u
  · simp [tupleOfTau, Paper5Q7Sound2.cnt, fnOfFive, fin8Of, (τ.1 0).2]
  · simp [tupleOfTau, Paper5Q7Sound2.cnt, fnOfFive, fin8Of, (τ.1 1).2]
  · simp [tupleOfTau, Paper5Q7Sound2.cnt, fnOfFive, fin8Of, (τ.1 2).2]
  · simp [tupleOfTau, Paper5Q7Sound2.cnt, fnOfFive, fin8Of, (τ.1 3).2]
  · simp [tupleOfTau, Paper5Q7Sound2.cnt, fnOfFive, fin8Of, (τ.1 4).2]

lemma tauOfTuple_inj_on_countVecs5 {t1 t2 : Nat × Nat × Nat × Nat × Nat × Nat}
    (h1 : t1 ∈ countVecs5) (h2 : t2 ∈ countVecs5)
    (heq : tauOfTuple t1 = tauOfTuple t2) : t1 = t2 := by
  have hr1 : 2 ≤ cntSumTuple t1 ∧ cntSumTuple t1 ≤ 7 := countVecs5_sum_range h1
  have hr2 : 2 ≤ cntSumTuple t2 ∧ cntSumTuple t2 ≤ 7 := countVecs5_sum_range h2
  have hc : ∀ u : Fin 5,
      fnOfFive t1.2.1 t1.2.2.1 t1.2.2.2.1 t1.2.2.2.2.1 t1.2.2.2.2.2 u =
      fnOfFive t2.2.1 t2.2.2.1 t2.2.2.2.1 t2.2.2.2.2.1 t2.2.2.2.2.2 u := by
    intro u
    rw [← tauOfTuple_val_apply hr1 u, ← tauOfTuple_val_apply hr2 u, heq]
  have hcs : ∀ u : Fin 5,
      fnOfFive t1.2.1 t1.2.2.1 t1.2.2.2.1 t1.2.2.2.2.1 t1.2.2.2.2.2 u =
      fnOfFive t2.2.1 t2.2.2.1 t2.2.2.2.1 t2.2.2.2.2.1 t2.2.2.2.2.2 u := hc
  have hlt1 : t1.2.1 < 8 := by unfold cntSumTuple at hr1; omega
  have hlt1b : t1.2.2.1 < 8 := by unfold cntSumTuple at hr1; omega
  have hlt1c : t1.2.2.2.1 < 8 := by unfold cntSumTuple at hr1; omega
  have hlt1d : t1.2.2.2.2.1 < 8 := by unfold cntSumTuple at hr1; omega
  have hlt1e : t1.2.2.2.2.2 < 8 := by unfold cntSumTuple at hr1; omega
  have hlt2 : t2.2.1 < 8 := by unfold cntSumTuple at hr2; omega
  have hlt2b : t2.2.2.1 < 8 := by unfold cntSumTuple at hr2; omega
  have hlt2c : t2.2.2.2.1 < 8 := by unfold cntSumTuple at hr2; omega
  have hlt2d : t2.2.2.2.2.1 < 8 := by unfold cntSumTuple at hr2; omega
  have hlt2e : t2.2.2.2.2.2 < 8 := by unfold cntSumTuple at hr2; omega
  have c1 : t1.2.1 = t2.2.1 := by
    have := congrArg Fin.val (hcs 0)
    simp [fnOfFive, fin8Of, hlt1, hlt2] at this; exact this
  have c2 : t1.2.2.1 = t2.2.2.1 := by
    have := congrArg Fin.val (hcs 1)
    simp [fnOfFive, fin8Of, hlt1b, hlt2b] at this; exact this
  have c3 : t1.2.2.2.1 = t2.2.2.2.1 := by
    have := congrArg Fin.val (hcs 2)
    simp [fnOfFive, fin8Of, hlt1c, hlt2c] at this; exact this
  have c4 : t1.2.2.2.2.1 = t2.2.2.2.2.1 := by
    have := congrArg Fin.val (hcs 3)
    simp [fnOfFive, fin8Of, hlt1d, hlt2d] at this; exact this
  have c5 : t1.2.2.2.2.2 = t2.2.2.2.2.2 := by
    have := congrArg Fin.val (hcs 4)
    simp [fnOfFive, fin8Of, hlt1e, hlt2e] at this; exact this
  have r1 : t1.1 = cntSumTuple t1 := (countVecs5_r_eq_sum h1).symm
  have r2 : t2.1 = cntSumTuple t2 := (countVecs5_r_eq_sum h2).symm
  have r : t1.1 = t2.1 := by rw [r1, r2]; simp [cntSumTuple, c1, c2, c3, c4, c5]
  apply Prod.ext
  · exact r
  · apply Prod.ext
    · exact c1
    · apply Prod.ext
      · exact c2
      · apply Prod.ext
        · exact c3
        · apply Prod.ext
          · exact c4
          · exact c5

end Q7Bridge
