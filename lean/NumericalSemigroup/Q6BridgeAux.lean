import NumericalSemigroup.Q6LPModel
import NumericalSemigroup.Q6Verify

/-!
# Auxiliary lemmas for the `q = 6` checker-to-LP bridge

This file collects the list/finite-sum manipulations used to translate a
passing `GeneralProfilesQ6.checkRecWithRaw` record into the semantic
`Q6LP.Certifies` predicate.
-/

open GeneralProfilesQ6
open Q6LP
open scoped BigOperators

set_option maxRecDepth 200000

namespace Q6Bridge

noncomputable section

/-! ## Cell positivity -/

lemma cell_ld_pos {i : Nat} (hi : i < 20) : 0 < (cellAt i).ld := by
  have hall : (List.finRange 20).all
      (fun j => decide (0 < (cellAt j.val).ld) && decide (0 < (cellAt j.val).ed)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have h := hall ⟨i, by simpa using hi⟩ (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma cell_ed_pos {i : Nat} (hi : i < 20) : 0 < (cellAt i).ed := by
  have hall : (List.finRange 20).all
      (fun j => decide (0 < (cellAt j.val).ld) && decide (0 < (cellAt j.val).ed)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have h := hall ⟨i, by simpa using hi⟩ (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ## Well-formedness of the band-weight table -/

/-- Boolean well-formedness predicate on the grouped band weights:
exactly five groups (`r = 2..6`), and every entry has `w ∈ {1..6}`. -/
def hWGood (hW : List (List (Nat × Nat))) : Bool :=
  (hW.length == 5) &&
    hW.all (fun g => g.all (fun x => decide (1 ≤ x.1) && decide (x.1 ≤ 6)))

lemma hWGood_spec {hW : List (List (Nat × Nat))} (h : hWGood hW = true) :
    hW.length = 5 ∧ ∀ g ∈ hW, ∀ x ∈ g, 1 ≤ x.1 ∧ x.1 ≤ 6 := by
  unfold hWGood at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro g hg x hx
  have hx' := h.2 g hg x hx
  simpa using hx'

/-- All 2500 verified records have well-formed band-weight tables. -/
theorem allRecords_hWGood :
    certRecords.all (fun r => hWGood r.hW) = true := by
  rfl

theorem hWGood_of_mem_certRecords {r : Rec} (hr : r ∈ certRecords) :
    hWGood r.hW = true :=
  (List.all_eq_true.mp allRecords_hWGood) r hr

/-! ## Length-`r` range of surviving rich types -/

lemma countVectors_r_range :
    countVectors.all (fun v => decide (2 ≤ v.1 ∧ v.1 ≤ 6)) = true := by
  decide

lemma rawRich_r_range {p : List Nat} {R : Rich} (hR : R ∈ rawRich p) :
    2 ≤ R.r ∧ R.r ≤ 6 := by
  unfold rawRich at hR
  rw [List.mem_filterMap] at hR
  obtain ⟨x, hx, hfx⟩ := hR
  have hxr : 2 ≤ x.1 ∧ x.1 ≤ 6 := by
    have h := (List.all_eq_true.mp countVectors_r_range) x hx
    simpa using h
  by_cases hcap : cvCap p x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = 0
  · simp [hcap] at hfx
  · simp only [hcap, if_false, Option.some.injEq] at hfx
    subst hfx
    exact hxr

lemma finishType_r {c : Cell} {r S n1 cap : Nat} {info : TypeInfo}
    (h : finishType c r S n1 cap = some info) : info.r = r := by
  unfold finishType at h
  dsimp only at h
  by_cases hcond : max r (if n1 + 1 ≥ r then S else S - ceilMult c (r - (n1 + 1))) ≤
      min 6 (S + tmaxOff c r)
  · simp only [hcond, if_true, Option.some.injEq] at h
    exact (congrArg TypeInfo.r h).symm
  · simp [hcond] at h

lemma richTypes_r_range {p : List Nat} {c : Cell} {RT : RichType}
    (hRT : RT ∈ richTypes p c) : 2 ≤ RT.info.r ∧ RT.info.r ≤ 6 := by
  unfold richTypes at hRT
  rw [List.mem_filterMap] at hRT
  obtain ⟨R, hR, hfin⟩ := hRT
  have hrange := rawRich_r_range hR
  cases hf : finishType c R.r R.S R.n1 R.cap with
  | none => simp [hf] at hfin
  | some info =>
      simp only [hf, Option.some.injEq] at hfin
      subst hfin
      have hri := finishType_r hf
      simpa [hri] using hrange

lemma RInfo_r_range {p : List Nat} {c : Cell} (t : Fin (Tnum p c)) :
    2 ≤ (RInfo p c t).r ∧ (RInfo p c t).r ≤ 6 := by
  have hmem : (richTypes p c).get t ∈ richTypes p c := List.get_mem _ _
  simpa [RInfo, RType] using richTypes_r_range hmem

/-! ## Extract the checker's level inequality from `checkTypes` -/

lemma checkLevels_sound {p : List Nat} {n : Nat} {c : Cell} {L : Nat}
    {hW : List (List (Nat × Nat))} {r base j0 k j : Nat}
    (h : checkLevels p n c L hW r base j0 k = true)
    (hj0 : j0 ≤ j) (hj : j < j0 + k) :
    let hpn := hPosNeg p hW r j
    c.ld * (hpn.2 + 6 * L) ≤
      c.ld * (hpn.1 + base + L * n * (6 - j)) + L * c.ln := by
  induction k generalizing j0 with
  | zero => omega
  | succ k ih =>
      unfold checkLevels at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hhead, htail⟩
      by_cases hje : j = j0
      · subst hje
        exact hhead
      · have hj0' : j0 + 1 ≤ j := by omega
        have hj' : j < (j0 + 1) + k := by omega
        exact ih htail hj0' hj'

lemma checkTypes_get {p : List Nat} {n : Nat} {c : Cell} {L : Nat}
    {rsumW : List Nat} {hW : List (List (Nat × Nat))} :
    ∀ (types : List TypeInfo) (ws : List Nat) (hlen : ws.length = types.length),
      checkTypes p n c L rsumW hW types ws = true →
      ∀ (i : Nat) (hi : i < types.length),
        let t := types.get ⟨i, hi⟩
        let tw := ws.get ⟨i, by rw [hlen]; exact hi⟩
        checkTypeBlock p n c L rsumW hW t tw = true := by
  intro types
  induction types with
  | nil => intro ws hlen _ i hi; simp at hi
  | cons t ts ih =>
      intro ws hlen hcheck i hi
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          simp only [checkTypes, Bool.and_eq_true] at hcheck
          rcases hcheck with ⟨hhead, htail⟩
          cases i with
          | zero =>
              simpa using hhead
          | succ i' =>
              have hlen' : ws.length = ts.length := by simpa using hlen
              have hi' : i' < ts.length := by simpa using hi
              exact ih ws hlen' htail i' hi'

/-! ## Relating grouped band weights to sums over the six `w`-rows -/

/-- The total weight in group `rr` of entries with `w = w`. -/
def hWeight (hW : List (List (Nat × Nat))) (rr w : Nat) : Nat :=
  (hW.getD rr []).foldl (fun acc x => if x.1 = w then acc + x.2 else acc) 0

lemma foldl_add {α : Type*} {M : Type*} [AddCommMonoid M] (l : List α)
    (f : α → M) (c : M) :
    l.foldl (fun acc x => acc + f x) c =
      c + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (c + f x), ih (0 + f x)]
      simp [add_assoc]

lemma foldl_cond_eq_add (l : List (Nat × Nat)) (w : Nat) (c : Nat) :
    l.foldl (fun acc x => if x.1 = w then acc + x.2 else acc) c =
      c + l.foldl (fun acc x => acc + (if x.1 = w then x.2 else 0)) 0 := by
  have hfun : (fun (acc : Nat) (x : Nat × Nat) =>
      if x.1 = w then acc + x.2 else acc) =
      (fun (acc : Nat) (x : Nat × Nat) => acc + (if x.1 = w then x.2 else 0)) := by
    funext acc x
    split_ifs <;> simp
  rw [hfun, foldl_add]

lemma sum_fin6_fold (l : List (Nat × Nat))
    (hgood : ∀ x ∈ l, 1 ≤ x.1 ∧ x.1 ≤ 6) (F : Nat → ℚ) :
    (∑ w0 : Fin 6,
        ((l.foldl (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
          F (w0.val + 1)) =
      l.foldl (fun acc x => acc + (x.2 : ℚ) * F x.1) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hxgood : 1 ≤ x.1 ∧ x.1 ≤ 6 := hgood x (by simp)
      have hxsgood : ∀ y ∈ xs, 1 ≤ y.1 ∧ y.1 ≤ 6 :=
        fun y hy => hgood y (by simp [hy])
      have hfun : ∀ w : Nat, (fun (acc : Nat) (y : Nat × Nat) =>
            if y.1 = w then acc + y.2 else acc) =
            (fun (acc : Nat) (y : Nat × Nat) => acc + (if y.1 = w then y.2 else 0)) := by
        intro w
        funext acc y
        split_ifs <;> simp
      have hstep : ∀ w0 : Fin 6,
          ((x :: xs).foldl (fun acc y => if y.1 = w0.val + 1 then acc + y.2 else acc) 0 : Nat) =
            (if x.1 = w0.val + 1 then x.2 else 0) +
              xs.foldl (fun acc y => if y.1 = w0.val + 1 then acc + y.2 else acc) 0 := by
        intro w0
        simp only [List.foldl_cons]
        have hc : (if x.1 = w0.val + 1 then 0 + x.2 else 0) =
            (if x.1 = w0.val + 1 then x.2 else 0) := by split_ifs <;> simp
        rw [hc]
        rw [hfun (w0.val + 1)]
        rw [foldl_add]
      calc
        (∑ w0 : Fin 6,
            (((x :: xs).foldl (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
              F (w0.val + 1))
            = ∑ w0 : Fin 6,
                (((if x.1 = w0.val + 1 then x.2 else 0 : Nat) : ℚ) * F (w0.val + 1) +
                  ((xs.foldl (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
                    F (w0.val + 1)) := by
              apply Finset.sum_congr rfl
              intro w0 _
              rw [hstep w0]
              push_cast
              ring
        _ = (∑ w0 : Fin 6,
                (((if x.1 = w0.val + 1 then x.2 else 0 : Nat) : ℚ) * F (w0.val + 1))) +
              (∑ w0 : Fin 6,
                ((xs.foldl (fun acc x => if x.1 = w0.val + 1 then acc + x.2 else acc) 0 : Nat) : ℚ) *
                  F (w0.val + 1)) := Finset.sum_add_distrib
        _ = (x.2 : ℚ) * F x.1 +
              xs.foldl (fun acc x => acc + (x.2 : ℚ) * F x.1) 0 := by
              rw [ih hxsgood]
              congr 1
              have hk : x.1 - 1 < 6 := by omega
              have hsum :
                  (∑ w0 : Fin 6,
                    (((if x.1 = w0.val + 1 then x.2 else 0 : Nat) : ℚ) * F (w0.val + 1))) =
                    (((if x.1 = (⟨x.1 - 1, hk⟩ : Fin 6).val + 1 then x.2 else 0 : Nat) : ℚ) *
                      F ((⟨x.1 - 1, hk⟩ : Fin 6).val + 1)) := by
                apply Finset.sum_eq_single (⟨x.1 - 1, hk⟩ : Fin 6)
                · intro w0 _ hne
                  have hne' : x.1 ≠ w0.val + 1 := by
                    intro heq
                    apply hne
                    ext
                    simp only
                    omega
                  simp [hne']
                · intro hnot
                  exact absurd (Finset.mem_univ _) hnot
              rw [hsum]
              have hval : (⟨x.1 - 1, hk⟩ : Fin 6).val + 1 = x.1 := by
                simp only
                omega
              rw [hval]
              simp
        _ = (x :: xs).foldl (fun acc x => acc + (x.2 : ℚ) * F x.1) 0 := by
              simp only [List.foldl_cons, zero_add]
              rw [foldl_add (l := xs) (f := fun y : Nat × Nat => (y.2 : ℚ) * F y.1)
                (c := (x.2 : ℚ) * F x.1)]

end
end Q6Bridge
