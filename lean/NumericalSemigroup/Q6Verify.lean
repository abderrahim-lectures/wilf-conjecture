import NumericalSemigroup.Q6Chunk00
import NumericalSemigroup.Q6Chunk01
import NumericalSemigroup.Q6Chunk02
import NumericalSemigroup.Q6Chunk03
import NumericalSemigroup.Q6Chunk04
import NumericalSemigroup.Q6Chunk05
import NumericalSemigroup.Q6Chunk06
import NumericalSemigroup.Q6Chunk07
import NumericalSemigroup.Q6Chunk08
import NumericalSemigroup.Q6Chunk09
import NumericalSemigroup.Q6Chunk10
import NumericalSemigroup.Q6Chunk11
import NumericalSemigroup.Q6Chunk12
import NumericalSemigroup.Q6Chunk13

namespace GeneralProfilesQ6

/-!
# Q6 certificate verification: assembled chunk theorem and lookup interface

This module assembles the 14 kernel-checked chunk files `Q6Chunk00`--`Q6Chunk13`
(each containing a contiguous slice of the 125 profile blocks of
`research/general-profiles/q6_lp_certs.json`, 20 cell certificates per block,
2500 records in total) and exposes:

* `allBlocks_ok` : every block passes `checkBlock`;
* `allBlocks_cells` : every block's 20 records cover cells `0..19`;
* `profilesQ6_eq_validProfiles` and `mem_profilesQ6_of_valid` : coverage of
  all profiles `(p1,p2,p3,p4)` with `p1 >= 1` and `2 <= n <= 6`;
* `certRecords` / `allRecords_ok` : all 2500 records pass `checkRecord`;
* `blockFor`, `certFor` : computable lookup keyed by profile and cell, with
  specifications `blockFor_spec`, `certFor_isSome_of_mem`, `certFor_spec`.

All arithmetic is exact `Nat`/`Int`; no `sorry`, `admit`, `native_decide` or
new axioms.  The checker is `Q6CheckerCore` (identical to prior `Q6Checker`
with core-only `nchoose`, proved equal to `Nat.choose` in `Q6CheckBridge`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- The 125 valid profiles of a semigroup with `q = 6`, `p_5 = 0`, `2 <= n <= 6`,
in the canonical order of `research/general-profiles/q6_lp_certs.json`. -/
def validProfiles : List (List Nat) := [
  [1,0,0,1], [1,0,1,0], [1,1,0,0], [2,0,0,0], [1,0,0,2], [1,0,1,1], [1,0,2,0], [1,1,0,1],
  [1,1,1,0], [1,2,0,0], [2,0,0,1], [2,0,1,0], [2,1,0,0], [3,0,0,0], [1,0,0,3], [1,0,1,2],
  [1,0,2,1], [1,0,3,0], [1,1,0,2], [1,1,1,1], [1,1,2,0], [1,2,0,1], [1,2,1,0], [1,3,0,0],
  [2,0,0,2], [2,0,1,1], [2,0,2,0], [2,1,0,1], [2,1,1,0], [2,2,0,0], [3,0,0,1], [3,0,1,0],
  [3,1,0,0], [4,0,0,0], [1,0,0,4], [1,0,1,3], [1,0,2,2], [1,0,3,1], [1,0,4,0], [1,1,0,3],
  [1,1,1,2], [1,1,2,1], [1,1,3,0], [1,2,0,2], [1,2,1,1], [1,2,2,0], [1,3,0,1], [1,3,1,0],
  [1,4,0,0], [2,0,0,3], [2,0,1,2], [2,0,2,1], [2,0,3,0], [2,1,0,2], [2,1,1,1], [2,1,2,0],
  [2,2,0,1], [2,2,1,0], [2,3,0,0], [3,0,0,2], [3,0,1,1], [3,0,2,0], [3,1,0,1], [3,1,1,0],
  [3,2,0,0], [4,0,0,1], [4,0,1,0], [4,1,0,0], [5,0,0,0], [1,0,0,5], [1,0,1,4], [1,0,2,3],
  [1,0,3,2], [1,0,4,1], [1,0,5,0], [1,1,0,4], [1,1,1,3], [1,1,2,2], [1,1,3,1], [1,1,4,0],
  [1,2,0,3], [1,2,1,2], [1,2,2,1], [1,2,3,0], [1,3,0,2], [1,3,1,1], [1,3,2,0], [1,4,0,1],
  [1,4,1,0], [1,5,0,0], [2,0,0,4], [2,0,1,3], [2,0,2,2], [2,0,3,1], [2,0,4,0], [2,1,0,3],
  [2,1,1,2], [2,1,2,1], [2,1,3,0], [2,2,0,2], [2,2,1,1], [2,2,2,0], [2,3,0,1], [2,3,1,0],
  [2,4,0,0], [3,0,0,3], [3,0,1,2], [3,0,2,1], [3,0,3,0], [3,1,0,2], [3,1,1,1], [3,1,2,0],
  [3,2,0,1], [3,2,1,0], [3,3,0,0], [4,0,0,2], [4,0,1,1], [4,0,2,0], [4,1,0,1], [4,1,1,0],
  [4,2,0,0], [5,0,0,1], [5,0,1,0], [5,1,0,0], [6,0,0,0]
]


def allBlocks : List ProfileBlock :=
  chunk00Blocks ++ chunk01Blocks ++ chunk02Blocks ++ chunk03Blocks ++ chunk04Blocks ++ chunk05Blocks ++ chunk06Blocks ++ chunk07Blocks ++ chunk08Blocks ++ chunk09Blocks ++ chunk10Blocks ++ chunk11Blocks ++ chunk12Blocks ++ chunk13Blocks

theorem allBlocks_ok : allBlocks.all checkBlock = true := by
  simp [allBlocks, List.all_append, chunk00Blocks_ok, chunk01Blocks_ok, chunk02Blocks_ok, chunk03Blocks_ok, chunk04Blocks_ok, chunk05Blocks_ok, chunk06Blocks_ok, chunk07Blocks_ok, chunk08Blocks_ok, chunk09Blocks_ok, chunk10Blocks_ok, chunk11Blocks_ok, chunk12Blocks_ok, chunk13Blocks_ok]

theorem allBlocks_cellsBool :
    allBlocks.all (fun b => b.recs.map Rec.cell == List.range 20) = true := by
  simp [allBlocks, List.all_append, chunk00_cellsBool, chunk01_cellsBool, chunk02_cellsBool, chunk03_cellsBool, chunk04_cellsBool, chunk05_cellsBool, chunk06_cellsBool, chunk07_cellsBool, chunk08_cellsBool, chunk09_cellsBool, chunk10_cellsBool, chunk11_cellsBool, chunk12_cellsBool, chunk13_cellsBool]

theorem allBlocks_samepBool :
    allBlocks.all (fun b => b.recs.all (fun r => r.p == b.p)) = true := by
  simp [allBlocks, List.all_append, chunk00_samepBool, chunk01_samepBool, chunk02_samepBool, chunk03_samepBool, chunk04_samepBool, chunk05_samepBool, chunk06_samepBool, chunk07_samepBool, chunk08_samepBool, chunk09_samepBool, chunk10_samepBool, chunk11_samepBool, chunk12_samepBool, chunk13_samepBool]

theorem allBlocks_length : allBlocks.length = 125 := rfl

/-- The 125 profiles carried by the verified blocks. -/
def profilesQ6 : List (List Nat) := allBlocks.map ProfileBlock.p

/-- All 2500 verified certificate records. -/
def certRecords : List Rec := allBlocks.flatMap ProfileBlock.recs

theorem certRecords_length : certRecords.length = 2500 := rfl

theorem profilesQ6_eq_validProfiles : profilesQ6 = validProfiles := rfl

theorem allBlocks_check (b : ProfileBlock) (hb : b ∈ allBlocks) :
    checkBlock b = true :=
  (List.all_eq_true.mp allBlocks_ok) b hb

theorem checkBlock_raw {b : ProfileBlock} (h : checkBlock b = true) :
    b.raw = rawStates b.p := by
  unfold checkBlock at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem checkBlock_recs {b : ProfileBlock} (h : checkBlock b = true) :
    b.recs.all (fun r => checkRecWithRaw b.p b.raw r) = true := by
  unfold checkBlock at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem allBlocks_cells (b : ProfileBlock) (hb : b ∈ allBlocks) :
    (b.recs.map Rec.cell) = List.range 20 := by
  have h := (List.all_eq_true.mp allBlocks_cellsBool) b hb
  exact beq_iff_eq.mp h

theorem allBlocks_samep (b : ProfileBlock) (hb : b ∈ allBlocks) :
    ∀ r ∈ b.recs, r.p = b.p := by
  have hb' := (List.all_eq_true.mp allBlocks_samepBool) b hb
  intro r hr
  exact beq_iff_eq.mp ((List.all_eq_true.mp hb') r hr)

/-- Boolean profile predicate: `[p1,p2,p3,p4]` with `p1 >= 1` and
`2 <= p1+p2+p3+p4 <= 6`. -/
def isProfileNat (p1 p2 p3 p4 : Nat) : Bool :=
  decide (1 ≤ p1) && decide (2 ≤ p1 + p2 + p3 + p4) && decide (p1 + p2 + p3 + p4 ≤ 6)

/-- Boolean profile predicate on lists. -/
def isProfile : List Nat → Bool
  | [p1, p2, p3, p4] => isProfileNat p1 p2 p3 p4
  | _ => false

/-- Bounded exhaustive check: every 4-tuple in `range 7` satisfying the
profile condition occurs in `validProfiles`. -/
theorem range_cover_check :
    ((List.range 7).all fun a =>
      (List.range 7).all fun b =>
        (List.range 7).all fun c =>
          (List.range 7).all fun d =>
            (!isProfileNat a b c d) || validProfiles.contains [a, b, c, d]) = true := rfl

private theorem le_four_fst (a b c d : Nat) : a ≤ a + b + c + d := by
  calc a ≤ a + b := Nat.le_add_right a b
    _ ≤ a + b + c := Nat.le_add_right (a + b) c
    _ ≤ a + b + c + d := Nat.le_add_right (a + b + c) d

private theorem le_four_snd (a b c d : Nat) : b ≤ a + b + c + d := by
  calc b ≤ a + b := Nat.le_add_left b a
    _ ≤ a + b + c := Nat.le_add_right (a + b) c
    _ ≤ a + b + c + d := Nat.le_add_right (a + b + c) d

private theorem le_four_thd (a b c d : Nat) : c ≤ a + b + c + d := by
  calc c ≤ a + b + c := Nat.le_add_left c (a + b)
    _ ≤ a + b + c + d := Nat.le_add_right (a + b + c) d

private theorem le_four_fth (a b c d : Nat) : d ≤ a + b + c + d :=
  Nat.le_add_left d (a + b + c)

/-- Coverage of all valid profiles: every `(p1,p2,p3,p4)` with `p1 >= 1` and
`2 <= p1+p2+p3+p4 <= 6` occurs among the verified blocks. -/
theorem mem_profilesQ6_of_valid (p1 p2 p3 p4 : Nat)
    (h1 : 1 ≤ p1) (hlo : 2 ≤ p1 + p2 + p3 + p4)
    (hhi : p1 + p2 + p3 + p4 ≤ 6) :
    [p1, p2, p3, p4] ∈ profilesQ6 := by
  have hp : isProfileNat p1 p2 p3 p4 = true := by
    simp [isProfileNat, decide_eq_true h1, decide_eq_true hlo, decide_eq_true hhi]
  have hb1 : p1 < 7 := Nat.lt_succ_of_le (Nat.le_trans (le_four_fst p1 p2 p3 p4) hhi)
  have hb2 : p2 < 7 := Nat.lt_succ_of_le (Nat.le_trans (le_four_snd p1 p2 p3 p4) hhi)
  have hb3 : p3 < 7 := Nat.lt_succ_of_le (Nat.le_trans (le_four_thd p1 p2 p3 p4) hhi)
  have hb4 : p4 < 7 := Nat.lt_succ_of_le (Nat.le_trans (le_four_fth p1 p2 p3 p4) hhi)
  have e1 := (List.all_eq_true.mp range_cover_check) p1 (List.mem_range.mpr hb1)
  have e2 := (List.all_eq_true.mp e1) p2 (List.mem_range.mpr hb2)
  have e3 := (List.all_eq_true.mp e2) p3 (List.mem_range.mpr hb3)
  have e4 := (List.all_eq_true.mp e3) p4 (List.mem_range.mpr hb4)
  rw [hp] at e4
  simp only [Bool.not_true, Bool.false_or] at e4
  have hmem : [p1, p2, p3, p4] ∈ validProfiles := List.contains_iff_mem.mp e4
  rw [profilesQ6_eq_validProfiles]
  exact hmem

/-- Every profile whose list predicate `isProfile` holds appears in
`profilesQ6`. -/
theorem mem_profilesQ6_of_isProfile {p : List Nat} (hp : isProfile p = true) :
    p ∈ profilesQ6 := by
  match p with
  | [] => simp [isProfile] at hp
  | [x] => simp [isProfile] at hp
  | [x, y] => simp [isProfile] at hp
  | [x, y, z] => simp [isProfile] at hp
  | [p1, p2, p3, p4] =>
    have h := hp
    simp only [isProfile, isProfileNat, Bool.and_eq_true, decide_eq_true_iff] at h
    exact mem_profilesQ6_of_valid p1 p2 p3 p4 h.1.1 h.1.2 h.2
  | x :: y :: z :: w :: u :: rest => simp [isProfile] at hp

/-- All profiles in `profilesQ6` pass `isProfile`. -/
theorem all_profilesQ6_isProfile :
    profilesQ6.all isProfile = true := by
  have hbool : validProfiles.all isProfile = true := rfl
  rw [profilesQ6_eq_validProfiles]
  exact hbool

/-- All 2500 records pass the one-record checker `checkRecord`. -/
theorem allRecords_ok : certRecords.all checkRecord = true := by
  rw [List.all_eq_true]
  intro r hr
  unfold certRecords at hr
  rw [List.mem_flatMap] at hr
  obtain ⟨b, hb, hrb⟩ := hr
  have hblock := allBlocks_check b hb
  have hraw : b.raw = rawStates b.p := checkBlock_raw hblock
  have hrecs : b.recs.all (fun r => checkRecWithRaw b.p b.raw r) = true :=
    checkBlock_recs hblock
  have hrraw : checkRecWithRaw b.p b.raw r = true :=
    (List.all_eq_true.mp hrecs) r hrb
  have hsame : r.p = b.p := allBlocks_samep b hb r hrb
  unfold checkRecord
  rw [hsame, ← hraw]
  exact hrraw

/-- Per-record form of `allRecords_ok`. -/
theorem checkRecord_of_mem {r : Rec} (hr : r ∈ certRecords) :
    checkRecord r = true :=
  (List.all_eq_true.mp allRecords_ok) r hr

/-- Computable block lookup by profile. -/
def blockFor (p : List Nat) : Option ProfileBlock :=
  allBlocks.find? (fun b => b.p == p)

/-- Computable certificate lookup by profile and cell index. -/
def certFor (p : List Nat) (cell : Nat) : Option Rec :=
  match blockFor p with
  | none => none
  | some b => b.recs.find? (fun r => r.cell == cell)

/-- Tuple-indexed certificate lookup. -/
def certForTuple (p1 p2 p3 p4 cell : Nat) : Option Rec :=
  certFor [p1, p2, p3, p4] cell

private theorem find?_mem_of_eq_some {α : Type} {f : α → Bool} {l : List α} {a : α}
    (h : l.find? f = some a) : a ∈ l := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    by_cases hx : f x = true
    · rw [List.find?_cons_of_pos hx] at h
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · rw [List.find?_cons_of_neg hx] at h
      exact List.mem_cons_of_mem x (ih h)

private theorem find?_isSome_of_exists {α : Type} {f : α → Bool} {l : List α}
    (h : ∃ a, a ∈ l ∧ f a = true) : (l.find? f).isSome = true := by
  induction l with
  | nil => rcases h with ⟨a, ha, _⟩; cases ha
  | cons x xs ih =>
    rcases h with ⟨a, ha, hfa⟩
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp [List.find?_cons_of_pos hfa]
    · by_cases hx : f x = true
      · simp [List.find?_cons_of_pos hx]
      · rw [List.find?_cons_of_neg hx]
        exact ih ⟨a, ha, hfa⟩

private theorem find?_isSome_iff_exists {α : Type} {f : α → Bool} {l : List α} :
    (l.find? f).isSome = true ↔ ∃ a, a ∈ l ∧ f a = true := by
  constructor
  · intro h
    cases hl : l.find? f with
    | none => rw [hl] at h; simp at h
    | some a => exact ⟨a, find?_mem_of_eq_some hl, List.find?_some hl⟩
  · exact find?_isSome_of_exists

private theorem exists_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) :
    ∃ a, o = some a := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl⟩

theorem blockFor_spec {p : List Nat} {b : ProfileBlock} (h : blockFor p = some b) :
    b ∈ allBlocks ∧ b.p = p := by
  unfold blockFor at h
  exact ⟨find?_mem_of_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun b : ProfileBlock => b.p == p) h)⟩

theorem blockFor_isSome_of_mem {p : List Nat} (hp : p ∈ profilesQ6) :
    (blockFor p).isSome = true := by
  unfold profilesQ6 at hp
  rw [List.mem_map] at hp
  obtain ⟨b, hb, rfl⟩ := hp
  exact find?_isSome_of_exists ⟨b, hb, beq_iff_eq.mpr rfl⟩

theorem certFor_isSome_of_mem {p : List Nat} {cell : Nat}
    (hp : p ∈ profilesQ6) (hc : cell < 20) :
    ∃ r, certFor p cell = some r := by
  cases hb : blockFor p with
  | none =>
    have hs := blockFor_isSome_of_mem hp
    rw [hb] at hs; simp at hs
  | some b =>
    have hspec := blockFor_spec hb
    have hb_mem : b ∈ allBlocks := hspec.1
    have hcells := allBlocks_cells b hb_mem
    have hcmem : cell ∈ b.recs.map Rec.cell := by
      rw [hcells]; exact List.mem_range.mpr hc
    rw [List.mem_map] at hcmem
    obtain ⟨r, hr, hrc⟩ := hcmem
    have his : (b.recs.find? (fun r => r.cell == cell)).isSome = true := by
      apply find?_isSome_of_exists
      exact ⟨r, hr, beq_iff_eq.mpr hrc⟩
    obtain ⟨r', hr'⟩ := exists_of_isSome his
    refine ⟨r', ?_⟩
    unfold certFor
    rw [hb]
    exact hr'

/-- Soundness specification of the computable certificate lookup: any record
returned for `(p, cell)` has the right profile and cell and passes the exact
dual checker on the raw states of `p`. -/
theorem certFor_spec {p : List Nat} {cell : Nat} {r : Rec}
    (h : certFor p cell = some r) :
    r.p = p ∧ r.cell = cell ∧ checkRecWithRaw p (rawStates p) r = true := by
  unfold certFor at h
  cases hb : blockFor p with
  | none => rw [hb] at h; simp at h
  | some b =>
    rw [hb] at h
    dsimp only at h
    have hspec := blockFor_spec hb
    have hb_mem : b ∈ allBlocks := hspec.1
    have hbp : b.p = p := hspec.2
    have hr_mem : r ∈ b.recs := find?_mem_of_eq_some h
    have hrc : r.cell = cell := beq_iff_eq.mp (List.find?_some (p := fun r : Rec => r.cell == cell) h)
    have hblock := allBlocks_check b hb_mem
    have hraw : b.raw = rawStates b.p := checkBlock_raw hblock
    have hrecs : b.recs.all (fun r => checkRecWithRaw b.p b.raw r) = true :=
      checkBlock_recs hblock
    have hrraw : checkRecWithRaw b.p b.raw r = true :=
      (List.all_eq_true.mp hrecs) r hr_mem
    have hsame : r.p = b.p := allBlocks_samep b hb_mem r hr_mem
    refine ⟨?_, hrc, ?_⟩
    · rw [hsame, hbp]
    · rw [← hbp, ← hraw]
      exact hrraw

/-- Full lookup existence theorem: every valid profile and every cell index
`cell < 20` has a certificate returned by `certFor`. -/
theorem certFor_exists_of_valid (p1 p2 p3 p4 cell : Nat)
    (h1 : 1 ≤ p1) (hlo : 2 ≤ p1 + p2 + p3 + p4)
    (hhi : p1 + p2 + p3 + p4 ≤ 6) (hc : cell < 20) :
    ∃ r, certFor [p1, p2, p3, p4] cell = some r :=
  certFor_isSome_of_mem (mem_profilesQ6_of_valid p1 p2 p3 p4 h1 hlo hhi) hc

theorem certForTuple_exists_of_valid (p1 p2 p3 p4 cell : Nat)
    (h1 : 1 ≤ p1) (hlo : 2 ≤ p1 + p2 + p3 + p4)
    (hhi : p1 + p2 + p3 + p4 ≤ 6) (hc : cell < 20) :
    ∃ r, certForTuple p1 p2 p3 p4 cell = some r :=
  certFor_exists_of_valid p1 p2 p3 p4 cell h1 hlo hhi hc

end GeneralProfilesQ6
