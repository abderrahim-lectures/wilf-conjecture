import Q7Assembly

/-!
# Coverage and lookup interface for the `q = 7`, `n = 6,7` certificates

This module exposes:
* the canonical enumeration of the five-entry `p_6 = 0` profiles with
  `n = 6` and `n = 7`;
* a computable lookup from `(n, p, cell)` to a verified profile block and
  cell record;
* proofs that every profile with `n in {6,7}` and every one of the 24
  cells is covered by a record satisfying `checkRecord p r = true`.
-/

namespace GeneralProfilesD7

set_option maxRecDepth 1000000

/-- Weak compositions of `n` into `k` nonnegative parts, in lexicographic
order (first part increasing). -/
def weakComps : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | k + 1, n =>
      (List.range (n + 1)).flatMap (fun v =>
        (weakComps k (n - v)).map (fun rest => v :: rest))

/-- Canonical enumeration of the five-entry profiles `(p_1,...,p_5)` with
`p_1 >= 1` and `sum p_i = n`. -/
def profiles (n : Nat) : List (List Nat) :=
  (List.range n).flatMap (fun i =>
    (weakComps 4 (n - (i + 1))).map (fun rest => (i + 1) :: rest))

/-- All profiles for `n = 6` and `n = 7`. -/
def allProfiles : List (List Nat) := profiles 6 ++ profiles 7

theorem weakComps_mem : ∀ (k n : Nat) (l : List Nat),
    l.length = k → l.sum = n → l ∈ weakComps k n := by
  intro k
  induction k with
  | zero =>
      intro n l hlen hsum
      cases l with
      | nil =>
          simp only [List.sum_nil] at hsum
          subst n
          simp [weakComps]
      | cons a t => simp at hlen
  | succ k ih =>
      intro n l hlen hsum
      cases l with
      | nil => simp at hlen
      | cons v rest =>
          simp only [List.sum_cons] at hsum
          have hlen' : rest.length = k := by
            simp only [List.length_cons] at hlen
            rw [Nat.add_one, Nat.add_one] at hlen
            exact Nat.succ.inj hlen
          have hsum' : rest.sum = n - v := by
            rw [← hsum, Nat.add_sub_cancel_left]
          have hle : v ≤ n := Nat.le.intro hsum
          have hrest := ih (n - v) rest hlen' hsum'
          simp only [weakComps]
          rw [List.mem_flatMap]
          refine ⟨v, List.mem_range.mpr (Nat.lt_succ_of_le hle), ?_⟩
          rw [List.mem_map]
          exact ⟨rest, hrest, rfl⟩

theorem nOf_eq_sum_of_length5 : ∀ {p : List Nat}, p.length = 5 → nOf p = p.sum := by
  intro p hlen
  cases p with
  | nil => simp at hlen
  | cons p1 t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons p2 t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons p3 t3 =>
        cases t3 with
        | nil => simp at hlen
        | cons p4 t4 =>
          cases t4 with
          | nil => simp at hlen
          | cons p5 t5 =>
            cases t5 with
            | cons _ _ => simp at hlen
            | nil => simp [nOf, List.sum_cons, Nat.add_assoc]

theorem profiles_mem {n : Nat} {p : List Nat}
    (hlen : p.length = 5) (hp1 : 1 ≤ p.getD 0 0) (hsum : nOf p = n) :
    p ∈ profiles n := by
  cases p with
  | nil => simp at hlen
  | cons p1 t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons p2 t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons p3 t3 =>
        cases t3 with
        | nil => simp at hlen
        | cons p4 t4 =>
          cases t4 with
          | nil => simp at hlen
          | cons p5 t5 =>
            cases t5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hp1' : 1 ≤ p1 := by simpa using hp1
              have hsumList : ([p1, p2, p3, p4, p5] : List Nat).sum = n := by
                rw [← nOf_eq_sum_of_length5 (p := [p1, p2, p3, p4, p5]) rfl]
                exact hsum
              have h1 : p1 + ([p2, p3, p4, p5] : List Nat).sum = n := by
                simpa [List.sum_cons] using hsumList
              have hrest : ([p2, p3, p4, p5] : List Nat).sum = n - p1 := by
                rw [← h1, Nat.add_sub_cancel_left]
              have hle : p1 ≤ n := Nat.le.intro h1
              have hlt : p1 - 1 < n := by
                cases p1 with
                | zero => simp at hp1'
                | succ m =>
                    have hms : m + 1 ≤ n := hle
                    simpa using Nat.lt_of_succ_le hms
              have hpred : (p1 - 1) + 1 = p1 := Nat.sub_add_cancel hp1'
              rw [profiles, List.mem_flatMap]
              refine ⟨p1 - 1, List.mem_range.mpr hlt, ?_⟩
              rw [List.mem_map]
              refine ⟨[p2, p3, p4, p5], ?_, ?_⟩
              · rw [hpred]
                exact weakComps_mem 4 (n - p1) [p2, p3, p4, p5] rfl hrest
              · rw [hpred]

/-! ## Projections of `checkBlock` -/

theorem checkBlock_p_len {b : ProfileBlock} (h : checkBlock b = true) :
    b.p.length = 5 := by
  simp [checkBlock] at h
  exact h.1.1.1.1.1.1.1

theorem checkBlock_p_pos {b : ProfileBlock} (h : checkBlock b = true) :
    1 ≤ b.p.getD 0 0 := by
  simp [checkBlock] at h
  exact h.1.1.1.1.1.1.2

theorem checkBlock_n_eq {b : ProfileBlock} (h : checkBlock b = true) :
    b.n = nOf b.p := by
  simp [checkBlock] at h
  exact h.1.1.1.1.1.2

theorem checkBlock_n_grade {b : ProfileBlock} (h : checkBlock b = true) :
    b.n = 6 ∨ b.n = 7 := by
  simp [checkBlock] at h
  exact h.1.1.1.1.2

theorem checkBlock_raw {b : ProfileBlock} (h : checkBlock b = true) :
    b.raw = rawStates b.p := by
  simp [checkBlock] at h
  exact h.1.1.1.2

theorem checkBlock_recs_len {b : ProfileBlock} (h : checkBlock b = true) :
    b.recs.length = 24 := by
  simp [checkBlock] at h
  exact h.1.1.2

theorem checkBlock_cells {b : ProfileBlock} (h : checkBlock b = true) :
    b.recs.map (fun r => r.cell) = List.range 24 := by
  simp [checkBlock] at h
  exact h.1.2

theorem checkBlock_recs_all {b : ProfileBlock} (h : checkBlock b = true) :
    ∀ r ∈ b.recs, checkRecWithRaw b.p b.raw r = true := by
  simp [checkBlock] at h
  exact h.2

/-! ## Generic list search lemmas -/

theorem exists_find?_of_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = true →
      ∃ y ∈ l, l.find? p = some y ∧ p y = true := by
  intro l
  induction l with
  | nil =>
      intro x hx
      simp at hx
  | cons a t ih =>
      intro x hx hpx
      rw [List.find?_cons]
      cases hpa : p a with
      | true =>
          refine ⟨a, List.mem_cons_self, ?_, hpa⟩
          rfl
      | false =>
          rcases List.mem_cons.mp hx with rfl | hxt
          · rw [hpx] at hpa
            contradiction
          · rcases ih x hxt hpx with ⟨y, hy, hfind, hpy⟩
            refine ⟨y, List.mem_cons_of_mem a hy, ?_, hpy⟩
            simp [hfind]

/-! ## Computable lookup interface -/

/-- Find the verified profile block for profile `p` of depth `n`. -/
def lookupBlock (n : Nat) (p : List Nat) : Option ProfileBlock :=
  allBlocks.find? (fun b => (b.n == n) && (b.p == p))

/-- Find the certificate record of cell `cell` for profile `p` of depth
`n`, by computing the block lookup and then the cell lookup. -/
def lookupRecord (n : Nat) (p : List Nat) (cell : Nat) : Option Rec :=
  match lookupBlock n p with
  | none => none
  | some b => b.recs.find? (fun r => (r.cell == cell))

/-- Combined block-and-record lookup. -/
def lookupCertificate (n : Nat) (p : List Nat) (cell : Nat) :
    Option (ProfileBlock × Rec) :=
  match lookupBlock n p with
  | none => none
  | some b =>
      match b.recs.find? (fun r => (r.cell == cell)) with
      | none => none
      | some r => some (b, r)

theorem allBlocks_profiles :
    allBlocks.map (fun b => b.p) = allProfiles := rfl

theorem lookupBlock_spec (n : Nat) (p : List Nat)
    (h6 : n = 6 ∨ n = 7) (hlen : p.length = 5)
    (hp1 : 1 ≤ p.getD 0 0) (hsum : nOf p = n) :
    ∃ b : ProfileBlock, lookupBlock n p = some b ∧ b.p = p ∧
      b.n = n ∧ checkBlock b = true := by
  have hp_mem : p ∈ allProfiles := by
    rw [allProfiles, List.mem_append]
    rcases h6 with h6 | h6
    · left
      exact profiles_mem hlen hp1 (by rw [hsum, h6])
    · right
      exact profiles_mem hlen hp1 (by rw [hsum, h6])
  have hmap : p ∈ allBlocks.map (fun b => b.p) := by
    rw [allBlocks_profiles]
    exact hp_mem
  rcases List.mem_map.mp hmap with ⟨b, hb_mem, hbp⟩
  have hcheck : checkBlock b = true :=
    (List.all_eq_true.mp allBlocks_ok) b hb_mem
  have hbn0 : b.n = nOf b.p := checkBlock_n_eq hcheck
  have hbn : b.n = n := by
    rw [hbn0, hbp]
    exact hsum
  have hpred : ((fun b : ProfileBlock => (b.n == n) && (b.p == p)) b) = true := by
    rw [Bool.and_eq_true]
    constructor
    · exact beq_iff_eq.mpr hbn
    · exact beq_iff_eq.mpr hbp
  rcases exists_find?_of_mem (fun b : ProfileBlock => (b.n == n) && (b.p == p))
      allBlocks b hb_mem hpred with ⟨y, hy_mem, hfind, hpredy⟩
  have hfind' : lookupBlock n p = some y := hfind
  rw [Bool.and_eq_true] at hpredy
  have hyn : y.n = n := beq_iff_eq.mp hpredy.1
  have hyp : y.p = p := beq_iff_eq.mp hpredy.2
  have hycheck : checkBlock y = true :=
    (List.all_eq_true.mp allBlocks_ok) y hy_mem
  exact ⟨y, hfind', hyp, hyn, hycheck⟩

theorem lookupRecord_spec (n : Nat) (p : List Nat) (cell : Nat)
    (h6 : n = 6 ∨ n = 7) (hlen : p.length = 5)
    (hp1 : 1 ≤ p.getD 0 0) (hsum : nOf p = n) (hcell : cell < 24) :
    ∃ b : ProfileBlock, ∃ r : Rec,
      lookupBlock n p = some b ∧ lookupRecord n p cell = some r ∧
      b.p = p ∧ b.n = n ∧ checkBlock b = true ∧
      r.cell = cell ∧ checkRecWithRaw b.p b.raw r = true ∧
      checkRecord p r = true := by
  rcases lookupBlock_spec n p h6 hlen hp1 hsum with
    ⟨b, hfind, hbp, hbn, hcheck⟩
  have hcells : b.recs.map (fun r => r.cell) = List.range 24 :=
    checkBlock_cells hcheck
  have hmem_range : cell ∈ List.range 24 := List.mem_range.mpr hcell
  rw [← hcells] at hmem_range
  rcases List.mem_map.mp hmem_range with ⟨r0, hr0_mem, hr0_cell⟩
  have hpred0 : ((fun r : Rec => (r.cell == cell)) r0) = true := by
    exact beq_iff_eq.mpr hr0_cell
  rcases exists_find?_of_mem (fun r : Rec => (r.cell == cell))
      b.recs r0 hr0_mem hpred0 with ⟨s, hs_mem, hs_find, hspred⟩
  have hscell : s.cell = cell := beq_iff_eq.mp hspred
  have hs_all : checkRecWithRaw b.p b.raw s = true :=
    checkBlock_recs_all hcheck s hs_mem
  have hlookupRec : lookupRecord n p cell = some s := by
    unfold lookupRecord
    rw [hfind]
    exact hs_find
  have hraw : b.raw = rawStates b.p := checkBlock_raw hcheck
  have hcheckRec : checkRecord p s = true := by
    unfold checkRecord
    rw [← hbp, ← hraw]
    exact hs_all
  exact ⟨b, s, hfind, hlookupRec, hbp, hbn, hcheck, hscell, hs_all, hcheckRec⟩

theorem lookupCertificate_spec (n : Nat) (p : List Nat) (cell : Nat)
    (h6 : n = 6 ∨ n = 7) (hlen : p.length = 5)
    (hp1 : 1 ≤ p.getD 0 0) (hsum : nOf p = n) (hcell : cell < 24) :
    ∃ b : ProfileBlock, ∃ r : Rec,
      lookupCertificate n p cell = some (b, r) ∧
      b.p = p ∧ b.n = n ∧ checkBlock b = true ∧
      r.cell = cell ∧ checkRecWithRaw b.p b.raw r = true ∧
      checkRecord p r = true := by
  rcases lookupRecord_spec n p cell h6 hlen hp1 hsum hcell with
    ⟨b, r, hfind, hfindr, hbp, hbn, hcheck, hrcell, hrec, hcheckRec⟩
  have hfindr' : b.recs.find? (fun r : Rec => r.cell == cell) = some r := by
    unfold lookupRecord at hfindr
    rw [hfind] at hfindr
    exact hfindr
  have hcert : lookupCertificate n p cell = some (b, r) := by
    simp only [lookupCertificate, hfind, hfindr']
  exact ⟨b, r, hcert, hbp, hbn, hcheck, hrcell, hrec, hcheckRec⟩

/-- Main coverage theorem: every five-entry profile with `p_1 >= 1` and
total `n in {6,7}` and every one of the 24 cells is mapped by the
computable lookup to a certificate record passing `checkRecord`. -/
theorem coverage (n : Nat) (p : List Nat) (cell : Nat)
    (h6 : n = 6 ∨ n = 7) (hlen : p.length = 5)
    (hp1 : 1 ≤ p.getD 0 0) (hsum : nOf p = n) (hcell : cell < 24) :
    ∃ b : ProfileBlock, ∃ r : Rec,
      lookupBlock n p = some b ∧ lookupRecord n p cell = some r ∧
      b.p = p ∧ b.n = n ∧ checkBlock b = true ∧
      r.cell = cell ∧ checkRecWithRaw b.p b.raw r = true ∧
      checkRecord p r = true :=
  lookupRecord_spec n p cell h6 hlen hp1 hsum hcell

theorem allBlocks_mem_checkBlock {b : ProfileBlock} (hb : b ∈ allBlocks) :
    checkBlock b = true :=
  (List.all_eq_true.mp allBlocks_ok) b hb

theorem allBlocks_coverage :
    ∀ b ∈ allBlocks,
      b.p.length = 5 ∧ 1 ≤ b.p.getD 0 0 ∧
      (b.n = 6 ∨ b.n = 7) ∧ b.n = nOf b.p ∧
      b.raw = rawStates b.p ∧ b.recs.length = 24 ∧
      b.recs.map (fun r => r.cell) = List.range 24 ∧
      (∀ r ∈ b.recs, checkRecWithRaw b.p b.raw r = true) := by
  intro b hb
  have h := allBlocks_mem_checkBlock hb
  exact ⟨checkBlock_p_len h, checkBlock_p_pos h, checkBlock_n_grade h,
    checkBlock_n_eq h, checkBlock_raw h, checkBlock_recs_len h,
    checkBlock_cells h, checkBlock_recs_all h⟩

theorem allProfiles_length : allProfiles.length = 336 := rfl

theorem allBlocks_length : allBlocks.length = 336 := rfl

end GeneralProfilesD7
