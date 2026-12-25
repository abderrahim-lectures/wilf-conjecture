import NumericalSemigroup.Q7SmallCore
import NumericalSemigroup.Q7SmallData_s1
import NumericalSemigroup.Q7SmallData_s2
import NumericalSemigroup.Q7SmallData_s3
import NumericalSemigroup.Q7SmallData_s4
import NumericalSemigroup.Q7SmallData_s5
import NumericalSemigroup.Q7SmallData_s6
import NumericalSemigroup.Q7SmallData_s7
import NumericalSemigroup.Q7SmallData_s8
import NumericalSemigroup.Q7SmallData_s9
import NumericalSemigroup.Q7SmallData_s10
import NumericalSemigroup.Q7SmallData_s11
import NumericalSemigroup.Q7SmallData_s12
import NumericalSemigroup.Q7SmallData_s13
import NumericalSemigroup.Q7SmallData_s14
import NumericalSemigroup.Q7SmallData_s15
import NumericalSemigroup.Q7SmallData_s16
import NumericalSemigroup.Q7SmallData_s17
import NumericalSemigroup.Q7SmallData_s18

/-!
# `q = 7`, `n = 3,4,5`: assembled certificate verification and lookup interface

This file assembles the 18 verified data chunks `Q7SmallData_s1` … `s18`
(2880 cases = 120 profiles × 24 cells; 2868 direct LP duals and 12
support-branch trees), proves by list composition that every case checks,
and exposes the computable lookup interface `lookupCert` together with
coverage and soundness theorems.
-/

namespace GeneralProfilesQ7Small

/-- All profile blocks, concatenated in the canonical profile order
(`n = 3`, then `n = 4`, then `n = 5`, lexicographic within each). -/
def allBlocks : List Block :=
  data_s1 ++ data_s2 ++ data_s3 ++ data_s4 ++ data_s5 ++ data_s6 ++
  data_s7 ++ data_s8 ++ data_s9 ++ data_s10 ++ data_s11 ++ data_s12 ++
  data_s13 ++ data_s14 ++ data_s15 ++ data_s16 ++ data_s17 ++ data_s18

/-- List composition for `List.all`. -/
theorem list_all_append {α : Type} (l1 l2 : List α) (p : α → Bool) :
    List.all (l1 ++ l2) p = (List.all l1 p && List.all l2 p) := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
      simp only [List.cons_append, List.all_cons, ih]
      cases p a <;> cases List.all t p <;> cases List.all l2 p <;> rfl

theorem allBlocks_ok : allBlocks.all checkBlock = true := by
  unfold allBlocks
  simp only [list_all_append, data_s1_ok, data_s2_ok, data_s3_ok,
    data_s4_ok, data_s5_ok, data_s6_ok, data_s7_ok, data_s8_ok,
    data_s9_ok, data_s10_ok, data_s11_ok, data_s12_ok, data_s13_ok,
    data_s14_ok, data_s15_ok, data_s16_ok, data_s17_ok, data_s18_ok]
  rfl

/-- Enumerate all profiles `(p_1,…,p_5)` with `p_1 ≥ 1` and
`p_1+⋯+p_5 = n` (so `p_6 = 0`), in the lexicographic order used by the
data chunks. -/
def profilesOf (n : Nat) : List (List Nat) :=
  (List.range n).flatMap (fun i1 =>
    let p1 := i1 + 1
    (List.range (n - p1 + 1)).flatMap (fun p2 =>
      (List.range (n - p1 - p2 + 1)).flatMap (fun p3 =>
        (List.range (n - p1 - p2 - p3 + 1)).map (fun p4 =>
          [p1, p2, p3, p4, n - p1 - p2 - p3 - p4]))))

def allProfiles : List (List Nat) :=
  profilesOf 3 ++ profilesOf 4 ++ profilesOf 5

theorem blocks_profiles :
    allBlocks.map (fun b => b.p) = allProfiles := by
  rfl


/-! ## Lookup interface and coverage -/

/-- Optional indexing of a list by a `Nat`. -/
def nth? {α : Type} (l : List α) (k : Nat) : Option α := l[k]?

/-- Defaulting indexing of a list by a `Nat` (same as the core `List.getD`
with the fallback last). -/
def nthD {α : Type} (d : α) (l : List α) (k : Nat) : α := l.getD k d

theorem nth?_some_getD {α : Type} {l : List α} {k : Nat} {a d : α}
    (h : nth? l k = some a) : l.getD k d = a := by
  unfold nth? at h
  rw [List.getD_eq_getElem?_getD, h]
  rfl

theorem nth?_some_lt {α : Type} {l : List α} {k : Nat} {a : α}
    (h : nth? l k = some a) : k < l.length := by
  unfold nth? at h
  exact Classical.byContradiction (fun hlt => by
    have hnone : l[k]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hlt)
    rw [hnone] at h
    cases h)

theorem nth?_eq_some_nthD_of_lt {α : Type} (d : α) :
    ∀ (l : List α) (k : Nat), k < l.length → nth? l k = some (nthD d l k)
  | [], _, h => by simp at h
  | a :: as, 0, _ => by rfl
  | a :: as, k + 1, h => by
      unfold nth? nthD
      simp only [List.getElem?_cons_succ, List.getD_cons_succ]
      exact nth?_eq_some_nthD_of_lt d as k (by simpa using h)

theorem cells_length : cells.length = 24 := rfl

theorem nth?_cells_of_lt {k : Nat} (hk : k < 24) :
    nth? cells k = some (cellAt k) := by
  have hk' : k < cells.length := by rw [cells_length]; exact hk
  have h := nth?_eq_some_nthD_of_lt defaultCell cells k hk'
  simpa [cellAt, nthD] using h

theorem cell_eq_of_nth?_cells {k : Nat} {c : Cell}
    (h : nth? cells k = some c) : c = cellAt k := by
  have hd := nth?_some_getD (d := defaultCell) h
  simpa [cellAt] using hd.symm

/-- Find the profile block for `p`. -/
def findBlock (p : List Nat) : List Block → Option Block
  | [] => none
  | b :: bs => if b.p = p then some b else findBlock p bs

theorem findBlock_some {p : List Nat} :
    ∀ {l : List Block} {b : Block},
      findBlock p l = some b → b ∈ l ∧ b.p = p
  | [], b, h => by cases h
  | b0 :: bs, b, h => by
      unfold findBlock at h
      split at h
      · rename_i hp
        cases h
        exact ⟨by simp, hp⟩
      · rename_i hp
        have ih := findBlock_some (l := bs) (b := b) h
        exact ⟨by simp [ih.1], ih.2⟩

theorem findBlock_isSome {p : List Nat} :
    ∀ {l : List Block}, (∃ b, b ∈ l ∧ b.p = p) → ∃ b, findBlock p l = some b
  | [], h => by rcases h with ⟨b, hb, _⟩; cases hb
  | b0 :: bs, h => by
      rcases h with ⟨b, hb, hp⟩
      unfold findBlock
      split
      · rename_i h0
        exact ⟨b0, by simp⟩
      · rename_i h0
        -- `b ≠ b0` from `b0.p ≠ p`
        have hb' : b ∈ bs := by
          rcases List.mem_cons.mp hb with rfl | hmem
          · exact absurd hp h0
          · exact hmem
        exact findBlock_isSome ⟨b, hb', hp⟩

/-- A case entry retrieved from the dense table: profile, raw multiset states,
cell index, and certificate (direct LP dual or support-branch tree). -/
structure CaseEntry where
  p : List Nat
  raw : List (Nat × Nat × Nat × Nat)
  cell : Nat
  cert : Cert
  deriving Repr

/-- Clean computable lookup for the certificate of `(profile, cell)`. -/
def lookupCert (p : List Nat) (cell : Nat) : Option CaseEntry :=
  match findBlock p allBlocks with
  | none => none
  | some b =>
      match nth? b.certs cell with
      | none => none
      | some cert =>
          some { p := b.p, raw := b.raw, cell := cell, cert := cert }

/-- Re-check a retrieved entry (used by the soundness theorem). -/
def checkEntry (e : CaseEntry) : Bool :=
  match e.p with
  | [p1, p2, p3, p4, p5] =>
      checkCert p1 p2 p3 p4 p5 e.raw (cellAt e.cell) e.cert
  | _ => false


/-- Default certificate used to turn an in-range index existence into a value. -/
def defaultCert : Cert := Cert.lp 0 [] [] []

theorem checkCerts_get? (p1 p2 p3 p4 p5 : Nat)
    (raw : List (Nat × Nat × Nat × Nat)) :
    ∀ (cs : List Cell) (certs : List Cert) (k : Nat) (c : Cell) (cert : Cert),
      checkCerts p1 p2 p3 p4 p5 raw cs certs = true →
      nth? cs k = some c →
      nth? certs k = some cert →
      checkCert p1 p2 p3 p4 p5 raw c cert = true := by
  intro cs
  induction cs with
  | nil =>
      intro certs k c cert h hc hcert
      simp [nth?] at hc
  | cons c0 cs ih =>
      intro certs k c cert h hc hcert
      cases certs with
      | nil => simp [nth?] at hcert
      | cons cert0 rest =>
          cases k with
          | zero =>
              simp only [nth?, List.getElem?_cons_zero, Option.some.injEq] at hc hcert
              subst c; subst cert
              simp only [checkCerts, Bool.and_eq_true] at h
              exact h.1
          | succ k =>
              simp only [nth?, List.getElem?_cons_succ] at hc hcert
              simp only [checkCerts, Bool.and_eq_true] at h
              exact ih rest k c cert h.2 hc hcert

theorem checkBlock_props {b : Block} (h : checkBlock b = true) :
    ∃ p1 p2 p3 p4 p5 : Nat,
      b.p = [p1, p2, p3, p4, p5] ∧
      1 ≤ p1 ∧
      (p1 + p2 + p3 + p4 + p5 = 3 ∨
       p1 + p2 + p3 + p4 + p5 = 4 ∨
       p1 + p2 + p3 + p4 + p5 = 5) ∧
      b.raw = rawStates p1 p2 p3 p4 p5 ∧
      b.certs.length = 24 ∧
      checkCerts p1 p2 p3 p4 p5 b.raw cells b.certs = true := by
  unfold checkBlock at h
  split at h
  · rename_i p1 p2 p3 p4 p5 hp
    rw [Bool.and_eq_true] at h
    repeat' rw [Bool.and_eq_true] at h
    simp only [decide_eq_true_eq] at h
    have hraw : b.raw = rawStates p1 p2 p3 p4 p5 :=
      beq_iff_eq.mp h.1.1.2
    have hcond := h.1.1.1.2
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcond
    rcases hcond with (h3 | h4) | h5
    · have h3' : p1 + p2 + p3 + p4 + p5 = 3 := by
        simpa [nOf5] using decide_eq_true_eq.mp h3
      refine ⟨p1, p2, p3, p4, p5, hp, h.1.1.1.1, Or.inl h3', hraw, ?_, h.2⟩
      exact Nat.eq_of_beq_eq_true h.1.2
    · have h4' : p1 + p2 + p3 + p4 + p5 = 4 := by
        simpa [nOf5] using decide_eq_true_eq.mp h4
      refine ⟨p1, p2, p3, p4, p5, hp, h.1.1.1.1, Or.inr (Or.inl h4'), hraw, ?_, h.2⟩
      exact Nat.eq_of_beq_eq_true h.1.2
    · have h5' : p1 + p2 + p3 + p4 + p5 = 5 := by
        simpa [nOf5] using decide_eq_true_eq.mp h5
      refine ⟨p1, p2, p3, p4, p5, hp, h.1.1.1.1, Or.inr (Or.inr h5'), hraw, ?_, h.2⟩
      exact Nat.eq_of_beq_eq_true h.1.2
  · simp at h

theorem checkBlock_certAt {b : Block} (hb : checkBlock b = true)
    {cell : Nat} {cert : Cert} (hc : nth? b.certs cell = some cert) :
    (match b.p with
     | [p1, p2, p3, p4, p5] =>
         checkCert p1 p2 p3 p4 p5 b.raw (cellAt cell) cert
     | _ => false) = true := by
  rcases checkBlock_props hb with ⟨p1, p2, p3, p4, p5, hp, _, _, _, hlen, hcerts⟩
  rw [hp]
  have hlt : cell < 24 := by
    have := nth?_some_lt hc
    rw [hlen] at this
    exact this
  have hcells : nth? cells cell = some (cellAt cell) := nth?_cells_of_lt hlt
  exact checkCerts_get? p1 p2 p3 p4 p5 b.raw cells b.certs cell
    (cellAt cell) cert hcerts hcells hc

/-- Full invariant carried by a successfully looked-up case entry: its
profile is a valid `n ∈ {3,4,5}` five-tuple (`p_6 = 0`), its raw multiset
state is exactly `rawStates p`, its cell index is `< 24`, and its
certificate checks. -/
def CaseValid (e : CaseEntry) : Prop :=
  ∃ p1 p2 p3 p4 p5 : Nat,
    e.p = [p1, p2, p3, p4, p5] ∧
    1 ≤ p1 ∧
    (p1 + p2 + p3 + p4 + p5 = 3 ∨
     p1 + p2 + p3 + p4 + p5 = 4 ∨
     p1 + p2 + p3 + p4 + p5 = 5) ∧
    e.raw = rawStates p1 p2 p3 p4 p5 ∧
    e.cell < 24

theorem lookup_valid {p : List Nat} {cell : Nat} {e : CaseEntry}
    (h : lookupCert p cell = some e) : checkEntry e = true := by
  unfold lookupCert at h
  cases hfb : findBlock p allBlocks with
  | none =>
      rw [hfb] at h
      cases h
  | some b =>
      rw [hfb] at h
      dsimp only at h
      cases hcc : nth? b.certs cell with
      | none =>
          rw [hcc] at h
          cases h
      | some cert =>
          rw [hcc] at h
          have he : e = { p := b.p, raw := b.raw, cell := cell, cert := cert } := by
            injection h with h'
            exact h'.symm
          subst e
          have hbmem : b ∈ allBlocks := (findBlock_some hfb).1
          have hb : checkBlock b = true :=
            (List.all_eq_true.mp allBlocks_ok) b hbmem
          have hcert := checkBlock_certAt hb hcc
          unfold checkEntry
          exact hcert

theorem lookup_cases_valid {p : List Nat} {cell : Nat} {e : CaseEntry}
    (h : lookupCert p cell = some e) : CaseValid e ∧ checkEntry e = true := by
  unfold lookupCert at h
  cases hfb : findBlock p allBlocks with
  | none =>
      rw [hfb] at h
      cases h
  | some b =>
      rw [hfb] at h
      dsimp only at h
      cases hcc : nth? b.certs cell with
      | none =>
          rw [hcc] at h
          cases h
      | some cert =>
          rw [hcc] at h
          have he : e = { p := b.p, raw := b.raw, cell := cell, cert := cert } := by
            injection h with h'
            exact h'.symm
          subst e
          have hbmem : b ∈ allBlocks := (findBlock_some hfb).1
          have hb : checkBlock b = true :=
            (List.all_eq_true.mp allBlocks_ok) b hbmem
          rcases checkBlock_props hb with
            ⟨p1, p2, p3, p4, p5, hpform, hp1, hsum, hraw, hlen, hcerts⟩
          have hcelllt : cell < 24 := by
            rw [← hlen]
            exact nth?_some_lt hcc
          have hcert := checkBlock_certAt hb hcc
          have hcheck : checkEntry
              { p := b.p, raw := b.raw, cell := cell, cert := cert } = true := by
            unfold checkEntry
            exact hcert
          refine ⟨?_, hcheck⟩
          exact ⟨p1, p2, p3, p4, p5, hpform, hp1, hsum, hraw, hcelllt⟩

theorem lookup_complete {p : List Nat} (hp : p ∈ allProfiles)
    {cell : Nat} (hcell : cell < 24) :
    ∃ e : CaseEntry,
      lookupCert p cell = some e ∧ e.p = p ∧ e.cell = cell ∧
        CaseValid e ∧ checkEntry e = true := by
  have hp' : p ∈ allBlocks.map (fun b => b.p) := by
    rw [blocks_profiles]; exact hp
  rcases List.mem_map.mp hp' with ⟨b0, hb0mem, hb0p⟩
  rcases findBlock_isSome (l := allBlocks) ⟨b0, hb0mem, hb0p⟩ with ⟨b, hfb⟩
  have hbprop := findBlock_some hfb
  have hb_p : b.p = p := hbprop.2
  have hbmem : b ∈ allBlocks := hbprop.1
  have hbcheck : checkBlock b = true :=
    (List.all_eq_true.mp allBlocks_ok) b hbmem
  rcases checkBlock_props hbcheck with
    ⟨p1, p2, p3, p4, p5, hpform, hp1, hsum, hraw, hlen, hcerts⟩
  have hlt : cell < b.certs.length := by rw [hlen]; exact hcell
  let cert := nthD defaultCert b.certs cell
  have hcert : nth? b.certs cell = some cert :=
    nth?_eq_some_nthD_of_lt defaultCert b.certs cell hlt
  let e : CaseEntry :=
    { p := b.p, raw := b.raw, cell := cell, cert := cert }
  have hlook : lookupCert p cell = some e := by
    unfold lookupCert
    rw [hfb]
    dsimp only
    rw [hcert]
  have hvalid := (lookup_cases_valid hlook).1
  refine ⟨e, hlook, ?_, rfl, hvalid, lookup_valid hlook⟩
  · exact hb_p

theorem mem_profilesOf (n a b c d e : Nat) (ha : 1 ≤ a)
    (hsum : a + b + c + d + e = n) :
    [a, b, c, d, e] ∈ profilesOf n := by
  unfold profilesOf
  rw [List.mem_flatMap]
  refine ⟨a - 1, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have hp1 : a - 1 + 1 = a := by omega
    rw [hp1]
    rw [List.mem_flatMap]
    refine ⟨b, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · rw [List.mem_flatMap]
      refine ⟨c, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · rw [List.mem_map]
        refine ⟨d, ?_, ?_⟩
        · rw [List.mem_range]; omega
        · have he : n - a - b - c - d = e := by omega
          rw [he]

theorem mem_allProfiles {a b c d e : Nat} (ha : 1 ≤ a)
    (hsum : a + b + c + d + e = 3 ∨
            a + b + c + d + e = 4 ∨
            a + b + c + d + e = 5) :
    [a, b, c, d, e] ∈ allProfiles := by
  unfold allProfiles
  rw [List.mem_append, List.mem_append]
  rcases hsum with h3 | h4 | h5
  · exact Or.inl (Or.inl (mem_profilesOf 3 a b c d e ha h3))
  · exact Or.inl (Or.inr (mem_profilesOf 4 a b c d e ha h4))
  · exact Or.inr (mem_profilesOf 5 a b c d e ha h5)



/-- Whether a certificate is one of the support-branch trees (as opposed to
a direct LP dual). -/
def Cert.isTree : Cert → Bool
  | Cert.lp _ _ _ _ => false
  | Cert.tree _ => true

def Cert.isLP : Cert → Bool
  | Cert.lp _ _ _ _ => true
  | Cert.tree _ => false

/-- Full coverage statement for all `n = 3,4,5` profiles (`p_6 = 0`) and
all 24 cells: the lookup returns a checked certificate entry. -/
theorem certificate_coverage {a b c d e : Nat} (ha : 1 ≤ a)
    (hsum : a + b + c + d + e = 3 ∨
            a + b + c + d + e = 4 ∨
            a + b + c + d + e = 5)
    (cell : Nat) (hcell : cell < 24) :
    ∃ entry : CaseEntry,
      lookupCert [a, b, c, d, e] cell = some entry ∧
      entry.p = [a, b, c, d, e] ∧ entry.cell = cell ∧
      entry.raw = rawStates a b c d e ∧
      CaseValid entry ∧ checkEntry entry = true := by
  rcases lookup_complete (mem_allProfiles ha hsum) hcell with
    ⟨entry, hlook, hp, hcellEq, hvalid, hcheck⟩
  have hraw : entry.raw = rawStates a b c d e := by
    rcases hvalid with ⟨p1, p2, p3, p4, p5, hpform, hp1, hsum5, hrawp, _⟩
    have hlist : [p1, p2, p3, p4, p5] = [a, b, c, d, e] := by
      rw [← hpform, hp]
    injection hlist with h1 htail1
    injection htail1 with h2 htail2
    injection htail2 with h3 htail3
    injection htail3 with h4 htail4
    injection htail4 with h5 _
    rw [h1, h2, h3, h4, h5] at hrawp
    exact hrawp
  exact ⟨entry, hlook, hp, hcellEq, hraw, hvalid, hcheck⟩

/-- A much-used corollary: every lookup that succeeds returns a passing
entry. -/
theorem lookupCert_sound {p : List Nat} {cell : Nat} {e : CaseEntry}
    (h : lookupCert p cell = some e) : checkEntry e = true :=
  lookup_valid h



theorem allProfiles_length : allProfiles.length = 120 := by
  have h := congrArg List.length blocks_profiles
  rw [List.length_map] at h
  have hb : allBlocks.length = 120 := by rfl
  rw [hb] at h
  exact h.symm

def countTreeCerts : List Cert → Nat
  | [] => 0
  | c :: cs => (if c.isTree then 1 else 0) + countTreeCerts cs

def countLPCerts : List Cert → Nat
  | [] => 0
  | c :: cs => (if c.isLP then 1 else 0) + countLPCerts cs

def totalTree : List Block → Nat
  | [] => 0
  | b :: bs => countTreeCerts b.certs + totalTree bs

def totalLP : List Block → Nat
  | [] => 0
  | b :: bs => countLPCerts b.certs + totalLP bs

def totalCerts : List Block → Nat
  | [] => 0
  | b :: bs => b.certs.length + totalCerts bs

set_option maxRecDepth 1000000
theorem total_certs_eq : totalCerts allBlocks = 2880 := by rfl
theorem total_tree_eq : totalTree allBlocks = 12 := by rfl
theorem total_lp_eq : totalLP allBlocks = 2868 := by rfl

end GeneralProfilesQ7Small
