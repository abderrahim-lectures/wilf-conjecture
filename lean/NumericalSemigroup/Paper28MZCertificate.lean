import NumericalSemigroup.AperyCertificate

/-!
# Paper 28, Proposition `prop:mzcertificate`

Kernel-checked finite certificate for Maugeri–Zito Example 3.8 (`S_{23}`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Paper28
namespace MZCertificate

open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

abbrev Pt := ℕ × ℕ
attribute [local instance] Classical.propDecidable

def c23 : Pt := (20, 14)

def small23 : List Pt :=
  [(0,0),(4,3),(8,6),(8,9),(8,11),(8,12),(8,13),(8,14),(9,6),
   (12,9),(12,11),(12,12),(12,13),(12,14),(13,9),(13,11),
   (15,9),(16,12),(16,13),(16,14),(17,12),(17,13),(17,14),
   (18,12),(18,13),(19,12),(20,14)]

def clamp (c p : Pt) : Pt := (min p.1 c.1, min p.2 c.2)

def inSmall23 (p : Pt) : Bool := small23.any (fun q => q == p)

def S23 (p : Pt) : Prop := inSmall23 (clamp c23 p) = true

lemma inSmall23_iff {p : Pt} : inSmall23 p = true ↔ p ∈ small23 := by
  unfold inSmall23
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [beq_iff_eq] at h
    subst h
    exact hq
  · intro hp
    exact ⟨p, hp, by simp⟩

lemma S23_iff_clamp_mem {p : Pt} :
    S23 p ↔ clamp c23 p ∈ small23 := by
  unfold S23
  exact inSmall23_iff

def minC (p q : Pt) : Pt := (min p.1 q.1, min p.2 q.2)
def addC (p q : Pt) : Pt := clamp c23 (p.1 + q.1, p.2 + q.2)

lemma clamp_min (p q : Pt) :
    clamp c23 (minC p q) = minC (clamp c23 p) (clamp c23 q) := by
  apply Prod.ext <;> simp [clamp, minC, c23] <;> omega

lemma clamp_add (p q : Pt) :
    addC p q = addC (clamp c23 p) (clamp c23 q) := by
  apply Prod.ext <;> simp [addC, clamp, c23] <;> omega

def closedCheck : Bool :=
  small23.all (fun p => small23.all (fun q => inSmall23 (addC p q)))

def minCheck : Bool :=
  small23.all (fun p => small23.all (fun q => inSmall23 (minC p q)))

def localCheck : Bool :=
  small23.all (fun p => (!(p.1 == 0 || p.2 == 0)) || (p == (0,0)))

def x20Check : Bool :=
  small23.all (fun p => (!(p.1 == 20)) || (p.2 == 14))

def g3Check : Bool :=
  small23.all (fun p => small23.all (fun q =>
    let skip := (p == q) && (p.1 < 20) && (p.2 < 14)
    if skip then true
    else if p.1 == q.1 then
      if p.1 < 20 then
        small23.any (fun e => e.1 > p.1 && e.2 == min p.2 q.2)
      else true
    else if p.2 == q.2 then
      if p.2 < 14 then
        small23.any (fun e => e.2 > p.2 && e.1 == min p.1 q.1)
      else true
    else true))

lemma closedCheck_true : closedCheck = true := by decide
lemma minCheck_true : minCheck = true := by decide
lemma localCheck_true : localCheck = true := by decide
lemma x20Check_true : x20Check = true := by decide
lemma g3Check_true : g3Check = true := by decide

lemma small23_closed {p q : Pt} (hp : p ∈ small23) (hq : q ∈ small23) :
    inSmall23 (addC p q) = true := by
  have h := List.all_eq_true.mp closedCheck_true p hp
  exact List.all_eq_true.mp h q hq

lemma small23_min {p q : Pt} (hp : p ∈ small23) (hq : q ∈ small23) :
    inSmall23 (minC p q) = true := by
  have h := List.all_eq_true.mp minCheck_true p hp
  exact List.all_eq_true.mp h q hq

lemma S23_add {p q : Pt} (hp : S23 p) (hq : S23 q) :
    S23 (p.1 + q.1, p.2 + q.2) := by
  rw [S23_iff_clamp_mem] at hp hq ⊢
  have h := small23_closed hp hq
  rw [inSmall23_iff] at h
  have hclamp : clamp c23 (p.1 + q.1, p.2 + q.2) =
      clamp c23 ((clamp c23 p).1 + (clamp c23 q).1,
        (clamp c23 p).2 + (clamp c23 q).2) := by
    simpa [addC] using clamp_add p q
  rw [hclamp]
  exact h

lemma S23_min {p q : Pt} (hp : S23 p) (hq : S23 q) : S23 (minC p q) := by
  rw [S23_iff_clamp_mem] at hp hq ⊢
  have h := small23_min hp hq
  rw [inSmall23_iff] at h
  rw [clamp_min]
  exact h

lemma S23_zero : S23 (0,0) := by
  rw [S23_iff_clamp_mem]; decide

lemma S23_tail {p : Pt} (h1 : 20 ≤ p.1) (h2 : 14 ≤ p.2) : S23 p := by
  rw [S23_iff_clamp_mem]
  have hc : clamp c23 p = (20,14) := by
    apply Prod.ext <;> simp [clamp, c23] <;> omega
  rw [hc]; decide

lemma S23_local {p : Pt} (hp : S23 p) (h : p.1 = 0 ∨ p.2 = 0) : p = (0,0) := by
  have hck : inSmall23 (clamp c23 p) = true := hp
  have hmem : clamp c23 p ∈ small23 := inSmall23_iff.1 hck
  have hcl := List.all_eq_true.mp localCheck_true (clamp c23 p) hmem
  have hcl' : ((clamp c23 p).1 ≠ 0 ∧ (clamp c23 p).2 ≠ 0) ∨
      clamp c23 p = (0,0) := by
    simpa [localCheck, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] using hcl
  have hcp0 : clamp c23 p = (0,0) := by
    rcases hcl' with hne | heq
    · exfalso
      rcases h with h1 | h2
      · apply hne.1
        simp [clamp, c23, h1]
      · apply hne.2
        simp [clamp, c23, h2]
    · exact heq
  have hcp1 : min p.1 20 = 0 := congrArg Prod.fst hcp0
  have hcp2 : min p.2 14 = 0 := congrArg Prod.snd hcp0
  rcases h with h1 | h2
  · rw [Nat.min_eq_zero_iff] at hcp2
    have hp2 : p.2 = 0 := by omega
    exact Prod.ext h1 hp2
  · rw [Nat.min_eq_zero_iff] at hcp1
    have hp1 : p.1 = 0 := by omega
    exact Prod.ext hp1 h2

lemma small23_bounds {e : Pt} (he : e ∈ small23) : e.1 ≤ 20 ∧ e.2 ≤ 14 := by
  have hbox : small23.all (fun z => (z.1 ≤ 20) && (z.2 ≤ 14)) = true := by decide
  have hb := List.all_eq_true.mp hbox e he
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hb

lemma small23_x20 {e : Pt} (he : e ∈ small23) (h : e.1 = 20) : e.2 = 14 := by
  have hx := List.all_eq_true.mp x20Check_true e he
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_false_iff_not, beq_iff_eq] at hx
  rcases hx with hnot | heq
  · omega
  · exact heq

lemma S23_ge20_second {p : Pt} (hp : S23 p) (h1 : 20 ≤ p.1) : 14 ≤ p.2 := by
  have hmem : clamp c23 p ∈ small23 := (S23_iff_clamp_mem).1 hp
  have hc1 : (clamp c23 p).1 = 20 := by simp [clamp, c23]; omega
  have hc2 : (clamp c23 p).2 = 14 := small23_x20 hmem hc1
  have hmin : min p.2 14 = 14 := hc2
  by_contra hnot
  have hlt : p.2 < 14 := by omega
  have heq : min p.2 14 = p.2 := Nat.min_eq_left (by omega)
  omega

/-- Witness extraction from the finite `(G3)` check when the shared
coordinate is below the conductor. -/
lemma g3_small_witness_first {p q : Pt} (hp : p ∈ small23) (hq : q ∈ small23)
    (h : p.1 = q.1) (hlt : p.1 < 20) (hnotskip : p ≠ q ∨ p.2 = 14) :
    ∃ e ∈ small23, e.1 > p.1 ∧ e.2 = min p.2 q.2 := by
  have hh := List.all_eq_true.mp g3Check_true p hp
  have hh := List.all_eq_true.mp hh q hq
  rcases hnotskip with hne | h214
  · have hneB : (p == q) = false := beq_eq_false_iff_ne.mpr hne
    have hshape : 20 ≤ q.1 ∨ ∃ a, (a, min p.2 q.2) ∈ small23 ∧ q.1 < a := by
      simpa [g3Check, h, hlt, hneB] using hh
    rcases hshape with hge | ⟨a, ha, halt⟩
    · omega
    · exact ⟨(a, min p.2 q.2), ha, by omega, rfl⟩
  · by_cases heq : p = q
    · subst heq
      have hshape : 20 ≤ p.1 ∨ ∃ a, (a, p.2) ∈ small23 ∧ p.1 < a := by
        simpa [g3Check, h214] using hh
      rcases hshape with hge | ⟨a, ha, halt⟩
      · omega
      · exact ⟨(a, p.2), ha, halt, by simp⟩
    · have hneB : (p == q) = false := beq_eq_false_iff_ne.mpr heq
      have hshape : 20 ≤ q.1 ∨ ∃ a, (a, min p.2 q.2) ∈ small23 ∧ q.1 < a := by
        simpa [g3Check, h, hlt, hneB] using hh
      rcases hshape with hge | ⟨a, ha, halt⟩
      · omega
      · exact ⟨(a, min p.2 q.2), ha, by omega, rfl⟩

lemma min_min_14 (a b : ℕ) : min (min a 14) (min b 14) = min (min a b) 14 := by
  omega

lemma S23_g3_first {p q : Pt} (hp : S23 p) (hq : S23 q)
    (hpq : p ≠ q) (h : p.1 = q.1) :
    ∃ e, S23 e ∧ e.1 > p.1 ∧ e.2 = min p.2 q.2 := by
  by_cases hge : 20 ≤ p.1
  · have hp2 : 14 ≤ p.2 := S23_ge20_second hp hge
    have hq2 : 14 ≤ q.2 := by
      have hq1ge : 20 ≤ q.1 := by rw [← h]; exact hge
      exact S23_ge20_second hq hq1ge
    refine ⟨(p.1 + 1, min p.2 q.2), ?_, by omega, rfl⟩
    apply S23_tail
    · omega
    · omega
  · have hlt : p.1 < 20 := by omega
    have hp_mem : clamp c23 p ∈ small23 := (S23_iff_clamp_mem).1 hp
    have hq_mem : clamp c23 q ∈ small23 := (S23_iff_clamp_mem).1 hq
    have hcp1 : (clamp c23 p).1 = p.1 := by simp [clamp, c23]; omega
    have hcq1 : (clamp c23 q).1 = q.1 := by simp [clamp, c23]; omega
    have hnotskip : clamp c23 p ≠ clamp c23 q ∨ (clamp c23 p).2 = 14 := by
      by_cases hcpq : clamp c23 p = clamp c23 q
      · right
        by_contra hneq14
        have hp2lt : p.2 < 14 := by
          by_contra hnot
          have h14 : 14 ≤ p.2 := by omega
          have hmin : min p.2 14 = 14 := Nat.min_eq_right h14
          have heq2 : (clamp c23 p).2 = 14 := by simpa [clamp, c23] using hmin
          exact hneq14 heq2
        have hq2lt : q.2 < 14 := by
          have hminpq : min p.2 14 = min q.2 14 := by
            simpa [clamp, c23] using congrArg Prod.snd hcpq
          by_contra hnot
          have h14 : 14 ≤ q.2 := by omega
          have hmin : min q.2 14 = 14 := Nat.min_eq_right h14
          have heq2 : (clamp c23 p).2 = 14 := by
            simpa [clamp, c23, hmin] using hminpq
          exact hneq14 heq2
        have hp2 : p.2 = (clamp c23 p).2 := by simp [clamp, c23]; omega
        have hq2 : q.2 = (clamp c23 q).2 := by simp [clamp, c23]; omega
        have h2eq : p.2 = q.2 := by rw [hp2, hq2, hcpq]
        exact hpq (Prod.ext h h2eq)
      · left; exact hcpq
    have hw := g3_small_witness_first hp_mem hq_mem (by rw [hcp1, hcq1, h]) (by rw [hcp1]; exact hlt) hnotskip
    rcases hw with ⟨e, he, he1, he2⟩
    refine ⟨(e.1, min p.2 q.2), ?_, ?_, rfl⟩
    · rw [S23_iff_clamp_mem]
      have he_coords := small23_bounds he
      have hclamp : clamp c23 (e.1, min p.2 q.2) = e := by
        apply Prod.ext
        · change min e.1 20 = e.1
          exact Nat.min_eq_left he_coords.1
        · have he2' : e.2 = min (min p.2 q.2) 14 := by
            rw [he2]
            change min (min p.2 14) (min q.2 14) = min (min p.2 q.2) 14
            exact min_min_14 p.2 q.2
          change min (min p.2 q.2) 14 = e.2
          exact he2'.symm
      rw [hclamp]; exact he
    · simpa [hcp1] using he1

lemma g3_small_witness_second {p q : Pt} (hp : p ∈ small23) (hq : q ∈ small23)
    (h : p.2 = q.2) (hlt : p.2 < 14) (hnotskip : p ≠ q ∨ p.1 = 20) :
    ∃ e ∈ small23, e.2 > p.2 ∧ e.1 = min p.1 q.1 := by
  have hpneq : p ≠ q := by
    intro heq
    subst heq
    rcases hnotskip with hne | h120
    · exact hne rfl
    · have h14 := small23_x20 hp h120
      omega
  have hne1 : p.1 ≠ q.1 := by
    intro h1
    exact hpneq (Prod.ext h1 h)
  have hh := List.all_eq_true.mp g3Check_true p hp
  have hh := List.all_eq_true.mp hh q hq
  have hshape : 14 ≤ q.2 ∨
      ∃ b, (min p.1 q.1, b) ∈ small23 ∧ q.2 < b := by
    simpa [g3Check, h, hlt, beq_eq_false_iff_ne.mpr hpneq,
      beq_eq_false_iff_ne.mpr hne1] using hh
  rcases hshape with hge | ⟨b, hb, hblt⟩
  · omega
  · exact ⟨(min p.1 q.1, b), hb, by omega, rfl⟩

lemma S23_g3_second {p q : Pt} (hp : S23 p) (hq : S23 q)
    (hpq : p ≠ q) (h : p.2 = q.2) :
    ∃ e, S23 e ∧ e.2 > p.2 ∧ e.1 = min p.1 q.1 := by
  by_cases hge : 14 ≤ p.2
  · have hmin_mem : minC (clamp c23 p) (clamp c23 q) ∈ small23 := by
      have hck : inSmall23 (minC (clamp c23 p) (clamp c23 q)) = true := by
        apply small23_min
        · exact (S23_iff_clamp_mem).1 hp
        · exact (S23_iff_clamp_mem).1 hq
      exact inSmall23_iff.1 hck
    refine ⟨(min p.1 q.1, p.2 + 1), ?_, by omega, rfl⟩
    rw [S23_iff_clamp_mem]
    have hclamp : clamp c23 (min p.1 q.1, p.2 + 1) =
        minC (clamp c23 p) (clamp c23 q) := by
      apply Prod.ext
      · simp [clamp, minC, c23]
      · simp [clamp, minC, c23]; omega
    rw [hclamp]; exact hmin_mem
  · have hlt : p.2 < 14 := by omega
    have hp_mem : clamp c23 p ∈ small23 := (S23_iff_clamp_mem).1 hp
    have hq_mem : clamp c23 q ∈ small23 := (S23_iff_clamp_mem).1 hq
    have hcp2 : (clamp c23 p).2 = p.2 := by simp [clamp, c23]; omega
    have hcq2 : (clamp c23 q).2 = q.2 := by simp [clamp, c23]; omega
    have hp1lt : p.1 < 20 := by
      by_contra hnot
      have hp20 : (clamp c23 p).1 = 20 := by simp [clamp, c23]; omega
      have hy := small23_x20 hp_mem hp20
      rw [hcp2] at hy
      omega
    have hq1lt : q.1 < 20 := by
      by_contra hnot
      have hq20 : (clamp c23 q).1 = 20 := by simp [clamp, c23]; omega
      have hy := small23_x20 hq_mem hq20
      rw [hcq2] at hy
      omega
    have hnotskip : clamp c23 p ≠ clamp c23 q ∨ (clamp c23 p).1 = 20 := by
      by_cases hcpq : clamp c23 p = clamp c23 q
      · exfalso
        have h1eq : p.1 = q.1 := by
          have hmin1 : min p.1 20 = min q.1 20 := by
            simpa [clamp, c23] using congrArg Prod.fst hcpq
          omega
        exact hpq (Prod.ext h1eq h)
      · exact Or.inl hcpq
    have hw := g3_small_witness_second hp_mem hq_mem
      (by rw [hcp2, hcq2]; exact h) (by rw [hcp2]; exact hlt) hnotskip
    rcases hw with ⟨e, he, he2, he1⟩
    have he2' : p.2 < e.2 := by rwa [hcp2] at he2
    have he1' : e.1 = min p.1 q.1 := by
      have hcp1eq : (clamp c23 p).1 = p.1 := by simp [clamp, c23]; omega
      have hcq1eq : (clamp c23 q).1 = q.1 := by simp [clamp, c23]; omega
      rw [he1, hcp1eq, hcq1eq]
    refine ⟨(min p.1 q.1, e.2), ?_, ?_, rfl⟩
    · rw [S23_iff_clamp_mem]
      have he_coords := small23_bounds he
      have hclamp : clamp c23 (min p.1 q.1, e.2) = e := by
        apply Prod.ext
        · change min (min p.1 q.1) 20 = e.1
          rw [he1']
          exact Nat.min_eq_left (by omega)
        · change min e.2 14 = e.2
          exact Nat.min_eq_left he_coords.2
      rw [hclamp]; exact he
    · simpa using he2'

/-- Local good semigroup predicate (Maugeri–Zito Definition 1.1). -/
def IsLocalGoodSemigroup (S : Set Pt) : Prop :=
  (0,0) ∈ S ∧
  (∀ p ∈ S, ∀ q ∈ S, (p.1 + q.1, p.2 + q.2) ∈ S) ∧
  (∃ δ : Pt, ∀ p : Pt, δ.1 ≤ p.1 → δ.2 ≤ p.2 → p ∈ S) ∧
  (∀ p ∈ S, ∀ q ∈ S, minC p q ∈ S) ∧
  (∀ p ∈ S, p ≠ (0,0) → p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 = q.1 → p.2 ≠ q.2 →
    ∃ e ∈ S, e.1 > p.1 ∧ e.2 = min p.2 q.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 = q.2 → p.1 ≠ q.1 →
    ∃ e ∈ S, e.2 > p.2 ∧ e.1 = min p.1 q.1)

theorem S23_good : IsLocalGoodSemigroup {p : Pt | S23 p} := by
  refine ⟨S23_zero, ?_, ⟨(20,14), ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact S23_add hp hq
  · intro p h1 h2
    exact S23_tail h1 h2
  · intro p hp q hq
    exact S23_min hp hq
  · intro p hp hne
    constructor
    · intro hp1
      exact hne (S23_local hp (Or.inl hp1))
    · intro hp2
      exact hne (S23_local hp (Or.inr hp2))
  · intro p hp q hq hpq h1 h2ne
    exact S23_g3_first hp hq hpq h1
  · intro p hp q hq hpq h2 h1ne
    exact S23_g3_second hp hq hpq h2


/-! ## Conductor, length, genus and multiplicity vector -/

lemma S23_conductor_min {d : Pt}
    (hd : ∀ p : Pt, d.1 ≤ p.1 → d.2 ≤ p.2 → S23 p) :
    20 ≤ d.1 ∧ 14 ≤ d.2 := by
  constructor
  · by_contra hnot
    have hd1 : d.1 ≤ 19 := by omega
    let p : Pt := (19, max d.2 14)
    have hp : S23 p := hd p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have hcl : clamp c23 p = (19, 14) := by
      apply Prod.ext <;> simp [clamp, c23, p] <;> omega
    rw [S23_iff_clamp_mem, hcl] at hp
    have : (19, 14) ∉ small23 := by decide
    exact this hp
  · by_contra hnot
    have hd2 : d.2 ≤ 13 := by omega
    let p : Pt := (max d.1 20, 13)
    have hp : S23 p := hd p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have hcl : clamp c23 p = (20, 13) := by
      apply Prod.ext <;> simp [clamp, c23, p] <;> omega
    rw [S23_iff_clamp_mem, hcl] at hp
    have : (20, 13) ∉ small23 := by decide
    exact this hp

/-- The conductor of `S_{23}` is `(20,14)`. -/
theorem S23_conductor :
    (∀ p : Pt, 20 ≤ p.1 → 14 ≤ p.2 → S23 p) ∧
    (∀ d : Pt, (∀ p : Pt, d.1 ≤ p.1 → d.2 ≤ p.2 → S23 p) →
      20 ≤ d.1 ∧ 14 ≤ d.2) :=
  ⟨fun p h1 h2 => S23_tail h1 h2, fun d hd => S23_conductor_min hd⟩

/-- Row-nonemptiness test for the finite small set. -/
def rowHas (a : ℕ) : Bool := small23.any (fun p => p.1 == a)

/-- Column-nonemptiness test for the finite small set. -/
def colHas (b : ℕ) : Bool := small23.any (fun p => p.2 == b)

lemma exists_row_iff {a : ℕ} (ha : a < 20) :
    (∃ b : ℕ, S23 (a, b)) ↔ rowHas a = true := by
  constructor
  · rintro ⟨b, hb⟩
    have hmem : clamp c23 (a, b) ∈ small23 := (S23_iff_clamp_mem).1 hb
    have hcl : clamp c23 (a, b) = (a, min b 14) := by
      apply Prod.ext <;> simp [clamp, c23] <;> omega
    rw [hcl] at hmem
    unfold rowHas
    rw [List.any_eq_true]
    exact ⟨(a, min b 14), hmem, by simp⟩
  · intro hrow
    unfold rowHas at hrow
    rw [List.any_eq_true] at hrow
    rcases hrow with ⟨p, hp, hbeq⟩
    rw [beq_iff_eq] at hbeq
    subst hbeq
    refine ⟨p.2, ?_⟩
    rw [S23_iff_clamp_mem]
    have hb := small23_bounds hp
    have hcl : clamp c23 (p.1, p.2) = p := by
      apply Prod.ext <;> simp [clamp, c23] <;> omega
    rw [hcl]; exact hp

lemma exists_col_iff {b : ℕ} (hb : b < 14) :
    (∃ a : ℕ, S23 (a, b)) ↔ colHas b = true := by
  constructor
  · rintro ⟨a, ha⟩
    have hmem : clamp c23 (a, b) ∈ small23 := (S23_iff_clamp_mem).1 ha
    have hcl : clamp c23 (a, b) = (min a 20, b) := by
      apply Prod.ext <;> simp [clamp, c23] <;> omega
    rw [hcl] at hmem
    unfold colHas
    rw [List.any_eq_true]
    exact ⟨(min a 20, b), hmem, by simp⟩
  · intro hcol
    unfold colHas at hcol
    rw [List.any_eq_true] at hcol
    rcases hcol with ⟨p, hp, hbeq⟩
    rw [beq_iff_eq] at hbeq
    subst hbeq
    refine ⟨p.1, ?_⟩
    rw [S23_iff_clamp_mem]
    have hbnd := small23_bounds hp
    have hcl : clamp c23 (p.1, p.2) = p := by
      apply Prod.ext <;> simp [clamp, c23] <;> omega
    rw [hcl]; exact hp

/-- Multiplicity vector `(4,3)`: coordinatewise minima of `S_{23} \ {0}`. -/
def multCheck : Bool :=
  small23.all (fun p => (p == (0,0)) || ((p.1 ≥ 4) && (p.2 ≥ 3)))

lemma multCheck_true : multCheck = true := by decide

lemma S23_multVec :
    (4,3) ∈ {p : Pt | S23 p} ∧
    (∀ p : Pt, S23 p → p ≠ (0,0) → 4 ≤ p.1 ∧ 3 ≤ p.2) := by
  constructor
  · change S23 (4,3)
    rw [S23_iff_clamp_mem]
    decide
  · intro p hp hne
    have hmem : clamp c23 p ∈ small23 := (S23_iff_clamp_mem).1 hp
    have hnotzero : clamp c23 p ≠ (0,0) := by
      intro hz
      have h1 : min p.1 20 = 0 := congrArg Prod.fst hz
      have h2 : min p.2 14 = 0 := congrArg Prod.snd hz
      rw [Nat.min_eq_zero_iff] at h1 h2
      have hp1 : p.1 = 0 := by omega
      have hp2 : p.2 = 0 := by omega
      exact hne (Prod.ext hp1 hp2)
    have hc := List.all_eq_true.mp multCheck_true (clamp c23 p) hmem
    simp only [Bool.or_eq_true, beq_eq_false_iff_ne, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    rcases hc with hzero | ⟨hx, hy⟩
    · exact False.elim (hnotzero (beq_iff_eq.mp hzero))
    · constructor
      · have hmin : min p.1 20 = (clamp c23 p).1 := rfl
        have : 4 ≤ min p.1 20 := by simpa [clamp, c23] using hx
        omega
      · have : 3 ≤ min p.2 14 := by simpa [clamp, c23] using hy
        omega

/-- The MZ length formula for a local good semigroup in `ℕ²` (the `d = 2`
case of Maugeri–Zito Proposition 1.6):
`ℓ = l_1 + l_2`, where `l_1` counts rows `a < c_1` meeting `S` and `l_2`
counts columns `b < c_2` of the slice `(c_1,b) ∈ S`. -/
noncomputable def mzLength (S : Set Pt) (c : Pt) : ℕ :=
  ((Finset.range c.1).filter (fun a => ∃ b : ℕ, (a, b) ∈ S)).card +
  ((Finset.range c.2).filter (fun b => (c.1, b) ∈ S)).card

/-- Slice column test at `x = 20` for the length formula. -/
def sliceColHas (b : ℕ) : Bool :=
  small23.any (fun p => (p.1 == 20) && (p.2 == b))

/-- Length vector `(l1,l2)` computed from the small elements. -/
def lengthVec23 : ℕ × ℕ :=
  (((List.range 20).filter rowHas).length,
   ((List.range 14).filter sliceColHas).length)

lemma lengthVec23_eq : lengthVec23 = (11, 0) := by decide

lemma mzLength_S23 : mzLength {p : Pt | S23 p} c23 = 11 := by
  have hf1 : (Finset.range 20).filter (fun a => ∃ b : ℕ, S23 (a, b)) =
      ((List.range 20).filter rowHas).toFinset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, (exists_row_iff ha).1 hb⟩
    · rintro ⟨ha, hrow⟩
      exact ⟨ha, (exists_row_iff ha).2 hrow⟩
  have hf2 : (Finset.range 14).filter (fun b => S23 ((20 : ℕ), b)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    rcases hb with ⟨hblt, hmem⟩
    have hmem' : clamp c23 ((20 : ℕ), b) ∈ small23 := (S23_iff_clamp_mem).1 hmem
    have hcl : clamp c23 ((20 : ℕ), b) = (20, b) := by
      apply Prod.ext <;> simp [clamp, c23] <;> omega
    rw [hcl] at hmem'
    have := small23_x20 hmem' rfl
    omega
  unfold mzLength c23
  dsimp only
  change ((Finset.range 20).filter (fun a => ∃ b : ℕ, S23 (a, b))).card +
    ((Finset.range 14).filter (fun b => S23 ((20 : ℕ), b))).card = 11
  rw [hf1, hf2, Finset.card_empty]
  have hc1 : ((List.range 20).filter rowHas).toFinset.card = 11 := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    decide
  rw [hc1]

/-- Genus `g(S) = c_S - ℓ(S)` (additivity of MZ distance). -/
noncomputable def mzGenus (S : Set Pt) (c : Pt) : ℕ :=
  c.1 + c.2 - mzLength S c

lemma mzGenus_S23 : mzGenus {p : Pt | S23 p} c23 = 23 := by
  unfold mzGenus
  rw [mzLength_S23]
  decide

lemma S23_invariants :
    (4,3) ∈ {p : Pt | S23 p} ∧
    (∀ p : Pt, S23 p → p = (0,0) ∨ (4 ≤ p.1 ∧ 3 ≤ p.2)) ∧
    mzLength {p : Pt | S23 p} c23 = 11 ∧
    mzGenus {p : Pt | S23 p} c23 = 23 ∧
    c23.1 + c23.2 = 34 := by
  refine ⟨S23_multVec.1, ?_, mzLength_S23, mzGenus_S23, by decide⟩
  intro p hp
  by_cases hzero : p = (0,0)
  · exact Or.inl hzero
  · exact Or.inr (S23_multVec.2 p hp hzero)


/-! ## The two numerical projections -/

def wT1L : List ℕ := [0, 9, 18, 15]
def repsT1 : List (List ℕ) := [[], [9], [9, 9], [15]]

def T1 : NS :=
  ofGenerators 4 (by norm_num) (by norm_num) [4, 9, 15]
    (by decide) (by decide) 15 (by norm_num) (by norm_num)

lemma checkT1 : checkApery 4 [4, 9, 15] 15 wT1L repsT1 = true := by decide

theorem aperyT1 : IsAperyTable T1 (fun r => wT1L.getD r 0) :=
  checkApery_sound 4 (by norm_num) (by norm_num) [4, 9, 15]
    (by decide) (by decide) 15 (by norm_num) (by norm_num) wT1L repsT1 checkT1

lemma multT1 : T1.mult = 4 :=
  mult_ofGenerators 4 (by norm_num) (by norm_num) [4, 9, 15]
    (by decide) (by decide) 15 (by norm_num) (by norm_num)

def wT1 : ℕ → ℕ := fun r => wT1L.getD r 0

lemma inMonoid4915_15_18 {n : ℕ} (h1 : 15 ≤ n) (h2 : n ≤ 18) :
    InMonoid [4, 9, 15] n := by
  interval_cases n
  · exact ⟨[15], by decide, by decide⟩
  · exact ⟨[4, 4, 4, 4], by decide, by decide⟩
  · exact ⟨[4, 4, 9], by decide, by decide⟩
  · exact ⟨[9, 9], by decide, by decide⟩

lemma inMonoid4915_of_ge15 : ∀ n : ℕ, 15 ≤ n → InMonoid [4, 9, 15] n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h18 : n ≤ 18
    · exact inMonoid4915_15_18 hn h18
    · have hprev := ih (n - 4) (by omega) (by omega : 15 ≤ n - 4)
      rcases hprev with ⟨l, hl, hsum⟩
      refine ⟨l ++ [4], ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hl g h
        · simp at h; subst h; decide
      · simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega

lemma mem_T1_iff (a : ℕ) : a ∈ T1 ↔ InMonoid [4, 9, 15] a := by
  have htab := mem_iff_table aperyT1 a
  constructor
  · intro ha
    change InMonoid [4, 9, 15] a ∨ 15 ≤ a at ha
    rcases ha with h | h
    · exact h
    · exact inMonoid4915_of_ge15 a h
  · intro h
    change InMonoid [4, 9, 15] a ∨ 15 ≤ a
    exact Or.inl h

lemma mem_T1_table (a : ℕ) : InMonoid [4, 9, 15] a ↔ wT1 (a % 4) ≤ a := by
  rw [← mem_T1_iff]
  rw [mem_iff_table aperyT1 a]
  rw [multT1]
  simp [wT1]

def proj1Check : Bool :=
  (List.range 20).all (fun a => rowHas a == decide (wT1 (a % 4) ≤ a))

lemma proj1Check_true : proj1Check = true := by decide

/-- First projection of `S_{23}` is the numerical semigroup `⟨4,9,15⟩`. -/
theorem projection1 :
    ∀ a : ℕ, (∃ b : ℕ, S23 (a, b)) ↔ InMonoid [4, 9, 15] a := by
  intro a
  by_cases ha20 : a < 20
  · rw [exists_row_iff ha20]
    have hchk := List.all_eq_true.mp proj1Check_true a (List.mem_range.mpr ha20)
    rw [beq_iff_eq] at hchk
    rw [hchk, decide_eq_true_eq]
    exact (mem_T1_table a).symm
  · have ha20' : 20 ≤ a := by omega
    constructor
    · intro _
      exact inMonoid4915_of_ge15 a (by omega)
    · intro _
      exact ⟨14, S23_tail ha20' (le_refl 14)⟩

def wT2L : List ℕ := [0, 13, 11]
def repsT2 : List (List ℕ) := [[], [13], [11]]

def T2 : NS :=
  ofGenerators 3 (by norm_num) (by norm_num) [3, 11, 13]
    (by decide) (by decide) 11 (by norm_num) (by norm_num)

lemma checkT2 : checkApery 3 [3, 11, 13] 11 wT2L repsT2 = true := by decide

theorem aperyT2 : IsAperyTable T2 (fun r => wT2L.getD r 0) :=
  checkApery_sound 3 (by norm_num) (by norm_num) [3, 11, 13]
    (by decide) (by decide) 11 (by norm_num) (by norm_num) wT2L repsT2 checkT2

lemma multT2 : T2.mult = 3 :=
  mult_ofGenerators 3 (by norm_num) (by norm_num) [3, 11, 13]
    (by decide) (by decide) 11 (by norm_num) (by norm_num)

def wT2 : ℕ → ℕ := fun r => wT2L.getD r 0

lemma inMonoid31113_11_13 {n : ℕ} (h1 : 11 ≤ n) (h2 : n ≤ 13) :
    InMonoid [3, 11, 13] n := by
  interval_cases n
  · exact ⟨[11], by decide, by decide⟩
  · exact ⟨[3, 3, 3, 3], by decide, by decide⟩
  · exact ⟨[13], by decide, by decide⟩

lemma inMonoid31113_of_ge11 : ∀ n : ℕ, 11 ≤ n → InMonoid [3, 11, 13] n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h13 : n ≤ 13
    · exact inMonoid31113_11_13 hn h13
    · have hprev := ih (n - 3) (by omega) (by omega : 11 ≤ n - 3)
      rcases hprev with ⟨l, hl, hsum⟩
      refine ⟨l ++ [3], ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hl g h
        · simp at h; subst h; decide
      · simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega

lemma mem_T2_iff (b : ℕ) : b ∈ T2 ↔ InMonoid [3, 11, 13] b := by
  constructor
  · intro hb
    change InMonoid [3, 11, 13] b ∨ 11 ≤ b at hb
    rcases hb with h | h
    · exact h
    · exact inMonoid31113_of_ge11 b h
  · intro h
    change InMonoid [3, 11, 13] b ∨ 11 ≤ b
    exact Or.inl h

lemma mem_T2_table (b : ℕ) : InMonoid [3, 11, 13] b ↔ wT2 (b % 3) ≤ b := by
  rw [← mem_T2_iff]
  rw [mem_iff_table aperyT2 b]
  rw [multT2]
  simp [wT2]

def proj2Check : Bool :=
  (List.range 14).all (fun b => colHas b == decide (wT2 (b % 3) ≤ b))

lemma proj2Check_true : proj2Check = true := by decide

/-- Second projection of `S_{23}` is the numerical semigroup `⟨3,11,13⟩`. -/
theorem projection2 :
    ∀ b : ℕ, (∃ a : ℕ, S23 (a, b)) ↔ InMonoid [3, 11, 13] b := by
  intro b
  by_cases hb14 : b < 14
  · rw [exists_col_iff hb14]
    have hchk := List.all_eq_true.mp proj2Check_true b (List.mem_range.mpr hb14)
    rw [beq_iff_eq] at hchk
    rw [hchk, decide_eq_true_eq]
    exact (mem_T2_table b).symm
  · have hb14' : 14 ≤ b := by omega
    constructor
    · intro _
      exact inMonoid31113_of_ge11 b (by omega)
    · intro _
      exact ⟨20, S23_tail (le_refl 20) hb14'⟩


/-! ## `I_A`, track hypergraph and good Wilf number -/

inductive GammaPt where
  | fin (a b : ℕ)
  | inf1 (a : ℕ)   -- (a,∞)
  | inf2 (b : ℕ)   -- (∞,b)
  deriving DecidableEq

/-- The ten irreducible absolute elements of `Γ_{S_{23}}` computed in the
good-semigroups package. -/
def IA23 : List GammaPt :=
  [GammaPt.fin 4 3, GammaPt.fin 13 11, GammaPt.fin 9 6,
   GammaPt.fin 18 13, GammaPt.fin 15 9,
   GammaPt.inf1 8, GammaPt.inf1 22,
   GammaPt.inf2 14, GammaPt.inf2 15, GammaPt.inf2 16]

/-- The three-element Maugeri–Zito system of representatives. -/
def eta23 : List GammaPt :=
  [GammaPt.fin 4 3, GammaPt.inf1 8, GammaPt.fin 13 11]

lemma IA23_length : IA23.length = 10 := by decide
lemma eta23_length : eta23.length = 3 := by decide
lemma eta23_subset_IA23 :
    eta23.all (fun x => IA23.contains x) = true := by decide

/-- The two edges of the corrected track hypergraph of `S_{23}`. -/
def tracks23 : List (List GammaPt) :=
  [[GammaPt.fin 4 3],
   [GammaPt.fin 8 11, GammaPt.fin 12 11, GammaPt.fin 13 11,
    GammaPt.fin 15 9]]

def hitsTrack (η : Finset GammaPt) (t : List GammaPt) : Bool :=
  t.any (fun x => decide (x ∈ η))

def IsHittingSet (η : Finset GammaPt) : Bool :=
  tracks23.all (fun t => hitsTrack η t)

lemma tracks23_length : tracks23.length = 2 := by decide

/-- The corrected track hypergraph has minimum hitting-set size two: the
pair `{(4,3),(13,11)}` hits both edges, and every hitting set contains
`(4,3)` from the first edge and a distinct element from the second edge. -/
theorem track_hitting_number_two :
    ∃ η : Finset GammaPt, η.card = 2 ∧ IsHittingSet η = true ∧
      ∀ η' : Finset GammaPt, IsHittingSet η' = true → 2 ≤ η'.card := by
  refine ⟨{GammaPt.fin 4 3, GammaPt.fin 13 11}, by decide, by decide, ?_⟩
  intro η hη
  have h1 := List.all_eq_true.mp hη [GammaPt.fin 4 3] (by decide)
  have h2 := List.all_eq_true.mp hη
    [GammaPt.fin 8 11, GammaPt.fin 12 11, GammaPt.fin 13 11, GammaPt.fin 15 9]
    (by decide)
  simp [hitsTrack] at h1
  have hfin : GammaPt.fin 4 3 ∈ η := h1
  simp only [hitsTrack] at h2
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨y, hy, hyη⟩
  have hyη' : y ∈ η := by simpa using hyη
  have hyne : y ≠ GammaPt.fin 4 3 := by
    intro heq
    have hmem : GammaPt.fin 4 3 ∈ ([GammaPt.fin 8 11, GammaPt.fin 12 11,
        GammaPt.fin 13 11, GammaPt.fin 15 9] : List GammaPt) := by
      rw [← heq]; exact hy
    simp at hmem
  have hsub : ({GammaPt.fin 4 3, y} : Finset GammaPt) ⊆ η := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hfin
    · exact hyη'
  have hcard := Finset.card_le_card hsub
  have hpair : ({GammaPt.fin 4 3, y} : Finset GammaPt).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hyne.symm]
  omega

/-- Good Wilf number `edim·ℓ - c_S`. -/
def goodWilfNumber (edim ell cS : ℕ) : ℤ :=
  (edim : ℤ) * (ell : ℤ) - (cS : ℤ)

/-- Finite-point minimality notion: `η` lies in `S` and no proper local good
subsemigroup of `S` contains `η`. -/
def IsMinimalGeneratingSet (S : Set Pt) (η : Finset Pt) : Prop :=
  (∀ p ∈ η, p ∈ S) ∧
  ∀ T : Set Pt, IsLocalGoodSemigroup T → (∀ p ∈ η, p ∈ T) → T ⊆ S → S ⊆ T

/-- Embedding dimension as the minimal cardinality of a system of
representatives (finite-point version; the infinite `Γ_S` elements are
handled in the quoted Maugeri–Zito result). -/
def IsEmbeddingDimension (S : Set Pt) (d : ℕ) : Prop :=
  (∃ η : Finset Pt, η.card = d ∧ IsMinimalGeneratingSet S η) ∧
  (∀ η : Finset Pt, IsMinimalGeneratingSet S η → d ≤ η.card)

/-- Conditional form of Proposition `prop:mzcertificate`: given the quoted
Maugeri–Zito value `edim(S_{23}) = 3`, the good Wilf number is `-1`. -/
theorem goodWilf_S23_of_edim_three
    (hEdim : IsEmbeddingDimension {p : Pt | S23 p} 3) :
    goodWilfNumber 3 11 34 = -1 := by
  norm_num [goodWilfNumber]

/-- **Proposition `prop:mzcertificate`** (Paper 28), kernel-checked finite
part plus the conditional good Wilf value.  The embedding-dimension input
`edim(S_{23}) = 3` is the value quoted from Maugeri–Zito (2020). -/
theorem prop_mzcertificate
    (hEdim : IsEmbeddingDimension {p : Pt | S23 p} 3) :
    IsLocalGoodSemigroup {p : Pt | S23 p} ∧
    ((∀ p : Pt, 20 ≤ p.1 → 14 ≤ p.2 → S23 p) ∧
      (∀ d : Pt, (∀ p : Pt, d.1 ≤ p.1 → d.2 ≤ p.2 → S23 p) →
        20 ≤ d.1 ∧ 14 ≤ d.2)) ∧
    mzLength {p : Pt | S23 p} c23 = 11 ∧
    mzGenus {p : Pt | S23 p} c23 = 23 ∧
    c23.1 + c23.2 = 34 ∧
    ((4,3) ∈ {p : Pt | S23 p} ∧
      (∀ p : Pt, S23 p → p ≠ (0,0) → 4 ≤ p.1 ∧ 3 ≤ p.2)) ∧
    (∀ a : ℕ, (∃ b : ℕ, S23 (a, b)) ↔ InMonoid [4, 9, 15] a) ∧
    (∀ b : ℕ, (∃ a : ℕ, S23 (a, b)) ↔ InMonoid [3, 11, 13] b) ∧
    IA23.length = 10 ∧ eta23.length = 3 ∧
    eta23.all (fun x => IA23.contains x) = true ∧
    tracks23.length = 2 ∧
    (∃ η : Finset GammaPt, η.card = 2 ∧ IsHittingSet η = true ∧
      ∀ η' : Finset GammaPt, IsHittingSet η' = true → 2 ≤ η'.card) ∧
    goodWilfNumber 3 11 34 = -1 := by
  refine ⟨S23_good, S23_conductor, mzLength_S23, mzGenus_S23, by decide,
    S23_multVec, projection1, projection2, IA23_length, eta23_length,
    eta23_subset_IA23, tracks23_length, track_hitting_number_two,
    goodWilf_S23_of_edim_three hEdim⟩

end MZCertificate
end Paper28
