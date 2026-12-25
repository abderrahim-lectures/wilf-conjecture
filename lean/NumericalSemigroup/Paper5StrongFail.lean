import NumericalSemigroup.EF43
import NumericalSemigroup.FamilyQ12N5
import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper5Witnesses
import NumericalSemigroup.Depth20Witness
set_option maxRecDepth 100000

/-!
# Paper 5 (`wilf-general-profiles`): failures of the strong form (`prop:strongfail`)

We formalize explicit witnesses to the failure of
`W_0(S) - rho(S) >= Phi_q(n)` at `(q,n)=(8,3)`, `(12,5)` and `(20,3)`,
with the paper's profiles: non-concentrated at `(8,3)` and concentrated at
`(12,5)` and `(20,3)`.  The depth-eight witness is the paper's exact semigroup
`S = <59,62,67> ∪ [419,∞)`; the depth-twelve witness is the family of
`FamilyQ12N5`; the depth-twenty witness `S = <436,486,487> ∪ [8338,∞)` is
imported from `NumericalSemigroup.Depth20Witness` (direction F).  Both
the conditional assembly theorems and the final unconditional
`prop_strongfail` are provided.
-/


namespace NumericalSemigroup
namespace Paper5StrongFail

open scoped BigOperators
open NumericalSemigroup.Section5

/-- Concentrated profile: `p_j = 0` for `2 <= j < q`. -/
def IsConcentrated (S : NS) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j < S.q → S.p j = 0

lemma mult_inLevel_one (S : NS) : S.inLevel 1 S.mult := by
  unfold NS.inLevel
  have h1 := S.rho_lt_mult
  have h2 := S.mult_pos
  omega

lemma concentrated_of_Pleft_eq_firstLevelPrims {S : NS}
    (h : S.Pleft = firstLevelPrims S) : IsConcentrated S := by
  intro j hj2 hjq
  unfold NS.p
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxS, hxlev, hxprim⟩ := (S.mem_Plevel).1 hx
  have hxlt : x < S.conductor := by
    have hup : x < (j + 1) * S.mult - S.rho := hxlev.2
    have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
      Nat.mul_le_mul_right _ (by omega)
    have hsub : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
      Nat.sub_le_sub_right hmul S.rho
    have hc : S.q * S.mult - S.rho = S.conductor := by
      rw [← S.conductor_eq_q_mul_sub_rho]
    omega
  have hxPleft : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hxprim, hxlt⟩
  rw [h] at hxPleft
  have hxmem : x ∈ insert S.mult (S.Xlevel 1) := hxPleft
  rcases Finset.mem_insert.mp hxmem with rfl | hxX
  · exact absurd (inLevel_unique (mult_inLevel_one S) hxlev) (by omega)
  · have hlev1 := ((S.mem_Xlevel).1 hxX).2
    exact absurd (inLevel_unique hlev1 hxlev) (by omega)

/-- Generic finite-list construction of a numerical semigroup `B ∪ [c,∞)`. -/
structure WitnessData where
  B : Finset ℕ
  G : Finset ℕ
  c : ℕ
  m : ℕ
  hc : 0 < c
  hm : 0 < m
  hmc : m < c
  h0 : 0 ∈ B
  hmB : m ∈ B
  hGsubB : ∀ g ∈ G, g ∈ B
  hGpos : ∀ g ∈ G, 0 < g
  hbelow : ∀ x ∈ B, x < c
  hstep : ∀ a ∈ B, ∀ g ∈ G, a + g < c → a + g ∈ B
  hprev : ∀ b ∈ B, b ≠ 0 → ∃ g ∈ G, g ≤ b ∧ b - g ∈ B
  hmin : ∀ x ∈ B, x ≠ 0 → m ≤ x
  hgenprim : ∀ g ∈ G, ¬ ∃ y ∈ B, ∃ z ∈ B, 0 < y ∧ 0 < z ∧ y + z = g
  D : Finset ℕ
  hDsub : ∀ x ∈ D, c ≤ x ∧ x < c + m
  hD_iff : ∀ k < m, c + k ∈ D ↔ ∃ y ∈ B, ∃ z ∈ B, 0 < y ∧ 0 < z ∧ y + z = c + k
  hgap : c - 1 ∉ B

namespace WitnessData

variable (w : WitnessData)

def carrier : Set ℕ := {n | n ∈ w.B ∨ w.c ≤ n}

lemma mem_carrier {n : ℕ} : n ∈ w.carrier ↔ n ∈ w.B ∨ w.c ≤ n := Iff.rfl

lemma add_bounded (a b : ℕ) (ha : a ∈ w.B) (hb : b ∈ w.B) (hlt : a + b < w.c) :
    a + b ∈ w.B := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · obtain ⟨g, hgG, hgle, hbgB⟩ := w.hprev b hb hb0
      have hgpos := w.hGpos g hgG
      have hlt' : a + (b - g) < w.c := by omega
      have hpred := ih (b - g) (by omega) a ha hbgB hlt'
      have heq : a + b = (a + (b - g)) + g := by omega
      rw [heq]
      exact w.hstep (a + (b - g)) hpred g hgG (by omega)

lemma add_carrier : ∀ {a b : ℕ}, a ∈ w.carrier → b ∈ w.carrier → a + b ∈ w.carrier := by
  intro a b ha hb
  rw [w.mem_carrier] at ha hb ⊢
  rcases ha with haB | hac
  · rcases hb with hbB | hbc
    · by_cases hlt : a + b < w.c
      · left; exact w.add_bounded a b haB hbB hlt
      · right; omega
    · right; omega
  · right; omega

noncomputable def NS : NS where
  carrier := w.carrier
  zero_mem := by rw [w.mem_carrier]; exact Or.inl w.h0
  add_mem := fun ha hb => w.add_carrier ha hb
  finite_compl := by
    have hsub : {n : ℕ | n ∉ w.carrier} ⊆ Set.Iio w.c := by
      intro n hn
      simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hn ⊢
      by_contra hge
      exact hn (by rw [w.mem_carrier]; exact Or.inr (Nat.le_of_not_lt hge))
    exact (Set.finite_Iio w.c).subset hsub
  exists_gap := ⟨w.c - 1, by
    change ¬ (w.c - 1 ∈ w.carrier)
    rw [w.mem_carrier]
    rintro (hB | htail)
    · exact w.hgap hB
    · have hc := w.hc; omega⟩

lemma mem_NS {n : ℕ} : n ∈ w.NS ↔ n ∈ w.B ∨ w.c ≤ n := by
  change n ∈ w.carrier ↔ n ∈ w.B ∨ w.c ≤ n
  exact w.mem_carrier

lemma conductor : w.NS.conductor = w.c := by
  apply conductor_eq_of_gap_and_tail (S := w.NS) w.hc
  · change ¬ (w.c - 1 ∈ w.carrier)
    rw [w.mem_carrier]
    rintro (hB | htail)
    · exact w.hgap hB
    · have hc := w.hc; omega
  · intro n hn
    rw [w.mem_NS]; exact Or.inr hn

lemma mult : w.NS.mult = w.m := by
  apply mult_eq_of_below (S := w.NS) w.hm w.hmc
  · rw [w.mem_NS]; exact Or.inl w.hmB
  · intro n hn hlt
    rw [w.mem_NS] at hn
    rcases hn with hB | htail
    · by_cases hn0 : n = 0
      · left; exact hn0
      · right; exact w.hmin n hB hn0
    · omega

lemma pos_mem_ge_m {n : ℕ} (hn : n ∈ w.NS) (hpos : 0 < n) : w.m ≤ n := by
  have h := w.NS.mult_le hn hpos
  rwa [w.mult] at h

lemma L_eq : w.NS.L = w.B := by
  apply L_eq_below_of_carrier (S := w.NS) (c := w.c) (B := w.B) w.conductor
  · intro n; exact w.mem_carrier
  · exact w.hbelow

lemma Pleft_eq : w.NS.Pleft = w.G := by
  ext x
  rw [NS.mem_Pleft (S := w.NS)]
  constructor
  · intro hx
    obtain ⟨hxprimem, hxlt⟩ := hx
    have hxprim : w.NS.IsPrimitive x := (NS.mem_primitives (S := w.NS) (x := x)).1 hxprimem
    rw [w.conductor] at hxlt
    have hxS : x ∈ w.NS := hxprim.1
    have hxB : x ∈ w.B := by
      rw [w.mem_NS] at hxS
      rcases hxS with hB | htail
      · exact hB
      · have hc := w.hc; omega
    by_contra hxG
    have hxne : x ≠ 0 := Nat.pos_iff_ne_zero.mp hxprim.2.1
    obtain ⟨g, hgG, hgle, hxgB⟩ := w.hprev x hxB hxne
    have hgpos := w.hGpos g hgG
    have hxgpos : 0 < x - g := by
      have hxgs : x - g ≠ 0 := by
        intro h0
        have hxg : x = g := by omega
        exact hxG (hxg ▸ hgG)
      exact Nat.pos_of_ne_zero hxgs
    have hgS : g ∈ w.NS := by rw [w.mem_NS]; exact Or.inl (w.hGsubB g hgG)
    have hxgS : x - g ∈ w.NS := by rw [w.mem_NS]; exact Or.inl hxgB
    have hxeq : x = g + (x - g) := by omega
    exact hxprim.2.2 g (x - g) hgS hxgS hgpos hxgpos hxeq
  · intro hxG
    refine ⟨?_, ?_⟩
    · have hxB := w.hGsubB x hxG
      have hxS : x ∈ w.NS := by rw [w.mem_NS]; exact Or.inl hxB
      rw [NS.mem_primitives]
      refine ⟨hxS, w.hGpos x hxG, ?_⟩
      intro y z hyS hzS hypos hzpos hyz
      have hltx := w.hbelow x hxB
      have hyB : y ∈ w.B := by
        rw [w.mem_NS] at hyS
        rcases hyS with hB | htail
        · exact hB
        · have hc := w.hc; omega
      have hzB : z ∈ w.B := by
        rw [w.mem_NS] at hzS
        rcases hzS with hB | htail
        · exact hB
        · have hc := w.hc; omega
      exact w.hgenprim x hxG ⟨y, hyB, z, hzB, hypos, hzpos, by omega⟩
    · rw [w.conductor]; exact w.hbelow x (w.hGsubB x hxG)

lemma Dq_eq : w.NS.Dq = w.D := by
  ext x
  rw [NS.mem_Dq]
  constructor
  · rintro ⟨hxS, hxlev, hxnotP⟩
    have hiff := (NS.inLevel_q_iff (S := w.NS)).1 hxlev
    rw [w.conductor, w.mult] at hiff
    obtain ⟨hxlo, hxhi⟩ := hiff
    have hk : x - w.c < w.m := by omega
    have hxeq : w.c + (x - w.c) = x := by omega
    have hxD : w.c + (x - w.c) ∈ w.D := by
      apply (w.hD_iff (x - w.c) hk).mpr
      have hxpos : 0 < x := by have hc := w.hc; omega
      by_contra hno
      apply hxnotP
      rw [NS.mem_primitives]
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hyS hzS hypos hzpos hyz
      apply hno
      have hyge := w.pos_mem_ge_m hyS hypos
      have hzge := w.pos_mem_ge_m hzS hzpos
      have hyB : y ∈ w.B := by
        rw [w.mem_NS] at hyS
        rcases hyS with hB | htail
        · exact hB
        · have hc := w.hc; omega
      have hzB : z ∈ w.B := by
        rw [w.mem_NS] at hzS
        rcases hzS with hB | htail
        · exact hB
        · have hc := w.hc; omega
      exact ⟨y, hyB, z, hzB, hypos, hzpos, by omega⟩
    rwa [← hxeq]
  · intro hxD
    obtain ⟨hxge, hxlt⟩ := w.hDsub x hxD
    have hk : x - w.c < w.m := by omega
    have hxeq : w.c + (x - w.c) = x := by omega
    have hdecomp := (w.hD_iff (x - w.c) hk).mp (by rwa [hxeq])
    obtain ⟨y, hyB, z, hzB, hypos, hzpos, hyz⟩ := hdecomp
    have hxS : x ∈ w.NS := by rw [w.mem_NS]; exact Or.inr hxge
    have hxlev : w.NS.inLevel w.NS.q x := by
      rw [NS.inLevel_q_iff, w.conductor, w.mult]
      exact ⟨hxge, hxlt⟩
    have hxnotP : x ∉ w.NS.primitives := by
      rw [NS.mem_primitives]
      intro hp
      exact hp.2.2 y z (by rw [w.mem_NS]; exact Or.inl hyB)
        (by rw [w.mem_NS]; exact Or.inl hzB) hypos hzpos (by omega)
    exact ⟨hxS, hxlev, hxnotP⟩

lemma dq_eq : w.NS.dq = w.D.card := by
  unfold NS.dq
  rw [w.Dq_eq]
end WitnessData

/-! ## Witness at `(q,n) = (8,3)`: `<59,62,67> ∪ [419,∞)` -/

section Witness8

/-- The elements of `<59,62,67>` below the conductor `419`: `|L| = 86`. -/
private def BL8 : List ℕ := [0, 59, 62, 67, 118, 121, 124, 126, 129, 134, 177, 180, 183, 185, 186, 188, 191, 193, 196, 201, 236, 239, 242, 244, 245, 247, 248, 250, 252, 253, 255, 258, 260, 263, 268, 295, 298, 301, 303, 304, 306, 307, 309, 310, 311, 312, 314, 315, 317, 319, 320, 322, 325, 327, 330, 335, 354, 357, 360, 362, 363, 365, 366, 368, 369, 370, 371, 372, 373, 374, 376, 377, 378, 379, 381, 382, 384, 386, 387, 389, 392, 394, 397, 402, 413, 416]
/-- The primitive elements below the conductor: the three generators. -/
private def GL8 : List ℕ := [59, 62, 67]
/-- The decomposable elements in the top interval `[419, 478)`: `d_8 = 36`. -/
private def DL8 : List ℕ := [419, 421, 422, 424, 425, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 443, 444, 445, 446, 448, 449, 451, 453, 454, 456, 459, 461, 464, 469, 472, 475]
/-- `L` as a finite set. -/
private def B8 : Finset ℕ := BL8.toFinset
/-- The left primitives as a finite set. -/
private def G8 : Finset ℕ := GL8.toFinset
/-- `D_q` as a finite set. -/
private def D8 : Finset ℕ := DL8.toFinset

/-- Boolean check whether `x` is a sum of two positive elements of `BL8`. -/
private def decompBool (x : ℕ) : Bool :=
  BL8.any (fun y => decide (0 < y) && decide (y < x) && BL8.contains (x - y))

/-- Every element of `L` lies below the conductor `419`. -/
private lemma check_below : BL8.all (fun x => decide (x < 419)) = true := by decide
/-- Every nonzero element of `L` has a predecessor in `L` by a generator. -/
private lemma check_prev : BL8.all (fun b => b == 0 ||
    GL8.any (fun g => decide (g ≤ b) && BL8.contains (b - g))) = true := by decide
/-- `L` is closed under adding a generator while staying below the conductor. -/
private lemma check_step : BL8.all (fun a => GL8.all (fun g =>
    decide (a + g ≥ 419) || BL8.contains (a + g))) = true := by decide
/-- No positive element of `L` is below the multiplicity `59`. -/
private lemma check_min : BL8.all (fun x => x == 0 || decide (59 ≤ x)) = true := by decide
/-- The three generators are primitive relative to `L`. -/
private lemma check_genprim : GL8.all (fun g => !(BL8.any (fun y =>
    decide (0 < y) && decide (y < g) && BL8.contains (g - y)))) = true := by decide
/-- The top-interval decomposability table for the `59` residues. -/
private lemma check_D : (List.range 59).all (fun k =>
    (decide (419 + k ∈ D8) == decompBool (419 + k))) = true := by decide
/-- Every listed top-interval decomposable element lies in `[419, 478)`. -/
private lemma check_Dsub : DL8.all (fun x => decide (419 ≤ x) && decide (x < 478)) = true := by decide
/-- The conductor predecessor `418` is a gap. -/
private lemma check_gap : BL8.contains 418 = false := by decide
/-- The count `|L| = 86`. -/
private lemma check_cardB : B8.card = 86 := by decide
/-- The count `|P ∩ L| = 3`. -/
private lemma check_cardG : G8.card = 3 := by decide
/-- The count `d_8 = 36`. -/
private lemma check_cardD : D8.card = 36 := by decide

/-- Membership in `B8` is membership in `BL8`. -/
private lemma mem_B8 (x : ℕ) : x ∈ B8 ↔ x ∈ BL8 := by
  unfold B8; exact List.mem_toFinset
/-- Membership in `G8` is membership in `GL8`. -/
private lemma mem_G8 (x : ℕ) : x ∈ G8 ↔ x ∈ GL8 := by
  unfold G8; exact List.mem_toFinset
/-- Membership in `D8` is membership in `DL8`. -/
private lemma mem_D8 (x : ℕ) : x ∈ D8 ↔ x ∈ DL8 := by
  unfold D8; exact List.mem_toFinset
/-- `GL8` is the three generators `59, 62, 67`. -/
private lemma GL8_mem_iff (g : ℕ) : g ∈ GL8 ↔ g = 59 ∨ g = 62 ∨ g = 67 := by
  simp [GL8]
/-- `G8` is the three generators `59, 62, 67`. -/
private lemma G8_mem_iff (g : ℕ) : g ∈ G8 ↔ g = 59 ∨ g = 62 ∨ g = 67 := by
  rw [mem_G8, GL8_mem_iff]

/-- A `true` membership test for `BL8` gives membership in `B8`. -/
private lemma contains_B8 {x : ℕ} (h : BL8.contains x = true) : x ∈ B8 :=
  (mem_B8 x).mpr (List.contains_iff_mem.mp h)

/-- Bundled finite data and kernel-checked conditions for
`S = <59,62,67> ∪ [419,∞)`. -/
private def w8 : WitnessData where
  B := B8
  G := G8
  c := 419
  m := 59
  hc := by norm_num
  hm := by norm_num
  hmc := by norm_num
  h0 := contains_B8 (by decide : BL8.contains 0 = true)
  hmB := contains_B8 (by decide : BL8.contains 59 = true)
  hGsubB := by
    intro g hg
    rw [mem_G8] at hg
    have hmem : g ∈ BL8 := by
      rw [GL8_mem_iff] at hg
      rcases hg with rfl | rfl | rfl <;> decide
    exact (mem_B8 g).mpr hmem
  hGpos := by
    intro g hg
    rw [mem_G8] at hg
    rw [GL8_mem_iff] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num
  hbelow := by
    intro x hx
    have h := List.all_eq_true.mp check_below x ((mem_B8 x).mp hx)
    exact of_decide_eq_true h
  hstep := by
    intro a ha g hgG hlt
    rw [mem_G8] at hgG
    have ha' : a ∈ BL8 := (mem_B8 a).mp ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp check_step a ha') g hgG
    rcases (Bool.or_eq_true _ _).mp h with hge | hcont
    · exact absurd (of_decide_eq_true hge) (by omega)
    · exact contains_B8 hcont
  hprev := by
    intro b hb hbne
    have hb' : b ∈ BL8 := (mem_B8 b).mp hb
    have h := List.all_eq_true.mp check_prev b hb'
    rcases (Bool.or_eq_true _ _).mp h with h0 | hany
    · have : b = 0 := by simpa using h0
      exact absurd this hbne
    · rcases List.any_eq_true.mp hany with ⟨g, hgGL, hcond⟩
      have hgG : g ∈ G8 := (mem_G8 g).mpr hgGL
      rcases (Bool.and_eq_true _ _).mp hcond with ⟨hgle, hcont⟩
      refine ⟨g, hgG, of_decide_eq_true hgle, contains_B8 hcont⟩
  hmin := by
    intro x hx hxne
    have hx' : x ∈ BL8 := (mem_B8 x).mp hx
    have h := List.all_eq_true.mp check_min x hx'
    rcases (Bool.or_eq_true _ _).mp h with h0 | hge
    · have : x = 0 := by simpa using h0
      exact absurd this hxne
    · exact of_decide_eq_true hge
  hgenprim := by
    intro g hgG
    rintro ⟨y, hyB, z, hzB, hypos, hzpos, hyz⟩
    have hgG' : g ∈ GL8 := (mem_G8 g).mp hgG
    have h := List.all_eq_true.mp check_genprim g hgG'
    have hnot : (!(BL8.any (fun y => decide (0 < y) && decide (y < g) &&
        BL8.contains (g - y)))) = true := by simpa using h
    have hanyfalse : (BL8.any (fun y => decide (0 < y) && decide (y < g) &&
        BL8.contains (g - y))) = false := by simpa using hnot
    have hyB' : y ∈ BL8 := (mem_B8 y).mp hyB
    have hyzlt : y < g := by omega
    have hcont : BL8.contains (g - y) = true := by
      have : g - y = z := by omega
      rw [this]; exact List.contains_iff_mem.mpr ((mem_B8 z).mp hzB)
    have hcond : (decide (0 < y) && decide (y < g) && BL8.contains (g - y)) = true := by
      have h1 : decide (0 < y) = true := of_decide_eq_true (by simp [hypos])
      have h2 : decide (y < g) = true := of_decide_eq_true (by simp [hyzlt])
      rw [h1, h2, hcont]; rfl
    have htrue : (BL8.any (fun y => decide (0 < y) && decide (y < g) &&
        BL8.contains (g - y))) = true :=
      List.any_eq_true.mpr ⟨y, hyB', hcond⟩
    rw [hanyfalse] at htrue
    exact Bool.noConfusion htrue
  D := D8
  hDsub := by
    intro x hx
    have hx' : x ∈ DL8 := (mem_D8 x).mp hx
    have h := List.all_eq_true.mp check_Dsub x hx'
    rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  hD_iff := by
    intro k hk
    have hmem := List.all_eq_true.mp check_D k (List.mem_range.mpr hk)
    have hEq : decide (419 + k ∈ D8) = decompBool (419 + k) := by
      simpa using hmem
    constructor
    · intro hx
      have hd : decompBool (419 + k) = true := by
        rw [← hEq]; exact decide_eq_true hx
      rcases List.any_eq_true.mp hd with ⟨y, hyBL, hcond⟩
      rcases (Bool.and_eq_true _ _).mp hcond with ⟨hy12, hcont⟩
      rcases (Bool.and_eq_true _ _).mp hy12 with ⟨hy1, hy2⟩
      have hypos : 0 < y := of_decide_eq_true hy1
      have hylt : y < 419 + k := of_decide_eq_true hy2
      have hyB : y ∈ B8 := (mem_B8 y).mpr hyBL
      have hzB : 419 + k - y ∈ B8 := contains_B8 hcont
      exact ⟨y, hyB, 419 + k - y, hzB, hypos, by omega, by omega⟩
    · rintro ⟨y, hyB, z, hzB, hypos, hzpos, hyz⟩
      have hyBL : y ∈ BL8 := (mem_B8 y).mp hyB
      have hylt : y < 419 + k := by omega
      have hcont : BL8.contains (419 + k - y) = true := by
        have : 419 + k - y = z := by omega
        rw [this]; exact List.contains_iff_mem.mpr ((mem_B8 z).mp hzB)
      have hcond : (decide (0 < y) && decide (y < 419 + k) &&
          BL8.contains (419 + k - y)) = true := by
        have h1 : decide (0 < y) = true := of_decide_eq_true (by simp [hypos])
        have h2 : decide (y < 419 + k) = true := of_decide_eq_true (by simp [hylt])
        rw [h1, h2, hcont]; rfl
      have hd : decompBool (419 + k) = true := List.any_eq_true.mpr ⟨y, hyBL, hcond⟩
      have hd' : decide (419 + k ∈ D8) = true := by rw [hEq]; exact hd
      exact of_decide_eq_true hd'
  hgap := by
    intro hmem
    have hc : BL8.contains 418 = true := by
      rw [List.contains_iff_mem]
      exact (mem_B8 418).mp hmem
    rw [check_gap] at hc
    exact Bool.noConfusion hc

/-- Basic numerical values for `S = <59,62,67> ∪ [419,∞)`. -/
private lemma w8_mult : w8.NS.mult = 59 := w8.mult
private lemma w8_conductor : w8.NS.conductor = 419 := w8.conductor
private lemma w8_q : w8.NS.q = 8 := by
  unfold NS.q
  rw [w8_conductor, w8_mult]
private lemma w8_rho : w8.NS.rho = 53 := by
  unfold NS.rho
  rw [w8_q, w8_mult, w8_conductor]

/-- For `j < 8`, the level-`j` primitives of `S` are exactly the elements of
`G8 = {59,62,67}` lying in the level interval `I_j`. -/
private lemma w8_mem_Plevel_iff {j x : ℕ} (hj : j < 8) :
    x ∈ w8.NS.Plevel j ↔ x ∈ G8 ∧ w8.NS.inLevel j x := by
  rw [NS.mem_Plevel]
  constructor
  · rintro ⟨hxS, hxlev, hxprim⟩
    have hxlt : x < w8.NS.conductor := by
      have hup := hxlev.2
      rw [w8_mult, w8_rho] at hup
      rw [w8_conductor]
      have hle : (j + 1) * 59 ≤ 8 * 59 := Nat.mul_le_mul_right 59 (by omega)
      omega
    refine ⟨?_, hxlev⟩
    have hxP : x ∈ w8.NS.Pleft := (NS.mem_Pleft).2 ⟨hxprim, hxlt⟩
    rwa [w8.Pleft_eq] at hxP
  · rintro ⟨hxG, hxlev⟩
    have hxP : x ∈ w8.NS.Pleft := by
      rw [w8.Pleft_eq]
      exact hxG
    have hxprim : x ∈ w8.NS.primitives := ((NS.mem_Pleft).1 hxP).1
    have hxS : x ∈ w8.NS := ((NS.mem_primitives).1 hxprim).1
    exact ⟨hxS, hxlev, hxprim⟩

/-- `Plevel 1 = {59,62}`, hence `p_1 = 2`. -/
private lemma w8_Plevel_one : w8.NS.Plevel 1 = {59, 62} := by
  ext x
  rw [w8_mem_Plevel_iff (j := 1) (by norm_num), G8_mem_iff]
  constructor
  · rintro ⟨hx, hxlev⟩
    have hlo := hxlev.1
    have hhi := hxlev.2
    rw [w8_mult, w8_rho] at hlo hhi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · omega
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨Or.inl rfl, ?_⟩
      unfold NS.inLevel
      rw [w8_mult, w8_rho]
      norm_num
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      unfold NS.inLevel
      rw [w8_mult, w8_rho]
      norm_num

/-- `Plevel 2 = {67}`, hence `p_2 = 1`. -/
private lemma w8_Plevel_two : w8.NS.Plevel 2 = {67} := by
  ext x
  rw [w8_mem_Plevel_iff (j := 2) (by norm_num), G8_mem_iff]
  constructor
  · rintro ⟨hx, hxlev⟩
    have hlo := hxlev.1
    have hhi := hxlev.2
    rw [w8_mult, w8_rho] at hlo hhi
    simp only [Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl <;> omega
  · intro hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    unfold NS.inLevel
    rw [w8_mult, w8_rho]
    norm_num

/-- For `3 ≤ j < 8`, `Plevel j` is empty, hence `p_j = 0`. -/
private lemma w8_Plevel_empty {j : ℕ} (hj3 : 3 ≤ j) (hj8 : j < 8) :
    w8.NS.Plevel j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [w8_mem_Plevel_iff (j := j) hj8, G8_mem_iff] at hx
  obtain ⟨hxG, hxlev⟩ := hx
  have hlo := hxlev.1
  rw [w8_mult, w8_rho] at hlo
  rcases hxG with rfl | rfl | rfl <;> omega

private lemma w8_p_one : w8.NS.p 1 = 2 := by
  unfold NS.p
  rw [w8_Plevel_one]
  decide
private lemma w8_p_two : w8.NS.p 2 = 1 := by
  unfold NS.p
  rw [w8_Plevel_two]
  decide
private lemma w8_p_zero {j : ℕ} (hj3 : 3 ≤ j) (hj8 : j < 8) : w8.NS.p j = 0 := by
  unfold NS.p
  rw [w8_Plevel_empty hj3 hj8]
  simp

/-- The exact profile of `S = <59,62,67> ∪ [419,419+59)`: `(2,1,0,...,0)`. -/
theorem w8_profile (j : ℕ) (hj1 : 1 ≤ j) (hj8 : j < 8) :
    w8.NS.p j = if j = 1 then 2 else if j = 2 then 1 else 0 := by
  by_cases h1 : j = 1
  · subst h1; simp [w8_p_one]
  · by_cases h2 : j = 2
    · subst h2; simp [h1, w8_p_two]
    · have h3 : 3 ≤ j := by omega
      simp [h1, h2, w8_p_zero h3 hj8]

/-- Explicit depth-eight non-concentrated strong-form failure with the paper's
exact values: `q = 8`, `ρ = 53`, profile `(2,1,0,...,0)`, `|L| = 86`,
`d_8 = 36`, `W_0 = 23`, `W_0 - ρ = -30 < -27 = Φ_8(3)`, while
`W_0 - Φ_8(3) = 50`. -/
theorem witness8_invariants :
    let S := w8.NS
    S.mult = 59 ∧ S.conductor = 419 ∧ S.q = 8 ∧ S.rho = 53 ∧
      S.L.card = 86 ∧ S.Pleft.card = 3 ∧ S.dq = 36 ∧ S.W0 = 23 ∧
      S.p 1 = 2 ∧ S.p 2 = 1 ∧
      (∀ j, 3 ≤ j → j < 8 → S.p j = 0) ∧
      ¬ IsConcentrated S ∧
      S.W0 - (S.rho : ℤ) = -30 ∧
      FinalConditional.Phi 8 3 = -27 ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi 8 3 ∧
      S.W0 - FinalConditional.Phi 8 3 = 50 := by
  dsimp only
  have hmult : w8.NS.mult = 59 := w8_mult
  have hcond : w8.NS.conductor = 419 := w8_conductor
  have hq : w8.NS.q = 8 := w8_q
  have hrho : w8.NS.rho = 53 := w8_rho
  have hL : w8.NS.L.card = 86 := by rw [w8.L_eq]; exact check_cardB
  have hP : w8.NS.Pleft.card = 3 := by rw [w8.Pleft_eq]; exact check_cardG
  have hdq : w8.NS.dq = 36 := by rw [w8.dq_eq]; exact check_cardD
  have hW0 : w8.NS.W0 = 23 := by
    unfold NS.W0
    rw [hq, hP, hL, hdq, hrho]
    norm_num
  have hPhi : FinalConditional.Phi 8 3 = -27 := by
    unfold NumericalSemigroup.FinalConditional.Phi
    decide
  have hnonconc : ¬ IsConcentrated w8.NS := by
    intro hconc
    have hp2zero := hconc 2 (by norm_num) (by rw [hq]; norm_num)
    rw [w8_p_two] at hp2zero
    norm_num at hp2zero
  refine ⟨hmult, hcond, hq, hrho, hL, hP, hdq, hW0,
    w8_p_one, w8_p_two, ?_, hnonconc, ?_, hPhi, ?_, ?_⟩
  · intro j hj3 hj8
    exact w8_p_zero hj3 hj8
  · rw [hW0, hrho]
    norm_num
  · rw [hW0, hrho, hPhi]
    norm_num
  · rw [hW0, hPhi]
    norm_num

end Witness8

/-! ## Witness at `(q,n) = (12,5)`: the `FamilyQ12N5` family -/

section Witness12

/-- The depth-twelve concentrated witness `FamilyQ12N5.familyS 1`: `q = 12`,
`|P ∩ L| = 5`, concentrated profile, `W_0 - ρ = -1347 < -1340 = Φ_12(5)`. -/
theorem witness12_invariants :
    let S := FamilyQ12N5.familyS 1 (by norm_num)
    S.q = 12 ∧ S.Pleft.card = 5 ∧ IsConcentrated S ∧
      S.W0 - (S.rho : ℤ) = -1347 ∧
      FinalConditional.Phi 12 5 = -1340 ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi 12 5 := by
  dsimp only
  have hq : (FamilyQ12N5.familyS 1 (by norm_num)).q = 12 :=
    FamilyQ12N5.q_eq 1 (by norm_num)
  have hP : (FamilyQ12N5.familyS 1 (by norm_num)).Pleft.card = 5 :=
    FamilyQ12N5.Pleft_card 1 (by norm_num)
  have hconc : IsConcentrated (FamilyQ12N5.familyS 1 (by norm_num)) :=
    concentrated_of_Pleft_eq_firstLevelPrims
      (FamilyQ12N5.Pleft_eq_firstLevelPrims 1 (by norm_num))
  have hdef : (FamilyQ12N5.familyS 1 (by norm_num)).W0 -
      ((FamilyQ12N5.familyS 1 (by norm_num)).rho : ℤ) = -1347 :=
    FamilyQ12N5.W0_sub_rho_eq 1 (by norm_num)
  have hPhi : FinalConditional.Phi 12 5 = -1340 := FamilyQ12N5.Phi_12_5
  have hlt : (FamilyQ12N5.familyS 1 (by norm_num)).W0 -
      ((FamilyQ12N5.familyS 1 (by norm_num)).rho : ℤ) <
      FinalConditional.Phi 12 5 := by
    rw [hdef, hPhi]
    norm_num
  exact ⟨hq, hP, hconc, hdef, hPhi, hlt⟩

end Witness12

/-! ## Strong-failure assembly (`prop:strongfail`) -/

/-- Existence of a strong-form failure at `(q,n)` with non-concentrated profile. -/
def StrongFailNonConcentrated (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ ¬ IsConcentrated S ∧
    S.W0 - (S.rho : ℤ) < FinalConditional.Phi q n

/-- Existence of a strong-form failure at `(q,n)` with concentrated profile. -/
def StrongFailConcentrated (q n : ℕ) : Prop :=
  ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ IsConcentrated S ∧
    S.W0 - (S.rho : ℤ) < FinalConditional.Phi q n

/-- The paper's depth-eight witness gives a non-concentrated strong-form
failure at `(8,3)`. -/
theorem witness8_strongfail : StrongFailNonConcentrated 8 3 := by
  have h := witness8_invariants
  dsimp only at h
  obtain ⟨_, _, hq, _, _, hP, _, _, _, _, _, hnc, _, _, hlt, _⟩ := h
  exact ⟨w8.NS, hq, hP, hnc, hlt⟩

/-- The depth-twelve family gives a concentrated strong-form failure at
`(12,5)`. -/
theorem witness12_strongfail : StrongFailConcentrated 12 5 := by
  have h := witness12_invariants
  dsimp only at h
  obtain ⟨hq, hP, hconc, _, _, hlt⟩ := h
  exact ⟨FamilyQ12N5.familyS 1 (by norm_num), hq, hP, hconc, hlt⟩

/-- Paper `prop:strongfail` conditional on the depth-twenty concentrated
witness: failures at `(8,3)`, `(12,5)`, `(20,3)`, with non-concentrated profile
at `(8,3)` and concentrated profiles at `(12,5)` and `(20,3)`. -/
theorem prop_strongfail_of_depth20 (h20 : StrongFailConcentrated 20 3) :
    StrongFailNonConcentrated 8 3 ∧ StrongFailConcentrated 12 5 ∧
      StrongFailConcentrated 20 3 :=
  ⟨witness8_strongfail, witness12_strongfail, h20⟩

/-- Paper `prop:strongfail` from an explicit depth-twenty semigroup `S20`. -/
theorem prop_strongfail_of_witness20 (S20 : NS)
    (hq : S20.q = 20) (hP : S20.Pleft.card = 3)
    (hconc : IsConcentrated S20)
    (hlt : S20.W0 - (S20.rho : ℤ) < FinalConditional.Phi 20 3) :
    StrongFailNonConcentrated 8 3 ∧ StrongFailConcentrated 12 5 ∧
      StrongFailConcentrated 20 3 :=
  prop_strongfail_of_depth20 ⟨S20, hq, hP, hconc, hlt⟩

/-- Paper `prop:strongfail` from a depth-twenty semigroup whose primitives
below the conductor are exactly its first-level primitives. -/
theorem prop_strongfail_of_witness20_firstLevelPrims (S20 : NS)
    (hq : S20.q = 20) (hP : S20.Pleft.card = 3)
    (hfirst : S20.Pleft = firstLevelPrims S20)
    (hlt : S20.W0 - (S20.rho : ℤ) < FinalConditional.Phi 20 3) :
    StrongFailNonConcentrated 8 3 ∧ StrongFailConcentrated 12 5 ∧
      StrongFailConcentrated 20 3 :=
  prop_strongfail_of_witness20 S20 hq hP
    (concentrated_of_Pleft_eq_firstLevelPrims hfirst) hlt

/-- Paper `prop:strongfail` unconditionally: combining the depth-eight
counterexample, the finite depth-twelve family, and the depth-twenty witness
`<436,486,487> ∪ [8338,∞)` from `Depth20Witness.example_q20`.  The stronger
form `W_0(S) - rho(S) >= Phi_q(n)` fails at `(8,3)`, `(12,5)`, `(20,3)`; the
profiles at `(12,5)` and `(20,3)` are concentrated and the profile at `(8,3)`
is not. -/
theorem prop_strongfail :
    StrongFailNonConcentrated 8 3 ∧ StrongFailConcentrated 12 5 ∧
      StrongFailConcentrated 20 3 := by
  obtain ⟨S, hq, _hrho, hP, hconc, _hL, _hdq, _hW0, hlt⟩ :=
    Depth20Witness.witness20_exists
  exact prop_strongfail_of_depth20 ⟨S, hq, hP, hconc, hlt⟩

/-! ## Depth-five strong form bridged to `FinalConditional.Phi 5` -/

/-- `NumericalSemigroup.PropD5Strong.prop_d5strong` with the bound written using
`FinalConditional.Phi 5` and with the exact profile `(1, n-1, 0, 0)` also
recorded as a function on `Fin 4`. -/
theorem prop_d5strong_FinalConditional (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : NS, S.q = 5 ∧ S.Pleft.card = n ∧
      S.p 1 = 1 ∧ S.p 2 = n - 1 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
      (∀ i : Fin 4, S.p (i.1 + 1) =
        (if i.1 = 0 then 1 else if i.1 = 1 then n - 1 else 0)) ∧
      S.W0 - (S.rho : ℤ) - FinalConditional.Phi 5 n < 0 ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi 5 n := by
  obtain ⟨S, hq, hP, hp1, hp2, hp3, hp4, hlt0⟩ :=
    NumericalSemigroup.PropD5Strong.prop_d5strong n hn
  have hlt : S.W0 - (S.rho : ℤ) < FinalConditional.Phi 5 n := by
    rw [Depth5Formal.Phi5Int_eq_FinalConditional]
    linarith
  refine ⟨S, hq, hP, hp1, hp2, hp3, hp4, ?_, ?_, hlt⟩
  · intro i
    fin_cases i <;> simp [hp1, hp2, hp3, hp4]
  · linarith

/-- The concrete base-five family `NumericalSemigroup.PropD5Strong.familyNS n hn`
with the exact defect `-n(n-1)` expressed in `FinalConditional.Phi 5`. -/
theorem prop_d5strong_Bpow_FinalConditional (n : ℕ) (hn : 3 ≤ n) :
    let S := NumericalSemigroup.PropD5Strong.familyNS n hn
    S.q = 5 ∧ S.Pleft.card = n ∧
      S.p 1 = 1 ∧ S.p 2 = n - 1 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
      S.W0 - (S.rho : ℤ) - FinalConditional.Phi 5 n =
        -(n : ℤ) * ((n : ℤ) - 1) ∧
      S.W0 - (S.rho : ℤ) < FinalConditional.Phi 5 n := by
  dsimp only
  have h := NumericalSemigroup.PropD5Strong.prop_d5strong_Bpow n hn
  dsimp only at h
  obtain ⟨hq, _, hp1, hp2, hp3, hp4, hP, -, -, -, -, -, -, hdef, hlt0⟩ := h
  have hdef' : (NumericalSemigroup.PropD5Strong.familyNS n hn).W0 -
      ((NumericalSemigroup.PropD5Strong.familyNS n hn).rho : ℤ) -
      FinalConditional.Phi 5 n = -(n : ℤ) * ((n : ℤ) - 1) := by
    rw [Depth5Formal.Phi5Int_eq_FinalConditional]
    exact hdef
  have hlt : (NumericalSemigroup.PropD5Strong.familyNS n hn).W0 -
      ((NumericalSemigroup.PropD5Strong.familyNS n hn).rho : ℤ) <
      FinalConditional.Phi 5 n := by
    rw [Depth5Formal.Phi5Int_eq_FinalConditional]
    exact hlt0
  exact ⟨hq, hP, hp1, hp2, hp3, hp4, hdef', hlt⟩

/-! ## Identification of the depth-eight carrier with `<59,62,67> ∪ [419,∞)` -/

section Witness8Carrier

/-- Every element of `B8` is a nonnegative combination of `59`, `62`, `67`. -/
private lemma w8_B_generated : ∀ n ∈ B8, ∃ a b c : ℕ, n = a * 59 + b * 62 + c * 67 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, 0, 0, by ring⟩
    · obtain ⟨g, hgG, hgle, hngB⟩ := w8.hprev n hn hn0
      have hgpos : 0 < g := w8.hGpos g hgG
      have hnglt : n - g < n := by omega
      obtain ⟨a, b, c, habc⟩ := ih (n - g) hnglt hngB
      have hg3 : g = 59 ∨ g = 62 ∨ g = 67 := (G8_mem_iff g).mp hgG
      have hsum : n = g + (a * 59 + b * 62 + c * 67) := by
        rw [← habc]
        omega
      rcases hg3 with rfl | rfl | rfl
      · exact ⟨a + 1, b, c, by rw [hsum]; ring⟩
      · exact ⟨a, b + 1, c, by rw [hsum]; ring⟩
      · exact ⟨a, b, c + 1, by rw [hsum]; ring⟩

/-- Each nonnegative combination of the generators lies in the carrier. -/
private lemma w8_linear_mem_NS (a b c : ℕ) :
    a * 59 + b * 62 + c * 67 ∈ w8.NS := by
  have hmul : ∀ (k g : ℕ), g ∈ G8 → k * g ∈ w8.NS := by
    intro k g hgG
    induction k with
    | zero =>
        rw [Nat.zero_mul]
        exact w8.NS.zero_mem
    | succ k ih =>
        rw [Nat.succ_mul]
        refine w8.NS.add_mem ih ?_
        exact (w8.mem_NS).2 (Or.inl (w8.hGsubB g hgG))
  have h59 : (59 : ℕ) ∈ G8 := (G8_mem_iff 59).mpr (Or.inl rfl)
  have h62 : (62 : ℕ) ∈ G8 := (G8_mem_iff 62).mpr (Or.inr (Or.inl rfl))
  have h67 : (67 : ℕ) ∈ G8 := (G8_mem_iff 67).mpr (Or.inr (Or.inr rfl))
  have ha := hmul a 59 h59
  have hb := hmul b 62 h62
  have hc := hmul c 67 h67
  have hsum := w8.NS.add_mem (w8.NS.add_mem ha hb) hc
  exact hsum

/-- The carrier of `w8.NS` is exactly the paper's semigroup
`<59,62,67> ∪ [419,∞)`. -/
theorem w8_carrier_eq (n : ℕ) :
    n ∈ w8.NS ↔
      (∃ a b c : ℕ, n = a * 59 + b * 62 + c * 67) ∨ 419 ≤ n := by
  rw [w8.mem_NS]
  constructor
  · intro h
    rcases h with hB | hc
    · obtain ⟨a, b, c, habc⟩ := w8_B_generated n hB
      exact Or.inl ⟨a, b, c, habc⟩
    · exact Or.inr hc
  · intro h
    have hcval : w8.c = 419 := rfl
    rcases h with ⟨a, b, c, rfl⟩ | hc
    · by_cases hlt : a * 59 + b * 62 + c * 67 < 419
      · left
        have hmem := w8_linear_mem_NS a b c
        rcases (w8.mem_NS).1 hmem with hB | htail
        · exact hB
        · omega
      · right
        omega
    · exact Or.inr hc

end Witness8Carrier

end Paper5StrongFail
end NumericalSemigroup
