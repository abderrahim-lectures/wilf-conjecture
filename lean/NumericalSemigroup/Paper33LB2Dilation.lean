import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper33LB2
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

set_option maxRecDepth 100000
set_option linter.all false

/-!
# Paper 33 v4, Proposition `prop:lb2dilation`

This module formalizes the infinite even-dilation refutation family of
Proposition `prop:lb2dilation` of `papers/wilf-etame-rit-n3.tex` (v4).

For the base antichain
`B = {(5,4,9),(5,9,4),(6,11,2),(9,5,5),(14,3,4)}`
and for `s ≥ 1`, `X_s` is the lower union of the five boxes with corners
`2s·b`, `b ∈ B`.  We prove, unconditionally:

* `|X_s| = 3816 s^3 + 968 s^2 + 68 s + 1` for every `s ≥ 1`;
* for every `s ≥ 2` and every ordered pair of distinct corners `w_i, w_j` of
  `X_s`, `2 LB2_{ij}(2s) < |X_s| - 4`, where `LB2` is the paper's two-box
  complement matching bound `|B_{w_i}| - 2 + |L \ B_{w_i}| + E(i,j)`.

We also prove the RIT criterion clause of Proposition `prop:lb2matching`:
if some ordered pair of distinct corners reaches `ceil((m-4)/2)`, then
`4 vm(G(X)) ≥ 2 |D(X)|` when `|X_1| = 3`.

No recalled result or unproved finite computation is assumed: the cubic
cardinality coefficients are obtained by kernel-checked exact integer
inclusion-exclusion (`decide` on concrete `Finset` powerset sums), and the
shifted deficit coefficients are checked by exact polynomial identities in
`ℤ`.  No forbidden proof placeholder, kernel trust extension, or new axiom is used.
-/

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

-- Decidability of the coordinatewise order `ple` on `P3`.
instance instDecidablePle (a b : P3) : Decidable (ple a b) := by
  unfold ple; infer_instance

/-! ## General inclusive boxes and scaled box unions -/

-- Coordinatewise maximum of two monomials.
def pmax (u v : P3) : P3 := ⟨max u.x v.x, max u.y v.y, max u.z v.z⟩
-- Coordinatewise minimum of two monomials.
def pmin (u v : P3) : P3 := ⟨min u.x v.x, min u.y v.y, min u.z v.z⟩

-- Transitivity of the coordinatewise order `ple`.
lemma lb2dPleTrans {a b c : P3} (h1 : ple a b) (h2 : ple b c) : ple a c := by
  rcases h1 with ⟨hx1,hy1,hz1⟩; rcases h2 with ⟨hx2,hy2,hz2⟩
  exact ⟨le_trans hx1 hx2, le_trans hy1 hy2, le_trans hz1 hz2⟩

-- Inclusive integer box `[l,u]` in `ℕ³`.
noncomputable def ibox (l u : P3) : Finset P3 := by
  classical
  exact (box u).filter (fun v => ple l v)

-- Membership characterization of an inclusive box.
lemma mem_ibox {l u v : P3} : v ∈ ibox l u ↔ ple l v ∧ ple v u := by
  classical
  unfold ibox
  rw [Finset.mem_filter, mem_box]
  tauto

-- An inclusive box with `l ≰ u` is empty.
lemma ibox_eq_empty_of_not_ple {l u : P3} (h : ¬ ple l u) : ibox l u = ∅ := by
  classical
  ext v
  rw [mem_ibox]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨hlv, hvu⟩
  exact h (lb2dPleTrans hlv hvu)

-- An inclusive box with lower corner `0` is the standard box.
lemma ibox_eq_box (u : P3) : ibox pzero u = box u := by
  ext v; rw [mem_ibox, mem_box]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by simp [ple, pzero], h⟩

-- Intersection of two inclusive boxes is an inclusive box with max/min corners.
lemma ibox_inter (l1 u1 l2 u2 : P3) :
    ibox l1 u1 ∩ ibox l2 u2 = ibox (pmax l1 l2) (pmin u1 u2) := by
  ext v
  simp only [Finset.mem_inter, mem_ibox, pmax, pmin, ple]
  constructor
  · rintro ⟨⟨⟨a1,b1,c1⟩,⟨d1,e1,f1⟩⟩,⟨⟨a2,b2,c2⟩,⟨d2,e2,f2⟩⟩⟩
    exact ⟨⟨max_le a1 a2, max_le b1 b2, max_le c1 c2⟩,
      ⟨le_min d1 d2, le_min e1 e2, le_min f1 f2⟩⟩
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
    exact ⟨⟨⟨le_trans (le_max_left _ _) a, le_trans (le_max_left _ _) b,
      le_trans (le_max_left _ _) c⟩,
      ⟨le_trans d (min_le_left _ _), le_trans e (min_le_left _ _), le_trans f (min_le_left _ _)⟩⟩,
      ⟨⟨le_trans (le_max_right _ _) a, le_trans (le_max_right _ _) b,
      le_trans (le_max_right _ _) c⟩,
      ⟨le_trans d (min_le_right _ _), le_trans e (min_le_right _ _), le_trans f (min_le_right _ _)⟩⟩⟩

-- `0 ≤ v` coordinatewise for every monomial.
lemma pzero_ple (v : P3) : ple pzero v := by simp [ple, pzero]

-- Cancellation of a positive scalar in `ple`.
lemma ple_of_psmul_le {s : ℕ} (hs : 1 ≤ s) {a b : P3}
    (h : ple (psmul s a) (psmul s b)) : ple a b := by
  rcases h with ⟨hx, hy, hz⟩
  have hs0 : 0 < s := by omega
  simp only [psmul] at hx hy hz
  exact ⟨Nat.le_of_mul_le_mul_left hx hs0,
    Nat.le_of_mul_le_mul_left hy hs0,
    Nat.le_of_mul_le_mul_left hz hs0⟩

-- Cardinality of a box is the product of its three side lengths.
lemma lb2dBoxCard (w : P3) : (box w).card = (w.x + 1) * (w.y + 1) * (w.z + 1) := by
  let f : Fin (w.x + 1) × Fin (w.y + 1) × Fin (w.z + 1) → P3 :=
    fun p => ⟨(p.1 : ℕ), (p.2.1 : ℕ), (p.2.2 : ℕ)⟩
  have hinj : Function.Injective f := by
    intro a b h
    rcases a with ⟨ax, ay, az⟩
    rcases b with ⟨bx, byy, bz⟩
    simp only [f, P3.mk.injEq] at h
    obtain ⟨hx, hy, hz⟩ := h
    ext <;> assumption
  have hbox : box w = Finset.univ.image f := by
    ext u
    rw [mem_box, Finset.mem_image]
    constructor
    · rintro ⟨hx, hy, hz⟩
      refine ⟨(⟨u.x, Nat.lt_succ_of_le hx⟩, ⟨u.y, Nat.lt_succ_of_le hy⟩,
        ⟨u.z, Nat.lt_succ_of_le hz⟩), Finset.mem_univ _, ?_⟩
      apply P3.ext' <;> rfl
    · rintro ⟨p, -, rfl⟩
      exact ⟨Nat.lt_succ_iff.mp p.1.isLt, Nat.lt_succ_iff.mp p.2.1.isLt,
        Nat.lt_succ_iff.mp p.2.2.isLt⟩
  rw [hbox, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp [Fintype.card_prod, mul_assoc]

-- Cardinality of a nonempty inclusive box.
lemma ibox_card_of_ple {l u : P3} (h : ple l u) :
    (ibox l u).card = (u.x - l.x + 1) * (u.y - l.y + 1) * (u.z - l.z + 1) := by
  rcases h with ⟨hx, hy, hz⟩
  let f : Fin (u.x - l.x + 1) × Fin (u.y - l.y + 1) × Fin (u.z - l.z + 1) → P3 :=
    fun p => ⟨l.x + (p.1 : ℕ), l.y + (p.2.1 : ℕ), l.z + (p.2.2 : ℕ)⟩
  have hinj : Function.Injective f := by
    intro a b h
    rcases a with ⟨ax, ay, az⟩
    rcases b with ⟨bx, byy, bz⟩
    simp only [f, P3.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hx' : (ax : ℕ) = (bx : ℕ) := by omega
    have hy' : (ay : ℕ) = (byy : ℕ) := by omega
    have hz' : (az : ℕ) = (bz : ℕ) := by omega
    ext <;> assumption
  have hbox : ibox l u = Finset.univ.image f := by
    ext v
    rw [mem_ibox, Finset.mem_image]
    constructor
    · rintro ⟨hlv, hvu⟩
      rcases hlv with ⟨hlx, hly, hlz⟩
      rcases hvu with ⟨hvx, hvy, hvz⟩
      refine ⟨(⟨v.x - l.x, by omega⟩, ⟨v.y - l.y, by omega⟩,
        ⟨v.z - l.z, by omega⟩), Finset.mem_univ _, ?_⟩
      apply P3.ext' <;> simp [f] <;> omega
    · rintro ⟨p, -, rfl⟩
      constructor
      · simp only [f, ple]
        constructor <;> omega
      · simp only [f, ple]
        constructor
        · have := p.1.isLt; omega
        · constructor
          · have := p.2.1.isLt; omega
          · have := p.2.2.isLt; omega
  rw [hbox, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp [Fintype.card_prod, mul_assoc]

-- Cardinality of a scaled inclusive box; empty if the base interval is empty.
lemma ibox_card_scaled {L U : P3} {s : ℕ} (hs : 1 ≤ s) :
    (ibox (psmul s L) (psmul s U)).card =
      if ple L U then
        ((U.x - L.x) * s + 1) * ((U.y - L.y) * s + 1) * ((U.z - L.z) * s + 1)
      else 0 := by
  classical
  by_cases hLU : ple L U
  · rw [if_pos hLU]
    have hX : ple (psmul s L) (psmul s U) := by
      rcases hLU with ⟨hx, hy, hz⟩
      exact ⟨Nat.mul_le_mul_left s hx, Nat.mul_le_mul_left s hy, Nat.mul_le_mul_left s hz⟩
    rw [ibox_card_of_ple hX]
    rcases hLU with ⟨hx, hy, hz⟩
    simp only [psmul]
    have hx' : s * U.x - s * L.x = (U.x - L.x) * s := by
      rw [← Nat.mul_sub_left_distrib, Nat.mul_comm]
    have hy' : s * U.y - s * L.y = (U.y - L.y) * s := by
      rw [← Nat.mul_sub_left_distrib, Nat.mul_comm]
    have hz' : s * U.z - s * L.z = (U.z - L.z) * s := by
      rw [← Nat.mul_sub_left_distrib, Nat.mul_comm]
    rw [hx', hy', hz']
  · rw [if_neg hLU]
    have hnot : ¬ ple (psmul s L) (psmul s U) := by
      intro hX; exact hLU (ple_of_psmul_le hs hX)
    rw [ibox_eq_empty_of_not_ple hnot, Finset.card_empty]

-- scaling min/max
-- Auxiliary declaration used in the formalization of `prop:lb2dilation`.
lemma sup'_mul_comm {n : ℕ} {t : Finset (Fin n)} (h : t.Nonempty)
    (f : Fin n → ℕ) (c : ℕ) :
    t.sup' h (fun i => c * f i) = c * t.sup' h f := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    exact Nat.mul_le_mul_left c (Finset.le_sup' f hi)
  · obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' h f
    rw [hEq]
    exact Finset.le_sup' (fun j => c * f j) hi

-- Auxiliary declaration used in the formalization of `prop:lb2dilation`.
lemma inf'_mul_comm {n : ℕ} {t : Finset (Fin n)} (h : t.Nonempty)
    (f : Fin n → ℕ) (c : ℕ) :
    t.inf' h (fun i => c * f i) = c * t.inf' h f := by
  apply le_antisymm
  · obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf' h f
    rw [hEq]
    exact Finset.inf'_le (fun j => c * f j) hi
  · apply Finset.le_inf'
    intro i hi
    exact Nat.mul_le_mul_left c (Finset.inf'_le f hi)

-- base min/max functions total
-- Coordinatewise infimum of a family of base corners, totalized at `0`.
def baseInf {n : ℕ} (U : Fin n → P3) (t : Finset (Fin n)) : P3 :=
  if h : t.Nonempty then
    ⟨t.inf' h (fun i => (U i).x), t.inf' h (fun i => (U i).y), t.inf' h (fun i => (U i).z)⟩
  else pzero

-- Coordinatewise supremum of a family of base corners, totalized at `0`.
def baseSup {n : ℕ} (L : Fin n → P3) (t : Finset (Fin n)) : P3 :=
  if h : t.Nonempty then
    ⟨t.sup' h (fun i => (L i).x), t.sup' h (fun i => (L i).y), t.sup' h (fun i => (L i).z)⟩
  else pzero

-- x-coordinate of `baseSup`.
lemma baseSup_x {n : ℕ} {L : Fin n → P3} {t : Finset (Fin n)} (h : t.Nonempty) :
    (baseSup L t).x = t.sup' h (fun i => (L i).x) := by
  simp [baseSup, h]
-- y-coordinate of `baseSup`.
lemma baseSup_y {n : ℕ} {L : Fin n → P3} {t : Finset (Fin n)} (h : t.Nonempty) :
    (baseSup L t).y = t.sup' h (fun i => (L i).y) := by
  simp [baseSup, h]
-- z-coordinate of `baseSup`.
lemma baseSup_z {n : ℕ} {L : Fin n → P3} {t : Finset (Fin n)} (h : t.Nonempty) :
    (baseSup L t).z = t.sup' h (fun i => (L i).z) := by
  simp [baseSup, h]
-- x-coordinate of `baseInf`.
lemma baseInf_x {n : ℕ} {U : Fin n → P3} {t : Finset (Fin n)} (h : t.Nonempty) :
    (baseInf U t).x = t.inf' h (fun i => (U i).x) := by
  simp [baseInf, h]
-- y-coordinate of `baseInf`.
lemma baseInf_y {n : ℕ} {U : Fin n → P3} {t : Finset (Fin n)} (h : t.Nonempty) :
    (baseInf U t).y = t.inf' h (fun i => (U i).y) := by
  simp [baseInf, h]
-- z-coordinate of `baseInf`.
lemma baseInf_z {n : ℕ} {U : Fin n → P3} {t : Finset (Fin n)} (h : t.Nonempty) :
    (baseInf U t).z = t.inf' h (fun i => (U i).z) := by
  simp [baseInf, h]

-- Auxiliary declaration used in the formalization of `prop:lb2dilation`.
lemma inf'_ibox_eq {n : ℕ} {L U : Fin n → P3} {s : ℕ} {t : Finset (Fin n)}
    (h : t.Nonempty) :
    t.inf' h (fun i => ibox (psmul s (L i)) (psmul s (U i))) =
      ibox (psmul s (baseSup L t)) (psmul s (baseInf U t)) := by
  ext v
  rw [Finset.mem_inf', mem_ibox]
  constructor
  · intro H
    rcases v with ⟨vx, vy, vz⟩
    constructor
    · simp only [psmul, ple]
      constructor
      · rw [baseSup_x h, ← sup'_mul_comm h (fun i => (L i).x) s]
        apply Finset.sup'_le
        intro i hi
        have := (mem_ibox.mp (H i hi)).1
        simp only [psmul, ple] at this
        exact this.1
      · constructor
        · rw [baseSup_y h, ← sup'_mul_comm h (fun i => (L i).y) s]
          apply Finset.sup'_le
          intro i hi
          have := (mem_ibox.mp (H i hi)).1
          simp only [psmul, ple] at this
          exact this.2.1
        · rw [baseSup_z h, ← sup'_mul_comm h (fun i => (L i).z) s]
          apply Finset.sup'_le
          intro i hi
          have := (mem_ibox.mp (H i hi)).1
          simp only [psmul, ple] at this
          exact this.2.2
    · simp only [psmul, ple]
      constructor
      · rw [baseInf_x h, ← inf'_mul_comm h (fun i => (U i).x) s]
        apply Finset.le_inf'
        intro i hi
        have := (mem_ibox.mp (H i hi)).2
        simp only [psmul, ple] at this
        exact this.1
      · constructor
        · rw [baseInf_y h, ← inf'_mul_comm h (fun i => (U i).y) s]
          apply Finset.le_inf'
          intro i hi
          have := (mem_ibox.mp (H i hi)).2
          simp only [psmul, ple] at this
          exact this.2.1
        · rw [baseInf_z h, ← inf'_mul_comm h (fun i => (U i).z) s]
          apply Finset.le_inf'
          intro i hi
          have := (mem_ibox.mp (H i hi)).2
          simp only [psmul, ple] at this
          exact this.2.2
  · intro H i hi
    rw [mem_ibox]
    constructor
    · have hlow := H.1
      simp only [psmul, ple] at hlow ⊢
      have hxi : (L i).x ≤ t.sup' h (fun j => (L j).x) := Finset.le_sup' (f := fun j => (L j).x) hi
      have hyi : (L i).y ≤ t.sup' h (fun j => (L j).y) := Finset.le_sup' (f := fun j => (L j).y) hi
      have hzi : (L i).z ≤ t.sup' h (fun j => (L j).z) := Finset.le_sup' (f := fun j => (L j).z) hi
      rw [baseSup_x h] at hlow
      rw [baseSup_y h] at hlow
      rw [baseSup_z h] at hlow
      exact ⟨le_trans (Nat.mul_le_mul_left s hxi) hlow.1,
        le_trans (Nat.mul_le_mul_left s hyi) hlow.2.1,
        le_trans (Nat.mul_le_mul_left s hzi) hlow.2.2⟩
    · have hup := H.2
      simp only [psmul, ple] at hup ⊢
      have hxi : (t.inf' h (fun j => (U j).x)) ≤ (U i).x := Finset.inf'_le _ hi
      have hyi : (t.inf' h (fun j => (U j).y)) ≤ (U i).y := Finset.inf'_le _ hi
      have hzi : (t.inf' h (fun j => (U j).z)) ≤ (U i).z := Finset.inf'_le _ hi
      rw [baseInf_x h] at hup
      rw [baseInf_y h] at hup
      rw [baseInf_z h] at hup
      exact ⟨le_trans hup.1 (Nat.mul_le_mul_left s hxi),
        le_trans hup.2.1 (Nat.mul_le_mul_left s hyi),
        le_trans hup.2.2 (Nat.mul_le_mul_left s hzi)⟩


/-! ## Union of scaled boxes and its cubic polynomial cardinality -/

-- Finite union of scaled inclusive boxes indexed by `Fin n`.
def linUnion {n : ℕ} (L U : Fin n → P3) (s : ℕ) : Finset P3 :=
  (Finset.univ : Finset (Fin n)).biUnion fun i =>
    ibox (psmul s (L i)) (psmul s (U i))

-- Inclusion-exclusion sign `(-1)^{|t|+1}`.
def signSub {n : ℕ} (t : Finset (Fin n)) : ℤ := (-1 : ℤ) ^ (t.card + 1)

-- x-width of the base intersection box associated with a subset.
def widthX {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  (((baseInf U t).x - (baseSup L t).x : ℕ) : ℤ)
-- y-width of the base intersection box associated with a subset.
def widthY {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  (((baseInf U t).y - (baseSup L t).y : ℕ) : ℤ)
-- z-width of the base intersection box associated with a subset.
def widthZ {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  (((baseInf U t).z - (baseSup L t).z : ℕ) : ℤ)

-- Constant coefficient of the inclusion-exclusion cubic term.
def coeff0 {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  if h : t.Nonempty ∧ ple (baseSup L t) (baseInf U t) then signSub t else 0
-- Cubic coefficient of `s` in the inclusion-exclusion term.
def coeff1 {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  if h : t.Nonempty ∧ ple (baseSup L t) (baseInf U t) then
    signSub t * (widthX L U t + widthY L U t + widthZ L U t)
  else 0
-- Cubic coefficient of `s^2` in the inclusion-exclusion term.
def coeff2 {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  if h : t.Nonempty ∧ ple (baseSup L t) (baseInf U t) then
    signSub t * (widthX L U t * widthY L U t + widthX L U t * widthZ L U t +
      widthY L U t * widthZ L U t)
  else 0
-- Cubic coefficient of `s^3` in the inclusion-exclusion term.
def coeff3 {n : ℕ} (L U : Fin n → P3) (t : Finset (Fin n)) : ℤ :=
  if h : t.Nonempty ∧ ple (baseSup L t) (baseInf U t) then
    signSub t * (widthX L U t * widthY L U t * widthZ L U t)
  else 0

-- Reindex a sum over a filtered subtype as a filtered sum over the ambient finite set.
lemma sum_filter_subtype {ι M : Type _} [AddCommMonoid M] (F : Finset ι)
    (p : ι → Prop) [DecidablePred p] (f : ι → M) :
    (∑ t : {x // x ∈ F.filter p}, f t.val) =
      ∑ t ∈ F, if p t then f t else 0 := by
  rw [Finset.sum_coe_sort]
  rw [Finset.sum_filter]

-- Inclusion-exclusion formula for the cardinality of `linUnion`.
lemma linUnion_card_ie {n : ℕ} (L U : Fin n → P3) (s : ℕ) :
    ((linUnion L U s).card : ℤ) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        if h : t.Nonempty then
          signSub t * ((t.inf' h (fun i => ibox (psmul s (L i)) (psmul s (U i)))).card : ℤ)
        else 0 := by
  classical
  let S : Fin n → Finset P3 := fun i => ibox (psmul s (L i)) (psmul s (U i))
  let F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  rw [linUnion]
  rw [Finset.inclusion_exclusion_card_biUnion]
  have hcongr : (∑ t : {x // x ∈ F.filter (fun t => t.Nonempty)},
        (-1 : ℤ) ^ (t.val.card + 1) * ((t.val.inf' (by
          have := (Finset.mem_filter.mp t.property).2
          exact this) S).card : ℤ)) =
      ∑ t : {x // x ∈ F.filter (fun t => t.Nonempty)},
        (if h : t.val.Nonempty then signSub t.val * ((t.val.inf' h S).card : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro t _
    have hne : t.val.Nonempty := (Finset.mem_filter.mp t.property).2
    simp only [signSub, hne, dif_pos]
  rw [hcongr]
  rw [sum_filter_subtype F (fun t => t.Nonempty)
    (fun t => if h : t.Nonempty then signSub t * ((t.inf' h S).card : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hne : t.Nonempty <;> simp [hne, S]

-- Pointwise equality between one inclusion-exclusion term and its cubic polynomial.
lemma term_eq_poly {n : ℕ} {L U : Fin n → P3} {s : ℕ} (hs : 1 ≤ s)
    (t : Finset (Fin n)) :
    (if h : t.Nonempty then
        signSub t * ((t.inf' h (fun i => ibox (psmul s (L i)) (psmul s (U i)))).card : ℤ)
      else 0) =
    coeff0 L U t + coeff1 L U t * (s : ℤ) + coeff2 L U t * (s : ℤ) ^ 2 +
      coeff3 L U t * (s : ℤ) ^ 3 := by
  by_cases hne : t.Nonempty
  · rw [dif_pos hne]
    rw [inf'_ibox_eq (L := L) (U := U) (s := s) hne]
    rw [ibox_card_scaled (L := baseSup L t) (U := baseInf U t) hs]
    by_cases hle : ple (baseSup L t) (baseInf U t)
    · rw [if_pos hle]
      have hcond : t.Nonempty ∧ ple (baseSup L t) (baseInf U t) := ⟨hne, hle⟩
      simp only [coeff0, coeff1, coeff2, coeff3, dif_pos hcond, widthX, widthY, widthZ]
      push_cast
      ring
    · rw [if_neg hle]
      have hnot : ¬ (t.Nonempty ∧ ple (baseSup L t) (baseInf U t)) := fun h => hle h.2
      simp only [coeff0, coeff1, coeff2, coeff3, dif_neg hnot]
      ring
  · rw [dif_neg hne]
    have hnot : ¬ (t.Nonempty ∧ ple (baseSup L t) (baseInf U t)) := fun h => hne h.1
    simp only [coeff0, coeff1, coeff2, coeff3, dif_neg hnot]
    ring

-- Cardinality of `linUnion` is a cubic polynomial in `s` with coefficient sums.
lemma linUnion_card_poly {n : ℕ} (L U : Fin n → P3) (s : ℕ) (hs : 1 ≤ s) :
    ((linUnion L U s).card : ℤ) =
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff0 L U t) +
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff1 L U t) * (s : ℤ) +
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff2 L U t) * (s : ℤ) ^ 2 +
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff3 L U t) * (s : ℤ) ^ 3 := by
  rw [linUnion_card_ie]
  have hpoint : ∀ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (if h : t.Nonempty then
        signSub t * ((t.inf' h (fun i => ibox (psmul s (L i)) (psmul s (U i)))).card : ℤ)
       else 0) =
      coeff0 L U t + coeff1 L U t * (s : ℤ) + coeff2 L U t * (s : ℤ) ^ 2 +
        coeff3 L U t * (s : ℤ) ^ 3 := fun t _ => term_eq_poly hs t
  rw [Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]

-- Test instantiation for X
-- The five base corners `B = {(5,4,9),(5,9,4),(6,11,2),(9,5,5),(14,3,4)}`.
def Bc : Fin 5 → P3
  | 0 => ⟨5,4,9⟩
  | 1 => ⟨5,9,4⟩
  | 2 => ⟨6,11,2⟩
  | 3 => ⟨9,5,5⟩
  | 4 => ⟨14,3,4⟩

-- The doubled base corners `2·B`, used for scaled boxes `s·(2b)`.
def B2c : Fin 5 → P3 := fun i => psmul 2 (Bc i)

-- The even-dilation downset `X_s`, the lower union of the five boxes `[0,2s b]`.
def Xset (s : ℕ) : Finset P3 := linUnion (fun _ : Fin 5 => pzero) B2c s

/-! ## Test L, Lcap, E computations -/

-- The loop-box auxiliary union `Y_s = ⋃_b [0, s b]`.
def Lset (s : ℕ) : Finset P3 := linUnion (fun _ : Fin 5 => pzero) Bc s

-- Base corners of `Y_s ∩ B_{2s b_i}`.
def LcapU (i : Fin 5) : Fin 5 → P3 := fun k => pmin (Bc k) (B2c i)
-- The intersection `Y_s ∩ B_{2s b_i}`, as a scaled box union.
def LcapSet (i : Fin 5) (s : ℕ) : Finset P3 := linUnion (fun _ : Fin 5 => pzero) (LcapU i) s

-- Base lower corner of the reflected box `w_j - (B_{w_i})` inside `B_{w_j}`.
def Rbase (i j : Fin 5) : P3 := psub (B2c j) (B2c i)

/-! ## Scaling, subtraction, min/max helpers -/

-- Scaling the zero monomial gives zero.
lemma pzero_psmul (s : ℕ) : psmul s pzero = pzero := by
  apply P3.ext' <;> simp [psmul, pzero]

-- Associativity of iterated scaling of monomials.
lemma psmul_psmul (a b : ℕ) (u : P3) : psmul a (psmul b u) = psmul (a * b) u := by
  apply P3.ext' <;> simp [psmul, Nat.mul_assoc]

-- `s` times doubled vector equals `2s` times the vector.
lemma psmul_two_mul (s : ℕ) (u : P3) : psmul s (psmul 2 u) = psmul (2 * s) u := by
  rw [psmul_psmul, Nat.mul_comm]

-- Cancellation of a positive scalar in `ple`.
lemma ple_of_psmul_le' {s : ℕ} (hs : 1 ≤ s) {a b : P3}
    (h : ple (psmul s a) (psmul s b)) : ple a b :=
  ple_of_psmul_le hs h

-- Monotonicity of scaling for `ple`.
lemma ple_psmul_of_ple {s : ℕ} {a b : P3} (h : ple a b) :
    ple (psmul s a) (psmul s b) := by
  rcases h with ⟨hx, hy, hz⟩
  exact ⟨Nat.mul_le_mul_left s hx, Nat.mul_le_mul_left s hy, Nat.mul_le_mul_left s hz⟩

-- Scaling by a positive scalar reflects `ple`.
lemma ple_psmul_iff {s : ℕ} (hs : 1 ≤ s) (a b : P3) :
    ple (psmul s a) (psmul s b) ↔ ple a b :=
  ⟨ple_of_psmul_le hs, ple_psmul_of_ple⟩

-- Scaled truncated subtraction agrees with base truncated subtraction.
lemma psub_psmul (s : ℕ) (u v : P3) :
    psub (psmul s u) (psmul s v) = psmul s (psub u v) := by
  apply P3.ext'
  · simp only [psub_x, psmul, Nat.mul_sub_left_distrib]
  · simp only [psub_y, psmul, Nat.mul_sub_left_distrib]
  · simp only [psub_z, psmul, Nat.mul_sub_left_distrib]

-- Scaling commutes with coordinatewise minimum.
lemma pmin_psmul (s : ℕ) (u v : P3) :
    pmin (psmul s u) (psmul s v) = psmul s (pmin u v) := by
  apply P3.ext'
  · simp only [pmin, psmul]
    rcases le_total u.x v.x with h | h
    · rw [min_eq_left (Nat.mul_le_mul_left s h), min_eq_left h]
    · rw [min_eq_right (Nat.mul_le_mul_left s h), min_eq_right h]
  · simp only [pmin, psmul]
    rcases le_total u.y v.y with h | h
    · rw [min_eq_left (Nat.mul_le_mul_left s h), min_eq_left h]
    · rw [min_eq_right (Nat.mul_le_mul_left s h), min_eq_right h]
  · simp only [pmin, psmul]
    rcases le_total u.z v.z with h | h
    · rw [min_eq_left (Nat.mul_le_mul_left s h), min_eq_left h]
    · rw [min_eq_right (Nat.mul_le_mul_left s h), min_eq_right h]

-- Coordinatewise maximum with zero on the left.
lemma pmax_zero_left (u : P3) : pmax pzero u = u := by
  apply P3.ext' <;> simp [pmax, pzero]
-- Coordinatewise maximum with zero on the right.
lemma pmax_zero_right (u : P3) : pmax u pzero = u := by
  apply P3.ext' <;> simp [pmax, pzero]

-- Coordinatewise minimum with zero on the left.
lemma pmin_zero_left (u : P3) : pmin pzero u = pzero := by
  apply P3.ext' <;> simp [pmin, pzero]

-- Auxiliary declaration used in the formalization of `prop:lb2dilation`.
lemma box_inter' (u v : P3) : box u ∩ box v = box (pmin u v) := by
  ext a
  simp only [Finset.mem_inter, mem_box, pmin, ple]
  constructor
  · rintro ⟨⟨h1,h2,h3⟩,⟨k1,k2,k3⟩⟩
    exact ⟨le_min h1 k1, le_min h2 k2, le_min h3 k3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨le_trans h1 (min_le_left _ _), le_trans h2 (min_le_left _ _),
        le_trans h3 (min_le_left _ _)⟩,
      ⟨le_trans h1 (min_le_right _ _), le_trans h2 (min_le_right _ _),
        le_trans h3 (min_le_right _ _)⟩⟩

-- The five base corners are pairwise incomparable.
lemma Bc_incomp : ∀ i j : Fin 5, i ≠ j → ¬ ple (Bc i) (Bc j) := by
  decide

-- All coordinates of the five base corners are positive.
lemma Bc_pos : ∀ i : Fin 5, 0 < (Bc i).x ∧ 0 < (Bc i).y ∧ 0 < (Bc i).z := by
  decide

-- Every scaled corner `2s b_i` is nonzero for `s ≥ 1`.
lemma wpt_ne_zero {s : ℕ} (hs : 1 ≤ s) (i : Fin 5) : psmul (2 * s) (Bc i) ≠ pzero := by
  intro h
  have hpos := Bc_pos i
  have hs2 : 0 < 2 * s := by omega
  have hx : (psmul (2 * s) (Bc i)).x = 0 := by rw [h]; rfl
  simp only [psmul] at hx
  have : 0 < (2 * s) * (Bc i).x := Nat.mul_pos hs2 hpos.1
  omega

-- Distinct scaled corners are incomparable for `s ≥ 1`.
lemma wpt_not_le_other {s : ℕ} (hs : 1 ≤ s) {i j : Fin 5}
    (h : ple (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j))) : i = j := by
  by_contra hne
  exact Bc_incomp i j hne (ple_of_psmul_le (by omega : 1 ≤ 2 * s) h)

/-! ## Box unions indexed by zero lower bounds -/

-- `X_s` is the union of the five boxes `[0,2s b_i]`.
lemma Xset_eq_wpt_union (s : ℕ) :
    Xset s = (Finset.univ : Finset (Fin 5)).biUnion fun i =>
      box (psmul (2 * s) (Bc i)) := by
  unfold Xset linUnion
  apply Finset.biUnion_congr rfl
  intro i _
  rw [pzero_psmul, ibox_eq_box]
  exact congrArg box (psmul_two_mul s (Bc i))

-- `Y_s` is the union of the five boxes `[0,s b_i]`.
lemma Lset_eq_union (s : ℕ) :
    Lset s = (Finset.univ : Finset (Fin 5)).biUnion fun i => box (psmul s (Bc i)) := by
  unfold Lset linUnion
  apply Finset.biUnion_congr rfl
  intro i _
  rw [pzero_psmul, ibox_eq_box]

-- Membership characterization of `X_s`.
lemma mem_Xset_iff (s : ℕ) (u : P3) :
    u ∈ Xset s ↔ ∃ i : Fin 5, ple u (psmul (2 * s) (Bc i)) := by
  rw [Xset_eq_wpt_union]
  simp [mem_box]

-- Membership characterization of `Y_s`.
lemma mem_Lset_iff (s : ℕ) (u : P3) :
    u ∈ Lset s ↔ ∃ i : Fin 5, ple u (psmul s (Bc i)) := by
  rw [Lset_eq_union]
  simp [mem_box]

-- `2u ∈ X_s ↔ u ∈ Y_s`.
lemma two_mul_mem_Xset_iff (s : ℕ) (u : P3) :
    padd u u ∈ Xset s ↔ u ∈ Lset s := by
  rw [mem_Xset_iff, mem_Lset_iff]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    have h' := h
    simp only [ple, padd_x, padd_y, padd_z, psmul] at h'
    simp only [ple, psmul]
    refine ⟨?_, ?_, ?_⟩
    · have := h'.1
      have h2 : 2 * u.x ≤ 2 * (s * (Bc i).x) := by
        calc 2 * u.x = u.x + u.x := by ring
          _ ≤ (2 * s) * (Bc i).x := this
          _ = 2 * (s * (Bc i).x) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
    · have := h'.2.1
      have h2 : 2 * u.y ≤ 2 * (s * (Bc i).y) := by
        calc 2 * u.y = u.y + u.y := by ring
          _ ≤ (2 * s) * (Bc i).y := this
          _ = 2 * (s * (Bc i).y) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
    · have := h'.2.2
      have h2 : 2 * u.z ≤ 2 * (s * (Bc i).z) := by
        calc 2 * u.z = u.z + u.z := by ring
          _ ≤ (2 * s) * (Bc i).z := this
          _ = 2 * (s * (Bc i).z) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    have h' := h
    simp only [ple, padd_x, padd_y, padd_z, psmul] at h' ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hx := h'.1
      have : (2 * s) * (Bc i).x = 2 * (s * (Bc i).x) := by ring
      rw [this]
      calc u.x + u.x = 2 * u.x := by ring
        _ ≤ 2 * (s * (Bc i).x) := Nat.mul_le_mul_left 2 hx
    · have hy := h'.2.1
      have : (2 * s) * (Bc i).y = 2 * (s * (Bc i).y) := by ring
      rw [this]
      calc u.y + u.y = 2 * u.y := by ring
        _ ≤ 2 * (s * (Bc i).y) := Nat.mul_le_mul_left 2 hy
    · have hz := h'.2.2
      have : (2 * s) * (Bc i).z = 2 * (s * (Bc i).z) := by ring
      rw [this]
      calc u.z + u.z = 2 * u.z := by ring
        _ ≤ 2 * (s * (Bc i).z) := Nat.mul_le_mul_left 2 hz

-- `Y_s ⊆ X_s`.
lemma Lset_subset_Xset (s : ℕ) : Lset s ⊆ Xset s := by
  intro u hu
  rw [mem_Lset_iff] at hu
  rw [mem_Xset_iff]
  rcases hu with ⟨i, h⟩
  refine ⟨i, ?_⟩
  apply lb2dPleTrans h
  simp only [ple, psmul]
  constructor
  · exact Nat.mul_le_mul_right ((Bc i).x) (by omega : s ≤ 2 * s)
  · constructor
    · exact Nat.mul_le_mul_right ((Bc i).y) (by omega : s ≤ 2 * s)
    · exact Nat.mul_le_mul_right ((Bc i).z) (by omega : s ≤ 2 * s)

-- The looped vertices of `X_s` are `Y_s \ {0}`.
lemma loopSet_Xset_eq (s : ℕ) (hs : 1 ≤ s) :
    loopSet (Xset s) = (Lset s).erase pzero := by
  classical
  ext u
  rw [loopSet, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨huV, h2u⟩
    rw [mem_verts] at huV
    refine ⟨huV.2.1, ?_⟩
    exact (two_mul_mem_Xset_iff s u).mp h2u
  · rintro ⟨hu0, huL⟩
    refine ⟨?_, (two_mul_mem_Xset_iff s u).mpr huL⟩
    rw [mem_verts]
    refine ⟨?_, hu0, ?_⟩
    · exact Lset_subset_Xset s huL
    · refine ⟨u, Lset_subset_Xset s huL, hu0, ?_⟩
      exact (two_mul_mem_Xset_iff s u).mpr huL

-- `X_s` is a divisor-closed finite set.
lemma Xset_isDivset (s : ℕ) : IsDivset (Xset s) := by
  constructor
  · rw [mem_Xset_iff]
    refine ⟨0, ?_⟩
    exact pzero_ple _
  · intro u hu v hv
    rw [mem_Xset_iff] at hu ⊢
    rcases hu with ⟨i, hi⟩
    exact ⟨i, lb2dPleTrans hv hi⟩

-- The corners of `X_s` are exactly the five scaled corners `2s b_i`.
lemma corners_Xset_eq (s : ℕ) (hs : 1 ≤ s) :
    corners (Xset s) = (Finset.univ : Finset (Fin 5)).image (fun i => psmul (2 * s) (Bc i)) := by
  classical
  ext u
  rw [mem_corners, Finset.mem_image]
  constructor
  · rintro ⟨huX, hu0, humax⟩
    rw [mem_Xset_iff] at huX
    rcases huX with ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hwiX : psmul (2 * s) (Bc i) ∈ Xset s := by
      rw [mem_Xset_iff]; exact ⟨i, by simp [ple]⟩
    have hEq := humax _ hwiX hi
    exact hEq
  · rintro ⟨i, -, rfl⟩
    refine ⟨?_, wpt_ne_zero hs i, ?_⟩
    · rw [mem_Xset_iff]; exact ⟨i, by simp [ple]⟩
    · intro v hv hle
      rw [mem_Xset_iff] at hv
      rcases hv with ⟨j, hj⟩
      have hij : i = j := wpt_not_le_other hs (lb2dPleTrans hle hj)
      subst hij
      rcases hle with ⟨h1, h2, h3⟩
      rcases hj with ⟨k1, k2, k3⟩
      apply P3.ext'
      · exact le_antisymm k1 h1
      · exact le_antisymm k2 h2
      · exact le_antisymm k3 h3

/-! ## More box and set-membership helpers -/

-- Monotonicity of standard boxes.
lemma lb2dBoxMono {u v : P3} (h : ple u v) : box u ⊆ box v := by
  intro z hz
  exact mem_box.mpr (lb2dPleTrans (mem_box.mp hz) h)

-- Monotonicity of `min` in its left argument.
lemma nat_min_mono_left {a b c : ℕ} (h : a ≤ b) : min a c ≤ min b c := by
  rw [min_def, min_def]
  split_ifs <;> omega

-- Monotonicity of `min` in its right argument.
lemma nat_min_mono_right {a b c : ℕ} (h : b ≤ c) : min a b ≤ min a c := by
  rw [min_def, min_def]
  split_ifs <;> omega

-- Coordinatewise minimum is monotone in its left argument.
lemma pmin_mono_left {a b c : P3} (h : ple a b) : ple (pmin a c) (pmin b c) := by
  rcases h with ⟨hx, hy, hz⟩
  exact ⟨nat_min_mono_left hx, nat_min_mono_left hy, nat_min_mono_left hz⟩

-- Coordinatewise minimum is monotone in its right argument.
lemma pmin_mono_right {a b c : P3} (h : ple b c) : ple (pmin a b) (pmin a c) := by
  rcases h with ⟨hx, hy, hz⟩
  exact ⟨nat_min_mono_right hx, nat_min_mono_right hy, nat_min_mono_right hz⟩

-- `u ≤ min(a,b)` iff `u ≤ a` and `u ≤ b`.
lemma ple_pmin_iff (u a b : P3) :
    ple u (pmin a b) ↔ ple u a ∧ ple u b := by
  constructor
  · intro h
    rcases h with ⟨hx, hy, hz⟩
    constructor
    · exact ⟨le_trans hx (min_le_left _ _), le_trans hy (min_le_left _ _),
        le_trans hz (min_le_left _ _)⟩
    · exact ⟨le_trans hx (min_le_right _ _), le_trans hy (min_le_right _ _),
        le_trans hz (min_le_right _ _)⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with ⟨h1x, h1y, h1z⟩
    rcases h2 with ⟨h2x, h2y, h2z⟩
    exact ⟨le_min h1x h2x, le_min h1y h2y, le_min h1z h2z⟩

-- Rewriting `s·(2b_i)` as `(2s)·b_i`.
lemma psmul_s_B2c (s : ℕ) (i : Fin 5) :
    psmul s (B2c i) = psmul (2 * s) (Bc i) := by
  simp [B2c, psmul_two_mul]

-- Membership in a union of scaled boxes anchored at zero.
lemma mem_linUnion_zero {n : ℕ} (U : Fin n → P3) (s : ℕ) (u : P3) :
    u ∈ linUnion (fun _ : Fin n => pzero) U s ↔
      ∃ i : Fin n, ple u (psmul s (U i)) := by
  unfold linUnion
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pzero_psmul, ibox_eq_box, mem_box]

-- Membership in the box of a scaled coordinatewise minimum.
lemma mem_box_pmin_scaled (s : ℕ) (u a b : P3) :
    u ∈ box (psmul s (pmin a b)) ↔
      ple u (psmul s a) ∧ ple u (psmul s b) := by
  rw [← pmin_psmul, ← box_inter', Finset.mem_inter, mem_box, mem_box]

-- Membership in an inclusive box with zero lower corner and scaled min upper corner.
lemma mem_ibox_pzero_pmin_scaled (s : ℕ) (u a b : P3) :
    u ∈ ibox pzero (psmul s (pmin a b)) ↔
      ple u (psmul s a) ∧ ple u (psmul s b) := by
  rw [ibox_eq_box]
  exact mem_box_pmin_scaled s u a b

-- `LcapSet i s = Y_s ∩ [0,2s b_i]`.
lemma mem_LcapSet_iff (s : ℕ) (i : Fin 5) (u : P3) :
    u ∈ LcapSet i s ↔
      u ∈ Lset s ∧ u ∈ box (psmul (2 * s) (Bc i)) := by
  unfold LcapSet
  rw [mem_linUnion_zero, mem_Lset_iff, mem_box]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : ple u (psmul s (pmin (Bc k) (B2c i))) := by simpa [LcapU] using hk
    rw [← pmin_psmul, ple_pmin_iff] at hk'
    refine ⟨⟨k, hk'.1⟩, ?_⟩
    rw [← psmul_s_B2c s i]
    exact hk'.2
  · rintro ⟨⟨k, hk⟩, hbi⟩
    refine ⟨k, ?_⟩
    simp only [LcapU]
    rw [← pmin_psmul, ple_pmin_iff]
    refine ⟨hk, ?_⟩
    rw [psmul_s_B2c s i]
    exact hbi

/-! ## Reduced five-box family for the E(i,j) complement union -/

-- Selection of the three `Y_s`-boxes kept per `i` in the reduced five-box family (padded if needed).
def Ekeep : Fin 5 → Fin 3 → Fin 5
  | 0 => ![1, 2, 4]
  | 1 => ![0, 4, 0]
  | 2 => ![0, 3, 4]
  | 3 => ![2, 2, 2]
  | 4 => ![0, 1, 2]

-- The set of selected `Y_s` box indices for a fixed `i`.
def EkeepSet (i : Fin 5) : Finset (Fin 5) :=
  (Finset.univ : Finset (Fin 3)).image (Ekeep i)

-- Any omitted `Y_s` box is contained in `B_{2s b_i}`, hence in the first box of the union.
lemma EkeepSet_omitted_covered :
    ∀ i k : Fin 5, k ∉ EkeepSet i → ple (Bc k) (B2c i) := by
  decide

-- Lower corners of the reduced five-box family for `E(i,j)`.
def EL5 (i j : Fin 5) : Fin 5 → P3 :=
  ![pzero, Rbase i j, pzero, pzero, pzero]

-- Upper corners of the reduced five-box family for `E(i,j)`.
def EU5 (i j : Fin 5) : Fin 5 → P3 :=
  ![pmin (B2c j) (B2c i), B2c j,
    pmin (Bc (Ekeep i 0)) (B2c j),
    pmin (Bc (Ekeep i 1)) (B2c j),
    pmin (Bc (Ekeep i 2)) (B2c j)]

-- Reduced five-box union representing `B_{w_j} ∩ (B_{w_i} ∪ refl ∪ Y_s)`.
def Eunion5 (i j : Fin 5) (s : ℕ) : Finset P3 :=
  linUnion (EL5 i j) (EU5 i j) s

-- Membership characterization of `Eunion5`.
lemma Eunion5_mem_iff (s : ℕ) (i j : Fin 5) (u : P3) :
    u ∈ Eunion5 i j s ↔
      u ∈ box (psmul (2 * s) (Bc j)) ∧
        (u ∈ box (psmul (2 * s) (Bc i)) ∨
         u ∈ ibox (psmul s (Rbase i j)) (psmul (2 * s) (Bc j)) ∨
         u ∈ Lset s) := by
  unfold Eunion5 linUnion
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · -- k = 0: B_j ∩ B_i
      simp [EL5, EU5] at hk
      rw [mem_ibox] at hk
      have hkbox : u ∈ box (psmul s (pmin (B2c j) (B2c i))) := by
        rw [mem_box]; exact hk.2
      have hboth := (mem_box_pmin_scaled s u (B2c j) (B2c i)).mp hkbox
      constructor
      · rw [mem_box, ← psmul_s_B2c s j]; exact hboth.1
      · left
        rw [mem_box, ← psmul_s_B2c s i]; exact hboth.2
    · -- k = 1: reflected box
      simp [EL5, EU5] at hk
      rw [mem_ibox] at hk
      refine ⟨?_, Or.inr (Or.inl ?_)⟩
      · rw [mem_box]
        have := hk.2
        rw [psmul_s_B2c s j] at this
        exact this
      · rw [mem_ibox]
        constructor
        · exact hk.1
        · rw [← psmul_s_B2c s j]; exact hk.2
    · -- k = 2
      simp [EL5, EU5] at hk
      rw [mem_ibox] at hk
      have hkbox : u ∈ box (psmul s (pmin (Bc (Ekeep i 0)) (B2c j))) := by
        rw [mem_box]; exact hk.2
      have hboth := (mem_box_pmin_scaled s u (Bc (Ekeep i 0)) (B2c j)).mp hkbox
      refine ⟨?_, Or.inr (Or.inr ?_)⟩
      · rw [mem_box, ← psmul_s_B2c s j]; exact hboth.2
      · rw [mem_Lset_iff]; exact ⟨Ekeep i 0, hboth.1⟩
    · -- k = 3
      simp [EL5, EU5] at hk
      rw [mem_ibox] at hk
      have hkbox : u ∈ box (psmul s (pmin (Bc (Ekeep i 1)) (B2c j))) := by
        rw [mem_box]; exact hk.2
      have hboth := (mem_box_pmin_scaled s u (Bc (Ekeep i 1)) (B2c j)).mp hkbox
      refine ⟨?_, Or.inr (Or.inr ?_)⟩
      · rw [mem_box, ← psmul_s_B2c s j]; exact hboth.2
      · rw [mem_Lset_iff]; exact ⟨Ekeep i 1, hboth.1⟩
    · -- k = 4
      simp [EL5, EU5] at hk
      rw [mem_ibox] at hk
      have hkbox : u ∈ box (psmul s (pmin (Bc (Ekeep i 2)) (B2c j))) := by
        rw [mem_box]; exact hk.2
      have hboth := (mem_box_pmin_scaled s u (Bc (Ekeep i 2)) (B2c j)).mp hkbox
      refine ⟨?_, Or.inr (Or.inr ?_)⟩
      · rw [mem_box, ← psmul_s_B2c s j]; exact hboth.2
      · rw [mem_Lset_iff]; exact ⟨Ekeep i 2, hboth.1⟩
  · rintro ⟨hbj, hdisj⟩
    have hbj' : ple u (psmul s (B2c j)) := by
      rw [psmul_s_B2c s j]
      exact mem_box.mp hbj
    rcases hdisj with hbi | hrefl | hL
    · -- choose k = 0
      refine ⟨0, ?_⟩
      simp [EL5, EU5]
      rw [pzero_psmul, mem_ibox_pzero_pmin_scaled]
      have hbi' : ple u (psmul s (B2c i)) := by
        rw [psmul_s_B2c s i]
        exact mem_box.mp hbi
      exact ⟨hbj', hbi'⟩
    · -- choose k = 1
      refine ⟨1, ?_⟩
      simp [EL5, EU5]
      rw [mem_ibox] at hrefl ⊢
      exact ⟨hrefl.1, by rw [psmul_s_B2c s j]; exact hrefl.2⟩
    · -- u ∈ Lset
      rw [mem_Lset_iff] at hL
      rcases hL with ⟨k, hk⟩
      by_cases hkeep : k ∈ EkeepSet i
      · rcases Finset.mem_image.mp hkeep with ⟨t, -, rfl⟩
        fin_cases t
        · refine ⟨2, ?_⟩
          simp [EL5, EU5]
          rw [pzero_psmul, mem_ibox_pzero_pmin_scaled]
          exact ⟨hk, hbj'⟩
        · refine ⟨3, ?_⟩
          simp [EL5, EU5]
          rw [pzero_psmul, mem_ibox_pzero_pmin_scaled]
          exact ⟨hk, hbj'⟩
        · refine ⟨4, ?_⟩
          simp [EL5, EU5]
          rw [pzero_psmul, mem_ibox_pzero_pmin_scaled]
          exact ⟨hk, hbj'⟩
      · have hcov := EkeepSet_omitted_covered i k hkeep
        have hbi' : ple u (psmul s (B2c i)) :=
          lb2dPleTrans hk (ple_psmul_of_ple hcov)
        refine ⟨0, ?_⟩
        simp [EL5, EU5]
        rw [pzero_psmul, mem_ibox_pzero_pmin_scaled]
        exact ⟨hbj', hbi'⟩


/-! ## Eset equality and cardinality reductions -/

-- Swap of a truncated subtraction in a `≤` inequality.
lemma nat_sub_le_swap (a b c : ℕ) : a - b ≤ c ↔ a - c ≤ b := by
  rw [Nat.sub_le_iff_le_add, Nat.sub_le_iff_le_add]
  constructor <;> intro h <;> omega

-- `w_j - u ∈ B_{w_i} ↔ w_j - w_i ≤ u`.
lemma psub_mem_box_iff (wj wi u : P3) :
    psub wj u ∈ box wi ↔ ple (psub wj wi) u := by
  rw [mem_box]
  rcases wj with ⟨ax, ay, az⟩
  rcases wi with ⟨bx, byy, bz⟩
  rcases u with ⟨cx, cy, cz⟩
  simp only [psub, ple]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(nat_sub_le_swap ax cx bx).mp h1,
      (nat_sub_le_swap ay cy byy).mp h2,
      (nat_sub_le_swap az cz bz).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(nat_sub_le_swap ax cx bx).mpr h1,
      (nat_sub_le_swap ay cy byy).mpr h2,
      (nat_sub_le_swap az cz bz).mpr h3⟩

-- Scaled reflection lower corner equals `w_j - w_i`.
lemma Rbase_scale (s : ℕ) (i j : Fin 5) :
    psmul s (Rbase i j) =
      psub (psmul (2 * s) (Bc j)) (psmul (2 * s) (Bc i)) := by
  unfold Rbase
  rw [← psub_psmul s (B2c j) (B2c i)]
  rw [psmul_s_B2c s j, psmul_s_B2c s i]

-- Exact set equality for `Eset(X_s,w_i,w_j) = B_{w_j} \ Eunion5`.
lemma Eset_eq_Xset (s : ℕ) (hs : 1 ≤ s) (i j : Fin 5) :
    Eset (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j)) =
      box (psmul (2 * s) (Bc j)) \ Eunion5 i j s := by
  classical
  ext u
  rw [Finset.mem_sdiff]
  unfold Eset
  rw [Finset.mem_filter, mem_S2]
  constructor
  · rintro ⟨⟨huBj, huBi, hpsub⟩, hloop⟩
    refine ⟨huBj, ?_⟩
    intro hE
    rw [Eunion5_mem_iff] at hE
    rcases hE with ⟨_, hcase⟩
    rcases hcase with hbox | hrefl | hL
    · exact huBi hbox
    · rw [mem_ibox] at hrefl
      have huple : ple u (psmul (2 * s) (Bc j)) := mem_box.mp huBj
      have hpsubin : psub (psmul (2 * s) (Bc j)) u ∈ box (psmul (2 * s) (Bc i)) := by
        rw [psub_mem_box_iff]
        rw [← Rbase_scale s i j]
        exact hrefl.1
      exact hpsub hpsubin
    · apply hloop
      exact (two_mul_mem_Xset_iff s u).mpr hL
  · rintro ⟨huBj, hnotE⟩
    have huple : ple u (psmul (2 * s) (Bc j)) := mem_box.mp huBj
    have hnot3 : ¬ (u ∈ box (psmul (2 * s) (Bc i)) ∨
        u ∈ ibox (psmul s (Rbase i j)) (psmul (2 * s) (Bc j)) ∨
        u ∈ Lset s) := by
      intro H
      apply hnotE
      rw [Eunion5_mem_iff]
      exact ⟨huBj, H⟩
    have huBi : u ∉ box (psmul (2 * s) (Bc i)) := fun h => hnot3 (Or.inl h)
    have hnotrefl : u ∉ ibox (psmul s (Rbase i j)) (psmul (2 * s) (Bc j)) :=
      fun h => hnot3 (Or.inr (Or.inl h))
    have hnotL : u ∉ Lset s := fun h => hnot3 (Or.inr (Or.inr h))
    have hpsub : psub (psmul (2 * s) (Bc j)) u ∉ box (psmul (2 * s) (Bc i)) := by
      intro hsub
      apply hnotrefl
      rw [mem_ibox]
      have hlower : ple (psub (psmul (2 * s) (Bc j)) (psmul (2 * s) (Bc i))) u :=
        (psub_mem_box_iff _ _ _).mp hsub
      constructor
      · rw [Rbase_scale s i j]
        exact hlower
      · exact huple
    refine ⟨⟨huBj, huBi, hpsub⟩, ?_⟩
    intro hloop
    apply hnotL
    exact (two_mul_mem_Xset_iff s u).mp hloop

-- `Eunion5` is contained in `B_{w_j}`.
lemma Eunion5_subset_box_wj (s : ℕ) (i j : Fin 5) :
    Eunion5 i j s ⊆ box (psmul (2 * s) (Bc j)) := by
  intro u hu
  exact (Eunion5_mem_iff s i j u).mp hu |>.1

-- Cardinality of `Eset` is `|B_{w_j}| - |Eunion5|`.
lemma Eset_card_eq (s : ℕ) (hs : 1 ≤ s) (i j : Fin 5) :
    (Eset (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j))).card =
      (box (psmul (2 * s) (Bc j))).card - (Eunion5 i j s).card := by
  rw [Eset_eq_Xset s hs i j]
  exact Finset.card_sdiff_of_subset (Eunion5_subset_box_wj s i j)

-- `LcapSet` is the intersection of `Y_s` with `B_{2s b_i}`.
lemma LcapSet_eq_inter (s : ℕ) (i : Fin 5) :
    LcapSet i s = Lset s ∩ box (psmul (2 * s) (Bc i)) := by
  ext u
  rw [Finset.mem_inter, mem_LcapSet_iff]

-- Cardinality of `L \ B_{w_i}` equals `|Y_s| - |LcapSet|`.
lemma Ldiff_card_eq (s : ℕ) (hs : 1 ≤ s) (i : Fin 5) :
    ((loopSet (Xset s) \ box (psmul (2 * s) (Bc i))).card) =
      (Lset s).card - (LcapSet i s).card := by
  have hloop := loopSet_Xset_eq s hs
  have hset : loopSet (Xset s) \ box (psmul (2 * s) (Bc i)) =
      Lset s \ box (psmul (2 * s) (Bc i)) := by
    ext u
    rw [Finset.mem_sdiff, hloop, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hu0, huL⟩, hnot⟩
      exact ⟨huL, hnot⟩
    · rintro ⟨huL, hnot⟩
      refine ⟨⟨?_, huL⟩, hnot⟩
      intro hz
      apply hnot
      rw [hz]
      exact pzero_mem_box _
  rw [hset, Finset.card_sdiff, Finset.inter_comm, ← LcapSet_eq_inter]


/-! ## Exact cubic polynomial extraction and LB2 certificate tables -/

-- Record of the four coefficients of a cubic polynomial in `s`.
structure Coeff4 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq, Repr

-- Evaluation of a cubic polynomial record at `s`.
def poly4 (c : Coeff4) (s : ℕ) : ℤ :=
  c.c0 + c.c1 * (s : ℤ) + c.c2 * (s : ℤ) ^ 2 + c.c3 * (s : ℤ) ^ 3

-- The four inclusion-exclusion coefficient sums of a scaled box union.
def coeffs4 {n : ℕ} (L U : Fin n → P3) : Coeff4 :=
  { c0 := ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff0 L U t
    c1 := ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff1 L U t
    c2 := ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff2 L U t
    c3 := ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff3 L U t }

-- `linUnion_card_poly` packaged with an equality certificate for the coefficient record.
lemma linUnion_card_poly4 {n : ℕ} (L U : Fin n → P3) (s : ℕ) (hs : 1 ≤ s)
    (c : Coeff4) (hc : coeffs4 L U = c) :
    ((linUnion L U s).card : ℤ) = poly4 c s := by
  have hp := linUnion_card_poly L U s hs
  have h0 : (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff0 L U t) = c.c0 := by
    simpa [coeffs4] using congrArg Coeff4.c0 hc
  have h1 : (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff1 L U t) = c.c1 := by
    simpa [coeffs4] using congrArg Coeff4.c1 hc
  have h2 : (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff2 L U t) = c.c2 := by
    simpa [coeffs4] using congrArg Coeff4.c2 hc
  have h3 : (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, coeff3 L U t) = c.c3 := by
    simpa [coeffs4] using congrArg Coeff4.c3 hc
  rw [hp, h0, h1, h2, h3]
  simp only [poly4]
  try ring

-- Exact coefficient tables (computed by exact inclusion-exclusion).
-- Cubic coefficient record of `|X_s|`: `1 + 68s + 968s² + 3816s³`.
def Xpoly : Coeff4 := ⟨1, 68, 968, 3816⟩
-- Cubic coefficient record of `|Y_s|`: `1 + 34s + 242s² + 477s³`.
def Lpoly : Coeff4 := ⟨1, 34, 242, 477⟩

-- Cubic coefficient records of `|Y_s ∩ B_{2s b_i}|` for the five base corners.
def LcapPoly : Fin 5 → Coeff4
  | 0 => ⟨1, 27, 188, 383⟩
  | 1 => ⟨1, 29, 205, 409⟩
  | 2 => ⟨1, 27, 178, 328⟩
  | 3 => ⟨1, 33, 234, 465⟩
  | 4 => ⟨1, 28, 187, 367⟩

-- Cubic coefficient records of the five box cardinalities `|B_{2s b_i}|`.
def boxPoly : Fin 5 → Coeff4
  | 0 => ⟨1, 36, 404, 1440⟩
  | 1 => ⟨1, 36, 404, 1440⟩
  | 2 => ⟨1, 38, 400, 1056⟩
  | 3 => ⟨1, 38, 460, 1800⟩
  | 4 => ⟨1, 42, 440, 1344⟩

-- Cubic coefficient records of the 20 pair-specific `Eunion5` cardinalities.
def Epoly (i j : Fin 5) : Coeff4 :=
  match i, j with
  | 0, 1 => ⟨1, 46, 454, 1314⟩
  | 0, 2 => ⟨2, 49, 344, 710⟩
  | 0, 3 => ⟨1, 40, 454, 1546⟩
  | 0, 4 => ⟨2, 52, 404, 1008⟩
  | 1, 0 => ⟨2, 53, 457, 1300⟩
  | 1, 2 => ⟨1, 40, 398, 1016⟩
  | 1, 3 => ⟨1, 39, 445, 1524⟩
  | 1, 4 => ⟨2, 52, 404, 1008⟩
  | 2, 0 => ⟨2, 49, 354, 765⟩
  | 2, 1 => ⟨1, 36, 404, 1440⟩
  | 2, 3 => ⟨2, 59, 480, 1109⟩
  | 2, 4 => ⟨2, 50, 343, 705⟩
  | 3, 0 => ⟨1, 36, 404, 1440⟩
  | 3, 1 => ⟨1, 36, 404, 1440⟩
  | 3, 2 => ⟨2, 53, 424, 972⟩
  | 3, 4 => ⟨1, 42, 440, 1344⟩
  | 4, 0 => ⟨2, 51, 405, 1024⟩
  | 4, 1 => ⟨2, 53, 422, 1050⟩
  | 4, 2 => ⟨2, 49, 334, 666⟩
  | 4, 3 => ⟨1, 38, 456, 1580⟩
  | _, _ => ⟨0, 0, 0, 0⟩

-- Exact cubic polynomial for `LB2_{ij}(2s)` derived from the cardinality components.
def LB2Poly (i j : Fin 5) (s : ℕ) : ℤ :=
  poly4 (boxPoly i) s - 2 + (poly4 Lpoly s - poly4 (LcapPoly i) s) +
    (poly4 (boxPoly j) s - poly4 (Epoly i j) s)

-- `|X_s|` is the cubic polynomial `Xpoly` for `s ≥ 1`.
lemma X_card_poly (s : ℕ) (hs : 1 ≤ s) :
    ((Xset s).card : ℤ) = poly4 Xpoly s := by
  unfold Xset
  exact linUnion_card_poly4 (fun _ : Fin 5 => pzero) B2c s hs Xpoly (by decide)

-- `|Y_s|` is the cubic polynomial `Lpoly` for `s ≥ 1`.
lemma L_card_poly (s : ℕ) (hs : 1 ≤ s) :
    ((Lset s).card : ℤ) = poly4 Lpoly s := by
  unfold Lset
  exact linUnion_card_poly4 (fun _ : Fin 5 => pzero) Bc s hs Lpoly (by decide)

-- `|Y_s ∩ B_{2s b_i}|` is the cubic polynomial `LcapPoly i` for `s ≥ 1`.
lemma Lcap_card_poly (i : Fin 5) (s : ℕ) (hs : 1 ≤ s) :
    ((LcapSet i s).card : ℤ) = poly4 (LcapPoly i) s := by
  have h := linUnion_card_poly4 (fun _ : Fin 5 => pzero) (LcapU i) s hs (LcapPoly i) (by
    fin_cases i <;> decide)
  simpa [LcapSet] using h

-- `|Eunion5 i j s|` is the cubic polynomial `Epoly i j` for `s ≥ 1`.
lemma E_card_poly (i j : Fin 5) (hij : i ≠ j) (s : ℕ) (hs : 1 ≤ s) :
    ((Eunion5 i j s).card : ℤ) = poly4 (Epoly i j) s := by
  have h := linUnion_card_poly4 (L := EL5 i j) (U := EU5 i j) s hs (Epoly i j) (by
    fin_cases i <;> fin_cases j <;> simp_all [Epoly] <;> decide)
  simpa [Eunion5] using h

-- `|B_{2s b_i}|` is the cubic polynomial `boxPoly i`.
lemma box_card_poly (i : Fin 5) (s : ℕ) :
    ((box (psmul s (B2c i))).card : ℤ) = poly4 (boxPoly i) s := by
  rw [lb2dBoxCard]
  fin_cases i <;> simp only [boxPoly, poly4, B2c, Bc, psmul] <;> push_cast <;> ring

-- The paper's two-box matching value `|B_{w_i}| - 2 + |L\B_{w_i}| + E(i,j)` as a `ℕ` expression.
def lb2dLB2val (X : Finset P3) (wi wj : P3) : ℕ :=
  (box wi).card - 2 + ((loopSet X) \ box wi).card + (Eset X wi wj).card

-- The same two-box matching value coerced to `ℤ`.
def LB2Z (X : Finset P3) (wi wj : P3) : ℤ :=
  ((box wi).card : ℤ) - 2 + (((loopSet X) \ box wi).card : ℤ) + ((Eset X wi wj).card : ℤ)

-- The box of a scaled corner has cardinality at least two.
lemma box_wpt_card_ge_two {s : ℕ} (hs : 1 ≤ s) (i : Fin 5) :
    2 ≤ (box (psmul (2 * s) (Bc i))).card := by
  rw [lb2dBoxCard]
  have hpos := Bc_pos i
  have hx2 : 2 ≤ (psmul (2 * s) (Bc i)).x := by
    simp only [psmul]
    have h1 : 2 ≤ 2 * s := by omega
    have h2 : 1 ≤ (Bc i).x := Nat.succ_le_of_lt hpos.1
    exact le_trans (by norm_num) (Nat.mul_le_mul h1 h2)
  have hy1 : 1 ≤ (psmul (2 * s) (Bc i)).y + 1 := by
    simp only [psmul]
    have hs0 : 0 < 2 * s := by omega
    have := Nat.mul_pos hs0 hpos.2.1
    omega
  have hz1 : 1 ≤ (psmul (2 * s) (Bc i)).z + 1 := by
    simp only [psmul]
    have hs0 : 0 < 2 * s := by omega
    have := Nat.mul_pos hs0 hpos.2.2
    omega
  have hyz : 1 ≤ ((psmul (2 * s) (Bc i)).y + 1) *
      ((psmul (2 * s) (Bc i)).z + 1) := by
    have := Nat.mul_pos (by omega : 0 < (psmul (2 * s) (Bc i)).y + 1)
      (by omega : 0 < (psmul (2 * s) (Bc i)).z + 1)
    omega
  calc
    2 ≤ (psmul (2 * s) (Bc i)).x + 1 := by omega
    _ = ((psmul (2 * s) (Bc i)).x + 1) * 1 := by ring
    _ ≤ ((psmul (2 * s) (Bc i)).x + 1) *
        (((psmul (2 * s) (Bc i)).y + 1) * ((psmul (2 * s) (Bc i)).z + 1)) :=
        Nat.mul_le_mul_left _ hyz
    _ = ((psmul (2 * s) (Bc i)).x + 1) *
        ((psmul (2 * s) (Bc i)).y + 1) * ((psmul (2 * s) (Bc i)).z + 1) := by ring

-- The `ℕ` and `ℤ` versions of the LB2 expression agree when the box has at least two points.
lemma cast_LB2val_eq_LB2Z (X : Finset P3) (wi wj : P3)
    (h2 : 2 ≤ (box wi).card) :
    ((lb2dLB2val X wi wj : ℕ) : ℤ) = LB2Z X wi wj := by
  unfold lb2dLB2val LB2Z
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h2]
  push_cast
  ring

-- `LB2_{ij}(2s)` equals the explicit cubic polynomial `LB2Poly i j`.
lemma LB2Z_eq_poly (i j : Fin 5) (hij : i ≠ j) (s : ℕ) (hs : 1 ≤ s) :
    LB2Z (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j)) =
      LB2Poly i j s := by
  have hbi : ((box (psmul (2 * s) (Bc i))).card : ℤ) = poly4 (boxPoly i) s := by
    have h := box_card_poly i s
    rwa [psmul_s_B2c s i] at h
  have hbj : ((box (psmul (2 * s) (Bc j))).card : ℤ) = poly4 (boxPoly j) s := by
    have h := box_card_poly j s
    rwa [psmul_s_B2c s j] at h
  have hldiff : (((loopSet (Xset s) \ box (psmul (2 * s) (Bc i))).card : ℕ) : ℤ) =
      (Lset s).card - (LcapSet i s).card := by
    rw [Ldiff_card_eq s hs i]
    have hle : (LcapSet i s).card ≤ (Lset s).card := by
      rw [LcapSet_eq_inter]
      exact Finset.card_le_card Finset.inter_subset_left
    exact Nat.cast_sub hle
  have hecard : ((Eset (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j))).card : ℤ) =
      (box (psmul (2 * s) (Bc j))).card - (Eunion5 i j s).card := by
    rw [Eset_card_eq s hs i j]
    have hle : (Eunion5 i j s).card ≤ (box (psmul (2 * s) (Bc j))).card :=
      Finset.card_le_card (Eunion5_subset_box_wj s i j)
    exact Nat.cast_sub hle
  have hL : ((Lset s).card : ℤ) = poly4 Lpoly s := L_card_poly s hs
  have hLcap : ((LcapSet i s).card : ℤ) = poly4 (LcapPoly i) s := Lcap_card_poly i s hs
  have hE : ((Eunion5 i j s).card : ℤ) = poly4 (Epoly i j) s := E_card_poly i j hij s hs
  unfold LB2Z
  rw [hbi, hldiff, hecard, hL, hLcap, hE, hbj]
  unfold LB2Poly
  ring

-- Positive coefficients of the shifted deficit `-(D_{ij}(u+2))` for the 20 ordered pairs.
def shiftPos (i j : Fin 5) : Coeff4 :=
  match i, j with
  | 0, 1 => ⟨4579, 6562, 3128, 496⟩
  | 0, 2 => ⟨217, 436, 276, 56⟩
  | 0, 3 => ⟨2051, 3026, 1480, 240⟩
  | 0, 4 => ⟨533, 834, 436, 76⟩
  | 1, 0 => ⟨4969, 7028, 3312, 520⟩
  | 1, 2 => ⟨6067, 8958, 4402, 720⟩
  | 1, 3 => ⟨2183, 3188, 1544, 248⟩
  | 1, 4 => ⟨1093, 1598, 782, 128⟩
  | 2, 0 => ⟨217, 436, 276, 56⟩
  | 2, 1 => ⟨11363, 17010, 8476, 1406⟩
  | 2, 3 => ⟨553, 628, 224, 24⟩
  | 2, 4 => ⟨397, 914, 614, 128⟩
  | 3, 0 => ⟨1643, 2422, 1184, 192⟩
  | 3, 1 => ⟨1643, 2422, 1184, 192⟩
  | 3, 2 => ⟨553, 628, 224, 24⟩
  | 3, 4 => ⟨1643, 2422, 1184, 192⟩
  | 4, 0 => ⟨533, 834, 436, 76⟩
  | 4, 1 => ⟨1093, 1598, 782, 128⟩
  | 4, 2 => ⟨397, 914, 614, 128⟩
  | 4, 3 => ⟨3567, 5468, 2778, 468⟩
  | _, _ => ⟨0, 0, 0, 0⟩

-- Evaluation of the shifted deficit coefficients at `u = s - 2`.
def shiftEval (c : Coeff4) (u : ℤ) : ℤ :=
  c.c0 + c.c1 * u + c.c2 * u ^ 2 + c.c3 * u ^ 3

-- `poly4 Xpoly s` is the cast of the paper size polynomial in `ℕ`.
lemma mSize_poly_eq (s : ℕ) :
    poly4 Xpoly s = ((3816 * s ^ 3 + 968 * s ^ 2 + 68 * s + 1 : ℕ) : ℤ) := by
  simp only [poly4, Xpoly]
  push_cast
  ring

-- Exact shifted-coefficient identity for `2 LB2 - (|X_s|-4)`.
lemma deficit_shift_eq (i j : Fin 5) (hij : i ≠ j) (s : ℕ) (hs : 2 ≤ s) :
    2 * LB2Poly i j s - (poly4 Xpoly s - 4) =
      - shiftEval (shiftPos i j) ((s - 2 : ℕ) : ℤ) := by
  have hscast : (s : ℤ) = ((s - 2 : ℕ) : ℤ) + 2 := by
    have h := Nat.sub_add_cancel hs
    rw [← h]
    push_cast
    ring
  fin_cases i <;> fin_cases j <;> simp_all [LB2Poly, boxPoly, Lpoly, LcapPoly, Epoly,
    shiftPos, shiftEval, poly4, Xpoly]
  all_goals ring

-- The shifted deficit polynomial is strictly positive for `u ≥ 0`.
lemma shiftEval_pos (i j : Fin 5) (hij : i ≠ j) (u : ℤ) (hu : 0 ≤ u) :
    0 < shiftEval (shiftPos i j) u := by
  fin_cases i <;> fin_cases j <;> simp_all [shiftPos, shiftEval] <;>
    nlinarith [hu, sq_nonneg u, pow_nonneg hu 3]

-- `2 LB2Poly i j s < poly4 Xpoly s - 4` for all `s ≥ 2` and `i ≠ j`.
lemma LB2Poly_deficit_neg (i j : Fin 5) (hij : i ≠ j) (s : ℕ) (hs : 2 ≤ s) :
    2 * LB2Poly i j s < poly4 Xpoly s - 4 := by
  have hkey := deficit_shift_eq i j hij s hs
  have hu : (0 : ℤ) ≤ ((s - 2 : ℕ) : ℤ) := by positivity
  have hpos := shiftEval_pos i j hij ((s - 2 : ℕ) : ℤ) hu
  linarith


-- Nat-valued cardinality formula `|X_s| = 3816s³+968s²+68s+1` for `s ≥ 1`.
lemma X_card_nat (s : ℕ) (hs : 1 ≤ s) :
    (Xset s).card = 3816 * s ^ 3 + 968 * s ^ 2 + 68 * s + 1 := by
  have hZ := X_card_poly s hs
  have hEqZ : ((Xset s).card : ℤ) =
      ((3816 * s ^ 3 + 968 * s ^ 2 + 68 * s + 1 : ℕ) : ℤ) := by
    rw [hZ, mSize_poly_eq s]
  exact_mod_cast hEqZ

-- Fin-indexed Nat-valued inequality `2 LB2_{ij}(2s) < |X_s|-4` for `i ≠ j`, `s ≥ 2`.
lemma LB2val_ineq_fin (s : ℕ) (hs : 2 ≤ s) (i j : Fin 5) (hij : i ≠ j) :
    2 * lb2dLB2val (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j)) <
      (Xset s).card - 4 := by
  have hs1 : 1 ≤ s := by omega
  have hZeq := LB2Z_eq_poly i j hij s hs1
  have hbox2 := box_wpt_card_ge_two hs1 i
  have hcast := cast_LB2val_eq_LB2Z (Xset s)
    (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j)) hbox2
  have hineqZ := LB2Poly_deficit_neg i j hij s hs
  have hXcast := X_card_poly s hs1
  have hineqZ' : 2 * LB2Z (Xset s) (psmul (2 * s) (Bc i))
      (psmul (2 * s) (Bc j)) < ((Xset s).card : ℤ) - 4 := by
    rw [hZeq, hXcast]
    exact hineqZ
  have hcast2 : ((2 * lb2dLB2val (Xset s) (psmul (2 * s) (Bc i))
      (psmul (2 * s) (Bc j)) : ℕ) : ℤ) =
      2 * LB2Z (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j)) := by
    rw [Nat.cast_mul, hcast]
    norm_num
  have hnonneg : (0 : ℤ) ≤ 2 * LB2Z (Xset s) (psmul (2 * s) (Bc i))
      (psmul (2 * s) (Bc j)) := by
    rw [← hcast2]
    positivity
  have h4Z : (4 : ℤ) < ((Xset s).card : ℤ) := by linarith
  have h4 : 4 ≤ (Xset s).card := by omega
  have hsubcast : (((Xset s).card - 4 : ℕ) : ℤ) = ((Xset s).card : ℤ) - 4 := by
    rw [Nat.cast_sub h4]
    norm_num
  have htargetZ : ((2 * lb2dLB2val (Xset s) (psmul (2 * s) (Bc i))
      (psmul (2 * s) (Bc j)) : ℕ) : ℤ) <
      (((Xset s).card - 4 : ℕ) : ℤ) := by
    rw [hcast2, hsubcast]
    exact hineqZ'
  exact_mod_cast htargetZ

-- Corner-quantified Nat-valued inequality for every ordered pair of distinct corners.
lemma LB2val_ineq_corners (s : ℕ) (hs : 2 ≤ s) {wi wj : P3}
    (hwi : wi ∈ corners (Xset s)) (hwj : wj ∈ corners (Xset s)) (hne : wi ≠ wj) :
    2 * lb2dLB2val (Xset s) wi wj < (Xset s).card - 4 := by
  have hs1 : 1 ≤ s := by omega
  have hcorn := corners_Xset_eq s hs1
  rw [hcorn] at hwi hwj
  rcases Finset.mem_image.mp hwi with ⟨i, -, rfl⟩
  rcases Finset.mem_image.mp hwj with ⟨j, -, rfl⟩
  have hij : i ≠ j := by
    intro h; exact hne (by rw [h])
  exact LB2val_ineq_fin s hs i j hij

/-- **Paper 33 v4, Proposition `prop:lb2dilation`, cardinality clause.**
For the base antichain `B` and `X_s` the lower union of `2s·b` (`b ∈ B`),
for every `s ≥ 1`, `|X_s| = 3816 s^3 + 968 s^2 + 68 s + 1`. -/
theorem prop_lb2dilation_size (s : ℕ) (hs : 1 ≤ s) :
    (Xset s).card = 3816 * s ^ 3 + 968 * s ^ 2 + 68 * s + 1 :=
  X_card_nat s hs

/-- **Paper 33 v4, Proposition `prop:lb2dilation`, LB2 inequality clause.**
For every `s ≥ 2` and every ordered pair of distinct corners `w_i, w_j` of `X_s`,
`2 LB2_{ij}(2s) < |X_s| - 4`.  The `LB2` quantity is the paper's two-box
expression `|B_{w_i}| - 2 + |L \ B_{w_i}| + E(i,j)`. -/
theorem prop_lb2dilation (s : ℕ) (hs : 2 ≤ s) {wi wj : P3}
    (hwi : wi ∈ corners (Xset s)) (hwj : wj ∈ corners (Xset s)) (hne : wi ≠ wj) :
    2 * lb2dLB2val (Xset s) wi wj < (Xset s).card - 4 :=
  LB2val_ineq_corners s hs hwi hwj hne

/-- Fin-indexed form of `prop:lb2dilation` for the explicit corners `2s b_i`. -/
theorem prop_lb2dilation_fin (s : ℕ) (hs : 2 ≤ s) (i j : Fin 5) (hij : i ≠ j) :
    2 * lb2dLB2val (Xset s) (psmul (2 * s) (Bc i)) (psmul (2 * s) (Bc j)) <
      (Xset s).card - 4 :=
  LB2val_ineq_fin s hs i j hij

/-- **Paper 33 v4, Proposition `prop:lb2matching`, criterion clause.**
If a distinct pair of corners attains the two-box threshold
`ceil((m-4)/2)`, then `X` satisfies RIT without any residue injection. -/
theorem prop_lb2matching_criterion (X : Finset P3) (hX : IsDivset X) (hn1 : n1 X = 3)
    {wi wj : P3} (hwi : wi ∈ corners X) (hwj : wj ∈ corners X) (hne : wi ≠ wj)
    (hlb : (X.card - 4 + 1) / 2 ≤ lb2dLB2val X wi wj) :
    4 * vm X ≥ 2 * Dcount X := by
  have hbound := LB2_bound X hX hwi hwj hne
  have hpart := card_degree_partition hX
  have hceil : X.card - 4 ≤ 2 * lb2dLB2val X wi wj := by
    have hdivmod := Nat.div_add_mod (X.card - 4 + 1) 2
    have hr : (X.card - 4 + 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hmul : 2 * ((X.card - 4 + 1) / 2) ≤ 2 * lb2dLB2val X wi wj :=
      Nat.mul_le_mul_left 2 hlb
    omega
  have hvm : 2 * lb2dLB2val X wi wj ≤ 2 * vm X := Nat.mul_le_mul_left 2 hbound
  have hD : Dcount X = X.card - 4 := by omega
  rw [hD]
  omega

#print axioms prop_lb2dilation_size
#print axioms prop_lb2dilation
#print axioms prop_lb2dilation_fin
#print axioms prop_lb2matching_criterion

end
end NumericalSemigroup.Paper33
