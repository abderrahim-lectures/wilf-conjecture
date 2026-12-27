import NumericalSemigroup.Paper5StrongFail
import NumericalSemigroup.AperyCertificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

/-!
# Kernel-certified generated-semigroup witnesses for Paper 8

This is a small interface around `AperyCertificate.checkApery_sound`. It
adds primitives below the conductor, concentration, and a computable
last-interval decomposable count.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.AperyCertificate

namespace Paper8Witnesses

lemma getD_ofFn_nat (f : ℕ → ℕ) (m r : ℕ) (hr : r < m) :
    (List.ofFn (fun i : Fin m => f i)).getD r 0 = f r := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  exact List.getElem_ofFn _

/-- Explicit data for a generated semigroup and its certified Apéry table. -/
structure GeneratedData where
  m : ℕ
  gs : List ℕ
  C : ℕ
  wL : List ℕ
  wF : ℕ → ℕ
  reps : List (List ℕ)
  hm : 0 < m
  h2 : 2 ≤ m
  hgs : ∀ g ∈ gs, m ≤ g
  hmem : m ∈ gs
  hC : 2 ≤ C
  hmC : m ≤ C
  hcheck : checkApery m gs C wL reps = true
  hw : ∀ r < m, wF r = wL.getD r 0
  hgap : C - 1 < wF ((C - 1) % m)

namespace GeneratedData

variable (D : GeneratedData)

/-- The generated numerical semigroup `〈gs〉 ∪ [C,∞)`. -/
def NS : NumericalSemigroup.NS :=
  ofGenerators D.m D.hm D.h2 D.gs D.hgs D.hmem D.C D.hC D.hmC

/-- The candidate Apéry table as a function. -/
def w (r : ℕ) : ℕ := D.wF r

lemma mem_NS {x : ℕ} : x ∈ D.NS ↔ InMonoid D.gs x ∨ D.C ≤ x := Iff.rfl

lemma mult : D.NS.mult = D.m := by
  unfold NS
  exact mult_ofGenerators D.m D.hm D.h2 D.gs D.hgs D.hmem D.C D.hC D.hmC

lemma apery : IsAperyTable D.NS D.w := by
  have ht : IsAperyTable D.NS (fun r => D.wL.getD r 0) := by
    unfold NS
    exact checkApery_sound D.m D.hm D.h2 D.gs D.hgs D.hmem D.C D.hC D.hmC
      D.wL D.reps D.hcheck
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hrm : r < D.m := by rwa [D.mult] at hr
    change D.wF r ∈ D.NS
    rw [D.hw r hrm]
    exact ht.1 r hr
  · intro r hr
    have hrm : r < D.m := by rwa [D.mult] at hr
    change D.wF r % D.NS.mult = r
    rw [D.hw r hrm]
    exact ht.2.1 r hr
  · intro r hr
    have hrm : r < D.m := by rwa [D.mult] at hr
    change D.wF r < D.NS.mult ∨ D.wF r - D.NS.mult ∉ D.NS
    rw [D.hw r hrm]
    exact ht.2.2 r hr

lemma conductor : D.NS.conductor = D.C := by
  unfold NS
  apply conductor_ofGenerators D.m D.hm D.h2 D.gs D.hgs D.hmem D.C D.hC D.hmC
  intro hmem
  have hle := (mem_iff_table D.apery (D.C - 1)).1 hmem
  rw [D.mult] at hle
  exact (Nat.not_le_of_lt D.hgap) hle

lemma q : D.NS.q = (D.C + D.m - 1) / D.m := by
  unfold NumericalSemigroup.NS.q
  rw [D.conductor, D.mult]

lemma rho : D.NS.rho = ((D.C + D.m - 1) / D.m) * D.m - D.C := by
  unfold NumericalSemigroup.NS.rho
  rw [D.q, D.mult, D.conductor]

lemma generator_mem_NS {g : ℕ} (hg : g ∈ D.gs) : g ∈ D.NS :=
  (D.mem_NS).2 (Or.inl (InMonoid.of_mem hg))

/-- Every positive element of the generated semigroup is at least `m`. -/
lemma mem_pos_ge_m {x : ℕ} (hx : x ∈ D.NS) (hxpos : 0 < x) : D.m ≤ x := by
  rcases (D.mem_NS).1 hx with ⟨l, hl, hsum⟩ | htail
  · cases l with
    | nil => simp at hsum; omega
    | cons g t =>
        have hg := D.hgs g (hl g (by simp))
        simp only [List.sum_cons] at hsum
        omega
  · exact le_trans D.hmC htail

/-- If all generators are below `2*m` and below `C`, they are exactly the
left primitives. -/
lemma Pleft_eq (hgslt : ∀ g ∈ D.gs, g < 2 * D.m)
    (hgsC : ∀ g ∈ D.gs, g < D.C) : D.NS.Pleft = D.gs.toFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxprimem, hxc⟩ := (NumericalSemigroup.NS.mem_Pleft).1 hx
    have hxprim := (NumericalSemigroup.NS.mem_primitives).1 hxprimem
    have hxbelow : x < D.C := by rwa [D.conductor] at hxc
    rcases (D.mem_NS).1 hxprim.1 with ⟨l, hl, hsum⟩ | htail
    · cases l with
      | nil =>
          have hxpos := hxprim.2.1
          simp at hsum
          omega
      | cons g t =>
          cases t with
          | nil =>
              simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
              rw [← hsum]
              exact List.mem_toFinset.mpr (hl g (by simp))
          | cons b u =>
              exfalso
              apply hxprim.2.2 g (b :: u).sum
              · exact D.generator_mem_NS (hl g (by simp))
              · apply (D.mem_NS).2
                left
                refine ⟨b :: u, ?_, rfl⟩
                intro z hz
                exact hl z (by simp [hz])
              · have hg := D.hgs g (hl g (by simp))
                have := D.h2
                omega
              · have hb := D.hgs b (hl b (by simp))
                have := D.h2
                simp only [List.sum_cons]
                omega
              · simp only [List.sum_cons] at hsum ⊢
                omega
    · omega
  · intro hx
    have hxgs : x ∈ D.gs := List.mem_toFinset.mp hx
    rw [NumericalSemigroup.NS.mem_Pleft]
    constructor
    · rw [NumericalSemigroup.NS.mem_primitives]
      refine ⟨D.generator_mem_NS hxgs, by
        have hxm := D.hgs x hxgs
        have := D.h2
        omega, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hyge := D.mem_pos_ge_m hy hypos
      have hzge := D.mem_pos_ge_m hz hzpos
      have hxlt := hgslt x hxgs
      omega
    · rw [D.conductor]
      exact hgsC x hxgs

/-- Concentration follows when every generator lies below level two. -/
lemma isConcentrated (hgslt : ∀ g ∈ D.gs, g < 2 * D.m)
    (hgsC : ∀ g ∈ D.gs, g < D.C)
    (hfirst : ∀ g ∈ D.gs, g < 2 * D.m - D.NS.rho) :
    Paper5StrongFail.IsConcentrated D.NS := by
  intro j hj2 hjq
  unfold NumericalSemigroup.NS.p
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxS, hxlev, hxprim⟩ := (NumericalSemigroup.NS.mem_Plevel).1 hx
  have hxlt : x < D.NS.conductor := by
    have hup : x < (j + 1) * D.NS.mult - D.NS.rho := hxlev.2
    have hmul : (j + 1) * D.NS.mult ≤ D.NS.q * D.NS.mult :=
      Nat.mul_le_mul_right _ (by omega)
    have hsub : (j + 1) * D.NS.mult - D.NS.rho ≤
        D.NS.q * D.NS.mult - D.NS.rho := Nat.sub_le_sub_right hmul D.NS.rho
    have hc : D.NS.q * D.NS.mult - D.NS.rho = D.NS.conductor := by
      rw [← D.NS.conductor_eq_q_mul_sub_rho]
    omega
  have hxP : x ∈ D.NS.Pleft :=
    (NumericalSemigroup.NS.mem_Pleft).2 ⟨hxprim, hxlt⟩
  rw [D.Pleft_eq hgslt hgsC] at hxP
  have hxgs : x ∈ D.gs := List.mem_toFinset.mp hxP
  have hlow := hxlev.1
  rw [D.mult] at hlow
  have hjm : 2 * D.m ≤ j * D.m := Nat.mul_le_mul_right D.m hj2
  have hbad := hfirst x hxgs
  omega

/-- Boolean generator-subtraction test for decomposability. -/
def decompBool (x : ℕ) : Bool :=
  D.gs.any (fun g => decide (0 < g) && (decide (g < x) &&
    decide (D.w ((x - g) % D.m) ≤ x - g)))

lemma decompBool_spec {x : ℕ} : D.decompBool x = true ↔
    ∃ g ∈ D.gs, 0 < g ∧ g < x ∧ D.w ((x - g) % D.m) ≤ x - g := by
  unfold decompBool
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- In `[C,C+m)`, non-primitivity is exactly generator decomposability. -/
lemma mem_Dq_iff {x : ℕ} (hxlo : D.C ≤ x) (hxhi : x < D.C + D.m) :
    x ∈ D.NS.Dq ↔
      ∃ g ∈ D.gs, 0 < g ∧ g < x ∧ D.w ((x - g) % D.m) ≤ x - g := by
  constructor
  · intro hx
    obtain ⟨hxS, hxlev, hxnot⟩ := (NumericalSemigroup.NS.mem_Dq).1 hx
    have hxpos : 0 < x := by have := D.hC; omega
    have hprim : ¬ D.NS.IsPrimitive x := by
      intro hp
      exact hxnot ((NumericalSemigroup.NS.mem_primitives).2 hp)
    have hdec : ∃ y z : ℕ, y ∈ D.NS ∧ z ∈ D.NS ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra h
      apply hprim
      refine ⟨hxS, hxpos, ?_⟩
      intro y z hy hz hypos hzpos heq
      exact h ⟨y, z, hy, hz, hypos, hzpos, heq⟩
    rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, rfl⟩
    have hyge := D.mem_pos_ge_m hyS hypos
    have hzge := D.mem_pos_ge_m hzS hzpos
    have hylt : y < D.C := by omega
    have hzlt : z < D.C := by omega
    rcases (D.mem_NS).1 hyS with ⟨l, hl, hsum⟩ | htail
    · cases l with
      | nil => simp at hsum; omega
      | cons g t =>
          have hggs : g ∈ D.gs := hl g (by simp)
          have hgpos : 0 < g := by have := D.hgs g hggs; omega
          have hgx : g < y + z := by
            simp only [List.sum_cons] at hsum
            omega
          have htS : t.sum ∈ D.NS := by
            apply (D.mem_NS).2
            left
            refine ⟨t, ?_, rfl⟩
            intro a ha
            exact hl a (by simp [ha])
          have hxgS : y + z - g ∈ D.NS := by
            have heq : y + z - g = t.sum + z := by
              simp only [List.sum_cons] at hsum
              omega
            rw [heq]
            exact D.NS.add_mem htS hzS
          have htable := (mem_iff_table D.apery (y + z - g)).1 hxgS
          rw [D.mult] at htable
          exact ⟨g, hggs, hgpos, hgx, htable⟩
    · omega
  · rintro ⟨g, hggs, hgpos, hgx, htable⟩
    have hxgS : x - g ∈ D.NS := by
      apply (mem_iff_table D.apery (x - g)).2
      rw [D.mult]
      exact htable
    have hgS : g ∈ D.NS := D.generator_mem_NS hggs
    have hxS : x ∈ D.NS := by
      have heq : x = g + (x - g) := by omega
      rw [heq]
      exact D.NS.add_mem hgS hxgS
    have hlev : D.NS.inLevel D.NS.q x := by
      rw [NumericalSemigroup.NS.inLevel_q_iff, D.conductor, D.mult]
      exact ⟨hxlo, hxhi⟩
    apply (NumericalSemigroup.NS.mem_Dq).2
    refine ⟨hxS, hlev, ?_⟩
    intro hp
    have hprim := (NumericalSemigroup.NS.mem_primitives).1 hp
    exact hprim.2.2 g (x - g) hgS hxgS hgpos (by omega) (by omega)

/-- Computable finite set for the decomposable top interval. -/
def topDecomps : Finset ℕ :=
  (Finset.Ico D.C (D.C + D.m)).filter (fun x => D.decompBool x = true)

lemma Dq_eq : D.NS.Dq = D.topDecomps := by
  ext x
  simp only [topDecomps, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · intro hx
    have hx' := (NumericalSemigroup.NS.mem_Dq).1 hx
    have hb := (D.NS.inLevel_q_iff).1 hx'.2.1
    rw [D.conductor, D.mult] at hb
    exact ⟨hb, D.decompBool_spec.2 ((D.mem_Dq_iff hb.1 hb.2).1 hx)⟩
  · rintro ⟨⟨hxlo, hxhi⟩, hbool⟩
    exact (D.mem_Dq_iff hxlo hxhi).2 (D.decompBool_spec.1 hbool)

lemma dq : D.NS.dq = D.topDecomps.card := by
  unfold NumericalSemigroup.NS.dq
  rw [D.Dq_eq]

/-- A list form of `dq`, avoiding reduction of a large filtered `Finset`. -/
lemma dq_count : D.NS.dq = List.countP
    (fun x => decide (D.decompBool x = true)) (List.range' D.C D.m) := by
  rw [D.dq]
  unfold topDecomps
  rw [← List.toFinset_range'_1]
  exact List.Nodup.card_eq_countP (List.nodup_range')

lemma L_card : D.NS.L.card =
    ∑ r ∈ Finset.range D.m, (D.C + D.m - 1 - D.w r) / D.m := by
  simpa only [D.mult, D.conductor, w] using
    (L_card_eq_table' D.apery)

end GeneratedData
end Paper8Witnesses
